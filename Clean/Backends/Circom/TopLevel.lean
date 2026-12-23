module

public import Clean.Circuit.TopLevel
public import Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
public import Std.Data.HashMap

/-!
# Circom compilation of top-level circuits

Compilation of a `Clean.TopLevelCircuit` to Circom artifacts: a WASM witness generator, the binary
`.r1cs` file and the extracted R1CS constraints. The compilation functions live in the namespace
`Clean.TopLevelCircuit`, so they apply by dot notation, as in `top.compile`. The types of the
circuit fix the signal layout and the compilation parameters, and `TopLevelOptions` holds the input
names and the optimization level.
-/

open Clean

public section

namespace Backends.Circom

/-- Compilation options for a `TopLevelCircuit`.
    Public/private input partitioning is determined statically by the circuit's
    `(PubInput, PrvInput)` types. -/
structure TopLevelOptions where
  /-- Optional input signal names (one per flattened input element: `PubInput`
      followed by `PrvInput`). Empty enables lenient mode (single JSON key
      holding all inputs); non-empty enables strict Circom 2 FNV-1a key matching. -/
  inputNames : List String := []
  /-- Certified R1CS constraint optimization level (`O0` / `O1` / `O2`). Default `O0`. -/
  optLevel : OptLevel := .O0
deriving Repr, Inhabited

/-- Bundled snarkjs-ready artifacts produced from a `TopLevelCircuit` via a
    single shared flattening pass. Contains the compiled `.wasm` witness module,
    binary `.r1cs`, and extracted `CompiledConstraints`; pretty-printed R1CS
    JSON is built lazily on demand via `toR1CSJson`. -/
structure CompiledCircuit (F : Type) where
  wasm : ByteArray
  r1csBin : ByteArray
  constraints : CompiledConstraints F
  r1csJsonThunk : Thunk String

/-- Serialize the compiled circuit's extracted R1CS constraints to pretty-printed
    JSON on demand (memoized on first call). -/
def CompiledCircuit.toR1CSJson {F : Type} (c : CompiledCircuit F) : String :=
  c.r1csJsonThunk.get

/-! ## Output resolution and compilation -/

/-- Auxiliary recursion for `resolveOutputVars`, exposed for formal soundness proofs. -/
@[expose] def resolveOutputVarsAux {p : ℕ} [Fact p.Prime]
    (flatOps : List (FlatOperation (F p))) (numInputs totalVars : ℕ)
    (nextVar : ℕ) (used : Std.HashMap ℕ Unit)
    (extraRev : List (FlatOperation (F p))) (outRev : List ℕ) :
    List (Expression (F p)) → List (FlatOperation (F p)) × List ℕ
  | [] =>
    let finalOps := if extraRev.isEmpty then flatOps else flatOps ++ extraRev.reverse
    (finalOps, outRev.reverse)
  | e :: rest =>
    match e with
    | .var ⟨v⟩ =>
      if v ≥ numInputs ∧ v < totalVars ∧ !used.contains v then
        resolveOutputVarsAux flatOps numInputs totalVars nextVar (used.insert v ()) extraRev (v :: outRev) rest
      else
        let wOp : FlatOperation (F p) := .witness 1 (.ir [] (.lit #v[.expr e]))
        let aOp : FlatOperation (F p) := .assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e))
        resolveOutputVarsAux flatOps numInputs totalVars (nextVar + 1) used (aOp :: wOp :: extraRev) (nextVar :: outRev) rest
    | _ =>
      let wOp : FlatOperation (F p) := .witness 1 (.ir [] (.lit #v[.expr e]))
      let aOp : FlatOperation (F p) := .assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e))
      resolveOutputVarsAux flatOps numInputs totalVars (nextVar + 1) used (aOp :: wOp :: extraRev) (nextVar :: outRev) rest

/-- Inspect a circuit's output expressions against already-flattened operations
    and return `(flatOps', outputVarIdx)`:
    - Distinct witness variables (`v ∈ [numInputs, numInputs + witnessTotal)`)
      are reused directly with zero extra witnesses or constraints.
    - Constants, compound expressions, pass-through inputs (`v < numInputs`),
      or duplicate output variables are materialized into fresh equality-constrained
      output witnesses (`w ← witness e; w === e`) appended to `flatOps`. -/
@[expose] def resolveOutputVars {p : ℕ} [Fact p.Prime]
    (flatOps : List (FlatOperation (F p))) (numInputs : ℕ)
    (outExprs : List (Expression (F p))) :
    List (FlatOperation (F p)) × List ℕ :=
  let witnessTotal := flatOps.foldl
    (fun (w : ℕ) (op : FlatOperation (F p)) =>
      match op with
      | .witness m _ => w + m
      | _ => w) 0
  let totalVars := numInputs + witnessTotal
  resolveOutputVarsAux flatOps numInputs totalVars totalVars {} [] [] outExprs

end Backends.Circom

namespace Clean.TopLevelCircuit

open Backends.Circom

section Compile

variable {p : ℕ} [Fact p.Prime]
  {PubInput PrvInput Output : TypeMap}
  [ProvableType PubInput] [ProvableType PrvInput] [ProvableType Output]

@[expose] def preparePlan
    (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String (CircuitPlan (F p)) :=
  let numInputs := size (ProvablePair PubInput PrvInput)
  let numPrvInputs := size PrvInput
  let inputVar : Var (ProvablePair PubInput PrvInput) (F p) :=
    varFromOffset (ProvablePair PubInput PrvInput) 0
  let rawFlatOps := Operations.toFlat ((top.main inputVar).operations numInputs)
  let outVar : Output (Expression (F p)) := top.output inputVar numInputs
  let outExprs := (toElements outVar).toList
  let (flatOps, outputVarIdx) := resolveOutputVars rawFlatOps numInputs outExprs
  let numWords := defaultNumWords p
  prepareCircuitPlanFromFlat "TopLevelCircuit" p numInputs opts.inputNames outputVarIdx flatOps
    numWords numPrvInputs

/-- Compile a `TopLevelCircuit` to WASM, binary `.r1cs`, and `CompiledConstraints`
    in a single shared flattening pass (with lazy `toR1CSJson` on demand).
    At `--O1`/`--O2`, the compacted wire table produced alongside the R1CS is
    embedded in the WASM so `$getWitnessSize` and `$getWitness` match the
    compacted `.r1cs` wire numbering exactly. -/
@[expose] def compile (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String (CompiledCircuit (F p)) := do
  let plan ← top.preparePlan opts
  let constraints ← compileConstraintsFromPlan plan opts.optLevel
  let wasm ← compileModuleFromPlan opts.inputNames plan constraints.wireToLabel
  let r1csBin := constraints.toBin
  let r1csJsonThunk := Thunk.mk fun _ => constraints.toJson
  pure { wasm, r1csBin, constraints, r1csJsonThunk }

/-- Compile a `TopLevelCircuit` to a Circom 2 binary `.wasm` witness generator.
    When `opts.optLevel` is `.O1` or `.O2`, computes the compacted `wireToLabel`
    table so the standalone WASM witness layout matches the compacted `.r1cs`. -/
def toWasm (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String ByteArray := do
  let plan ← top.preparePlan opts
  let wireTable ← match opts.optLevel with
    | .O0 => pure none
    | .O1 | .O2 =>
      let cc ← compileConstraintsFromPlan plan opts.optLevel
      pure cc.wireToLabel
  compileModuleFromPlan opts.inputNames plan wireTable

/-- Extract R1CS constraints and metadata from a `TopLevelCircuit`. -/
@[expose] def toR1CS (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String (CompiledConstraints (F p)) := do
  let plan ← top.preparePlan opts
  compileConstraintsFromPlan plan opts.optLevel

/-- Link `TopLevelCircuit.compile` directly to `TopLevelCircuit.toR1CS`: the
    `constraints` field of a compiled bundle is identical to `top.toR1CS opts`,
    so `TopLevelCircuit.soundness_r1cs` and `soundness_r1cs_opt` apply directly
    to `c.constraints`. -/
theorem toR1CS_of_compile (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    {opts : TopLevelOptions} {c : CompiledCircuit (F p)}
    (h : top.compile opts = .ok c) :
    top.toR1CS opts = .ok c.constraints := by
  unfold compile at h
  unfold toR1CS
  simp only [bind, Except.bind] at h ⊢
  cases hp : top.preparePlan opts with
  | error e => simp [hp] at h
  | ok plan =>
    simp only [hp] at h ⊢
    cases hc : compileConstraintsFromPlan plan opts.optLevel with
    | error e => simp [hc] at h
    | ok cc =>
      simp only [hc] at h ⊢
      cases hw : compileModuleFromPlan opts.inputNames plan cc.wireToLabel with
      | error e => simp [hw] at h
      | ok wasm =>
        simp only [hw, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rfl

/-- Compile a `TopLevelCircuit` to the binary `.r1cs` format consumed by `snarkjs`. -/
def toR1CSBin (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String ByteArray := do
  let cc ← top.toR1CS opts
  pure cc.toBin

/-- Compile a `TopLevelCircuit` to pretty-printed R1CS JSON. -/
def toR1CSJson (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String String := do
  let cc ← top.toR1CS opts
  pure cc.toJson

end Compile

end Clean.TopLevelCircuit
