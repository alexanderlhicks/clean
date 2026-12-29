module

public import Clean.Circuit.Formal

/-!
# Closed top-level circuits

A `TopLevelCircuit` is a closed circuit: no parent circuit supplies its input, and the whole input
is a public part and a private part. Its soundness may assume `PublicAssumptions` on the public
part only. The `of*` constructors build one from a `FormalCircuit`, a `GeneralFormalCircuit` or a
`FormalAssertion`.
-/

@[expose] public section

namespace Clean

/-- A closed circuit, that is, a circuit that takes no input from a parent circuit. Its input is
    a pair of a public input of type `PubInput` and a private input of type `PrvInput`.
    Soundness assumes `PublicAssumptions` on the public input and nothing about the private
    input. Completeness also assumes `ProverAssumptions`, which may constrain both inputs.

    The input type is `ProvablePair PubInput PrvInput` with its canonical instance, so
    `size (ProvablePair PubInput PrvInput) = size PubInput + size PrvInput` holds definitionally
    and the elements of the public input come before those of the private input. -/
structure TopLevelCircuit (F : Type) [FiniteField F]
    (PubInput PrvInput Output : TypeMap)
    [ProvableType PubInput] [ProvableType PrvInput] [ProvableType Output]
    extends base : FormalCircuitBase F (ProvablePair PubInput PrvInput) Output where
  /-- Verifier-checked preconditions on PUBLIC inputs only. -/
  PublicAssumptions : PubInput F → Prop := fun _ => True
  /-- Honest-prover preconditions (completeness only; may constrain `PrvInput`). -/
  ProverAssumptions : PubInput F → PrvInput F → Prop := fun _ _ => True
  /-- Semantic relation proved by soundness (cannot assume anything about `prv`). -/
  Spec : PubInput F → PrvInput F → Output F → Prop
  soundness :
    GeneralFormalCircuit.Soundness F base.main
      (fun (pub, _) _ => PublicAssumptions pub)
      (fun (pub, prv) out _ => Spec pub prv out)
  completeness :
    GeneralFormalCircuit.Completeness F base.main
      (fun (pub, prv) _ _ => PublicAssumptions pub ∧ ProverAssumptions pub prv)
      (fun _ _ _ => True)

namespace TopLevelCircuit

/-! ## Constructors from existing gadgets

A user can define a `TopLevelCircuit` directly, or wrap an existing `FormalCircuit`,
`GeneralFormalCircuit` or `FormalAssertion` with the `of*` constructors below. The `Public` and
`Private` constructors use the whole gadget input as the public or the private input, with `unit`
as the other part. The `Split` constructors take a gadget whose input type is
`ProvablePair Pub Prv`. Every constructor except `ofPublic` and `ofAssertionPublic` takes a
hypothesis `hAssump`, because soundness may assume nothing beyond `PublicAssumptions`. In the
`Private` constructors it states that the gadget's `Assumptions` hold unconditionally. In the
others it states that they follow from `PublicAssumptions`. -/

/-! ### `FormalCircuit` constructors -/

/-- Wrap a `FormalCircuit` with all inputs public (`PublicAssumptions := c.Assumptions`). -/
def ofPublic {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : FormalCircuit F Input Output) :
    TopLevelCircuit F Input unit Output where
  base := c.base.comap (fun x => x.1) fun env env' x h => by
    simp_all only [circuit_norm, Prod.mk.injEq]
  PublicAssumptions := c.Assumptions
  Spec := fun pub _ out => c.Spec pub out
  soundness := by
    intro offset env input_var ⟨pub, u⟩ h_eval h_pub h_holds
    rw [CircuitType.eval_var_provablePair, Prod.mk.injEq] at h_eval
    obtain ⟨h_eval_pub, -⟩ := h_eval
    exact c.soundness offset env input_var.1 pub h_eval_pub h_pub h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, u⟩ h_eval ⟨h_pub, _⟩
    rw [CircuitType.eval_var_provablePair_prover, Prod.mk.injEq] at h_eval
    obtain ⟨h_eval_pub, -⟩ := h_eval
    exact ⟨c.completeness offset env input_var.1 h_env pub h_eval_pub h_pub, trivial⟩

/-- Wrap a `FormalCircuit` with all inputs private. Requires proving that `c.Assumptions`
    holds unconditionally on private inputs (since the verifier cannot check them). -/
def ofPrivate {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : FormalCircuit F Input Output)
    (hAssump : ∀ prv, c.Assumptions prv := by intros; trivial) :
    TopLevelCircuit F unit Input Output where
  base := c.base.comap (fun x => x.2) fun env env' x h => by
    simp_all only [circuit_norm, Prod.mk.injEq]
  Spec := fun _ prv out => c.Spec prv out
  soundness := by
    intro offset env input_var ⟨u, prv⟩ h_eval _ h_holds
    rw [CircuitType.eval_var_provablePair, Prod.mk.injEq] at h_eval
    obtain ⟨-, h_eval_prv⟩ := h_eval
    exact c.soundness offset env input_var.2 prv h_eval_prv (hAssump prv) h_holds
  completeness := by
    intro offset env input_var h_env ⟨u, prv⟩ h_eval _
    rw [CircuitType.eval_var_provablePair_prover, Prod.mk.injEq] at h_eval
    obtain ⟨-, h_eval_prv⟩ := h_eval
    exact ⟨c.completeness offset env input_var.2 h_env prv h_eval_prv (hAssump prv), trivial⟩

/-- Wrap a `FormalCircuit` over `ProvablePair Pub Prv`. Requires showing that
    `c.Assumptions` follows from `PublicAssumptions` on `Pub` alone. -/
def ofSplit {F : Type} [FiniteField F] {Pub Prv Output : TypeMap}
    [ProvableType Pub] [ProvableType Prv] [ProvableType Output]
    (c : FormalCircuit F (ProvablePair Pub Prv) Output)
    (PublicAssumptions : Pub F → Prop := fun _ => True)
    (hAssump : ∀ pub prv, PublicAssumptions pub → c.Assumptions (pub, prv) := by intros; trivial) :
    TopLevelCircuit F Pub Prv Output where
  base := c.base
  PublicAssumptions := PublicAssumptions
  Spec := fun pub prv out => c.Spec (pub, prv) out
  soundness := by
    intro offset env input_var ⟨pub, prv⟩ h_eval h_pub h_holds
    exact c.soundness offset env input_var (pub, prv) h_eval (hAssump pub prv h_pub) h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, prv⟩ h_eval ⟨h_pub, _⟩
    exact ⟨c.completeness offset env input_var h_env (pub, prv) h_eval (hAssump pub prv h_pub),
      trivial⟩

/-! ### `GeneralFormalCircuit` constructors -/

/-- Wrap a `GeneralFormalCircuit` with all inputs public, preserving `c.ProverAssumptions`
    in `ProverAssumptions`. Requires showing that `c.Assumptions` depends only on `Pub`
    (not on `ProverData`). -/
def ofGeneralPublic {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : GeneralFormalCircuit F Input Output)
    (PublicAssumptions : Input F → Prop := fun _ => True)
    (hAssump : ∀ pub data, PublicAssumptions pub → c.Assumptions pub data := by intros; trivial) :
    TopLevelCircuit F Input unit Output where
  base := c.base.comap (fun x => x.1) fun env env' x h => by
    simp_all only [circuit_norm, Prod.mk.injEq]
  PublicAssumptions := PublicAssumptions
  ProverAssumptions := fun pub _ => ∀ data hint, c.ProverAssumptions pub data hint
  Spec := fun pub _ out => ∃ data, c.Spec pub out data
  soundness := by
    intro offset env input_var ⟨pub, u⟩ h_eval h_pub h_holds
    rw [CircuitType.eval_var_provablePair, Prod.mk.injEq] at h_eval
    obtain ⟨h_eval_pub, -⟩ := h_eval
    have ⟨h_spec, h_req⟩ :=
      c.soundness offset env input_var.1 pub h_eval_pub (hAssump pub env.data h_pub) h_holds
    exact ⟨⟨env.data, h_spec⟩, h_req⟩
  completeness := by
    intro offset env input_var h_env ⟨pub, u⟩ h_eval ⟨_, h_prover⟩
    rw [CircuitType.eval_var_provablePair_prover, Prod.mk.injEq] at h_eval
    obtain ⟨h_eval_pub, -⟩ := h_eval
    have ⟨h_comp, _⟩ :=
      c.completeness offset env input_var.1 h_env pub h_eval_pub (h_prover env.data env.hint)
    exact ⟨h_comp, trivial⟩

/-- Wrap a `GeneralFormalCircuit` with all inputs private, preserving `c.ProverAssumptions`
    in `ProverAssumptions`. Requires showing that `c.Assumptions` holds unconditionally
    (without assuming anything on `Prv` or `ProverData`). -/
def ofGeneralPrivate {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : GeneralFormalCircuit F Input Output)
    (hAssump : ∀ prv data, c.Assumptions prv data := by intros; trivial) :
    TopLevelCircuit F unit Input Output where
  base := c.base.comap (fun x => x.2) fun env env' x h => by
    simp_all only [circuit_norm, Prod.mk.injEq]
  ProverAssumptions := fun _ prv => ∀ data hint, c.ProverAssumptions prv data hint
  Spec := fun _ prv out => ∃ data, c.Spec prv out data
  soundness := by
    intro offset env input_var ⟨u, prv⟩ h_eval _ h_holds
    rw [CircuitType.eval_var_provablePair, Prod.mk.injEq] at h_eval
    obtain ⟨-, h_eval_prv⟩ := h_eval
    have ⟨h_spec, h_req⟩ :=
      c.soundness offset env input_var.2 prv h_eval_prv (hAssump prv env.data) h_holds
    exact ⟨⟨env.data, h_spec⟩, h_req⟩
  completeness := by
    intro offset env input_var h_env ⟨u, prv⟩ h_eval ⟨_, h_prover⟩
    rw [CircuitType.eval_var_provablePair_prover, Prod.mk.injEq] at h_eval
    obtain ⟨-, h_eval_prv⟩ := h_eval
    have ⟨h_comp, _⟩ :=
      c.completeness offset env input_var.2 h_env prv h_eval_prv (h_prover env.data env.hint)
    exact ⟨h_comp, trivial⟩

/-- Wrap a `GeneralFormalCircuit` over `ProvablePair Pub Prv`, preserving
    `c.ProverAssumptions` in `ProverAssumptions`. Requires showing that `c.Assumptions`
    depends only on `Pub` (not on `Prv` or `ProverData`). -/
def ofGeneralSplit {F : Type} [FiniteField F] {Pub Prv Output : TypeMap}
    [ProvableType Pub] [ProvableType Prv] [ProvableType Output]
    (c : GeneralFormalCircuit F (ProvablePair Pub Prv) Output)
    (PublicAssumptions : Pub F → Prop := fun _ => True)
    (hAssump : ∀ pub prv data, PublicAssumptions pub → c.Assumptions (pub, prv) data := by
      intros; trivial) :
    TopLevelCircuit F Pub Prv Output where
  base := c.base
  PublicAssumptions := PublicAssumptions
  ProverAssumptions := fun pub prv => ∀ data hint, c.ProverAssumptions (pub, prv) data hint
  Spec := fun pub prv out => ∃ data, c.Spec (pub, prv) out data
  soundness := by
    intro offset env input_var ⟨pub, prv⟩ h_eval h_pub h_holds
    have ⟨h_spec, h_req⟩ :=
      c.soundness offset env input_var (pub, prv) h_eval (hAssump pub prv env.data h_pub) h_holds
    exact ⟨⟨env.data, h_spec⟩, h_req⟩
  completeness := by
    intro offset env input_var h_env ⟨pub, prv⟩ h_eval ⟨_, h_prover⟩
    have ⟨h_comp, _⟩ :=
      c.completeness offset env input_var h_env (pub, prv) h_eval (h_prover env.data env.hint)
    exact ⟨h_comp, trivial⟩

/-! ### `FormalAssertion` constructors -/

/-- Wrap a `FormalAssertion` with all inputs public (`Output := unit`,
    `ProverAssumptions` includes `c.Spec`). -/
def ofAssertionPublic {F : Type} [FiniteField F] {Input : TypeMap} [ProvableType Input]
    (c : FormalAssertion F Input) :
    TopLevelCircuit F Input unit unit where
  base := c.base.comap (fun x => x.1) fun env env' x h => by
    simp_all only [circuit_norm, Prod.mk.injEq]
  PublicAssumptions := c.Assumptions
  ProverAssumptions := fun pub _ => c.Spec pub
  Spec := fun pub _ _ => c.Spec pub
  soundness := by
    intro offset env input_var ⟨pub, u⟩ h_eval h_pub h_holds
    rw [CircuitType.eval_var_provablePair, Prod.mk.injEq] at h_eval
    obtain ⟨h_eval_pub, -⟩ := h_eval
    exact c.soundness offset env input_var.1 pub h_eval_pub h_pub h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, u⟩ h_eval ⟨h_pub, h_spec⟩
    rw [CircuitType.eval_var_provablePair_prover, Prod.mk.injEq] at h_eval
    obtain ⟨h_eval_pub, -⟩ := h_eval
    exact ⟨c.completeness offset env input_var.1 h_env pub h_eval_pub h_pub h_spec, trivial⟩

/-- Wrap a `FormalAssertion` with all inputs private (`Output := unit`,
    `ProverAssumptions` includes `c.Spec`). Requires proving `c.Assumptions`
    unconditionally on private inputs. -/
def ofAssertionPrivate {F : Type} [FiniteField F] {Input : TypeMap} [ProvableType Input]
    (c : FormalAssertion F Input)
    (hAssump : ∀ prv, c.Assumptions prv := by intros; trivial) :
    TopLevelCircuit F unit Input unit where
  base := c.base.comap (fun x => x.2) fun env env' x h => by
    simp_all only [circuit_norm, Prod.mk.injEq]
  ProverAssumptions := fun _ prv => c.Spec prv
  Spec := fun _ prv _ => c.Spec prv
  soundness := by
    intro offset env input_var ⟨u, prv⟩ h_eval _ h_holds
    rw [CircuitType.eval_var_provablePair, Prod.mk.injEq] at h_eval
    obtain ⟨-, h_eval_prv⟩ := h_eval
    exact c.soundness offset env input_var.2 prv h_eval_prv (hAssump prv) h_holds
  completeness := by
    intro offset env input_var h_env ⟨u, prv⟩ h_eval ⟨_, h_spec⟩
    rw [CircuitType.eval_var_provablePair_prover, Prod.mk.injEq] at h_eval
    obtain ⟨-, h_eval_prv⟩ := h_eval
    exact ⟨c.completeness offset env input_var.2 h_env prv h_eval_prv (hAssump prv) h_spec,
      trivial⟩

/-- Wrap a `FormalAssertion` over `ProvablePair Pub Prv` (`Output := unit`,
    `ProverAssumptions` includes `c.Spec`). Requires showing that `c.Assumptions`
    follows from `PublicAssumptions` on `Pub` alone. -/
def ofAssertionSplit {F : Type} [FiniteField F] {Pub Prv : TypeMap}
    [ProvableType Pub] [ProvableType Prv]
    (c : FormalAssertion F (ProvablePair Pub Prv))
    (PublicAssumptions : Pub F → Prop := fun _ => True)
    (hAssump : ∀ pub prv, PublicAssumptions pub → c.Assumptions (pub, prv) := by intros; trivial) :
    TopLevelCircuit F Pub Prv unit where
  base := c.base
  PublicAssumptions := PublicAssumptions
  ProverAssumptions := fun pub prv => c.Spec (pub, prv)
  Spec := fun pub prv _ => c.Spec (pub, prv)
  soundness := by
    intro offset env input_var ⟨pub, prv⟩ h_eval h_pub h_holds
    exact c.soundness offset env input_var (pub, prv) h_eval (hAssump pub prv h_pub) h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, prv⟩ h_eval ⟨h_pub, h_spec⟩
    exact ⟨c.completeness offset env input_var h_env (pub, prv) h_eval (hAssump pub prv h_pub)
      h_spec, trivial⟩

/-! ### Unfolding under a projection

`circuit_norm` rewrites a projection of a wrapped circuit, such as `(ofPublic c).Spec pub u out`
or `(ofPublic c).base`, to the value that the constructor gives the field. The rewrite unfolds the
constructor under the projection, so it does not depend on the proof passed as `hAssump`. It is
definitional, so `dsimp only [circuit_norm]` performs it too, also in a dependent position such
as the length of a `Vector`. On the instance path, `(ofPublic c).elaborated.localLength x`,
`simp` does not visit the instance argument, so a second step rewrites the wrapped circuit there.

Only `circuit_norm` does this. The constructors are ordinary definitions: plain `simp` and
`dsimp` leave a projection of a wrapped circuit as it is, and a simp rule whose left side is such
a projection fires as stated. A wrapped circuit outside a projection stays folded.

The rewrite unfolds only the `of*` constructors. It finds them directly, behind an `abbrev` or
behind a local definition such as `let top := ofPublic c`. A field of a `TopLevelCircuit` defined
directly stays as it is, and so does a field of a `def` that names a wrapped circuit.
`simp only [circuit_norm, top]` unfolds such a `def top` in the `main` argument of
`top.elaborated.localLength x` and not in its instance argument. The term reduces after
`unfold top`, or if `top` is an `abbrev`. `reduceOfProj?` lists the nine constructors and unfolds
no constructor outside that list. -/

open Lean Meta in
/-- If `e` is a projection of a `TopLevelCircuit` built by one of the `of*` constructors,
possibly behind an `abbrev` or a local definition, the value that the constructor gives the field.
The constructor is unfolded under the projection, so no proof passed as `hAssump` is unified. -/
private meta def reduceOfProj? (e : Expr) : MetaM (Option Expr) := do
  let .const projName _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? projName | return none
  let self ← whnfR (e.getArg! info.numParams)
  let .const ctor _ := self.getAppFn | return none
  unless [``ofPublic, ``ofPrivate, ``ofSplit, ``ofGeneralPublic, ``ofGeneralPrivate,
      ``ofGeneralSplit, ``ofAssertionPublic, ``ofAssertionPrivate,
      ``ofAssertionSplit].contains ctor do
    return none
  let some self ← withDefault <| unfoldDefinition? self | return none
  reduceProj? (mkProj ``TopLevelCircuit info.i self)

open Lean Meta Simp in
/-- Reduce a projection of a wrapped circuit to the value that the constructor gives the field. -/
private meta def projSimproc (e : Expr) : SimpM DStep := do
  let some e ← reduceOfProj? e | return .continue
  return .visit e

open Lean Meta Simp in
/-- Reduce the wrapped circuit in the instance argument `(ofPublic c).base.elaborated` of an
`ElaboratedCircuit` projection, such as `(ofPublic c).elaborated.localLength x`. The instance
argument depends on the `main` argument, so `simp` does not visit it, and `projSimproc` alone
leaves it unreduced. `simp` passes the projection without further arguments, so the instance is
the last argument of `e`. -/
private meta def elaboratedSimproc (e : Expr) : SimpM DStep := do
  let inst := e.appArg!
  unless inst.isAppOf ``FormalCircuitBase.elaborated do return .continue
  let some base ← reduceOfProj? inst.appArg! | return .continue
  return .visit (mkApp e.appFn! (mkApp inst.appFn! base))

/-- Reduce the `Spec` of a wrapped circuit to the value that its constructor gives. -/
dsimproc [circuit_norm] specReduce (TopLevelCircuit.Spec _) := projSimproc
/-- Reduce the `PublicAssumptions` of a wrapped circuit to the value that its constructor gives. -/
dsimproc [circuit_norm] publicAssumptionsReduce (TopLevelCircuit.PublicAssumptions _) :=
  projSimproc
/-- Reduce the `ProverAssumptions` of a wrapped circuit to the value that its constructor gives. -/
dsimproc [circuit_norm] proverAssumptionsReduce (TopLevelCircuit.ProverAssumptions _) :=
  projSimproc
/-- Reduce the `base` of a wrapped circuit to the value that its constructor gives. -/
dsimproc [circuit_norm] baseReduce (TopLevelCircuit.base _) := projSimproc
/-- Reduce the wrapped circuit in the instance argument of `ElaboratedCircuit.localLength`. -/
dsimproc [circuit_norm] elaboratedLocalLengthReduce
    (@ElaboratedCircuit.localLength _ _ _ _ _ _ _ (_ : ElaboratedCircuit _ _ _ _)) :=
    elaboratedSimproc
/-- Reduce the wrapped circuit in the instance argument of `ElaboratedCircuit.output`. -/
dsimproc [circuit_norm] elaboratedOutputReduce
    (@ElaboratedCircuit.output _ _ _ _ _ _ _ (_ : ElaboratedCircuit _ _ _ _)) :=
    elaboratedSimproc
/-- Reduce the wrapped circuit in the instance argument of
`ElaboratedCircuit.channelsWithGuarantees`. -/
dsimproc [circuit_norm] elaboratedChannelsWithGuaranteesReduce
    (@ElaboratedCircuit.channelsWithGuarantees _ _ _ _ _ _ _ (_ : ElaboratedCircuit _ _ _ _)) :=
    elaboratedSimproc

end TopLevelCircuit

end Clean
