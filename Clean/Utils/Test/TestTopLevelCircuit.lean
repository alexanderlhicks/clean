module

public import Clean.Circuit.TopLevel

@[expose] public section

/-!
# Tests for the `TopLevelCircuit` constructors

`Clean.Circuit.TopLevel` defines the `of*` constructors. The `rfl` tests fix the fields of each
constructor and hold only if that module exposes the bodies. The other tests check that
`simp only [circuit_norm]` reduces `base.comap proj h` and the wrapped circuits to the gadget,
that it leaves other `TopLevelCircuit`s and a wrapped circuit outside a projection unchanged,
and that plain `simp` does not perform this reduction.
-/

open Clean

namespace TestTopLevelCircuit

section
variable {F : Type} [FiniteField F] {Input Pub Prv Output : TypeMap}
  [ProvableType Input] [ProvableType Pub] [ProvableType Prv] [ProvableType Output]

/-! ## `FormalCircuit` wrappers -/

-- `ofPublic` reads the gadget input from the public input
example (c : FormalCircuit F Input Output) (x : Var (ProvablePair Input unit) F)
    (pub : Input F) (u : unit F) (out : Output F) :
    (TopLevelCircuit.ofPublic c).main x = c.main x.1 ∧
      (TopLevelCircuit.ofPublic c).PublicAssumptions pub = c.Assumptions pub ∧
      (TopLevelCircuit.ofPublic c).ProverAssumptions pub u = True ∧
      (TopLevelCircuit.ofPublic c).Spec pub u out = c.Spec pub out :=
  ⟨rfl, rfl, rfl, rfl⟩

-- `ofPrivate` reads the gadget input from the private input and assumes nothing public
example (c : FormalCircuit F Input Output) (h) (x : Var (ProvablePair unit Input) F)
    (u : unit F) (prv : Input F) (out : Output F) :
    (TopLevelCircuit.ofPrivate c h).main x = c.main x.2 ∧
      (TopLevelCircuit.ofPrivate c h).PublicAssumptions u = True ∧
      (TopLevelCircuit.ofPrivate c h).ProverAssumptions u prv = True ∧
      (TopLevelCircuit.ofPrivate c h).Spec u prv out = c.Spec prv out :=
  ⟨rfl, rfl, rfl, rfl⟩

-- `ofSplit` keeps the gadget and takes the public assumptions as an argument
example (c : FormalCircuit F (ProvablePair Pub Prv) Output) (A : Pub F → Prop) (h)
    (x : Var (ProvablePair Pub Prv) F) (pub : Pub F) (prv : Prv F) (out : Output F) :
    (TopLevelCircuit.ofSplit c A h).main x = c.main x ∧
      (TopLevelCircuit.ofSplit c A h).PublicAssumptions pub = A pub ∧
      (TopLevelCircuit.ofSplit c A h).ProverAssumptions pub prv = True ∧
      (TopLevelCircuit.ofSplit c A h).Spec pub prv out = c.Spec (pub, prv) out :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## `GeneralFormalCircuit` wrappers -/

-- `ofGeneralPublic` keeps the gadget's prover assumptions for every prover data and hint
example (c : GeneralFormalCircuit F Input Output) (A : Input F → Prop) (h)
    (x : Var (ProvablePair Input unit) F) (pub : Input F) (u : unit F) (out : Output F) :
    (TopLevelCircuit.ofGeneralPublic c A h).main x = c.main x.1 ∧
      (TopLevelCircuit.ofGeneralPublic c A h).PublicAssumptions pub = A pub ∧
      (TopLevelCircuit.ofGeneralPublic c A h).ProverAssumptions pub u =
        (∀ data hint, c.ProverAssumptions pub data hint) ∧
      (TopLevelCircuit.ofGeneralPublic c A h).Spec pub u out = ∃ data, c.Spec pub out data :=
  ⟨rfl, rfl, rfl, rfl⟩

-- `ofGeneralPrivate` reads the gadget input from the private input
example (c : GeneralFormalCircuit F Input Output) (h) (x : Var (ProvablePair unit Input) F)
    (u : unit F) (prv : Input F) (out : Output F) :
    (TopLevelCircuit.ofGeneralPrivate c h).main x = c.main x.2 ∧
      (TopLevelCircuit.ofGeneralPrivate c h).PublicAssumptions u = True ∧
      (TopLevelCircuit.ofGeneralPrivate c h).ProverAssumptions u prv =
        (∀ data hint, c.ProverAssumptions prv data hint) ∧
      (TopLevelCircuit.ofGeneralPrivate c h).Spec u prv out = ∃ data, c.Spec prv out data :=
  ⟨rfl, rfl, rfl, rfl⟩

-- `ofGeneralSplit` keeps the gadget and takes the public assumptions as an argument
example (c : GeneralFormalCircuit F (ProvablePair Pub Prv) Output) (A : Pub F → Prop) (h)
    (x : Var (ProvablePair Pub Prv) F) (pub : Pub F) (prv : Prv F) (out : Output F) :
    (TopLevelCircuit.ofGeneralSplit c A h).main x = c.main x ∧
      (TopLevelCircuit.ofGeneralSplit c A h).PublicAssumptions pub = A pub ∧
      (TopLevelCircuit.ofGeneralSplit c A h).ProverAssumptions pub prv =
        (∀ data hint, c.ProverAssumptions (pub, prv) data hint) ∧
      (TopLevelCircuit.ofGeneralSplit c A h).Spec pub prv out =
        ∃ data, c.Spec (pub, prv) out data :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## `FormalAssertion` wrappers -/

-- `ofAssertionPublic` asks the honest prover for the assertion's spec
example (c : FormalAssertion F Input) (x : Var (ProvablePair Input unit) F)
    (pub : Input F) (u : unit F) (out : unit F) :
    (TopLevelCircuit.ofAssertionPublic c).main x = c.main x.1 ∧
      (TopLevelCircuit.ofAssertionPublic c).PublicAssumptions pub = c.Assumptions pub ∧
      (TopLevelCircuit.ofAssertionPublic c).ProverAssumptions pub u = c.Spec pub ∧
      (TopLevelCircuit.ofAssertionPublic c).Spec pub u out = c.Spec pub :=
  ⟨rfl, rfl, rfl, rfl⟩

-- `ofAssertionPrivate` reads the assertion input from the private input
example (c : FormalAssertion F Input) (h) (x : Var (ProvablePair unit Input) F)
    (u : unit F) (prv : Input F) (out : unit F) :
    (TopLevelCircuit.ofAssertionPrivate c h).main x = c.main x.2 ∧
      (TopLevelCircuit.ofAssertionPrivate c h).PublicAssumptions u = True ∧
      (TopLevelCircuit.ofAssertionPrivate c h).ProverAssumptions u prv = c.Spec prv ∧
      (TopLevelCircuit.ofAssertionPrivate c h).Spec u prv out = c.Spec prv :=
  ⟨rfl, rfl, rfl, rfl⟩

-- `ofAssertionSplit` keeps the assertion and takes the public assumptions as an argument
example (c : FormalAssertion F (ProvablePair Pub Prv)) (A : Pub F → Prop) (h)
    (x : Var (ProvablePair Pub Prv) F) (pub : Pub F) (prv : Prv F) (out : unit F) :
    (TopLevelCircuit.ofAssertionSplit c A h).main x = c.main x ∧
      (TopLevelCircuit.ofAssertionSplit c A h).PublicAssumptions pub = A pub ∧
      (TopLevelCircuit.ofAssertionSplit c A h).ProverAssumptions pub prv = c.Spec (pub, prv) ∧
      (TopLevelCircuit.ofAssertionSplit c A h).Spec pub prv out = c.Spec (pub, prv) :=
  ⟨rfl, rfl, rfl, rfl⟩

end

/-! ## Normal form under `circuit_norm`

`simp only [circuit_norm]` rewrites each field of a wrapped circuit to the field of the gadget.
These tests fail if a constructor stops unfolding under a projection, or if `circuit_norm` loses
a lemma about `FormalCircuitBase.comap`. -/

section
variable {F : Type} [FiniteField F] {Input Pub Prv Output : TypeMap}
  [ProvableType Input] [ProvableType Pub] [ProvableType Prv] [ProvableType Output]

/-! ### Data of `FormalCircuitBase.comap`

`simp only [circuit_norm]` rewrites each datum of `base.comap proj h` to the datum of `base` at
`proj x`, for any `proj`. -/

-- the data of `base.comap proj h` at `x` are the data of `base` at `proj x`
example {Input' : TypeMap} [ProvableType Input'] (base : FormalCircuitBase F Input Output)
    (proj : Var Input' F → Var Input F) (h) (x : Var Input' F) (n : ℕ) :
    (base.comap proj h).main x = base.main (proj x) ∧
      (base.comap proj h).localLength x = base.localLength (proj x) ∧
      (base.comap proj h).output x n = base.output (proj x) n ∧
      (base.comap proj h).exposedChannels x n = base.exposedChannels (proj x) n ∧
      (base.comap proj h).elaborated.localLength x = base.elaborated.localLength (proj x) ∧
      (base.comap proj h).elaborated.output x n = base.elaborated.output (proj x) n := by
  simp only [circuit_norm]

-- the name and the channels of `base.comap proj h` are those of `base`
example {Input' : TypeMap} [ProvableType Input'] (base : FormalCircuitBase F Input Output)
    (proj : Var Input' F → Var Input F) (h) :
    (base.comap proj h).name = base.name ∧
      (base.comap proj h).channelsWithGuarantees = base.channelsWithGuarantees ∧
      (base.comap proj h).channelsWithRequirements = base.channelsWithRequirements ∧
      (base.comap proj h).elaborated.channelsWithGuarantees =
        base.elaborated.channelsWithGuarantees := by
  simp only [circuit_norm]

/-! ### Fields of the constructors

`simp only [circuit_norm]` alone proves that `main`, `PublicAssumptions`, `ProverAssumptions`
and `Spec` of each wrapped circuit are the values of the `rfl` tests above. -/

-- `circuit_norm` reduces the fields of `ofPublic c` to the fields of `c`
example (c : FormalCircuit F Input Output) (x : Var (ProvablePair Input unit) F)
    (pub : Input F) (u : unit F) (out : Output F) :
    (TopLevelCircuit.ofPublic c).main x = c.main x.1 ∧
      ((TopLevelCircuit.ofPublic c).PublicAssumptions pub ↔ c.Assumptions pub) ∧
      (TopLevelCircuit.ofPublic c).ProverAssumptions pub u ∧
      ((TopLevelCircuit.ofPublic c).Spec pub u out ↔ c.Spec pub out) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofPrivate c h` to the fields of `c`
example (c : FormalCircuit F Input Output) (h) (x : Var (ProvablePair unit Input) F)
    (u : unit F) (prv : Input F) (out : Output F) :
    (TopLevelCircuit.ofPrivate c h).main x = c.main x.2 ∧
      (TopLevelCircuit.ofPrivate c h).PublicAssumptions u ∧
      (TopLevelCircuit.ofPrivate c h).ProverAssumptions u prv ∧
      ((TopLevelCircuit.ofPrivate c h).Spec u prv out ↔ c.Spec prv out) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofSplit c A h` to `A` and the fields of `c`
example (c : FormalCircuit F (ProvablePair Pub Prv) Output) (A : Pub F → Prop) (h)
    (x : Var (ProvablePair Pub Prv) F) (pub : Pub F) (prv : Prv F) (out : Output F) :
    (TopLevelCircuit.ofSplit c A h).main x = c.main x ∧
      ((TopLevelCircuit.ofSplit c A h).PublicAssumptions pub ↔ A pub) ∧
      (TopLevelCircuit.ofSplit c A h).ProverAssumptions pub prv ∧
      ((TopLevelCircuit.ofSplit c A h).Spec pub prv out ↔ c.Spec (pub, prv) out) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofGeneralPublic c A h` to `A` and the fields of `c`
example (c : GeneralFormalCircuit F Input Output) (A : Input F → Prop) (h)
    (x : Var (ProvablePair Input unit) F) (pub : Input F) (u : unit F) (out : Output F) :
    (TopLevelCircuit.ofGeneralPublic c A h).main x = c.main x.1 ∧
      ((TopLevelCircuit.ofGeneralPublic c A h).PublicAssumptions pub ↔ A pub) ∧
      ((TopLevelCircuit.ofGeneralPublic c A h).ProverAssumptions pub u ↔
        ∀ data hint, c.ProverAssumptions pub data hint) ∧
      ((TopLevelCircuit.ofGeneralPublic c A h).Spec pub u out ↔ ∃ data, c.Spec pub out data) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofGeneralPrivate c h` to the fields of `c`
example (c : GeneralFormalCircuit F Input Output) (h) (x : Var (ProvablePair unit Input) F)
    (u : unit F) (prv : Input F) (out : Output F) :
    (TopLevelCircuit.ofGeneralPrivate c h).main x = c.main x.2 ∧
      (TopLevelCircuit.ofGeneralPrivate c h).PublicAssumptions u ∧
      ((TopLevelCircuit.ofGeneralPrivate c h).ProverAssumptions u prv ↔
        ∀ data hint, c.ProverAssumptions prv data hint) ∧
      ((TopLevelCircuit.ofGeneralPrivate c h).Spec u prv out ↔ ∃ data, c.Spec prv out data) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofGeneralSplit c A h` to `A` and the fields of `c`
example (c : GeneralFormalCircuit F (ProvablePair Pub Prv) Output) (A : Pub F → Prop) (h)
    (x : Var (ProvablePair Pub Prv) F) (pub : Pub F) (prv : Prv F) (out : Output F) :
    (TopLevelCircuit.ofGeneralSplit c A h).main x = c.main x ∧
      ((TopLevelCircuit.ofGeneralSplit c A h).PublicAssumptions pub ↔ A pub) ∧
      ((TopLevelCircuit.ofGeneralSplit c A h).ProverAssumptions pub prv ↔
        ∀ data hint, c.ProverAssumptions (pub, prv) data hint) ∧
      ((TopLevelCircuit.ofGeneralSplit c A h).Spec pub prv out ↔
        ∃ data, c.Spec (pub, prv) out data) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofAssertionPublic c` to the fields of `c`
example (c : FormalAssertion F Input) (x : Var (ProvablePair Input unit) F)
    (pub : Input F) (u : unit F) (out : unit F) :
    (TopLevelCircuit.ofAssertionPublic c).main x = c.main x.1 ∧
      ((TopLevelCircuit.ofAssertionPublic c).PublicAssumptions pub ↔ c.Assumptions pub) ∧
      ((TopLevelCircuit.ofAssertionPublic c).ProverAssumptions pub u ↔ c.Spec pub) ∧
      ((TopLevelCircuit.ofAssertionPublic c).Spec pub u out ↔ c.Spec pub) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofAssertionPrivate c h` to the fields of `c`
example (c : FormalAssertion F Input) (h) (x : Var (ProvablePair unit Input) F)
    (u : unit F) (prv : Input F) (out : unit F) :
    (TopLevelCircuit.ofAssertionPrivate c h).main x = c.main x.2 ∧
      (TopLevelCircuit.ofAssertionPrivate c h).PublicAssumptions u ∧
      ((TopLevelCircuit.ofAssertionPrivate c h).ProverAssumptions u prv ↔ c.Spec prv) ∧
      ((TopLevelCircuit.ofAssertionPrivate c h).Spec u prv out ↔ c.Spec prv) := by
  simp only [circuit_norm]

-- `circuit_norm` reduces the fields of `ofAssertionSplit c A h` to `A` and the fields of `c`
example (c : FormalAssertion F (ProvablePair Pub Prv)) (A : Pub F → Prop) (h)
    (x : Var (ProvablePair Pub Prv) F) (pub : Pub F) (prv : Prv F) (out : unit F) :
    (TopLevelCircuit.ofAssertionSplit c A h).main x = c.main x ∧
      ((TopLevelCircuit.ofAssertionSplit c A h).PublicAssumptions pub ↔ A pub) ∧
      ((TopLevelCircuit.ofAssertionSplit c A h).ProverAssumptions pub prv ↔ c.Spec (pub, prv)) ∧
      ((TopLevelCircuit.ofAssertionSplit c A h).Spec pub prv out ↔ c.Spec (pub, prv)) := by
  simp only [circuit_norm]

/-! ### Elaborated data

`circuit_norm` reads the local length, the output, the name and the channel data of a wrapped
circuit from the gadget at the projected input. A term on the accessor path
(`top.localLength x`) stays on it, and a term on the instance path
(`top.elaborated.localLength x`) stays on that path. -/

-- `circuit_norm` reads the local length and the output of `ofPublic c` from `c` at the public part
example (c : FormalCircuit F Input Output) (x : Var (ProvablePair Input unit) F) (n : ℕ) :
    (TopLevelCircuit.ofPublic c).localLength x = c.localLength x.1 ∧
      (TopLevelCircuit.ofPublic c).output x n = c.output x.1 n ∧
      (TopLevelCircuit.ofPublic c).elaborated.localLength x = c.elaborated.localLength x.1 ∧
      (TopLevelCircuit.ofPublic c).elaborated.output x n = c.elaborated.output x.1 n := by
  simp only [circuit_norm]

-- on a literal pair input, `circuit_norm` reads the data of `ofPrivate c h` from `c` at `prv`
example (c : FormalCircuit F Input Output) (h) (pub : Var unit F) (prv : Var Input F) (n : ℕ) :
    (TopLevelCircuit.ofPrivate c h).main (pub, prv) = c.main prv ∧
      (TopLevelCircuit.ofPrivate c h).localLength (pub, prv) = c.localLength prv ∧
      (TopLevelCircuit.ofPrivate c h).output (pub, prv) n = c.output prv n := by
  simp only [circuit_norm]

-- `circuit_norm` reads the local length and the output of `ofSplit c A h` from `c` at `x`
example (c : FormalCircuit F (ProvablePair Pub Prv) Output) (A : Pub F → Prop) (h)
    (x : Var (ProvablePair Pub Prv) F) (n : ℕ) :
    (TopLevelCircuit.ofSplit c A h).localLength x = c.localLength x ∧
      (TopLevelCircuit.ofSplit c A h).output x n = c.output x n := by
  simp only [circuit_norm]

-- the name and the channel data of a wrapped circuit are those of the gadget
example (c : FormalCircuit F Input Output) (x : Var (ProvablePair Input unit) F) (n : ℕ) :
    (TopLevelCircuit.ofPublic c).name = c.name ∧
      (TopLevelCircuit.ofPublic c).exposedChannels x n = c.exposedChannels x.1 n ∧
      (TopLevelCircuit.ofPublic c).channelsWithGuarantees = c.channelsWithGuarantees ∧
      (TopLevelCircuit.ofPublic c).channelsWithRequirements = c.channelsWithRequirements ∧
      (TopLevelCircuit.ofPublic c).elaborated.channelsWithGuarantees =
        c.elaborated.channelsWithGuarantees := by
  simp only [circuit_norm]

-- `dsimp only [circuit_norm]` rewrites `(ofPrivate c h).main x` in the length of `v`. In such a
-- dependent position `simp` does only rewrites that `dsimp` can do: the reduction of
-- `(ofPrivate c h).base` and `comap_main`.
example (c : FormalCircuit F Input Output) (h) (x : Var (ProvablePair unit Input) F) (n : ℕ)
    (Q : ∀ k, Vector F k → ℕ)
    (v : Vector F (((TopLevelCircuit.ofPrivate c h).main x).localLength n)) :
    Q _ v = Q ((c.main x.2).localLength n) v := by
  dsimp only [circuit_norm]

/-! ### Wrapped circuit outside a projection

A wrapped circuit passed whole to a predicate or to an equation stays folded, under
`circuit_norm` and under plain `simp`. A bare `base` and an unapplied `main` are projections,
and `circuit_norm` rewrites them to `comap` of the gadget, which then stays folded. -/

-- `circuit_norm` leaves a wrapped circuit that is not under a projection unchanged
example (c : FormalCircuit F Input Output) (P : TopLevelCircuit F Input unit Output → Prop)
    (h : P (TopLevelCircuit.ofPublic c)) : P (TopLevelCircuit.ofPublic c) := by
  fail_if_success simp only [circuit_norm]
  exact h

-- `circuit_norm` leaves an equation between two wrapped circuits unchanged
example (c c' : FormalCircuit F Input Output)
    (h : TopLevelCircuit.ofPublic c = TopLevelCircuit.ofPublic c') :
    TopLevelCircuit.ofPublic c = TopLevelCircuit.ofPublic c' := by
  fail_if_success simp only [circuit_norm] at h
  exact h

-- plain `simp` leaves an equation between two wrapped circuits unchanged
example (c c' : FormalCircuit F Input Output)
    (h : TopLevelCircuit.ofPublic c = TopLevelCircuit.ofPublic c') :
    TopLevelCircuit.ofPublic c = TopLevelCircuit.ofPublic c' := by
  fail_if_success simp at h
  exact h

-- `circuit_norm` rewrites a bare `base` and an unapplied `main` of `ofPublic c` to `comap` of
-- `c`. `generalize_proofs` names the proof argument of `comap`, so that `guard_hyp` can compare
-- the terms syntactically. The binder type is written as in the body of `ofPublic`.
example (c : FormalCircuit F Input Output)
    (P : FormalCircuitBase F (ProvablePair Input unit) Output → Prop)
    (Q : (Var (ProvablePair Input unit) F → Circuit F (Var Output F)) → Prop)
    (hP : P (TopLevelCircuit.ofPublic c).base) (hQ : Q (TopLevelCircuit.ofPublic c).main) :
    True := by
  simp only [circuit_norm] at hP hQ
  generalize_proofs h at hP hQ
  guard_hyp hP :ₛ P (c.base.comap (fun (x : ProvablePair Input unit (Expression F)) => x.1) h)
  guard_hyp hQ :ₛ
    Q (c.base.comap (fun (x : ProvablePair Input unit (Expression F)) => x.1) h).main
  trivial

/-! ### User proofs

A backend soundness theorem concludes `top.Spec pub prv out`. For a wrapped circuit `top`, the
user derives the `Spec` of the gadget with `simp only [circuit_norm] at h`. In each test a
`guard_hyp` line checks that `h` is then syntactically the `Spec` of the gadget, before `exact h`
closes the goal. -/

-- from the `Spec` of `ofPublic c` to the `Spec` of `c`
example (c : FormalCircuit F Input Output) (pub : Input F) (u : unit F) (out : Output F)
    (h : (TopLevelCircuit.ofPublic c).Spec pub u out) : c.Spec pub out := by
  simp only [circuit_norm] at h
  guard_hyp h :ₛ c.Spec pub out
  exact h

-- from the `Spec` of `ofSplit c A hA` to the `Spec` of `c` at the pair
example (c : FormalCircuit F (ProvablePair Pub Prv) Output) (A : Pub F → Prop)
    (hA : ∀ pub prv, A pub → c.Assumptions (pub, prv)) (pub : Pub F) (prv : Prv F)
    (out : Output F) (h : (TopLevelCircuit.ofSplit c A hA).Spec pub prv out) :
    c.Spec (pub, prv) out := by
  simp only [circuit_norm] at h
  guard_hyp h :ₛ c.Spec (pub, prv) out
  exact h

-- from the `Spec` of `ofGeneralPublic c A hA` to the `Spec` of `c` for some prover data
example (c : GeneralFormalCircuit F Input Output) (A : Input F → Prop)
    (hA : ∀ pub data, A pub → c.Assumptions pub data) (pub : Input F) (u : unit F)
    (out : Output F) (h : (TopLevelCircuit.ofGeneralPublic c A hA).Spec pub u out) :
    ∃ data, c.Spec pub out data := by
  simp only [circuit_norm] at h
  guard_hyp h :ₛ ∃ data, c.Spec pub out data
  exact h

/-! ### Default `hAssump` and named wrapped circuits

The reduction does not depend on the proof of `hAssump`. It applies to a wrapped circuit named
by a `def` once the name is unfolded, by `simp` on the accessor path and by `unfold` on the
instance path. It applies to a wrapped circuit named by an `abbrev` or bound by a local
definition without an unfolding step. The gadget `firstPart` stays folded in these tests. -/

/-- A gadget that returns the first part of its input. Its `Assumptions` take the default
value, so the constructors accept it with the default proof of `hAssump`. -/
def firstPart : FormalCircuit F (ProvablePair Pub Prv) Pub where
  main x := pure x.1
  Spec x out := out = x.1
  soundness := by
    intro offset env input_var input h_input _ _
    simp only [circuit_norm] at h_input ⊢
    rw [← h_input]
  completeness := by
    intro offset env input_var h_env input h_input _
    simp only [circuit_norm]

/-- `firstPart` with a public and a private part, built with the default `hAssump`. -/
def firstPartSplit : TopLevelCircuit F Pub Prv Pub := TopLevelCircuit.ofSplit firstPart

/-- `firstPart` with a private input only, built with the default `hAssump`. -/
def firstPartPrivate : TopLevelCircuit F unit (ProvablePair Pub Prv) Pub :=
  TopLevelCircuit.ofPrivate firstPart

/-- `firstPart` with a private input only, named by an `abbrev`. -/
abbrev firstPartPrivateAbbrev : TopLevelCircuit F unit (ProvablePair Pub Prv) Pub :=
  TopLevelCircuit.ofPrivate firstPart

-- the `Spec` of `ofSplit firstPart` reduces with the default proof of `hAssump`
example (pub : Pub F) (prv : Prv F) (out : Pub F) :
    (firstPartSplit (Prv := Prv)).Spec pub prv out ↔
      (firstPart (Prv := Prv)).Spec (pub, prv) out := by
  simp only [circuit_norm, firstPartSplit]

-- the fields of `ofSplit firstPart`, written inline, reduce with the default proof of `hAssump`
example (x : Var (ProvablePair Pub Prv) F) (pub : Pub F) (prv : Prv F) (out : Pub F) :
    (TopLevelCircuit.ofSplit (firstPart (Prv := Prv))).main x = (firstPart (Prv := Prv)).main x ∧
      (TopLevelCircuit.ofSplit (firstPart (Prv := Prv))).PublicAssumptions pub ∧
      (TopLevelCircuit.ofSplit (firstPart (Prv := Prv))).ProverAssumptions pub prv ∧
      ((TopLevelCircuit.ofSplit (firstPart (Prv := Prv))).Spec pub prv out ↔
        (firstPart (Prv := Prv)).Spec (pub, prv) out) := by
  simp only [circuit_norm]

-- the `Spec` of `ofPrivate firstPart`, written inline, reduces with the default proof of `hAssump`
example (u : unit F) (prv : Pub F × Prv F) (out : Pub F) :
    (TopLevelCircuit.ofPrivate (firstPart (Prv := Prv))).Spec u prv out ↔
      (firstPart (Prv := Prv)).Spec prv out := by
  simp only [circuit_norm]

-- the `Spec` of `ofPrivate firstPart` reduces with the default proof of `hAssump`
example (u : unit F) (prv : Pub F × Prv F) (out : Pub F) :
    (firstPartPrivate (Prv := Prv)).Spec u prv out ↔ (firstPart (Prv := Prv)).Spec prv out := by
  simp only [circuit_norm, firstPartPrivate]

-- the accessor path and the `Prop` fields of a wrapped circuit named by a `def` reduce
example (x : Var (ProvablePair unit (ProvablePair Pub Prv)) F) (n : ℕ) (u : unit F)
    (prv : Pub F × Prv F) :
    (firstPartPrivate (Prv := Prv)).localLength x = (firstPart (Prv := Prv)).localLength x.2 ∧
      (firstPartPrivate (Pub := Pub) (Prv := Prv)).output x n =
        (firstPart (Prv := Prv)).output x.2 n ∧
      (firstPartPrivate (Pub := Pub) (Prv := Prv)).PublicAssumptions u ∧
      (firstPartPrivate (Pub := Pub) (Prv := Prv)).ProverAssumptions u prv := by
  simp only [circuit_norm, firstPartPrivate]

-- the instance path of a wrapped circuit named by a `def` reduces after `unfold`
example (x : Var (ProvablePair unit (ProvablePair Pub Prv)) F) (n : ℕ) :
    (firstPartPrivate (Prv := Prv)).elaborated.localLength x =
        (firstPart (Prv := Prv)).elaborated.localLength x.2 ∧
      (firstPartPrivate (Prv := Prv)).elaborated.output x n =
        (firstPart (Prv := Prv)).elaborated.output x.2 n := by
  unfold firstPartPrivate
  simp only [circuit_norm]

-- the instance path of a wrapped circuit named by an `abbrev` reduces without `unfold`
example (x : Var (ProvablePair unit (ProvablePair Pub Prv)) F) (n : ℕ) :
    (firstPartPrivateAbbrev (Prv := Prv)).elaborated.localLength x =
        (firstPart (Prv := Prv)).elaborated.localLength x.2 ∧
      (firstPartPrivateAbbrev (Prv := Prv)).elaborated.output x n =
        (firstPart (Prv := Prv)).elaborated.output x.2 n := by
  simp only [circuit_norm]

-- the `Spec` of a wrapped circuit bound by `let` reduces without an unfolding step
example (u : unit F) (prv : Pub F × Prv F) (out : Pub F) :
    let top := TopLevelCircuit.ofPrivate (firstPart (Prv := Prv))
    top.Spec u prv out → (firstPart (Prv := Prv)).Spec prv out := by
  intro top h
  guard_hyp h :ₛ top.Spec u prv out
  simp only [circuit_norm] at h
  guard_hyp h :ₛ (firstPart (Prv := Prv)).Spec prv out
  exact h

/-! ### Circuits that `circuit_norm` does not unfold

`circuit_norm` unfolds the nine `of*` constructors and nothing else that builds a
`TopLevelCircuit`. A field of a circuit defined directly by a structure instance stays as it is,
and so does a field of a `def` that names a wrapped circuit. These tests fail if the reduction
unfolds any definition whose value is a `TopLevelCircuit`. -/

/-- A closed circuit defined directly, not by an `of*` constructor. It outputs its public
input. -/
def direct : TopLevelCircuit F Pub Prv Pub where
  main x := pure x.1
  Spec pub _ out := out = pub
  soundness := by
    intro offset env input_var ⟨pub, prv⟩ h_input _ _
    simp only [circuit_norm, Prod.mk.injEq] at h_input ⊢
    obtain ⟨h_pub, -⟩ := h_input
    rw [← h_pub]
  completeness := by
    intro offset env input_var h_env input h_input _
    simp only [circuit_norm]

-- `circuit_norm` leaves the `Spec` of a circuit defined directly unchanged
example (pub : Pub F) (prv : Prv F) (out : Pub F) (h : (direct (Prv := Prv)).Spec pub prv out) :
    out = pub := by
  fail_if_success simp only [circuit_norm] at h
  exact h

-- `circuit_norm` leaves the public assumptions of a circuit defined directly unchanged
example (pub : Pub F) : (direct (Pub := Pub) (Prv := Prv)).PublicAssumptions pub := by
  fail_if_success simp only [circuit_norm]
  trivial

-- `circuit_norm` leaves `main` of a circuit defined directly unchanged
example (x : Var (ProvablePair Pub Prv) F) (P : Circuit F (Var Pub F) → Prop)
    (h : P ((direct (Prv := Prv)).main x)) : P (pure x.1) := by
  fail_if_success simp only [circuit_norm] at h
  exact h

-- `circuit_norm` does not unfold the `def` `firstPartSplit` in its `Spec`
example (pub : Pub F) (prv : Prv F) (out : Pub F)
    (h : (firstPartSplit (Prv := Prv)).Spec pub prv out) : out = pub := by
  fail_if_success simp only [circuit_norm] at h
  exact h

-- `circuit_norm` does not unfold the `def` `firstPartPrivate` on the instance path
example (x : Var (ProvablePair unit (ProvablePair Pub Prv)) F) (P : ℕ → Prop)
    (h : P ((firstPartPrivate (Prv := Prv)).elaborated.localLength x)) :
    P ((firstPart (Prv := Prv)).elaborated.localLength x.2) := by
  fail_if_success simp only [circuit_norm] at h
  exact h

/-! ### Fields of a wrapped circuit outside `circuit_norm`

Only `circuit_norm` reduces a projection of a wrapped circuit. Plain `simp` and `dsimp` leave it
as it is, so a simp rule whose left side is a field of a wrapped circuit fires as stated, whether
the wrapped circuit is written inline or named by a `def`. -/

-- plain `simp` and `dsimp` do not reduce the `Spec` of `ofPublic c`
example (c : FormalCircuit F Input Output) (pub : Input F) (u : unit F) (out : Output F) :
    (TopLevelCircuit.ofPublic c).Spec pub u out ↔ c.Spec pub out := by
  fail_if_success simp
  fail_if_success simp only []
  fail_if_success dsimp only
  exact Iff.rfl

-- a rule about the `Spec` of `ofPublic c` fires as stated
example (c : FormalCircuit F Input Output) (pub : Input F) (u : unit F) (out : Output F)
    (B : Prop) (hB : (TopLevelCircuit.ofPublic c).Spec pub u out ↔ B) (hb : B) :
    (TopLevelCircuit.ofPublic c).Spec pub u out := by
  simp only [hB]
  exact hb

-- a rule about the `Spec` of `ofPublic c` fires inside plain `simp`
example (c : FormalCircuit F Input Output) (pub : Input F) (u : unit F) (out : Output F)
    (B : Prop) (hB : (TopLevelCircuit.ofPublic c).Spec pub u out ↔ B) (hb : B) :
    (TopLevelCircuit.ofPublic c).Spec pub u out := by
  simp [hB, hb]

-- a rule about the `Spec` of the `def` `firstPartSplit` fires as stated
example (pub : Pub F) (prv : Prv F) (out : Pub F) (B : Prop)
    (hB : (firstPartSplit (Prv := Prv)).Spec pub prv out ↔ B) (hb : B) :
    (firstPartSplit (Prv := Prv)).Spec pub prv out := by
  simp only [hB]
  exact hb

end

end TestTopLevelCircuit
