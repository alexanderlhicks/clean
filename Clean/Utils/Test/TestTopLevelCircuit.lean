module

public import Clean.Circuit.TopLevel

@[expose] public section

/-!
# Tests for the `TopLevelCircuit` constructors

`Clean.Circuit.TopLevel` defines the `of*` constructors, so the `rfl` proofs below hold only if
that module exposes their bodies. Each test fixes `main`, `PublicAssumptions`,
`ProverAssumptions` and `Spec` of one constructor in terms of the wrapped gadget.
-/

open Clean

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
