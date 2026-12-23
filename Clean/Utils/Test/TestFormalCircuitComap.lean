module

public import Clean.Circuit.Formal

@[expose] public section

/-!
# Tests for `FormalCircuitBase.comap`

Checks, in a module that imports the definition, that the data of `base.comap proj h` reduce
by `rfl` to the data of `base` at the projected input.
-/

open Clean

section
variable {F : Type} [FiniteField F] {Input Input' Output : TypeMap}
  [ProvableType Input] [ProvableType Input'] [ProvableType Output]

-- `comap` reduces to the base circuit at the projected input
example (base : FormalCircuitBase F Input Output) (proj : Var Input' F → Var Input F) (h)
    (x : Var Input' F) (n : ℕ) :
    (base.comap proj h).main x = base.main (proj x) ∧
      (base.comap proj h).localLength x = base.localLength (proj x) ∧
      (base.comap proj h).output x n = base.output (proj x) n ∧
      (base.comap proj h).name = base.name :=
  ⟨rfl, rfl, rfl, rfl⟩

end
