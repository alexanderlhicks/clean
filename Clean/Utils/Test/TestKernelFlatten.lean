module

public import Clean.Gadgets.Addition8.Addition8FullCarry
public import Clean.Utils.Primes

@[expose] public section

/-!
# Kernel flattening of nested operations

Kernel reduction tests for `NestedOperations.toFlat`: `decide +kernel` flattens a hand-built tree
of nested operations and the operations of `Addition8FullCarry`. The module also pins the axioms
of `NestedOperations.toFlat_nested` and `NestedOperations.toFlatList_eq_flatMap`.
-/

open Clean

namespace TestKernelFlatten

/-- The constructor of a flat operation and its size, as a value with decidable equality. -/
inductive Shape where
  /-- A witness operation that allocates `m` variables. -/
  | witness (m : ℕ)
  /-- An assertion that an expression is zero. -/
  | assert
  /-- A lookup into a table whose rows have `arity` entries. -/
  | lookup (arity : ℕ)
  /-- A channel interaction. -/
  | interact
deriving DecidableEq

/-- The shape of a flat operation. -/
def shape {F : Type} : FlatOperation F → Shape
  | .witness m _ => .witness m
  | .assert _ => .assert
  | .lookup l => .lookup l.table.arity
  | .interact _ => .interact

-- `NestedOperations.toFlat` reduces in the kernel and keeps the order of the leaves. The leaves
-- of the first tree have three different shapes, so the expected list detects a reordering. A
-- nested node without children contributes no operation.
example : ((.nested ("a", [
      .single (.assert (.const 0)),
      .nested ("b", [.nested ("c", []),
        .single (.witness 2 (.ir [] (.lit #v[.const 0, .const 1])))]),
      .single (.witness 1 (.ir [] (.lit #v[.const 0])))]) : NestedOperations ℕ).toFlat.map shape)
    = [.assert, .witness 2, .witness 1] := by
  decide +kernel

example : ((.nested ("a", []) : NestedOperations ℕ).toFlat.map shape) = [] := by
  decide +kernel

instance : Fact (p1009 > 512) := ⟨by norm_num [p1009]⟩

/-- `Addition8FullCarry` as a subcircuit at offset 3, with the input variables 0, 1 and 2. -/
def addition8FullCarry : Subcircuit (F p1009) 3 :=
  Gadgets.Addition8FullCarry.circuit.toSubcircuit 3 ⟨var ⟨0⟩, var ⟨1⟩, var ⟨2⟩⟩

-- The kernel flattens the nested operations of `Addition8FullCarry`. The fourth operation is the
-- constraint of the `assertBool` subcircuit, one level deeper than the other four.
example : addition8FullCarry.ops.toFlat.map shape
    = [.witness 1, .lookup 1, .witness 1, .assert, .assert] := by
  decide +kernel

-- `NestedOperations.toFlat_nested` and `NestedOperations.toFlatList_eq_flatMap` depend on
-- `propext` only.
/-- info: 'Clean.NestedOperations.toFlat_nested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NestedOperations.toFlat_nested

/-- info: 'Clean.NestedOperations.toFlatList_eq_flatMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NestedOperations.toFlatList_eq_flatMap

end TestKernelFlatten
