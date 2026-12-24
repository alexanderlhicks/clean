module

public import Clean.Gadgets.Addition8.Addition8FullCarry
public import Clean.Gadgets.ByteLookup
public import Clean.Gadgets.Xor.ByteXorTable
public import Clean.Examples.FemtoCairo.FemtoCairo
public import Clean.Examples.FemtoCairo.FlatAirTestData

@[expose] public section

/-!
# Tests for the static rows of lookup tables

Tables built with `Table.fromStatic` keep their rows through `Table.toRaw`, `Lookup.Contains` is
membership in these rows, and tables that do not set the field list no rows. In a lookup,
`ProverData.getTable`, `Table.dataGet` and `Table.hintGet`, which do not read the rows,
`circuit_norm` replaces a static table, or a static branch of a table chosen by `if`, with the same
table without static rows.
-/

namespace TestStaticRows
open Clean

/-- The row at index `n` of a raw table as a list. It is `none` if the table has no static rows or
`n` is past the last row. -/
def rowAt (table : RawTable (F pBabybear)) (n : ℕ) : Option (List (F pBabybear)) :=
  table.staticRows.bind fun rows =>
    if h : n < rows.length then some (rows.row ⟨n, h⟩).toList else none

/-- The raw byte table. -/
def byteTable := (Gadgets.ByteTable (p := pBabybear)).toRaw
/-- The raw table of byte triples `(x, y, x ^^^ y)`. -/
def byteXorTable := (Gadgets.Xor.ByteXorTable (p := pBabybear)).toRaw
/-- The raw table of address-value pairs of the FemtoCairo test program. -/
def programTable := (Examples.FemtoCairo.Table.staticOfArray "program"
  Examples.FemtoCairo.FlatAirTestData.testProgram
  Examples.FemtoCairo.FlatAirTestData.testProgram_valid.size_lt).toRaw

-- `toRaw` keeps the number of rows of a static table
example : byteTable.staticRows.map (·.length) = some 256 := by decide +kernel
example : byteXorTable.staticRows.map (·.length) = some 65536 := by decide +kernel
example : programTable.staticRows.map (·.length) = some 32 := by decide +kernel

-- `toRaw` keeps each row, flattened in column order, and there is no row past the last one
example : rowAt byteTable 0 = some [0] := by decide +kernel
example : rowAt byteTable 255 = some [255] := by decide +kernel
example : rowAt byteTable 256 = none := by decide +kernel
example : rowAt byteXorTable 773 = some [3, 5, 6] := by decide +kernel
example : rowAt byteXorTable 65535 = some [255, 255, 0] := by decide +kernel
example : rowAt byteXorTable 65536 = none := by decide +kernel
example : rowAt programTable 4 = some [4, 213] := by decide +kernel
example : rowAt programTable 31 = some [31, 0] := by decide +kernel
example : rowAt programTable 32 = none := by decide +kernel

/-- An environment that assigns zero to every variable. -/
def env0 : Environment (F pBabybear) := ⟨fun _ => 0, .empty _⟩

/-- The lookup of the constant triple `(x, y, z)` in `byteXorTable`, with the entry built as
`Circuit.lookup` builds it. -/
def xorLookup (x y z : F pBabybear) : Lookup (F pBabybear) :=
  { table := byteXorTable, entry := toElements ((.const x, .const y, .const z) :
      fieldTriple (Expression (F pBabybear))) }

-- `Lookup.Contains` holds exactly for the static rows: `(3, 5, 6)` is a row, `(3, 5, 7)` is not
example : (xorLookup 3 5 6).Contains env0 := by
  rw [Lookup.contains_iff_of_isSome rfl]
  exact ⟨⟨773, by decide⟩, by decide +kernel⟩

-- The first two columns of a row determine its index, so only row 773 needs a check. `simp` and
-- `omega` compute the first two columns of row `i` only from the row function. So `dsimp only`
-- unfolds the table, `Option.get` and `StaticRows.toRaw` down to it.
example : ¬ (xorLookup 3 5 7).Contains env0 := by
  rw [Lookup.contains_iff_of_isSome rfl]
  dsimp only [xorLookup, byteXorTable, Gadgets.Xor.ByteXorTable, Table.fromStatic,
    StaticTable.toTable, Table.toRaw, Option.get, StaticRows.toRaw]
  rintro ⟨i, hi⟩
  have hidx := congrArg (fun v => v[0].val * 256 + v[1].val) hi
  simp only [circuit_norm, explicit_provable_type, ByteUtils.fromByte, ByteUtils.splitTwoBytes,
    FieldUtils.natToField_val, ZMod.val_ofNat] at hidx
  simp only [pBabybear] at hidx
  obtain rfl : i = ⟨773, by decide⟩ := Fin.eq_mk_iff_val_eq.mpr (by omega)
  exact absurd hi (by decide +kernel)

-- For every static table, `rfl` proves the hypothesis of the lemma. The rows it gives are those
-- of the static table, without unfolding `Table.toRaw` by hand
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s : StaticTable F Row)
    (entry : Vector (Expression F) (size Row)) (env : Environment F) :
    Lookup.Contains { table := (Table.fromStatic s).toRaw, entry } env ↔
      ∃ i, entry.map env = toElements (s.row i) := by
  rw [Lookup.contains_iff_of_isSome (lookup := { table := (Table.fromStatic s).toRaw, entry }) rfl]
  rfl

/-- The literal that `circuit_norm` unfolds `ByteTable` to, without static rows. -/
local macro "byteLiteral" : term => `(
  ({ name := "Bytes"
     Contains := fun _ row => ∃ i, row = Gadgets.fromByte i
     Soundness := fun _ x => x.val < 256
     Completeness := fun _ x => x.val < 256
     imply_soundness := fun _ _ h => (Gadgets.ByteTable (p := pBabybear)).imply_soundness _ _ h
     implied_by_completeness := fun _ _ h =>
       (Gadgets.ByteTable (p := pBabybear)).implied_by_completeness _ _ h } :
    Table (F pBabybear) field))

-- After `circuit_norm`, a lookup into a static table is the lookup into the same table literal
-- without static rows. This holds for a generic static table, with `simp only` and with `simp`
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s : StaticTable F Row)
    (entry : Vector (Expression F) (size Row)) (env : Environment F)
    (_h : Lookup.Contains { table := (Table.fromStatic s).toRaw, entry } env) : True := by
  simp only [circuit_norm] at _h
  guard_hyp _h : Lookup.Contains
    { table :=
        ({ name := s.name
           Contains := fun _ row => ∃ i, row = s.row i
           Soundness := fun _ => s.Spec
           Completeness := fun _ => s.Spec
           imply_soundness := fun _ row => (s.contains_iff row).mp
           implied_by_completeness := fun _ row => (s.contains_iff row).mpr } : Table F Row).toRaw
      entry } env
  trivial

example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s : StaticTable F Row)
    (entry : Vector (Expression F) (size Row)) (env : Environment F) :
    Lookup.Contains { table := (Table.fromStatic s).toRaw, entry } env →
      Lookup.Contains
        { table :=
            ({ name := s.name
               Contains := fun _ row => ∃ i, row = s.row i
               Soundness := fun _ => s.Spec
               Completeness := fun _ => s.Spec
               imply_soundness := fun _ row => (s.contains_iff row).mp
               implied_by_completeness := fun _ row => (s.contains_iff row).mpr } :
              Table F Row).toRaw
          entry } env := by
  simp [circuit_norm]

-- The same for `ByteTable` unfolded, also when `simp` unfolds the row function `fromByte` in
-- `Contains`
example (env : Environment (F pBabybear)) (x : Expression (F pBabybear))
    (_h : Lookup.Contains { table := (Gadgets.ByteTable (p := pBabybear)).toRaw, entry := #v[x] }
      env) : True := by
  simp only [circuit_norm, Gadgets.ByteTable] at _h
  guard_hyp _h : Lookup.Contains { table := Table.toRaw byteLiteral, entry := #v[x] } env
  trivial

example (env : Environment (F pBabybear)) (x : Expression (F pBabybear))
    (_h : Lookup.Contains { table := (Gadgets.ByteTable (p := pBabybear)).toRaw, entry := #v[x] }
      env) : True := by
  simp only [circuit_norm, Gadgets.ByteTable, Gadgets.fromByte, explicit_provable_type] at _h
  guard_hyp _h : Lookup.Contains
    { table :=
        ({ name := "Bytes"
           Contains := fun _ row => ∃ i : Fin 256, row = FieldUtils.natToField i.val
             (by linarith [i.is_lt, (inferInstance : Fact (pBabybear > 512)).elim])
           Soundness := fun _ x => x.val < 256
           Completeness := fun _ x => x.val < 256
           imply_soundness := fun _ _ h =>
             (Gadgets.ByteTable (p := pBabybear)).imply_soundness _ _ h
           implied_by_completeness := fun _ _ h =>
             (Gadgets.ByteTable (p := pBabybear)).implied_by_completeness _ _ h } :
          Table (F pBabybear) field).toRaw
      entry := #v[x] } env
  trivial

/-- The single row `x` of a one-row table. -/
@[local circuit_norm] def singleRow (x : F pBabybear) (_ : Fin 1) : F pBabybear := x

-- The same for an inline static table whose row function `circuit_norm` unfolds
example (env : Environment (F pBabybear)) (y : F pBabybear) (e : Expression (F pBabybear))
    (_h : Lookup.Contains
      { table := (Table.fromStatic (Row := field)
          { name := "one", length := 1, row := singleRow y, index := fun _ => 0,
            Spec := fun z => z = y,
            contains_iff := fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩ }).toRaw,
        entry := #v[e] } env) : True := by
  simp only [circuit_norm] at _h
  guard_hyp _h : Lookup.Contains
    { table :=
        ({ name := "one"
           Contains := fun _ row => ∃ _ : Fin 1, row = y
           Soundness := fun _ z => z = y
           Completeness := fun _ z => z = y
           imply_soundness := fun _ _ ⟨_, h⟩ => h
           implied_by_completeness := fun _ _ h => ⟨0, h⟩ } : Table (F pBabybear) field).toRaw
      entry := #v[e] } env
  trivial

/-- The table literal that `circuit_norm` unfolds `Table.fromStatic s` to, without static rows. -/
local macro "staticLiteral" s:ident : term => `(
  ({ name := ($s).name
     Contains := fun _ row => ∃ i, row = ($s).row i
     Soundness := fun _ => ($s).Spec
     Completeness := fun _ => ($s).Spec
     imply_soundness := fun _ row => (($s).contains_iff row).mp
     implied_by_completeness := fun _ row => (($s).contains_iff row).mpr } : Table _ _))

-- `Lookup.Contains`, `Lookup.Soundness` and `Lookup.Completeness` of a lookup into a generic static
-- table are those of the lookup into its literal without static rows after `simp`, also when it
-- unfolds `Table.toRaw` or the lookup predicate. With `Table.toRaw` unfolded this needs `Contains`
-- of the raw table literal to stay as it is: `explicit_provable_type` in the same call breaks it
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s : StaticTable F Row)
    (entry : Vector (Expression F) (size Row)) (env : Environment F) :
    (Lookup.Contains { table := (Table.fromStatic s).toRaw, entry } env →
      Lookup.Contains { table := (staticLiteral s).toRaw, entry } env) ∧
    (Lookup.Soundness { table := (Table.fromStatic s).toRaw, entry } env →
      Lookup.Soundness { table := (staticLiteral s).toRaw, entry } env) ∧
    (Lookup.Completeness { table := (Table.fromStatic s).toRaw, entry } env →
      Lookup.Completeness { table := (staticLiteral s).toRaw, entry } env) := by
  simp [circuit_norm, Table.toRaw]

example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s : StaticTable F Row)
    (entry : Vector (Expression F) (size Row)) (env : Environment F) :
    (Lookup.Contains { table := (Table.fromStatic s).toRaw, entry } env →
      Lookup.Contains { table := (staticLiteral s).toRaw, entry } env) ∧
    (Lookup.Soundness { table := (Table.fromStatic s).toRaw, entry } env →
      Lookup.Soundness { table := (staticLiteral s).toRaw, entry } env) ∧
    (Lookup.Completeness { table := (Table.fromStatic s).toRaw, entry } env →
      Lookup.Completeness { table := (staticLiteral s).toRaw, entry } env) := by
  simp [circuit_norm, Lookup.Contains, Lookup.Soundness, Lookup.Completeness]

-- The same for a lookup predicate that is not applied to an environment
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s : StaticTable F Row)
    (entry : Vector (Expression F) (size Row)) (P : (Environment F → Prop) → Prop) :
    (P (Lookup.Contains { table := (Table.fromStatic s).toRaw, entry }) →
      P (Lookup.Contains { table := (staticLiteral s).toRaw, entry })) ∧
    (P (Lookup.Soundness { table := (Table.fromStatic s).toRaw, entry }) →
      P (Lookup.Soundness { table := (staticLiteral s).toRaw, entry })) ∧
    (P (Lookup.Completeness { table := (Table.fromStatic s).toRaw, entry }) →
      P (Lookup.Completeness { table := (staticLiteral s).toRaw, entry })) := by
  simp [circuit_norm]

-- A lookup into a table chosen by `if` between two static tables is, after `simp`, the lookup into
-- the `if` between their literals without static rows. This holds for the three lookup
-- predicates, applied to an environment and not applied
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s t : StaticTable F Row)
    (flag : Bool) (entry : Vector (Expression F) (size Row)) (env : Environment F) :
    (Lookup.Contains
        { table := (if flag then Table.fromStatic s else Table.fromStatic t).toRaw, entry } env →
      Lookup.Contains
        { table := (if flag then staticLiteral s else staticLiteral t).toRaw, entry } env) ∧
    (Lookup.Soundness
        { table := (if flag then Table.fromStatic s else Table.fromStatic t).toRaw, entry } env →
      Lookup.Soundness
        { table := (if flag then staticLiteral s else staticLiteral t).toRaw, entry } env) ∧
    (Lookup.Completeness
        { table := (if flag then Table.fromStatic s else Table.fromStatic t).toRaw, entry } env →
      Lookup.Completeness
        { table := (if flag then staticLiteral s else staticLiteral t).toRaw, entry } env) := by
  simp [circuit_norm]

example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s t : StaticTable F Row)
    (flag : Bool) (entry : Vector (Expression F) (size Row)) (P : (Environment F → Prop) → Prop) :
    (P (Lookup.Contains
        { table := (if flag then Table.fromStatic s else Table.fromStatic t).toRaw, entry }) →
      P (Lookup.Contains
        { table := (if flag then staticLiteral s else staticLiteral t).toRaw, entry })) ∧
    (P (Lookup.Soundness
        { table := (if flag then Table.fromStatic s else Table.fromStatic t).toRaw, entry }) →
      P (Lookup.Soundness
        { table := (if flag then staticLiteral s else staticLiteral t).toRaw, entry })) ∧
    (P (Lookup.Completeness
        { table := (if flag then Table.fromStatic s else Table.fromStatic t).toRaw, entry }) →
      P (Lookup.Completeness
        { table := (if flag then staticLiteral s else staticLiteral t).toRaw, entry })) := by
  simp [circuit_norm]

-- The same for the constraints of `Circuit.lookup` into a table chosen by `if`
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s t : StaticTable F Row)
    (b : Bool) (e : Row (Expression F)) (n : ℕ) (env : Environment F)
    (penv : ProverEnvironment F) :
    (ConstraintsHold.Soundness env
        ((Circuit.lookup (if b then Table.fromStatic s else Table.fromStatic t) e).operations n) →
      ConstraintsHold.Soundness env
        ((Circuit.lookup (if b then staticLiteral s else staticLiteral t) e).operations n)) ∧
    (ConstraintsHold.Completeness penv
        ((Circuit.lookup (if b then Table.fromStatic s else Table.fromStatic t) e).operations n) →
      ConstraintsHold.Completeness penv
        ((Circuit.lookup (if b then staticLiteral s else staticLiteral t) e).operations n)) ∧
    (Operations.ConstraintsHold env
        ((Circuit.lookup (if b then Table.fromStatic s else Table.fromStatic t) e).operations n) →
      Operations.ConstraintsHold env
        ((Circuit.lookup (if b then staticLiteral s else staticLiteral t) e).operations n)) := by
  simp [circuit_norm]

-- With `simp only`, and with a static table in one branch only: the other branch stays as it is
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (s : StaticTable F Row)
    (u : Table F Row) (c : Prop) [Decidable c] (entry : Vector (Expression F) (size Row))
    (env : Environment F)
    (_h : Lookup.Soundness { table := (if c then u else Table.fromStatic s).toRaw, entry } env ∧
      Lookup.Completeness { table := (if c then Table.fromStatic s else u).toRaw, entry } env ∧
      Lookup.Contains { table := (if c then u else Table.fromStatic s).toRaw, entry } env) :
    Lookup.Soundness { table := (if c then u else staticLiteral s).toRaw, entry } env ∧
      Lookup.Completeness { table := (if c then staticLiteral s else u).toRaw, entry } env ∧
      Lookup.Contains { table := (if c then u else staticLiteral s).toRaw, entry } env := by
  simp only [circuit_norm] at _h ⊢
  exact _h

-- Unfolding `Table.toRaw` of a table that `simp` does not reduce to a literal gives, inside a
-- lookup, the raw table literal without static rows
example {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] (table : Table F Row)
    (entry : Vector (Expression F) (size Row)) (env : Environment F) :
    Lookup.Contains { table := table.toRaw, entry } env →
      Lookup.Contains
        { table :=
            { name := table.name
              arity := size Row
              Contains := fun t row => table.Contains (t.map fromElements) (fromElements row)
              Soundness := fun t row => table.Soundness (t.map fromElements) (fromElements row)
              Completeness := fun t row =>
                table.Completeness (t.map fromElements) (fromElements row)
              imply_soundness := fun _ row => table.imply_soundness _ (fromElements row)
              implied_by_completeness := fun _ row =>
                table.implied_by_completeness _ (fromElements row) }
          entry } env := by
  simp [circuit_norm, Table.toRaw]

-- `ProverData.getTable`, `Table.dataGet` and `Table.hintGet` of `ByteTable` unfolded take the
-- table literal without static rows
example (env : Environment (F pBabybear))
    (_h : env.data.getTable (Gadgets.ByteTable (p := pBabybear)) = #[]) : True := by
  simp only [circuit_norm, Gadgets.ByteTable] at _h
  guard_hyp _h : env.data.getTable byteLiteral = #[]
  trivial

example (r : U64Expr (F pBabybear))
    (_h : (Gadgets.ByteTable (p := pBabybear)).dataGet r =
      (Gadgets.ByteTable (p := pBabybear)).hintGet r) : True := by
  simp only [circuit_norm, Gadgets.ByteTable] at _h
  guard_hyp _h : Table.dataGet byteLiteral r = Table.hintGet byteLiteral r
  trivial

-- `ProverData.getTable`, `Table.dataGet` and `Table.hintGet` of a table chosen by `if` between two
-- static tables take the `if` between their literals without static rows
example {F : Type} [Field F] {Row : TypeMap} [ProvableType Row] (s t : StaticTable F Row)
    (c : Prop) [Decidable c] (data : ProverData F) (r : U64Expr F)
    (_h : data.getTable (if c then Table.fromStatic s else Table.fromStatic t) = #[] ∧
      (if c then Table.fromStatic s else Table.fromStatic t).dataGet r =
        (if c then Table.fromStatic s else Table.fromStatic t).hintGet r) :
    data.getTable (if c then staticLiteral s else staticLiteral t) = #[] ∧
      (if c then staticLiteral s else staticLiteral t).dataGet r =
        (if c then staticLiteral s else staticLiteral t).hintGet r := by
  simp only [circuit_norm] at _h
  exact _h

-- `simp` rewrites inside `Contains` of a table literal without static rows that is not the table
-- of a lookup
example (env : Environment (F pBabybear))
    (_h : env.data.getTable
      ({ name := "t", Contains := fun _ r => r = 0 ∧ True } : Table (F pBabybear) field) = #[]) :
    True := by
  simp only [and_true] at _h
  guard_hyp _h : env.data.getTable
    ({ name := "t", Contains := fun _ r => r = 0 } : Table (F pBabybear) field) = #[]
  trivial

-- The same for a raw table literal
example (P : RawTable (F pBabybear) → Prop)
    (_h : P
      { name := "t", arity := 1, Contains := fun _ r => r[0] = 0 ∧ True,
        Soundness := fun _ _ => True, Completeness := fun _ _ => False,
        imply_soundness := fun _ _ _ => trivial, implied_by_completeness := fun _ _ h => h.elim }) :
    True := by
  simp only [and_true] at _h
  guard_hyp _h : P
    { name := "t", arity := 1, Contains := fun _ r => r[0] = 0,
      Soundness := fun _ _ => True, Completeness := fun _ _ => False,
      imply_soundness := fun _ _ _ => trivial, implied_by_completeness := fun _ _ h => h.elim }
  trivial

-- Unfolding `Table.toRaw` of a table literal without static rows gives a raw table literal without
-- them, and `simp` rewrites inside its `Contains`
example (P : RawTable (F pBabybear) → Prop)
    (_h : P (Table.toRaw
      ({ name := "t", Contains := fun _ r => r = 0 ∧ True } : Table (F pBabybear) field))) :
    True := by
  simp only [Table.toRaw, and_true] at _h
  guard_hyp _h : P
    { name := "t", arity := size field,
      Contains := fun _ row => (fromElements row : field (F pBabybear)) = 0,
      Soundness := fun _ row => (fromElements row : field (F pBabybear)) = 0,
      Completeness := fun _ row => (fromElements row : field (F pBabybear)) = 0,
      imply_soundness := fun _ _ h => h, implied_by_completeness := fun _ _ h => h }
  trivial

-- `circuit_norm` leaves a lookup into a table literal without static rows as it is
example (env : Environment (F pBabybear)) (x : Expression (F pBabybear))
    (_h : Lookup.Contains
      { table := ({ name := "t", Contains := fun _ r => r = 0 } : Table (F pBabybear) field).toRaw,
        entry := #v[x] } env) : True := by
  fail_if_success simp only [circuit_norm] at _h
  trivial

-- The same for a raw table literal without static rows
example (env : Environment (F pBabybear)) (x : Expression (F pBabybear))
    (_h : Lookup.Contains
      { table :=
          ({ name := "t", arity := 1, Contains := fun _ r => r[0] = 0,
             Soundness := fun _ _ => True, Completeness := fun _ _ => False,
             imply_soundness := fun _ _ _ => trivial,
             implied_by_completeness := fun _ _ h => h.elim } : RawTable (F pBabybear))
        entry := #v[x] } env) : True := by
  fail_if_success simp only [circuit_norm] at _h
  trivial

-- A `LookupCircuit` table and `MemoryTable` do not set `staticRows`, so it is `none`
example : ((Gadgets.Addition8FullCarry.lookupCircuit (p := pBabybear)).toTable
    (.empty _)).toRaw.staticRows = none := rfl
example : (Examples.FemtoCairo.MemoryTable (p := pBabybear)).toRaw.staticRows = none := rfl

-- The proofs of the specification of the static rows in `Table.fromStatic` and `Table.toRaw`
-- depend on no axiom beyond the standard ones. The same holds for the lemmas about lookups into
-- static tables
/-- info: 'Clean.StaticRows.isSome_some' does not depend on any axioms -/
#guard_msgs in
#print axioms StaticRows.isSome_some

/-- info: 'Clean.Table.mk_none_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms Table.mk_none_congr

/-- info: 'Clean.RawTable.mk_none_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms RawTable.mk_none_congr

/-- info: 'Clean.StaticTable.toTable' does not depend on any axioms -/
#guard_msgs in
#print axioms StaticTable.toTable

/-- info: 'Clean.Table.fromStatic' does not depend on any axioms -/
#guard_msgs in
#print axioms Table.fromStatic

/-- info: 'Clean.StaticRows.toRaw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms StaticRows.toRaw

/-- info: 'ProverData.getTable_of_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ProverData.getTable_of_isSome

/-- info: 'Clean.Table.dataGet_of_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Table.dataGet_of_isSome

/-- info: 'Clean.Table.hintGet_of_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Table.hintGet_of_isSome

/-- info: 'Clean.Table.toRaw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Table.toRaw

/-- info: 'Clean.Table.toRaw_name_of_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Table.toRaw_name_of_isSome

/-- info: 'Clean.Table.toRaw_arity_of_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Table.toRaw_arity_of_isSome

/-- info: 'Clean.Table.toRaw_contains_of_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Table.toRaw_contains_of_isSome

/-- info: 'Clean.Table.toRaw_soundness_of_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Table.toRaw_soundness_of_isSome

/-- info: 'Clean.Table.toRaw_completeness_of_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Table.toRaw_completeness_of_isSome

/-- info: 'Clean.Lookup.contains_toRaw_of_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.contains_toRaw_of_isSome

/-- info: 'Clean.Lookup.soundness_toRaw_of_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.soundness_toRaw_of_isSome

/-- info: 'Clean.Lookup.completeness_toRaw_of_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.completeness_toRaw_of_isSome

/-- info: 'Clean.Lookup.contains_mk_staticRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.contains_mk_staticRows

/-- info: 'Clean.Lookup.soundness_mk_staticRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.soundness_mk_staticRows

/-- info: 'Clean.Lookup.completeness_mk_staticRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.completeness_mk_staticRows

/-- info: 'ProverData.getTable_ite_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ProverData.getTable_ite_left

/-- info: 'ProverData.getTable_ite_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ProverData.getTable_ite_right

/-- info: 'Clean.Lookup.contains_ite_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.contains_ite_left

/-- info: 'Clean.Lookup.contains_ite_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.contains_ite_right

/-- info: 'Clean.Lookup.soundness_ite_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.soundness_ite_left

/-- info: 'Clean.Lookup.soundness_ite_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.soundness_ite_right

/-- info: 'Clean.Lookup.completeness_ite_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.completeness_ite_left

/-- info: 'Clean.Lookup.completeness_ite_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.completeness_ite_right

/-- info: 'Clean.Table.dataGet_ite_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Table.dataGet_ite_left

/-- info: 'Clean.Table.dataGet_ite_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Table.dataGet_ite_right

/-- info: 'Clean.Table.hintGet_ite_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Table.hintGet_ite_left

/-- info: 'Clean.Table.hintGet_ite_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Table.hintGet_ite_right

/-- info: 'Clean.Lookup.contains_iff_of_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lookup.contains_iff_of_isSome

end TestStaticRows
