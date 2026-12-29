module

public import Clean.Circuit.Provable
public import Clean.Circuit.WitnessIR

@[expose] public section

namespace Clean
variable {F : Type} {α : Type} {n : ℕ}
variable {Row : TypeMap} [ProvableType Row]

/--
`StaticRows α Contains` lists the rows of a fixed table, `row i` for each `i : Fin length`. It also
records that `Contains` is membership in these rows.
-/
structure StaticRows (α : Type) (Contains : Array α → α → Prop) where
  /-- The number of rows of the table. -/
  length : ℕ
  /-- `row i` is the row of the table at index `i`. -/
  row : Fin length → α
  /-- `Contains` holds exactly for the listed rows, whatever the table contents in the prover data
  are. -/
  contains_iff : ∀ table entry, Contains table entry ↔ ∃ i, entry = row i

/-- For static rows `rows`, `(some rows).isSome` is `true`. The lemma applies only to options of
static rows, so `circuit_norm` does not rewrite `isSome` of other options. -/
@[circuit_norm]
theorem StaticRows.isSome_some {α : Type} {Contains : Array α → α → Prop}
    (rows : StaticRows α Contains) : (some rows).isSome = true :=
  rfl

/--
`Table` models a lookup table, by letting you specify a defining property `Contains`
that all rows in the table must satisfy.

This representation is deliberately not very concrete, to allow for cases where e.g. the table
is only built after all lookups into it are defined.

In principle, the type allows you to define "impossible" tables, e.g. `Contains _ _ := False`, and use
them in a circuit, yielding spurious correctness proofs. To avoid this, it is encouraged to only define
tables via auxiliary constructions like `StaticTable` or `LookupCircuit`, which guarantee the table
can be instantiated into a concrete table of field elements, such that `Contains` can be proved to hold
for every row.

A table built with `Table.fromStatic` also lists its rows in `staticRows`.
-/
structure Table (F : Type) (Row : TypeMap) [ProvableType Row] where
  name : String
  /--
  `Contains` captures what it means to be in the table.
  Read it like "`table` contains `row`".
  -/
  Contains : (table: Array (Row F)) → (row: Row F) → Prop

  /--
  we allow to rewrite the `Contains` property into two statements that are easier to work with
  in the context of soundness and completeness proofs.
  -/
  Soundness : (table: Array (Row F)) → (row: Row F) → Prop := Contains
  Completeness : (table: Array (Row F)) → (row: Row F) → Prop := Contains

  imply_soundness : ∀ table row, Contains table row → Soundness table row
    := by intros; assumption
  implied_by_completeness : ∀ table row, Completeness table row → Contains table row
    := by intros; assumption

  /-- `some rows` lists the rows of a fixed table, and `Contains` is membership in them.
  `none` means that the table does not list its rows. -/
  staticRows : Option (StaticRows (Row F) Contains) := none

/--
`RawTable` replaces the custom `Row` type with plain vector-valued entries, which
simplifies definitions and arguments in the core framework.

User-facing code should use `Table` instead.
-/
structure RawTable (F : Type) where
  name : String
  arity : ℕ
  Contains : Array (Vector F arity) → Vector F arity → Prop
  Soundness : Array (Vector F arity) → Vector F arity → Prop
  Completeness : Array (Vector F arity) → Vector F arity → Prop
  imply_soundness : ∀ table row, Contains table row → Soundness table row
  implied_by_completeness : ∀ table row, Completeness table row → Contains table row
  /-- `some rows` lists the rows of a fixed table, and `Contains` is membership in them.
  `none` means that the table does not list its rows. -/
  staticRows : Option (StaticRows (Vector F arity) Contains) := none

/-- Two table literals with the same `name` and without static rows are equal if their `Contains`,
`Soundness` and `Completeness` are equal. With this lemma `simp` rewrites these predicates in such
a literal. -/
@[congr]
theorem Table.mk_none_congr (name : String)
    {Contains Contains' Soundness Soundness' Completeness Completeness' :
      Array (Row F) → Row F → Prop}
    (imply_soundness : ∀ table row, Contains table row → Soundness table row)
    (implied_by_completeness : ∀ table row, Completeness table row → Contains table row)
    (hC : Contains = Contains') (hS : Soundness = Soundness')
    (hCo : Completeness = Completeness') :
    Table.mk name Contains Soundness Completeness imply_soundness implied_by_completeness none =
      Table.mk name Contains' Soundness' Completeness' (hC ▸ hS ▸ imply_soundness)
        (hC ▸ hCo ▸ implied_by_completeness) none := by
  subst hC hS hCo
  rfl

/-- Two raw table literals with the same `name` and `arity` and without static rows are equal if
their `Contains`, `Soundness` and `Completeness` are equal. With this lemma `simp` rewrites these
predicates in such a literal. -/
@[congr]
theorem RawTable.mk_none_congr (name : String) (arity : ℕ)
    {Contains Contains' Soundness Soundness' Completeness Completeness' :
      Array (Vector F arity) → Vector F arity → Prop}
    (imply_soundness : ∀ table row, Contains table row → Soundness table row)
    (implied_by_completeness : ∀ table row, Completeness table row → Contains table row)
    (hC : Contains = Contains') (hS : Soundness = Soundness')
    (hCo : Completeness = Completeness') :
    RawTable.mk name arity Contains Soundness Completeness imply_soundness implied_by_completeness
        none =
      RawTable.mk name arity Contains' Soundness' Completeness' (hC ▸ hS ▸ imply_soundness)
        (hC ▸ hCo ▸ implied_by_completeness) none := by
  subst hC hS hCo
  rfl

structure Lookup (F : Type) where
  table : RawTable F
  entry : Vector (Expression F) table.arity

instance [Repr F] : Repr (Lookup F) where
  reprPrec l _ := "(Lookup " ++ l.table.name ++ " " ++ repr l.entry ++ ")"

/-- The rows of a fixed table with rows of type `Row F`, each flattened into a vector of field
elements. Membership in them is `Contains` on the flattened table, as in `Table.toRaw`. -/
def StaticRows.toRaw {Contains : Array (Row F) → Row F → Prop}
    (rows : StaticRows (Row F) Contains) :
    StaticRows (Vector F (size Row)) fun t entry => Contains (t.map fromElements)
      (fromElements entry) where
  length := rows.length
  row i := toElements (rows.row i)
  contains_iff _ _ :=
    (rows.contains_iff _ _).trans (exists_congr fun _ => ProvableType.fromElements_eq_iff)

def Table.toRaw (table : Table F Row) : RawTable F where
  name := table.name
  arity := size Row
  Contains t row := table.Contains (t.map fromElements) (fromElements row)
  Soundness t row := table.Soundness (t.map fromElements) (fromElements row)
  Completeness t row := table.Completeness (t.map fromElements) (fromElements row)
  imply_soundness _ row := table.imply_soundness _ (fromElements row)
  implied_by_completeness _ row := table.implied_by_completeness _ (fromElements row)
  staticRows := match table.staticRows with
    | none => none
    | some rows => some rows.toRaw

/-! The fields of `table.toRaw` other than `staticRows` do not read the static rows of `table`.
Each lemma below states one of them as the same field of the table without static rows. The
hypothesis `_h` restricts each equation to tables with static rows, so that `simp` does not
rewrite a table without them again. -/

/-- The name of `table.toRaw` is the name of the same table without static rows. -/
@[circuit_norm]
theorem Table.toRaw_name_of_isSome (table : Table F Row) (_h : table.staticRows.isSome) :
    table.toRaw.name = { table with staticRows := none }.toRaw.name :=
  rfl

/-- The arity of `table.toRaw` is the arity of the same table without static rows. -/
@[circuit_norm]
theorem Table.toRaw_arity_of_isSome (table : Table F Row) (_h : table.staticRows.isSome) :
    table.toRaw.arity = { table with staticRows := none }.toRaw.arity :=
  rfl

/-- `Contains` of `table.toRaw` is `Contains` of the same table without static rows. -/
@[circuit_norm]
theorem Table.toRaw_contains_of_isSome (table : Table F Row) (_h : table.staticRows.isSome) :
    table.toRaw.Contains = { table with staticRows := none }.toRaw.Contains :=
  rfl

/-- `Soundness` of `table.toRaw` is `Soundness` of the same table without static rows. -/
@[circuit_norm]
theorem Table.toRaw_soundness_of_isSome (table : Table F Row) (_h : table.staticRows.isSome) :
    table.toRaw.Soundness = { table with staticRows := none }.toRaw.Soundness :=
  rfl

/-- `Completeness` of `table.toRaw` is `Completeness` of the same table without static rows. -/
@[circuit_norm]
theorem Table.toRaw_completeness_of_isSome (table : Table F Row)
    (_h : table.staticRows.isSome) :
    table.toRaw.Completeness = { table with staticRows := none }.toRaw.Completeness :=
  rfl

def _root_.ProverData.getTable (data : ProverData F) {Row : TypeMap} [ProvableType Row]
  (table : Table F Row) : Array (Row F) :=
  data.getRows table.name Row

/-- `ProverData.getTable` does not read the static rows of the table: it gives the same rows for
the table without them. The hypothesis `_h` restricts the equation to tables with static rows, so
that `simp` does not rewrite a table without them again. -/
@[circuit_norm]
theorem _root_.ProverData.getTable_of_isSome (data : ProverData F) (table : Table F Row)
    (_h : table.staticRows.isSome) :
    data.getTable table = data.getTable { table with staticRows := none } :=
  rfl

/-- Let the first branch of a table chosen by `if` have static rows. `ProverData.getTable` of the
table gives the same rows with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem _root_.ProverData.getTable_ite_left (data : ProverData F) (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : A.staticRows.isSome) :
    data.getTable (if c then A else B) =
      data.getTable (if c then { A with staticRows := none } else B) :=
  (apply_ite data.getTable c A B).trans
    (apply_ite data.getTable c { A with staticRows := none } B).symm

/-- Let the second branch of a table chosen by `if` have static rows. `ProverData.getTable` of the
table gives the same rows with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem _root_.ProverData.getTable_ite_right (data : ProverData F) (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : B.staticRows.isSome) :
    data.getTable (if c then A else B) =
      data.getTable (if c then A else { B with staticRows := none }) :=
  (apply_ite data.getTable c A B).trans
    (apply_ite data.getTable c A { B with staticRows := none }).symm

namespace Lookup
variable {F : Type} [FiniteField F]

def Contains (lookup : Lookup F) (env : Environment F) : Prop :=
  lookup.table.Contains (env.data.tables lookup.table.name lookup.table.arity)
    (lookup.entry.map env)

def Soundness (lookup : Lookup F) (env : Environment F) : Prop :=
  lookup.table.Soundness (env.data.tables lookup.table.name lookup.table.arity)
    (lookup.entry.map env)

def Completeness (lookup : Lookup F) (env : Environment F) : Prop :=
  lookup.table.Completeness (env.data.tables lookup.table.name lookup.table.arity)
    (lookup.entry.map env)

/-- Lookup soundness for an entry given as a vector of elements, e.g. a vector literal. -/
@[circuit_norm]
lemma soundness_mk {Row : TypeMap} [ProvableType Row]
    (table : Table F Row) (env : Environment F) (entry : Vector (Expression F) (size Row)) :
    let lookup : Lookup F := { table := table.toRaw, entry };
    lookup.Soundness env ↔ table.Soundness (env.data.getTable table)
      (fromElements (entry.map (Expression.eval env))) :=
  .rfl

/-- Lookup completeness for an entry given as a vector of elements, e.g. a vector literal. -/
@[circuit_norm]
lemma completeness_mk {Row : TypeMap} [ProvableType Row]
    (table : Table F Row) (env : Environment F) (entry : Vector (Expression F) (size Row)) :
    let lookup : Lookup F := { table := table.toRaw, entry };
    lookup.Completeness env ↔ table.Completeness (env.data.getTable table)
      (fromElements (entry.map (Expression.eval env))) :=
  .rfl

@[circuit_norm]
lemma soundess_def {Row : TypeMap} [ProvableType Row]
  (table : Table F Row) (env : Environment F) (entry : Row (Expression F)) :
    let lookup : Lookup F := { table := table.toRaw, entry := toElements entry };
    lookup.Soundness env ↔ table.Soundness (env.data.getTable table) (eval env entry) := by
  simp only [CircuitType.eval_expression]
  rfl

@[circuit_norm]
lemma completeness_def {Row : TypeMap} [ProvableType Row]
  (table : Table F Row) (env : Environment F) (entry : Row (Expression F)) :
    let lookup : Lookup F := { table := table.toRaw, entry := toElements entry };
    lookup.Completeness env ↔ table.Completeness (env.data.getTable table) (eval env entry) := by
  simp only [CircuitType.eval_expression]
  rfl

/-! `Lookup.Contains`, `Lookup.Soundness` and `Lookup.Completeness` do not read the static rows of
the table. Each lemma below states one of them for a table with static rows as the same predicate
for the table without them. The lemmas equate predicates on environments, so `simp` rewrites a
lookup predicate also where it is not applied to an environment. The hypothesis `_h` restricts
each equation to tables with static rows, so that `simp` does not rewrite a table without them
again. -/

/-- A lookup into `table.toRaw` holds exactly where the lookup into the same table without static
rows holds. -/
@[circuit_norm]
theorem contains_toRaw_of_isSome {Row : TypeMap} [ProvableType Row] (table : Table F Row)
    (_h : table.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Contains { table := table.toRaw, entry } =
      Contains { table := { table with staticRows := none }.toRaw, entry } :=
  rfl

/-- The soundness statement of a lookup into `table.toRaw` is that of the lookup into the same
table without static rows. -/
@[circuit_norm]
theorem soundness_toRaw_of_isSome {Row : TypeMap} [ProvableType Row] (table : Table F Row)
    (_h : table.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Soundness { table := table.toRaw, entry } =
      Soundness { table := { table with staticRows := none }.toRaw, entry } :=
  rfl

/-- The completeness statement of a lookup into `table.toRaw` is that of the lookup into the same
table without static rows. -/
@[circuit_norm]
theorem completeness_toRaw_of_isSome {Row : TypeMap} [ProvableType Row] (table : Table F Row)
    (_h : table.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Completeness { table := table.toRaw, entry } =
      Completeness { table := { table with staticRows := none }.toRaw, entry } :=
  rfl

/-! A lookup into a table chosen by `if` does not read the static rows of either branch. Each lemma
below replaces one branch that has static rows with the same table without them. The hypothesis
`_h` restricts each equation to a branch with static rows. So `simp` does not rewrite a branch
without them again. The lemmas on `Lookup.Soundness` and `Lookup.Completeness` have high priority.
Then `simp` applies them before `soundness_mk`, `completeness_mk`, `soundess_def` and
`completeness_def`. These state the lookup through `Table.Soundness` or `Table.Completeness` of the
`if`, where the static rows of the branches stay. The lemmas match `ite` only. The rows stay in a
branch that is itself an `if`. They also stay in a table chosen by `cond`, or by a `dite` that
`simp` does not turn into an `ite`. -/

/-- Let the first branch of a table chosen by `if` have static rows. A lookup into the table holds
exactly where it holds with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem contains_ite_left {Row : TypeMap} [ProvableType Row] (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : A.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Contains { table := (if c then A else B).toRaw, entry } =
      Contains { table := (if c then { A with staticRows := none } else B).toRaw, entry } :=
  (apply_ite (fun T : Table F Row => Contains { table := T.toRaw, entry }) c A B).trans
    (apply_ite (fun T : Table F Row => Contains { table := T.toRaw, entry }) c
      { A with staticRows := none } B).symm

/-- Let the second branch of a table chosen by `if` have static rows. A lookup into the table holds
exactly where it holds with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem contains_ite_right {Row : TypeMap} [ProvableType Row] (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : B.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Contains { table := (if c then A else B).toRaw, entry } =
      Contains { table := (if c then A else { B with staticRows := none }).toRaw, entry } :=
  (apply_ite (fun T : Table F Row => Contains { table := T.toRaw, entry }) c A B).trans
    (apply_ite (fun T : Table F Row => Contains { table := T.toRaw, entry }) c A
      { B with staticRows := none }).symm

/-- Let the first branch of a table chosen by `if` have static rows. The soundness statement of a
lookup into the table is the same with this branch replaced by the same table without them. -/
@[circuit_norm high]
theorem soundness_ite_left {Row : TypeMap} [ProvableType Row] (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : A.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Soundness { table := (if c then A else B).toRaw, entry } =
      Soundness { table := (if c then { A with staticRows := none } else B).toRaw, entry } :=
  (apply_ite (fun T : Table F Row => Soundness { table := T.toRaw, entry }) c A B).trans
    (apply_ite (fun T : Table F Row => Soundness { table := T.toRaw, entry }) c
      { A with staticRows := none } B).symm

/-- Let the second branch of a table chosen by `if` have static rows. The soundness statement of a
lookup into the table is the same with this branch replaced by the same table without them. -/
@[circuit_norm high]
theorem soundness_ite_right {Row : TypeMap} [ProvableType Row] (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : B.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Soundness { table := (if c then A else B).toRaw, entry } =
      Soundness { table := (if c then A else { B with staticRows := none }).toRaw, entry } :=
  (apply_ite (fun T : Table F Row => Soundness { table := T.toRaw, entry }) c A B).trans
    (apply_ite (fun T : Table F Row => Soundness { table := T.toRaw, entry }) c A
      { B with staticRows := none }).symm

/-- Let the first branch of a table chosen by `if` have static rows. The completeness statement of
a lookup into the table is the same with this branch replaced by the same table without them. -/
@[circuit_norm high]
theorem completeness_ite_left {Row : TypeMap} [ProvableType Row] (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : A.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Completeness { table := (if c then A else B).toRaw, entry } =
      Completeness { table := (if c then { A with staticRows := none } else B).toRaw, entry } :=
  (apply_ite (fun T : Table F Row => Completeness { table := T.toRaw, entry }) c A B).trans
    (apply_ite (fun T : Table F Row => Completeness { table := T.toRaw, entry }) c
      { A with staticRows := none } B).symm

/-- Let the second branch of a table chosen by `if` have static rows. The completeness statement of
a lookup into the table is the same with this branch replaced by the same table without them. -/
@[circuit_norm high]
theorem completeness_ite_right {Row : TypeMap} [ProvableType Row] (c : Prop) [Decidable c]
    (A B : Table F Row) (_h : B.staticRows.isSome) (entry : Vector (Expression F) (size Row)) :
    Completeness { table := (if c then A else B).toRaw, entry } =
      Completeness { table := (if c then A else { B with staticRows := none }).toRaw, entry } :=
  (apply_ite (fun T : Table F Row => Completeness { table := T.toRaw, entry }) c A B).trans
    (apply_ite (fun T : Table F Row => Completeness { table := T.toRaw, entry }) c A
      { B with staticRows := none }).symm

/-- A lookup into a raw table literal holds exactly where the lookup into the same literal with
`staticRows := none` holds. For a literal without static rows both sides are the same term, so
`simp` leaves it as it is. -/
@[circuit_norm]
theorem contains_mk_staticRows (name : String) (arity : ℕ)
    {Contains Soundness Completeness : Array (Vector F arity) → Vector F arity → Prop}
    (imply_soundness : ∀ table row, Contains table row → Soundness table row)
    (implied_by_completeness : ∀ table row, Completeness table row → Contains table row)
    (staticRows : Option (StaticRows (Vector F arity) Contains))
    (entry : Vector (Expression F) arity) :
    Lookup.Contains
        { table := RawTable.mk name arity Contains Soundness Completeness imply_soundness
            implied_by_completeness staticRows, entry } =
      Lookup.Contains
          { table := RawTable.mk name arity Contains Soundness Completeness imply_soundness
              implied_by_completeness none, entry } :=
  rfl

/-- The soundness statement of a lookup into a raw table literal is that of the lookup into the
same literal with `staticRows := none`. For a literal without static rows both sides are the same
term, so `simp` leaves it as it is. -/
@[circuit_norm]
theorem soundness_mk_staticRows (name : String) (arity : ℕ)
    {Contains Soundness Completeness : Array (Vector F arity) → Vector F arity → Prop}
    (imply_soundness : ∀ table row, Contains table row → Soundness table row)
    (implied_by_completeness : ∀ table row, Completeness table row → Contains table row)
    (staticRows : Option (StaticRows (Vector F arity) Contains))
    (entry : Vector (Expression F) arity) :
    Lookup.Soundness
        { table := RawTable.mk name arity Contains Soundness Completeness imply_soundness
            implied_by_completeness staticRows, entry } =
      Lookup.Soundness
          { table := RawTable.mk name arity Contains Soundness Completeness imply_soundness
              implied_by_completeness none, entry } :=
  rfl

/-- The completeness statement of a lookup into a raw table literal is that of the lookup into
the same literal with `staticRows := none`. For a literal without static rows both sides are the
same term, so `simp` leaves it as it is. -/
@[circuit_norm]
theorem completeness_mk_staticRows (name : String) (arity : ℕ)
    {Contains Soundness Completeness : Array (Vector F arity) → Vector F arity → Prop}
    (imply_soundness : ∀ table row, Contains table row → Soundness table row)
    (implied_by_completeness : ∀ table row, Completeness table row → Contains table row)
    (staticRows : Option (StaticRows (Vector F arity) Contains))
    (entry : Vector (Expression F) arity) :
    Lookup.Completeness
        { table := RawTable.mk name arity Contains Soundness Completeness imply_soundness
            implied_by_completeness staticRows, entry } =
      Lookup.Completeness
          { table := RawTable.mk name arity Contains Soundness Completeness imply_soundness
              implied_by_completeness none, entry } :=
  rfl

/-- If the table of `lookup` has static rows, `lookup.Contains env` holds exactly if the entry
evaluated in `env` is one of these rows. For a table built with `Table.fromStatic`, `rfl` proves
the hypothesis `h`. Rewrite with this lemma before `circuit_norm`, which replaces the static rows
of the table with `none`. -/
theorem contains_iff_of_isSome {lookup : Lookup F} (h : lookup.table.staticRows.isSome)
    (env : Environment F) :
    lookup.Contains env ↔ ∃ i, lookup.entry.map env = (lookup.table.staticRows.get h).row i :=
  (lookup.table.staticRows.get h).contains_iff _ _

end Lookup

variable {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]

structure StaticTable (F : Type) (Row : TypeMap) [ProvableType Row] where
  name : String
  length : ℕ
  row : Fin length → Row F
  -- TODO this would make sense if we had separate input and output types,
  -- and the lookup would automatically witness the output given the input.
  -- then we could weaken completeness to be `index input < length`!
  index : Row F → ℕ
  Spec : Row F → Prop
  contains_iff : ∀ t, (∃ i, t = row i) ↔ Spec t

namespace StaticTable
def Contains (table : StaticTable F Row) (row : Row F) :=
  ∃ i : Fin table.length, row = table.row i

@[circuit_norm]
def toTable (table : StaticTable F Row) : Table F Row where
  name := table.name
  Contains _ row := ∃ i, row = table.row i
  Soundness _ := table.Spec
  Completeness _ := table.Spec
  imply_soundness _ row := (table.contains_iff row).mp
  implied_by_completeness _ row := (table.contains_iff row).mpr
  staticRows := some { length := table.length, row := table.row, contains_iff _ _ := .rfl }
end StaticTable

@[circuit_norm]
def Table.fromStatic (table : StaticTable F Row) : Table F Row :=
  StaticTable.toTable table

namespace Table

/-- Read a typed row from committed prover data. -/
def dataGet (table : Table F Row) (row : U64Expr F) : Row (FExpr F) :=
  Witgen.dataGet table.name Row row

/-- Read a typed row from prover hints. -/
def hintGet (table : Table F Row) (row : U64Expr F) : Row (FExpr F) :=
  fromElements <| Vector.mapFinRange (size Row) fun col =>
    FExpr.hintGet table.name (size Row) row col

@[circuit_norm]
lemma eval_dataGet [FiniteField F] (table : Table F Row) (row : U64Expr F) (ctx : Ctx F) :
    Witgen.eval ctx (table.dataGet row) =
      ((ctx.env.data.getTable table)[(row.eval ctx).toNat]?.getD default) := by
  exact Witgen.eval_dataGet table.name Row row ctx

@[circuit_norm]
lemma eval_hintGet [FiniteField F] (table : Table F Row) (row : U64Expr F) (ctx : Ctx F) :
    Witgen.eval ctx (table.hintGet row) =
      fromElements (((ctx.env.hint table.name (size Row))[(row.eval ctx).toNat]?).getD default) := by
  simp only [Witgen.eval, hintGet]
  rw [ProvableType.fromElements_eq_iff, ProvableType.toElements_fromElements, Vector.map_mapFinRange]
  simp only [Witgen.FExprOver.eval, WitgenEnv.hint_eq]
  by_cases h : (row.eval ctx).toNat < (ctx.env.hint table.name (size Row)).size
  · simp [h]
    rw [ProvableType.toElements_fromElements, Vector.mapFinRange_eq_self]
  · simp [h, Vector.mapFinRange_eq_self]
    simp only [default, ProvableType.toElements_fromElements]

/-- `Table.dataGet` does not read the static rows of the table: it reads the same row of the
table without them. The hypothesis `_h` restricts the equation to tables with static rows, so that
`simp` does not rewrite a table without them again. -/
@[circuit_norm]
theorem dataGet_of_isSome (table : Table F Row) (_h : table.staticRows.isSome) (row : U64Expr F) :
    table.dataGet row = dataGet { table with staticRows := none } row :=
  rfl

/-- `Table.hintGet` does not read the static rows of the table: it reads the same row of the
table without them. The hypothesis `_h` restricts the equation to tables with static rows, so that
`simp` does not rewrite a table without them again. -/
@[circuit_norm]
theorem hintGet_of_isSome (table : Table F Row) (_h : table.staticRows.isSome) (row : U64Expr F) :
    table.hintGet row = hintGet { table with staticRows := none } row :=
  rfl

/-- Let the first branch of a table chosen by `if` have static rows. `Table.dataGet` of the table
reads the same row with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem dataGet_ite_left (c : Prop) [Decidable c] (A B : Table F Row) (_h : A.staticRows.isSome)
    (row : U64Expr F) :
    (if c then A else B).dataGet row =
      (if c then { A with staticRows := none } else B).dataGet row :=
  (apply_ite (dataGet · row) c A B).trans
    (apply_ite (dataGet · row) c { A with staticRows := none } B).symm

/-- Let the second branch of a table chosen by `if` have static rows. `Table.dataGet` of the table
reads the same row with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem dataGet_ite_right (c : Prop) [Decidable c] (A B : Table F Row) (_h : B.staticRows.isSome)
    (row : U64Expr F) :
    (if c then A else B).dataGet row =
      (if c then A else { B with staticRows := none }).dataGet row :=
  (apply_ite (dataGet · row) c A B).trans
    (apply_ite (dataGet · row) c A { B with staticRows := none }).symm

/-- Let the first branch of a table chosen by `if` have static rows. `Table.hintGet` of the table
reads the same row with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem hintGet_ite_left (c : Prop) [Decidable c] (A B : Table F Row) (_h : A.staticRows.isSome)
    (row : U64Expr F) :
    (if c then A else B).hintGet row =
      (if c then { A with staticRows := none } else B).hintGet row :=
  (apply_ite (hintGet · row) c A B).trans
    (apply_ite (hintGet · row) c { A with staticRows := none } B).symm

/-- Let the second branch of a table chosen by `if` have static rows. `Table.hintGet` of the table
reads the same row with this branch replaced by the same table without them. -/
@[circuit_norm]
theorem hintGet_ite_right (c : Prop) [Decidable c] (A B : Table F Row) (_h : B.staticRows.isSome)
    (row : U64Expr F) :
    (if c then A else B).hintGet row =
      (if c then A else { B with staticRows := none }).hintGet row :=
  (apply_ite (hintGet · row) c A B).trans
    (apply_ite (hintGet · row) c A { B with staticRows := none }).symm

end Table

end Clean
