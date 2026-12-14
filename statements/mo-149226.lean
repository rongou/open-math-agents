import Mathlib.ModelTheory.Semantics
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Ring.Equiv

/-!
# Cardinality of Grothendieck Rings in Model Theory (mo-149226)

Formalizes the Krajíček–Scanlon Grothendieck ring `K₀(M)` of a first-order structure `M`
(with parameters in `M`) and addresses MathOverflow question 149226 on finite cardinalities
of `K₀(M)`:

1. **Universal property** (Krajíček–Scanlon, Theorem 3.2): ring homomorphisms `K₀(M) →+* R`
   correspond bijectively to weak Euler characteristics `χ : DefSet L M → R`.
2. **Triviality (`|K₀(M)| = 1`)**: `K₀(M)` is trivial (`Subsingleton`) if and only if there
   exists a definable set `A` and a point `a ∈ A` with a definable bijection `A → A \ {a}`.
3. **Finite Grothendieck ring of cardinality 1**: the infinite successor structure `(ℕ, S)`
   has trivial (hence finite, cardinality 1) Grothendieck ring `K₀(ℕ, S)`.
4. **Finite structures**: every finite nontrivial structure `M` has `K₀(M) ≃+* ℤ`, hence
   infinite Grothendieck ring.
5. **Cardinality 2 characterization** (Emil Jeřábek's criterion): `K₀(M) ≃+* ZMod 2` if and
   only if no definable set is in definable bijection with itself minus a point, `2 = 0` in
   `K₀(M)`, and every definable set has class `0` or `1` in `K₀(M)`.
6. **Analysis of the two conditions in mo-149226**: a definable bijection `M → M \ {a, b}`
   (`a ≠ b`) and `M → M × M` force `2 = 0` and `[M]^2 = [M]` in `K₀(M)`.
-/

namespace OMA.S_mo_149226

open FirstOrder Language

/-- A definable subset of `M^arity` (with parameters from `M`). -/
structure DefSet (L : Language.{0, 0}) (M : Type) where
  /-- Number of free object variables (ambient power `M^arity`). -/
  arity : ℕ
  /-- Defining formula with parameters in `M` and object variables in `Fin arity`. -/
  formula : L.Formula (M ⊕ Fin arity)

/-- The extension of a definable set `A` as a subset of `Fin A.arity → M`. -/
def DefSet.ext {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A : DefSet L M) : Set (Fin A.arity → M) :=
  { x | A.formula.Realize (Sum.elim id x) }

/-- First-order formula asserting `v (f i) = v (g i)` for all `i : Fin n`. -/
def eqVars {L : Language.{0, 0}} {α : Type} {n : ℕ} (f g : Fin n → α) : L.Formula α :=
  Fin.foldr n (fun i acc => (Term.var (f i)).equal (Term.var (g i)) ⊓ acc) ⊤

private def realize_eqVars_box {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M) :
    PLift ((eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i)) := ⟨by
  induction n with
  | zero => simp [eqVars, Fin.foldr_zero]
  | succ n ih =>
    simp only [eqVars, Fin.foldr_succ, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var]
    have hih := ih (fun i => f i.succ) (fun i => g i.succ)
    change _ ∧ (eqVars (L := L) (fun i => f i.succ) (fun i => g i.succ)).Realize v ↔ _
    exact ⟨fun ⟨h0, hs⟩ => Fin.forall_fin_succ.2 ⟨h0, hih.1 hs⟩,
      fun h => ⟨h 0, hih.2 (fun i => h i.succ)⟩⟩⟩

/-- First-order formula asserting `x i = a i` for all `i : Fin n`. -/
def eqTuple {L : Language.{0, 0}} {M : Type} {n : ℕ} (a : Fin n → M) :
    L.Formula (M ⊕ Fin n) :=
  eqVars (Sum.inr) (Sum.inl ∘ a)

/-- The empty definable set in `M^0`. -/
def emptySet (L : Language.{0, 0}) (M : Type) : DefSet L M :=
  ⟨0, (⊥ : L.Formula (M ⊕ Fin 0))⟩

/-- The canonical singleton definable set in `M^0`. -/
def unitSet (L : Language.{0, 0}) (M : Type) : DefSet L M :=
  ⟨0, (⊤ : L.Formula (M ⊕ Fin 0))⟩

/-- The universe `M` itself as a definable subset of `M^1`. -/
def univSet (L : Language.{0, 0}) (M : Type) : DefSet L M :=
  ⟨1, (⊤ : L.Formula (M ⊕ Fin 1))⟩

/-- Remove a single point `a` from a definable set `A`. -/
def erasePoint {L : Language.{0, 0}} {M : Type} (A : DefSet L M)
    (a : Fin A.arity → M) : DefSet L M :=
  ⟨A.arity, A.formula ⊓ (eqTuple a).not⟩

/-- Remove two points `a, b` from a definable set `A`. -/
def eraseTwoPoints {L : Language.{0, 0}} {M : Type} (A : DefSet L M)
    (a b : Fin A.arity → M) : DefSet L M :=
  ⟨A.arity, A.formula ⊓ (eqTuple a).not ⊓ (eqTuple b).not⟩

/-- Chosen pair of distinct parameters in a nontrivial structure `M`. -/
noncomputable def tagZero {M : Type} [Nontrivial M] : M :=
  Classical.choose (exists_pair_ne M)

/-- Second chosen parameter in a nontrivial structure `M`, distinct from `tagZero`. -/
noncomputable def tagOne {M : Type} [Nontrivial M] : M :=
  Classical.choose (Classical.choose_spec (exists_pair_ne M))

private def tagZero_ne_tagOne_box {M : Type} [Nontrivial M] : PLift ((tagZero : M) ≠ tagOne) :=
  ⟨Classical.choose_spec (Classical.choose_spec (exists_pair_ne M))⟩

/-- Definable disjoint union `A ⊔ B` embedded in `M^(1 + (A.arity + B.arity))`. -/
noncomputable abbrev disjUnion {L : Language.{0, 0}} {M : Type} [Nontrivial M]
    (A B : DefSet L M) : DefSet L M :=
  let c0 : M := tagZero
  let c1 : M := tagOne
  let m := A.arity
  let n := B.arity
  let leftTag : L.Formula (M ⊕ Fin (1 + (m + n))) :=
    (Term.var (Sum.inr 0)).equal (Term.var (Sum.inl c0)) ⊓
      A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Fin.natAdd 1 (Fin.castAdd n i)))) ⊓
      eqVars (fun j : Fin n => Sum.inr (Fin.natAdd 1 (Fin.natAdd m j))) (fun _ => Sum.inl c0)
  let rightTag : L.Formula (M ⊕ Fin (1 + (m + n))) :=
    (Term.var (Sum.inr 0)).equal (Term.var (Sum.inl c1)) ⊓
      eqVars (fun i : Fin m => Sum.inr (Fin.natAdd 1 (Fin.castAdd n i))) (fun _ => Sum.inl c0) ⊓
      B.formula.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd 1 (Fin.natAdd m j))))
  ⟨1 + (m + n), leftTag ⊔ rightTag⟩

/-- Definable Cartesian product `A × B` in `M^(A.arity + B.arity)`. -/
abbrev prodSet {L : Language.{0, 0}} {M : Type} (A B : DefSet L M) : DefSet L M :=
  ⟨A.arity + B.arity,
    A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Fin.castAdd B.arity i))) ⊓
    B.formula.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd A.arity j)))⟩

/-- A definable bijection between `A` and `B`, given by a definable graph in `A.arity + B.arity`. -/
structure DefBijection {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) where
  /-- Formula defining the graph of the bijection. -/
  graph : L.Formula (M ⊕ (Fin A.arity ⊕ Fin B.arity))
  /-- Left projection lands in `A.ext`. -/
  graph_mem_left : ∀ x y, graph.Realize (Sum.elim id (Sum.elim x y)) → x ∈ A.ext
  /-- Right projection lands in `B.ext`. -/
  graph_mem_right : ∀ x y, graph.Realize (Sum.elim id (Sum.elim x y)) → y ∈ B.ext
  /-- Every `x ∈ A.ext` has a unique partner `y`. -/
  left_unique : ∀ x ∈ A.ext, ∃! y, graph.Realize (Sum.elim id (Sum.elim x y))
  /-- Every `y ∈ B.ext` has a unique partner `x`. -/
  right_unique : ∀ y ∈ B.ext, ∃! x, graph.Realize (Sum.elim id (Sum.elim x y))

private def sum_elim_left_comp_box {M : Type} {m n : ℕ} (x : Fin m → M) (y : Fin n → M) :
    PLift (Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) =
      Sum.elim id x) := ⟨by
  ext s; rcases s with m | i <;> rfl⟩

private def sum_elim_swap_comp_box {M : Type} {m n : ℕ} (x : Fin m → M) (y : Fin n → M) :
    PLift (Sum.elim id (Sum.elim y x) ∘ Sum.elim Sum.inl (fun z => Sum.inr z.swap) =
      Sum.elim id (Sum.elim x y)) := ⟨by
  ext s; rcases s with m | (a | b) <;> rfl⟩

/-- Identity definable bijection `A → A`. -/
def DefBijection.refl {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A : DefSet L M) : DefBijection A A := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have sum_elim_left_comp : ∀ {m n : ℕ} (x : Fin m → M) (y : Fin n → M),
      Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) =
        Sum.elim id x := fun x y => (sum_elim_left_comp_box x y).down
  exact {
  graph := A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    eqVars (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
  graph_mem_left x y h := by
    simp only [Formula.realize_inf, Formula.realize_relabel, sum_elim_left_comp] at h
    exact h.1
  graph_mem_right x y h := by
    simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl, sum_elim_left_comp] at h
    have hxy : x = y := funext h.2
    rw [← hxy]
    exact h.1
  left_unique x hx := by
    refine ⟨x, ?_, fun y hy => ?_⟩
    · simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
        Sum.elim_inr, Sum.elim_inl, sum_elim_left_comp]
      exact ⟨hx, fun _ => trivial⟩
    · simp only [Formula.realize_inf, realize_eqVars, Sum.elim_inr, Sum.elim_inl] at hy
      exact (funext hy.2).symm
  right_unique y hy := by
    refine ⟨y, ?_, fun x hx => ?_⟩
    · simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
        Sum.elim_inr, Sum.elim_inl, sum_elim_left_comp]
      exact ⟨hy, fun _ => trivial⟩
    · simp only [Formula.realize_inf, realize_eqVars, Sum.elim_inr, Sum.elim_inl] at hx
      exact funext hx.2 }

/-- Inverse definable bijection `B → A`. -/
def DefBijection.symm {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {A B : DefSet L M} (f : DefBijection A B) : DefBijection B A := by
  have sum_elim_swap_comp : ∀ {m n : ℕ} (x : Fin m → M) (y : Fin n → M),
      Sum.elim id (Sum.elim y x) ∘ Sum.elim Sum.inl (fun z => Sum.inr z.swap) =
        Sum.elim id (Sum.elim x y) := fun x y => (sum_elim_swap_comp_box x y).down
  exact {
  graph := f.graph.relabel (Sum.elim Sum.inl (fun x => Sum.inr x.swap))
  graph_mem_left y x h := by
    rw [Formula.realize_relabel, sum_elim_swap_comp] at h
    exact f.graph_mem_right x y h
  graph_mem_right y x h := by
    rw [Formula.realize_relabel, sum_elim_swap_comp] at h
    exact f.graph_mem_left x y h
  left_unique y hy := by
    obtain ⟨x, hx, huniq⟩ := f.right_unique y hy
    refine ⟨x, ?_, fun x' hx' => huniq x' ?_⟩
    · dsimp only; rw [Formula.realize_relabel, sum_elim_swap_comp]; exact hx
    · dsimp only at hx'; rw [Formula.realize_relabel, sum_elim_swap_comp] at hx'; exact hx'
  right_unique x hx := by
    obtain ⟨y, hy, huniq⟩ := f.left_unique x hx
    refine ⟨y, ?_, fun y' hy' => huniq y' ?_⟩
    · dsimp only; rw [Formula.realize_relabel, sum_elim_swap_comp]; exact hy
    · dsimp only at hy'; rw [Formula.realize_relabel, sum_elim_swap_comp] at hy'; exact hy' }

private def realize_formula_relabel_zero_box {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {α β : Type} (φ : L.Formula α) (g : α → β) (v : β → M) (xs : Fin 0 → M) :
    PLift (BoundedFormula.Realize (φ.relabel g) v xs ↔ φ.Realize (v ∘ g)) := ⟨by
  rw [show xs = default from Subsingleton.elim _ _]
  exact Formula.realize_relabel⟩

private def sum_elim_trans_left_box {M : Type} {a b c : ℕ}
    (x : Fin a → M) (y : Fin b → M) (z : Fin c → M) :
    PLift (Sum.elim (Sum.elim id (Sum.elim x z)) y ∘
        Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i))) Sum.inr) =
      Sum.elim id (Sum.elim x y)) := ⟨by
  ext s; rcases s with m | (i | j) <;> rfl⟩

private def sum_elim_trans_right_box {M : Type} {a b c : ℕ}
    (x : Fin a → M) (y : Fin b → M) (z : Fin c → M) :
    PLift (Sum.elim (Sum.elim id (Sum.elim x z)) y ∘
        Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim Sum.inr (fun k => Sum.inl (Sum.inr (Sum.inr k)))) =
      Sum.elim id (Sum.elim y z)) := ⟨by
  ext s; rcases s with m | (j | k) <;> rfl⟩

/-- Composition of definable bijections `A → B` and `B → C`. -/
def DefBijection.trans {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {A B C : DefSet L M} (f : DefBijection A B) (g : DefBijection B C) :
    DefBijection A C := by
  have realize_formula_relabel_zero : ∀ {α β : Type} (φ : L.Formula α) (g : α → β) (v : β → M) (xs : Fin 0 → M),
      BoundedFormula.Realize (φ.relabel g) v xs ↔ φ.Realize (v ∘ g) :=
    fun φ g v xs => (realize_formula_relabel_zero_box φ g v xs).down
  have sum_elim_trans_left : ∀ {a b c : ℕ} (x : Fin a → M) (y : Fin b → M) (z : Fin c → M),
      Sum.elim (Sum.elim id (Sum.elim x z)) y ∘
          Sum.elim (Sum.inl ∘ Sum.inl)
            (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i))) Sum.inr) =
        Sum.elim id (Sum.elim x y) := fun x y z => (sum_elim_trans_left_box x y z).down
  have sum_elim_trans_right : ∀ {a b c : ℕ} (x : Fin a → M) (y : Fin b → M) (z : Fin c → M),
      Sum.elim (Sum.elim id (Sum.elim x z)) y ∘
          Sum.elim (Sum.inl ∘ Sum.inl)
            (Sum.elim Sum.inr (fun k => Sum.inl (Sum.inr (Sum.inr k)))) =
        Sum.elim id (Sum.elim y z) := fun x y z => (sum_elim_trans_right_box x y z).down
  exact {
  graph :=
    let f' : L.Formula ((M ⊕ (Fin A.arity ⊕ Fin C.arity)) ⊕ Fin B.arity) :=
      f.graph.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
        (Sum.elim (fun a => Sum.inl (Sum.inr (Sum.inl a))) Sum.inr))
    let g' : L.Formula ((M ⊕ (Fin A.arity ⊕ Fin C.arity)) ⊕ Fin B.arity) :=
      g.graph.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
        (Sum.elim Sum.inr (fun c => Sum.inl (Sum.inr (Sum.inr c)))))
    (BoundedFormula.relabel id (f' ⊓ g')).exs
  graph_mem_left x z h := by
    rw [BoundedFormula.realize_exs] at h
    obtain ⟨y, hy⟩ := h
    rw [BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
      realize_formula_relabel_zero, realize_formula_relabel_zero] at hy
    rw [Function.comp_id, sum_elim_trans_left] at hy
    exact f.graph_mem_left x _ hy.1
  graph_mem_right x z h := by
    rw [BoundedFormula.realize_exs] at h
    obtain ⟨y, hy⟩ := h
    rw [BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
      realize_formula_relabel_zero, realize_formula_relabel_zero] at hy
    rw [Function.comp_id, sum_elim_trans_right] at hy
    exact g.graph_mem_right _ z hy.2
  left_unique x hx := by
    obtain ⟨y, hy, hyu⟩ := f.left_unique x hx
    have hyB : y ∈ B.ext := f.graph_mem_right x y hy
    obtain ⟨z, hz, hzu⟩ := g.left_unique y hyB
    refine ⟨z, ?_, ?_⟩
    · dsimp only; rw [BoundedFormula.realize_exs]
      refine ⟨y ∘ Fin.castAdd 0, ?_⟩
      rw [BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
        realize_formula_relabel_zero, realize_formula_relabel_zero,
        Function.comp_id, sum_elim_trans_left, sum_elim_trans_right]
      exact ⟨hy, hz⟩
    · intro z' hz'
      dsimp only at hz'; rw [BoundedFormula.realize_exs] at hz'
      obtain ⟨y', hy'⟩ := hz'
      rw [BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
        realize_formula_relabel_zero, realize_formula_relabel_zero,
        Function.comp_id, sum_elim_trans_left, sum_elim_trans_right] at hy'
      have hy_eq : y' ∘ Fin.castAdd 0 = y := hyu _ hy'.1
      have hg' := hy'.2
      rw [hy_eq] at hg'
      exact hzu z' hg'
  right_unique z hz := by
    obtain ⟨y, hy, hyu⟩ := g.right_unique z hz
    have hyB : y ∈ B.ext := g.graph_mem_left y z hy
    obtain ⟨x, hx, hxu⟩ := f.right_unique y hyB
    refine ⟨x, ?_, ?_⟩
    · dsimp only; rw [BoundedFormula.realize_exs]
      refine ⟨y ∘ Fin.castAdd 0, ?_⟩
      rw [BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
        realize_formula_relabel_zero, realize_formula_relabel_zero,
        Function.comp_id, sum_elim_trans_left, sum_elim_trans_right]
      exact ⟨hx, hy⟩
    · intro x' hx'
      dsimp only at hx'; rw [BoundedFormula.realize_exs] at hx'
      obtain ⟨y', hy'⟩ := hx'
      rw [BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
        realize_formula_relabel_zero, realize_formula_relabel_zero,
        Function.comp_id, sum_elim_trans_left, sum_elim_trans_right] at hy'
      have hy_eq : y' ∘ Fin.castAdd 0 = y := hyu _ hy'.2
      have hf' := hy'.1
      rw [hy_eq] at hf'
      exact hxu x' hf' }

/-! ## Disjoint Union and Product Structural Helpers -/

private def disjLeft {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) : Fin m → M :=
  fun i => x (Fin.natAdd 1 (Fin.castAdd n i))

private def disjRight {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) : Fin n → M :=
  fun j => x (Fin.natAdd 1 (Fin.natAdd m j))

private def mkDisj {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    Fin (1 + (m + n)) → M :=
  fun i =>
    if h0 : i.1 = 0 then t
    else if h1 : i.1 - 1 < m then l ⟨i.1 - 1, h1⟩
    else r ⟨i.1 - 1 - m, by omega⟩

private def mkDisj_zero_box {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    PLift (mkDisj t l r 0 = t) := ⟨by
  simp [mkDisj]⟩

private def disjLeft_mkDisj_box {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    PLift (disjLeft (mkDisj t l r) = l) := ⟨by
  ext i
  simp [disjLeft, mkDisj]⟩

private def disjRight_mkDisj_box {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    PLift (disjRight (mkDisj t l r) = r) := ⟨by
  ext j
  have hj := j.isLt
  simp only [disjRight, mkDisj, Fin.natAdd, Fin.val_mk]
  split_ifs <;> try omega
  congr 1; exact Fin.ext (by dsimp; omega)⟩

private def mkDisj_eta_box {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) :
    PLift (mkDisj (x 0) (disjLeft x) (disjRight x) = x) := ⟨by
  ext i
  simp only [mkDisj, disjLeft, disjRight]
  split_ifs with h0 h1
  · congr 1; ext; exact h0.symm
  · congr 1; ext; simp [Fin.natAdd]; omega
  · congr 1; ext; simp [Fin.natAdd]; omega⟩

private def mem_disjUnion_iff_box {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M) :
    PLift (x ∈ (disjUnion A B).ext ↔
      (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
      (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext)) := ⟨by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  change (disjUnion A B).formula.Realize (Sum.elim id x) ↔ _
  dsimp only [disjUnion]
  simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    Term.realize_var, Formula.realize_relabel, realize_eqVars,
    Sum.elim_inr, Sum.elim_inl, id_eq]
  have hL : Sum.elim id x ∘ Sum.elim Sum.inl
      (fun i => Sum.inr (Fin.natAdd 1 (Fin.castAdd B.arity i))) = Sum.elim id (disjLeft x) := by
    ext s; rcases s with m | i <;> rfl
  have hR : Sum.elim id x ∘ Sum.elim Sum.inl
      (fun j => Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity j))) = Sum.elim id (disjRight x) := by
    ext s; rcases s with m | j <;> rfl
  rw [hL, hR]
  dsimp only [DefSet.ext]
  tauto⟩

private def prodLeft {m n : ℕ} {M : Type} (x : Fin (m + n) → M) : Fin m → M :=
  fun i => x (Fin.castAdd n i)

private def prodRight {m n : ℕ} {M : Type} (x : Fin (m + n) → M) : Fin n → M :=
  fun j => x (Fin.natAdd m j)

private def mkProd {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) : Fin (m + n) → M :=
  fun i => if h : i.1 < m then l ⟨i.1, h⟩ else r ⟨i.1 - m, by omega⟩

private def prodLeft_mkProd_box {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) :
    PLift (prodLeft (mkProd l r) = l) := ⟨by
  ext i
  simp [prodLeft, mkProd]⟩

private def prodRight_mkProd_box {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) :
    PLift (prodRight (mkProd l r) = r) := ⟨by
  ext j
  have hj := j.isLt
  simp only [prodRight, mkProd, Fin.natAdd, Fin.val_mk]
  split_ifs <;> try omega
  congr 1; exact Fin.ext (by dsimp; omega)⟩

private def mkProd_eta_box {m n : ℕ} {M : Type} (x : Fin (m + n) → M) :
    PLift (mkProd (prodLeft x) (prodRight x) = x) := ⟨by
  ext i
  simp only [mkProd, prodLeft, prodRight]
  split_ifs with h
  · rfl
  · congr 1; ext; simp [Fin.natAdd]; omega⟩

private def mem_prodSet_iff_box {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M) :
    PLift (x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext) := ⟨by
  change (prodSet A B).formula.Realize (Sum.elim id x) ↔ _
  dsimp only [prodSet]
  simp only [Formula.realize_inf, Formula.realize_relabel]
  have hL : Sum.elim id x ∘ Sum.elim Sum.inl (fun i => Sum.inr (Fin.castAdd B.arity i)) =
      Sum.elim id (prodLeft x) := by
    ext s; rcases s with m | i <;> rfl
  have hR : Sum.elim id x ∘ Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd A.arity j)) =
      Sum.elim id (prodRight x) := by
    ext s; rcases s with m | j <;> rfl
  rw [hL, hR]
  rfl⟩

/-- Congruence of `disjUnion` under definable bijections. -/
noncomputable def disjUnionCongr {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {A₁ B₁ A₂ B₂ : DefSet L M} (f : DefBijection A₁ B₁) (g : DefBijection A₂ B₂) :
    DefBijection (disjUnion A₁ A₂) (disjUnion B₁ B₂) := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have tagZero_ne_tagOne : (tagZero : M) ≠ tagOne := tagZero_ne_tagOne_box.down
  have mkDisj_zero : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      mkDisj t l r 0 = t := fun t l r => (mkDisj_zero_box t l r).down
  have disjLeft_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjLeft (mkDisj t l r) = l := fun t l r => (disjLeft_mkDisj_box t l r).down
  have disjRight_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjRight (mkDisj t l r) = r := fun t l r => (disjRight_mkDisj_box t l r).down
  have mkDisj_eta : ∀ {m n : ℕ} (x : Fin (1 + (m + n)) → M),
      mkDisj (x 0) (disjLeft x) (disjRight x) = x := fun x => (mkDisj_eta_box x).down
  have mem_disjUnion_iff : ∀ (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M),
      x ∈ (disjUnion A B).ext ↔
        (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
        (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) :=
    fun A B x => (mem_disjUnion_iff_box A B x).down
  exact {
  graph :=
    let c0 : M := tagZero
    let c1 : M := tagOne
    let leftX : L.Formula (M ⊕ (Fin (1 + (A₁.arity + A₂.arity)) ⊕ Fin (1 + (B₁.arity + B₂.arity)))) :=
      (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl c0)) ⊓
      (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl c0)) ⊓
      f.graph.relabel (Sum.elim Sum.inl (Sum.elim
        (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd A₂.arity i))))
        (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd B₂.arity j)))))) ⊓
      eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A₁.arity i)))) (fun _ => Sum.inl c0) ⊓
      eqVars (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd B₁.arity j)))) (fun _ => Sum.inl c0)
    let rightX : L.Formula (M ⊕ (Fin (1 + (A₁.arity + A₂.arity)) ⊕ Fin (1 + (B₁.arity + B₂.arity)))) :=
      (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl c1)) ⊓
      (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl c1)) ⊓
      eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd A₂.arity i)))) (fun _ => Sum.inl c0) ⊓
      eqVars (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd B₂.arity j)))) (fun _ => Sum.inl c0) ⊓
      g.graph.relabel (Sum.elim Sum.inl (Sum.elim
        (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A₁.arity i))))
        (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd B₁.arity j))))))
    leftX ⊔ rightX
  graph_mem_left x y h := by
    dsimp only at h
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl, id_eq] at h
    rw [mem_disjUnion_iff]
    rcases h with ⟨⟨⟨⟨hx0, _⟩, hf⟩, hxr⟩, _⟩ | ⟨⟨⟨⟨hx0, _⟩, hxl⟩, _⟩, hg⟩
    · left
      refine ⟨hx0, f.graph_mem_left (disjLeft x) (disjLeft y) ?_, hxr⟩
      convert hf using 2; ext s; rcases s with m | (a | b) <;> rfl
    · right
      refine ⟨hx0, hxl, g.graph_mem_left (disjRight x) (disjRight y) ?_⟩
      convert hg using 2; ext s; rcases s with m | (a | b) <;> rfl
  graph_mem_right x y h := by
    dsimp only at h
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl, id_eq] at h
    rw [mem_disjUnion_iff]
    rcases h with ⟨⟨⟨⟨_, hy0⟩, hf⟩, _⟩, hyr⟩ | ⟨⟨⟨⟨_, hy0⟩, _⟩, hyl⟩, hg⟩
    · left
      refine ⟨hy0, f.graph_mem_right (disjLeft x) (disjLeft y) ?_, hyr⟩
      convert hf using 2; ext s; rcases s with m | (a | b) <;> rfl
    · right
      refine ⟨hy0, hyl, g.graph_mem_right (disjRight x) (disjRight y) ?_⟩
      convert hg using 2; ext s; rcases s with m | (a | b) <;> rfl
  left_unique x hx := by
    rw [mem_disjUnion_iff] at hx
    rcases hx with ⟨hx0, hxl, hxr⟩ | ⟨hx0, hxl, hxr⟩
    · obtain ⟨yl, hyl, hylu⟩ := f.left_unique (disjLeft x) hxl
      refine ⟨mkDisj tagZero yl (fun _ => tagZero), ?_, ?_⟩
      · dsimp only
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq, mkDisj_zero]
        left
        refine ⟨⟨⟨⟨hx0, trivial⟩, ?_⟩, hxr⟩, fun j => congrFun (disjRight_mkDisj tagZero yl (fun _ => tagZero)) j⟩
        convert hyl using 2; ext s
        rcases s with m | (a | b)
        · rfl
        · rfl
        · exact congrFun (disjLeft_mkDisj tagZero yl (fun _ => tagZero)) b
      · intro y hy
        dsimp only at hy
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq] at hy
        rcases hy with ⟨⟨⟨⟨_, hy0⟩, hf⟩, _⟩, hyr⟩ | ⟨⟨⟨⟨hx1, _⟩, _⟩, _⟩, _⟩
        · have hf' : f.graph.Realize (Sum.elim id (Sum.elim (disjLeft x) (disjLeft y))) := by
            convert hf using 2; ext s; rcases s with m | (a | b) <;> rfl
          have hyl_eq : disjLeft y = yl := hylu _ hf'
          have hyr' : disjRight y = fun _ => tagZero := funext hyr
          rw [← mkDisj_eta y, hy0, hyl_eq, hyr']
        · exact absurd (hx0.symm.trans hx1) tagZero_ne_tagOne
    · obtain ⟨yr, hyr, hyru⟩ := g.left_unique (disjRight x) hxr
      refine ⟨mkDisj tagOne (fun _ => tagZero) yr, ?_, ?_⟩
      · dsimp only
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq, mkDisj_zero]
        right
        refine ⟨⟨⟨⟨hx0, trivial⟩, hxl⟩, fun i => congrFun (disjLeft_mkDisj tagOne (fun _ => tagZero) yr) i⟩, ?_⟩
        convert hyr using 2; ext s
        rcases s with m | (a | b)
        · rfl
        · rfl
        · exact congrFun (disjRight_mkDisj tagOne (fun _ => tagZero) yr) b
      · intro y hy
        dsimp only at hy
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq] at hy
        rcases hy with ⟨⟨⟨⟨hx0', _⟩, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨_, hy0⟩, _⟩, hyl⟩, hg⟩
        · exact absurd (hx0'.symm.trans hx0) tagZero_ne_tagOne
        · have hg' : g.graph.Realize (Sum.elim id (Sum.elim (disjRight x) (disjRight y))) := by
            convert hg using 2; ext s; rcases s with m | (a | b) <;> rfl
          have hyr_eq : disjRight y = yr := hyru _ hg'
          have hyl' : disjLeft y = fun _ => tagZero := funext hyl
          rw [← mkDisj_eta y, hy0, hyl', hyr_eq]
  right_unique y hy := by
    rw [mem_disjUnion_iff] at hy
    rcases hy with ⟨hy0, hyl, hyr⟩ | ⟨hy0, hyl, hyr⟩
    · obtain ⟨xl, hxl, hxlu⟩ := f.right_unique (disjLeft y) hyl
      refine ⟨mkDisj tagZero xl (fun _ => tagZero), ?_, ?_⟩
      · dsimp only
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq, mkDisj_zero]
        left
        refine ⟨⟨⟨⟨trivial, hy0⟩, ?_⟩, fun j => congrFun (disjRight_mkDisj tagZero xl (fun _ => tagZero)) j⟩, hyr⟩
        convert hxl using 2; ext s
        rcases s with m | (a | b)
        · rfl
        · exact congrFun (disjLeft_mkDisj tagZero xl (fun _ => tagZero)) a
        · rfl
      · intro x hx
        dsimp only at hx
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq] at hx
        rcases hx with ⟨⟨⟨⟨hx0, _⟩, hf⟩, hxr⟩, _⟩ | ⟨⟨⟨⟨_, hy1⟩, _⟩, _⟩, _⟩
        · have hf' : f.graph.Realize (Sum.elim id (Sum.elim (disjLeft x) (disjLeft y))) := by
            convert hf using 2; ext s; rcases s with m | (a | b) <;> rfl
          have hxl_eq : disjLeft x = xl := hxlu _ hf'
          have hxr' : disjRight x = fun _ => tagZero := funext hxr
          rw [← mkDisj_eta x, hx0, hxl_eq, hxr']
        · exact absurd (hy0.symm.trans hy1) tagZero_ne_tagOne
    · obtain ⟨xr, hxr, hxru⟩ := g.right_unique (disjRight y) hyr
      refine ⟨mkDisj tagOne (fun _ => tagZero) xr, ?_, ?_⟩
      · dsimp only
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq, mkDisj_zero]
        right
        refine ⟨⟨⟨⟨trivial, hy0⟩, fun i => congrFun (disjLeft_mkDisj tagOne (fun _ => tagZero) xr) i⟩, hyl⟩, ?_⟩
        convert hxr using 2; ext s
        rcases s with m | (a | b)
        · rfl
        · exact congrFun (disjRight_mkDisj tagOne (fun _ => tagZero) xr) a
        · rfl
      · intro x hx
        dsimp only at hx
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, Formula.realize_relabel, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq] at hx
        rcases hx with ⟨⟨⟨⟨_, hy0'⟩, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨hx0, _⟩, hxl⟩, _⟩, hg⟩
        · exact absurd (hy0'.symm.trans hy0) tagZero_ne_tagOne
        · have hg' : g.graph.Realize (Sum.elim id (Sum.elim (disjRight x) (disjRight y))) := by
            convert hg using 2; ext s; rcases s with m | (a | b) <;> rfl
          have hxr_eq : disjRight x = xr := hxru _ hg'
          have hxl' : disjLeft x = fun _ => tagZero := funext hxl
          rw [← mkDisj_eta x, hx0, hxl', hxr_eq] }


/-- Build a `DefBijection` from an explicit equivalence `A.ext ≃ B.ext` and a defining graph formula. -/
def DefBijection.ofEquiv {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {A B : DefSet L M} (e : A.ext ≃ B.ext)
    (graph : L.Formula (M ⊕ (Fin A.arity ⊕ Fin B.arity)))
    (hgraph : ∀ x y, graph.Realize (Sum.elim id (Sum.elim x y)) ↔
      ∃ hx : x ∈ A.ext, y = (e ⟨x, hx⟩).1) :
    DefBijection A B where
  graph := graph
  graph_mem_left x y h := ((hgraph x y).1 h).1
  graph_mem_right x y h := by
    obtain ⟨hx, rfl⟩ := (hgraph x y).1 h
    exact (e ⟨x, hx⟩).2
  left_unique x hx := ⟨(e ⟨x, hx⟩).1, (hgraph x _).2 ⟨hx, rfl⟩,
    fun y hy => ((hgraph x y).1 hy).2⟩
  right_unique y hy := ⟨(e.symm ⟨y, hy⟩).1,
    (hgraph _ y).2 ⟨(e.symm ⟨y, hy⟩).2, by simp⟩,
    fun x hx => by
      obtain ⟨hxA, hy_eq⟩ := (hgraph x y).1 hx
      have h1 : e ⟨x, hxA⟩ = ⟨y, hy⟩ := Subtype.ext hy_eq.symm
      exact (congrArg Subtype.val (e.symm_apply_eq.2 h1.symm)).symm⟩

/-- Congruence of `prodSet` under definable bijections. -/
def prodSetCongr {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {A₁ B₁ A₂ B₂ : DefSet L M} (f : DefBijection A₁ B₁) (g : DefBijection A₂ B₂) :
    DefBijection (prodSet A₁ A₂) (prodSet B₁ B₂) := by
  have prodLeft_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodLeft (mkProd l r) = l := fun l r => (prodLeft_mkProd_box l r).down
  have prodRight_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodRight (mkProd l r) = r := fun l r => (prodRight_mkProd_box l r).down
  have mkProd_eta : ∀ {m n : ℕ} (x : Fin (m + n) → M),
      mkProd (prodLeft x) (prodRight x) = x := fun x => (mkProd_eta_box x).down
  have mem_prodSet_iff : ∀ (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M),
      x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext :=
    fun A B x => (mem_prodSet_iff_box A B x).down
  exact {
  graph :=
    f.graph.relabel (Sum.elim Sum.inl (Sum.elim
      (fun i => Sum.inr (Sum.inl (Fin.castAdd A₂.arity i)))
      (fun j => Sum.inr (Sum.inr (Fin.castAdd B₂.arity j))))) ⊓
    g.graph.relabel (Sum.elim Sum.inl (Sum.elim
      (fun i => Sum.inr (Sum.inl (Fin.natAdd A₁.arity i)))
      (fun j => Sum.inr (Sum.inr (Fin.natAdd B₁.arity j)))))
  graph_mem_left x y h := by
    simp only [Formula.realize_inf, Formula.realize_relabel] at h
    rw [mem_prodSet_iff]
    refine ⟨f.graph_mem_left (prodLeft x) (prodLeft y) ?_, g.graph_mem_left (prodRight x) (prodRight y) ?_⟩
    · convert h.1 using 2; ext s; rcases s with m | (a | b) <;> rfl
    · convert h.2 using 2; ext s; rcases s with m | (a | b) <;> rfl
  graph_mem_right x y h := by
    simp only [Formula.realize_inf, Formula.realize_relabel] at h
    rw [mem_prodSet_iff]
    refine ⟨f.graph_mem_right (prodLeft x) (prodLeft y) ?_, g.graph_mem_right (prodRight x) (prodRight y) ?_⟩
    · convert h.1 using 2; ext s; rcases s with m | (a | b) <;> rfl
    · convert h.2 using 2; ext s; rcases s with m | (a | b) <;> rfl
  left_unique x hx := by
    rw [mem_prodSet_iff] at hx
    obtain ⟨yl, hyl, hylu⟩ := f.left_unique (prodLeft x) hx.1
    obtain ⟨yr, hyr, hyru⟩ := g.left_unique (prodRight x) hx.2
    refine ⟨mkProd yl yr, ?_, ?_⟩
    · dsimp only; simp only [Formula.realize_inf, Formula.realize_relabel]
      constructor
      · convert hyl using 2; ext s; rcases s with m | (a | b)
        · rfl
        · rfl
        · exact congrFun (prodLeft_mkProd yl yr) b
      · convert hyr using 2; ext s; rcases s with m | (a | b)
        · rfl
        · rfl
        · exact congrFun (prodRight_mkProd yl yr) b
    · intro y hy
      dsimp only at hy; simp only [Formula.realize_inf, Formula.realize_relabel] at hy
      have hf : f.graph.Realize (Sum.elim id (Sum.elim (prodLeft x) (prodLeft y))) := by
        convert hy.1 using 2; ext s; rcases s with m | (a | b) <;> rfl
      have hg : g.graph.Realize (Sum.elim id (Sum.elim (prodRight x) (prodRight y))) := by
        convert hy.2 using 2; ext s; rcases s with m | (a | b) <;> rfl
      rw [← mkProd_eta y, hylu _ hf, hyru _ hg]
  right_unique y hy := by
    rw [mem_prodSet_iff] at hy
    obtain ⟨xl, hxl, hxlu⟩ := f.right_unique (prodLeft y) hy.1
    obtain ⟨xr, hxr, hxru⟩ := g.right_unique (prodRight y) hy.2
    refine ⟨mkProd xl xr, ?_, ?_⟩
    · dsimp only; simp only [Formula.realize_inf, Formula.realize_relabel]
      constructor
      · convert hxl using 2; ext s; rcases s with m | (a | b)
        · rfl
        · exact congrFun (prodLeft_mkProd xl xr) a
        · rfl
      · convert hxr using 2; ext s; rcases s with m | (a | b)
        · rfl
        · exact congrFun (prodRight_mkProd xl xr) a
        · rfl
    · intro x hx
      dsimp only at hx; simp only [Formula.realize_inf, Formula.realize_relabel] at hx
      have hf : f.graph.Realize (Sum.elim id (Sum.elim (prodLeft x) (prodLeft y))) := by
        convert hx.1 using 2; ext s; rcases s with m | (a | b) <;> rfl
      have hg : g.graph.Realize (Sum.elim id (Sum.elim (prodRight x) (prodRight y))) := by
        convert hx.2 using 2; ext s; rcases s with m | (a | b) <;> rfl
      rw [← mkProd_eta x, hxlu _ hf, hxru _ hg] }

private noncomputable def disjExtEquiv {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) : (disjUnion A B).ext ≃ A.ext ⊕ B.ext := by
  classical
  have tagZero_ne_tagOne : (tagZero : M) ≠ tagOne := tagZero_ne_tagOne_box.down
  have mkDisj_zero : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      mkDisj t l r 0 = t := fun t l r => (mkDisj_zero_box t l r).down
  have disjLeft_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjLeft (mkDisj t l r) = l := fun t l r => (disjLeft_mkDisj_box t l r).down
  have disjRight_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjRight (mkDisj t l r) = r := fun t l r => (disjRight_mkDisj_box t l r).down
  have mkDisj_eta : ∀ {m n : ℕ} (x : Fin (1 + (m + n)) → M),
      mkDisj (x 0) (disjLeft x) (disjRight x) = x := fun x => (mkDisj_eta_box x).down
  have mem_disjUnion_iff : ∀ (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M),
      x ∈ (disjUnion A B).ext ↔
        (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
        (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) :=
    fun A B x => (mem_disjUnion_iff_box A B x).down
  refine
    { toFun := fun ⟨x, hx⟩ =>
        if h : x 0 = tagZero then
          Sum.inl ⟨disjLeft x, by
            rw [mem_disjUnion_iff] at hx
            rcases hx with ⟨_, hA, _⟩ | ⟨hx1, _⟩
            · exact hA
            · exact absurd (h.symm.trans hx1) tagZero_ne_tagOne⟩
        else
          Sum.inr ⟨disjRight x, by
            rw [mem_disjUnion_iff] at hx
            rcases hx with ⟨hx0, _⟩ | ⟨_, _, hB⟩
            · exact absurd hx0 h
            · exact hB⟩
      invFun := Sum.elim
        (fun a => ⟨mkDisj tagZero a.1 (fun _ => tagZero), by
          rw [mem_disjUnion_iff]; left
          exact ⟨mkDisj_zero _ _ _, by simp [disjLeft_mkDisj, a.2],
            fun j => congrFun (disjRight_mkDisj _ _ _) j⟩⟩)
        (fun b => ⟨mkDisj tagOne (fun _ => tagZero) b.1, by
          rw [mem_disjUnion_iff]; right
          exact ⟨mkDisj_zero _ _ _, fun i => congrFun (disjLeft_mkDisj _ _ _) i,
            by simp [disjRight_mkDisj, b.2]⟩⟩)
      left_inv := fun ⟨x, hx⟩ => by
        rw [mem_disjUnion_iff] at hx
        dsimp only
        split_ifs with h
        · rcases hx with ⟨_, _, hxr⟩ | ⟨hx1, _⟩
          · ext1; dsimp only; conv_rhs => rw [← mkDisj_eta x, h, funext hxr]
            rfl
          · exact absurd (h.symm.trans hx1) tagZero_ne_tagOne
        · rcases hx with ⟨hx0, _⟩ | ⟨hx1, hxl, _⟩
          · exact absurd hx0 h
          · ext1; dsimp only; conv_rhs => rw [← mkDisj_eta x, hx1, funext hxl]
            rfl
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [mkDisj_zero, disjLeft_mkDisj]
        · simp [mkDisj_zero, tagZero_ne_tagOne.symm, disjRight_mkDisj] }

private def disjExtEquiv_apply_zero_box {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M} (hx : x ∈ (disjUnion A B).ext)
    (hx0 : x 0 = tagZero) (hA : disjLeft x ∈ A.ext) :
    PLift (disjExtEquiv A B ⟨x, hx⟩ = Sum.inl ⟨disjLeft x, hA⟩) := ⟨by
  dsimp only [disjExtEquiv]
  rw [Equiv.coe_fn_mk, dif_pos hx0]⟩

private def disjExtEquiv_apply_one_box {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M} (hx : x ∈ (disjUnion A B).ext)
    (hx0 : x 0 = tagOne) (hB : disjRight x ∈ B.ext) :
    PLift (disjExtEquiv A B ⟨x, hx⟩ = Sum.inr ⟨disjRight x, hB⟩) := ⟨by
  have tagZero_ne_tagOne : (tagZero : M) ≠ tagOne := tagZero_ne_tagOne_box.down
  dsimp only [disjExtEquiv]
  rw [Equiv.coe_fn_mk, dif_neg (fun (h : x 0 = tagZero) => tagZero_ne_tagOne (h.symm.trans hx0))]⟩

private def disjExtEquiv_symm_inl_box {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {A B : DefSet L M} (a : A.ext) :
    PLift (((disjExtEquiv A B).symm (Sum.inl a) : Fin (disjUnion A B).arity → M) =
      mkDisj tagZero a.1 (fun _ => tagZero)) := ⟨rfl⟩

private def disjExtEquiv_symm_inr_box {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {A B : DefSet L M} (b : B.ext) :
    PLift (((disjExtEquiv A B).symm (Sum.inr b) : Fin (disjUnion A B).arity → M) =
      mkDisj tagOne (fun _ => tagZero) b.1) := ⟨rfl⟩

private def prodExtEquiv {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) : (prodSet A B).ext ≃ A.ext × B.ext := by
  have prodLeft_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodLeft (mkProd l r) = l := fun l r => (prodLeft_mkProd_box l r).down
  have prodRight_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodRight (mkProd l r) = r := fun l r => (prodRight_mkProd_box l r).down
  have mkProd_eta : ∀ {m n : ℕ} (x : Fin (m + n) → M),
      mkProd (prodLeft x) (prodRight x) = x := fun x => (mkProd_eta_box x).down
  have mem_prodSet_iff : ∀ (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M),
      x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext :=
    fun A B x => (mem_prodSet_iff_box A B x).down
  exact {
  toFun x := ⟨⟨prodLeft x.1, (mem_prodSet_iff A B x.1).1 x.2 |>.1⟩,
    ⟨prodRight x.1, (mem_prodSet_iff A B x.1).1 x.2 |>.2⟩⟩
  invFun p := ⟨mkProd p.1.1 p.2.1, (mem_prodSet_iff A B _).2
    ⟨by simp [prodLeft_mkProd, p.1.2], by simp [prodRight_mkProd, p.2.2]⟩⟩
  left_inv x := by ext1; exact mkProd_eta x.1
  right_inv p := by ext1 <;> simp [prodLeft_mkProd, prodRight_mkProd] }

private def prodExtEquiv_apply_box {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) (x : (prodSet A B).ext) :
    PLift (prodExtEquiv A B x =
      (⟨prodLeft x.1, ((mem_prodSet_iff_box A B x.1).down.1 x.2).1⟩,
       ⟨prodRight x.1, ((mem_prodSet_iff_box A B x.1).down.1 x.2).2⟩)) := ⟨rfl⟩


private noncomputable def disjUnion_comm {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) : DefBijection (disjUnion A B) (disjUnion B A) := by
  have mkDisj_zero : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      mkDisj t l r 0 = t := fun t l r => (mkDisj_zero_box t l r).down
  have disjLeft_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjLeft (mkDisj t l r) = l := fun t l r => (disjLeft_mkDisj_box t l r).down
  have disjRight_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjRight (mkDisj t l r) = r := fun t l r => (disjRight_mkDisj_box t l r).down
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have mkDisj_eta : ∀ {m n : ℕ} (x : Fin (1 + (m + n)) → M),
      mkDisj (x 0) (disjLeft x) (disjRight x) = x := fun x => (mkDisj_eta_box x).down
  have mem_disjUnion_iff : ∀ (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M),
      x ∈ (disjUnion A B).ext ↔
        (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
        (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) :=
    fun A B x => (mem_disjUnion_iff_box A B x).down
  have disjExtEquiv_apply_zero : ∀ {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M}
      (hx : x ∈ (disjUnion A B).ext) (hx0 : x 0 = tagZero) (hA : disjLeft x ∈ A.ext),
      disjExtEquiv A B ⟨x, hx⟩ = Sum.inl ⟨disjLeft x, hA⟩ :=
    fun hx hx0 hA => (disjExtEquiv_apply_zero_box hx hx0 hA).down
  have disjExtEquiv_apply_one : ∀ {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M}
      (hx : x ∈ (disjUnion A B).ext) (hx0 : x 0 = tagOne) (hB : disjRight x ∈ B.ext),
      disjExtEquiv A B ⟨x, hx⟩ = Sum.inr ⟨disjRight x, hB⟩ :=
    fun hx hx0 hB => (disjExtEquiv_apply_one_box hx hx0 hB).down
  have disjExtEquiv_symm_inl : ∀ {A B : DefSet L M} (a : A.ext),
      ((disjExtEquiv A B).symm (Sum.inl a) : Fin (disjUnion A B).arity → M) =
        mkDisj tagZero a.1 (fun _ => tagZero) :=
    fun a => (disjExtEquiv_symm_inl_box a).down
  have disjExtEquiv_symm_inr : ∀ {A B : DefSet L M} (b : B.ext),
      ((disjExtEquiv A B).symm (Sum.inr b) : Fin (disjUnion A B).arity → M) =
        mkDisj tagOne (fun _ => tagZero) b.1 :=
    fun b => (disjExtEquiv_symm_inr_box b).down
  let e := (disjExtEquiv A B).trans ((Equiv.sumComm _ _).trans (disjExtEquiv B A).symm)
  let g1 : L.Formula (M ⊕ (Fin (disjUnion A B).arity ⊕ Fin (disjUnion B A).arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagOne)) ⊓
    A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd B.arity i))))) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A.arity j)))) (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd A.arity j)))) (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd B.arity i))))
      (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd B.arity i))))
  let g2 : L.Formula (M ⊕ (Fin (disjUnion A B).arity ⊕ Fin (disjUnion B A).arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagOne)) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd B.arity i)))) (fun _ => Sum.inl tagZero) ⊓
    B.formula.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A.arity j))))) ⊓
    eqVars (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd B.arity i)))) (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A.arity j))))
      (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd A.arity j))))
  exact DefBijection.ofEquiv e (g1 ⊔ g2) (fun x y => by
    dsimp only [g1, g2]
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl, id_eq]
    have hAL : Sum.elim id (Sum.elim x y) ∘
        Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd B.arity i)))) =
        Sum.elim id (disjLeft x) := by ext s; rcases s with m | i <;> rfl
    have hBR : Sum.elim id (Sum.elim x y) ∘
        Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A.arity j)))) =
        Sum.elim id (disjRight x) := by ext s; rcases s with m | j <;> rfl
    rw [hAL, hBR]
    constructor
    · rintro (⟨⟨⟨⟨⟨hx0, hy0⟩, hA⟩, hxr⟩, hyl⟩, heq⟩ | ⟨⟨⟨⟨⟨hx0, hy0⟩, hxl⟩, hB⟩, hyr⟩, heq⟩)
      · have hx : x ∈ (disjUnion A B).ext := by
          rw [mem_disjUnion_iff]; left; exact ⟨hx0, hA, hxr⟩
        refine ⟨hx, ?_⟩
        dsimp only [e, Equiv.trans_apply]
        rw [disjExtEquiv_apply_zero hx hx0 hA, Equiv.sumComm_apply, Sum.swap_inl, disjExtEquiv_symm_inr]
        rw [← mkDisj_eta y, hy0, show disjLeft y = fun _ => tagZero from funext hyl,
          show disjRight y = disjLeft x from funext (fun i => (heq i).symm)]
      · have hx : x ∈ (disjUnion A B).ext := by
          rw [mem_disjUnion_iff]; right; exact ⟨hx0, hxl, hB⟩
        refine ⟨hx, ?_⟩
        dsimp only [e, Equiv.trans_apply]
        rw [disjExtEquiv_apply_one hx hx0 hB, Equiv.sumComm_apply, Sum.swap_inr, disjExtEquiv_symm_inl]
        rw [← mkDisj_eta y, hy0, show disjLeft y = disjRight x from funext (fun j => (heq j).symm),
          show disjRight y = fun _ => tagZero from funext hyr]
    · rintro ⟨hx, rfl⟩
      rw [mem_disjUnion_iff] at hx
      rcases hx with ⟨hx0, hA, hxr⟩ | ⟨hx0, hxl, hB⟩
      · left
        dsimp only [e, Equiv.trans_apply]
        rw [disjExtEquiv_apply_zero hx hx0 hA, Equiv.sumComm_apply, Sum.swap_inl, disjExtEquiv_symm_inr]
        refine ⟨⟨⟨⟨⟨hx0, mkDisj_zero _ _ _⟩, hA⟩, hxr⟩,
          fun j => congrFun (disjLeft_mkDisj tagOne (fun _ => tagZero) (disjLeft x)) j⟩,
          fun i => (congrFun (disjRight_mkDisj tagOne (fun _ => tagZero) (disjLeft x)) i).symm⟩
      · right
        dsimp only [e, Equiv.trans_apply]
        rw [disjExtEquiv_apply_one hx hx0 hB, Equiv.sumComm_apply, Sum.swap_inr, disjExtEquiv_symm_inl]
        refine ⟨⟨⟨⟨⟨hx0, mkDisj_zero _ _ _⟩, hxl⟩, hB⟩,
          fun i => congrFun (disjRight_mkDisj tagZero (disjRight x) (fun _ => tagZero)) i⟩,
          fun j => (congrFun (disjLeft_mkDisj tagZero (disjRight x) (fun _ => tagZero)) j).symm⟩)

private noncomputable def disjUnion_assoc {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B C : DefSet L M) : DefBijection (disjUnion (disjUnion A B) C) (disjUnion A (disjUnion B C)) := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have mkDisj_zero : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      mkDisj t l r 0 = t := fun t l r => (mkDisj_zero_box t l r).down
  have disjLeft_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjLeft (mkDisj t l r) = l := fun t l r => (disjLeft_mkDisj_box t l r).down
  have disjRight_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjRight (mkDisj t l r) = r := fun t l r => (disjRight_mkDisj_box t l r).down
  have mkDisj_eta : ∀ {m n : ℕ} (x : Fin (1 + (m + n)) → M),
      mkDisj (x 0) (disjLeft x) (disjRight x) = x := fun x => (mkDisj_eta_box x).down
  have mem_disjUnion_iff : ∀ (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M),
      x ∈ (disjUnion A B).ext ↔
        (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
        (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) :=
    fun A B x => (mem_disjUnion_iff_box A B x).down
  have disjExtEquiv_apply_zero : ∀ {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M}
      (hx : x ∈ (disjUnion A B).ext) (hx0 : x 0 = tagZero) (hA : disjLeft x ∈ A.ext),
      disjExtEquiv A B ⟨x, hx⟩ = Sum.inl ⟨disjLeft x, hA⟩ :=
    fun hx hx0 hA => (disjExtEquiv_apply_zero_box hx hx0 hA).down
  have disjExtEquiv_apply_one : ∀ {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M}
      (hx : x ∈ (disjUnion A B).ext) (hx0 : x 0 = tagOne) (hB : disjRight x ∈ B.ext),
      disjExtEquiv A B ⟨x, hx⟩ = Sum.inr ⟨disjRight x, hB⟩ :=
    fun hx hx0 hB => (disjExtEquiv_apply_one_box hx hx0 hB).down
  have disjExtEquiv_symm_inl : ∀ {A B : DefSet L M} (a : A.ext),
      ((disjExtEquiv A B).symm (Sum.inl a) : Fin (disjUnion A B).arity → M) =
        mkDisj tagZero a.1 (fun _ => tagZero) :=
    fun a => (disjExtEquiv_symm_inl_box a).down
  have disjExtEquiv_symm_inr : ∀ {A B : DefSet L M} (b : B.ext),
      ((disjExtEquiv A B).symm (Sum.inr b) : Fin (disjUnion A B).arity → M) =
        mkDisj tagOne (fun _ => tagZero) b.1 :=
    fun b => (disjExtEquiv_symm_inr_box b).down
  let e := (disjExtEquiv (disjUnion A B) C).trans
    ((Equiv.sumCongr (disjExtEquiv A B) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (disjExtEquiv B C).symm).trans
    (disjExtEquiv A (disjUnion B C)).symm)))
  let gA : L.Formula (M ⊕ (Fin (disjUnion (disjUnion A B) C).arity ⊕ Fin (disjUnion A (disjUnion B C)).arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    (Term.var (Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd C.arity 0))))).equal (Term.var (Sum.inl tagZero)) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl
      (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i))))))) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j))))))
      (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun k => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (1 + (A.arity + B.arity)) k))))
      (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i))))))
      (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd (1 + (B.arity + C.arity)) i)))) ⊓
    eqVars (fun jk => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity jk))))
      (fun _ => Sum.inl tagZero)
  let gB : L.Formula (M ⊕ (Fin (disjUnion (disjUnion A B) C).arity ⊕ Fin (disjUnion A (disjUnion B C)).arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    (Term.var (Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd C.arity 0))))).equal (Term.var (Sum.inl tagOne)) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagOne)) ⊓
    (Term.var (Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity 0))))).equal (Term.var (Sum.inl tagZero)) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i))))))
      (fun _ => Sum.inl tagZero) ⊓
    B.formula.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl
      (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j))))))) ⊓
    eqVars (fun k => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (1 + (A.arity + B.arity)) k))))
      (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd (1 + (B.arity + C.arity)) i))))
      (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j))))))
      (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.castAdd C.arity j)))))) ⊓
    eqVars (fun k => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.natAdd B.arity k))))))
      (fun _ => Sum.inl tagZero)
  let gC : L.Formula (M ⊕ (Fin (disjUnion (disjUnion A B) C).arity ⊕ Fin (disjUnion A (disjUnion B C)).arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagOne)) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagOne)) ⊓
    (Term.var (Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity 0))))).equal (Term.var (Sum.inl tagOne)) ⊓
    eqVars (fun ab => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd C.arity ab))))
      (fun _ => Sum.inl tagZero) ⊓
    C.formula.relabel (Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl
      (Fin.natAdd 1 (Fin.natAdd (1 + (A.arity + B.arity)) k))))) ⊓
    eqVars (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd (1 + (B.arity + C.arity)) i))))
      (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.castAdd C.arity j))))))
      (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun k => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (1 + (A.arity + B.arity)) k))))
      (fun k => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.natAdd B.arity k))))))
  exact DefBijection.ofEquiv e (gA ⊔ gB ⊔ gC) (fun x y => by
    dsimp only [gA, gB, gC]
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl, id_eq]
    have hA' : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl
        (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i)))))) =
        Sum.elim id (disjLeft (disjLeft x)) := by ext s; rcases s with m | i <;> rfl
    have hB' : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl
        (Fin.natAdd 1 (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j)))))) =
        Sum.elim id (disjRight (disjLeft x)) := by ext s; rcases s with m | j <;> rfl
    have hC' : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl
        (Fin.natAdd 1 (Fin.natAdd (1 + (A.arity + B.arity)) k)))) =
        Sum.elim id (disjRight x) := by ext s; rcases s with m | k <;> rfl
    rw [hA', hB', hC']
    constructor
    · rintro ((⟨⟨⟨⟨⟨⟨⟨hx0, hx00⟩, hy0⟩, hA⟩, hxr1⟩, hxr2⟩, heq⟩, hyr⟩ |
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx0, hx00⟩, hy0⟩, hy10⟩, hxl1⟩, hB⟩, hxr2⟩, hyl⟩, heq⟩, hyr⟩) |
        ⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hy10⟩, hxl⟩, hC⟩, hyl⟩, hyr1⟩, heq⟩)
      · have hxl : disjLeft x ∈ (disjUnion A B).ext := by
          rw [mem_disjUnion_iff]; left; exact ⟨hx00, hA, hxr1⟩
        have hx : x ∈ (disjUnion (disjUnion A B) C).ext := by
          rw [mem_disjUnion_iff]; left; exact ⟨hx0, hxl, hxr2⟩
        refine ⟨hx, ?_⟩
        simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply]
        rw [disjExtEquiv_apply_zero hx hx0 hxl, Sum.map_inl,
          disjExtEquiv_apply_zero hxl hx00 hA, Equiv.sumAssoc_apply_inl_inl,
          Sum.map_inl, Equiv.refl_apply, disjExtEquiv_symm_inl]
        rw [← mkDisj_eta y, hy0, show disjLeft y = disjLeft (disjLeft x) from funext (fun i => (heq i).symm),
          show disjRight y = fun _ => tagZero from funext hyr]
      · have hxl : disjLeft x ∈ (disjUnion A B).ext := by
          rw [mem_disjUnion_iff]; right; exact ⟨hx00, hxl1, hB⟩
        have hx : x ∈ (disjUnion (disjUnion A B) C).ext := by
          rw [mem_disjUnion_iff]; left; exact ⟨hx0, hxl, hxr2⟩
        refine ⟨hx, ?_⟩
        simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply]
        rw [disjExtEquiv_apply_zero hx hx0 hxl, Sum.map_inl,
          disjExtEquiv_apply_one hxl hx00 hB, Equiv.sumAssoc_apply_inl_inr,
          Sum.map_inr, disjExtEquiv_symm_inr]
        rw [← mkDisj_eta y, hy0, show disjLeft y = fun _ => tagZero from funext hyl]
        congr 1
        rw [disjExtEquiv_symm_inl]
        rw [← mkDisj_eta (disjRight y), show disjRight y 0 = tagZero from hy10,
          show disjLeft (disjRight y) = disjRight (disjLeft x) from funext (fun j => (heq j).symm),
          show disjRight (disjRight y) = fun _ => tagZero from funext hyr]
      · have hx : x ∈ (disjUnion (disjUnion A B) C).ext := by
          rw [mem_disjUnion_iff]; right; exact ⟨hx0, hxl, hC⟩
        refine ⟨hx, ?_⟩
        simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply]
        rw [disjExtEquiv_apply_one hx hx0 hC, Sum.map_inr, Equiv.refl_apply,
          Equiv.sumAssoc_apply_inr, Sum.map_inr, disjExtEquiv_symm_inr]
        rw [← mkDisj_eta y, hy0, show disjLeft y = fun _ => tagZero from funext hyl]
        congr 1
        rw [disjExtEquiv_symm_inr]
        rw [← mkDisj_eta (disjRight y), show disjRight y 0 = tagOne from hy10,
          show disjLeft (disjRight y) = fun _ => tagZero from funext hyr1,
          show disjRight (disjRight y) = disjRight x from funext (fun k => (heq k).symm)]
    · rintro ⟨hx, rfl⟩
      rw [mem_disjUnion_iff] at hx
      rcases hx with ⟨hx0, hxl, hxr⟩ | ⟨hx0, hxl, hC⟩
      · have hxl' := hxl
        rw [mem_disjUnion_iff] at hxl
        rcases hxl with ⟨hx00, hA, hxr1⟩ | ⟨hx00, hxl1, hB⟩
        · left; left
          simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply]
          rw [disjExtEquiv_apply_zero hx hx0 hxl', Sum.map_inl,
            disjExtEquiv_apply_zero hxl' hx00 hA, Equiv.sumAssoc_apply_inl_inl,
            Sum.map_inl, Equiv.refl_apply, disjExtEquiv_symm_inl]
          refine ⟨⟨⟨⟨⟨⟨⟨hx0, hx00⟩, mkDisj_zero _ _ _⟩, hA⟩, hxr1⟩, hxr⟩,
            fun i => (congrFun (disjLeft_mkDisj tagZero (disjLeft (disjLeft x)) (fun _ => tagZero)) i).symm⟩,
            fun jk => congrFun (disjRight_mkDisj tagZero (disjLeft (disjLeft x)) (fun _ => tagZero)) jk⟩
        · left; right
          simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply]
          rw [disjExtEquiv_apply_zero hx hx0 hxl', Sum.map_inl,
            disjExtEquiv_apply_one hxl' hx00 hB, Equiv.sumAssoc_apply_inl_inr,
            Sum.map_inr, disjExtEquiv_symm_inr, disjExtEquiv_symm_inl]
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx0, hx00⟩, mkDisj_zero _ _ _⟩, ?_⟩, hxl1⟩, hB⟩, hxr⟩,
            fun i => congrFun (disjLeft_mkDisj _ _ _) i⟩, ?_⟩, ?_⟩
          · rw [show (mkDisj tagOne (fun _ => tagZero) (mkDisj tagZero (disjRight (disjLeft x)) (fun _ => tagZero)))
              (Fin.natAdd 1 (Fin.natAdd A.arity 0)) =
              disjRight (mkDisj tagOne (fun _ => tagZero) (mkDisj tagZero (disjRight (disjLeft x)) (fun _ => tagZero))) 0 from rfl]
            rw [disjRight_mkDisj, mkDisj_zero]
          · intro j
            rw [show (mkDisj tagOne (fun _ => tagZero) (mkDisj tagZero (disjRight (disjLeft x)) (fun _ => tagZero)))
              (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.castAdd C.arity j)))) =
              disjLeft (disjRight (mkDisj tagOne (fun _ => tagZero)
                (mkDisj tagZero (disjRight (disjLeft x)) (fun _ => tagZero)))) j from rfl]
            rw [disjRight_mkDisj, disjLeft_mkDisj]; rfl
          · intro k
            rw [show (mkDisj tagOne (fun _ => tagZero) (mkDisj tagZero (disjRight (disjLeft x)) (fun _ => tagZero)))
              (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.natAdd B.arity k)))) =
              disjRight (disjRight (mkDisj tagOne (fun _ => tagZero)
                (mkDisj tagZero (disjRight (disjLeft x)) (fun _ => tagZero)))) k from rfl]
            rw [disjRight_mkDisj, disjRight_mkDisj]
      · right
        simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply]
        rw [disjExtEquiv_apply_one hx hx0 hC, Sum.map_inr, Equiv.refl_apply,
          Equiv.sumAssoc_apply_inr, Sum.map_inr, disjExtEquiv_symm_inr, disjExtEquiv_symm_inr]
        refine ⟨⟨⟨⟨⟨⟨⟨hx0, mkDisj_zero _ _ _⟩, ?_⟩, hxl⟩, hC⟩,
          fun i => congrFun (disjLeft_mkDisj _ _ _) i⟩, ?_⟩, ?_⟩
        · rw [show (mkDisj tagOne (fun _ => tagZero) (mkDisj tagOne (fun _ => tagZero) (disjRight x)))
            (Fin.natAdd 1 (Fin.natAdd A.arity 0)) =
            disjRight (mkDisj tagOne (fun _ => tagZero) (mkDisj tagOne (fun _ => tagZero) (disjRight x))) 0 from rfl]
          rw [disjRight_mkDisj, mkDisj_zero]
        · intro j
          rw [show (mkDisj tagOne (fun _ => tagZero) (mkDisj tagOne (fun _ => tagZero) (disjRight x)))
            (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.castAdd C.arity j)))) =
            disjLeft (disjRight (mkDisj tagOne (fun _ => tagZero)
              (mkDisj tagOne (fun _ => tagZero) (disjRight x)))) j from rfl]
          rw [disjRight_mkDisj, disjLeft_mkDisj]
        · intro k
          rw [show (mkDisj tagOne (fun _ => tagZero) (mkDisj tagOne (fun _ => tagZero) (disjRight x)))
            (Fin.natAdd 1 (Fin.natAdd A.arity (Fin.natAdd 1 (Fin.natAdd B.arity k)))) =
            disjRight (disjRight (mkDisj tagOne (fun _ => tagZero)
              (mkDisj tagOne (fun _ => tagZero) (disjRight x)))) k from rfl]
          rw [disjRight_mkDisj, disjRight_mkDisj]; rfl)

private noncomputable def disjUnion_empty {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A : DefSet L M) : DefBijection (disjUnion A (emptySet L M)) A := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have mem_disjUnion_iff : ∀ (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M),
      x ∈ (disjUnion A B).ext ↔
        (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
        (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) :=
    fun A B x => (mem_disjUnion_iff_box A B x).down
  have disjExtEquiv_apply_zero : ∀ {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M}
      (hx : x ∈ (disjUnion A B).ext) (hx0 : x 0 = tagZero) (hA : disjLeft x ∈ A.ext),
      disjExtEquiv A B ⟨x, hx⟩ = Sum.inl ⟨disjLeft x, hA⟩ :=
    fun hx hx0 hA => (disjExtEquiv_apply_zero_box hx hx0 hA).down
  have hempty : IsEmpty (emptySet L M).ext := ⟨fun ⟨_, h⟩ => h⟩
  let e : (disjUnion A (emptySet L M)).ext ≃ A.ext :=
    (disjExtEquiv A (emptySet L M)).trans (Equiv.sumEmpty A.ext (emptySet L M).ext)
  let g : L.Formula (M ⊕ (Fin (disjUnion A (emptySet L M)).arity ⊕ Fin A.arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd (emptySet L M).arity i))))) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A.arity j)))) (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd (emptySet L M).arity i)))) (fun i => Sum.inr (Sum.inr i))
  exact DefBijection.ofEquiv e g (fun x y => by
    dsimp only [g]
    simp only [Formula.realize_inf, Formula.realize_equal, Term.realize_var,
      Formula.realize_relabel, realize_eqVars, Sum.elim_inr, Sum.elim_inl, id_eq]
    have hAL : Sum.elim id (Sum.elim x y) ∘
        Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd (emptySet L M).arity i)))) =
        Sum.elim id (disjLeft x) := by ext s; rcases s with m | i <;> rfl
    rw [hAL]
    constructor
    · rintro ⟨⟨⟨hx0, hA⟩, hxr⟩, heq⟩
      have hx : x ∈ (disjUnion A (emptySet L M)).ext := by
        rw [mem_disjUnion_iff]; left; exact ⟨hx0, hA, hxr⟩
      refine ⟨hx, ?_⟩
      dsimp only [e, Equiv.trans_apply]
      rw [disjExtEquiv_apply_zero hx hx0 hA]
      exact (funext heq).symm
    · rintro ⟨hx, rfl⟩
      rw [mem_disjUnion_iff] at hx
      rcases hx with ⟨hx0, hA, hxr⟩ | ⟨_, _, hB⟩
      · dsimp only [e, Equiv.trans_apply]
        rw [disjExtEquiv_apply_zero hx hx0 hA]
        exact ⟨⟨⟨hx0, hA⟩, hxr⟩, fun _ => rfl⟩
      · exact False.elim hB)

private def prodSet_comm {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) : DefBijection (prodSet A B) (prodSet B A) := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have prodLeft_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodLeft (mkProd l r) = l := fun l r => (prodLeft_mkProd_box l r).down
  have prodRight_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodRight (mkProd l r) = r := fun l r => (prodRight_mkProd_box l r).down
  have mkProd_eta : ∀ {m n : ℕ} (x : Fin (m + n) → M),
      mkProd (prodLeft x) (prodRight x) = x := fun x => (mkProd_eta_box x).down
  have mem_prodSet_iff : ∀ (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M),
      x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext :=
    fun A B x => (mem_prodSet_iff_box A B x).down
  let e := (prodExtEquiv A B).trans ((Equiv.prodComm _ _).trans (prodExtEquiv B A).symm)
  let g : L.Formula (M ⊕ (Fin (prodSet A B).arity ⊕ Fin (prodSet B A).arity)) :=
    (prodSet A B).formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.castAdd B.arity i)))
      (fun i => Sum.inr (Sum.inr (Fin.natAdd B.arity i))) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd A.arity j)))
      (fun j => Sum.inr (Sum.inr (Fin.castAdd A.arity j)))
  exact DefBijection.ofEquiv e g (fun x y => by
    dsimp only [g]
    simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl]
    have hx_comp : Sum.elim id (Sum.elim x y) ∘
        Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) = Sum.elim id x := by
      ext s; rcases s with m | i <;> rfl
    have hL : Sum.elim id x ∘ Sum.elim Sum.inl (fun (i : Fin A.arity) => (Sum.inr (Fin.castAdd B.arity i) : M ⊕ Fin (prodSet A B).arity)) =
        Sum.elim id (prodLeft x) := by ext s; rcases s with m | i <;> rfl
    have hR : Sum.elim id x ∘ Sum.elim Sum.inl (fun (j : Fin B.arity) => (Sum.inr (Fin.natAdd A.arity j) : M ⊕ Fin (prodSet A B).arity)) =
        Sum.elim id (prodRight x) := by ext s; rcases s with m | j <;> rfl
    rw [hx_comp]
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      have hx_a : prodLeft x ∈ A.ext := by
        change A.formula.Realize (Sum.elim id (prodLeft x))
        rw [← hL]; exact hx.1
      have hx_b : prodRight x ∈ B.ext := by
        change B.formula.Realize (Sum.elim id (prodRight x))
        rw [← hR]; exact hx.2
      have hx' : x ∈ (prodSet A B).ext := (mem_prodSet_iff A B x).2 ⟨hx_a, hx_b⟩
      refine ⟨hx', ?_⟩
      dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, prodExtEquiv, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]
      rw [← mkProd_eta y, show prodLeft y = prodRight x from funext (fun j => (h2 j).symm),
        show prodRight y = prodLeft x from funext (fun i => (h1 i).symm)]; rfl
    · rintro ⟨hx, rfl⟩
      have hx_ab := (mem_prodSet_iff A B x).1 hx
      have hx_a : A.formula.Realize (Sum.elim id x ∘
          Sum.elim Sum.inl (fun (i : Fin A.arity) => (Sum.inr (Fin.castAdd B.arity i) : M ⊕ Fin (prodSet A B).arity))) := by
        rw [hL]; exact hx_ab.1
      have hx_b : B.formula.Realize (Sum.elim id x ∘
          Sum.elim Sum.inl (fun (j : Fin B.arity) => (Sum.inr (Fin.natAdd A.arity j) : M ⊕ Fin (prodSet A B).arity))) := by
        rw [hR]; exact hx_ab.2
      refine ⟨⟨⟨hx_a, hx_b⟩, fun i => ?_⟩, fun j => ?_⟩
      · dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, prodExtEquiv, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]
        exact (congrFun (prodRight_mkProd (prodRight x) (prodLeft x)) i).symm
      · dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, prodExtEquiv, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]
        exact (congrFun (prodLeft_mkProd (prodRight x) (prodLeft x)) j).symm)

private def prodSet_assoc {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B C : DefSet L M) : DefBijection (prodSet (prodSet A B) C) (prodSet A (prodSet B C)) := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have prodLeft_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodLeft (mkProd l r) = l := fun l r => (prodLeft_mkProd_box l r).down
  have prodRight_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodRight (mkProd l r) = r := fun l r => (prodRight_mkProd_box l r).down
  have mkProd_eta : ∀ {m n : ℕ} (x : Fin (m + n) → M),
      mkProd (prodLeft x) (prodRight x) = x := fun x => (mkProd_eta_box x).down
  have mem_prodSet_iff : ∀ (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M),
      x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext :=
    fun A B x => (mem_prodSet_iff_box A B x).down
  let e := (prodExtEquiv (prodSet A B) C).trans
    ((Equiv.prodCongr (prodExtEquiv A B) (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (prodExtEquiv B C).symm).trans
    (prodExtEquiv A (prodSet B C)).symm)))
  let g : L.Formula (M ⊕ (Fin (prodSet (prodSet A B) C).arity ⊕ Fin (prodSet A (prodSet B C)).arity)) :=
    (prodSet (prodSet A B) C).formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.castAdd B.arity i))))
      (fun i => Sum.inr (Sum.inr (Fin.castAdd (B.arity + C.arity) i))) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd A.arity j))))
      (fun j => Sum.inr (Sum.inr (Fin.natAdd A.arity (Fin.castAdd C.arity j)))) ⊓
    eqVars (fun k => Sum.inr (Sum.inl (Fin.natAdd (A.arity + B.arity) k)))
      (fun k => Sum.inr (Sum.inr (Fin.natAdd A.arity (Fin.natAdd B.arity k))))
  exact DefBijection.ofEquiv e g (fun x y => by
    dsimp only [g]
    simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl]
    have hx_comp : Sum.elim id (Sum.elim x y) ∘
        Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) = Sum.elim id x := by
      ext s; rcases s with m | i <;> rfl
    have hA' : (Sum.elim id x ∘ Sum.elim Sum.inl (fun (i : Fin (prodSet A B).arity) => Sum.inr (Fin.castAdd C.arity i))) ∘
        Sum.elim Sum.inl (fun (i : Fin A.arity) => Sum.inr (Fin.castAdd B.arity i)) =
        Sum.elim id (prodLeft (prodLeft x)) := by ext s; rcases s with m | i <;> rfl
    have hB' : (Sum.elim id x ∘ Sum.elim Sum.inl (fun (i : Fin (prodSet A B).arity) => Sum.inr (Fin.castAdd C.arity i))) ∘
        Sum.elim Sum.inl (fun (j : Fin B.arity) => Sum.inr (Fin.natAdd A.arity j)) =
        Sum.elim id (prodRight (prodLeft x)) := by ext s; rcases s with m | j <;> rfl
    have hC' : Sum.elim id x ∘ Sum.elim Sum.inl (fun (k : Fin C.arity) => Sum.inr (Fin.natAdd (A.arity + B.arity) k)) =
        Sum.elim id (prodRight x) := by ext s; rcases s with m | k <;> rfl
    rw [hx_comp]
    constructor
    · rintro ⟨⟨⟨hx, h1⟩, h2⟩, h3⟩
      have hx_a : prodLeft (prodLeft x) ∈ A.ext := by
        change A.formula.Realize (Sum.elim id (prodLeft (prodLeft x)))
        rw [← hA']; exact hx.1.1
      have hx_b : prodRight (prodLeft x) ∈ B.ext := by
        change B.formula.Realize (Sum.elim id (prodRight (prodLeft x)))
        rw [← hB']; exact hx.1.2
      have hx_c : prodRight x ∈ C.ext := by
        change C.formula.Realize (Sum.elim id (prodRight x))
        rw [← hC']; exact hx.2
      have hx1 : prodLeft x ∈ (prodSet A B).ext := (mem_prodSet_iff A B (prodLeft x)).2 ⟨hx_a, hx_b⟩
      have hx' : x ∈ (prodSet (prodSet A B) C).ext :=
        (mem_prodSet_iff (prodSet A B) C x).2 ⟨hx1, hx_c⟩
      refine ⟨hx', ?_⟩
      dsimp only [e, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, prodExtEquiv, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]
      rw [← mkProd_eta y, show prodLeft y = prodLeft (prodLeft x) from funext (fun i => (h1 i).symm)]
      congr 1
      rw [← mkProd_eta (prodRight y),
        show prodLeft (prodRight y) = prodRight (prodLeft x) from funext (fun j => (h2 j).symm),
        show prodRight (prodRight y) = prodRight x from funext (fun k => (h3 k).symm)]; rfl
    · rintro ⟨hx, rfl⟩
      have hx' := (mem_prodSet_iff (prodSet A B) C x).1 hx
      have hx1 := (mem_prodSet_iff A B (prodLeft x)).1 hx'.1
      have hx_a : A.formula.Realize ((Sum.elim id x ∘ Sum.elim Sum.inl (fun (i : Fin (prodSet A B).arity) => Sum.inr (Fin.castAdd C.arity i))) ∘
            Sum.elim Sum.inl (fun (i : Fin A.arity) => Sum.inr (Fin.castAdd B.arity i))) := by
        rw [hA']; exact hx1.1
      have hx_b : B.formula.Realize ((Sum.elim id x ∘ Sum.elim Sum.inl (fun (i : Fin (prodSet A B).arity) => Sum.inr (Fin.castAdd C.arity i))) ∘
            Sum.elim Sum.inl (fun (j : Fin B.arity) => Sum.inr (Fin.natAdd A.arity j))) := by
        rw [hB']; exact hx1.2
      have hx_c : C.formula.Realize (Sum.elim id x ∘ Sum.elim Sum.inl (fun (k : Fin C.arity) => Sum.inr (Fin.natAdd (A.arity + B.arity) k))) := by
        rw [hC']; exact hx'.2
      have hx'' : (A.formula.Realize ((Sum.elim id x ∘ Sum.elim Sum.inl (fun i => Sum.inr (Fin.castAdd C.arity i))) ∘
            Sum.elim Sum.inl (fun i => Sum.inr (Fin.castAdd B.arity i))) ∧
          B.formula.Realize ((Sum.elim id x ∘ Sum.elim Sum.inl (fun i => Sum.inr (Fin.castAdd C.arity i))) ∘
            Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd A.arity j)))) ∧
          C.formula.Realize (Sum.elim id x ∘ Sum.elim Sum.inl (fun k => Sum.inr (Fin.natAdd (A.arity + B.arity) k))) :=
        ⟨⟨hx_a, hx_b⟩, hx_c⟩
      have he_val : (e ⟨x, hx⟩ : Fin (prodSet A (prodSet B C)).arity → M) =
          mkProd (prodLeft (prodLeft x)) (mkProd (prodRight (prodLeft x)) (prodRight x)) := rfl
      rw [he_val]
      refine ⟨⟨⟨hx'', fun i => ?_⟩, fun j => ?_⟩, fun k => ?_⟩
      · exact (congrFun (prodLeft_mkProd (prodLeft (prodLeft x)) (mkProd (prodRight (prodLeft x)) (prodRight x))) i).symm
      · rw [show mkProd (prodLeft (prodLeft x)) (mkProd (prodRight (prodLeft x)) (prodRight x))
            (Fin.natAdd A.arity (Fin.castAdd C.arity j)) =
            prodLeft (prodRight (mkProd (prodLeft (prodLeft x)) (mkProd (prodRight (prodLeft x)) (prodRight x)))) j from rfl]
        rw [prodRight_mkProd, prodLeft_mkProd]; rfl
      · rw [show mkProd (prodLeft (prodLeft x)) (mkProd (prodRight (prodLeft x)) (prodRight x))
            (Fin.natAdd A.arity (Fin.natAdd B.arity k)) =
            prodRight (prodRight (mkProd (prodLeft (prodLeft x)) (mkProd (prodRight (prodLeft x)) (prodRight x)))) k from rfl]
        rw [prodRight_mkProd, prodRight_mkProd]; rfl)

private def prodSet_unit {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A : DefSet L M) : DefBijection (prodSet A (unitSet L M)) A := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have mem_prodSet_iff : ∀ (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M),
      x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext :=
    fun A B x => (mem_prodSet_iff_box A B x).down
  have hunit : Unique (unitSet L M).ext :=
    ⟨⟨⟨Fin.elim0, Formula.realize_top.2 trivial⟩⟩,
     fun ⟨_, _⟩ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  let e : (prodSet A (unitSet L M)).ext ≃ A.ext :=
    (prodExtEquiv A (unitSet L M)).trans (Equiv.prodUnique A.ext (unitSet L M).ext)
  let g : L.Formula (M ⊕ (Fin (prodSet A (unitSet L M)).arity ⊕ Fin A.arity)) :=
    (prodSet A (unitSet L M)).formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.castAdd (unitSet L M).arity i)))
      (fun i => Sum.inr (Sum.inr i))
  exact DefBijection.ofEquiv e g (fun x y => by
    dsimp only [g]
    simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl]
    have hx_comp : Sum.elim id (Sum.elim x y) ∘
        Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) = Sum.elim id x := by
      ext s; rcases s with m | i <;> rfl
    rw [hx_comp]
    have hL : Sum.elim id x ∘ Sum.elim Sum.inl (fun (i : Fin A.arity) =>
          (Sum.inr (Fin.castAdd (unitSet L M).arity i) : M ⊕ Fin (prodSet A (unitSet L M)).arity)) =
        Sum.elim id (prodLeft x) := by ext s; rcases s with m | i <;> rfl
    constructor
    · rintro ⟨hx, h1⟩
      have hxa : prodLeft x ∈ A.ext := by
        change A.formula.Realize (Sum.elim id (prodLeft x))
        rw [← hL]; exact hx.1
      have hx' : x ∈ (prodSet A (unitSet L M)).ext :=
        (mem_prodSet_iff A (unitSet L M) x).2 ⟨hxa, Formula.realize_top.2 trivial⟩
      refine ⟨hx', ?_⟩
      dsimp only [e, Equiv.trans_apply, Equiv.prodUnique_apply, prodExtEquiv, Equiv.coe_fn_mk]
      exact (funext h1).symm
    · rintro ⟨hx, rfl⟩
      have hxa : A.formula.Realize (Sum.elim id x ∘ Sum.elim Sum.inl (fun (i : Fin A.arity) =>
          (Sum.inr (Fin.castAdd (unitSet L M).arity i) : M ⊕ Fin (prodSet A (unitSet L M)).arity))) := by
        rw [hL]; exact ((mem_prodSet_iff A (unitSet L M) x).1 hx).1
      exact ⟨⟨hxa, Formula.realize_top.2 trivial⟩, fun _ => rfl⟩)

private def prodSet_empty {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A : DefSet L M) : DefBijection (prodSet A (emptySet L M)) (emptySet L M) := by
  have mem_prodSet_iff : ∀ (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M),
      x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext :=
    fun A B x => (mem_prodSet_iff_box A B x).down
  exact
  { graph := ⊥
    graph_mem_left := fun _ _ h => False.elim h
    graph_mem_right := fun _ _ h => False.elim h
    left_unique := fun x hx => False.elim ((mem_prodSet_iff A (emptySet L M) x).1 hx).2
    right_unique := fun _ hy => False.elim hy }

private noncomputable def prodSet_disjUnion_left {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B C : DefSet L M) :
    DefBijection (prodSet (disjUnion A B) C) (disjUnion (prodSet A C) (prodSet B C)) := by
  have realize_eqVars : ∀ {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M),
      (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
    fun f g v => (realize_eqVars_box f g v).down
  have mkDisj_zero : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      mkDisj t l r 0 = t := fun t l r => (mkDisj_zero_box t l r).down
  have disjLeft_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjLeft (mkDisj t l r) = l := fun t l r => (disjLeft_mkDisj_box t l r).down
  have disjRight_mkDisj : ∀ {m n : ℕ} (t : M) (l : Fin m → M) (r : Fin n → M),
      disjRight (mkDisj t l r) = r := fun t l r => (disjRight_mkDisj_box t l r).down
  have mkDisj_eta : ∀ {m n : ℕ} (x : Fin (1 + (m + n)) → M),
      mkDisj (x 0) (disjLeft x) (disjRight x) = x := fun x => (mkDisj_eta_box x).down
  have mem_disjUnion_iff : ∀ (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M),
      x ∈ (disjUnion A B).ext ↔
        (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
        (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) :=
    fun A B x => (mem_disjUnion_iff_box A B x).down
  have prodLeft_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodLeft (mkProd l r) = l := fun l r => (prodLeft_mkProd_box l r).down
  have prodRight_mkProd : ∀ {m n : ℕ} (l : Fin m → M) (r : Fin n → M),
      prodRight (mkProd l r) = r := fun l r => (prodRight_mkProd_box l r).down
  have mkProd_eta : ∀ {m n : ℕ} (x : Fin (m + n) → M),
      mkProd (prodLeft x) (prodRight x) = x := fun x => (mkProd_eta_box x).down
  have mem_prodSet_iff : ∀ (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M),
      x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext :=
    fun A B x => (mem_prodSet_iff_box A B x).down
  have disjExtEquiv_apply_zero : ∀ {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M}
      (hx : x ∈ (disjUnion A B).ext) (hx0 : x 0 = tagZero) (hA : disjLeft x ∈ A.ext),
      disjExtEquiv A B ⟨x, hx⟩ = Sum.inl ⟨disjLeft x, hA⟩ :=
    fun hx hx0 hA => (disjExtEquiv_apply_zero_box hx hx0 hA).down
  have disjExtEquiv_apply_one : ∀ {A B : DefSet L M} {x : Fin (disjUnion A B).arity → M}
      (hx : x ∈ (disjUnion A B).ext) (hx0 : x 0 = tagOne) (hB : disjRight x ∈ B.ext),
      disjExtEquiv A B ⟨x, hx⟩ = Sum.inr ⟨disjRight x, hB⟩ :=
    fun hx hx0 hB => (disjExtEquiv_apply_one_box hx hx0 hB).down
  have prodExtEquiv_apply : ∀ (A B : DefSet L M) (x : (prodSet A B).ext),
      prodExtEquiv A B x =
        (⟨prodLeft x.1, ((mem_prodSet_iff A B x.1).1 x.2).1⟩,
         ⟨prodRight x.1, ((mem_prodSet_iff A B x.1).1 x.2).2⟩) :=
    fun A B x => (prodExtEquiv_apply_box A B x).down
  let e := (prodExtEquiv (disjUnion A B) C).trans
    ((Equiv.prodCongr (disjExtEquiv A B) (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans
    ((Equiv.sumCongr (prodExtEquiv A C).symm (prodExtEquiv B C).symm).trans
    (disjExtEquiv (prodSet A C) (prodSet B C)).symm)))
  let gL : L.Formula (M ⊕ (Fin (prodSet (disjUnion A B) C).arity ⊕
      Fin (disjUnion (prodSet A C) (prodSet B C)).arity)) :=
    (Term.var (Sum.inr (Sum.inl (Fin.castAdd C.arity 0)))).equal (Term.var (Sum.inl tagZero)) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i)))))) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j))))) (fun _ => Sum.inl tagZero) ⊓
    C.formula.relabel (Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl (Fin.natAdd (disjUnion A B).arity k)))) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i)))))
      (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd (B.arity + C.arity) (Fin.castAdd C.arity i))))) ⊓
    eqVars (fun k => Sum.inr (Sum.inl (Fin.natAdd (disjUnion A B).arity k)))
      (fun k => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd (B.arity + C.arity) (Fin.natAdd A.arity k))))) ⊓
    eqVars (fun jk => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd (A.arity + C.arity) jk)))) (fun _ => Sum.inl tagZero)
  let gR : L.Formula (M ⊕ (Fin (prodSet (disjUnion A B) C).arity ⊕
      Fin (disjUnion (prodSet A C) (prodSet B C)).arity)) :=
    (Term.var (Sum.inr (Sum.inl (Fin.castAdd C.arity 0)))).equal (Term.var (Sum.inl tagOne)) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagOne)) ⊓
    eqVars (fun i => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i))))) (fun _ => Sum.inl tagZero) ⊓
    B.formula.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j)))))) ⊓
    C.formula.relabel (Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl (Fin.natAdd (disjUnion A B).arity k)))) ⊓
    eqVars (fun ik => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd (B.arity + C.arity) ik)))) (fun _ => Sum.inl tagZero) ⊓
    eqVars (fun j => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j)))))
      (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd (A.arity + C.arity) (Fin.castAdd C.arity j))))) ⊓
    eqVars (fun k => Sum.inr (Sum.inl (Fin.natAdd (disjUnion A B).arity k)))
      (fun k => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd (A.arity + C.arity) (Fin.natAdd B.arity k)))))
  exact DefBijection.ofEquiv e (gL ⊔ gR) (fun x y => by
    dsimp only [gL, gR]
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl]
    have hA' : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl
        (fun i => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.castAdd B.arity i))))) =
        Sum.elim id (disjLeft (prodLeft x)) := by ext s; rcases s with m | i <;> rfl
    have hB' : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl
        (fun j => Sum.inr (Sum.inl (Fin.castAdd C.arity (Fin.natAdd 1 (Fin.natAdd A.arity j))))) =
        Sum.elim id (disjRight (prodLeft x)) := by ext s; rcases s with m | j <;> rfl
    have hC' : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl
        (fun k => Sum.inr (Sum.inl (Fin.natAdd (disjUnion A B).arity k))) =
        Sum.elim id (prodRight x) := by ext s; rcases s with m | k <;> rfl
    rw [hA', hB', hC']
    constructor
    · rintro (⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hA⟩, hxr⟩, hC⟩, heqA⟩, heqC⟩, hyr⟩ |
        ⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hxl⟩, hB⟩, hC⟩, hyl⟩, heqB⟩, heqC⟩)
      · have hxl : prodLeft x ∈ (disjUnion A B).ext := by
          rw [mem_disjUnion_iff]; left; exact ⟨hx0, hA, hxr⟩
        have hx : x ∈ (prodSet (disjUnion A B) C).ext := (mem_prodSet_iff _ _ _).2 ⟨hxl, hC⟩
        refine ⟨hx, ?_⟩
        have hde : (e ⟨x, hx⟩ : Fin (disjUnion (prodSet A C) (prodSet B C)).arity → M) =
            mkDisj tagZero (mkProd (disjLeft (prodLeft x)) (prodRight x)) (fun _ => tagZero) := by
          dsimp only [e]
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
            prodExtEquiv_apply, Equiv.prodCongr_apply, Prod.map_apply,
            disjExtEquiv_apply_zero _ hx0 hA, Equiv.refl_apply]
          rfl
        rw [hde]
        rw [← mkDisj_eta y, hy0, show disjRight y = fun _ => tagZero from funext hyr]
        congr 1
        rw [← mkProd_eta (disjLeft y),
          show prodLeft (disjLeft y) = disjLeft (prodLeft x) from funext (fun i => (heqA i).symm),
          show prodRight (disjLeft y) = prodRight x from funext (fun k => (heqC k).symm)]
      · have hxl : prodLeft x ∈ (disjUnion A B).ext := by
          rw [mem_disjUnion_iff]; right; exact ⟨hx0, hxl, hB⟩
        have hx : x ∈ (prodSet (disjUnion A B) C).ext := (mem_prodSet_iff _ _ _).2 ⟨hxl, hC⟩
        refine ⟨hx, ?_⟩
        have hde : (e ⟨x, hx⟩ : Fin (disjUnion (prodSet A C) (prodSet B C)).arity → M) =
            mkDisj tagOne (fun _ => tagZero) (mkProd (disjRight (prodLeft x)) (prodRight x)) := by
          dsimp only [e]
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
            prodExtEquiv_apply, Equiv.prodCongr_apply, Prod.map_apply,
            disjExtEquiv_apply_one _ hx0 hB, Equiv.refl_apply]
          rfl
        rw [hde]
        rw [← mkDisj_eta y, hy0, show disjLeft y = fun _ => tagZero from funext hyl]
        congr 1
        rw [← mkProd_eta (disjRight y),
          show prodLeft (disjRight y) = disjRight (prodLeft x) from funext (fun j => (heqB j).symm),
          show prodRight (disjRight y) = prodRight x from funext (fun k => (heqC k).symm)]
    · rintro ⟨hx, rfl⟩
      have hx' := (mem_prodSet_iff _ _ _).1 hx
      have hxl := hx'.1
      have hC := hx'.2
      have hxl' := hxl
      rw [mem_disjUnion_iff] at hxl
      rcases hxl with ⟨hx0, hA, hxr⟩ | ⟨hx0, hxl1, hB⟩
      · left
        have hde : (e ⟨x, hx⟩ : Fin (disjUnion (prodSet A C) (prodSet B C)).arity → M) =
            mkDisj tagZero (mkProd (disjLeft (prodLeft x)) (prodRight x)) (fun _ => tagZero) := by
          dsimp only [e]
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
            prodExtEquiv_apply, Equiv.prodCongr_apply, Prod.map_apply,
            disjExtEquiv_apply_zero _ hx0 hA, Equiv.refl_apply]
          rfl
        rw [hde]
        refine ⟨⟨⟨⟨⟨⟨⟨hx0, mkDisj_zero _ _ _⟩, hA⟩, hxr⟩, hC⟩, fun i => ?_⟩, fun k => ?_⟩,
          fun jk => congrFun (disjRight_mkDisj _ _ _) jk⟩
        · rw [show mkDisj tagZero (mkProd (disjLeft (prodLeft x)) (prodRight x)) (fun _ => tagZero)
            (Fin.natAdd 1 (Fin.castAdd (B.arity + C.arity) (Fin.castAdd C.arity i))) =
            prodLeft (disjLeft (mkDisj tagZero (mkProd (disjLeft (prodLeft x)) (prodRight x)) (fun _ => tagZero))) i from rfl]
          rw [disjLeft_mkDisj, prodLeft_mkProd]; rfl
        · rw [show mkDisj tagZero (mkProd (disjLeft (prodLeft x)) (prodRight x)) (fun _ => tagZero)
            (Fin.natAdd 1 (Fin.castAdd (B.arity + C.arity) (Fin.natAdd A.arity k))) =
            prodRight (disjLeft (mkDisj tagZero (mkProd (disjLeft (prodLeft x)) (prodRight x)) (fun _ => tagZero))) k from rfl]
          rw [disjLeft_mkDisj, prodRight_mkProd]; rfl
      · right
        have hde : (e ⟨x, hx⟩ : Fin (disjUnion (prodSet A C) (prodSet B C)).arity → M) =
            mkDisj tagOne (fun _ => tagZero) (mkProd (disjRight (prodLeft x)) (prodRight x)) := by
          dsimp only [e]
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
            prodExtEquiv_apply, Equiv.prodCongr_apply, Prod.map_apply,
            disjExtEquiv_apply_one _ hx0 hB, Equiv.refl_apply]
          rfl
        rw [hde]
        refine ⟨⟨⟨⟨⟨⟨⟨hx0, mkDisj_zero _ _ _⟩, hxl1⟩, hB⟩, hC⟩,
          fun ik => congrFun (disjLeft_mkDisj _ _ _) ik⟩, fun j => ?_⟩, fun k => ?_⟩
        · rw [show mkDisj tagOne (fun _ => tagZero) (mkProd (disjRight (prodLeft x)) (prodRight x))
            (Fin.natAdd 1 (Fin.natAdd (A.arity + C.arity) (Fin.castAdd C.arity j))) =
            prodLeft (disjRight (mkDisj tagOne (fun _ => tagZero) (mkProd (disjRight (prodLeft x)) (prodRight x)))) j from rfl]
          rw [disjRight_mkDisj, prodLeft_mkProd]; rfl
        · rw [show mkDisj tagOne (fun _ => tagZero) (mkProd (disjRight (prodLeft x)) (prodRight x))
            (Fin.natAdd 1 (Fin.natAdd (A.arity + C.arity) (Fin.natAdd B.arity k))) =
            prodRight (disjRight (mkDisj tagOne (fun _ => tagZero) (mkProd (disjRight (prodLeft x)) (prodRight x)))) k from rfl]
          rw [disjRight_mkDisj, prodRight_mkProd]; rfl)

/-! ## Grothendieck Semiring and Ring `K₀(M)` -/

/-- Equivalence relation of definable bijection on definable sets. -/
def K0Setoid (L : Language.{0, 0}) (M : Type) [L.Structure M] : Setoid (DefSet L M) where
  r A B := Nonempty (DefBijection A B)
  iseqv :=
    ⟨fun A => ⟨DefBijection.refl A⟩,
     fun ⟨f⟩ => ⟨f.symm⟩,
     fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- The Grothendieck semiring of definable sets up to definable bijection. -/
def K0Monoid (L : Language.{0, 0}) (M : Type) [L.Structure M] : Type :=
  Quotient (K0Setoid L M)

private def k0MonoidZero {L : Language.{0, 0}} {M : Type} [L.Structure M] :
    K0Monoid L M :=
  Quotient.mk (K0Setoid L M) (emptySet L M)

private noncomputable def k0MonoidAdd {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] : K0Monoid L M → K0Monoid L M → K0Monoid L M :=
  Quotient.lift₂ (fun A B => Quotient.mk (K0Setoid L M) (disjUnion A B))
    (fun _ _ _ _ ⟨f⟩ ⟨g⟩ => Quotient.sound ⟨disjUnionCongr f g⟩)

private def k0MonoidMul {L : Language.{0, 0}} {M : Type} [L.Structure M] :
    K0Monoid L M → K0Monoid L M → K0Monoid L M :=
  Quotient.lift₂ (fun A B => Quotient.mk (K0Setoid L M) (prodSet A B))
    (fun _ _ _ _ ⟨f⟩ ⟨g⟩ => Quotient.sound ⟨prodSetCongr f g⟩)

private noncomputable instance instCommSemiringK0Monoid {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] : CommSemiring (K0Monoid L M) where
  add := k0MonoidAdd
  add_assoc a b c := Quotient.inductionOn₃ a b c fun A B C =>
    Quotient.sound ⟨disjUnion_assoc A B C⟩
  zero := k0MonoidZero
  zero_add a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨(disjUnion_comm (emptySet L M) A).trans (disjUnion_empty A)⟩
  add_zero a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨disjUnion_empty A⟩
  add_comm a b := Quotient.inductionOn₂ a b fun A B =>
    Quotient.sound ⟨disjUnion_comm A B⟩
  nsmul := @nsmulRec _ ⟨k0MonoidZero⟩ ⟨k0MonoidAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  mul := k0MonoidMul
  left_distrib a b c := Quotient.inductionOn₃ a b c fun A B C =>
    Quotient.sound ⟨(prodSet_comm A (disjUnion B C)).trans
      ((prodSet_disjUnion_left B C A).trans
        (disjUnionCongr (prodSet_comm B A) (prodSet_comm C A)))⟩
  right_distrib a b c := Quotient.inductionOn₃ a b c fun A B C =>
    Quotient.sound ⟨prodSet_disjUnion_left A B C⟩
  zero_mul a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨(prodSet_comm (emptySet L M) A).trans (prodSet_empty A)⟩
  mul_zero a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨prodSet_empty A⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun A B C =>
    Quotient.sound ⟨prodSet_assoc A B C⟩
  one := Quotient.mk (K0Setoid L M) (unitSet L M)
  one_mul a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨(prodSet_comm (unitSet L M) A).trans (prodSet_unit A)⟩
  mul_one a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨prodSet_unit A⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun A B =>
    Quotient.sound ⟨prodSet_comm A B⟩

private def k0RingSetoid (L : Language.{0, 0}) {M : Type} [L.Structure M] [Nontrivial M] :
    Setoid (K0Monoid L M × K0Monoid L M) where
  r x y := ∃ e : K0Monoid L M, x.1 + y.2 + e = y.1 + x.2 + e
  iseqv :=
    ⟨fun x => ⟨0, rfl⟩,
     fun ⟨e, h⟩ => ⟨e, h.symm⟩,
     fun {x y z} ⟨e1, h1⟩ ⟨e2, h2⟩ => ⟨y.1 + y.2 + e1 + e2, by
       have hsum : (x.1 + y.2 + e1) + (y.1 + z.2 + e2) = (y.1 + x.2 + e1) + (z.1 + y.2 + e2) := by
         rw [h1, h2]
       have hL : x.1 + z.2 + (y.1 + y.2 + e1 + e2) = (x.1 + y.2 + e1) + (y.1 + z.2 + e2) := by ac_rfl
       have hR : (y.1 + x.2 + e1) + (z.1 + y.2 + e2) = z.1 + x.2 + (y.1 + y.2 + e1 + e2) := by ac_rfl
       exact hL.trans (hsum.trans hR)⟩⟩

/-- The Grothendieck ring `K₀(M)` of a first-order structure `M`. -/
def K₀ (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M] : Type :=
  Quotient (k0RingSetoid (L := L) (M := M))

private noncomputable def k0Zero {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M] :
    K₀ L M :=
  Quotient.mk (k0RingSetoid (L := L) (M := M)) (0, 0)

private noncomputable def k0Add {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] : K₀ L M → K₀ L M → K₀ L M :=
  Quotient.lift₂ (fun x y => Quotient.mk (k0RingSetoid (L := L) (M := M)) (x.1 + y.1, x.2 + y.2))
    (fun x₁ y₁ x₂ y₂ ⟨e1, h1⟩ ⟨e2, h2⟩ => Quotient.sound ⟨e1 + e2, by
      dsimp only
      have hsum := congrArg₂ (· + ·) h1 h2
      have hL : x₁.1 + y₁.1 + (x₂.2 + y₂.2) + (e1 + e2) =
          (x₁.1 + x₂.2 + e1) + (y₁.1 + y₂.2 + e2) := by
        simp only [add_left_comm, add_comm]
      have hR : (x₂.1 + x₁.2 + e1) + (y₂.1 + y₁.2 + e2) =
          x₂.1 + y₂.1 + (x₁.2 + y₁.2) + (e1 + e2) := by
        simp only [add_left_comm, add_comm]
      exact hL.trans (hsum.trans hR)⟩)

private noncomputable def k0Neg {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] : K₀ L M → K₀ L M :=
  Quotient.lift (fun x => Quotient.mk (k0RingSetoid (L := L) (M := M)) (x.2, x.1))
    (fun x y ⟨e, h⟩ => Quotient.sound ⟨e, by
      dsimp only
      have h1 : x.2 + y.1 + e = y.1 + x.2 + e := by simp only [add_comm]
      have h2 : x.1 + y.2 + e = y.2 + x.1 + e := by simp only [add_comm]
      exact h1.trans (h.symm.trans h2)⟩)

noncomputable instance instCommRingK0 (L : Language.{0, 0}) (M : Type)
    [L.Structure M] [Nontrivial M] : CommRing (K₀ L M) where
  add := k0Add
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    Quotient.sound ⟨0, by simp only [add_assoc, add_zero]⟩
  zero := k0Zero
  zero_add a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨0, by simp only [zero_add, add_zero]⟩
  add_zero a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨0, by simp only [add_zero]⟩
  neg := k0Neg
  neg_add_cancel a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨0, by simp only [add_zero, add_comm]⟩
  add_comm a b := Quotient.inductionOn₂ a b fun x y =>
    Quotient.sound ⟨0, by simp only [add_comm]⟩
  nsmul := @nsmulRec _ ⟨k0Zero⟩ ⟨k0Add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨k0Zero⟩ ⟨k0Add⟩ ⟨k0Neg⟩ (@nsmulRec _ ⟨k0Zero⟩ ⟨k0Add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  mul := Quotient.lift₂
    (fun x y => Quotient.mk (k0RingSetoid (L := L) (M := M))
      (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1))
    (fun x₁ y₁ x₂ y₂ ⟨e1, h1⟩ ⟨e2, h2⟩ => Quotient.sound
      ⟨e1 * y₁.1 + e1 * y₁.2 + x₂.1 * e2 + x₂.2 * e2 +
        (x₂.1 * y₁.1 + x₂.2 * y₁.2 + x₂.1 * y₁.2 + x₂.2 * y₁.1), by
        dsimp only
        have hx : (x₁.1 + x₂.2 + e1) * y₁.1 + (x₂.1 + x₁.2 + e1) * y₁.2 =
            (x₂.1 + x₁.2 + e1) * y₁.1 + (x₁.1 + x₂.2 + e1) * y₁.2 := by rw [h1]
        have hy : x₂.1 * (y₁.1 + y₂.2 + e2) + x₂.2 * (y₂.1 + y₁.2 + e2) =
            x₂.1 * (y₂.1 + y₁.2 + e2) + x₂.2 * (y₁.1 + y₂.2 + e2) := by rw [h2]
        simp only [add_mul, mul_add] at hx hy
        have hsum := congrArg₂ (· + ·) hx hy
        have hL : (x₁.1 * y₁.1 + x₁.2 * y₁.2) + (x₂.1 * y₂.2 + x₂.2 * y₂.1) +
            (e1 * y₁.1 + e1 * y₁.2 + x₂.1 * e2 + x₂.2 * e2 +
              (x₂.1 * y₁.1 + x₂.2 * y₁.2 + x₂.1 * y₁.2 + x₂.2 * y₁.1)) =
            (x₁.1 * y₁.1 + x₂.2 * y₁.1 + e1 * y₁.1 + (x₂.1 * y₁.2 + x₁.2 * y₁.2 + e1 * y₁.2)) +
              (x₂.1 * y₁.1 + x₂.1 * y₂.2 + x₂.1 * e2 + (x₂.2 * y₂.1 + x₂.2 * y₁.2 + x₂.2 * e2)) := by
          simp only [add_assoc, add_left_comm, add_comm]
        have hR : (x₂.1 * y₁.1 + x₁.2 * y₁.1 + e1 * y₁.1 + (x₁.1 * y₁.2 + x₂.2 * y₁.2 + e1 * y₁.2)) +
              (x₂.1 * y₂.1 + x₂.1 * y₁.2 + x₂.1 * e2 + (x₂.2 * y₁.1 + x₂.2 * y₂.2 + x₂.2 * e2)) =
            (x₂.1 * y₂.1 + x₂.2 * y₂.2) + (x₁.1 * y₁.2 + x₁.2 * y₁.1) +
            (e1 * y₁.1 + e1 * y₁.2 + x₂.1 * e2 + x₂.2 * e2 +
              (x₂.1 * y₁.1 + x₂.2 * y₁.2 + x₂.1 * y₁.2 + x₂.2 * y₁.1)) := by
          simp only [add_assoc, add_left_comm, add_comm]
        exact hL.trans (hsum.trans hR)⟩)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    Quotient.sound ⟨0, by simp only [mul_add, add_zero, add_assoc, add_left_comm, add_comm]⟩
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    Quotient.sound ⟨0, by simp only [add_mul, add_zero, add_assoc, add_left_comm, add_comm]⟩
  zero_mul a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨0, by simp only [zero_mul, add_zero]⟩
  mul_zero a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨0, by simp only [mul_zero, add_zero]⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    Quotient.sound ⟨0, by simp only [add_mul, mul_add, mul_assoc, add_zero, add_assoc, add_left_comm, add_comm]⟩
  one := Quotient.mk (k0RingSetoid (L := L) (M := M)) (1, 0)
  one_mul a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨0, by simp only [one_mul, zero_mul, add_zero]⟩
  mul_one a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨0, by simp only [mul_one, mul_zero, add_zero, zero_add]⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun x y =>
    Quotient.sound ⟨0, by simp only [mul_comm, add_zero, add_assoc, add_left_comm, add_comm]⟩

/-- The class `[A]` of a definable set `A` in `K₀(M)`. -/
noncomputable def classOf {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A : DefSet L M) : K₀ L M :=
  Quotient.mk (k0RingSetoid (L := L) (M := M)) (Quotient.mk (K0Setoid L M) A, 0)

/-- A weak Euler characteristic on `M` with values in a commutative ring `R`. -/
structure WeakEulerChar (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
    (R : Type) [CommRing R] where
  /-- Assignment of a value in `R` to each definable set. -/
  toFun : DefSet L M → R
  /-- The empty set has Euler characteristic `0`. -/
  map_empty : toFun (emptySet L M) = 0
  /-- The singleton set has Euler characteristic `1`. -/
  map_unit : toFun (unitSet L M) = 1
  /-- Definably bijective sets have equal Euler characteristic. -/
  map_bijection : ∀ {A B : DefSet L M}, Nonempty (DefBijection A B) → toFun A = toFun B
  /-- Additivity under definable disjoint union. -/
  map_disjUnion : ∀ A B : DefSet L M, toFun (disjUnion A B) = toFun A + toFun B
  /-- Multiplicativity under definable Cartesian product. -/
  map_prodSet : ∀ A B : DefSet L M, toFun (prodSet A B) = toFun A * toFun B

/-- Language with a single unary function symbol `S` (successor). -/
def succLang : Language.{0, 0} where
  Functions n := if n = 1 then Unit else Empty
  Relations _ := Empty

/-- Standard successor structure `(ℕ, S)` for `succLang`. -/
instance instSuccLangNat : succLang.Structure ℕ where
  funMap {n} f :=
    if h : n = 1 then fun x => Nat.succ (x (Fin.cast h.symm 0))
    else Empty.elim (by simpa [succLang, h] using f)
  RelMap {_} r := Empty.elim r

/--
Main theorem for mo-149226 (Cardinality of Grothendieck rings in model theory):
1. Universal property of `K₀(M)` with respect to weak Euler characteristics.
2. Characterization of triviality `|K₀(M)| = 1` via a definable bijection `A → A \ {a}`.
3. The infinite successor structure `(ℕ, S)` has trivial Grothendieck ring (`|K₀(ℕ, S)| = 1`).
4. Every finite nontrivial structure has `K₀(M) ≃+* ℤ` (hence infinite Grothendieck ring).
5. Characterization of `K₀(M) ≃+* ZMod 2` (Emil Jeřábek's criterion for `|K₀(M)| = 2`).
6. Analysis of the two conditions in mo-149226: definable bijections `M → M \ {a, b}` (`a ≠ b`)
   and `M → M × M` yield `2 = 0` and `[M]^2 = [M]` in `K₀(M)`, and together with `[A]`
   generated over `ℤ` by `1, [M]` with `[M] ∈ {0, 1}` imply `|K₀(M)| ≤ 2`.
-/
theorem main :
    (∀ (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
        (R : Type) [CommRing R] (χ : WeakEulerChar L M R),
      ∃! f : K₀ L M →+* R, ∀ A : DefSet L M, f (classOf A) = χ.toFun A) ∧
    (∀ (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M],
      Subsingleton (K₀ L M) ↔
        ∃ (A : DefSet L M) (a : Fin A.arity → M),
          a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a))) ∧
    Subsingleton (K₀ succLang ℕ) ∧
    (∀ (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M] [Finite M],
      Nonempty (K₀ L M ≃+* ℤ) ∧ Infinite (K₀ L M)) ∧
    (∀ (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M],
      Nonempty (K₀ L M ≃+* ZMod 2) ↔
        (¬ ∃ (A : DefSet L M) (a : Fin A.arity → M),
          a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a))) ∧
        ((2 : K₀ L M) = 0) ∧
        (∀ A : DefSet L M, classOf A = 0 ∨ classOf A = 1)) ∧
    (∀ (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
        (a b : Fin 1 → M), a ≠ b →
      Nonempty (DefBijection (univSet L M) (eraseTwoPoints (univSet L M) a b)) →
      Nonempty (DefBijection (univSet L M) (prodSet (univSet L M) (univSet L M))) →
      ((2 : K₀ L M) = 0) ∧
      ((classOf (univSet L M)) ^ 2 = classOf (univSet L M)) ∧
      (((∀ A : DefSet L M, ∃ c d : ℤ, classOf A = (c : K₀ L M) + (d : K₀ L M) * classOf (univSet L M)) ∧
          (classOf (univSet L M) = 0 ∨ classOf (univSet L M) = 1)) →
        Subsingleton (K₀ L M) ∨ Nonempty (K₀ L M ≃+* ZMod 2))) := by
  sorry

end OMA.S_mo_149226
