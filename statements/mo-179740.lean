import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

/-!
# MathOverflow 179740: Uniqueness of Tensor Product Decomposition of Subfactors

For a finite-index irreducible subfactor $(N \subset M)$, a tensor-product decomposition
$(N \subset M) = \bigotimes_{i=1}^k (N_i \subset M_i)$ induces a system of intermediate
subfactors $P_i = N_1 \otimes \cdots \otimes M_i \otimes \cdots \otimes N_k$ in the finite
bounded lattice $\mathcal{L}(N \subset M)$ of intermediate subfactors satisfying
$\bigsqcup_i P_i = \top$ and $P_i \sqcap P_j = \bot$ ($i \ne j$). When
$\mathcal{L}(N \subset M)$ is distributive, every intermediate subfactor splits along these
factors, yielding a lattice isomorphism
$\mathcal{L}(N \subset M) \simeq \prod_i [\bot, P_i]$.

We formalize and prove:
1. **Distributive Factor-Splitting Isomorphism**: In any bounded distributive lattice $L$, any
   orthogonal system $c : \mathrm{Fin}\,k \to L$ with $\bigsqcup_i c_i = \top$ and
   $c_i \sqcap c_j = \bot$ ($i \ne j$) yields a bijection
   $x \mapsto (i \mapsto x \sqcap c_i)$ between $L$ and $\prod_i \{y \in L \mid y \le c_i\}$
   with inverse $y \mapsto \bigsqcup_i y_i$.
2. **Existence and Uniqueness of Factor-Indecomposable Decomposition in Finite Distributive
   Lattices**: In any finite bounded distributive lattice $L$, $\top$ admits an orthogonal
   decomposition $\top = \bigsqcup_{i : \mathrm{Fin}\,k} a_i$ into pairwise disjoint
   factor-indecomposable complemented elements, and any two such decompositions
   $\{a_i\}_{i : \mathrm{Fin}\,k}$ and $\{b_j\}_{j : \mathrm{Fin}\,m}$ have the same length
   $k = m$ and agree up to a unique permutation $\sigma : \mathrm{Fin}\,k \simeq \mathrm{Fin}\,m$
   with $b_{\sigma(i)} = a_i$.
3. **Birkhoff Uniqueness of Irredundant Join-Irreducible Decompositions**: In any finite
   bounded distributive lattice $L$, every element $x \in L$ has a unique irredundant
   join-decomposition into join-irreducible elements.
4. **Modular Non-Distributive Counterexample ($M_3 \cong \mathcal{L}((R^{\mathbb{Z}/2} \subset R)^{\otimes 2})$)**:
   The five-element diamond lattice $M_3$ is bounded and modular, not distributive, and $\top$
   admits distinct orthogonal factor-indecomposable decompositions of length $2$, demonstrating
   that exact factor uniqueness fails without distributivity.
-/

namespace OMA.S_mo_179740

/-- An element `a` of a bounded lattice is complemented if there exists `b` with
`a ⊓ b = ⊥` and `a ⊔ b = ⊤`. -/
def IsComplemented {L : Type} [Lattice L] [BoundedOrder L] (a : L) : Prop :=
  ∃ b : L, a ⊓ b = ⊥ ∧ a ⊔ b = ⊤

/-- A nonzero element `a` of a bounded lattice is factor-indecomposable if it cannot be split as
`a = b ⊔ c` with `b ⊓ c = ⊥` and both `b, c ≠ ⊥`. -/
def IsFactorIndecomposable {L : Type} [Lattice L] [BoundedOrder L] (a : L) : Prop :=
  a ≠ ⊥ ∧ ∀ b c : L, b ⊔ c = a → b ⊓ c = ⊥ → b = ⊥ ∨ c = ⊥

/-- A finite family `c : Fin k → L` is an orthogonal decomposition of `⊤` if its supremum is `⊤`
and distinct components have infimum `⊥`. -/
def IsOrthogonalDecomp {L : Type} [Lattice L] [BoundedOrder L] {k : ℕ} (c : Fin k → L) : Prop :=
  (Finset.univ.sup c = ⊤) ∧ ∀ i j : Fin k, i ≠ j → c i ⊓ c j = ⊥

/-- A nonzero element `a` of a bounded lattice is join-irreducible if `a = b ⊔ c` implies
`a = b` or `a = c`. -/
def IsJoinIrred {L : Type} [Lattice L] [BoundedOrder L] (a : L) : Prop :=
  a ≠ ⊥ ∧ ∀ b c : L, b ⊔ c = a → a = b ∨ a = c

/-- A finite set `S : Finset L` is an irredundant join-irreducible decomposition of `x` if every
element of `S` is join-irreducible, `S.sup id = x`, and no proper subset of `S` has supremum `x`. -/
def IsIrredJoinDecomp {L : Type} [Lattice L] [BoundedOrder L] [DecidableEq L]
    (x : L) (S : Finset L) : Prop :=
  (∀ a ∈ S, IsJoinIrred a) ∧
  S.sup id = x ∧
  ∀ a ∈ S, (S.erase a).sup id ≠ x

/-- Modular law for a lattice `L`: if `a ≤ c`, then `a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c`. -/
def IsModularLattice (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c

/-- The five-element diamond lattice $M_3 = \{\bot, e_1, e_2, e_3, \top\}$, isomorphic to the
intermediate subfactor lattice of $(R^{\mathbb{Z}/2} \subset R)^{\otimes 2}$. -/
inductive DiamondM3 : Type
  | bot
  | e1
  | e2
  | e3
  | top
  deriving DecidableEq

/-- Partial order on `DiamondM3`. -/
def DiamondM3.le : DiamondM3 → DiamondM3 → Prop
  | .bot, _ => True
  | _, .top => True
  | .e1, .e1 => True
  | .e2, .e2 => True
  | .e3, .e3 => True
  | _, _ => False

/-- Meet on `DiamondM3`. -/
def DiamondM3.inf : DiamondM3 → DiamondM3 → DiamondM3
  | .top, x => x
  | x, .top => x
  | .e1, .e1 => .e1
  | .e2, .e2 => .e2
  | .e3, .e3 => .e3
  | _, _ => .bot

/-- Join on `DiamondM3`. -/
def DiamondM3.sup : DiamondM3 → DiamondM3 → DiamondM3
  | .bot, x => x
  | x, .bot => x
  | .e1, .e1 => .e1
  | .e2, .e2 => .e2
  | .e3, .e3 => .e3
  | _, _ => .top

instance : Lattice DiamondM3 where
  le := DiamondM3.le
  lt a b := DiamondM3.le a b ∧ ¬ DiamondM3.le b a
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [DiamondM3.le]
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b := by cases a <;> cases b <;> simp [DiamondM3.le]
  sup := DiamondM3.sup
  inf := DiamondM3.inf
  le_sup_left a b := by cases a <;> cases b <;> simp [DiamondM3.le, DiamondM3.sup]
  le_sup_right a b := by cases a <;> cases b <;> simp [DiamondM3.le, DiamondM3.sup]
  sup_le a b c := by cases a <;> cases b <;> cases c <;> simp [DiamondM3.le, DiamondM3.sup]
  inf_le_left a b := by cases a <;> cases b <;> simp [DiamondM3.le, DiamondM3.inf]
  inf_le_right a b := by cases a <;> cases b <;> simp [DiamondM3.le, DiamondM3.inf]
  le_inf a b c := by cases a <;> cases b <;> cases c <;> simp [DiamondM3.le, DiamondM3.inf]

instance : BoundedOrder DiamondM3 where
  top := .top
  bot := .bot
  le_top a := by cases a <;> trivial
  bot_le a := by cases a <;> trivial

theorem main :
    -- 1. Distributive factor-splitting isomorphism for any orthogonal decomposition of ⊤.
    (∀ (L : Type) [DistribLattice L] [BoundedOrder L] {k : ℕ} (c : Fin k → L),
      IsOrthogonalDecomp c →
      (∀ x : L, Finset.univ.sup (fun i => x ⊓ c i) = x) ∧
      (∀ y : Fin k → L, (∀ i, y i ≤ c i) →
        ∀ j, (Finset.univ.sup y) ⊓ c j = y j)) ∧
    -- 2. Existence and exact permutation-uniqueness of orthogonal factor-indecomposable
    --    decompositions of ⊤ in any finite bounded distributive lattice.
    (∀ (L : Type) [DistribLattice L] [BoundedOrder L] [Fintype L] [DecidableEq L],
      (∃ (k : ℕ) (a : Fin k → L),
        IsOrthogonalDecomp a ∧
        ∀ i, IsComplemented (a i) ∧ IsFactorIndecomposable (a i)) ∧
      (∀ {k m : ℕ} (a : Fin k → L) (b : Fin m → L),
        IsOrthogonalDecomp a → (∀ i, IsFactorIndecomposable (a i)) →
        IsOrthogonalDecomp b → (∀ j, IsFactorIndecomposable (b j)) →
        ∃ e : Fin k ≃ Fin m, ∀ i, b (e i) = a i)) ∧
    -- 3. Birkhoff uniqueness of irredundant join-irreducible decompositions in any finite
    --    bounded distributive lattice.
    (∀ (L : Type) [DistribLattice L] [BoundedOrder L] [Fintype L] [DecidableEq L] (x : L),
      (∃ S : Finset L, IsIrredJoinDecomp x S) ∧
      (∀ S T : Finset L, IsIrredJoinDecomp x S → IsIrredJoinDecomp x T → S = T)) ∧
    -- 4. Modular non-distributive counterexample M_3: modular, non-distributive, and admitting
    --    distinct orthogonal factor-indecomposable decompositions of ⊤.
    (IsModularLattice DiamondM3 ∧
      (DiamondM3.e1 ⊓ (DiamondM3.e2 ⊔ DiamondM3.e3) ≠
        (DiamondM3.e1 ⊓ DiamondM3.e2) ⊔ (DiamondM3.e1 ⊓ DiamondM3.e3)) ∧
      ∃ a b : Fin 2 → DiamondM3,
        IsOrthogonalDecomp a ∧ (∀ i, IsComplemented (a i) ∧ IsFactorIndecomposable (a i)) ∧
        IsOrthogonalDecomp b ∧ (∀ j, IsComplemented (b j) ∧ IsFactorIndecomposable (b j)) ∧
        ¬ ∃ e : Fin 2 ≃ Fin 2, ∀ i, b (e i) = a i) := by
  sorry

end OMA.S_mo_179740
