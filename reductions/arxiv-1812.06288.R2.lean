import OMAStatements.S_arxiv_1812_06288

/-!
# Five point deletions in the Chen–Chvátal problem

Credit: @Deldor14. Source: V. Chvátal, arXiv:1812.06288, Conjecture 1.
The counting argument uses Sperner's theorem (Mathlib, IsAntichain.sperner).
This reduction uses incidence and point deletion, independently of @artnoage's
integral-distance reduction in PR #184171.

If a point has no complementary singleton line, deleting it cannot produce a
universal line from a proper line. In a smallest counterexample every such
deletion must preserve the lines bijectively. There are at least five such
points: after removing the co-singleton columns, their point signatures
form an antichain on strictly fewer columns than points.
-/
namespace OMA.R_arxiv_1812_06288_R2
open Set OMA.S_arxiv_1812_06288

private theorem left_mem {V : Type} [MetricSpace V] (x y : V) : x ∈ line x y := by
  exact Or.inl (by simp)

private theorem separate {V : Type} [MetricSpace V]
    (proper : ∀ x y : V, x ≠ y → line x y ≠ univ) (x y : V) (ne : x ≠ y) :
    ∃ L ∈ lines V, x ∈ L ∧ y ∉ L := by
  obtain ⟨z,hz⟩ := (ne_univ_iff_exists_notMem _).mp (proper x y ne)
  have nx : x ≠ z := by rintro rfl; exact hz (left_mem x y)
  refine ⟨line x z,⟨x,z,nx,rfl⟩,left_mem _ _,?_⟩
  intro h
  apply hz
  rcases h with h|h|h
  · exact Or.inl (by simpa only [dist_comm y x,dist_comm y z,dist_comm z x,add_comm] using h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (by simpa only [dist_comm z y] using h))

private theorem deletion_proper {V : Type} [MetricSpace V]
    (proper : ∀ x y : V, x ≠ y → line x y ≠ univ)
    (p : V) (good : ({p} : Set V)ᶜ ∉ lines V)
    (x y : {u : V // u ≠ p}) (ne : x ≠ y) : line x y ≠ univ := by
  intro u
  have n : x.val ≠ y.val := fun h => ne (Subtype.ext h)
  have all : ∀ a : V, a ≠ p → a ∈ line x.val y.val := by
    intro a ha
    have h : (⟨a,ha⟩ : {u : V // u ≠ p}) ∈ line x y := u.symm ▸ mem_univ _
    exact h
  have out : p ∉ line x.val y.val := by
    intro h
    apply proper _ _ n
    exact eq_univ_of_forall (fun a => (eq_or_ne a p).elim (fun e => e.symm ▸ h) (all a))
  apply good
  refine ⟨x.val,y.val,n,?_⟩
  ext a
  exact ⟨all a,fun h e => out (e ▸ h)⟩

/-- A separating family smaller than its ground set misses at least five co-singletons. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (F : Set (Set V)), 2 ≤ Fintype.card V →
    F.ncard < Fintype.card V →
    (∀ x y : V, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∉ L) →
    5 ≤ {p : V | ({p} : Set V)ᶜ ∉ F}.ncard

/-- Equality in the deletion count forces both survival and distinctness. -/
def H2 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V] (p : V),
    (lines V).ncard < Fintype.card V →
    Fintype.card V - 1 ≤ (lines {x : V // x ≠ p}).ncard →
    (lines V).ncard + 1 = Fintype.card V ∧
    BijOn (fun L : Set V => (Subtype.val : {x : V // x ≠ p} → V) ⁻¹' L)
      (lines V) (lines {x : V // x ≠ p})

/-- The remaining case. Each of at least five deletions preserves every line
as a generated line, without identifying any two of them. -/
def H3 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V],
    (lines V).ncard + 1 = Fintype.card V →
    5 ≤ {p : V | ({p} : Set V)ᶜ ∉ lines V}.ncard →
    (∀ p : V, ({p} : Set V)ᶜ ∉ lines V →
      BijOn (fun L : Set V => (Subtype.val : {x : V // x ≠ p} → V) ⁻¹' L)
        (lines V) (lines {x : V // x ≠ p})) →
    ∃ x y : V, x ≠ y ∧ line x y = univ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1812_06288.main := by
  classical
  intro count trace core
  suffices solve : ∀ n : ℕ, ∀ (V : Type) [MetricSpace V] [Fintype V],
      Fintype.card V = n → 2 ≤ n →
      n ≤ (lines V).ncard ∨ ∃ x y : V, x ≠ y ∧ line x y = univ from
    fun V _ _ h => solve _ V rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ card hn
    by_cases large : n ≤ (lines V).ncard
    · exact .inl large
    right
    by_contra no
    have proper : ∀ x y : V, x ≠ y → line x y ≠ univ :=
      fun x y ne h => no ⟨x,y,ne,h⟩
    have small : (lines V).ncard < Fintype.card V := by omega
    let P := {p : V | ({p} : Set V)ᶜ ∉ lines V}
    have five : 5 ≤ P.ncard := count V (lines V) (by omega) small (separate proper)
    have size : P.ncard ≤ Fintype.card V := by
      simpa only [Nat.card_eq_fintype_card] using P.ncard_le_card
    have stable (p : V) (hp : p ∈ P) : (lines V).ncard + 1 = Fintype.card V ∧
        BijOn (fun L : Set V => (Subtype.val : {x : V // x ≠ p} → V) ⁻¹' L)
          (lines V) (lines {x : V // x ≠ p}) := by
      have c : Fintype.card {x : V // x ≠ p} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl (fun x : V => x = p)]
        simp
      have q := ih (Fintype.card V - 1) (by omega) {x : V // x ≠ p} c (by omega)
      exact trace V p small (q.resolve_right fun ⟨x,y,ne,h⟩ => deletion_proper proper p hp x y ne h)
    obtain ⟨p,hp⟩ := (ncard_pos (s := P)).mp (by omega)
    exact no (core V (stable p hp).1 five fun q hq => (stable q hq).2)

end OMA.R_arxiv_1812_06288_R2
