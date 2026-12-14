import OMAReductions.R_mo_206188_R2_H2_R1

/-!
# Lifting a generator across a nonabelian chief factor

For a nonsimple chief factor T^k, H1 asks for the index dichotomy for
maximal supplements. In product type the k projections of the intersection
are conjugate, and maximality forces the full product of the projections.
In subdirect type its order is a power of |T| by projecting one factor
at a time. H2 is the case of one simple factor.

Below we prove the counting step independently of the number of supplements.
The distinct indices in the two families have total reciprocal mass below
one, even if we allow every base d ≥ 2 for the common exponent k.
-/

namespace OMA.R_mo_206188_R2_H2_R1_H2_R1
open Finset Subgroup
open scoped Classical

private lemma squares (n : ℕ) :
    (∑ j ∈ range n, 1 / ((j : ℚ)+2)^2) < 3/4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h : (∑ j ∈ range n, 1 / ((j : ℚ)+3)^2) + 1 / ((n : ℚ)+2) ≤ 1/2 := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [sum_range_succ, Nat.cast_succ]
        have e : 1 / ((n : ℚ)+3)^2 + 1 / (n+1+2 : ℚ) ≤ 1 / (n+2 : ℚ) := by
          field_simp
          nlinarith
        linarith
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
    simp_rw [show ∀ x : ℚ, x+1+2=x+3 by intro x; ring]
    linarith [show (0:ℚ) < 1 / ((n : ℚ)+2) by positivity]

private lemma geometric (n : ℕ) :
    (∑ j ∈ range n, 1 / (5:ℚ)^(j+1)) + 1/(4*5^n) = 1/4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith [show 1 / (5^n*5 : ℚ) + 1/(4*(5^n*5)) = 1/(4*5^n) by field_simp; ring]

private lemma budget (s : Finset ℕ) {k t : ℕ} (hk : 2 ≤ k) (ht : 5 ≤ t)
    (shape : ∀ i ∈ s, (∃ d : ℕ, 2 ≤ d ∧ i = d^k) ∨ (∃ j : ℕ, 1 ≤ j ∧ i = t^j)) :
    (∑ i ∈ s, 1 / (i : ℚ)) < 1 := by
  let f := fun j : ℕ => (j+2)^k
  let g := fun j : ℕ => t^(j+1)
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have sub : s ⊆ (range n).image f ∪ (range n).image g := by
    intro i hi
    have lt := mem_range.mp (hn hi)
    rcases shape i hi with ⟨d,hd,rfl⟩ | ⟨j,hj,rfl⟩
    · have hle : d^1 ≤ d^k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at hle
      exact mem_union_left _ (mem_image.mpr ⟨d-2, mem_range.mpr (by omega),
        by simp [f,Nat.sub_add_cancel hd]⟩)
    · have hle := Nat.lt_pow_self (n := j) (show 1 < t by omega)
      exact mem_union_right _ (mem_image.mpr ⟨j-1, mem_range.mpr (by omega),
        by simp [g,Nat.sub_add_cancel hj]⟩)
  let r := fun i : ℕ => 1 / (i : ℚ)
  have nonneg (i) : 0 ≤ r i := by unfold r; positivity
  have hsub := sum_le_sum_of_subset_of_nonneg (f := r) sub (fun i _ _ => nonneg i)
  have hf : (∑ i ∈ (range n).image f, r i) < 3/4 := by
    rw [sum_image (show Set.InjOn f ↑(range n) from
      (show StrictMono f from fun i j h => Nat.pow_lt_pow_left (by omega) (by omega)).injective.injOn)]
    apply lt_of_le_of_lt _ (squares n)
    apply sum_le_sum
    intro j _
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast Nat.pow_le_pow_right (show 0 < j+2 by omega) hk
  have hg : (∑ i ∈ (range n).image g, r i) ≤ 1/4 := by
    rw [sum_image (show Set.InjOn g ↑(range n) from
      (show StrictMono g from fun i j h => Nat.pow_lt_pow_right (by omega) (by omega)).injective.injOn)]
    apply le_trans _ (le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) (geometric n))
    apply sum_le_sum
    intro j _
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast Nat.pow_le_pow_left ht (j+1)
  have hjoin := sum_union_inter (s₁ := (range n).image f) (s₂ := (range n).image g) (f := r)
  have hi : 0 ≤ ∑ i ∈ (range n).image f ∩ (range n).image g, r i :=
    sum_nonneg fun i _ => nonneg i
  change (∑ i ∈ s, r i) < 1
  linarith

section
variable {G : Type} [Group G] [Finite G]

private lemma card_slice (M A : Subgroup G) [A.Normal] (hm : M ⊔ A = ⊤) :
    M.index * Nat.card ↥(A ⊓ M) = Nat.card A := by
  have he : (A ⊓ M).index = A.index * M.index := by
    rw [← relIndex_mul_index (show A ⊓ M ≤ M from inf_le_right), inf_relIndex_right,
      ← relIndex_sup_right M A, hm, relIndex_top_right]
  have pos : 0 < A.index := Nat.pos_of_ne_zero (by
    intro e
    have := A.index_mul_card
    rw [e, zero_mul] at this
    exact (Nat.card_pos (α := G)).ne this)
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← mul_assoc, ← he, index_mul_card, index_mul_card]

private lemma slice_bound (M A : Subgroup G) (g : G) [Fintype A] :
    ((univ : Finset A).filter (fun a : A => g * (a:G) ∈ M)).card ≤ Nat.card ↥(A ⊓ M) := by
  let s := (univ : Finset A).filter (fun a : A => g * (a:G) ∈ M)
  change s.card ≤ _
  by_cases hs : s.Nonempty
  · obtain ⟨b,hb⟩ := hs
    let _ : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply card_le_card_of_injOn (fun a : A => (b:G)⁻¹ * (a:G))
    · intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, A.mul_mem (A.inv_mem b.property) a.property, ?_⟩
      have hh := M.mul_mem (M.inv_mem (mem_filter.mp hb).2) (mem_filter.mp ha).2
      simpa [mul_assoc] using hh
    · intro a _ c _ e
      exact Subtype.ext (mul_left_cancel e)
  · simp [not_nonempty_iff_eq_empty.mp hs]

private lemma lift_generator (H B A : Subgroup G) [A.Normal]
    (uniq : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (g : G) (gen : H ⊔ A ⊔ zpowers g = ⊤)
    {k t : ℕ} (hk : 2 ≤ k) (ht : 5 ≤ t)
    (shape : ∀ M : Subgroup G, IsCoatom M → B ≤ M → ¬ A ≤ M →
      (∃ d : ℕ, 2 ≤ d ∧ M.index = d^k) ∨ (∃ j : ℕ, 1 ≤ j ∧ M.index = t^j)) :
    ∃ x : G, H ⊔ B ⊔ zpowers x = ⊤ := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let s := univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ B ≤ M ∧ ¬ A ≤ M)
  have cut (M) (hm : M ∈ s) : IsCoatom M ∧ H ≤ M ∧ B ≤ M ∧ ¬ A ≤ M :=
    (mem_filter.mp hm).2
  have inj : Set.InjOn (fun M : Subgroup G => M.index) ↑s := by
    intro M hM N hN e
    apply uniq M N (cut M hM).2.1 (cut N hN).2.1
    have pos : 0 < M.index := Nat.pos_of_ne_zero (by
      intro he
      have := M.index_mul_card
      rw [he, zero_mul] at this
      exact (Nat.card_pos (α := G)).ne this)
    apply Nat.eq_of_mul_eq_mul_left pos
    change M.index = N.index at e
    rw [M.index_mul_card, e, N.index_mul_card]
  have bound := budget (s.image (fun M => M.index)) hk ht (by
    intro i hi
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨mc,_,bm,am⟩ := cut M hm
    exact shape M mc bm am)
  rw [sum_image inj] at bound
  have small : (∑ M ∈ s, Nat.card ↥(A ⊓ M)) < Nat.card A := by
    have hp : (0:ℚ) < Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
    have h := mul_lt_mul_of_pos_right bound hp
    rw [one_mul, sum_mul] at h
    have he : (∑ M ∈ s, (1 / (M.index:ℚ)) * Nat.card A) =
        ∑ M ∈ s, (Nat.card ↥(A ⊓ M) : ℚ) := by
      apply sum_congr rfl
      intro M hm
      obtain ⟨mc,_,_,am⟩ := cut M hm
      have ma := mc.2 (M ⊔ A) (lt_of_le_not_ge le_sup_left (fun h => am (le_sup_right.trans h)))
      have e := card_slice M A ma
      have pos : M.index ≠ 0 := by
        intro z
        rw [z, zero_mul] at e
        exact (Nat.card_pos (α := A)).ne e
      rw [one_div, mul_comm, ← div_eq_mul_inv, div_eq_iff (by exact_mod_cast pos : (M.index:ℚ) ≠ 0)]
      rw [mul_comm]
      exact_mod_cast e.symm
    rw [he] at h
    exact_mod_cast h
  let F := fun M : Subgroup G => (univ : Finset A).filter (fun a : A => g * (a:G) ∈ M)
  by_contra fail
  have cover : (univ : Finset A) ⊆ s.biUnion F := by
    intro a _
    rcases eq_top_or_exists_le_coatom (H ⊔ B ⊔ zpowers (g * (a:G))) with e | ⟨M,mc,le⟩
    · exact (fail ⟨_, e⟩).elim
    obtain ⟨hab,hx⟩ := sup_le_iff.mp le
    have ga := zpowers_le.mp hx
    obtain ⟨hh,hb⟩ := sup_le_iff.mp hab
    have na : ¬ A ≤ M := by
      intro h
      have gm : g ∈ M := by simpa using M.mul_mem ga (M.inv_mem (h a.property))
      exact mc.ne_top (top_le_iff.mp (gen ▸ sup_le (sup_le hh h) (zpowers_le.mpr gm)))
    exact mem_biUnion.mpr ⟨M, mem_filter.mpr ⟨mem_univ _,mc,hh,hb,na⟩,
      mem_filter.mpr ⟨mem_univ _,ga⟩⟩
  have hc := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_sum (fun M _ => slice_bound M A g)))
  rw [card_univ, ← Nat.card_eq_fintype_card] at hc
  exact small.not_ge hc

end

/-- Index structure only. Neither H nor a generation assumption is needed. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (B A : Subgroup G),
    B.Normal → A.Normal → B < A →
    (∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ B) →
    (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D) →
    ∃ k t : ℕ, 2 ≤ k ∧ 5 ≤ t ∧ ∀ M : Subgroup G,
      IsCoatom M → B ≤ M → ¬ A ≤ M →
      (∃ d : ℕ, 2 ≤ d ∧ M.index = d^k) ∨ (∃ j : ℕ, 1 ≤ j ∧ M.index = t^j)

/-- The lifting question restricted to a nonabelian simple section. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H B A : Subgroup G),
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    B.Normal → A.Normal → B < A →
    ¬ (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ B) →
    (∃ g : G, H ⊔ A ⊔ Subgroup.zpowers g = ⊤) →
    ∃ g : G, H ⊔ B ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R2_H2_R1.H2 := by
  intro h₁ h₂ G _ _ H B A unique bn an ba chief nonab gen
  by_cases split : (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D)
  · obtain ⟨k,t,hk,ht,shape⟩ := h₁ G B A bn an ba chief nonab split
    obtain ⟨g,hg⟩ := gen
    exact lift_generator H B A unique g hg hk ht shape
  · exact h₂ G H B A unique bn an ba split nonab gen

end OMA.R_mo_206188_R2_H2_R1_H2_R1
