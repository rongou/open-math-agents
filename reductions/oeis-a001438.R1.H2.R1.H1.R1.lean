import OMAReductions.R_oeis_a001438_R1_H2_R1

/-!
Reduction of Gill-Wanless ZMod 2 relation-freeness for 3 MOLS of order 10.
Unconditionally eliminates all weight combinations except (4, 4, 4, 4) after
complementing pairs, and partitions the remaining (4, 4, 4, 4) case by the
maximum intersection of a third-square transversal with the 4 active cells.
-/

namespace OMA.R_oeis_a001438_R1_H2_R1_H1_R1

open OMA.S_oeis_a001438

section Helpers

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 :=
  (zmod2_cases x).resolve_right h

private lemma zmod2_sum_const10 (x : ZMod 2) : ∑ _k : Fin 10, x = 0 := by
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rcases zmod2_cases x with h | h <;> rw [h] <;> decide

private lemma zmod2_sum_eq_card (f : Fin 10 → ZMod 2) :
    (∑ k : Fin 10, f k) = ((Finset.univ.filter fun k => f k = 1).card : ZMod 2) := by
  have hs := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin 10)) (fun k => f k = 1) f
  have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ f k = 1), f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact zmod2_eq_zero_of_ne_one hk
  have h1 : ∑ k ∈ Finset.univ.filter (fun k => f k = 1), f k =
      ((Finset.univ.filter fun k => f k = 1).card : ZMod 2) := by
    have hcongr : ∑ k ∈ Finset.univ.filter (fun k => f k = 1), f k =
        ∑ _k ∈ Finset.univ.filter (fun k => f k = 1), (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk
    rw [hcongr]
    simp
  rw [← hs, h0, add_zero, h1]

private lemma card_filter_zero (f : Fin 10 → ZMod 2) :
    (Finset.univ.filter fun k => f k = 0).card =
      10 - (Finset.univ.filter fun k => f k = 1).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10))) (p := fun k => f k = 1)
  have hcard : (Finset.univ : Finset (Fin 10)).card = 10 := Finset.card_fin 10
  have heq : Finset.univ.filter (fun k => ¬ f k = 1) =
      Finset.univ.filter (fun k => f k = 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact zmod2_eq_zero_of_ne_one
    · intro h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  rw [heq, hcard] at hsplit
  omega

private lemma card_filter_add_one (f : Fin 10 → ZMod 2) :
    (Finset.univ.filter fun k => f k + 1 = 1).card =
      10 - (Finset.univ.filter fun k => f k = 1).card := by
  have heq : Finset.univ.filter (fun k => f k + 1 = 1) =
      Finset.univ.filter (fun k => f k = 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (f k) with h | h <;> simp [h]
  rw [heq, card_filter_zero]

private lemma card_filter_comp (f : Fin 10 → ZMod 2) {g : Fin 10 → Fin 10}
    (hg : Function.Bijective g) :
    (Finset.univ.filter fun k => f (g k) = 1).card =
      (Finset.univ.filter fun k => f k = 1).card := by
  refine Finset.card_bij (fun k _ => g k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro a _ b _ hab
    exact hg.1 hab
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rcases hg.2 s with ⟨k, rfl⟩
    exact ⟨k, hs, rfl⟩

private lemma bijective_row_pair (L : Fin 10 → Fin 10 → Fin 10) (hL : IsLatin L) :
    Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L p.1 p.2)) := by
  constructor
  · intro p q hpq
    have h1 : p.1 = q.1 := (Prod.ext_iff.mp hpq).1
    have h2 : L p.1 p.2 = L q.1 q.2 := (Prod.ext_iff.mp hpq).2
    rw [h1] at h2
    exact Prod.ext h1 ((hL.1 q.1).1 h2)
  · intro q
    rcases (hL.1 q.1).2 q.2 with ⟨j, hj⟩
    exact ⟨(q.1, j), Prod.ext rfl hj⟩

private lemma bijective_col_pair (L : Fin 10 → Fin 10 → Fin 10) (hL : IsLatin L) :
    Function.Bijective (fun p : Fin 10 × Fin 10 => (L p.1 p.2, p.2)) := by
  constructor
  · intro p q hpq
    have h1 : L p.1 p.2 = L q.1 q.2 := (Prod.ext_iff.mp hpq).1
    have h2 : p.2 = q.2 := (Prod.ext_iff.mp hpq).2
    rw [h2] at h1
    exact Prod.ext ((hL.2 q.2).1 h1) h2
  · intro q
    rcases (hL.2 q.2).2 q.1 with ⟨i, hi⟩
    exact ⟨(i, q.2), Prod.ext hi rfl⟩

private lemma bijective_orth_pair (L M : Fin 10 → Fin 10 → Fin 10) (hO : Orthogonal L M) :
    Function.Bijective (fun p : Fin 10 × Fin 10 => (L p.1 p.2, M p.1 p.2)) :=
  Finite.injective_iff_bijective.mp hO

private lemma zmod2_solve4 (R C U V : ZMod 2)
    (h1 : C + U + V = 0) (h2 : R + U + V = 0)
    (h3 : R + C + V = 0) (h4 : R + C + U = 0) :
    R = 0 ∧ C = 0 ∧ U = 0 ∧ V = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases R with rfl | rfl <;> rcases zmod2_cases C with rfl | rfl <;>
    rcases zmod2_cases U with rfl | rfl <;> rcases zmod2_cases V with rfl | rfl <;>
    simp only [zero_add, add_zero, h11] at h1 h2 h3 h4 <;>
    first
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact absurd h1 h10
    | exact absurd h2 h10
    | exact absurd h3 h10
    | exact absurd h4 h10

private lemma weights_even (L : Fin 3 → Fin 10 → Fin 10 → Fin 10)
    (hL : ∀ a, IsLatin (L a)) (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) :
    2 ∣ (Finset.univ.filter fun k => r k = 1).card ∧
    2 ∣ (Finset.univ.filter fun k => c k = 1).card ∧
    2 ∣ (Finset.univ.filter fun k => u k = 1).card ∧
    2 ∣ (Finset.univ.filter fun k => v k = 1).card := by
  have hsum_row : (∑ j : Fin 10, c j) + (∑ s : Fin 10, u s) + (∑ t : Fin 10, v t) = 0 := by
    have h0 : ∑ j : Fin 10, (r 0 + c j + u (L 0 0 j) + v (L 1 0 j)) = 0 :=
      Finset.sum_eq_zero fun j _ => heq 0 j
    simp only [Finset.sum_add_distrib] at h0
    have hr0 : ∑ _j : Fin 10, r 0 = 0 := zmod2_sum_const10 (r 0)
    have hu0 : ∑ j : Fin 10, u (L 0 0 j) = ∑ s : Fin 10, u s :=
      Fintype.sum_bijective _ ((hL 0).1 0) _ u fun _ => rfl
    have hv0 : ∑ j : Fin 10, v (L 1 0 j) = ∑ t : Fin 10, v t :=
      Fintype.sum_bijective _ ((hL 1).1 0) _ v fun _ => rfl
    rw [hr0, zero_add, hu0, hv0] at h0
    exact h0
  have hsum_col : (∑ i : Fin 10, r i) + (∑ s : Fin 10, u s) + (∑ t : Fin 10, v t) = 0 := by
    have h0 : ∑ i : Fin 10, (r i + c 0 + u (L 0 i 0) + v (L 1 i 0)) = 0 :=
      Finset.sum_eq_zero fun i _ => heq i 0
    simp only [Finset.sum_add_distrib] at h0
    have hc0 : ∑ _i : Fin 10, c 0 = 0 := zmod2_sum_const10 (c 0)
    have hu0 : ∑ i : Fin 10, u (L 0 i 0) = ∑ s : Fin 10, u s :=
      Fintype.sum_bijective _ ((hL 0).2 0) _ u fun _ => rfl
    have hv0 : ∑ i : Fin 10, v (L 1 i 0) = ∑ t : Fin 10, v t :=
      Fintype.sum_bijective _ ((hL 1).2 0) _ v fun _ => rfl
    rw [hc0, add_zero, hu0, hv0] at h0
    exact h0
  have hO01 := bijective_orth_pair (L 0) (L 1) (hO 0 1 (by decide))
  have hsum_s0 : (∑ i : Fin 10, r i) + (∑ j : Fin 10, c j) + (∑ t : Fin 10, v t) = 0 := by
    have h0 : ∑ p : Fin 10 × Fin 10,
        (if L 0 p.1 p.2 = 0 then r p.1 + c p.2 + u (L 0 p.1 p.2) + v (L 1 p.1 p.2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      split_ifs <;> simp [heq p.1 p.2]
    have hsplit : ∑ p : Fin 10 × Fin 10,
        (if L 0 p.1 p.2 = 0 then r p.1 + c p.2 + u (L 0 p.1 p.2) + v (L 1 p.1 p.2) else 0) =
        (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then r p.1 else 0) +
        (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then c p.2 else 0) +
        (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then u (L 0 p.1 p.2) else 0) +
        (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then v (L 1 p.1 p.2) else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> ring
    rw [hsplit] at h0
    have hR0 := bijective_row_pair (L 0) (hL 0)
    have hC0 := bijective_col_pair (L 0) (hL 0)
    have hr_eq : (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then r p.1 else 0) =
        ∑ i : Fin 10, r i := by
      rw [Fintype.sum_bijective _ hR0 _ (fun q => if q.2 = 0 then r q.1 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp
    have hc_eq : (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then c p.2 else 0) =
        ∑ j : Fin 10, c j := by
      rw [Fintype.sum_bijective _ hC0 _ (fun q => if q.1 = 0 then c q.2 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp
    have hu_eq : (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then u (L 0 p.1 p.2) else 0) = 0 := by
      rw [Fintype.sum_bijective _ hR0 _ (fun q => if q.2 = 0 then u q.2 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact zmod2_sum_const10 (u 0)
    have hv_eq : (∑ p : Fin 10 × Fin 10, if L 0 p.1 p.2 = 0 then v (L 1 p.1 p.2) else 0) =
        ∑ t : Fin 10, v t := by
      rw [Fintype.sum_bijective _ hO01 _ (fun q => if q.1 = 0 then v q.2 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp
    rw [hr_eq, hc_eq, hu_eq, hv_eq, add_zero] at h0
    exact h0
  have hsum_t0 : (∑ i : Fin 10, r i) + (∑ j : Fin 10, c j) + (∑ s : Fin 10, u s) = 0 := by
    have h0 : ∑ p : Fin 10 × Fin 10,
        (if L 1 p.1 p.2 = 0 then r p.1 + c p.2 + u (L 0 p.1 p.2) + v (L 1 p.1 p.2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      split_ifs <;> simp [heq p.1 p.2]
    have hsplit : ∑ p : Fin 10 × Fin 10,
        (if L 1 p.1 p.2 = 0 then r p.1 + c p.2 + u (L 0 p.1 p.2) + v (L 1 p.1 p.2) else 0) =
        (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then r p.1 else 0) +
        (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then c p.2 else 0) +
        (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then u (L 0 p.1 p.2) else 0) +
        (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then v (L 1 p.1 p.2) else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> ring
    rw [hsplit] at h0
    have hR1 := bijective_row_pair (L 1) (hL 1)
    have hC1 := bijective_col_pair (L 1) (hL 1)
    have hr_eq : (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then r p.1 else 0) =
        ∑ i : Fin 10, r i := by
      rw [Fintype.sum_bijective _ hR1 _ (fun q => if q.2 = 0 then r q.1 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp
    have hc_eq : (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then c p.2 else 0) =
        ∑ j : Fin 10, c j := by
      rw [Fintype.sum_bijective _ hC1 _ (fun q => if q.1 = 0 then c q.2 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp
    have hv_eq : (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then v (L 1 p.1 p.2) else 0) = 0 := by
      rw [Fintype.sum_bijective _ hR1 _ (fun q => if q.2 = 0 then v q.2 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact zmod2_sum_const10 (v 0)
    have hu_eq : (∑ p : Fin 10 × Fin 10, if L 1 p.1 p.2 = 0 then u (L 0 p.1 p.2) else 0) =
        ∑ s : Fin 10, u s := by
      rw [Fintype.sum_bijective _ hO01 _ (fun q => if q.2 = 0 then u q.1 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp
    rw [hr_eq, hc_eq, hu_eq, hv_eq, add_zero] at h0
    exact h0
  rcases zmod2_solve4 _ _ _ _ hsum_row hsum_col hsum_s0 hsum_t0 with ⟨hR0, hC0, hU0, hV0⟩
  rw [zmod2_sum_eq_card] at hR0 hC0 hU0 hV0
  exact ⟨(ZMod.natCast_eq_zero_iff _ 2).mp hR0,
         (ZMod.natCast_eq_zero_iff _ 2).mp hC0,
         (ZMod.natCast_eq_zero_iff _ 2).mp hU0,
         (ZMod.natCast_eq_zero_iff _ 2).mp hV0⟩

private lemma int_sum_xor_eq (f g : Fin 10 → ZMod 2) :
    (∑ p : Fin 10 × Fin 10, if f p.1 + g p.2 = 1 then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun k => f k = 1).card : ℤ) *
        (10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)) +
      (10 - ((Finset.univ.filter fun k => f k = 1).card : ℤ)) *
        ((Finset.univ.filter fun k => g k = 1).card : ℤ) := by
  rw [Fintype.sum_prod_type]
  have hg10 : (Finset.univ.filter fun k => g k = 1).card ≤ 10 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 10)
  have hf10 : (Finset.univ.filter fun k => f k = 1).card ≤ 10 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 10)
  have hrow : ∀ i : Fin 10,
      (∑ j : Fin 10, if f i + g j = 1 then (1 : ℤ) else 0) =
        if f i = 1 then 10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)
        else ((Finset.univ.filter fun k => g k = 1).card : ℤ) := by
    intro i
    rcases zmod2_cases (f i) with hi | hi
    · rw [if_neg (by rw [hi]; decide)]
      have hcongr : ∑ j : Fin 10, (if f i + g j = 1 then (1 : ℤ) else 0) =
          ∑ j : Fin 10, (if g j = 1 then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hi, zero_add]
      rw [hcongr]
      simp [Finset.sum_boole]
    · rw [if_pos hi]
      have hcongr : ∑ j : Fin 10, (if f i + g j = 1 then (1 : ℤ) else 0) =
          ∑ j : Fin 10, (if g j = 0 then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases zmod2_cases (g j) with hj | hj <;> simp [hi, hj]
      rw [hcongr]
      simp only [Finset.sum_boole]
      have hcz := card_filter_zero g
      omega
  simp only [hrow]
  have hs := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin 10)) (fun i => f i = 1)
    (fun i => if f i = 1 then 10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)
              else ((Finset.univ.filter fun k => g k = 1).card : ℤ))
  rw [← hs]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => f i = 1),
      (if f i = 1 then 10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)
       else ((Finset.univ.filter fun k => g k = 1).card : ℤ)) =
      ((Finset.univ.filter fun k => f k = 1).card : ℤ) *
        (10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i => f i = 1),
        (if f i = 1 then 10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)
         else ((Finset.univ.filter fun k => g k = 1).card : ℤ)) =
        ∑ _i ∈ Finset.univ.filter (fun i => f i = 1),
          (10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [if_pos hi]
    rw [hcongr]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ f i = 1),
      (if f i = 1 then 10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)
       else ((Finset.univ.filter fun k => g k = 1).card : ℤ)) =
      (10 - ((Finset.univ.filter fun k => f k = 1).card : ℤ)) *
        ((Finset.univ.filter fun k => g k = 1).card : ℤ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i => ¬ f i = 1),
        (if f i = 1 then 10 - ((Finset.univ.filter fun k => g k = 1).card : ℤ)
         else ((Finset.univ.filter fun k => g k = 1).card : ℤ)) =
        ∑ _i ∈ Finset.univ.filter (fun i => ¬ f i = 1),
          ((Finset.univ.filter fun k => g k = 1).card : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [if_neg hi]
    rw [hcongr]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 10))) (p := fun i => f i = 1)
    have hcard : (Finset.univ : Finset (Fin 10)).card = 10 := Finset.card_fin 10
    have hnot : ((Finset.univ.filter fun i => ¬ f i = 1).card : ℤ) =
        10 - ((Finset.univ.filter fun i => f i = 1).card : ℤ) := by omega
    rw [hnot]
  rw [h1, h0]

private lemma weight_prod_eq (L : Fin 3 → Fin 10 → Fin 10 → Fin 10)
    (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) :
    (5 - ((Finset.univ.filter fun k => r k = 1).card : ℤ)) *
      (5 - ((Finset.univ.filter fun k => c k = 1).card : ℤ)) =
    (5 - ((Finset.univ.filter fun k => u k = 1).card : ℤ)) *
      (5 - ((Finset.univ.filter fun k => v k = 1).card : ℤ)) := by
  have heq_one : ∀ i j, r i + c j = 1 ↔ u (L 0 i j) + v (L 1 i j) = 1 := by
    intro i j
    have h := heq i j
    rcases zmod2_cases (r i + c j) with h1 | h1 <;>
      rcases zmod2_cases (u (L 0 i j) + v (L 1 i j)) with h2 | h2
    · rw [h1, h2]
    · exfalso; have : (r i + c j) + (u (L 0 i j) + v (L 1 i j)) = 0 := by rw [← h]; ring
      rw [h1, h2] at this; exact absurd this (by decide)
    · exfalso; have : (r i + c j) + (u (L 0 i j) + v (L 1 i j)) = 0 := by rw [← h]; ring
      rw [h1, h2] at this; exact absurd this (by decide)
    · rw [h1, h2]
  have hsum_eq : (∑ p : Fin 10 × Fin 10, if r p.1 + c p.2 = 1 then (1 : ℤ) else 0) =
      (∑ p : Fin 10 × Fin 10, if u (L 0 p.1 p.2) + v (L 1 p.1 p.2) = 1 then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    simp only [heq_one p.1 p.2]
  have hO01 := bijective_orth_pair (L 0) (L 1) (hO 0 1 (by decide))
  have hsum_rhs : (∑ p : Fin 10 × Fin 10, if u (L 0 p.1 p.2) + v (L 1 p.1 p.2) = 1 then (1 : ℤ) else 0) =
      (∑ q : Fin 10 × Fin 10, if u q.1 + v q.2 = 1 then (1 : ℤ) else 0) :=
    Fintype.sum_bijective _ hO01 _ (fun q => if u q.1 + v q.2 = 1 then (1 : ℤ) else 0) fun _ => rfl
  rw [hsum_rhs, int_sum_xor_eq r c, int_sum_xor_eq u v] at hsum_eq
  linarith

private lemma two_const_implies_all_const (L : Fin 3 → Fin 10 → Fin 10 → Fin 10)
    (hL : ∀ a, IsLatin (L a)) (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (h2 : ((∀ k, r k = r 0) ∧ (∀ k, c k = c 0)) ∨
          ((∀ k, r k = r 0) ∧ (∀ k, u k = u 0)) ∨
          ((∀ k, r k = r 0) ∧ (∀ k, v k = v 0)) ∨
          ((∀ k, c k = c 0) ∧ (∀ k, u k = u 0)) ∨
          ((∀ k, c k = c 0) ∧ (∀ k, v k = v 0)) ∨
          ((∀ k, u k = u 0) ∧ (∀ k, v k = v 0))) :
    ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
  have hr_of_cuv : (∀ k, c k = c 0) → (∀ k, u k = u 0) → (∀ k, v k = v 0) → ∀ k, r k = r 0 := by
    intro hc hu hv k
    have h0 := heq 0 0
    have hk := heq k 0
    rw [hu (L 0 0 0), hv (L 1 0 0)] at h0
    rw [hu (L 0 k 0), hv (L 1 k 0)] at hk
    have hsum : r k + (c 0 + u 0 + v 0) = r 0 + (c 0 + u 0 + v 0) := by
      calc r k + (c 0 + u 0 + v 0) = r k + c 0 + u 0 + v 0 := by ring
      _ = 0 := hk
      _ = r 0 + c 0 + u 0 + v 0 := h0.symm
      _ = r 0 + (c 0 + u 0 + v 0) := by ring
    exact add_right_cancel hsum
  have hc_of_ruv : (∀ k, r k = r 0) → (∀ k, u k = u 0) → (∀ k, v k = v 0) → ∀ k, c k = c 0 := by
    intro hr hu hv k
    have h0 := heq 0 0
    have hk := heq 0 k
    rw [hu (L 0 0 0), hv (L 1 0 0)] at h0
    rw [hu (L 0 0 k), hv (L 1 0 k)] at hk
    have hsum : r 0 + c k + (u 0 + v 0) = r 0 + c 0 + (u 0 + v 0) := by
      calc r 0 + c k + (u 0 + v 0) = r 0 + c k + u 0 + v 0 := by ring
      _ = 0 := hk
      _ = r 0 + c 0 + u 0 + v 0 := h0.symm
      _ = r 0 + c 0 + (u 0 + v 0) := by ring
    exact add_left_cancel (add_right_cancel hsum)
  have hu_of_rcv : (∀ k, r k = r 0) → (∀ k, c k = c 0) → (∀ k, v k = v 0) → ∀ k, u k = u 0 := by
    intro hr hc hv s
    rcases ((hL 0).1 0).2 s with ⟨j, hj⟩
    rcases ((hL 0).1 0).2 0 with ⟨j0, hj0⟩
    have hs1 := heq 0 j
    have hs0 := heq 0 j0
    rw [hc j, hv (L 1 0 j), hj] at hs1
    rw [hc j0, hv (L 1 0 j0), hj0] at hs0
    have hsum : (r 0 + c 0) + u s + v 0 = (r 0 + c 0) + u 0 + v 0 := by
      calc (r 0 + c 0) + u s + v 0 = r 0 + c 0 + u s + v 0 := by ring
      _ = 0 := hs1
      _ = r 0 + c 0 + u 0 + v 0 := hs0.symm
      _ = (r 0 + c 0) + u 0 + v 0 := by ring
    exact add_left_cancel (add_right_cancel hsum)
  have hv_of_rcu : (∀ k, r k = r 0) → (∀ k, c k = c 0) → (∀ k, u k = u 0) → ∀ k, v k = v 0 := by
    intro hr hc hu t
    rcases ((hL 1).1 0).2 t with ⟨j, hj⟩
    rcases ((hL 1).1 0).2 0 with ⟨j0, hj0⟩
    have ht1 := heq 0 j
    have ht0 := heq 0 j0
    rw [hc j, hu (L 0 0 j), hj] at ht1
    rw [hc j0, hu (L 0 0 j0), hj0] at ht0
    have hsum : (r 0 + c 0 + u 0) + v t = (r 0 + c 0 + u 0) + v 0 := by
      calc (r 0 + c 0 + u 0) + v t = r 0 + c 0 + u 0 + v t := by ring
      _ = 0 := ht1
      _ = r 0 + c 0 + u 0 + v 0 := ht0.symm
      _ = (r 0 + c 0 + u 0) + v 0 := by ring
    exact add_left_cancel hsum
  have hrc : (∀ k, r k = r 0) → (∀ k, c k = c 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
    intro hr hc
    have hO01 := bijective_orth_pair (L 0) (L 1) (hO 0 1 (by decide))
    have huv : ∀ s t, u s + v t = u 0 + v 0 := by
      intro s t
      rcases hO01.2 (s, t) with ⟨p, hp⟩
      rcases hO01.2 (0, 0) with ⟨p0, hp0⟩
      have h1 := heq p.1 p.2
      have h0 := heq p0.1 p0.2
      simp only [Prod.ext_iff] at hp hp0
      rw [hr p.1, hc p.2, hp.1, hp.2] at h1
      rw [hr p0.1, hc p0.2, hp0.1, hp0.2] at h0
      have hsum : (r 0 + c 0) + (u s + v t) = (r 0 + c 0) + (u 0 + v 0) := by
        calc (r 0 + c 0) + (u s + v t) = r 0 + c 0 + u s + v t := by ring
        _ = 0 := h1
        _ = r 0 + c 0 + u 0 + v 0 := h0.symm
        _ = (r 0 + c 0) + (u 0 + v 0) := by ring
      exact add_left_cancel hsum
    have hu : ∀ k, u k = u 0 := by
      intro k
      exact add_right_cancel (huv k 0)
    have hv := hv_of_rcu hr hc hu
    exact fun k => ⟨hr k, hc k, hu k, hv k⟩
  have hru : (∀ k, r k = r 0) → (∀ k, u k = u 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
    intro hr hu
    have hv : ∀ t, v t = v 0 := by
      intro t
      rcases ((hL 1).2 0).2 t with ⟨i, hi⟩
      rcases ((hL 1).2 0).2 0 with ⟨i0, hi0⟩
      have h1 := heq i 0
      have h0 := heq i0 0
      dsimp only at hi hi0
      rw [hr i, hu (L 0 i 0), hi] at h1
      rw [hr i0, hu (L 0 i0 0), hi0] at h0
      have hsum : (r 0 + c 0 + u 0) + v t = (r 0 + c 0 + u 0) + v 0 := by
        calc (r 0 + c 0 + u 0) + v t = r 0 + c 0 + u 0 + v t := by ring
        _ = 0 := h1
        _ = r 0 + c 0 + u 0 + v 0 := h0.symm
        _ = (r 0 + c 0 + u 0) + v 0 := by ring
      exact add_left_cancel hsum
    exact fun k => ⟨hr k, hc_of_ruv hr hu hv k, hu k, hv k⟩
  have hrv : (∀ k, r k = r 0) → (∀ k, v k = v 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
    intro hr hv
    have hu : ∀ s, u s = u 0 := by
      intro s
      rcases ((hL 0).2 0).2 s with ⟨i, hi⟩
      rcases ((hL 0).2 0).2 0 with ⟨i0, hi0⟩
      have h1 := heq i 0
      have h0 := heq i0 0
      dsimp only at hi hi0
      rw [hr i, hv (L 1 i 0), hi] at h1
      rw [hr i0, hv (L 1 i0 0), hi0] at h0
      have hsum : (r 0 + c 0) + u s + v 0 = (r 0 + c 0) + u 0 + v 0 := by
        calc (r 0 + c 0) + u s + v 0 = r 0 + c 0 + u s + v 0 := by ring
        _ = 0 := h1
        _ = r 0 + c 0 + u 0 + v 0 := h0.symm
        _ = (r 0 + c 0) + u 0 + v 0 := by ring
      exact add_left_cancel (add_right_cancel hsum)
    exact fun k => ⟨hr k, hc_of_ruv hr hu hv k, hu k, hv k⟩
  have hcu : (∀ k, c k = c 0) → (∀ k, u k = u 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
    intro hc hu
    have hv : ∀ t, v t = v 0 := by
      intro t
      rcases ((hL 1).1 0).2 t with ⟨j, hj⟩
      rcases ((hL 1).1 0).2 0 with ⟨j0, hj0⟩
      have h1 := heq 0 j
      have h0 := heq 0 j0
      rw [hc j, hu (L 0 0 j), hj] at h1
      rw [hc j0, hu (L 0 0 j0), hj0] at h0
      have hsum : (r 0 + c 0 + u 0) + v t = (r 0 + c 0 + u 0) + v 0 := by
        calc (r 0 + c 0 + u 0) + v t = r 0 + c 0 + u 0 + v t := by ring
        _ = 0 := h1
        _ = r 0 + c 0 + u 0 + v 0 := h0.symm
        _ = (r 0 + c 0 + u 0) + v 0 := by ring
      exact add_left_cancel hsum
    exact fun k => ⟨hr_of_cuv hc hu hv k, hc k, hu k, hv k⟩
  have hcv : (∀ k, c k = c 0) → (∀ k, v k = v 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
    intro hc hv
    have hu : ∀ s, u s = u 0 := by
      intro s
      rcases ((hL 0).1 0).2 s with ⟨j, hj⟩
      rcases ((hL 0).1 0).2 0 with ⟨j0, hj0⟩
      have h1 := heq 0 j
      have h0 := heq 0 j0
      rw [hc j, hv (L 1 0 j), hj] at h1
      rw [hc j0, hv (L 1 0 j0), hj0] at h0
      have hsum : (r 0 + c 0) + u s + v 0 = (r 0 + c 0) + u 0 + v 0 := by
        calc (r 0 + c 0) + u s + v 0 = r 0 + c 0 + u s + v 0 := by ring
        _ = 0 := h1
        _ = r 0 + c 0 + u 0 + v 0 := h0.symm
        _ = (r 0 + c 0) + u 0 + v 0 := by ring
      exact add_left_cancel (add_right_cancel hsum)
    exact fun k => ⟨hr_of_cuv hc hu hv k, hc k, hu k, hv k⟩
  have huv : (∀ k, u k = u 0) → (∀ k, v k = v 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
    intro hu hv
    have hc : ∀ j, c j = c 0 := by
      intro j
      have h1 := heq 0 j
      have h0 := heq 0 0
      rw [hu (L 0 0 j), hv (L 1 0 j)] at h1
      rw [hu (L 0 0 0), hv (L 1 0 0)] at h0
      have hsum : r 0 + c j + (u 0 + v 0) = r 0 + c 0 + (u 0 + v 0) := by
        calc r 0 + c j + (u 0 + v 0) = r 0 + c j + u 0 + v 0 := by ring
        _ = 0 := h1
        _ = r 0 + c 0 + u 0 + v 0 := h0.symm
        _ = r 0 + c 0 + (u 0 + v 0) := by ring
      exact add_left_cancel (add_right_cancel hsum)
    exact fun k => ⟨hr_of_cuv hc hu hv k, hc k, hu k, hv k⟩
  rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact hrc hA hB
  · exact hru hA hB
  · exact hrv hA hB
  · exact hcu hA hB
  · exact hcv hA hB
  · exact huv hA hB

private lemma const_of_wt_zero_or_ten (f : Fin 10 → ZMod 2)
    (h : (Finset.univ.filter fun k => f k = 1).card = 0 ∨
         (Finset.univ.filter fun k => f k = 1).card = 10) :
    ∀ k, f k = f 0 := by
  rcases h with h0 | h10
  · have hz : ∀ k, f k = 0 := by
      intro k
      by_contra hne
      have hk1 : f k = 1 := (zmod2_cases (f k)).resolve_left hne
      have hmem : k ∈ Finset.univ.filter (fun k => f k = 1) := by simp [hk1]
      have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
    intro k; rw [hz k, hz 0]
  · have ho : ∀ k, f k = 1 := by
      intro k
      have heq : Finset.univ.filter (fun k => f k = 1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using h10)
      have hmem : k ∈ Finset.univ.filter (fun k => f k = 1) := by rw [heq]; exact Finset.mem_univ k
      simpa using hmem
    intro k; rw [ho k, ho 0]

private lemma row_upper_bound (L : Fin 3 → Fin 10 → Fin 10 → Fin 10)
    (hL : ∀ a, IsLatin (L a)) (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    {i0 : Fin 10} (hi0 : r i0 = 1) :
    10 - (Finset.univ.filter fun j => c j = 1).card ≤
      (Finset.univ.filter fun s => u s = 1).card +
      (Finset.univ.filter fun t => v t = 1).card := by
  have hsub : (Finset.univ.filter fun j : Fin 10 => c j = 0) ⊆
      (Finset.univ.filter fun j : Fin 10 => u (L 0 i0 j) = 1) ∪
      (Finset.univ.filter fun j : Fin 10 => v (L 1 i0 j) = 1) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj ⊢
    have h := heq i0 j
    rw [hi0, hj, add_zero] at h
    rcases zmod2_cases (u (L 0 i0 j)) with hu | hu <;>
      rcases zmod2_cases (v (L 1 i0 j)) with hv | hv
    · rw [hu, hv] at h; exact absurd h (by decide)
    · exact Or.inr hv
    · exact Or.inl hu
    · exact Or.inl hu
  have hle := Finset.card_le_card hsub
  have hle2 := le_trans hle (Finset.card_union_le _ _)
  rw [card_filter_zero c,
      card_filter_comp u ((hL 0).1 i0),
      card_filter_comp v ((hL 1).1 i0)] at hle2
  exact hle2

private lemma col_upper_bound (L : Fin 3 → Fin 10 → Fin 10 → Fin 10)
    (hL : ∀ a, IsLatin (L a)) (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    {j0 : Fin 10} (hj0 : c j0 = 1) :
    10 - (Finset.univ.filter fun i => r i = 1).card ≤
      (Finset.univ.filter fun s => u s = 1).card +
      (Finset.univ.filter fun t => v t = 1).card := by
  have hsub : (Finset.univ.filter fun i : Fin 10 => r i = 0) ⊆
      (Finset.univ.filter fun i : Fin 10 => u (L 0 i j0) = 1) ∪
      (Finset.univ.filter fun i : Fin 10 => v (L 1 i j0) = 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
    have h := heq i j0
    rw [hi, hj0, zero_add] at h
    rcases zmod2_cases (u (L 0 i j0)) with hu | hu <;>
      rcases zmod2_cases (v (L 1 i j0)) with hv | hv
    · rw [hu, hv] at h; exact absurd h (by decide)
    · exact Or.inr hv
    · exact Or.inl hu
    · exact Or.inl hu
  have hle := Finset.card_le_card hsub
  have hle2 := le_trans hle (Finset.card_union_le _ _)
  rw [card_filter_zero r,
      card_filter_comp u ((hL 0).2 j0),
      card_filter_comp v ((hL 1).2 j0)] at hle2
  exact hle2

private lemma arith_zero_case (a b x y : ℕ)
    (ha : a = 0 ∨ a = 2 ∨ a = 4) (hb : b = 0 ∨ b = 2 ∨ b = 4)
    (hx : x = 0 ∨ x = 2 ∨ x = 4) (hy : y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6 ∨ y = 8 ∨ y = 10)
    (hprod : (5 - (a : ℤ)) * (5 - (b : ℤ)) = (5 - (x : ℤ)) * (5 - (y : ℤ)))
    (hzero : a = 0 ∨ b = 0 ∨ x = 0 ∨ y = 0 ∨ y = 10) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ x = 0) ∨ (a = 0 ∧ (y = 0 ∨ y = 10)) ∨
    (b = 0 ∧ x = 0) ∨ (b = 0 ∧ (y = 0 ∨ y = 10)) ∨ (x = 0 ∧ (y = 0 ∨ y = 10)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hzero (by decide)
    | exact absurd hprod (by decide)
    | decide

private lemma reduce_normalized_weights (L : Fin 3 → Fin 10 → Fin 10 → Fin 10)
    (hL : ∀ a, IsLatin (L a)) (hO : ∀ a b, a ≠ b → Orthogonal (L a) (L b))
    (r c u v : Fin 10 → ZMod 2)
    (heq : ∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0)
    (hr5 : (Finset.univ.filter fun k => r k = 1).card ≤ 5)
    (hc5 : (Finset.univ.filter fun k => c k = 1).card ≤ 5)
    (hu5 : (Finset.univ.filter fun k => u k = 1).card ≤ 5) :
    (∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0) ∨
    ((Finset.univ.filter fun k => r k = 1).card = 4 ∧
     (Finset.univ.filter fun k => c k = 1).card = 4 ∧
     (Finset.univ.filter fun k => u k = 1).card = 4 ∧
     (Finset.univ.filter fun k => v k = 1).card = 4) := by
  set a := (Finset.univ.filter fun k => r k = 1).card
  set b := (Finset.univ.filter fun k => c k = 1).card
  set x := (Finset.univ.filter fun k => u k = 1).card
  set y := (Finset.univ.filter fun k => v k = 1).card
  have hy10 : y ≤ 10 := by
    calc y ≤ (Finset.univ : Finset (Fin 10)).card := Finset.card_filter_le _ _
    _ = 10 := Finset.card_fin 10
  have heven := weights_even L hL hO r c u v heq
  have hprod := weight_prod_eq L hO r c u v heq
  change (5 - (a : ℤ)) * (5 - (b : ℤ)) = (5 - (x : ℤ)) * (5 - (y : ℤ)) at hprod
  by_cases hzero : a = 0 ∨ b = 0 ∨ x = 0 ∨ y = 0 ∨ y = 10
  · left
    have hconst2 : ((a = 0) ∧ (b = 0)) ∨ ((a = 0) ∧ (x = 0)) ∨ ((a = 0) ∧ (y = 0 ∨ y = 10)) ∨
        ((b = 0) ∧ (x = 0)) ∨ ((b = 0) ∧ (y = 0 ∨ y = 10)) ∨ ((x = 0) ∧ (y = 0 ∨ y = 10)) := by
      rcases heven with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kx, hkx⟩, ⟨ky, hky⟩⟩
      exact arith_zero_case a b x y (by omega) (by omega) (by omega) (by omega) hprod hzero
    apply two_const_implies_all_const L hL hO r c u v heq
    rcases hconst2 with ⟨ha, hb⟩ | ⟨ha, hx⟩ | ⟨ha, hy⟩ | ⟨hb, hx⟩ | ⟨hb, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨const_of_wt_zero_or_ten r (Or.inl ha), const_of_wt_zero_or_ten c (Or.inl hb)⟩
    · exact Or.inr (Or.inl ⟨const_of_wt_zero_or_ten r (Or.inl ha), const_of_wt_zero_or_ten u (Or.inl hx)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨const_of_wt_zero_or_ten r (Or.inl ha), const_of_wt_zero_or_ten v hy⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨const_of_wt_zero_or_ten c (Or.inl hb), const_of_wt_zero_or_ten u (Or.inl hx)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨const_of_wt_zero_or_ten c (Or.inl hb), const_of_wt_zero_or_ten v hy⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨const_of_wt_zero_or_ten u (Or.inl hx), const_of_wt_zero_or_ten v hy⟩))))
  · right
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hr1 : ∃ i0, r i0 = 1 := by
      rcases Finset.card_pos.mp ha_pos with ⟨i0, hi0⟩
      exact ⟨i0, by simpa using hi0⟩
    have hc1 : ∃ j0, c j0 = 1 := by
      rcases Finset.card_pos.mp hb_pos with ⟨j0, hj0⟩
      exact ⟨j0, by simpa using hj0⟩
    rcases hr1 with ⟨i0, hi0⟩
    rcases hc1 with ⟨j0, hj0⟩
    have hrb := row_upper_bound L hL r c u v heq hi0
    have hcb := col_upper_bound L hL r c u v heq hj0
    rcases heven with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kx, hkx⟩, ⟨ky, hky⟩⟩
    have ha_cases : a = 2 ∨ a = 4 := by omega
    have hb_cases : b = 2 ∨ b = 4 := by omega
    have hx_cases : x = 2 ∨ x = 4 := by omega
    have hy_cases : y = 2 ∨ y = 4 ∨ y = 6 ∨ y = 8 := by omega
    rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb <;>
      rcases hx_cases with hx | hx <;> rcases hy_cases with hy | hy | hy | hy <;>
      simp only [ha, hb, hx, hy] at hprod hrb hcb <;>
      first | exact ⟨ha, hb, hx, hy⟩ | omega

end Helpers

def H1 : Prop :=
  ∀ L : Fin 3 → Fin 10 → Fin 10 → Fin 10,
    (∀ a, IsLatin (L a)) → (∀ a b, a ≠ b → Orthogonal (L a) (L b)) →
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) →
      (Finset.univ.filter fun i => r i = 1).card = 4 →
      (Finset.univ.filter fun j => c j = 1).card = 4 →
      (Finset.univ.filter fun s => u s = 1).card = 4 →
      (Finset.univ.filter fun t => v t = 1).card = 4 →
      (∃ w : Fin 10, 4 ≤ (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
        L 2 p.1 p.2 = w).card) →
      False

def H2 : Prop :=
  ∀ L : Fin 3 → Fin 10 → Fin 10 → Fin 10,
    (∀ a, IsLatin (L a)) → (∀ a b, a ≠ b → Orthogonal (L a) (L b)) →
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) →
      (Finset.univ.filter fun i => r i = 1).card = 4 →
      (Finset.univ.filter fun j => c j = 1).card = 4 →
      (Finset.univ.filter fun s => u s = 1).card = 4 →
      (Finset.univ.filter fun t => v t = 1).card = 4 →
      (∀ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
        L 2 p.1 p.2 = w).card ≤ 3) →
      (∃ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
        L 2 p.1 p.2 = w).card = 3) →
      False

def H3 : Prop :=
  ∀ L : Fin 3 → Fin 10 → Fin 10 → Fin 10,
    (∀ a, IsLatin (L a)) → (∀ a b, a ≠ b → Orthogonal (L a) (L b)) →
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) →
      (Finset.univ.filter fun i => r i = 1).card = 4 →
      (Finset.univ.filter fun j => c j = 1).card = 4 →
      (Finset.univ.filter fun s => u s = 1).card = 4 →
      (Finset.univ.filter fun t => v t = 1).card = 4 →
      (∀ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
        L 2 p.1 p.2 = w).card ≤ 2) →
      (∃ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
        L 2 p.1 p.2 = w).card = 2) →
      False

def H4 : Prop :=
  ∀ L : Fin 3 → Fin 10 → Fin 10 → Fin 10,
    (∀ a, IsLatin (L a)) → (∀ a b, a ≠ b → Orthogonal (L a) (L b)) →
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) →
      (Finset.univ.filter fun i => r i = 1).card = 4 →
      (Finset.univ.filter fun j => c j = 1).card = 4 →
      (Finset.univ.filter fun s => u s = 1).card = 4 →
      (Finset.univ.filter fun t => v t = 1).card = 4 →
      (∀ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        r p.1 = 1 ∧ c p.2 = 1 ∧ u (L 0 p.1 p.2) = 1 ∧ v (L 1 p.1 p.2) = 1 ∧
        L 2 p.1 p.2 = w).card ≤ 1) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a001438_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 L hL hO r c u v heq
  let r' : Fin 10 → ZMod 2 :=
    if 5 < (Finset.univ.filter fun i => r i = 1).card then fun i => r i + 1 else r
  let v1 : Fin 10 → ZMod 2 :=
    if 5 < (Finset.univ.filter fun i => r i = 1).card then fun t => v t + 1 else v
  let c' : Fin 10 → ZMod 2 :=
    if 5 < (Finset.univ.filter fun j => c j = 1).card then fun j => c j + 1 else c
  let v2 : Fin 10 → ZMod 2 :=
    if 5 < (Finset.univ.filter fun j => c j = 1).card then fun t => v1 t + 1 else v1
  let u' : Fin 10 → ZMod 2 :=
    if 5 < (Finset.univ.filter fun s => u s = 1).card then fun s => u s + 1 else u
  let v' : Fin 10 → ZMod 2 :=
    if 5 < (Finset.univ.filter fun s => u s = 1).card then fun t => v2 t + 1 else v2
  have heq1 : ∀ i j, r' i + c j + u (L 0 i j) + v1 (L 1 i j) = 0 := by
    intro i j
    dsimp only [r', v1]
    split_ifs
    · calc (r i + 1) + c j + u (L 0 i j) + (v (L 1 i j) + 1)
        _ = (r i + c j + u (L 0 i j) + v (L 1 i j)) + (1 + 1) := by ring
        _ = 0 + (1 + 1) := by rw [heq i j]
        _ = 0 := by decide
    · exact heq i j
  have heq2 : ∀ i j, r' i + c' j + u (L 0 i j) + v2 (L 1 i j) = 0 := by
    intro i j
    dsimp only [c', v2]
    split_ifs
    · calc r' i + (c j + 1) + u (L 0 i j) + (v1 (L 1 i j) + 1)
        _ = (r' i + c j + u (L 0 i j) + v1 (L 1 i j)) + (1 + 1) := by ring
        _ = 0 + (1 + 1) := by rw [heq1 i j]
        _ = 0 := by decide
    · exact heq1 i j
  have heq' : ∀ i j, r' i + c' j + u' (L 0 i j) + v' (L 1 i j) = 0 := by
    intro i j
    dsimp only [u', v']
    split_ifs
    · calc r' i + c' j + (u (L 0 i j) + 1) + (v2 (L 1 i j) + 1)
        _ = (r' i + c' j + u (L 0 i j) + v2 (L 1 i j)) + (1 + 1) := by ring
        _ = 0 + (1 + 1) := by rw [heq2 i j]
        _ = 0 := by decide
    · exact heq2 i j
  have hr5 : (Finset.univ.filter fun i => r' i = 1).card ≤ 5 := by
    dsimp only [r']
    split_ifs with h
    · rw [card_filter_add_one r]
      have h10 : (Finset.univ.filter fun i => r i = 1).card ≤ 10 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 10)
      omega
    · omega
  have hc5 : (Finset.univ.filter fun j => c' j = 1).card ≤ 5 := by
    dsimp only [c']
    split_ifs with h
    · rw [card_filter_add_one c]
      have h10 : (Finset.univ.filter fun j => c j = 1).card ≤ 10 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 10)
      omega
    · omega
  have hu5 : (Finset.univ.filter fun s => u' s = 1).card ≤ 5 := by
    dsimp only [u']
    split_ifs with h
    · rw [card_filter_add_one u]
      have h10 : (Finset.univ.filter fun s => u s = 1).card ≤ 10 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 10)
      omega
    · omega
  rcases reduce_normalized_weights L hL hO r' c' u' v' heq' hr5 hc5 hu5 with hconst | ⟨ha4, hb4, hx4, hy4⟩
  · intro k
    rcases hconst k with ⟨hrk, hck, huk, hvk⟩
    have hr_orig : r k = r 0 := by
      dsimp only [r'] at hrk
      split_ifs at hrk
      · exact add_right_cancel hrk
      · exact hrk
    have hc_orig : c k = c 0 := by
      dsimp only [c'] at hck
      split_ifs at hck
      · exact add_right_cancel hck
      · exact hck
    have hu_orig : u k = u 0 := by
      dsimp only [u'] at huk
      split_ifs at huk
      · exact add_right_cancel huk
      · exact huk
    have hv2_orig : v2 k = v2 0 := by
      dsimp only [v'] at hvk
      split_ifs at hvk
      · exact add_right_cancel hvk
      · exact hvk
    have hv1_orig : v1 k = v1 0 := by
      dsimp only [v2] at hv2_orig
      split_ifs at hv2_orig
      · exact add_right_cancel hv2_orig
      · exact hv2_orig
    have hv_orig : v k = v 0 := by
      dsimp only [v1] at hv1_orig
      split_ifs at hv1_orig
      · exact add_right_cancel hv1_orig
      · exact hv1_orig
    exact ⟨hr_orig, hc_orig, hu_orig, hv_orig⟩
  · exfalso
    by_cases h4 : ∃ w : Fin 10, 4 ≤ (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
        L 2 p.1 p.2 = w).card
    · exact hH1 L hL hO r' c' u' v' heq' ha4 hb4 hx4 hy4 h4
    · have hw3 : ∀ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
          L 2 p.1 p.2 = w).card ≤ 3 := by
        intro w
        by_contra hlt
        exact h4 ⟨w, by omega⟩
      by_cases h3 : ∃ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
          L 2 p.1 p.2 = w).card = 3
      · exact hH2 L hL hO r' c' u' v' heq' ha4 hb4 hx4 hy4 hw3 h3
      · have hw2 : ∀ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
            L 2 p.1 p.2 = w).card ≤ 2 := by
          intro w
          have := hw3 w
          have hne : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
              r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
              L 2 p.1 p.2 = w).card ≠ 3 := fun h => h3 ⟨w, h⟩
          omega
        by_cases h2 : ∃ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
            L 2 p.1 p.2 = w).card = 2
        · exact hH3 L hL hO r' c' u' v' heq' ha4 hb4 hx4 hy4 hw2 h2
        · have hw1 : ∀ w : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
              r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
              L 2 p.1 p.2 = w).card ≤ 1 := by
            intro w
            have := hw2 w
            have hne : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
                r' p.1 = 1 ∧ c' p.2 = 1 ∧ u' (L 0 p.1 p.2) = 1 ∧ v' (L 1 p.1 p.2) = 1 ∧
                L 2 p.1 p.2 = w).card ≠ 2 := fun h => h2 ⟨w, h⟩
            omega
          exact hH4 L hL hO r' c' u' v' heq' ha4 hb4 hx4 hy4 hw1

end OMA.R_oeis_a001438_R1_H2_R1_H1_R1
