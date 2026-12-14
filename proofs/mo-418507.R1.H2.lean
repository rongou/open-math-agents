import OMAReductions.R_mo_418507_R1
import Mathlib

namespace MO418507Proof

open scoped BigOperators
open Polynomial Finset

/-! ## Section 1: Generating functions, symmetry, and `l = 2` -/

lemma card_B_eq_card_A_swap (k l i : ℕ) :
    (OMA.S_mo_418507.B k l i).card = (OMA.S_mo_418507.A l k i).card := by
  refine Finset.card_bij (fun S _ => S.image Prod.swap) ?_ ?_ ?_
  · intro S hS
    simp only [OMA.S_mo_418507.B, OMA.S_mo_418507.A, mem_filter, mem_powersetCard,
      subset_univ, true_and] at hS ⊢
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injective _ Prod.swap_injective, hS.1]
    · intro c
      have hfilt : (S.image Prod.swap).filter (fun p => p.1 = c) =
          (S.filter (fun p => p.2 = c)).image Prod.swap := by
        ext ⟨u, v⟩
        simp only [mem_filter, mem_image, Prod.exists]
        constructor
        · rintro ⟨⟨x, y, hxy, hEq⟩, rfl⟩
          have hx : y = u := (Prod.mk.inj hEq).1
          have hy : x = v := (Prod.mk.inj hEq).2
          subst hx; subst hy
          exact ⟨x, y, ⟨hxy, rfl⟩, rfl⟩
        · rintro ⟨x, y, ⟨hxy, rfl⟩, hEq⟩
          have hx : y = u := (Prod.mk.inj hEq).1
          have hy : x = v := (Prod.mk.inj hEq).2
          subst hx; subst hy
          exact ⟨⟨x, y, hxy, rfl⟩, rfl⟩
      rw [hfilt, card_image_of_injective _ Prod.swap_injective]
      exact hS.2 c
  · intro S1 _ S2 _ h
    ext p
    have hp := Finset.ext_iff.mp h p.swap
    simp only [mem_image, Prod.swap_inj] at hp
    simpa using hp
  · intro T hT
    refine ⟨T.image Prod.swap, ?_, ?_⟩
    · simp only [OMA.S_mo_418507.B, OMA.S_mo_418507.A, mem_filter, mem_powersetCard,
        subset_univ, true_and] at hT ⊢
      refine ⟨?_, ?_⟩
      · rw [card_image_of_injective _ Prod.swap_injective, hT.1]
      · intro c
        have hfilt : (T.image Prod.swap).filter (fun p => p.2 = c) =
            (T.filter (fun p => p.1 = c)).image Prod.swap := by
          ext ⟨u, v⟩
          simp only [mem_filter, mem_image, Prod.exists]
          constructor
          · rintro ⟨⟨x, y, hxy, hEq⟩, rfl⟩
            have hx : y = u := (Prod.mk.inj hEq).1
            have hy : x = v := (Prod.mk.inj hEq).2
            subst hx; subst hy
            exact ⟨x, y, ⟨hxy, rfl⟩, rfl⟩
          · rintro ⟨x, y, ⟨hxy, rfl⟩, hEq⟩
            have hx : y = u := (Prod.mk.inj hEq).1
            have hy : x = v := (Prod.mk.inj hEq).2
            subst hx; subst hy
            exact ⟨⟨x, y, hxy, rfl⟩, rfl⟩
        rw [hfilt, card_image_of_injective _ Prod.swap_injective]
        exact hT.2 c
    · ext ⟨u, v⟩
      simp

lemma card_A_eq_zero_of_odd {k l i : ℕ} (hi : Odd i) :
    (OMA.S_mo_418507.A k l i).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  simp only [OMA.S_mo_418507.A, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
  have hsum : S.card = ∑ r : Fin k, (S.filter (fun p => p.1 = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  have hev : Even S.card := by
    rw [hsum]
    exact Finset.even_sum _ (fun r _ => hS.2 r)
  rw [hS.1] at hev
  exact Nat.not_even_iff_odd.mpr hi hev

noncomputable def PPoly (n : ℕ) : Polynomial ℕ :=
  ∑ j ∈ Finset.range (n / 2 + 1), Polynomial.C (n.choose (2 * j)) * Polynomial.X ^ j

noncomputable def EPoly (n : ℕ) : Polynomial ℕ :=
  (PPoly n).comp (Polynomial.X ^ 2)

lemma coeff_PPoly (n j : ℕ) : (PPoly n).coeff j = n.choose (2 * j) := by
  simp only [PPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < n / 2 + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero]
    · symm; apply Nat.choose_eq_zero_of_lt; omega
    · intro b hb
      have hblt : b < n / 2 + 1 := Finset.mem_range.mp hb
      have hne : j ≠ b := by omega
      simp [hne]

lemma coeff_comp_X_sq_even (Q : Polynomial ℕ) (m : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff (2 * m) = Q.coeff m := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq]
  | monomial n a =>
    simp only [monomial_comp, coeff_C_mul, coeff_monomial]
    rw [← pow_mul, coeff_X_pow]
    by_cases h : n = m
    · subst h; simp
    · have h2 : 2 * m ≠ 2 * n := by omega
      simp [h, h2]

lemma coeff_comp_X_sq_odd (Q : Polynomial ℕ) (m : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff (2 * m + 1) = 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq]
  | monomial n a =>
    simp only [monomial_comp, coeff_C_mul]
    rw [← pow_mul, coeff_X_pow]
    have h2 : 2 * m + 1 ≠ 2 * n := by omega
    simp [h2]

lemma coeff_EPoly_even (n j : ℕ) : (EPoly n).coeff (2 * j) = n.choose (2 * j) := by
  rw [EPoly, coeff_comp_X_sq_even, coeff_PPoly]

lemma coeff_EPoly_odd (n j : ℕ) : (EPoly n).coeff (2 * j + 1) = 0 := by
  rw [EPoly, coeff_comp_X_sq_odd]

lemma coeff_EPoly_pow_even (n k m : ℕ) :
    ((EPoly n) ^ k).coeff (2 * m) = ((PPoly n) ^ k).coeff m := by
  have h : (EPoly n) ^ k = ((PPoly n) ^ k).comp (Polynomial.X ^ 2) := by
    rw [EPoly, Polynomial.pow_comp]
  rw [h, coeff_comp_X_sq_even]

def rowSets (l : ℕ) : Finset (Finset (Fin l)) :=
  Finset.univ.powerset.filter (fun S => Even S.card)

lemma EPoly_eq_sum_rowSets (l : ℕ) :
    EPoly l = ∑ S ∈ rowSets l, (Polynomial.X : Polynomial ℕ) ^ S.card := by
  ext d
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, coeff_EPoly_even]
    have hfilt : (rowSets l).filter (fun S => 2 * j = S.card) =
        (Finset.univ : Finset (Fin l)).powersetCard (2 * j) := by
      ext S
      simp only [rowSets, mem_filter, mem_powerset, subset_univ, true_and, mem_powersetCard]
      constructor
      · rintro ⟨_, h⟩; exact h.symm
      · intro h; exact ⟨⟨j, by omega⟩, h.symm⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [coeff_EPoly_odd]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [rowSets, mem_filter] at hS
    rcases hS.1.2 with ⟨r, hr⟩
    omega

lemma card_A_eq_coeff_EPoly_pow (k l i : ℕ) :
    (OMA.S_mo_418507.A k l i).card = ((EPoly l) ^ k).coeff i := by
  rw [EPoly_eq_sum_rowSets]
  have hpow : (∑ S ∈ rowSets l, (Polynomial.X : Polynomial ℕ) ^ S.card) ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => rowSets l),
        (Polynomial.X : Polynomial ℕ) ^ (∑ r : Fin k, (f r).card) := by
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [show (∑ S ∈ rowSets l, (Polynomial.X : Polynomial ℕ) ^ S.card) ^ k =
      ∑ f ∈ (Finset.univ : Finset (Fin k → Finset (Fin l))).filter (fun f => ∀ r, f r ∈ rowSets l),
        (Polynomial.X : Polynomial ℕ) ^ (∑ r : Fin k, (f r).card) by
    rw [hpow]
    congr 1; ext f; simp [Fintype.mem_piFinset]]
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij
    (fun S _ => fun r => (S.filter (fun p => p.1 = r)).image Prod.snd) ?_ ?_ ?_
  · intro S hS
    simp only [OMA.S_mo_418507.A, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    simp only [mem_filter, mem_univ, true_and, rowSets, mem_powerset]
    refine ⟨fun r => ⟨subset_univ _, ?_⟩, ?_⟩
    · have hcard : ((S.filter (fun p => p.1 = r)).image Prod.snd).card =
          (S.filter (fun p => p.1 = r)).card := by
        apply Finset.card_image_of_injOn
        intro p1 hp1 p2 hp2 hEq
        simp only [mem_coe, mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) hEq
      rw [hcard]
      exact hS.2 r
    · have hsum : ∑ r : Fin k, ((S.filter (fun p => p.1 = r)).image Prod.snd).card = S.card := by
        have h1 : ∀ r : Fin k, ((S.filter (fun p => p.1 = r)).image Prod.snd).card =
            (S.filter (fun p => p.1 = r)).card := fun r => by
          apply Finset.card_image_of_injOn
          intro p1 hp1 p2 hp2 hEq
          simp only [mem_coe, mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) hEq
        simp_rw [h1]
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro r1 _ r2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_filter] at hp1 hp2
          exact hne (hp1.2.symm.trans hp2.2)
      rw [hsum, hS.1]
  · intro S1 _ S2 _ hEq
    ext ⟨r, c⟩
    have hr := congr_fun hEq r
    have hmem := Finset.ext_iff.mp hr c
    simp only [mem_image, mem_filter, Prod.exists] at hmem
    constructor
    · intro h
      rcases hmem.mp ⟨r, c, ⟨h, rfl⟩, rfl⟩ with ⟨r', c', ⟨h', hr'⟩, hc'⟩
      subst hr'; subst hc'; exact h'
    · intro h
      rcases hmem.mpr ⟨r, c, ⟨h, rfl⟩, rfl⟩ with ⟨r', c', ⟨h', hr'⟩, hc'⟩
      subst hr'; subst hc'; exact h'
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, rowSets, mem_powerset] at hf
    let S : Finset (Fin k × Fin l) := Finset.univ.biUnion (fun r => (f r).image (fun c => (r, c)))
    have hfilt : ∀ r : Fin k, S.filter (fun p => p.1 = r) = (f r).image (fun c => (r, c)) := by
      intro r; ext ⟨u, v⟩
      simp only [S, mem_filter, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨r0, c0, hc0, h1, h2⟩, h3⟩
        subst h1; subst h2; subst h3
        exact ⟨c0, hc0, rfl, rfl⟩
      · rintro ⟨c0, hc0, h1, h2⟩
        subst h1; subst h2
        exact ⟨⟨r, c0, hc0, rfl, rfl⟩, rfl⟩
    have hcardS : S.card = ∑ r : Fin k, (f r).card := by
      dsimp only [S]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        apply Finset.card_image_of_injective
        intro a b h; exact (Prod.mk.inj h).2
      · intro r1 _ r2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_image] at hp1 hp2
        rcases hp1 with ⟨c1, _, rfl⟩
        rcases hp2 with ⟨c2, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    refine ⟨S, ?_, ?_⟩
    · simp only [OMA.S_mo_418507.A, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨hcardS.trans hf.2.symm, fun r => ?_⟩
      rw [hfilt r, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      exact (hf.1 r).2
    · funext r
      rw [hfilt r]
      ext c
      simp

lemma card_A_eq_coeff_PPoly_pow (k l m : ℕ) :
    (OMA.S_mo_418507.A k l (2 * m)).card = ((PPoly l) ^ k).coeff m := by
  rw [card_A_eq_coeff_EPoly_pow, coeff_EPoly_pow_even]

lemma card_B_eq_coeff_PPoly_pow (k l m : ℕ) :
    (OMA.S_mo_418507.B k l (2 * m)).card = ((PPoly k) ^ l).coeff m := by
  rw [card_B_eq_card_A_swap, card_A_eq_coeff_PPoly_pow]

noncomputable def EPolyR (n : ℕ) : Polynomial ℝ :=
  (EPoly n).map (Nat.castRingHom ℝ)

lemma two_mul_EPolyR (n : ℕ) :
    (2 : Polynomial ℝ) * EPolyR n = (1 + Polynomial.X) ^ n + (1 - Polynomial.X) ^ n := by
  ext d
  simp only [EPolyR, coeff_map, eq_natCast, coeff_add,
    show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, coeff_C_mul]
  have h1 : ((1 + Polynomial.X : Polynomial ℝ) ^ n).coeff d = (n.choose d : ℝ) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    have hterm : ∀ b : ℕ, ((Polynomial.X : Polynomial ℝ) ^ b * (n.choose b : Polynomial ℝ)).coeff d =
        if b = d then (n.choose d : ℝ) else 0 := by
      intro b
      rw [mul_comm, show (n.choose b : Polynomial ℝ) = Polynomial.C (n.choose b : ℝ) by simp,
        coeff_C_mul, coeff_X_pow]
      by_cases hbd : b = d
      · subst hbd; simp
      · have : d ≠ b := Ne.symm hbd
        simp [hbd, this]
    simp_rw [hterm]
    by_cases hd : d ≤ n
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · symm; simp [Nat.choose_eq_zero_of_lt (by omega : n < d)]
      · intro b hb
        have hblt : b < n + 1 := Finset.mem_range.mp hb
        have hne : b ≠ d := by omega
        simp [hne]
  have h2 : ((1 - Polynomial.X : Polynomial ℝ) ^ n).coeff d =
      (-1 : ℝ) ^ d * (n.choose d : ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    have hterm : ∀ b : ℕ, ((-Polynomial.X : Polynomial ℝ) ^ b * (n.choose b : Polynomial ℝ)).coeff d =
        if b = d then (-1 : ℝ) ^ d * (n.choose d : ℝ) else 0 := by
      intro b
      rw [neg_pow, mul_assoc, mul_comm (Polynomial.X ^ b), ← mul_assoc]
      have hC : ((-1 : Polynomial ℝ) ^ b * (n.choose b : Polynomial ℝ)) =
          Polynomial.C ((-1 : ℝ) ^ b * (n.choose b : ℝ)) := by simp
      rw [hC, coeff_C_mul, coeff_X_pow]
      by_cases hbd : b = d
      · subst hbd; simp
      · have : d ≠ b := Ne.symm hbd
        simp [hbd, this]
    simp_rw [hterm]
    by_cases hd : d ≤ n
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · symm; simp [Nat.choose_eq_zero_of_lt (by omega : n < d)]
      · intro b hb
        have hblt : b < n + 1 := Finset.mem_range.mp hb
        have hne : b ≠ d := by omega
        simp [hne]
  rw [h1, h2]
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, coeff_EPoly_even, Even.neg_one_pow ⟨j, two_mul j⟩]
    ring
  · rw [coeff_EPoly_odd, Odd.neg_one_pow ⟨j, rfl⟩]
    ring

lemma coeff_EPolyR_pow (n k i : ℕ) :
    ((EPolyR n) ^ k).coeff i = ((((EPoly n) ^ k).coeff i : ℕ) : ℝ) := by
  have h : (EPolyR n) ^ k = ((EPoly n) ^ k).map (Nat.castRingHom ℝ) := by
    simp [EPolyR, Polynomial.map_pow]
  rw [h, coeff_map]
  rfl

lemma choose_ge_self_of_pos_lt {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    k ≤ k.choose m := by
  have hstep : ∀ r, 1 ≤ r → 2 * r ≤ k → k ≤ k.choose r := by
    intro r hr1 h2r
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have ihr : k ≤ k.choose r := ih (by omega) (by omega)
        have hmul := Nat.choose_succ_right_eq k r
        -- k.choose (r + 1) * (r + 1) = k.choose r * (k - r)
        have hkr : r + 1 ≤ k - r := by omega
        have hge : k.choose r * (r + 1) ≤ k.choose (r + 1) * (r + 1) := by
          rw [hmul]
          exact Nat.mul_le_mul_left _ hkr
        have hle' : k.choose r ≤ k.choose (r + 1) := Nat.le_of_mul_le_mul_right hge (by omega)
        exact le_trans ihr hle'
  by_cases hhalf : 2 * m ≤ k
  · exact hstep m hm1 hhalf
  · rw [← Nat.choose_symm (le_of_lt hmk)]
    exact hstep (k - m) (by omega) (by omega)

lemma main_l_eq_two {k m : ℕ} (hk : 3 ≤ k) (hm1 : 1 ≤ m) (hmk : 2 * m + 1 ≤ k) :
    (OMA.S_mo_418507.A k 2 (2 * m)).card ≤ (OMA.S_mo_418507.B k 2 (2 * m)).card := by
  have hP2 : PPoly 2 = 1 + Polynomial.X := by
    ext d
    rw [coeff_PPoly]
    match d with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_one]
    | n + 2 =>
      simp only [coeff_add, coeff_one, coeff_X]
      have : 2 < 2 * (n + 2) := by omega
      simp [Nat.choose_eq_zero_of_lt this]
  have hA : (OMA.S_mo_418507.A k 2 (2 * m)).card = k.choose m := by
    rw [card_A_eq_coeff_PPoly_pow, hP2, add_comm, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    have hterm : ∀ b, (Polynomial.X ^ b * (k.choose b : Polynomial ℕ)).coeff m =
        if b = m then k.choose m else 0 := by
      intro b
      rw [mul_comm]
      have : (k.choose b : Polynomial ℕ) = Polynomial.C (k.choose b) := by simp
      rw [this, coeff_C_mul, coeff_X_pow]
      by_cases hbm : b = m
      · subst hbm; simp
      · have : m ≠ b := Ne.symm hbm
        simp [hbm, this]
    simp_rw [hterm]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hB_id : (2 : ℝ) * ((OMA.S_mo_418507.B k 2 (2 * m)).card : ℝ) =
      ((2 * k).choose (2 * m) : ℝ) + (-1 : ℝ) ^ m * (k.choose m : ℝ) := by
    have hpoly : (2 : Polynomial ℝ) * (EPolyR k) ^ 2 =
        EPolyR (2 * k) + (1 - Polynomial.X ^ 2) ^ k := by
      have h1 := two_mul_EPolyR k
      have h2 := two_mul_EPolyR (2 * k)
      have hsq : (2 : Polynomial ℝ) * ((2 : Polynomial ℝ) * (EPolyR k) ^ 2) =
          ((2 : Polynomial ℝ) * EPolyR k) ^ 2 := by ring
      have hrhs : (2 : Polynomial ℝ) * (EPolyR (2 * k) + (1 - Polynomial.X ^ 2) ^ k) =
          ((1 + Polynomial.X) ^ k + (1 - Polynomial.X) ^ k) ^ 2 := by
        rw [mul_add, h2]
        have hmul : (1 + Polynomial.X : Polynomial ℝ) ^ k * (1 - Polynomial.X) ^ k =
            (1 - Polynomial.X ^ 2) ^ k := by
          rw [← mul_pow]; congr 1; ring
        have h2k1 : (1 + Polynomial.X : Polynomial ℝ) ^ (2 * k) = ((1 + Polynomial.X) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm]
        have h2k2 : (1 - Polynomial.X : Polynomial ℝ) ^ (2 * k) = ((1 - Polynomial.X) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm]
        rw [h2k1, h2k2, ← hmul]; ring
      have hcancel : (2 : Polynomial ℝ) * ((2 : Polynomial ℝ) * (EPolyR k) ^ 2) =
          (2 : Polynomial ℝ) * (EPolyR (2 * k) + (1 - Polynomial.X ^ 2) ^ k) := by
        rw [hsq, h1, hrhs]
      exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℝ) ≠ 0) hcancel
    have hcoeff := congr_arg (fun p : Polynomial ℝ => p.coeff (2 * m)) hpoly
    simp only [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, coeff_C_mul, coeff_add] at hcoeff
    rw [coeff_EPolyR_pow, coeff_EPoly_pow_even, ← card_B_eq_coeff_PPoly_pow] at hcoeff
    have hE2k : (EPolyR (2 * k)).coeff (2 * m) = ((2 * k).choose (2 * m) : ℝ) := by
      simp only [EPolyR, coeff_map, eq_natCast, coeff_EPoly_even]
    have hsub : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ k).coeff (2 * m) =
        (-1 : ℝ) ^ m * (k.choose m : ℝ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      simp only [one_pow, mul_one, finsetSum_coeff]
      have hterm : ∀ b : ℕ,
          ((-Polynomial.X ^ 2 : Polynomial ℝ) ^ b * (k.choose b : Polynomial ℝ)).coeff (2 * m) =
          if b = m then (-1 : ℝ) ^ m * (k.choose m : ℝ) else 0 := by
        intro b
        rw [neg_pow, ← pow_mul, mul_assoc, mul_comm (Polynomial.X ^ (2 * b)), ← mul_assoc]
        have hC : ((-1 : Polynomial ℝ) ^ b * (k.choose b : Polynomial ℝ)) =
            Polynomial.C ((-1 : ℝ) ^ b * (k.choose b : ℝ)) := by simp
        rw [hC, coeff_C_mul, coeff_X_pow]
        by_cases hbm : b = m
        · subst hbm; simp
        · have h2ne : 2 * m ≠ 2 * b := by omega
          simp [hbm, h2ne]
      simp_rw [hterm]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hE2k, hsub] at hcoeff
    exact hcoeff
  have hvand : k.choose m * k.choose m ≤ (2 * k).choose (2 * m) := by
    rw [two_mul, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => k.choose a * k.choose b)]
    have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    have hsub : 2 * m - m = m := by omega
    have hle := Finset.single_le_sum (f := fun j => k.choose j * k.choose (2 * m - j))
      (fun _ _ => Nat.zero_le _) hmem
    simpa [hsub] using hle
  have hge3 : 3 ≤ k.choose m :=
    le_trans hk (choose_ge_self_of_pos_lt hm1 (by omega))
  have h3mul : 3 * k.choose m ≤ (2 * k).choose (2 * m) :=
    le_trans (Nat.mul_le_mul_right _ hge3) hvand
  have hneg : (-1 : ℝ) ^ m ≥ -1 := by
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow]; norm_num
    · rw [hm.neg_one_pow]
  have hreal : (2 : ℝ) * (k.choose m : ℝ) ≤ (2 : ℝ) * ((OMA.S_mo_418507.B k 2 (2 * m)).card : ℝ) := by
    rw [hB_id]
    have h3r : (3 : ℝ) * (k.choose m : ℝ) ≤ ((2 * k).choose (2 * m) : ℝ) := by exact_mod_cast h3mul
    have hcm0 : (0 : ℝ) ≤ (k.choose m : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [hA]
  exact_mod_cast (by linarith : (k.choose m : ℝ) ≤ ((OMA.S_mo_418507.B k 2 (2 * m)).card : ℝ))

/-! ## Section 2: Direct regimes (Regime 0 and 2-column dominance) -/

def posComps (t m : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset (fun _ : Fin t => Finset.Icc 1 m)).filter (fun c => ∑ j : Fin t, c j = m)

lemma coeff_PPoly_pow_eq_sum_posComps (k l m : ℕ) :
    ((PPoly l) ^ k).coeff m =
      ∑ t ∈ Finset.range (m + 1),
        k.choose t * ∑ c ∈ posComps t m, ∏ j : Fin t, l.choose (2 * c j) := by
  have hpow : ((PPoly l) ^ k).coeff m =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter
          (fun f => ∑ r : Fin k, f r = m),
        ∏ r : Fin k, l.choose (2 * f r) := by
    induction k generalizing m with
    | zero =>
      simp only [pow_zero, coeff_one]
      by_cases hm : m = 0
      · subst hm
        have hcard : ((Fintype.piFinset (fun _ : Fin 0 => Finset.range 1)).filter
            (fun f => ∑ r : Fin 0, f r = 0)) = {Fin.elim0} := by
          ext f
          simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
          constructor
          · intro _; funext x; exact x.elim0
          · rintro rfl; exact ⟨fun x => x.elim0, by simp⟩
        rw [hcard]; simp
      · rw [if_neg hm]
        symm; apply Finset.sum_eq_zero
        intro f hf
        simp only [mem_filter] at hf
        exact absurd hf.2.symm hm
    | succ k ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((PPoly l) ^ k).coeff a * (PPoly l).coeff b)]
      simp_rw [ih, coeff_PPoly, Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij
        (fun x _ => Fin.snoc x.2 (m - x.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, g⟩ hx
        simp only [mem_sigma, mem_range, mem_filter, Fintype.mem_piFinset] at hx ⊢
        refine ⟨fun r => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) r
          · simp only [Fin.snoc_last]; omega
          · simp only [Fin.snoc_castSucc]; exact lt_of_lt_of_le (hx.2.1 i) (by omega)
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hx.2.2]
          omega
      · intro ⟨a1, g1⟩ h1 ⟨a2, g2⟩ h2 hEq
        simp only [mem_sigma, mem_range, mem_filter] at h1 h2
        have hlast := congr_fun hEq (Fin.last k)
        simp only [Fin.snoc_last] at hlast
        have ha : a1 = a2 := by omega
        subst ha
        have hg : g1 = g2 := by
          funext i
          have hi := congr_fun hEq i.castSucc
          simpa only [Fin.snoc_castSucc] using hi
        subst hg; rfl
      · intro f hf
        simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hf
        let a := ∑ i : Fin k, f i.castSucc
        have ha : a + f (Fin.last k) = m := by
          have := Fin.sum_univ_castSucc f
          omega
        refine ⟨⟨a, fun i => f i.castSucc⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_range, mem_filter, Fintype.mem_piFinset]
          refine ⟨by omega, ⟨fun i => ?_, rfl⟩⟩
          have hle : f i.castSucc ≤ a :=
            Finset.single_le_sum (f := fun i : Fin k => f i.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega
        · funext r
          refine Fin.lastCases ?_ (fun i => ?_) r
          · simp only [Fin.snoc_last]; omega
          · simp only [Fin.snoc_castSucc]
      · intro ⟨a, g⟩ _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hpow]
  let F := (Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter
    (fun f => ∑ r : Fin k, f r = m)
  have hfib : ∑ f ∈ F, ∏ r : Fin k, l.choose (2 * f r) =
      ∑ t ∈ Finset.range (m + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
          ∑ f ∈ F.filter (fun f => Finset.univ.filter (fun r => f r ≠ 0) = S),
            ∏ r : Fin k, l.choose (2 * f r) := by
    have h1 : ∑ f ∈ F, ∏ r : Fin k, l.choose (2 * f r) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card ≤ m),
          ∑ f ∈ F.filter (fun f => Finset.univ.filter (fun r => f r ≠ 0) = S),
            ∏ r : Fin k, l.choose (2 * f r) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f => Finset.univ.filter (fun r => f r ≠ 0))]
      intro f hf
      simp only [F, mem_filter] at hf
      simp only [mem_filter, mem_powerset, subset_univ, true_and]
      have hcard : (Finset.univ.filter (fun r : Fin k => f r ≠ 0)).card ≤ ∑ r : Fin k, f r := by
        calc (Finset.univ.filter (fun r : Fin k => f r ≠ 0)).card
            = ∑ r ∈ Finset.univ.filter (fun r : Fin k => f r ≠ 0), 1 := by simp
          _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k => f r ≠ 0), f r :=
              Finset.sum_le_sum (fun r hr => Nat.pos_of_ne_zero (mem_filter.mp hr).2)
          _ ≤ ∑ r : Fin k, f r :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card ≤ m))
      (t := Finset.range (m + 1)) (g := Finset.card)]
    · refine Finset.sum_congr rfl fun t ht => ?_
      congr 1; ext S
      simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_powersetCard, mem_range] at ht ⊢
      omega
    · intro S hS
      simp only [mem_filter] at hS
      exact Finset.mem_range.mpr (by omega)
  rw [hfib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hS_eq : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
      ∑ f ∈ F.filter (fun f => Finset.univ.filter (fun r => f r ≠ 0) = S),
        ∏ r : Fin k, l.choose (2 * f r) =
      ∑ c ∈ posComps t m, ∏ j : Fin t, l.choose (2 * c j) := by
    intro S hS
    have hcardS : S.card = t := (mem_powersetCard.mp hS).2
    let e : Fin t ≃o S := S.orderIsoOfFin hcardS
    refine Finset.sum_bij (fun f _ j => f (e j).1) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [F, mem_filter, Fintype.mem_piFinset, mem_range] at hf
      simp only [posComps, mem_filter, Fintype.mem_piFinset, mem_Icc]
      refine ⟨fun j => ?_, ?_⟩
      · have hjS : (e j).1 ∈ Finset.univ.filter (fun r => f r ≠ 0) := by
          rw [hf.2]; exact (e j).2
        have hpos : 0 < f (e j).1 := Nat.pos_of_ne_zero (mem_filter.mp hjS).2
        exact ⟨hpos, by have := hf.1.1 (e j).1; omega⟩
      · have hsum1 : ∑ j : Fin t, f (e j).1 = ∑ r ∈ S, f r := by
          rw [← Finset.sum_attach S]
          exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
        rw [hsum1]
        have hsum2 : ∑ r ∈ S, f r = ∑ r : Fin k, f r := by
          rw [← hf.2, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h0 : f r = 0 <;> simp [h0]
        rw [hsum2, hf.1.2]
    · intro f1 hf1 f2 hf2 hEq
      simp only [F, mem_filter] at hf1 hf2
      funext r
      by_cases hr : r ∈ S
      · let j : Fin t := e.symm ⟨r, hr⟩
        have hj : (e j).1 = r := by simp [j]
        have := congr_fun hEq j
        rwa [hj] at this
      · have h1 : f1 r = 0 := by
          by_contra hne
          have : r ∈ Finset.univ.filter (fun r => f1 r ≠ 0) := by simp [hne]
          rw [hf1.2] at this; exact hr this
        have h2 : f2 r = 0 := by
          by_contra hne
          have : r ∈ Finset.univ.filter (fun r => f2 r ≠ 0) := by simp [hne]
          rw [hf2.2] at this; exact hr this
        exact h1.trans h2.symm
    · intro c hc
      simp only [posComps, mem_filter, Fintype.mem_piFinset, mem_Icc] at hc
      let f : Fin k → ℕ := fun r => if hr : r ∈ S then c (e.symm ⟨r, hr⟩) else 0
      refine ⟨f, ?_, ?_⟩
      · simp only [F, mem_filter, Fintype.mem_piFinset, mem_range]
        refine ⟨⟨fun r => ?_, ?_⟩, ?_⟩
        · dsimp only [f]
          split_ifs with hr
          · have := (hc.1 (e.symm ⟨r, hr⟩)).2; omega
          · omega
        · have h1 : ∑ r : Fin k, f r = ∑ r ∈ S, f r := by
            rw [← Finset.sum_subset (subset_univ S)]
            intro r _ hr; simp [f, hr]
          rw [h1, ← Finset.sum_attach S]
          have h2 : ∑ x ∈ S.attach, f x.1 = ∑ j : Fin t, c j := by
            symm
            refine Fintype.sum_equiv e.toEquiv _ _ (fun j => ?_)
            simp [f, (e j).2]
          rw [h2, hc.2]
        · ext r
          simp only [mem_filter, mem_univ, true_and, f]
          by_cases hr : r ∈ S
          · simp only [hr, ↓reduceDIte, iff_true]
            have := (hc.1 (e.symm ⟨r, hr⟩)).1; omega
          · simp [hr]
      · funext j
        simp [f, (e j).2]
    · intro f hf
      simp only [F, mem_filter] at hf
      have hprod1 : ∏ r : Fin k, l.choose (2 * f r) = ∏ r ∈ S, l.choose (2 * f r) := by
        rw [← Finset.prod_subset (subset_univ S)]
        intro r _ hr
        have h0 : f r = 0 := by
          by_contra hne
          have : r ∈ Finset.univ.filter (fun r => f r ≠ 0) := by simp [hne]
          rw [hf.2] at this; exact hr this
        simp [h0]
      rw [hprod1, ← Finset.prod_attach S]
      symm
      exact Fintype.prod_equiv e.toEquiv _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl hS_eq, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma choose_mul_fact_eq_desc (n k : ℕ) :
    n.choose k * k.factorial = n.descFactorial k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]

lemma descFactorial_two_add (n a : ℕ) :
    n.descFactorial (a + 2) = n * (n - 1) * (n - 2).descFactorial a := by
  induction a with
  | zero =>
    simp only [zero_add, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    ring
  | succ a ih =>
    have h1 : n.descFactorial (a + 1 + 2) = (n - (a + 2)) * n.descFactorial (a + 2) := by
      rw [show a + 1 + 2 = (a + 2) + 1 by omega, Nat.descFactorial_succ]
    rw [h1, ih, Nat.descFactorial_succ]
    have hsub : n - (a + 2) = n - 2 - a := by omega
    rw [hsub]
    ring

lemma descFactorial_eq_prod_range (n t : ℕ) :
    n.descFactorial t = ∏ j ∈ Finset.range t, (n - j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

lemma descFactorial_mono_left {a b : ℕ} (h : a ≤ b) (t : ℕ) :
    a.descFactorial t ≤ b.descFactorial t := by
  rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range]
  exact Finset.prod_le_prod' fun j _ => Nat.sub_le_sub_right h j

lemma main_regime0 {k l m : ℕ} (hl : 2 ≤ l) (hlk : l ≤ k) (hm : 1 ≤ m)
    (hreg : (m - 1) * (k + l - 1) ≤ k * l) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  rw [card_A_eq_coeff_PPoly_pow, card_B_eq_coeff_PPoly_pow,
    coeff_PPoly_pow_eq_sum_posComps, coeff_PPoly_pow_eq_sum_posComps]
  refine Finset.sum_le_sum fun t ht => ?_
  have htm : t ≤ m := by have := Finset.mem_range.mp ht; omega
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hc1 : ∀ j : Fin t, 1 ≤ c j := fun j =>
    (mem_Icc.mp ((Fintype.mem_piFinset.mp (mem_filter.mp hc).1) j)).1
  let D : ℕ := t.factorial * ∏ j : Fin t, (2 * c j).factorial
  have hDpos : 0 < D := Nat.mul_pos (Nat.factorial_pos t)
    (Finset.prod_pos (fun j _ => Nat.factorial_pos _))
  refine Nat.le_of_mul_le_mul_right ?_ hDpos
  have hLHS : k.choose t * (∏ j : Fin t, l.choose (2 * c j)) * D =
      k.descFactorial t * ∏ j : Fin t, l.descFactorial (2 * c j) := by
    dsimp only [D]
    have hmul : (k.choose t * ∏ j : Fin t, l.choose (2 * c j)) *
        (t.factorial * ∏ j : Fin t, (2 * c j).factorial) =
        (k.choose t * t.factorial) *
          ((∏ j : Fin t, l.choose (2 * c j)) * (∏ j : Fin t, (2 * c j).factorial)) := by ring
    rw [hmul, ← Finset.prod_mul_distrib, choose_mul_fact_eq_desc]
    congr 1
    refine Finset.prod_congr rfl fun j _ => choose_mul_fact_eq_desc l (2 * c j)
  have hRHS : l.choose t * (∏ j : Fin t, k.choose (2 * c j)) * D =
      l.descFactorial t * ∏ j : Fin t, k.descFactorial (2 * c j) := by
    dsimp only [D]
    have hmul : (l.choose t * ∏ j : Fin t, k.choose (2 * c j)) *
        (t.factorial * ∏ j : Fin t, (2 * c j).factorial) =
        (l.choose t * t.factorial) *
          ((∏ j : Fin t, k.choose (2 * c j)) * (∏ j : Fin t, (2 * c j).factorial)) := by ring
    rw [hmul, ← Finset.prod_mul_distrib, choose_mul_fact_eq_desc]
    congr 1
    refine Finset.prod_congr rfl fun j _ => choose_mul_fact_eq_desc k (2 * c j)
  rw [hLHS, hRHS]
  have hsplitL : ∏ j : Fin t, l.descFactorial (2 * c j) =
      (l * (l - 1)) ^ t * ∏ j : Fin t, (l - 2).descFactorial (2 * c j - 2) := by
    have hterm : ∀ j : Fin t, l.descFactorial (2 * c j) =
        (l * (l - 1)) * (l - 2).descFactorial (2 * c j - 2) := fun j => by
      have h2 : 2 * c j = (2 * c j - 2) + 2 := by have := hc1 j; omega
      conv_lhs => rw [h2]
      exact descFactorial_two_add l (2 * c j - 2)
    calc ∏ j : Fin t, l.descFactorial (2 * c j)
        = ∏ j : Fin t, ((l * (l - 1)) * (l - 2).descFactorial (2 * c j - 2)) :=
            Finset.prod_congr rfl (fun j _ => hterm j)
      _ = (∏ _j : Fin t, (l * (l - 1))) * ∏ j : Fin t, (l - 2).descFactorial (2 * c j - 2) :=
            Finset.prod_mul_distrib
      _ = (l * (l - 1)) ^ t * ∏ j : Fin t, (l - 2).descFactorial (2 * c j - 2) := by simp
  have hsplitK : ∏ j : Fin t, k.descFactorial (2 * c j) =
      (k * (k - 1)) ^ t * ∏ j : Fin t, (k - 2).descFactorial (2 * c j - 2) := by
    have hterm : ∀ j : Fin t, k.descFactorial (2 * c j) =
        (k * (k - 1)) * (k - 2).descFactorial (2 * c j - 2) := fun j => by
      have h2 : 2 * c j = (2 * c j - 2) + 2 := by have := hc1 j; omega
      conv_lhs => rw [h2]
      exact descFactorial_two_add k (2 * c j - 2)
    calc ∏ j : Fin t, k.descFactorial (2 * c j)
        = ∏ j : Fin t, ((k * (k - 1)) * (k - 2).descFactorial (2 * c j - 2)) :=
            Finset.prod_congr rfl (fun j _ => hterm j)
      _ = (∏ _j : Fin t, (k * (k - 1))) * ∏ j : Fin t, (k - 2).descFactorial (2 * c j - 2) :=
            Finset.prod_mul_distrib
      _ = (k * (k - 1)) ^ t * ∏ j : Fin t, (k - 2).descFactorial (2 * c j - 2) := by simp
  rw [hsplitL, hsplitK, ← mul_assoc, ← mul_assoc]
  refine Nat.mul_le_mul ?_ ?_
  · rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range,
      show (l * (l - 1)) ^ t = ∏ _j ∈ Finset.range t, (l * (l - 1)) by simp,
      show (k * (k - 1)) ^ t = ∏ _j ∈ Finset.range t, (k * (k - 1)) by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun j hj => ?_
    have hjt : j < t := Finset.mem_range.mp hj
    have hj_reg : j * (k + l - 1) ≤ k * l :=
      le_trans (Nat.mul_le_mul_right _ (by omega : j ≤ m - 1)) hreg
    have hjl : j ≤ l := by
      by_contra hgt
      have hgt' : l < j := Nat.lt_of_not_ge hgt
      have h1 : l * (k + l - 1) ≤ j * (k + l - 1) := Nat.mul_le_mul_right _ (le_of_lt hgt')
      have h2 : k * l < l * (k + l - 1) := by
        have hkl : k + 1 ≤ k + l - 1 := by omega
        have h3 : l * (k + 1) ≤ l * (k + l - 1) := Nat.mul_le_mul_left l hkl
        have h4 : k * l < l * (k + 1) := by nlinarith
        omega
      omega
    have hjk : j ≤ k := le_trans hjl hlk
    zify [hjl, hjk, show 1 ≤ l by omega, show 1 ≤ k by omega]
    have hregZ : (j : ℤ) * ((k : ℤ) + (l : ℤ) - 1) ≤ (k : ℤ) * (l : ℤ) := by
      have hkl1 : 1 ≤ k + l := by omega
      exact_mod_cast hj_reg
    have hlkZ : (l : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlk
    nlinarith
  · refine Finset.prod_le_prod' fun j _ => ?_
    exact descFactorial_mono_left (by omega : l - 2 ≤ k - 2) _

lemma fact_mul_choose_two_mul_le (l j : ℕ) :
    j.factorial * l.choose (2 * j) ≤ (l.choose 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (2 * j + 1) * (2 * j + 2) * l.choose (2 * (j + 1)) =
        l.choose (2 * j) * ((l - 2 * j) * (l - 2 * j - 1)) := by
      have h1 := Nat.choose_succ_right_eq l (2 * j + 1)
      have h2 := Nat.choose_succ_right_eq l (2 * j)
      have hsub : l - (2 * j + 1) = l - 2 * j - 1 := by omega
      rw [hsub] at h1
      calc (2 * j + 1) * (2 * j + 2) * l.choose (2 * (j + 1))
          = (2 * j + 1) * (l.choose (2 * j + 1 + 1) * (2 * j + 1 + 1)) := by ring_nf
        _ = (2 * j + 1) * (l.choose (2 * j + 1) * (l - 2 * j - 1)) := by rw [h1]
        _ = (l - 2 * j - 1) * (l.choose (2 * j + 1) * (2 * j + 1)) := by ring
        _ = (l - 2 * j - 1) * (l.choose (2 * j) * (l - 2 * j)) := by rw [h2]
        _ = l.choose (2 * j) * ((l - 2 * j) * (l - 2 * j - 1)) := by ring
    have h2c : (l - 2 * j) * (l - 2 * j - 1) ≤ 2 * l.choose 2 := by
      have hc2 : 2 * l.choose 2 = l * (l - 1) := by
        rw [Nat.choose_two_right]
        have hev : Even (l * (l - 1)) := Nat.even_mul_pred_self l
        rcases hev with ⟨q, hq⟩
        omega
      rw [hc2]
      exact Nat.mul_le_mul (Nat.sub_le l (2 * j)) (by omega : l - 2 * j - 1 ≤ l - 1)
    have hmul : (2 * j + 1) * (2 * j + 2) * ((j + 1).factorial * l.choose (2 * (j + 1))) ≤
        (2 * j + 1) * (2 * j + 2) * (l.choose 2) ^ (j + 1) := by
      calc (2 * j + 1) * (2 * j + 2) * ((j + 1).factorial * l.choose (2 * (j + 1)))
          = (j + 1) * j.factorial * ((2 * j + 1) * (2 * j + 2) * l.choose (2 * (j + 1))) := by
              rw [Nat.factorial_succ]; ring
        _ = (j + 1) * (j.factorial * l.choose (2 * j)) * ((l - 2 * j) * (l - 2 * j - 1)) := by
              rw [hstep]; ring
        _ ≤ (j + 1) * (l.choose 2) ^ j * (2 * l.choose 2) := by
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ih) h2c
        _ = (2 * j + 2) * (l.choose 2) ^ (j + 1) := by rw [pow_succ]; ring
        _ ≤ (2 * j + 1) * (2 * j + 2) * (l.choose 2) ^ (j + 1) := by
              have hle1 : 1 ≤ 2 * j + 1 := by omega
              have := Nat.mul_le_mul_right ((2 * j + 2) * (l.choose 2) ^ (j + 1)) hle1
              simpa [mul_assoc] using this
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma fact_mul_coeff_PPoly_pow_le (k l m : ℕ) :
    m.factorial * ((PPoly l) ^ k).coeff m ≤ (k * l.choose 2) ^ m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, coeff_one, zero_mul]
    cases m with
    | zero => simp
    | succ m => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((PPoly l) ^ k).coeff a * (PPoly l).coeff b),
      Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        m.factorial * (((PPoly l) ^ k).coeff j * (PPoly l).coeff (m - j)) ≤
          m.choose j * (k * l.choose 2) ^ j * (l.choose 2) ^ (m - j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfac : m.factorial = m.choose j * j.factorial * (m - j).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial hjm
        omega
      rw [hfac, coeff_PPoly]
      calc m.choose j * j.factorial * (m - j).factorial *
              (((PPoly l) ^ k).coeff j * l.choose (2 * (m - j)))
          = m.choose j * (j.factorial * ((PPoly l) ^ k).coeff j) *
              ((m - j).factorial * l.choose (2 * (m - j))) := by ring
        _ ≤ m.choose j * (k * l.choose 2) ^ j * (l.choose 2) ^ (m - j) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (ih j)) (fact_mul_choose_two_mul_le l (m - j))
    calc ∑ j ∈ Finset.range (m + 1),
            m.factorial * (((PPoly l) ^ k).coeff j * (PPoly l).coeff (m - j))
        ≤ ∑ j ∈ Finset.range (m + 1),
            m.choose j * (k * l.choose 2) ^ j * (l.choose 2) ^ (m - j) :=
          Finset.sum_le_sum hstep
      _ = (k * l.choose 2 + l.choose 2) ^ m := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by simp only [Nat.cast_id]; ring
      _ = ((k + 1) * l.choose 2) ^ m := by ring_nf

lemma coeff_PPoly_pow_ge_2col (k l m : ℕ) (hm : 2 ≤ m) :
    let a := m / 2
    let b := m - a
    let mult := if a = b then l.choose 2 else 2 * l.choose 2
    mult * k.choose (2 * a) * k.choose (2 * b) ≤ ((PPoly k) ^ l).coeff m := by
  intro a b mult
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hb1 : 1 ≤ b := by dsimp [a, b]; omega
  have hab : a + b = m := by dsimp [a, b]; omega
  rw [coeff_PPoly_pow_eq_sum_posComps]
  have h2mem : 2 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  calc mult * k.choose (2 * a) * k.choose (2 * b)
      ≤ l.choose 2 * ∑ c ∈ posComps 2 m, ∏ j : Fin 2, k.choose (2 * c j) := by
        let c1 : Fin 2 → ℕ := ![a, b]
        let c2 : Fin 2 → ℕ := ![b, a]
        have hc1 : c1 ∈ posComps 2 m := by
          simp only [posComps, mem_filter, Fintype.mem_piFinset, mem_Icc, Fin.sum_univ_two, c1,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          refine ⟨fun j => ?_, hab⟩
          fin_cases j <;> dsimp <;> omega
        have hc2 : c2 ∈ posComps 2 m := by
          simp only [posComps, mem_filter, Fintype.mem_piFinset, mem_Icc, Fin.sum_univ_two, c2,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          refine ⟨fun j => ?_, by omega⟩
          fin_cases j <;> dsimp <;> omega
        have hval1 : ∏ j : Fin 2, k.choose (2 * c1 j) = k.choose (2 * a) * k.choose (2 * b) := by
          simp [Fin.prod_univ_two, c1]
        have hval2 : ∏ j : Fin 2, k.choose (2 * c2 j) = k.choose (2 * a) * k.choose (2 * b) := by
          simp [Fin.prod_univ_two, c2, mul_comm]
        dsimp only [mult]
        split_ifs with hEq
        · rw [mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          rw [← hval1]
          exact Finset.single_le_sum (f := fun c : Fin 2 → ℕ => ∏ j : Fin 2, k.choose (2 * c j))
            (fun _ _ => Nat.zero_le _) hc1
        · have hne : c1 ≠ c2 := by
            intro h
            have h0 := congr_fun h 0
            simp [c1, c2] at h0
            exact hEq h0
          have hsub : ({c1, c2} : Finset (Fin 2 → ℕ)) ⊆ posComps 2 m := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum2 : 2 * (k.choose (2 * a) * k.choose (2 * b)) ≤
              ∑ c ∈ posComps 2 m, ∏ j : Fin 2, k.choose (2 * c j) := by
            calc 2 * (k.choose (2 * a) * k.choose (2 * b))
                = (∏ j : Fin 2, k.choose (2 * c1 j)) + (∏ j : Fin 2, k.choose (2 * c2 j)) := by
                    rw [hval1, hval2]; ring
              _ = ∑ c ∈ ({c1, c2} : Finset (Fin 2 → ℕ)), ∏ j : Fin 2, k.choose (2 * c j) := by
                    rw [Finset.sum_pair hne]
              _ ≤ ∑ c ∈ posComps 2 m, ∏ j : Fin 2, k.choose (2 * c j) :=
                    Finset.sum_le_sum_of_subset hsub
          calc 2 * l.choose 2 * k.choose (2 * a) * k.choose (2 * b)
              = l.choose 2 * (2 * (k.choose (2 * a) * k.choose (2 * b))) := by ring
            _ ≤ l.choose 2 * ∑ c ∈ posComps 2 m, ∏ j : Fin 2, k.choose (2 * c j) :=
                Nat.mul_le_mul_left _ hsum2
    _ ≤ ∑ t ∈ Finset.range (m + 1),
          l.choose t * ∑ c ∈ posComps t m, ∏ j : Fin t, k.choose (2 * c j) :=
        Finset.single_le_sum
          (f := fun t => l.choose t * ∑ c ∈ posComps t m, ∏ j : Fin t, k.choose (2 * c j))
          (fun _ _ => Nat.zero_le _) h2mem

lemma main_2col_exact {k l m : ℕ} (hm : 2 ≤ m)
    (h : let a := m / 2
         let b := m - a
         let mult := if a = b then l.choose 2 else 2 * l.choose 2
         (k * l.choose 2) ^ m ≤ m.factorial * mult * k.choose (2 * a) * k.choose (2 * b)) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  rw [card_A_eq_coeff_PPoly_pow, card_B_eq_coeff_PPoly_pow]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos m)
  have h1 := fact_mul_coeff_PPoly_pow_le k l m
  have h2 := coeff_PPoly_pow_ge_2col k l m hm
  dsimp only at h h2
  calc m.factorial * ((PPoly l) ^ k).coeff m
      ≤ (k * l.choose 2) ^ m := h1
    _ ≤ m.factorial * ((if m / 2 = m - m / 2 then l.choose 2 else 2 * l.choose 2) *
          k.choose (2 * (m / 2)) * k.choose (2 * (m - m / 2))) := by
        simpa [mul_assoc] using h
    _ ≤ m.factorial * ((PPoly k) ^ l).coeff m := Nat.mul_le_mul_left _ h2

-- Stirling bounds in clean form using Mathlib's Stirling module
lemma factorial_ge_stirling (n : ℕ) :
    Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) :=
  Stirling.le_factorial_stirling n

lemma factorial_le_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    cases n with
    | zero => omega
    | succ m =>
      have := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
      simpa [Function.comp] using this
  rw [Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hden : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hmul : (n.factorial : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
    (div_le_iff₀ hden).mp hanti
  have hsq : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsq] at hmul
  have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  calc (n.factorial : ℝ)
      ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := hmul
    _ = Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by field_simp

lemma pow_two_parts_le (m : ℕ) (hm : 4 ≤ m) :
    let a := m / 2
    let b := m - a
    ((2 * a : ℕ) : ℝ) ^ (2 * a) * ((2 * b : ℕ) : ℝ) ^ (2 * b) ≤
      (25 / 16 : ℝ) * (m : ℝ) ^ (2 * m) := by
  intro a b
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have ha : 2 * a = m := by dsimp [a]; omega
    have hb : 2 * b = m := by dsimp [a, b]; omega
    rw [ha, hb, ← pow_add, ← two_mul]
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) ^ (2 * m) := by positivity
    linarith
  · have ha : 2 * a = m - 1 := by dsimp [a]; omega
    have hb : 2 * b = m + 1 := by dsimp [a, b]; omega
    rw [ha, hb]
    have hcast1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hcast2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    have h1 : ((m : ℝ) - 1) ^ (m - 1) * ((m : ℝ) + 1) ^ (m + 1) =
        (((m : ℝ) ^ 2 - 1) ^ (m - 1)) * ((m : ℝ) + 1) ^ 2 := by
      have hpow : ((m : ℝ) + 1) ^ (m + 1) = ((m : ℝ) + 1) ^ (m - 1) * ((m : ℝ) + 1) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc, ← mul_pow]
      congr 2; ring
    rw [h1]
    have hle1 : ((m : ℝ) ^ 2 - 1) ^ (m - 1) ≤ ((m : ℝ) ^ 2) ^ (m - 1) := by
      gcongr
      · have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      · linarith
    have hle2 : ((m : ℝ) + 1) ^ 2 ≤ (25 / 16 : ℝ) * (m : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hpowm : ((m : ℝ) ^ 2) ^ (m - 1) * (m : ℝ) ^ 2 = (m : ℝ) ^ (2 * m) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    calc (((m : ℝ) ^ 2 - 1) ^ (m - 1)) * ((m : ℝ) + 1) ^ 2
        ≤ ((m : ℝ) ^ 2) ^ (m - 1) * ((25 / 16 : ℝ) * (m : ℝ) ^ 2) :=
          mul_le_mul hle1 hle2 (by positivity) (by positivity)
      _ = (25 / 16 : ℝ) * (((m : ℝ) ^ 2) ^ (m - 1) * (m : ℝ) ^ 2) := by ring
      _ = (25 / 16 : ℝ) * (m : ℝ) ^ (2 * m) := by rw [hpowm]

lemma descFactorial_ge_pow_sub (k r : ℕ) (hr : r ≤ k) :
    ((k - r + 1 : ℕ) : ℝ) ^ r ≤ (k.descFactorial r : ℝ) := by
  rw [descFactorial_eq_prod_range, Nat.cast_prod]
  calc ((k - r + 1 : ℕ) : ℝ) ^ r
      = ∏ _j ∈ Finset.range r, ((k - r + 1 : ℕ) : ℝ) := by simp
    _ ≤ ∏ j ∈ Finset.range r, ((k - j : ℕ) : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
        have hjlt : j < r := Finset.mem_range.mp hj
        exact_mod_cast (by omega : k - r + 1 ≤ k - j)

lemma four_thirds_pow_div_sqrt_ge (m : ℕ) (hm : 4 ≤ m) :
    (1 : ℝ) ≤ (120 / 185 : ℝ) * (4 / 3 : ℝ) ^ m / Real.sqrt m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hrt4 : Real.sqrt (4 : ℕ) = 2 := by norm_num
    rw [hrt4]; norm_num
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hstep : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3), ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; nlinarith
    have hsqpos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hsqpos]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (m : ℝ))] at ih
    calc 1 * Real.sqrt ((m + 1 : ℕ) : ℝ)
        ≤ (4 / 3 : ℝ) * Real.sqrt (m : ℝ) := by linarith
      _ ≤ (4 / 3 : ℝ) * ((120 / 185 : ℝ) * (4 / 3 : ℝ) ^ m) := by
          gcongr; linarith
      _ = (120 / 185 : ℝ) * (4 / 3 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

lemma main_2col_symbolic {k l m : ℕ} (hl : 3 ≤ l) (hk : 18 ≤ k) (hm : 4 ≤ m)
    (hm_k : 3 * m ≤ k) (hcond : 10 * l.choose 2 * m ≤ 9 * k) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  apply main_2col_exact (by omega)
  dsimp only
  set a := m / 2
  set b := m - a
  set c2 := l.choose 2
  have hc2_ge : 3 ≤ c2 := by
    have h := Nat.choose_le_choose 2 hl
    simpa [c2] using h
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : 2 * a + 2 * b = 2 * m := by omega
  have h2b_le_k : 2 * b ≤ k := by omega
  have h2a_le_k : 2 * a ≤ k := by omega
  have hmult_ge : c2 ≤ if a = b then c2 else 2 * c2 := by split_ifs <;> omega
  suffices hreal : ((k * c2 : ℕ) : ℝ) ^ m ≤
      (m.factorial : ℝ) * (c2 : ℝ) * (k.choose (2 * a) : ℝ) * (k.choose (2 * b) : ℝ) by
    have hnat : (k * c2) ^ m ≤ m.factorial * c2 * k.choose (2 * a) * k.choose (2 * b) := by
      exact_mod_cast hreal
    calc (k * c2) ^ m
        ≤ m.factorial * c2 * k.choose (2 * a) * k.choose (2 * b) := hnat
      _ ≤ m.factorial * (if a = b then c2 else 2 * c2) * k.choose (2 * a) * k.choose (2 * b) := by
          gcongr
  have he_lo : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpi_lo : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hrt2pi : (2.5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hm_fac : Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) :=
    factorial_ge_stirling m
  have h2a_fac : ((2 * a).factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (2 * a : ℕ) * (((2 * a : ℕ) : ℝ) / Real.exp 1) ^ (2 * a) :=
    factorial_le_stirling (2 * a) (by omega)
  have h2b_fac : ((2 * b).factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (2 * b : ℕ) * (((2 * b : ℕ) : ℝ) / Real.exp 1) ^ (2 * b) :=
    factorial_le_stirling (2 * b) (by omega)
  have hrt_ab : Real.sqrt (2 * a : ℕ) * Real.sqrt (2 * b : ℕ) ≤ (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_le_left (by positivity)]
    have hsumR : ((2 * a : ℕ) : ℝ) + ((2 * b : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hab
    nlinarith [sq_nonneg (((2 * a : ℕ) : ℝ) - ((2 * b : ℕ) : ℝ))]
  have hprod_fac : ((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ) ≤
      (Real.exp 1) ^ 2 * (m : ℝ) * (25 / 16 : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
    have hpow := pow_two_parts_le m hm
    have hdiv : (((2 * a : ℕ) : ℝ) / Real.exp 1) ^ (2 * a) *
        (((2 * b : ℕ) : ℝ) / Real.exp 1) ^ (2 * b) =
        (((2 * a : ℕ) : ℝ) ^ (2 * a) * ((2 * b : ℕ) : ℝ) ^ (2 * b)) / (Real.exp 1) ^ (2 * m) := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, hab]
    calc ((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ)
        ≤ (Real.exp 1 * Real.sqrt (2 * a : ℕ) * (((2 * a : ℕ) : ℝ) / Real.exp 1) ^ (2 * a)) *
            (Real.exp 1 * Real.sqrt (2 * b : ℕ) * (((2 * b : ℕ) : ℝ) / Real.exp 1) ^ (2 * b)) :=
          mul_le_mul h2a_fac h2b_fac (by positivity) (by positivity)
      _ = (Real.exp 1) ^ 2 * (Real.sqrt (2 * a : ℕ) * Real.sqrt (2 * b : ℕ)) *
            ((((2 * a : ℕ) : ℝ) ^ (2 * a) * ((2 * b : ℕ) : ℝ) ^ (2 * b)) / (Real.exp 1) ^ (2 * m)) := by
          rw [← hdiv]; ring
      _ ≤ (Real.exp 1) ^ 2 * (m : ℝ) * (((25 / 16 : ℝ) * (m : ℝ) ^ (2 * m)) / (Real.exp 1) ^ (2 * m)) := by
          gcongr
      _ = (Real.exp 1) ^ 2 * (m : ℝ) * (25 / 16 : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
          rw [div_pow]; ring
  have hdesc_a : ((k - m : ℕ) : ℝ) ^ (2 * a) ≤ (k.descFactorial (2 * a) : ℝ) := by
    calc ((k - m : ℕ) : ℝ) ^ (2 * a)
        ≤ ((k - 2 * a + 1 : ℕ) : ℝ) ^ (2 * a) := by
          gcongr; exact_mod_cast (by omega : k - m ≤ k - 2 * a + 1)
      _ ≤ (k.descFactorial (2 * a) : ℝ) := descFactorial_ge_pow_sub k (2 * a) h2a_le_k
  have hdesc_b : ((k - m : ℕ) : ℝ) ^ (2 * b) ≤ (k.descFactorial (2 * b) : ℝ) := by
    calc ((k - m : ℕ) : ℝ) ^ (2 * b)
        ≤ ((k - 2 * b + 1 : ℕ) : ℝ) ^ (2 * b) := by
          gcongr; exact_mod_cast (by omega : k - m ≤ k - 2 * b + 1)
      _ ≤ (k.descFactorial (2 * b) : ℝ) := descFactorial_ge_pow_sub k (2 * b) h2b_le_k
  have hdesc_ab : ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m) ≤
      (k.descFactorial (2 * a) : ℝ) * (k.descFactorial (2 * b) : ℝ) := by
    have hkm : (2 / 3 : ℝ) * (k : ℝ) ≤ ((k - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : 3 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_k
      linarith
    calc ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m)
        ≤ ((k - m : ℕ) : ℝ) ^ (2 * m) := by gcongr
      _ = ((k - m : ℕ) : ℝ) ^ (2 * a) * ((k - m : ℕ) : ℝ) ^ (2 * b) := by rw [← pow_add, hab]
      _ ≤ (k.descFactorial (2 * a) : ℝ) * (k.descFactorial (2 * b) : ℝ) :=
          mul_le_mul hdesc_a hdesc_b (by positivity) (by positivity)
  have hch_ab : ((k.choose (2 * a) : ℝ) * (k.choose (2 * b) : ℝ)) *
      (((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ)) =
      (k.descFactorial (2 * a) : ℝ) * (k.descFactorial (2 * b) : ℝ) := by
    have ha' : (k.choose (2 * a) : ℝ) * ((2 * a).factorial : ℝ) = (k.descFactorial (2 * a) : ℝ) := by
      exact_mod_cast choose_mul_fact_eq_desc k (2 * a)
    have hb' : (k.choose (2 * b) : ℝ) * ((2 * b).factorial : ℝ) = (k.descFactorial (2 * b) : ℝ) := by
      exact_mod_cast choose_mul_fact_eq_desc k (2 * b)
    linarith [congr_arg₂ (· * ·) ha' hb']
  have hbase : (4 / 3 : ℝ) * ((k : ℝ) * (c2 : ℝ)) * ((m : ℝ) / Real.exp 1) ≤
      ((2 / 3 : ℝ) * (k : ℝ)) ^ 2 := by
    have hc2m : (c2 : ℝ) * (m : ℝ) ≤ (9 / 10 : ℝ) * (k : ℝ) := by
      have : 10 * (c2 : ℝ) * (m : ℝ) ≤ 9 * (k : ℝ) := by exact_mod_cast hcond
      linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have heinv : 1 / Real.exp 1 ≤ 1 / (2.718 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (le_of_lt he_lo)
    calc (4 / 3 : ℝ) * ((k : ℝ) * (c2 : ℝ)) * ((m : ℝ) / Real.exp 1)
        = (4 / 3 : ℝ) * (k : ℝ) * ((c2 : ℝ) * (m : ℝ)) * (1 / Real.exp 1) := by ring
      _ ≤ (4 / 3 : ℝ) * (k : ℝ) * ((9 / 10 : ℝ) * (k : ℝ)) * (1 / (2.718 : ℝ)) := by
          gcongr
      _ ≤ ((2 / 3 : ℝ) * (k : ℝ)) ^ 2 := by nlinarith
  have hpow_base : ((4 / 3 : ℝ) ^ m) * (((k : ℝ) * (c2 : ℝ)) ^ m) * ((m : ℝ) / Real.exp 1) ^ m ≤
      ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m) := by
    calc ((4 / 3 : ℝ) ^ m) * (((k : ℝ) * (c2 : ℝ)) ^ m) * ((m : ℝ) / Real.exp 1) ^ m
        = ((4 / 3 : ℝ) * ((k : ℝ) * (c2 : ℝ)) * ((m : ℝ) / Real.exp 1)) ^ m := by
            rw [← mul_pow, ← mul_pow]
      _ ≤ (((2 / 3 : ℝ) * (k : ℝ)) ^ 2) ^ m := by gcongr
      _ = ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m) := by rw [← pow_mul]
  have hpref : (Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (120 / 185 : ℝ) ≤
      Real.sqrt (2 * Real.pi) * (c2 : ℝ) := by
    have hc2r : (3 : ℝ) ≤ (c2 : ℝ) := by exact_mod_cast hc2_ge
    have he2 : (Real.exp 1) ^ 2 ≤ (7.4 : ℝ) := by nlinarith
    nlinarith
  have hfac_pos : (0 : ℝ) < ((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hfac_pos
  have hmain := four_thirds_pow_div_sqrt_ge m hm
  have hrtm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := by positivity
  have hmain' : Real.sqrt (m : ℝ) ≤ (120 / 185 : ℝ) * (4 / 3 : ℝ) ^ m := by
    rwa [le_div_iff₀ hrtm_pos, one_mul] at hmain
  have hrt2pim : Real.sqrt (2 * Real.pi * (m : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hstep1 : (((k * c2 : ℕ) : ℝ) ^ m) * (((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ)) ≤
      (Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (m : ℝ) *
        ((((k : ℝ) * (c2 : ℝ)) ^ m) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by
    push_cast
    calc ((k : ℝ) * (c2 : ℝ)) ^ m * (((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ))
        ≤ ((k : ℝ) * (c2 : ℝ)) ^ m *
            ((Real.exp 1) ^ 2 * (m : ℝ) * (25 / 16 : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hprod_fac (by positivity)
      _ = (Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (m : ℝ) *
            ((((k : ℝ) * (c2 : ℝ)) ^ m) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by ring
  have hstep2 : (Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (m : ℝ) *
        ((((k : ℝ) * (c2 : ℝ)) ^ m) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) ≤
      Real.sqrt (2 * Real.pi * (m : ℝ)) * (c2 : ℝ) * ((m : ℝ) / Real.exp 1) ^ m *
        ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m) := by
    rw [hrt2pim]
    have hsplit : ((m : ℝ) / Real.exp 1) ^ (2 * m) =
        ((m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ m := by
      rw [← pow_add, ← two_mul]
    have hmsq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    calc (Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (m : ℝ) *
            ((((k : ℝ) * (c2 : ℝ)) ^ m) * ((m : ℝ) / Real.exp 1) ^ (2 * m))
        = (Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
            (((k : ℝ) * (c2 : ℝ)) ^ m * (((m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ m)) := by
          rw [← hmsq, hsplit]
      _ ≤ (Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (Real.sqrt (m : ℝ) * ((120 / 185 : ℝ) * (4 / 3 : ℝ) ^ m)) *
            (((k : ℝ) * (c2 : ℝ)) ^ m * (((m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ m)) := by
          gcongr
      _ = ((Real.exp 1) ^ 2 * (25 / 16 : ℝ) * (120 / 185 : ℝ)) * Real.sqrt (m : ℝ) *
            ((m : ℝ) / Real.exp 1) ^ m *
            (((4 / 3 : ℝ) ^ m) * (((k : ℝ) * (c2 : ℝ)) ^ m) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi) * (c2 : ℝ)) * Real.sqrt (m : ℝ) *
            ((m : ℝ) / Real.exp 1) ^ m * ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m) := by
          gcongr
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) * (c2 : ℝ) * ((m : ℝ) / Real.exp 1) ^ m *
            ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m) := by ring
  calc (((k * c2 : ℕ) : ℝ) ^ m) * (((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ))
      ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) * (c2 : ℝ) * ((m : ℝ) / Real.exp 1) ^ m *
          ((2 / 3 : ℝ) * (k : ℝ)) ^ (2 * m) := le_trans hstep1 hstep2
    _ ≤ (m.factorial : ℝ) * (c2 : ℝ) *
          ((k.descFactorial (2 * a) : ℝ) * (k.descFactorial (2 * b) : ℝ)) := by
        have h1 : Real.sqrt (2 * Real.pi * (m : ℝ)) * (c2 : ℝ) * ((m : ℝ) / Real.exp 1) ^ m =
            (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) * (c2 : ℝ) := by ring
        rw [h1]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hm_fac (by positivity)) hdesc_ab
          (by positivity) (by positivity)
    _ = (m.factorial : ℝ) * (c2 : ℝ) * (k.choose (2 * a) : ℝ) * (k.choose (2 * b) : ℝ) *
          (((2 * a).factorial : ℝ) * ((2 * b).factorial : ℝ)) := by
        rw [← hch_ab]; ring

/-! ## Section 3: Krawtchouk polynomials, MacWilliams, Parseval, and Riccati positivity -/

noncomputable def Kraw (N i t : ℕ) : ℝ :=
  (((1 + Polynomial.X : Polynomial ℝ) ^ (N - t) * (1 - Polynomial.X) ^ t)).coeff i

noncomputable def phi (N i t : ℕ) : ℝ :=
  Kraw N i t / (N.choose i : ℝ)

lemma card_A_eq_macwilliams (k l i : ℕ) :
    ((OMA.S_mo_418507.A k l i).card : ℝ) =
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * Kraw (k * l) i (r * l)) / (2 : ℝ) ^ k := by
  have hpoly : ((2 : Polynomial ℝ) ^ k) * (EPolyR l) ^ k =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (k.choose r : ℝ) *
          ((1 + Polynomial.X : Polynomial ℝ) ^ (k * l - r * l) * (1 - Polynomial.X) ^ (r * l)) := by
    rw [← mul_pow, two_mul_EPolyR, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hmul1 : ((1 - Polynomial.X : Polynomial ℝ) ^ l) ^ r = (1 - Polynomial.X) ^ (r * l) := by
      rw [← pow_mul, mul_comm]
    have hmul2 : ((1 + Polynomial.X : Polynomial ℝ) ^ l) ^ (k - r) =
        (1 + Polynomial.X) ^ (k * l - r * l) := by
      rw [← pow_mul, mul_comm, Nat.mul_sub_right_distrib]
    rw [hmul1, hmul2]
    have hC : (k.choose r : Polynomial ℝ) = Polynomial.C (k.choose r : ℝ) := by simp
    rw [hC]
    ring
  have hcoeff := congr_arg (fun p : Polynomial ℝ => p.coeff i) hpoly
  have hC2 : (2 : Polynomial ℝ) ^ k = Polynomial.C ((2 : ℝ) ^ k) := by rw [map_pow]; rfl
  rw [hC2, coeff_C_mul, coeff_EPolyR_pow, ← card_A_eq_coeff_EPoly_pow, finsetSum_coeff] at hcoeff
  have hrhs : ∑ r ∈ Finset.range (k + 1),
      (Polynomial.C (k.choose r : ℝ) *
        ((1 + Polynomial.X : Polynomial ℝ) ^ (k * l - r * l) * (1 - Polynomial.X) ^ (r * l))).coeff i =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * Kraw (k * l) i (r * l) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul]; rfl
  rw [hrhs] at hcoeff
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [eq_div_iff h2pos.ne', mul_comm]
  exact hcoeff

lemma card_B_eq_macwilliams (k l i : ℕ) :
    ((OMA.S_mo_418507.B k l i).card : ℝ) =
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * Kraw (k * l) i (s * k)) / (2 : ℝ) ^ l := by
  rw [card_B_eq_card_A_swap, card_A_eq_macwilliams, mul_comm l k]

lemma prod_one_add_X_sign (N : ℕ) (T : Finset (Fin N)) :
    (∏ x : Fin N, (1 + Polynomial.C (if x ∈ T then (-1 : ℝ) else 1) * Polynomial.X)) =
      (1 + Polynomial.X : Polynomial ℝ) ^ (N - T.card) * (1 - Polynomial.X) ^ T.card := by
  have hsplit : (Finset.univ : Finset (Fin N)) = (Finset.univ \ T) ∪ T := by
    ext x; simp
  have hdisj : Disjoint (Finset.univ \ T) T := disjoint_sdiff_self_left
  conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ x ∈ Finset.univ \ T, (1 + Polynomial.C (if x ∈ T then (-1 : ℝ) else 1) * Polynomial.X) =
      (1 + Polynomial.X : Polynomial ℝ) ^ (N - T.card) := by
    have hcongr : ∀ x ∈ Finset.univ \ T,
        (1 + Polynomial.C (if x ∈ T then (-1 : ℝ) else 1) * Polynomial.X) = 1 + Polynomial.X := by
      intro x hx
      have hxT : x ∉ T := (mem_sdiff.mp hx).2
      simp [hxT]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ x ∈ T, (1 + Polynomial.C (if x ∈ T then (-1 : ℝ) else 1) * Polynomial.X) =
      (1 - Polynomial.X : Polynomial ℝ) ^ T.card := by
    have hcongr : ∀ x ∈ T,
        (1 + Polynomial.C (if x ∈ T then (-1 : ℝ) else 1) * Polynomial.X) = 1 - Polynomial.X := by
      intro x hx
      simp [hx, sub_eq_add_neg]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [h1, h2]

lemma Kraw_eq_sum_powersetCard (N i : ℕ) (T : Finset (Fin N)) :
    Kraw N i T.card =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard i, (-1 : ℝ) ^ (S ∩ T).card := by
  unfold Kraw
  rw [← prod_one_add_X_sign N T, Finset.prod_add]
  rw [finsetSum_coeff]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powerset,
      ((∏ _x ∈ S, (1 : Polynomial ℝ)) *
        ∏ x ∈ Finset.univ \ S, (Polynomial.C (if x ∈ T then (-1 : ℝ) else 1) * Polynomial.X)).coeff i =
      if (Finset.univ \ S).card = i then (-1 : ℝ) ^ ((Finset.univ \ S) ∩ T).card else 0 := by
    intro S _
    rw [Finset.prod_const_one, one_mul, Finset.prod_mul_distrib, Finset.prod_const]
    have hprodC : (∏ x ∈ Finset.univ \ S, Polynomial.C (if x ∈ T then (-1 : ℝ) else 1)) =
        Polynomial.C ((-1 : ℝ) ^ ((Finset.univ \ S) ∩ T).card) := by
      rw [← map_prod]
      congr 1
      have hsp : Finset.univ \ S = ((Finset.univ \ S) ∩ T) ∪ ((Finset.univ \ S) \ T) := by
        ext x; simp; tauto
      have hdj : Disjoint ((Finset.univ \ S) ∩ T) ((Finset.univ \ S) \ T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2
        exact hx2.2 hx1.2
      conv_lhs => rw [hsp, Finset.prod_union hdj]
      have hA : ∏ x ∈ (Finset.univ \ S) ∩ T, (if x ∈ T then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ ((Finset.univ \ S) ∩ T).card := by
        rw [Finset.prod_congr rfl (fun x hx => if_pos (mem_inter.mp hx).2), Finset.prod_const]
      have hB : ∏ x ∈ (Finset.univ \ S) \ T, (if x ∈ T then (-1 : ℝ) else 1) = 1 := by
        rw [Finset.prod_congr rfl (fun x hx => if_neg (mem_sdiff.mp hx).2), Finset.prod_const_one]
      rw [hA, hB, mul_one]
    rw [hprodC, coeff_C_mul, coeff_X_pow]
    by_cases h : (Finset.univ \ S).card = i
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hcomp : ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
      (if (Finset.univ \ S).card = i then (-1 : ℝ) ^ ((Finset.univ \ S) ∩ T).card else 0) =
      ∑ U ∈ (Finset.univ : Finset (Fin N)).powerset,
        (if U.card = i then (-1 : ℝ) ^ (U ∩ T).card else 0) := by
    refine Finset.sum_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_ ?_
    · intro S _; exact mem_powerset.mpr (subset_univ _)
    · intro S1 _ S2 _ hEq
      ext x
      have hx := Finset.ext_iff.mp hEq x
      simp only [mem_sdiff, mem_univ, true_and] at hx
      tauto
    · intro U _
      refine ⟨Finset.univ \ U, mem_powerset.mpr (subset_univ _), ?_⟩
      ext x; simp
    · intro S _; rfl
  rw [hcomp, ← Finset.sum_filter]
  congr 1
  ext U
  simp [mem_powersetCard]

lemma abs_Kraw_le_choose (N i t : ℕ) (ht : t ≤ N) :
    |Kraw N i t| ≤ (N.choose i : ℝ) := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N), T.card = t := by
    have hne : ((Finset.univ : Finset (Fin N)).powersetCard t).Nonempty := by
      rw [Finset.powersetCard_nonempty]
      simpa using ht
    obtain ⟨T, hT⟩ := hne
    exact ⟨T, (mem_powersetCard.mp hT).2⟩
  rw [← hT, Kraw_eq_sum_powersetCard]
  calc |∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard i, (-1 : ℝ) ^ (S ∩ T).card|
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard i, |(-1 : ℝ) ^ (S ∩ T).card| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard i, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun S _ => by rw [abs_pow, abs_neg, abs_one, one_pow]
    _ = (N.choose i : ℝ) := by
        simp [Finset.card_powersetCard]

lemma parseval_Kraw (N i : ℕ) :
    ∑ t ∈ Finset.range (N + 1), (N.choose t : ℝ) * (Kraw N i t) ^ 2 =
      (2 : ℝ) ^ N * (N.choose i : ℝ) := by
  have hfib : ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset, (Kraw N i T.card) ^ 2 =
      ∑ t ∈ Finset.range (N + 1), (N.choose t : ℝ) * (Kraw N i t) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N + 1)) (g := Finset.card)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hfilt : (Finset.univ : Finset (Fin N)).powerset.filter (fun T => T.card = t) =
          (Finset.univ : Finset (Fin N)).powersetCard t := by
        ext T; simp [mem_powersetCard]
      rw [hfilt]
      calc ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t, (Kraw N i T.card) ^ 2
          = ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard t, (Kraw N i t) ^ 2 :=
            Finset.sum_congr rfl (fun T hT => by rw [(mem_powersetCard.mp hT).2])
        _ = (N.choose t : ℝ) * (Kraw N i t) ^ 2 := by
            simp [Finset.card_powersetCard]
    · intro T _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T))
  rw [← hfib]
  simp_rw [Kraw_eq_sum_powersetCard, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ S1 ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset,
        ∑ S2 ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
          (-1 : ℝ) ^ (S1 ∩ T).card * (-1 : ℝ) ^ (S2 ∩ T).card =
      ∑ S1 ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
        ∑ S2 ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset,
            (-1 : ℝ) ^ (S1 ∩ T).card * (-1 : ℝ) ^ (S2 ∩ T).card := by
    refine Finset.sum_congr rfl fun S1 _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ S1 S2 : Finset (Fin N),
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset,
        (-1 : ℝ) ^ (S1 ∩ T).card * (-1 : ℝ) ^ (S2 ∩ T).card =
      if S1 = S2 then (2 : ℝ) ^ N else 0 := by
    intro S1 S2
    let c : Fin N → ℝ := fun x => (if x ∈ S1 then (-1 : ℝ) else 1) * (if x ∈ S2 then (-1 : ℝ) else 1)
    have hprodT : ∀ T : Finset (Fin N),
        (-1 : ℝ) ^ (S1 ∩ T).card * (-1 : ℝ) ^ (S2 ∩ T).card = ∏ x ∈ T, c x := by
      intro T
      have h1 : ∀ S : Finset (Fin N), (-1 : ℝ) ^ (S ∩ T).card = ∏ x ∈ T, (if x ∈ S then (-1 : ℝ) else 1) := by
        intro S
        have hsp : T = (S ∩ T) ∪ (T \ S) := by ext x; simp; tauto
        have hdj : Disjoint (S ∩ T) (T \ S) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [mem_inter, mem_sdiff] at h1 h2; exact h2.2 h1.1
        conv_rhs => rw [hsp, Finset.prod_union hdj]
        have hA : ∏ x ∈ S ∩ T, (if x ∈ S then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (S ∩ T).card := by
          rw [Finset.prod_congr rfl (fun x hx => if_pos (mem_inter.mp hx).1), Finset.prod_const]
        have hB : ∏ x ∈ T \ S, (if x ∈ S then (-1 : ℝ) else 1) = 1 := by
          rw [Finset.prod_congr rfl (fun x hx => if_neg (mem_sdiff.mp hx).2), Finset.prod_const_one]
        rw [hA, hB, mul_one]
      rw [h1 S1, h1 S2, ← Finset.prod_mul_distrib]
    simp_rw [hprodT]
    have hsum_pow : ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset, ∏ x ∈ T, c x =
        ∏ x : Fin N, (1 + c x) := by
      rw [Finset.prod_add]
      refine Finset.sum_bij (fun T _ => Finset.univ \ T) ?_ ?_ ?_ ?_
      · intro T _; exact mem_powerset.mpr (subset_univ _)
      · intro T1 _ T2 _ hEq
        ext x
        have hx := Finset.ext_iff.mp hEq x
        simp only [mem_sdiff, mem_univ, true_and] at hx; tauto
      · intro U _; refine ⟨Finset.univ \ U, mem_powerset.mpr (subset_univ _), by ext x; simp⟩
      · intro T _
        rw [Finset.prod_const_one, one_mul]
        have hss : Finset.univ \ (Finset.univ \ T) = T := by ext x; simp
        rw [hss]
    rw [hsum_pow]
    by_cases hEq : S1 = S2
    · subst hEq
      rw [if_pos rfl]
      have hall : ∀ x : Fin N, (1 : ℝ) + c x = 2 := by
        intro x; dsimp only [c]; split_ifs <;> norm_num
      simp_rw [hall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hEq]
      have hex : ∃ x : Fin N, (x ∈ S1 ∧ x ∉ S2) ∨ (x ∉ S1 ∧ x ∈ S2) := by
        by_contra hall
        push Not at hall
        apply hEq; ext x
        specialize hall x
        tauto
      rcases hex with ⟨x0, hx0⟩
      refine Finset.prod_eq_zero (mem_univ x0) ?_
      dsimp only [c]
      rcases hx0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  simp_rw [hinner]
  have hdiag : ∀ S1 ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
      ∑ S2 ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
        (if S1 = S2 then (2 : ℝ) ^ N else 0) = (2 : ℝ) ^ N := by
    intro S1 hS1
    rw [Finset.sum_ite_eq, if_pos hS1]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma Kraw_zero (N i : ℕ) : Kraw N i 0 = (N.choose i : ℝ) := by
  have h := Kraw_eq_sum_powersetCard N i (∅ : Finset (Fin N))
  simp only [card_empty, inter_empty, pow_zero, sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

lemma phi_zero {N i : ℕ} (hi : i ≤ N) : phi N i 0 = 1 := by
  unfold phi
  rw [Kraw_zero]
  have hpos : (0 : ℝ) < (N.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos hi
  exact div_self hpos.ne'

lemma Kraw_symm (N m t : ℕ) (ht : t ≤ N) :
    Kraw N (2 * m) (N - t) = Kraw N (2 * m) t := by
  unfold Kraw
  rw [Nat.sub_sub_self ht]
  have hcomp : (((1 + Polynomial.X : Polynomial ℝ) ^ t * (1 - Polynomial.X) ^ (N - t)).comp
      (-Polynomial.X)) = (1 + Polynomial.X) ^ (N - t) * (1 - Polynomial.X) ^ t := by
    simp only [mul_comp, pow_comp, add_comp, sub_comp, one_comp, X_comp, sub_neg_eq_add]
    rw [mul_comm, sub_eq_add_neg]
  have hcoeff_neg : ∀ (P : Polynomial ℝ) (d : ℕ),
      (P.comp (-Polynomial.X)).coeff d = (-1 : ℝ) ^ d * P.coeff d := by
    intro P d
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [add_comp, hp, hq, mul_add]
    | monomial n a =>
      simp only [monomial_comp, coeff_C_mul, coeff_monomial]
      have hneg : (-Polynomial.X : Polynomial ℝ) ^ n =
          Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
        rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
          mul_pow, ← map_pow]
      rw [hneg, coeff_C_mul, coeff_X_pow]
      by_cases h : n = d
      · subst h; simp [mul_comm]
      · have hne : d ≠ n := Ne.symm h
        simp [h, hne]
  have hc := congr_arg (fun p : Polynomial ℝ => p.coeff (2 * m)) hcomp
  rw [hcoeff_neg, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul] at hc
  exact hc

lemma phi_symm (N m t : ℕ) (ht : t ≤ N) :
    phi N (2 * m) (N - t) = phi N (2 * m) t := by
  unfold phi
  rw [Kraw_symm N m t ht]

lemma Kraw_diff (N i t : ℕ) (ht : t + 1 ≤ N) (hi : 1 ≤ i) :
    Kraw N i (t + 1) - Kraw N i t = -2 * Kraw (N - 1) (i - 1) t := by
  unfold Kraw
  have hpoly : (1 + Polynomial.X : Polynomial ℝ) ^ (N - (t + 1)) * (1 - Polynomial.X) ^ (t + 1) -
      (1 + Polynomial.X) ^ (N - t) * (1 - Polynomial.X) ^ t =
      Polynomial.C (-2 : ℝ) * (Polynomial.X *
        ((1 + Polynomial.X) ^ (N - 1 - t) * (1 - Polynomial.X) ^ t)) := by
    have hsub1 : N - (t + 1) = N - 1 - t := by omega
    have hsub2 : N - t = (N - 1 - t) + 1 := by omega
    rw [hsub1, hsub2, pow_succ, pow_succ]
    have hC : Polynomial.C (-2 : ℝ) = (-2 : Polynomial ℝ) := by rw [map_neg]; rfl
    rw [hC]
    ring
  have hc := congr_arg (fun p : Polynomial ℝ => p.coeff i) hpoly
  rw [coeff_sub, coeff_C_mul] at hc
  have hi' : i = (i - 1) + 1 := by omega
  conv_rhs at hc => rw [hi', coeff_X_mul]
  exact hc

lemma Kraw_diff2 (N i t : ℕ) (ht : t + 2 ≤ N) (hi : 2 ≤ i) :
    Kraw N i (t + 2) - 2 * Kraw N i (t + 1) + Kraw N i t = 4 * Kraw (N - 2) (i - 2) t := by
  have h1 := Kraw_diff N i (t + 1) (by omega) (by omega)
  have h2 := Kraw_diff N i t (by omega) (by omega)
  have h3 := Kraw_diff (N - 1) (i - 1) t (by omega) (by omega)
  have hN : N - 1 - 1 = N - 2 := by omega
  have hi' : i - 1 - 1 = i - 2 := by omega
  rw [hN, hi'] at h3
  linarith

lemma Kraw_three_term (N i t : ℕ) (ht1 : 1 ≤ t) (htN : t + 1 ≤ N) :
    ((N - t : ℕ) : ℝ) * Kraw N i (t + 1) =
      ((N : ℝ) - 2 * (i : ℝ)) * Kraw N i t - (t : ℝ) * Kraw N i (t - 1) := by
  let F : Polynomial ℝ := (1 + Polynomial.X) ^ (N - t) * (1 - Polynomial.X) ^ t
  have hderiv : Polynomial.derivative F =
      Polynomial.C ((N - t : ℕ) : ℝ) *
          ((1 + Polynomial.X) ^ (N - (t + 1)) * (1 - Polynomial.X) ^ t) -
        Polynomial.C (t : ℝ) *
          ((1 + Polynomial.X) ^ (N - t) * (1 - Polynomial.X) ^ (t - 1)) := by
    dsimp only [F]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
    have hd1 : Polynomial.derivative (1 + Polynomial.X : Polynomial ℝ) = 1 := by simp
    have hd2 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℝ) = -1 := by simp
    rw [hd1, hd2]
    have hsub1 : N - t - 1 = N - (t + 1) := by omega
    rw [hsub1]
    simp only [map_natCast, mul_comm, mul_left_comm, mul_assoc]
    ring
  have h2X : (2 : Polynomial ℝ) * Polynomial.X * Polynomial.derivative F =
      Polynomial.C (N : ℝ) * F -
        Polynomial.C ((N - t : ℕ) : ℝ) *
          ((1 + Polynomial.X) ^ (N - (t + 1)) * (1 - Polynomial.X) ^ (t + 1)) -
        Polynomial.C (t : ℝ) *
          ((1 + Polynomial.X) ^ (N - (t - 1)) * (1 - Polynomial.X) ^ (t - 1)) := by
    rw [hderiv]
    have hsubA : N - t = (N - (t + 1)) + 1 := by omega
    have hsubB : N - (t - 1) = (N - t) + 1 := by omega
    have ht' : t = (t - 1) + 1 := by omega
    have hF1 : F = (1 + Polynomial.X) ^ (N - (t + 1)) * (1 - Polynomial.X) ^ t * (1 + Polynomial.X) := by
      dsimp only [F]
      rw [hsubA, pow_succ]
      ring
    have hF2 : F = (1 + Polynomial.X) ^ (N - t) * (1 - Polynomial.X) ^ (t - 1) * (1 - Polynomial.X) := by
      dsimp only [F]
      conv_lhs => arg 2; rw [ht', pow_succ]
      ring
    have hC_N : Polynomial.C (N : ℝ) = Polynomial.C ((N - t : ℕ) : ℝ) + Polynomial.C (t : ℝ) := by
      rw [← map_add]; congr 1
      have : (N - t) + t = N := Nat.sub_add_cancel (by omega)
      exact_mod_cast this.symm
    have hNext : (1 + Polynomial.X : Polynomial ℝ) ^ (N - (t + 1)) * (1 - Polynomial.X) ^ (t + 1) =
        (1 + Polynomial.X) ^ (N - (t + 1)) * (1 - Polynomial.X) ^ t * (1 - Polynomial.X) := by
      rw [pow_succ]; ring
    have hPrev : (1 + Polynomial.X : Polynomial ℝ) ^ (N - (t - 1)) * (1 - Polynomial.X) ^ (t - 1) =
        (1 + Polynomial.X) ^ (N - t) * (1 - Polynomial.X) ^ (t - 1) * (1 + Polynomial.X) := by
      rw [hsubB, pow_succ]; ring
    rw [hC_N, add_mul, hNext, hPrev]
    conv_rhs =>
      rw [sub_sub]
      arg 1; arg 1; rw [hF1]
    conv_rhs =>
      arg 1; arg 2; rw [hF2]
    ring
  have hc := congr_arg (fun p : Polynomial ℝ => p.coeff i) h2X
  have hLHS : ((2 : Polynomial ℝ) * Polynomial.X * Polynomial.derivative F).coeff i =
      2 * (i : ℝ) * Kraw N i t := by
    have hC2 : (2 : Polynomial ℝ) * Polynomial.X * Polynomial.derivative F =
        Polynomial.C (2 : ℝ) * (Polynomial.X * Polynomial.derivative F) := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) from rfl, mul_assoc]
    rw [hC2, coeff_C_mul]
    cases i with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul, coeff_derivative]
      change 2 * (F.coeff (j + 1) * ((j : ℝ) + 1)) = 2 * (((j + 1 : ℕ) : ℝ)) * F.coeff (j + 1)
      push_cast; ring
  rw [hLHS, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul] at hc
  change 2 * (i : ℝ) * Kraw N i t =
    (N : ℝ) * Kraw N i t - ((N - t : ℕ) : ℝ) * Kraw N i (t + 1) - (t : ℝ) * Kraw N i (t - 1) at hc
  linarith

lemma Kraw_one (N i : ℕ) (hN : 1 ≤ N) (hi : i ≤ N) :
    Kraw N i 1 = ((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ) * (N.choose i : ℝ) := by
  cases i with
  | zero =>
    unfold Kraw
    have h0 : (((1 + Polynomial.X : Polynomial ℝ) ^ (N - 1) * (1 - Polynomial.X) ^ 1)).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [h0]; simp [show (N : ℝ) ≠ 0 by positivity]
  | succ j =>
    have hd := Kraw_diff N (j + 1) 0 hN (by omega)
    rw [Kraw_zero, Kraw_zero] at hd
    have hch : (N : ℝ) * ((N - 1).choose j : ℝ) = ((j + 1 : ℕ) : ℝ) * (N.choose (j + 1) : ℝ) := by
      have h1 : N = (N - 1) + 1 := by omega
      have h2 := Nat.add_one_mul_choose_eq (N - 1) j
      rw [← h1] at h2
      have h3 : (N : ℕ) * (N - 1).choose j = (j + 1) * N.choose (j + 1) := by linarith
      exact_mod_cast h3
    have hNne : (N : ℝ) ≠ 0 := by positivity
    have hdiv : ((N - 1).choose j : ℝ) = ((j + 1 : ℕ) : ℝ) / (N : ℝ) * (N.choose (j + 1) : ℝ) := by
      field_simp; linarith
    have hsub : j + 1 - 1 = j := by omega
    rw [hsub, hdiv] at hd
    field_simp at hd ⊢
    linarith

lemma Kraw_pos_riccati {M j T : ℕ} (hM : 1 ≤ M) (hj : 2 * j < M) (hT : 2 * T ≤ M)
    (hdisc : 4 * (j : ℝ) * ((M - j : ℕ) : ℝ) ≤ ((M - 2 * T : ℕ) : ℝ) ^ 2) :
    ∀ t ≤ T + 1, 0 < Kraw M j t := by
  let c : ℝ := ((M : ℝ) - 2 * (j : ℝ)) / (2 * ((M - T : ℕ) : ℝ))
  have hMT_pos : (0 : ℝ) < ((M - T : ℕ) : ℝ) := by
    have : 1 ≤ M - T := by omega
    positivity
  have hA_pos : (0 : ℝ) < (M : ℝ) - 2 * (j : ℝ) := by
    have : (2 * j : ℝ) < (M : ℝ) := by exact_mod_cast hj
    linarith
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le_one : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one (by positivity)]
    have h1 : (M : ℝ) ≤ 2 * ((M - T : ℕ) : ℝ) := by
      have : M ≤ 2 * (M - T) := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    linarith
  have hind : ∀ t ≤ T, 0 < Kraw M j t ∧ c * Kraw M j t ≤ Kraw M j (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hK0 : 0 < Kraw M j 0 := by
        rw [Kraw_zero]
        exact_mod_cast Nat.choose_pos (by omega : j ≤ M)
      refine ⟨hK0, ?_⟩
      rw [Kraw_one M j hM (by omega), Kraw_zero]
      have hch_pos : (0 : ℝ) < (M.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ M)
      have hM_le : (M : ℝ) ≤ 2 * ((M - T : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * (M - T))
      have hc_le : c ≤ ((M : ℝ) - 2 * (j : ℝ)) / (M : ℝ) := by
        dsimp only [c]
        exact div_le_div_of_nonneg_left (le_of_lt hA_pos) (by positivity) hM_le
      nlinarith
    | succ t ih =>
      intro htT
      obtain ⟨hKt, hstep⟩ := ih (by omega)
      have hKt1 : 0 < Kraw M j (t + 1) := lt_of_lt_of_le (mul_pos hc_pos hKt) hstep
      refine ⟨hKt1, ?_⟩
      have h3 := Kraw_three_term M j (t + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h3
      have hMt1_pos : (0 : ℝ) < ((M - (t + 1) : ℕ) : ℝ) := by
        have : 1 ≤ M - (t + 1) := by omega
        positivity
      -- Show c * ((M - (t+1)) * Kraw (t+1)) ≤ (M - (t+1)) * Kraw (t+2)
      suffices hmul : c * ((M - (t + 1) : ℕ) : ℝ) * Kraw M j (t + 1) ≤
          ((M - (t + 1) : ℕ) : ℝ) * Kraw M j (t + 2) by
        nlinarith
      rw [h3]
      have hKt_le : ((t + 1 : ℕ) : ℝ) * Kraw M j t ≤
          ((t + 1 : ℕ) : ℝ) * (Kraw M j (t + 1) / c) := by
        have : Kraw M j t ≤ Kraw M j (t + 1) / c := (le_div_iff₀ hc_pos).mpr (by linarith)
        gcongr
      -- Enough to prove: c * (M - (t+1)) ≤ (M - 2j) - (t+1) / c
      suffices hcoef : c * ((M - (t + 1) : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) / c ≤
          (M : ℝ) - 2 * (j : ℝ) by
        have h1 : (c * ((M - (t + 1) : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) / c) * Kraw M j (t + 1) ≤
            ((M : ℝ) - 2 * (j : ℝ)) * Kraw M j (t + 1) :=
          mul_le_mul_of_nonneg_right hcoef (le_of_lt hKt1)
        have h2 : ((t + 1 : ℕ) : ℝ) / c * Kraw M j (t + 1) =
            ((t + 1 : ℕ) : ℝ) * (Kraw M j (t + 1) / c) := by ring
        linarith
      rw [← mul_le_mul_iff_left₀ hc_pos]
      have hsimp : (c * ((M - (t + 1) : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) / c) * c =
          c ^ 2 * ((M - (t + 1) : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) := by
        field_simp
      rw [hsimp]
      have hcast_Mt1 : ((M - (t + 1) : ℕ) : ℝ) = (M : ℝ) - ((t + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hcast_MT : ((M - T : ℕ) : ℝ) = (M : ℝ) - (T : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hcast_M2T : ((M - 2 * T : ℕ) : ℝ) = (M : ℝ) - 2 * (T : ℝ) := by
        rw [Nat.cast_sub hT]; push_cast; ring
      have hcast_Mj : ((M - j : ℕ) : ℝ) = (M : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast_M2T, hcast_Mj] at hdisc
      rw [hcast_Mt1]
      have ht1_le_T : ((t + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
      have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
      have hmon : c ^ 2 * ((M : ℝ) - ((t + 1 : ℕ) : ℝ)) + ((t + 1 : ℕ) : ℝ) ≤
          c ^ 2 * ((M : ℝ) - (T : ℝ)) + (T : ℝ) := by
        nlinarith
      have hquad : c ^ 2 * ((M : ℝ) - (T : ℝ)) + (T : ℝ) ≤ ((M : ℝ) - 2 * (j : ℝ)) * c := by
        dsimp only [c]
        rw [hcast_MT]
        have hBpos : (0 : ℝ) < (M : ℝ) - (T : ℝ) := by linarith
        have h4Bpos : (0 : ℝ) < 4 * ((M : ℝ) - (T : ℝ)) := by positivity
        rw [← mul_le_mul_iff_left₀ h4Bpos]
        have hL : (((M : ℝ) - 2 * (j : ℝ)) / (2 * ((M : ℝ) - (T : ℝ)))) ^ 2 * ((M : ℝ) - (T : ℝ)) *
            (4 * ((M : ℝ) - (T : ℝ))) = ((M : ℝ) - 2 * (j : ℝ)) ^ 2 := by
          field_simp; ring
        have hR : ((M : ℝ) - 2 * (j : ℝ)) * (((M : ℝ) - 2 * (j : ℝ)) / (2 * ((M : ℝ) - (T : ℝ)))) *
            (4 * ((M : ℝ) - (T : ℝ))) = 2 * ((M : ℝ) - 2 * (j : ℝ)) ^ 2 := by
          field_simp; ring
        rw [add_mul, hL, hR]
        nlinarith
      linarith
  intro t ht
  by_cases htT : t ≤ T
  · exact (hind t htT).1
  · have htEq : t = T + 1 := by omega
    subst htEq
    obtain ⟨hKT, hstep⟩ := hind T le_rfl
    exact lt_of_lt_of_le (mul_pos hc_pos hKT) hstep

lemma Kraw_riccati_triple {N i T : ℕ} (hi2 : 2 ≤ i) (h2i : 2 * i < N)
    (h2T : 2 * T ≤ N) (hdisc : 4 * (i : ℝ) * ((N - i : ℕ) : ℝ) ≤ ((N - 2 * T : ℕ) : ℝ) ^ 2) :
    (∀ t ≤ T + 1, 0 < Kraw N i t) ∧
    (∀ t ≤ T + 1, 0 < Kraw (N - 1) (i - 1) t) ∧
    (∀ t ≤ T + 1, 0 < Kraw (N - 2) (i - 2) t) := by
  have hDge4 : 4 ≤ N - 2 * T := by
    have hNi : 2 ≤ N - i := by omega
    have h4 : (16 : ℝ) ≤ ((N - 2 * T : ℕ) : ℝ) ^ 2 := by
      have hiR : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      have hNiR : (2 : ℝ) ≤ ((N - i : ℕ) : ℝ) := by exact_mod_cast hNi
      nlinarith
    have hD4 : (4 : ℝ) ≤ ((N - 2 * T : ℕ) : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (N - 2 * T)]
    exact_mod_cast hD4
  have h1 : ∀ t ≤ T + 1, 0 < Kraw N i t :=
    Kraw_pos_riccati (by omega) h2i h2T hdisc
  have h2 : ∀ t ≤ T + 1, 0 < Kraw (N - 1) (i - 1) t := by
    refine Kraw_pos_riccati (by omega) (by omega) (by omega) ?_
    have hsub1 : (N - 1) - (i - 1) = N - i := by omega
    have hsub2 : (N - 1) - 2 * T = (N - 2 * T) - 1 := by omega
    rw [hsub1, hsub2, Nat.cast_sub (by omega : 1 ≤ N - 2 * T), Nat.cast_sub (by omega : 1 ≤ i)]
    simp only [Nat.cast_one]
    have hDleN : ((N - 2 * T : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (2 * T)
    have hNi_ge : (N : ℝ) ≤ 2 * ((N - i : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N - i))
    nlinarith
  have h3 : ∀ t ≤ T + 1, 0 < Kraw (N - 2) (i - 2) t := by
    refine Kraw_pos_riccati (by omega) (by omega) (by omega) ?_
    have hsub1 : (N - 2) - (i - 2) = N - i := by omega
    have hsub2 : (N - 2) - 2 * T = (N - 2 * T) - 2 := by omega
    rw [hsub1, hsub2, Nat.cast_sub (by omega : 2 ≤ N - 2 * T), Nat.cast_sub hi2]
    simp only [Nat.cast_ofNat]
    have hDleN : ((N - 2 * T : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (2 * T)
    have hNi_ge : (N : ℝ) ≤ 2 * ((N - i : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N - i))
    nlinarith
  exact ⟨h1, h2, h3⟩

lemma phi_ge_one_sub_linear {M j : ℕ} (hM : 1 ≤ M) (hj1 : 1 ≤ j) (hjM : j ≤ M) (t : ℕ) (ht : t ≤ M) :
    1 - 2 * (j : ℝ) * (t : ℝ) / (M : ℝ) ≤ phi M j t := by
  induction t with
  | zero =>
    rw [phi_zero hjM]; simp
  | succ t ih =>
    have hih := ih (by omega)
    have hd := Kraw_diff M j t ht hj1
    have habs := abs_Kraw_le_choose (M - 1) (j - 1) t (by omega)
    have hch_pos : (0 : ℝ) < (M.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjM
    have hratio : ((M - 1).choose (j - 1) : ℝ) / (M.choose j : ℝ) = (j : ℝ) / (M : ℝ) := by
      have hM1 : M = (M - 1) + 1 := by omega
      have hj' : j = (j - 1) + 1 := by omega
      have hmul := Nat.add_one_mul_choose_eq (M - 1) (j - 1)
      rw [← hM1, ← hj'] at hmul
      have hmulR : (M : ℝ) * ((M - 1).choose (j - 1) : ℝ) = (j : ℝ) * (M.choose j : ℝ) := by
        have hmul' : M * (M - 1).choose (j - 1) = j * M.choose j := by linarith
        exact_mod_cast hmul'
      have hMne : (M : ℝ) ≠ 0 := by positivity
      field_simp; linarith
    have hstep : phi M j (t + 1) - phi M j t ≥ -2 * (j : ℝ) / (M : ℝ) := by
      unfold phi
      rw [← sub_div, hd]
      have hle : Kraw (M - 1) (j - 1) t ≤ ((M - 1).choose (j - 1) : ℝ) := (abs_le.mp habs).2
      have hdiv : -2 * Kraw (M - 1) (j - 1) t / (M.choose j : ℝ) ≥
          -2 * ((M - 1).choose (j - 1) : ℝ) / (M.choose j : ℝ) := by
        rw [ge_iff_le, div_le_div_iff_of_pos_right hch_pos]
        linarith
      calc -2 * Kraw (M - 1) (j - 1) t / (M.choose j : ℝ)
          ≥ -2 * ((M - 1).choose (j - 1) : ℝ) / (M.choose j : ℝ) := hdiv
        _ = -2 * (((M - 1).choose (j - 1) : ℝ) / (M.choose j : ℝ)) := by ring
        _ = -2 * (j : ℝ) / (M : ℝ) := by rw [hratio]; ring
    push_cast
    have hdiv_add : 2 * (j : ℝ) * ((t : ℝ) + 1) / (M : ℝ) =
        2 * (j : ℝ) * (t : ℝ) / (M : ℝ) + 2 * (j : ℝ) / (M : ℝ) := by ring
    have hneg : -2 * (j : ℝ) / (M : ℝ) = -(2 * (j : ℝ) / (M : ℝ)) := by ring
    linarith

/-! ## Section 4: Discrete convex order, spike peeling, monotonicity, and Mode 1 / Mode 2 -/

def hinge (a t : ℕ) : ℝ := max (0 : ℝ) ((a : ℝ) - (t : ℝ))

def d2 (ψ : ℕ → ℝ) (a : ℕ) : ℝ := ψ (a - 1) - 2 * ψ a + ψ (a + 1)

lemma hinge_decomp (N : ℕ) (hN : 1 ≤ N) (ψ : ℕ → ℝ) (t : ℕ) (ht : t ≤ N) :
    ψ t = ψ N + (ψ N - ψ (N - 1)) * ((t : ℝ) - (N : ℝ)) +
      ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * hinge a t := by
  let R : ℕ → ℝ := fun u =>
    ψ N + (ψ N - ψ (N - 1)) * ((u : ℝ) - (N : ℝ)) +
      ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * hinge a u
  suffices h : ∀ d ≤ N, ψ (N - d) = R (N - d) by
    have := h (N - t) (Nat.sub_le N t)
    rwa [Nat.sub_sub_self ht] at this
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdN
    match d with
    | 0 =>
      simp only [Nat.sub_zero, R, sub_self, mul_zero, add_zero]
      symm
      rw [add_eq_left]
      apply Finset.sum_eq_zero
      intro a ha
      have haN : a ≤ N - 1 := (mem_Icc.mp ha).2
      have h0 : hinge a N = 0 := by
        unfold hinge; apply max_eq_left
        have : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : a ≤ N)
        linarith
      rw [h0, mul_zero]
    | 1 =>
      simp only [R]
      have hcast : ((N - 1 : ℕ) : ℝ) - (N : ℝ) = -1 := by
        rw [Nat.cast_sub hN]; simp
      rw [hcast]
      have hsum0 : ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * hinge a (N - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have haN : a ≤ N - 1 := (mem_Icc.mp ha).2
        have h0 : hinge a (N - 1) = 0 := by
          unfold hinge; apply max_eq_left
          have : (a : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast haN
          linarith
        rw [h0, mul_zero]
      rw [hsum0]; ring
    | d + 2 =>
      set u := N - (d + 2)
      have hu1 : u + 1 = N - (d + 1) := by omega
      have hu2 : u + 2 = N - d := by omega
      have h1 : ψ (u + 1) = R (u + 1) := by rw [hu1]; exact ih (d + 1) (by omega) (by omega)
      have h2 : ψ (u + 2) = R (u + 2) := by rw [hu2]; exact ih d (by omega) (by omega)
      have hdiffR : R u - 2 * R (u + 1) + R (u + 2) = d2 ψ (u + 1) := by
        dsimp only [R]
        have hsum_comb :
            (∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * hinge a u) -
            2 * (∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * hinge a (u + 1)) +
            (∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * hinge a (u + 2)) =
            ∑ a ∈ Finset.Icc 1 (N - 1),
              d2 ψ a * (hinge a u - 2 * hinge a (u + 1) + hinge a (u + 2)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        have hhinge : ∀ a ∈ Finset.Icc 1 (N - 1),
            hinge a u - 2 * hinge a (u + 1) + hinge a (u + 2) = if a = u + 1 then 1 else 0 := by
          intro a _
          unfold hinge
          by_cases hle : a ≤ u
          · have h0 : (a : ℝ) ≤ (u : ℝ) := by exact_mod_cast hle
            have hne : a ≠ u + 1 := by omega
            rw [if_neg hne, max_eq_left (by linarith), max_eq_left (by push_cast; linarith),
              max_eq_left (by push_cast; linarith)]
            ring
          · by_cases heq : a = u + 1
            · subst heq
              rw [if_pos rfl, max_eq_right (by push_cast; linarith),
                max_eq_left (by push_cast; linarith), max_eq_left (by push_cast; linarith)]
              push_cast; ring
            · have hge : u + 2 ≤ a := by omega
              have hgeR : (u : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hge
              rw [if_neg heq, max_eq_right (by linarith), max_eq_right (by push_cast; linarith),
                max_eq_right (by push_cast; linarith)]
              push_cast; ring
        have hu1_mem : u + 1 ∈ Finset.Icc 1 (N - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        have hsum_val :
            ∑ a ∈ Finset.Icc 1 (N - 1),
              d2 ψ a * (hinge a u - 2 * hinge a (u + 1) + hinge a (u + 2)) = d2 ψ (u + 1) := by
          rw [Finset.sum_congr rfl (fun a ha => by rw [hhinge a ha])]
          rw [Finset.sum_eq_single (u + 1)]
          · simp
          · intro a _ hne; simp [hne]
          · intro h; exact absurd hu1_mem h
        have hlin : (ψ N + (ψ N - ψ (N - 1)) * ((u : ℝ) - (N : ℝ))) -
            2 * (ψ N + (ψ N - ψ (N - 1)) * (((u + 1 : ℕ) : ℝ) - (N : ℝ))) +
            (ψ N + (ψ N - ψ (N - 1)) * (((u + 2 : ℕ) : ℝ) - (N : ℝ))) = 0 := by
          push_cast; ring
        linarith
      have hdiffψ : ψ u - 2 * ψ (u + 1) + ψ (u + 2) = d2 ψ (u + 1) := by
        unfold d2
        simp only [Nat.add_sub_cancel]
      linarith

lemma sum_choose_eq_two_pow (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) = (2 : ℝ) ^ k := by
  exact_mod_cast Nat.sum_range_choose k

lemma sum_choose_mul_eq (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (r : ℝ) = (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
  have h : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (r : ℝ) =
      ∑ r ∈ Finset.range (k + 1), (k.choose (k - r) : ℝ) * ((k - r : ℕ) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun r => (k.choose r : ℝ) * (r : ℝ)) (k + 1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsub : k + 1 - 1 - r = k - r := by omega
    rw [hsub]
  have h2 : ∑ r ∈ Finset.range (k + 1), (k.choose (k - r) : ℝ) * ((k - r : ℕ) : ℝ) =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k : ℝ) - (r : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := by have := mem_range.mp hr; omega
    rw [Nat.choose_symm hrk, Nat.cast_sub hrk]
  rw [h2] at h
  have hsum : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (r : ℝ)) +
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k : ℝ) - (r : ℝ))) =
      (k : ℝ) * (2 : ℝ) ^ k := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (r : ℝ) + (k.choose r : ℝ) * ((k : ℝ) - (r : ℝ)) =
        (k : ℝ) * (k.choose r : ℝ) := fun r _ => by ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_choose_eq_two_pow]
  have hpow : (k : ℝ) * (2 : ℝ) ^ k = 2 * ((k : ℝ) * (2 : ℝ) ^ (k - 1)) := by
    have hp : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hp]; ring
  linarith

lemma sum_powerset_eq_sum_choose (k : ℕ) (f : ℕ → ℝ) :
    ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, f U.card =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * f r := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hfilt : (Finset.univ : Finset (Fin k)).powerset.filter (fun U => U.card = r) =
        (Finset.univ : Finset (Fin k)).powersetCard r := by
      ext U; simp [mem_powersetCard]
    rw [hfilt]
    calc ∑ U ∈ (Finset.univ : Finset (Fin k)).powersetCard r, f U.card
        = ∑ _U ∈ (Finset.univ : Finset (Fin k)).powersetCard r, f r :=
          Finset.sum_congr rfl (fun U hU => by rw [(mem_powersetCard.mp hU).2])
      _ = (k.choose r : ℝ) * f r := by
          simp [Finset.card_powersetCard]
  · intro U _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ U))

lemma expect_hinge_le {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (a : ℕ) :
    (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge a (r * l)) / (2 : ℝ) ^ k ≤
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k)) / (2 : ℝ) ^ l := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hckl : (0 : ℝ) < (k.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hlk
  let P_l := (Finset.univ : Finset (Fin k)).powersetCard l
  have hP_l_card : (P_l.card : ℝ) = (k.choose l : ℝ) := by
    simp [P_l, Finset.card_powersetCard]
  -- Step 1: For each U ⊆ Fin k, hinge a (U.card * l) ≤ (1 / C(k, l)) * ∑_{J ∈ P_l} hinge a ((U ∩ J).card * k)
  have hpt : ∀ U : Finset (Fin k),
      (k.choose l : ℝ) * hinge a (U.card * l) ≤
        ∑ J ∈ P_l, hinge a ((U ∩ J).card * k) := by
    intro U
    have hsum_inter : ∑ J ∈ P_l, ((U ∩ J).card : ℝ) * (k : ℝ) =
        (k.choose l : ℝ) * ((U.card : ℝ) * (l : ℝ)) := by
      rw [← Finset.sum_mul]
      have hcard_sum : ∑ J ∈ P_l, (U ∩ J).card = U.card * (k - 1).choose (l - 1) := by
        calc ∑ J ∈ P_l, (U ∩ J).card
            = ∑ J ∈ P_l, ∑ u ∈ U, (if u ∈ J then 1 else 0) := by
                refine Finset.sum_congr rfl fun J _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                rfl
          _ = ∑ u ∈ U, ∑ J ∈ P_l, (if u ∈ J then 1 else 0) := Finset.sum_comm
          _ = ∑ _u ∈ U, (k - 1).choose (l - 1) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                have hbij : (P_l.filter (fun J => u ∈ J)).card =
                    ((Finset.univ.erase u : Finset (Fin k)).powersetCard (l - 1)).card := by
                  refine Finset.card_bij (fun J _ => J.erase u) ?_ ?_ ?_
                  · intro J hJ
                    simp only [P_l, mem_filter, mem_powersetCard, subset_univ, true_and] at hJ ⊢
                    refine ⟨?_, ?_⟩
                    · intro x hx
                      simp only [mem_erase] at hx ⊢
                      exact ⟨hx.1, mem_univ x⟩
                    · rw [Finset.card_erase_of_mem hJ.2, hJ.1]
                  · intro J1 hJ1 J2 hJ2 hEq
                    have hu1 : u ∈ J1 := (mem_filter.mp hJ1).2
                    have hu2 : u ∈ J2 := (mem_filter.mp hJ2).2
                    rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, hEq]
                  · intro S hS
                    simp only [mem_powersetCard] at hS
                    have huS : u ∉ S := fun hu => (mem_erase.mp (hS.1 hu)).1 rfl
                    refine ⟨insert u S, ?_, Finset.erase_insert huS⟩
                    simp only [P_l, mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert,
                      true_or, and_true]
                    rw [Finset.card_insert_of_notMem huS, hS.2]
                    omega
                rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (mem_univ u),
                  Finset.card_univ, Fintype.card_fin]
          _ = U.card * (k - 1).choose (l - 1) := by simp
      have hcardR : (∑ J ∈ P_l, ((U ∩ J).card : ℝ)) =
          (U.card : ℝ) * ((k - 1).choose (l - 1) : ℝ) := by
        exact_mod_cast hcard_sum
      rw [hcardR]
      have hch_id : (k - 1).choose (l - 1) * k = k.choose l * l := by
        have hk1 : k = (k - 1) + 1 := by omega
        have hl1 : l = (l - 1) + 1 := by omega
        have h := Nat.add_one_mul_choose_eq (k - 1) (l - 1)
        rw [← hk1, ← hl1] at h
        linarith
      have hchR : ((k - 1).choose (l - 1) : ℝ) * (k : ℝ) = (k.choose l : ℝ) * (l : ℝ) := by
        exact_mod_cast hch_id
      calc (U.card : ℝ) * ((k - 1).choose (l - 1) : ℝ) * (k : ℝ)
          = (U.card : ℝ) * (((k - 1).choose (l - 1) : ℝ) * (k : ℝ)) := by ring
        _ = (U.card : ℝ) * ((k.choose l : ℝ) * (l : ℝ)) := by rw [hchR]
        _ = (k.choose l : ℝ) * ((U.card : ℝ) * (l : ℝ)) := by ring
    unfold hinge
    rw [mul_max_of_nonneg _ _ (le_of_lt hckl), mul_zero]
    apply max_le
    · exact Finset.sum_nonneg fun J _ => le_max_left 0 _
    · calc (k.choose l : ℝ) * ((a : ℝ) - ((U.card * l : ℕ) : ℝ))
          = (k.choose l : ℝ) * (a : ℝ) - (k.choose l : ℝ) * ((U.card : ℝ) * (l : ℝ)) := by
              push_cast; ring
        _ = ∑ J ∈ P_l, ((a : ℝ) - (((U ∩ J).card * k : ℕ) : ℝ)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hP_l_card]
              push_cast; rw [hsum_inter]
        _ ≤ ∑ J ∈ P_l, max (0 : ℝ) ((a : ℝ) - (((U ∩ J).card * k : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun J _ => le_max_right 0 _
  -- Step 2: Sum hpt over all U ∈ powerset univ and evaluate RHS for each fixed J ∈ P_l
  have hfixedJ : ∀ J ∈ P_l,
      ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, hinge a ((U ∩ J).card * k) =
        (2 : ℝ) ^ (k - l) * ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k) := by
    intro J hJ
    have hJcard : J.card = l := (mem_powersetCard.mp hJ).2
    rw [← Finset.sum_fiberwise_of_maps_to (t := J.powerset) (g := fun U => U ∩ J)]
    · have hfiber : ∀ S ∈ J.powerset,
          ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun U => U ∩ J = S),
            hinge a ((U ∩ J).card * k) = (2 : ℝ) ^ (k - l) * hinge a (S.card * k) := by
        intro S hS
        have hSJ : S ⊆ J := mem_powerset.mp hS
        have hcongr : ∀ U ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun U => U ∩ J = S),
            hinge a ((U ∩ J).card * k) = hinge a (S.card * k) := fun U hU => by
          rw [(mem_filter.mp hU).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard_fib : ((Finset.univ : Finset (Fin k)).powerset.filter (fun U => U ∩ J = S)).card =
            ((Finset.univ \ J : Finset (Fin k)).powerset).card := by
          refine Finset.card_bij (fun U _ => U \ J) ?_ ?_ ?_
          · intro U _
            rw [mem_powerset]
            intro x hx; simp only [mem_sdiff, mem_univ, true_and] at hx ⊢; exact hx.2
          · intro U1 hU1 U2 hU2 hEq
            have h1 : U1 ∩ J = S := (mem_filter.mp hU1).2
            have h2 : U2 ∩ J = S := (mem_filter.mp hU2).2
            have hu1 : U1 = (U1 ∩ J) ∪ (U1 \ J) := by ext x; simp; tauto
            have hu2 : U2 = (U2 ∩ J) ∪ (U2 \ J) := by ext x; simp; tauto
            rw [hu1, hu2, h1, h2, hEq]
          · intro V hV
            have hVJ : Disjoint V J := by
              rw [Finset.disjoint_left]
              intro x hxV hxJ
              have := (mem_sdiff.mp (mem_powerset.mp hV hxV)).2
              exact this hxJ
            refine ⟨S ∪ V, ?_, ?_⟩
            · simp only [mem_filter, mem_powerset, subset_univ, true_and]
              rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hSJ,
                Finset.disjoint_iff_inter_eq_empty.mp hVJ, Finset.union_empty]
            · ext x
              simp only [mem_sdiff, mem_union]
              constructor
              · rintro ⟨hxS | hxV, hxJ⟩
                · exact absurd (hSJ hxS) hxJ
                · exact hxV
              · intro hxV
                exact ⟨Or.inr hxV, fun hxJ => Finset.disjoint_left.mp hVJ hxV hxJ⟩
        rw [hcard_fib, Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, hJcard]
        norm_cast
      rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (l + 1)) (g := Finset.card)]
      · refine Finset.sum_congr rfl fun s _ => ?_
        have hfilt : J.powerset.filter (fun S => S.card = s) = J.powersetCard s := by
          ext S; simp [mem_powersetCard]
        rw [hfilt]
        calc ∑ S ∈ J.powersetCard s, hinge a (S.card * k)
            = ∑ _S ∈ J.powersetCard s, hinge a (s * k) :=
              Finset.sum_congr rfl (fun S hS => by rw [(mem_powersetCard.mp hS).2])
          _ = (l.choose s : ℝ) * hinge a (s * k) := by
              simp [Finset.card_powersetCard, hJcard]
      · intro S hS
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by rw [← hJcard]; exact Finset.card_le_card (mem_powerset.mp hS)))
    · intro U _
      exact mem_powerset.mpr Finset.inter_subset_right
  have hsum_all : (k.choose l : ℝ) * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge a (r * l) ≤
      (k.choose l : ℝ) * ((2 : ℝ) ^ (k - l) *
        ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k)) := by
    rw [← sum_powerset_eq_sum_choose k (fun r => hinge a (r * l)), Finset.mul_sum]
    calc ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, (k.choose l : ℝ) * hinge a (U.card * l)
        ≤ ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ J ∈ P_l, hinge a ((U ∩ J).card * k) :=
          Finset.sum_le_sum fun U _ => hpt U
      _ = ∑ J ∈ P_l, ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, hinge a ((U ∩ J).card * k) :=
          Finset.sum_comm
      _ = ∑ _J ∈ P_l, ((2 : ℝ) ^ (k - l) *
            ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k)) :=
          Finset.sum_congr rfl hfixedJ
      _ = (k.choose l : ℝ) * ((2 : ℝ) ^ (k - l) *
            ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hP_l_card]
  have hcancel := le_of_mul_le_mul_left hsum_all hckl
  have h2split : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hlk]
  rw [div_le_div_iff₀ h2k h2l, h2split]
  nlinarith

lemma expect_hinge_small_diff {k l a : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (ha : a ≤ l) :
    (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k)) / (2 : ℝ) ^ l -
    (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge a (r * l)) / (2 : ℝ) ^ k =
      (a : ℝ) * (1 / (2 : ℝ) ^ l - 1 / (2 : ℝ) ^ k) := by
  have hsumB : ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k) = (a : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [hinge]
    · intro s _ hs0
      have hsk : a ≤ s * k := by
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        nlinarith
      have h0 : hinge a (s * k) = 0 := by
        unfold hinge; apply max_eq_left
        have : (a : ℝ) ≤ ((s * k : ℕ) : ℝ) := by exact_mod_cast hsk
        linarith
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hsumA : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge a (r * l) = (a : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [hinge]
    · intro r _ hr0
      have hrl : a ≤ r * l := by
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        nlinarith
      have h0 : hinge a (r * l) = 0 := by
        unfold hinge; apply max_eq_left
        have : (a : ℝ) ≤ ((r * l : ℕ) : ℝ) := by exact_mod_cast hrl
        linarith
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hsumB, hsumA]
  ring

lemma expect_hinge_large_diff {k l b : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hb : b ≤ l) :
    (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge (k * l - b) (s * k)) / (2 : ℝ) ^ l -
    (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge (k * l - b) (r * l)) / (2 : ℝ) ^ k =
      (b : ℝ) * (1 / (2 : ℝ) ^ l - 1 / (2 : ℝ) ^ k) := by
  have hbN : b ≤ k * l := le_trans hb (Nat.le_mul_of_pos_left l (by omega))
  have hid : ∀ t ≤ k * l, hinge (k * l - b) t =
      ((k * l - b : ℕ) : ℝ) - (t : ℝ) + hinge b (k * l - t) := by
    intro t ht
    unfold hinge
    rw [Nat.cast_sub hbN, Nat.cast_sub ht]
    push_cast
    by_cases h : (t : ℝ) ≤ (k : ℝ) * (l : ℝ) - (b : ℝ)
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hB : (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge (k * l - b) (s * k)) / (2 : ℝ) ^ l =
      ((k * l - b : ℕ) : ℝ) - ((k * l : ℕ) : ℝ) / 2 +
        (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge b (s * k)) / (2 : ℝ) ^ l := by
    have hcongr : ∀ s ∈ Finset.range (l + 1),
        (l.choose s : ℝ) * hinge (k * l - b) (s * k) =
        (l.choose s : ℝ) * ((k * l - b : ℕ) : ℝ) -
        (k : ℝ) * ((l.choose s : ℝ) * (s : ℝ)) +
        (l.choose s : ℝ) * hinge b ((l - s) * k) := by
      intro s hs
      have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hskN : s * k ≤ k * l := by nlinarith
      rw [hid (s * k) hskN, show k * l - s * k = (l - s) * k by
        rw [Nat.mul_sub_right_distrib, mul_comm l k]]
      push_cast; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_choose_eq_two_pow, sum_choose_mul_eq l hl]
    have href : ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge b ((l - s) * k) =
        ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge b (s * k) := by
      rw [← Finset.sum_range_reflect (fun s => (l.choose s : ℝ) * hinge b (s * k)) (l + 1)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : l + 1 - 1 - s = l - s := by omega
      rw [hsub, Nat.choose_symm hsl]
    rw [href]
    have h2l_eq : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
      ring
    have h2l_ne : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
    rw [h2l_eq]; push_cast; field_simp
  have hA : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge (k * l - b) (r * l)) / (2 : ℝ) ^ k =
      ((k * l - b : ℕ) : ℝ) - ((k * l : ℕ) : ℝ) / 2 +
        (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge b (r * l)) / (2 : ℝ) ^ k := by
    have hcongr : ∀ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * hinge (k * l - b) (r * l) =
        (k.choose r : ℝ) * ((k * l - b : ℕ) : ℝ) -
        (l : ℝ) * ((k.choose r : ℝ) * (r : ℝ)) +
        (k.choose r : ℝ) * hinge b ((k - r) * l) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hrlN : r * l ≤ k * l := by nlinarith
      rw [hid (r * l) hrlN, show k * l - r * l = (k - r) * l by
        rw [Nat.mul_sub_right_distrib]]
      push_cast; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_choose_eq_two_pow, sum_choose_mul_eq k (by omega)]
    have href : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge b ((k - r) * l) =
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge b (r * l) := by
      rw [← Finset.sum_range_reflect (fun r => (k.choose r : ℝ) * hinge b (r * l)) (k + 1)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : k + 1 - 1 - r = k - r := by omega
      rw [hsub, Nat.choose_symm hrk]
    rw [href]
    have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have h2k_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    rw [h2k_eq]; push_cast; field_simp
  rw [hB, hA]
  have := expect_hinge_small_diff hl hlk hb
  linarith

lemma discrete_convex_order_peeled {k l : ℕ} (hl : 2 ≤ l) (hlk : l < k)
    (ψ : ℕ → ℝ) (hsymm : ∀ t ≤ k * l, ψ (k * l - t) = ψ t)
    (hconv : ∀ a ∈ Finset.Icc 1 (k * l - 1), 0 ≤ d2 ψ a) :
    (∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b) * (2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k) ≤
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * ψ (s * k)) / (2 : ℝ) ^ l -
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ψ (r * l)) / (2 : ℝ) ^ k := by
  set N := k * l
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  have h2l_lt_N : 2 * l < N := by dsimp [N]; nlinarith
  let E_B : (ℕ → ℝ) → ℝ := fun f =>
    (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * f (s * k)) / (2 : ℝ) ^ l
  let E_A : (ℕ → ℝ) → ℝ := fun f =>
    (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * f (r * l)) / (2 : ℝ) ^ k
  -- Expand E_B ψ - E_A ψ using hinge_decomp
  have hEB : E_B ψ = ψ N + (ψ N - ψ (N - 1)) * ((N : ℝ) / 2 - (N : ℝ)) +
      ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * E_B (hinge a) := by
    dsimp only [E_B]
    have hcongr : ∀ s ∈ Finset.range (l + 1),
        (l.choose s : ℝ) * ψ (s * k) =
        (l.choose s : ℝ) * (ψ N - (ψ N - ψ (N - 1)) * (N : ℝ)) +
        (ψ N - ψ (N - 1)) * (k : ℝ) * ((l.choose s : ℝ) * (s : ℝ)) +
        ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * ((l.choose s : ℝ) * hinge a (s * k)) := by
      intro s hs
      have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hskN : s * k ≤ N := by dsimp [N]; nlinarith
      rw [hinge_decomp N hN1 ψ (s * k) hskN, mul_add, mul_add, Finset.mul_sum]
      have hsum : ∑ a ∈ Finset.Icc 1 (N - 1), (l.choose s : ℝ) * (d2 ψ a * hinge a (s * k)) =
          ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * ((l.choose s : ℝ) * hinge a (s * k)) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [hsum]; push_cast; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_choose_eq_two_pow, sum_choose_mul_eq l (by omega),
      Finset.sum_comm]
    have hsum_div : (∑ a ∈ Finset.Icc 1 (N - 1), ∑ s ∈ Finset.range (l + 1),
        d2 ψ a * ((l.choose s : ℝ) * hinge a (s * k))) / (2 : ℝ) ^ l =
        ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a *
          ((∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * hinge a (s * k)) / (2 : ℝ) ^ l) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, mul_div_assoc]
    rw [add_div, add_div, hsum_div]
    have h2l_eq : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
      ring
    have h2l_ne : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
    have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
    rw [h2l_eq, hNcast]; field_simp; ring
  have hEA : E_A ψ = ψ N + (ψ N - ψ (N - 1)) * ((N : ℝ) / 2 - (N : ℝ)) +
      ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * E_A (hinge a) := by
    dsimp only [E_A]
    have hcongr : ∀ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * ψ (r * l) =
        (k.choose r : ℝ) * (ψ N - (ψ N - ψ (N - 1)) * (N : ℝ)) +
        (ψ N - ψ (N - 1)) * (l : ℝ) * ((k.choose r : ℝ) * (r : ℝ)) +
        ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * ((k.choose r : ℝ) * hinge a (r * l)) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hrlN : r * l ≤ N := by dsimp [N]; nlinarith
      rw [hinge_decomp N hN1 ψ (r * l) hrlN, mul_add, mul_add, Finset.mul_sum]
      have hsum : ∑ a ∈ Finset.Icc 1 (N - 1), (k.choose r : ℝ) * (d2 ψ a * hinge a (r * l)) =
          ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * ((k.choose r : ℝ) * hinge a (r * l)) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [hsum]; push_cast; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_choose_eq_two_pow, sum_choose_mul_eq k (by omega),
      Finset.sum_comm]
    have hsum_div : (∑ a ∈ Finset.Icc 1 (N - 1), ∑ r ∈ Finset.range (k + 1),
        d2 ψ a * ((k.choose r : ℝ) * hinge a (r * l))) / (2 : ℝ) ^ k =
        ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a *
          ((∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * hinge a (r * l)) / (2 : ℝ) ^ k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, mul_div_assoc]
    rw [add_div, add_div, hsum_div]
    have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have h2k_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
    rw [h2k_eq, hNcast]; field_simp; ring
  have hdiff : E_B ψ - E_A ψ =
      ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * (E_B (hinge a) - E_A (hinge a)) := by
    rw [hEB, hEA]
    have : (ψ N + (ψ N - ψ (N - 1)) * ((N : ℝ) / 2 - (N : ℝ)) +
        ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * E_B (hinge a)) -
      (ψ N + (ψ N - ψ (N - 1)) * ((N : ℝ) / 2 - (N : ℝ)) +
        ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * E_A (hinge a)) =
      (∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * E_B (hinge a)) -
      (∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * E_A (hinge a)) := by ring
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  change (∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b) * (2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k) ≤
    E_B ψ - E_A ψ
  rw [hdiff]
  let S1 := Finset.Icc 1 l
  let S2 := Finset.Icc (N - l) (N - 1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (mem_Icc.mp ha1).2
    have h2 := (mem_Icc.mp ha2).1
    omega
  have hsub : S1 ∪ S2 ⊆ Finset.Icc 1 (N - 1) := by
    intro a ha
    rcases mem_union.mp ha with ha1 | ha2
    · rw [mem_Icc] at ha1 ⊢; omega
    · rw [mem_Icc] at ha2 ⊢; omega
  have hnonneg : ∀ a ∈ Finset.Icc 1 (N - 1), 0 ≤ d2 ψ a * (E_B (hinge a) - E_A (hinge a)) := by
    intro a ha
    apply mul_nonneg (hconv a ha)
    have := expect_hinge_le (by omega : 1 ≤ l) (le_of_lt hlk) a
    dsimp only [E_B, E_A]; linarith
  have hS1 : ∑ a ∈ S1, d2 ψ a * (E_B (hinge a) - E_A (hinge a)) =
      (∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b) * (1 / (2 : ℝ) ^ l - 1 / (2 : ℝ) ^ k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbl : b ≤ l := (mem_Icc.mp hb).2
    rw [expect_hinge_small_diff (by omega) (le_of_lt hlk) hbl]
    ring
  have hS2 : ∑ a ∈ S2, d2 ψ a * (E_B (hinge a) - E_A (hinge a)) =
      (∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b) * (1 / (2 : ℝ) ^ l - 1 / (2 : ℝ) ^ k) := by
    have hbij : ∑ a ∈ S2, d2 ψ a * (E_B (hinge a) - E_A (hinge a)) =
        ∑ b ∈ S1, d2 ψ (N - b) * (E_B (hinge (N - b)) - E_A (hinge (N - b))) := by
      refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [mem_Icc] at ha ⊢; omega
      · intro a1 ha1 a2 ha2 hEq; rw [mem_Icc] at ha1 ha2; omega
      · intro b hb; rw [mem_Icc] at hb
        exact ⟨N - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; rw [mem_Icc] at ha
        rw [Nat.sub_sub_self (by omega : a ≤ N)]
    rw [hbij, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
    have hbl : b ≤ l := (mem_Icc.mp hb).2
    have hd2_symm : d2 ψ (N - b) = d2 ψ b := by
      unfold d2
      have h1 : N - b - 1 = N - (b + 1) := by omega
      have h2 : N - b + 1 = N - (b - 1) := by omega
      rw [h1, h2, hsymm (b + 1) (by omega), hsymm b (by omega), hsymm (b - 1) (by omega)]
      ring
    rw [hd2_symm, expect_hinge_large_diff (by omega) (le_of_lt hlk) hbl]
    ring
  calc (∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b) * (2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k)
      = (∑ a ∈ S1, d2 ψ a * (E_B (hinge a) - E_A (hinge a))) +
        (∑ a ∈ S2, d2 ψ a * (E_B (hinge a) - E_A (hinge a))) := by
          rw [hS1, hS2]; ring
    _ = ∑ a ∈ S1 ∪ S2, d2 ψ a * (E_B (hinge a) - E_A (hinge a)) :=
          (Finset.sum_union hdisj).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 (N - 1), d2 ψ a * (E_B (hinge a) - E_A (hinge a)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hnonneg a ha)

-- Monotonicity: C(k, r+1)^2 / C(k*l, (r+1)*l) ≤ C(k, r)^2 / C(k*l, r*l) for l ≥ 2, 2*r + 1 ≤ k
lemma choose_sq_div_choose_mul_step {k l r : ℕ} (hl : 2 ≤ l) (hr : 2 * r + 1 ≤ k) :
    (k.choose (r + 1) : ℝ) ^ 2 / ((k * l).choose ((r + 1) * l) : ℝ) ≤
      (k.choose r : ℝ) ^ 2 / ((k * l).choose (r * l) : ℝ) := by
  have hrl_le : (r + 1) * l ≤ k * l := Nat.mul_le_mul_right l (by omega)
  have hrl0_le : r * l ≤ k * l := Nat.mul_le_mul_right l (by omega)
  have hden1 : (0 : ℝ) < ((k * l).choose ((r + 1) * l) : ℝ) := by exact_mod_cast Nat.choose_pos hrl_le
  have hden0 : (0 : ℝ) < ((k * l).choose (r * l) : ℝ) := by exact_mod_cast Nat.choose_pos hrl0_le
  have hcr_pos : (0 : ℝ) < (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ k)
  rw [div_le_div_iff₀ hden1 hden0]
  -- Ratio identity for C(k*l, (r+1)*l) / C(k*l, r*l)
  have hratioN : ((k * l).choose ((r + 1) * l) : ℝ) * ∏ j ∈ Finset.range l, (((r + 1) * l - j : ℕ) : ℝ) =
      ((k * l).choose (r * l) : ℝ) * ∏ j ∈ Finset.range l, (((k - r) * l - j : ℕ) : ℝ) := by
    have hnat : ∀ m ≤ l, (k * l).choose (r * l + m) * ∏ j ∈ Finset.range m, (r * l + j + 1) =
        (k * l).choose (r * l) * ∏ j ∈ Finset.range m, ((k - r) * l - j) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep := Nat.choose_succ_right_eq (k * l) (r * l + m)
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hsub : k * l - (r * l + m) = (k - r) * l - m := by
          rw [Nat.mul_sub_right_distrib]; omega
        rw [hsub] at hstep
        calc (k * l).choose (r * l + (m + 1)) * ((∏ j ∈ Finset.range m, (r * l + j + 1)) * (r * l + m + 1))
            = ((k * l).choose (r * l + m + 1) * (r * l + m + 1)) * ∏ j ∈ Finset.range m, (r * l + j + 1) := by
                ring_nf
          _ = ((k * l).choose (r * l + m) * ((k - r) * l - m)) * ∏ j ∈ Finset.range m, (r * l + j + 1) := by
                rw [hstep]
          _ = ((k * l).choose (r * l + m) * ∏ j ∈ Finset.range m, (r * l + j + 1)) * ((k - r) * l - m) := by
                ring
          _ = ((k * l).choose (r * l) * ∏ j ∈ Finset.range m, ((k - r) * l - j)) * ((k - r) * l - m) := by
                rw [ih (by omega)]
          _ = (k * l).choose (r * l) * ((∏ j ∈ Finset.range m, ((k - r) * l - j)) * ((k - r) * l - m)) := by
                ring
    have hml := hnat l le_rfl
    have hadd : r * l + l = (r + 1) * l := by ring
    rw [hadd] at hml
    have hrefl : ∏ j ∈ Finset.range l, (r * l + j + 1) = ∏ j ∈ Finset.range l, ((r + 1) * l - j) := by
      rw [← Finset.prod_range_reflect (fun j => r * l + j + 1) l]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjl : j < l := Finset.mem_range.mp hj
      have : r * l + (l - 1 - j) + 1 = (r + 1) * l - j := by
        have h1 : (r + 1) * l = r * l + l := by ring
        omega
      exact this
    rw [hrefl] at hml
    exact_mod_cast hml
  have hprod_ge : ((k - r : ℕ) : ℝ) ^ l * ∏ j ∈ Finset.range l, (((r + 1) * l - j : ℕ) : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) ^ l * ∏ j ∈ Finset.range l, (((k - r) * l - j : ℕ) : ℝ) := by
    rw [show ((k - r : ℕ) : ℝ) ^ l = ∏ _j ∈ Finset.range l, ((k - r : ℕ) : ℝ) by simp,
      show ((r + 1 : ℕ) : ℝ) ^ l = ∏ _j ∈ Finset.range l, ((r + 1 : ℕ) : ℝ) by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
    have hjl : j < l := Finset.mem_range.mp hj
    have hj1 : j ≤ (r + 1) * l := by nlinarith
    have hj2 : j ≤ (k - r) * l := by
      have : r + 1 ≤ k - r := by omega
      nlinarith
    rw [Nat.cast_sub hj1, Nat.cast_sub hj2]
    push_cast
    have hkr : ((r : ℝ) + 1) ≤ ((k - r : ℕ) : ℝ) := by
      have : r + 1 ≤ k - r := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow2_le : (((k - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 ≤
      (((k - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ l := by
    have hge1 : (1 : ℝ) ≤ ((k - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ k - r)
    exact pow_le_pow_right₀ hge1 hl
  have hkr_choose : (k.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) = (k.choose r : ℝ) * ((k - r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq k r
  have hden_prod_pos : (0 : ℝ) < ∏ j ∈ Finset.range l, (((r + 1) * l - j : ℕ) : ℝ) := by
    refine Finset.prod_pos fun j hj => ?_
    have hjl : j < l := Finset.mem_range.mp hj
    have hlt : j < (r + 1) * l := lt_of_lt_of_le hjl (Nat.le_mul_of_pos_left l (by omega))
    have : 0 < (r + 1) * l - j := by omega
    positivity
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hratio_ge_pow : (((k - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ l ≤
      ((k * l).choose ((r + 1) * l) : ℝ) / ((k * l).choose (r * l) : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hden0]
    refine le_of_mul_le_mul_right ?_ hden_prod_pos
    calc ((k - r : ℕ) : ℝ) ^ l * ((k * l).choose (r * l) : ℝ) *
            ∏ j ∈ Finset.range l, (((r + 1) * l - j : ℕ) : ℝ)
        = ((k * l).choose (r * l) : ℝ) *
            (((k - r : ℕ) : ℝ) ^ l * ∏ j ∈ Finset.range l, (((r + 1) * l - j : ℕ) : ℝ)) := by ring
      _ ≤ ((k * l).choose (r * l) : ℝ) *
            (((r + 1 : ℕ) : ℝ) ^ l * ∏ j ∈ Finset.range l, (((k - r) * l - j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hden0)
      _ = ((r + 1 : ℕ) : ℝ) ^ l *
            (((k * l).choose (r * l) : ℝ) * ∏ j ∈ Finset.range l, (((k - r) * l - j : ℕ) : ℝ)) := by ring
      _ = ((r + 1 : ℕ) : ℝ) ^ l *
            (((k * l).choose ((r + 1) * l) : ℝ) * ∏ j ∈ Finset.range l, (((r + 1) * l - j : ℕ) : ℝ)) := by
          rw [← hratioN]
      _ = ((k * l).choose ((r + 1) * l) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ l *
            ∏ j ∈ Finset.range l, (((r + 1) * l - j : ℕ) : ℝ) := by ring
  have hratio_ge2 : (((k - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 ≤
      ((k * l).choose ((r + 1) * l) : ℝ) / ((k * l).choose (r * l) : ℝ) :=
    le_trans hpow2_le hratio_ge_pow
  have hch_ratio : (k.choose (r + 1) : ℝ) =
      (k.choose r : ℝ) * (((k - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
    field_simp; linarith
  rw [hch_ratio, mul_pow]
  have hmul := (le_div_iff₀ hden0).mp hratio_ge2
  have hsq : 0 ≤ (k.choose r : ℝ) ^ 2 := sq_nonneg _
  nlinarith

lemma choose_sq_div_choose_mul_le_of_Icc {k l r0 r : ℕ} (hl : 2 ≤ l)
    (hr0 : r0 ≤ k / 2) (hr : r ∈ Finset.Icc r0 (k - r0)) :
    (k.choose r : ℝ) ^ 2 / ((k * l).choose (r * l) : ℝ) ≤
      (k.choose r0 : ℝ) ^ 2 / ((k * l).choose (r0 * l) : ℝ) := by
  have hmono : ∀ a b, a ≤ b → b ≤ k / 2 →
      (k.choose b : ℝ) ^ 2 / ((k * l).choose (b * l) : ℝ) ≤
        (k.choose a : ℝ) ^ 2 / ((k * l).choose (a * l) : ℝ) := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      exact le_trans (choose_sq_div_choose_mul_step hl (by omega)) (ih (by omega))
  have hr1 := (mem_Icc.mp hr).1
  have hr2 := (mem_Icc.mp hr).2
  by_cases hhalf : r ≤ k / 2
  · exact hmono r0 r hr1 hhalf
  · have hsymm1 : k.choose (k - r) = k.choose r := Nat.choose_symm (by omega)
    have hsymm2 : (k * l).choose ((k - r) * l) = (k * l).choose (r * l) := by
      rw [Nat.mul_sub_right_distrib, Nat.choose_symm (Nat.mul_le_mul_right l (by omega))]
    rw [← hsymm1, ← hsymm2]
    exact hmono r0 (k - r) (by omega) (by omega)

lemma cauchy_schwarz_kraw_tail {k l i r0 : ℕ} (hl : 2 ≤ l) (hk : 1 ≤ k)
    (hr0_1 : 1 ≤ r0) (hr0_half : r0 ≤ k / 2) (hi : i ≤ k * l) :
    |∑ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) * phi (k * l) i (r * l)| ≤
      Real.sqrt k * (k.choose r0 : ℝ) *
        Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose i : ℝ) * ((k * l).choose (r0 * l) : ℝ))) := by
  set N := k * l
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hNr0_pos : (0 : ℝ) < (N.choose (r0 * l) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_right l (by omega : r0 ≤ k))
  let f : ℕ → ℝ := fun r => (k.choose r : ℝ) / Real.sqrt (N.choose (r * l) : ℝ)
  let g : ℕ → ℝ := fun r => Real.sqrt (N.choose (r * l) : ℝ) * phi N i (r * l)
  have hfg : ∀ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) * phi N i (r * l) = f r * g r := by
    intro r hr
    have hrk : r ≤ k := by have := (mem_Icc.mp hr).2; omega
    have hpos : (0 : ℝ) < (N.choose (r * l) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_right l hrk)
    have hne : Real.sqrt (N.choose (r * l) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp only [f, g]
    field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc r0 (k - r0)) f g
  have hsum_f : ∑ r ∈ Finset.Icc r0 (k - r0), (f r) ^ 2 ≤
      (k : ℝ) * ((k.choose r0 : ℝ) ^ 2 / (N.choose (r0 * l) : ℝ)) := by
    have hterm : ∀ r ∈ Finset.Icc r0 (k - r0),
        (f r) ^ 2 ≤ (k.choose r0 : ℝ) ^ 2 / (N.choose (r0 * l) : ℝ) := by
      intro r hr
      dsimp only [f]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact choose_sq_div_choose_mul_le_of_Icc hl hr0_half hr
    calc ∑ r ∈ Finset.Icc r0 (k - r0), (f r) ^ 2
        ≤ ∑ _r ∈ Finset.Icc r0 (k - r0), ((k.choose r0 : ℝ) ^ 2 / (N.choose (r0 * l) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc r0 (k - r0)).card : ℝ) * ((k.choose r0 : ℝ) ^ 2 / (N.choose (r0 * l) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k.choose r0 : ℝ) ^ 2 / (N.choose (r0 * l) : ℝ)) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : k - r0 + 1 - r0 ≤ k)
  have hsum_g : ∑ r ∈ Finset.Icc r0 (k - r0), (g r) ^ 2 ≤ (2 : ℝ) ^ N / (N.choose i : ℝ) := by
    have hterm : ∀ r ∈ Finset.Icc r0 (k - r0),
        (g r) ^ 2 = (N.choose (r * l) : ℝ) * (phi N i (r * l)) ^ 2 := by
      intro r _
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hterm]
    have hsub : (Finset.Icc r0 (k - r0)).image (fun r => r * l) ⊆ Finset.range (N + 1) := by
      intro t ht
      rcases mem_image.mp ht with ⟨r, hr, rfl⟩
      have hrk : r ≤ k := by have := (mem_Icc.mp hr).2; omega
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right l hrk))
    have hinj : Set.InjOn (fun r => r * l) (Finset.Icc r0 (k - r0) : Set ℕ) := by
      intro a _ b _ hEq
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < l) hEq
    calc ∑ r ∈ Finset.Icc r0 (k - r0), (N.choose (r * l) : ℝ) * (phi N i (r * l)) ^ 2
        = ∑ t ∈ (Finset.Icc r0 (k - r0)).image (fun r => r * l), (N.choose t : ℝ) * (phi N i t) ^ 2 :=
          (Finset.sum_image (f := fun t => (N.choose t : ℝ) * (phi N i t) ^ 2)
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ t ∈ Finset.range (N + 1), (N.choose t : ℝ) * (phi N i t) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => by positivity)
      _ = (2 : ℝ) ^ N / (N.choose i : ℝ) := by
          have hp := parseval_Kraw N i
          have hcongr : ∀ t ∈ Finset.range (N + 1),
              (N.choose t : ℝ) * (phi N i t) ^ 2 =
              ((N.choose t : ℝ) * (Kraw N i t) ^ 2) / (N.choose i : ℝ) ^ 2 := by
            intro t _; unfold phi; ring
          rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, hp]
          field_simp
  have hsq_le : (∑ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) * phi N i (r * l)) ^ 2 ≤
      (Real.sqrt k * (k.choose r0 : ℝ) *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (r0 * l) : ℝ)))) ^ 2 := by
    rw [Finset.sum_congr rfl hfg]
    have hrhs_sq : (Real.sqrt k * (k.choose r0 : ℝ) *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (r0 * l) : ℝ)))) ^ 2 =
        ((k : ℝ) * ((k.choose r0 : ℝ) ^ 2 / (N.choose (r0 * l) : ℝ))) *
          ((2 : ℝ) ^ N / (N.choose i : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
      ring
    rw [hrhs_sq]
    exact le_trans hcs (mul_le_mul hsum_f hsum_g (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hrhs_nonneg : 0 ≤ Real.sqrt k * (k.choose r0 : ℝ) *
      Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (r0 * l) : ℝ))) := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nonneg]
  exact Real.sqrt_le_sqrt hsq_le

-- Single-term Parseval bound: |phi N i t| ≤ sqrt(2^N / (C(N, i) * C(N, t)))
lemma abs_phi_le_parseval {N i t : ℕ} (hi : i ≤ N) (ht : t ≤ N) :
    |phi N i t| ≤ Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose t : ℝ))) := by
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hNt_pos : (0 : ℝ) < (N.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hsingle : (N.choose t : ℝ) * (Kraw N i t) ^ 2 ≤ (2 : ℝ) ^ N * (N.choose i : ℝ) := by
    rw [← parseval_Kraw N i]
    exact Finset.single_le_sum (f := fun u => (N.choose u : ℝ) * (Kraw N i u) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hsq : (phi N i t) ^ 2 ≤ (2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose t : ℝ)) := by
    unfold phi
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

lemma card_A_eq_choose_mul_phi {k l i : ℕ} (hi : i ≤ k * l) :
    ((OMA.S_mo_418507.A k l i).card : ℝ) =
      ((k * l).choose i : ℝ) *
        ((∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * phi (k * l) i (r * l)) / (2 : ℝ) ^ k) := by
  have hNi_pos : (0 : ℝ) < ((k * l).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  rw [card_A_eq_macwilliams, ← mul_div_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ => by unfold phi; field_simp

lemma card_B_eq_choose_mul_phi {k l i : ℕ} (hi : i ≤ k * l) :
    ((OMA.S_mo_418507.B k l i).card : ℝ) =
      ((k * l).choose i : ℝ) *
        ((∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * phi (k * l) i (s * k)) / (2 : ℝ) ^ l) := by
  have hNi_pos : (0 : ℝ) < ((k * l).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  rw [card_B_eq_macwilliams, ← mul_div_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ => by unfold phi; field_simp

-- Mode 1 (Pure Spike): real form
lemma main_mode1_real {k l m : ℕ} (hl : 2 ≤ l) (hlk : l < k) (hi : 2 * m ≤ k * l)
    (hbound :
      Real.sqrt k * (k : ℝ) / (2 : ℝ) ^ k *
        Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose (2 * m) : ℝ) * ((k * l).choose l : ℝ))) +
      Real.sqrt l * (l : ℝ) / (2 : ℝ) ^ l *
        Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose (2 * m) : ℝ) * ((k * l).choose k : ℝ))) ≤
      2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  set N := k * l
  set i := 2 * m
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  suffices hdiff :
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * phi N i (r * l)) / (2 : ℝ) ^ k ≤
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * phi N i (s * k)) / (2 : ℝ) ^ l by
    have hR : ((OMA.S_mo_418507.A k l i).card : ℝ) ≤ ((OMA.S_mo_418507.B k l i).card : ℝ) := by
      rw [card_A_eq_choose_mul_phi hi, card_B_eq_choose_mul_phi hi]
      exact mul_le_mul_of_nonneg_left hdiff (le_of_lt hNi_pos)
    exact_mod_cast hR
  -- Split endpoints {0, k} and {0, l}
  have hsplitA : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * phi N i (r * l) =
      2 + ∑ r ∈ Finset.Icc 1 (k - 1), (k.choose r : ℝ) * phi N i (r * l) := by
    have hrange : Finset.range (k + 1) = insert 0 (insert k (Finset.Icc 1 (k - 1))) := by
      ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ insert k (Finset.Icc 1 (k - 1)) := by
      simp only [mem_insert, mem_Icc]; omega
    have hknot : k ∉ Finset.Icc 1 (k - 1) := by simp only [mem_Icc]; omega
    rw [hrange, Finset.sum_insert h0not, Finset.sum_insert hknot]
    have hphi0 : phi N i (0 * l) = 1 := by rw [zero_mul, phi_zero hi]
    have hphiN : phi N i (k * l) = 1 := by
      have := phi_symm N m 0 (Nat.zero_le N)
      rw [Nat.sub_zero, phi_zero hi] at this
      exact this
    rw [hphi0, hphiN, Nat.choose_zero_right, Nat.choose_self]
    push_cast; ring
  have hsplitB : ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * phi N i (s * k) =
      2 + ∑ s ∈ Finset.Icc 1 (l - 1), (l.choose s : ℝ) * phi N i (s * k) := by
    have hrange : Finset.range (l + 1) = insert 0 (insert l (Finset.Icc 1 (l - 1))) := by
      ext s; simp only [mem_range, mem_insert, mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ insert l (Finset.Icc 1 (l - 1)) := by
      simp only [mem_insert, mem_Icc]; omega
    have hlnot : l ∉ Finset.Icc 1 (l - 1) := by simp only [mem_Icc]; omega
    rw [hrange, Finset.sum_insert h0not, Finset.sum_insert hlnot]
    have hphi0 : phi N i (0 * k) = 1 := by rw [zero_mul, phi_zero hi]
    have hphiN : phi N i (l * k) = 1 := by
      have := phi_symm N m 0 (Nat.zero_le N)
      rw [Nat.sub_zero, phi_zero hi] at this
      rw [show l * k = N by dsimp [N]; ring]
      exact this
    rw [hphi0, hphiN, Nat.choose_zero_right, Nat.choose_self]
    push_cast; ring
  have htailA := cauchy_schwarz_kraw_tail (k := k) (l := l) (i := i) (r0 := 1)
    hl (by omega) le_rfl (by omega) hi
  simp only [Nat.choose_one_right, one_mul] at htailA
  have htailB := cauchy_schwarz_kraw_tail (k := l) (l := k) (i := i) (r0 := 1)
    (by omega) (by omega) le_rfl (by omega) (by simpa [mul_comm] using hi)
  simp only [Nat.choose_one_right, one_mul, mul_comm l k] at htailB
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hA_le : (∑ r ∈ Finset.Icc 1 (k - 1), (k.choose r : ℝ) * phi N i (r * l)) / (2 : ℝ) ^ k ≤
      Real.sqrt k * (k : ℝ) / (2 : ℝ) ^ k *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose l : ℝ))) := by
    have h1 := (abs_le.mp htailA).2
    rw [div_le_iff₀ h2k_pos]
    calc ∑ r ∈ Finset.Icc 1 (k - 1), (k.choose r : ℝ) * phi N i (r * l)
        ≤ Real.sqrt k * (k : ℝ) * Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose l : ℝ))) := h1
      _ = Real.sqrt k * (k : ℝ) / (2 : ℝ) ^ k *
            Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose l : ℝ))) * (2 : ℝ) ^ k := by
          field_simp
  have hB_ge : -(Real.sqrt l * (l : ℝ) / (2 : ℝ) ^ l *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose k : ℝ)))) ≤
      (∑ s ∈ Finset.Icc 1 (l - 1), (l.choose s : ℝ) * phi N i (s * k)) / (2 : ℝ) ^ l := by
    have h1 := (abs_le.mp htailB).1
    rw [le_div_iff₀ h2l_pos]
    have hmul : -(Real.sqrt l * (l : ℝ) / (2 : ℝ) ^ l *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose k : ℝ)))) * (2 : ℝ) ^ l =
        -(Real.sqrt l * (l : ℝ) * Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose k : ℝ)))) := by
      field_simp
    rw [hmul]; exact h1
  rw [hsplitA, hsplitB, add_div, add_div]
  linarith

-- Mode 2 when tCut = N / 2 (zero error!)
lemma main_mode2_half {k l m T : ℕ} (hl : 2 ≤ l) (hlk : l < k)
    (hm : 1 ≤ m) (h2i : 4 * m < k * l) (h2T : 2 * T ≤ k * l)
    (hdisc : 4 * ((2 * m : ℕ) : ℝ) * ((k * l - 2 * m : ℕ) : ℝ) ≤ ((k * l - 2 * T : ℕ) : ℝ) ^ 2)
    (hhalf : (k * l) / 2 ≤ T + 1) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  set N := k * l
  set i := 2 * m
  have hi : i ≤ N := by omega
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  obtain ⟨_, hK1, hK2⟩ := Kraw_riccati_triple (by omega : 2 ≤ i) (by omega : 2 * i < N) h2T hdisc
  have hconv : ∀ a ∈ Finset.Icc 1 (N - 1), 0 ≤ d2 (phi N i) a := by
    intro a ha
    have ha1 := (mem_Icc.mp ha).1
    have haN := (mem_Icc.mp ha).2
    by_cases hle : a ≤ N / 2
    · by_cases hlt : a + 1 ≤ N / 2
      · -- a - 1 ≤ T + 1 and a + 1 ≤ N
        have hd := Kraw_diff2 N i (a - 1) (by omega) (by omega)
        have hsub : a - 1 + 1 = a := by omega
        have hsub2 : a - 1 + 2 = a + 1 := by omega
        rw [hsub, hsub2] at hd
        have hpos := hK2 (a - 1) (by omega)
        unfold d2 phi
        have hcomb : Kraw N i (a - 1) / (N.choose i : ℝ) - 2 * (Kraw N i a / (N.choose i : ℝ)) +
            Kraw N i (a + 1) / (N.choose i : ℝ) =
            (Kraw N i (a + 1) - 2 * Kraw N i a + Kraw N i (a - 1)) / (N.choose i : ℝ) := by ring
        rw [hcomb, hd]
        positivity
      · -- a = N / 2: either N = 2*a (so phi(a+1) = phi(a-1)) or N = 2*a + 1 (so phi(a+1) = phi(a))
        have haEq : a = N / 2 := by omega
        have hdec : phi N i a < phi N i (a - 1) := by
          unfold phi
          have hd := Kraw_diff N i (a - 1) (by omega) (by omega)
          rw [show a - 1 + 1 = a by omega] at hd
          have hpos := hK1 (a - 1) (by omega)
          rw [div_lt_div_iff_of_pos_right hNi_pos]
          linarith
        unfold d2
        rcases Nat.even_or_odd N with ⟨h, hN⟩ | ⟨h, hN⟩
        · have hsym : phi N i (a + 1) = phi N i (a - 1) := by
            have := phi_symm N m (a - 1) (by omega)
            rw [show N - (a - 1) = a + 1 by omega] at this
            exact this
          rw [hsym]; linarith
        · have hsym : phi N i (a + 1) = phi N i a := by
            have := phi_symm N m a (by omega)
            rw [show N - a = a + 1 by omega] at this
            exact this
          rw [hsym]; linarith
    · -- a > N / 2: use symmetry d2 phi a = d2 phi (N - a)
      have hb : N - a ≤ N / 2 := by omega
      have hsym : d2 (phi N i) a = d2 (phi N i) (N - a) := by
        unfold d2
        have h1 : N - a - 1 = N - (a + 1) := by omega
        have h2 : N - a + 1 = N - (a - 1) := by omega
        rw [h1, h2, phi_symm N m (a + 1) (by omega), phi_symm N m a (by omega),
          phi_symm N m (a - 1) (by omega)]
        ring
      rw [hsym]
      set b := N - a
      have hb1 : 1 ≤ b := by omega
      by_cases hlt : b + 1 ≤ N / 2
      · have hd := Kraw_diff2 N i (b - 1) (by omega) (by omega)
        rw [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega] at hd
        have hpos := hK2 (b - 1) (by omega)
        unfold d2 phi
        have hcomb : Kraw N i (b - 1) / (N.choose i : ℝ) - 2 * (Kraw N i b / (N.choose i : ℝ)) +
            Kraw N i (b + 1) / (N.choose i : ℝ) =
            (Kraw N i (b + 1) - 2 * Kraw N i b + Kraw N i (b - 1)) / (N.choose i : ℝ) := by ring
        rw [hcomb, hd]
        positivity
      · have hbEq : b = N / 2 := by omega
        have hdec : phi N i b < phi N i (b - 1) := by
          unfold phi
          have hd := Kraw_diff N i (b - 1) (by omega) (by omega)
          rw [show b - 1 + 1 = b by omega] at hd
          have hpos := hK1 (b - 1) (by omega)
          rw [div_lt_div_iff_of_pos_right hNi_pos]
          linarith
        unfold d2
        rcases Nat.even_or_odd N with ⟨h, hN⟩ | ⟨h, hN⟩
        · have hsym' : phi N i (b + 1) = phi N i (b - 1) := by
            have := phi_symm N m (b - 1) (by omega)
            rw [show N - (b - 1) = b + 1 by omega] at this
            exact this
          rw [hsym']; linarith
        · have hsym' : phi N i (b + 1) = phi N i b := by
            have := phi_symm N m b (by omega)
            rw [show N - b = b + 1 by omega] at this
            exact this
          rw [hsym']; linarith
  have hpeel := discrete_convex_order_peeled hl hlk (phi N i) (phi_symm N m) hconv
  have hge0 : 0 ≤ (∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 (phi N i) b) *
      (2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k) := by
    have hlN : l ≤ N - 1 := by
      have : l + 1 ≤ k * l := by nlinarith
      dsimp [N]; omega
    apply mul_nonneg
    · refine Finset.sum_nonneg fun b hb => mul_nonneg (Nat.cast_nonneg _) (hconv b ?_)
      rw [mem_Icc] at hb ⊢; omega
    · have hpow : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (le_of_lt hlk)
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) < (2 : ℝ) ^ l) hpow
      linarith
  have hdiff : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * phi N i (r * l)) / (2 : ℝ) ^ k ≤
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * phi N i (s * k)) / (2 : ℝ) ^ l := by linarith
  have hR : ((OMA.S_mo_418507.A k l i).card : ℝ) ≤ ((OMA.S_mo_418507.B k l i).card : ℝ) := by
    rw [card_A_eq_choose_mul_phi hi, card_B_eq_choose_mul_phi hi]
    exact mul_le_mul_of_nonneg_left hdiff (le_of_lt hNi_pos)
  exact_mod_cast hR

-- Helper: fraction of binomial weight strictly in the middle (tCut < r*l < N - tCut)
lemma sum_choose_mid_eq {k l tCut : ℕ} (hl : 1 ≤ l) (htCut_lt : tCut < (k * l) / 2) :
    (∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < k * l - tCut then (1 : ℝ) else 0)) / (2 : ℝ) ^ k =
      1 - (2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k := by
  set N := k * l
  set r0 := tCut / l + 1
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hr_iff : ∀ r ≤ k, (tCut < r * l ∧ r * l < N - tCut) ↔ r ∈ Finset.Icc r0 (k - r0) := by
    intro r hrk
    rw [mem_Icc]
    have h1 : tCut < r * l ↔ r0 ≤ r := by
      dsimp only [r0]
      constructor
      · intro hlt; by_contra hle
        have hrl : r * l ≤ (tCut / l) * l := Nat.mul_le_mul_right l (by omega)
        have := Nat.div_mul_le_self tCut l; omega
      · intro hge
        have hlt : tCut < (tCut / l + 1) * l := by
          have := Nat.lt_div_mul_add (a := tCut) (b := l) (by omega); nlinarith
        have hmul : (tCut / l + 1) * l ≤ r * l := Nat.mul_le_mul_right l hge
        omega
    have h2 : r * l < N - tCut ↔ r ≤ k - r0 := by
      have hsub : N - r * l = (k - r) * l := by dsimp [N]; rw [Nat.mul_sub_right_distrib]
      have hrlN : r * l ≤ N := by dsimp [N]; exact Nat.mul_le_mul_right l hrk
      have hlt_iff : r * l < N - tCut ↔ tCut < (k - r) * l := by omega
      rw [hlt_iff]
      have h1' : tCut < (k - r) * l ↔ r0 ≤ k - r := by
        dsimp only [r0]
        constructor
        · intro hlt; by_contra hle
          have hrl : (k - r) * l ≤ (tCut / l) * l := Nat.mul_le_mul_right l (by omega)
          have := Nat.div_mul_le_self tCut l; omega
        · intro hge
          have hlt : tCut < (tCut / l + 1) * l := by
            have := Nat.lt_div_mul_add (a := tCut) (b := l) (by omega); nlinarith
          have hmul : (tCut / l + 1) * l ≤ (k - r) * l := Nat.mul_le_mul_right l hge
          omega
      rw [h1']; omega
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
  have h2k : 2 * (tCut / l) < k := by
    have hmul : (tCut / l) * l ≤ tCut := Nat.div_mul_le_self tCut l
    have h2t : 2 * tCut < k * l := by omega
    have h2m : 2 * (tCut / l) * l < k * l := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right h2m
  have htail_disj : Disjoint (Finset.range r0) (Finset.Icc (k - (tCut / l)) k) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := Finset.mem_range.mp hr1
    have h2 := (mem_Icc.mp hr2).1
    dsimp only [r0] at h1; omega
  have hpart : Finset.range (k + 1) =
      Finset.Icc r0 (k - r0) ∪ (Finset.range r0 ∪ Finset.Icc (k - (tCut / l)) k) := by
    ext r; simp only [mem_range, mem_union, mem_Icc]; dsimp only [r0]; omega
  have hdisj2 : Disjoint (Finset.Icc r0 (k - r0)) (Finset.range r0 ∪ Finset.Icc (k - (tCut / l)) k) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [mem_Icc] at hr1
    rcases mem_union.mp hr2 with h2 | h2
    · rw [mem_range] at h2; omega
    · rw [mem_Icc] at h2; dsimp only [r0] at hr1; omega
  have hsum_top : ∑ r ∈ Finset.Icc (k - (tCut / l)) k, (k.choose r : ℝ) =
      ∑ r ∈ Finset.range r0, (k.choose r : ℝ) := by
    refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [mem_Icc] at hr; rw [mem_range]; dsimp only [r0]; omega
    · intro r1 hr1 r2 hr2 hEq; rw [mem_Icc] at hr1 hr2; omega
    · intro r hr; rw [mem_range] at hr; dsimp only [r0] at hr
      exact ⟨k - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [mem_Icc] at hr; rw [Nat.choose_symm hr.2]
  have hmid_eq : ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then (1 : ℝ) else 0) =
      ∑ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) := by
    have hcongr : ∀ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then (1 : ℝ) else 0) =
        if r ∈ Finset.Icc r0 (k - r0) then (k.choose r : ℝ) else 0 := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [hr_iff r hrk]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
    congr 1; ext r; simp only [mem_filter, mem_range, mem_Icc]; dsimp only [r0]; omega
  have htot := sum_choose_eq_two_pow k
  rw [hpart, Finset.sum_union hdisj2, Finset.sum_union htail_disj, hsum_top] at htot
  rw [hmid_eq]
  have : ∑ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) =
      (2 : ℝ) ^ k - 2 * ∑ r ∈ Finset.range r0, (k.choose r : ℝ) := by linarith
  rw [this, sub_div, div_self h2k_pos.ne']

-- Helper: lower bound on ∑_{b=1}^l b * d2 ψ b when ψ agrees with phi - const on [0, tCut]
lemma sum_b_d2_ge_max {N i l tCut : ℕ} (hl : 2 ≤ l) (hi2 : 2 ≤ i) (hiN : 2 * i < N)
    (hlN : l ≤ N - 1) (htCut_ge : l ≤ tCut) (htCut_lt : tCut < N / 2)
    (ψ : ℕ → ℝ) (hconv : ∀ a ∈ Finset.Icc 1 (N - 1), 0 ≤ d2 ψ a)
    (hd2_lt : ∀ a, 1 ≤ a → a < tCut → d2 ψ a = 4 * Kraw (N - 2) (i - 2) (a - 1) / (N.choose i : ℝ)) :
    max (4 * (i : ℝ) * ((i : ℝ) - 1))
      ((i : ℝ) * ((i : ℝ) - 1) * ((min l (min (tCut - 1) (N / (4 * i))) : ℕ) : ℝ) *
        (((min l (min (tCut - 1) (N / (4 * i))) : ℕ) : ℝ) + 1)) /
      ((N : ℝ) * ((N : ℝ) - 1)) ≤
      ∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b := by
  have hi : i ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hch2 : (4 : ℝ) * ((N - 2).choose (i - 2) : ℝ) / (N.choose i : ℝ) =
      4 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have hnat1 := Nat.add_one_mul_choose_eq (N - 1) (i - 1)
    have hnat2 := Nat.add_one_mul_choose_eq (N - 2) (i - 2)
    have hN1 : N - 1 + 1 = N := by omega
    have hi1 : i - 1 + 1 = i := by omega
    have hN2 : N - 2 + 1 = N - 1 := by omega
    have hi2' : i - 2 + 1 = i - 1 := by omega
    rw [hN1, hi1] at hnat1
    rw [hN2, hi2'] at hnat2
    have hprod : N * (N - 1) * (N - 2).choose (i - 2) = i * (i - 1) * N.choose i := by
      calc N * (N - 1) * (N - 2).choose (i - 2)
          = N * ((N - 1) * (N - 2).choose (i - 2)) := by ring
        _ = N * ((N - 1).choose (i - 1) * (i - 1)) := by rw [← hnat2]
        _ = (N * (N - 1).choose (i - 1)) * (i - 1) := by ring
        _ = (N.choose i * i) * (i - 1) := by rw [← hnat1]
        _ = i * (i - 1) * N.choose i := by ring
    have hprodR : (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose (i - 2) : ℝ) =
        (i : ℝ) * ((i : ℝ) - 1) * (N.choose i : ℝ) := by
      have h' : ((N * (N - 1) * (N - 2).choose (i - 2) : ℕ) : ℝ) =
          ((i * (i - 1) * N.choose i : ℕ) : ℝ) := by exact_mod_cast hprod
      push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ i)] at h'
      linarith
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    field_simp; linarith
  have hterm1 : 4 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) ≤
      ∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b := by
    have h1mem : 1 ∈ Finset.Icc 1 l := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun b : ℕ => (b : ℝ) * d2 ψ b)
      (fun b hb => mul_nonneg (Nat.cast_nonneg _) (hconv b (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,
        le_trans (mem_Icc.mp hb).2 hlN⟩))) h1mem
    rw [Nat.cast_one, one_mul, hd2_lt 1 le_rfl (by omega), Nat.sub_self, Kraw_zero, hch2] at hle
    exact hle
  set t1 := min l (min (tCut - 1) (N / (4 * i)))
  have hterm2 : (i : ℝ) * ((i : ℝ) - 1) * (t1 : ℝ) * ((t1 : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) - 1)) ≤
      ∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b := by
    have hsub : Finset.Icc 1 t1 ⊆ Finset.Icc 1 l :=
      Finset.Icc_subset_Icc_right (min_le_left _ _)
    have hge_half : ∀ b ∈ Finset.Icc 1 t1,
        2 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) ≤ d2 ψ b := by
      intro b hb
      have hb1 := (mem_Icc.mp hb).1
      have hbt1 := (mem_Icc.mp hb).2
      have hbtCut : b < tCut := by
        have : t1 ≤ tCut - 1 := le_trans (min_le_right _ _) (min_le_left _ _)
        omega
      rw [hd2_lt b hb1 hbtCut]
      have hN2pos : 1 ≤ N - 2 := by omega
      have hi2le : i - 2 ≤ N - 2 := by omega
      have hchN2_pos : (0 : ℝ) < ((N - 2).choose (i - 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos hi2le
      have hphi2 : (1 / 2 : ℝ) ≤ phi (N - 2) (i - 2) (b - 1) := by
        by_cases hi2_0 : i - 2 = 0
        · rw [hi2_0]
          have hK0' : Kraw (N - 2) 0 (b - 1) = 1 := by
            unfold Kraw; simp [Polynomial.coeff_zero_eq_eval_zero]
          unfold phi; rw [hK0']; simp; norm_num
        · have hlin := phi_ge_one_sub_linear hN2pos (by omega : 1 ≤ i - 2) hi2le (b - 1) (by omega)
          have hbt1_div : b * (4 * i) ≤ N := by
            have h1 : t1 ≤ N / (4 * i) := le_trans (min_le_right _ _) (min_le_right _ _)
            have h2 : t1 * (4 * i) ≤ N :=
              le_trans (Nat.mul_le_mul_right _ h1) (Nat.div_mul_le_self N (4 * i))
            nlinarith
          have hfrac_le : 2 * ((i - 2 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h1 : 4 * (i - 2) * (b - 1) ≤ N - 2 := by
              rcases eq_or_lt_of_le hb1 with rfl | hb2
              · simp
              · zify [hi2, show 1 ≤ b by omega, show 2 ≤ N by omega]
                have hdivZ : (b : ℤ) * (4 * (i : ℤ)) ≤ (N : ℤ) := by exact_mod_cast hbt1_div
                have hiZ : (2 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi2
                have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb2
                nlinarith
            have h1R : (4 : ℝ) * ((i - 2 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
              exact_mod_cast h1
            linarith
          linarith
      have hK_ge : (1 / 2 : ℝ) * ((N - 2).choose (i - 2) : ℝ) ≤ Kraw (N - 2) (i - 2) (b - 1) := by
        unfold phi at hphi2
        exact (le_div_iff₀ hchN2_pos).mp hphi2
      calc 2 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))
          = (1 / 2 : ℝ) * (4 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) := by ring
        _ = (1 / 2 : ℝ) * (4 * ((N - 2).choose (i - 2) : ℝ) / (N.choose i : ℝ)) := by rw [← hch2]
        _ = 4 * ((1 / 2 : ℝ) * ((N - 2).choose (i - 2) : ℝ)) / (N.choose i : ℝ) := by ring
        _ ≤ 4 * Kraw (N - 2) (i - 2) (b - 1) / (N.choose i : ℝ) := by gcongr
    have hsum_id : ∑ b ∈ Finset.Icc 1 t1, (b : ℝ) = (t1 : ℝ) * ((t1 : ℝ) + 1) / 2 := by
      have hnat : 2 * ∑ b ∈ Finset.Icc 1 t1, b = t1 * (t1 + 1) := by
        induction t1 with
        | zero => simp
        | succ n ih =>
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
          ring
      have hR : (2 : ℝ) * ((∑ b ∈ Finset.Icc 1 t1, b : ℕ) : ℝ) = ((t1 * (t1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum] at hR
      push_cast at hR
      linarith
    calc (i : ℝ) * ((i : ℝ) - 1) * (t1 : ℝ) * ((t1 : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) - 1))
        = ((t1 : ℝ) * ((t1 : ℝ) + 1) / 2) * (2 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) := by
            ring
      _ = (∑ b ∈ Finset.Icc 1 t1, (b : ℝ)) * (2 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) := by
            rw [hsum_id]
      _ = ∑ b ∈ Finset.Icc 1 t1, (b : ℝ) * (2 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ b ∈ Finset.Icc 1 t1, (b : ℝ) * d2 ψ b :=
            Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hge_half b hb) (Nat.cast_nonneg _)
      _ ≤ ∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b hb _ =>
              mul_nonneg (Nat.cast_nonneg _) (hconv b (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,
                le_trans (mem_Icc.mp hb).2 hlN⟩)))
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    nlinarith
  rw [div_le_iff₀ hden_pos, max_le_iff]
  exact ⟨(div_le_iff₀ hden_pos).mp hterm1, (div_le_iff₀ hden_pos).mp hterm2⟩

-- Mode 2 (l ≤ tCut < N / 2): full real theorem!
lemma main_mode2_real {k l m T tCut : ℕ} (hl : 2 ≤ l) (hlk : l < k)
    (hm : 1 ≤ m) (h2i : 4 * m < k * l) (h2T : 2 * T ≤ k * l)
    (hdisc : 4 * ((2 * m : ℕ) : ℝ) * ((k * l - 2 * m : ℕ) : ℝ) ≤ ((k * l - 2 * T : ℕ) : ℝ) ^ 2)
    (htCut_ge : l ≤ tCut) (htCut_le : tCut ≤ T + 1) (htCut_lt : tCut < (k * l) / 2)
    (H errA errB errQ : ℝ)
    (hH_le : H ≤ max (4 * ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1))
        (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1) *
          ((min l (min (tCut - 1) ((k * l) / (8 * m))) : ℕ) : ℝ) *
          (((min l (min (tCut - 1) ((k * l) / (8 * m))) : ℕ) : ℝ) + 1)) /
        (((k * l : ℕ) : ℝ) * (((k * l : ℕ) : ℝ) - 1)))
    (herrA : (tCut / l + 1 ≤ k / 2 →
      Real.sqrt k * (k.choose (tCut / l + 1) : ℝ) / (2 : ℝ) ^ k *
        Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose (2 * m) : ℝ) *
          ((k * l).choose ((tCut / l + 1) * l) : ℝ))) ≤ errA) ∧ 0 ≤ errA)
    (herrB : (tCut / k + 1 ≤ l / 2 →
      Real.sqrt l * (l.choose (tCut / k + 1) : ℝ) / (2 : ℝ) ^ l *
        Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose (2 * m) : ℝ) *
          ((k * l).choose ((tCut / k + 1) * k) : ℝ))) ≤ errB) ∧ 0 ≤ errB)
    (herrQ : max (0 : ℝ)
      ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
       (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l) *
      Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose (2 * m) : ℝ) * ((k * l).choose tCut : ℝ))) ≤ errQ)
    (hmain : errA + errB + errQ ≤ H * (2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k)) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  set N := k * l
  set i := 2 * m
  have hi : i ≤ N := by omega
  have hlN : l ≤ N - 1 := by
    have : l + 1 ≤ k * l := by nlinarith
    dsimp [N]; omega
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  obtain ⟨hK0, hK1, hK2⟩ := Kraw_riccati_triple (by omega : 2 ≤ i) (by omega : 2 * i < N) h2T hdisc
  have hphi_pos : ∀ t ≤ tCut, 0 < phi N i t := fun t ht => div_pos (hK0 t (by omega)) hNi_pos
  have hphi_dec : ∀ t ≤ tCut, phi N i (t + 1) < phi N i t := by
    intro t ht
    unfold phi
    have hd := Kraw_diff N i t (by omega) (by omega)
    have hpos := hK1 t (by omega)
    rw [div_lt_div_iff_of_pos_right hNi_pos]
    linarith
  have hphi_anti : ∀ a b, a ≤ b → b ≤ tCut → phi N i b ≤ phi N i a := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact le_trans (le_of_lt (hphi_dec b (by omega))) (ih (by omega))
  let ψ : ℕ → ℝ := fun t =>
    if t ≤ tCut ∨ N - tCut ≤ t then phi N i t - phi N i tCut else 0
  have hψ_symm : ∀ t ≤ N, ψ (N - t) = ψ t := by
    intro t ht
    dsimp only [ψ]
    have hiff : (N - t ≤ tCut ∨ N - tCut ≤ N - t) ↔ (t ≤ tCut ∨ N - tCut ≤ t) := by omega
    by_cases h : t ≤ tCut ∨ N - tCut ≤ t
    · rw [if_pos (hiff.mpr h), if_pos h, phi_symm N m t ht]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hψ_nonneg : ∀ t ≤ N, 0 ≤ ψ t := by
    intro t ht
    dsimp only [ψ]
    split_ifs with h
    · rcases h with h1 | h2
      · linarith [hphi_anti t tCut h1 le_rfl]
      · have hsym := phi_symm N m (N - t) (by omega)
        rw [Nat.sub_sub_self ht] at hsym
        change phi N i t = phi N i (N - t) at hsym
        rw [hsym]
        linarith [hphi_anti (N - t) tCut (by omega) le_rfl]
    · exact le_rfl
  have hψ_eq_phi : ∀ t ≤ tCut, ψ t = phi N i t - phi N i tCut := fun t ht => by
    dsimp only [ψ]; rw [if_pos (Or.inl ht)]
  have hψ_zero_mid : ∀ t, tCut ≤ t → t ≤ N - tCut → ψ t = 0 := by
    intro t h1 h2
    dsimp only [ψ]
    by_cases h : t ≤ tCut ∨ N - tCut ≤ t
    · rw [if_pos h]
      rcases h with hle | hge
      · have : t = tCut := by omega
        subst this; ring
      · have : t = N - tCut := by omega
        subst this; rw [phi_symm N m tCut (by omega)]; ring
    · rw [if_neg h]
  have hd2_lt : ∀ a, 1 ≤ a → a < tCut → d2 ψ a = 4 * Kraw (N - 2) (i - 2) (a - 1) / (N.choose i : ℝ) := by
    intro a ha1 halt
    unfold d2
    rw [hψ_eq_phi (a - 1) (by omega), hψ_eq_phi a (by omega), hψ_eq_phi (a + 1) (by omega)]
    have hd := Kraw_diff2 N i (a - 1) (by omega) (by omega)
    rw [show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega] at hd
    unfold phi
    have hcomb : (Kraw N i (a - 1) / (N.choose i : ℝ) - Kraw N i tCut / (N.choose i : ℝ)) -
        2 * (Kraw N i a / (N.choose i : ℝ) - Kraw N i tCut / (N.choose i : ℝ)) +
        (Kraw N i (a + 1) / (N.choose i : ℝ) - Kraw N i tCut / (N.choose i : ℝ)) =
        (Kraw N i (a + 1) - 2 * Kraw N i a + Kraw N i (a - 1)) / (N.choose i : ℝ) := by ring
    rw [hcomb, hd]
  have hψ_conv : ∀ a ∈ Finset.Icc 1 (N - 1), 0 ≤ d2 ψ a := by
    intro a ha
    have ha1 := (mem_Icc.mp ha).1
    have haN := (mem_Icc.mp ha).2
    by_cases hlt : a < tCut
    · rw [hd2_lt a ha1 hlt]
      exact div_nonneg (mul_nonneg (by norm_num) (le_of_lt (hK2 (a - 1) (by omega)))) (le_of_lt hNi_pos)
    · by_cases heq : a = tCut
      · rw [heq]; unfold d2
        rw [hψ_zero_mid tCut le_rfl (by omega), hψ_zero_mid (tCut + 1) (by omega) (by omega)]
        linarith [hψ_nonneg (tCut - 1) (by omega)]
      · by_cases hmid : a < N - tCut
        · unfold d2
          rw [hψ_zero_mid a (by omega) (by omega)]
          linarith [hψ_nonneg (a - 1) (by omega), hψ_nonneg (a + 1) (by omega)]
        · have hsym : d2 ψ a = d2 ψ (N - a) := by
            unfold d2
            have h1 : N - a - 1 = N - (a + 1) := by omega
            have h2 : N - a + 1 = N - (a - 1) := by omega
            rw [h1, h2, hψ_symm (a + 1) (by omega), hψ_symm a (by omega), hψ_symm (a - 1) (by omega)]
            ring
          rw [hsym]
          by_cases heq' : N - a = tCut
          · rw [heq']; unfold d2
            rw [hψ_zero_mid tCut le_rfl (by omega), hψ_zero_mid (tCut + 1) (by omega) (by omega)]
            linarith [hψ_nonneg (tCut - 1) (by omega)]
          · rw [hd2_lt (N - a) (by omega) (by omega)]
            exact div_nonneg (mul_nonneg (by norm_num) (le_of_lt (hK2 (N - a - 1) (by omega))))
              (le_of_lt hNi_pos)
  have hH_lb : H ≤ ∑ b ∈ Finset.Icc 1 l, (b : ℝ) * d2 ψ b := by
    have hsum := sum_b_d2_ge_max hl (by omega : 2 ≤ i) (by omega : 2 * i < N) hlN htCut_ge htCut_lt ψ hψ_conv hd2_lt
    have h8 : 4 * i = 8 * m := by dsimp [i]; ring
    rw [h8] at hsum
    exact le_trans hH_le hsum
  have hpeel := discrete_convex_order_peeled hl hlk ψ hψ_symm hψ_conv
  have hg_pos : 0 ≤ 2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k := by
    have hpow : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (le_of_lt hlk)
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) h2l_pos hpow
    linarith
  have hψ_diff : H * (2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k) ≤
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * ψ (s * k)) / (2 : ℝ) ^ l -
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ψ (r * l)) / (2 : ℝ) ^ k :=
    le_trans (mul_le_mul_of_nonneg_right hH_lb hg_pos) hpeel
  have hdecomp : ∀ t ≤ N, phi N i t =
      phi N i tCut + ψ t + (if tCut < t ∧ t < N - tCut then phi N i t else 0) -
        (if tCut < t ∧ t < N - tCut then phi N i tCut else 0) := by
    intro t _
    dsimp only [ψ]
    by_cases h : t ≤ tCut ∨ N - tCut ≤ t
    · have hnot : ¬ (tCut < t ∧ t < N - tCut) := by omega
      rw [if_pos h, if_neg hnot, if_neg hnot]; ring
    · have hmid : tCut < t ∧ t < N - tCut := by omega
      rw [if_neg h, if_pos hmid, if_pos hmid]; ring
  set r0 := tCut / l + 1
  set s0 := tCut / k + 1
  have hr_iff : ∀ r ≤ k, (tCut < r * l ∧ r * l < N - tCut) ↔ r ∈ Finset.Icc r0 (k - r0) := by
    intro r hrk
    rw [mem_Icc]
    have h1 : tCut < r * l ↔ r0 ≤ r := by
      dsimp only [r0]; constructor
      · intro hlt; by_contra hle
        have := Nat.mul_le_mul_right l (by omega : r ≤ tCut / l)
        have := Nat.div_mul_le_self tCut l; omega
      · intro hge
        have := Nat.lt_div_mul_add (a := tCut) (b := l) (by omega)
        have := Nat.mul_le_mul_right l hge; nlinarith
    have h2 : r * l < N - tCut ↔ r ≤ k - r0 := by
      have hsub : N - r * l = (k - r) * l := by dsimp [N]; rw [Nat.mul_sub_right_distrib]
      have hrlN : r * l ≤ N := by dsimp [N]; exact Nat.mul_le_mul_right l hrk
      have h1' : tCut < (k - r) * l ↔ r0 ≤ k - r := by
        dsimp only [r0]; constructor
        · intro hlt; by_contra hle
          have := Nat.mul_le_mul_right l (by omega : k - r ≤ tCut / l)
          have := Nat.div_mul_le_self tCut l; omega
        · intro hge
          have := Nat.lt_div_mul_add (a := tCut) (b := l) (by omega)
          have := Nat.mul_le_mul_right l hge; nlinarith
      omega
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
  have hs_iff : ∀ s ≤ l, (tCut < s * k ∧ s * k < N - tCut) ↔ s ∈ Finset.Icc s0 (l - s0) := by
    intro s hsl
    rw [mem_Icc]
    have h1 : tCut < s * k ↔ s0 ≤ s := by
      dsimp only [s0]; constructor
      · intro hlt; by_contra hle
        have := Nat.mul_le_mul_right k (by omega : s ≤ tCut / k)
        have := Nat.div_mul_le_self tCut k; omega
      · intro hge
        have := Nat.lt_div_mul_add (a := tCut) (b := k) (by omega)
        have := Nat.mul_le_mul_right k hge; nlinarith
    have h2 : s * k < N - tCut ↔ s ≤ l - s0 := by
      have hsub : N - s * k = (l - s) * k := by dsimp [N]; rw [Nat.mul_sub_right_distrib, mul_comm k l]
      have hskN : s * k ≤ N := by dsimp [N]; nlinarith
      have h1' : tCut < (l - s) * k ↔ s0 ≤ l - s := by
        dsimp only [s0]; constructor
        · intro hlt; by_contra hle
          have := Nat.mul_le_mul_right k (by omega : l - s ≤ tCut / k)
          have := Nat.div_mul_le_self tCut k; omega
        · intro hge
          have := Nat.lt_div_mul_add (a := tCut) (b := k) (by omega)
          have := Nat.mul_le_mul_right k hge; nlinarith
      omega
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
  have hmidA_le : (∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then phi N i (r * l) else 0)) / (2 : ℝ) ^ k ≤
      errA := by
    have hsum_eq : ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then phi N i (r * l) else 0) =
        ∑ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) * phi N i (r * l) := by
      have hcongr : ∀ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then phi N i (r * l) else 0) =
          if r ∈ Finset.Icc r0 (k - r0) then (k.choose r : ℝ) * phi N i (r * l) else 0 := by
        intro r hr
        simp only [hr_iff r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      congr 1; ext r; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le (le_trans (mem_Icc.mp h).2 (Nat.sub_le k r0))), h⟩⟩
    rw [hsum_eq]
    by_cases hr0_half : r0 ≤ k / 2
    · have hcs := cauchy_schwarz_kraw_tail (k := k) (l := l) (i := i) (r0 := r0)
        hl (by omega) (Nat.succ_pos _) hr0_half hi
      have h1 := (abs_le.mp hcs).2
      have hdiv : (∑ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) * phi N i (r * l)) / (2 : ℝ) ^ k ≤
          Real.sqrt k * (k.choose r0 : ℝ) / (2 : ℝ) ^ k *
            Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (r0 * l) : ℝ))) := by
        rw [div_le_iff₀ h2k_pos]
        calc ∑ r ∈ Finset.Icc r0 (k - r0), (k.choose r : ℝ) * phi N i (r * l)
            ≤ Real.sqrt k * (k.choose r0 : ℝ) *
                Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (r0 * l) : ℝ))) := h1
          _ = Real.sqrt k * (k.choose r0 : ℝ) / (2 : ℝ) ^ k *
                Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (r0 * l) : ℝ))) * (2 : ℝ) ^ k := by
              field_simp
      exact le_trans hdiv (herrA.1 hr0_half)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_div]; exact herrA.2
  have hmidB_ge : -errB ≤ (∑ s ∈ Finset.range (l + 1),
      (l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then phi N i (s * k) else 0)) / (2 : ℝ) ^ l := by
    have hsum_eq : ∑ s ∈ Finset.range (l + 1),
        (l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then phi N i (s * k) else 0) =
        ∑ s ∈ Finset.Icc s0 (l - s0), (l.choose s : ℝ) * phi N i (s * k) := by
      have hcongr : ∀ s ∈ Finset.range (l + 1),
          (l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then phi N i (s * k) else 0) =
          if s ∈ Finset.Icc s0 (l - s0) then (l.choose s : ℝ) * phi N i (s * k) else 0 := by
        intro s hs
        simp only [hs_iff s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      congr 1; ext s; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le (le_trans (mem_Icc.mp h).2 (Nat.sub_le l s0))), h⟩⟩
    rw [hsum_eq]
    by_cases hs0_half : s0 ≤ l / 2
    · have hcs := cauchy_schwarz_kraw_tail (k := l) (l := k) (i := i) (r0 := s0)
        (by omega) (by omega) (Nat.succ_pos _) hs0_half (by simpa [mul_comm] using hi)
      simp only [mul_comm l k] at hcs
      have h1 := (abs_le.mp hcs).1
      have hdiv : -(Real.sqrt l * (l.choose s0 : ℝ) / (2 : ℝ) ^ l *
            Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (s0 * k) : ℝ)))) ≤
          (∑ s ∈ Finset.Icc s0 (l - s0), (l.choose s : ℝ) * phi N i (s * k)) / (2 : ℝ) ^ l := by
        rw [le_div_iff₀ h2l_pos]
        have hmul : -(Real.sqrt l * (l.choose s0 : ℝ) / (2 : ℝ) ^ l *
            Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (s0 * k) : ℝ)))) * (2 : ℝ) ^ l =
            -(Real.sqrt l * (l.choose s0 : ℝ) *
              Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose (s0 * k) : ℝ)))) := by
          field_simp
        rw [hmul]; exact h1
      linarith [herrB.1 hs0_half]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_div]; linarith [herrB.2]
  have hqA := sum_choose_mid_eq (k := k) (l := l) (tCut := tCut) (by omega) htCut_lt
  have hqB : (∑ s ∈ Finset.range (l + 1),
      (l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then (1 : ℝ) else 0)) / (2 : ℝ) ^ l =
      1 - (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l := by
    have h := sum_choose_mid_eq (k := l) (l := k) (tCut := tCut) (by omega) (by simpa [mul_comm] using htCut_lt)
    simpa [N, mul_comm l k] using h
  have hEA_decomp :
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * phi N i (r * l)) / (2 : ℝ) ^ k =
      phi N i tCut +
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ψ (r * l)) / (2 : ℝ) ^ k +
      (∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then phi N i (r * l) else 0)) / (2 : ℝ) ^ k -
      phi N i tCut * ((∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then (1 : ℝ) else 0)) / (2 : ℝ) ^ k) := by
    have hcongr : ∀ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * phi N i (r * l) =
        (k.choose r : ℝ) * phi N i tCut +
        (k.choose r : ℝ) * ψ (r * l) +
        (k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then phi N i (r * l) else 0) -
        phi N i tCut * ((k.choose r : ℝ) * (if tCut < r * l ∧ r * l < N - tCut then (1 : ℝ) else 0)) := by
      intro r hr
      by_cases hmid : tCut < r * l ∧ r * l < N - tCut
      · rw [if_pos hmid, if_pos hmid, hψ_zero_mid (r * l) (le_of_lt hmid.1) (le_of_lt hmid.2)]; ring
      · have hd := hdecomp (r * l) (Nat.mul_le_mul_right l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
        rw [if_neg hmid, if_neg hmid] at hd
        rw [if_neg hmid, if_neg hmid, hd]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_choose_eq_two_pow, ← Finset.mul_sum,
      sub_div, add_div, add_div, mul_div_cancel_left₀ _ h2k_pos.ne', mul_div_assoc]
  have hEB_decomp :
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * phi N i (s * k)) / (2 : ℝ) ^ l =
      phi N i tCut +
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * ψ (s * k)) / (2 : ℝ) ^ l +
      (∑ s ∈ Finset.range (l + 1),
        (l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then phi N i (s * k) else 0)) / (2 : ℝ) ^ l -
      phi N i tCut * ((∑ s ∈ Finset.range (l + 1),
        (l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then (1 : ℝ) else 0)) / (2 : ℝ) ^ l) := by
    have hcongr : ∀ s ∈ Finset.range (l + 1),
        (l.choose s : ℝ) * phi N i (s * k) =
        (l.choose s : ℝ) * phi N i tCut +
        (l.choose s : ℝ) * ψ (s * k) +
        (l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then phi N i (s * k) else 0) -
        phi N i tCut * ((l.choose s : ℝ) * (if tCut < s * k ∧ s * k < N - tCut then (1 : ℝ) else 0)) := by
      intro s hs
      have hsl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      by_cases hmid : tCut < s * k ∧ s * k < N - tCut
      · rw [if_pos hmid, if_pos hmid, hψ_zero_mid (s * k) (le_of_lt hmid.1) (le_of_lt hmid.2)]; ring
      · have hd := hdecomp (s * k) (by dsimp [N]; rw [mul_comm]; exact Nat.mul_le_mul_left k hsl)
        rw [if_neg hmid, if_neg hmid] at hd
        rw [if_neg hmid, if_neg hmid, hd]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_choose_eq_two_pow, ← Finset.mul_sum,
      sub_div, add_div, add_div, mul_div_cancel_left₀ _ h2l_pos.ne', mul_div_assoc]
  have hphi_tCut_pos : 0 < phi N i tCut := hphi_pos tCut le_rfl
  have hphi_tCut_le : phi N i tCut ≤ Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose tCut : ℝ))) :=
    le_trans (le_abs_self _) (abs_phi_le_parseval hi (by omega))
  have hq_bound : phi N i tCut *
      ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
       (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l) ≤ errQ := by
    calc phi N i tCut *
          ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
           (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l)
        ≤ phi N i tCut * max (0 : ℝ)
          ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
           (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_left (le_max_right 0 _) (le_of_lt hphi_tCut_pos)
      _ ≤ Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose tCut : ℝ))) * max (0 : ℝ)
          ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
           (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_right hphi_tCut_le (le_max_left 0 _)
      _ ≤ errQ := by rw [mul_comm]; exact herrQ
  have hdiff : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * phi N i (r * l)) / (2 : ℝ) ^ k ≤
      (∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * phi N i (s * k)) / (2 : ℝ) ^ l := by
    rw [hEA_decomp, hEB_decomp, hqA, hqB]
    linarith
  have hR : ((OMA.S_mo_418507.A k l i).card : ℝ) ≤ ((OMA.S_mo_418507.B k l i).card : ℝ) := by
    rw [card_A_eq_choose_mul_phi hi, card_B_eq_choose_mul_phi hi]
    exact mul_le_mul_of_nonneg_left hdiff (le_of_lt hNi_pos)
  exact_mod_cast hR

/-! ## Section 5: Kernel-reducible fast checkers and their soundness -/

def chooseAux (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, j, acc => chooseAux n fuel (j + 1) (acc * (n - j) / (j + 1))

def chooseFast (n r : Nat) : Nat :=
  if r > n then 0
  else
    let r' := min r (n - r)
    chooseAux n r' 0 1

def factFast : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => factFast n (acc * (n + 1))

def sumChooseAux (n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, s => s
  | fuel + 1, j, c, s =>
    let next := c * (n - j) / (j + 1)
    sumChooseAux n fuel (j + 1) next (s + next)

def sumChooseLe (n hi : Nat) : Nat :=
  let h := min hi n
  sumChooseAux n h 0 1 1

def mulAdd (a : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, [], acc => acc
  | d + 1, b :: bs, [] => (a * b) :: mulAdd a d bs []
  | d + 1, b :: bs, c :: cs => (a * b + c) :: mulAdd a d bs cs

def polyMulF : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | 0, a :: _, q => [a * q.headD 0]
  | d + 1, a :: as, q => mulAdd a (d + 2) q (0 :: polyMulF d as q)

def polyPowF (d : Nat) (q : List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => polyPowF d q n (polyMulF d acc q)

def polyPAux (n : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, j, c =>
    c :: polyPAux n fuel (j + 1) (c * (n - 2 * j) * (n - 2 * j - 1) / ((2 * j + 1) * (2 * j + 2)))

def polyP (n : Nat) : List Nat := polyPAux n (n / 2 + 1) 0 1

def checkTriplePoly (k l m : Nat) : Bool :=
  let a := (polyPowF m (polyP l) k [1]).getD m 0
  let b := (polyPowF m (polyP k) l [1]).getD m 0
  decide (a ≤ b)

def sqrtCeilAux (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if mid * mid < n then sqrtCeilAux n fuel mid hi
      else sqrtCeilAux n fuel lo mid

def sqrtCeil (n hi : Nat) : Nat :=
  if n == 0 then 0 else sqrtCeilAux n 12 0 hi

def pow2Steps : Nat → Nat → Nat
  | 0, r => 2 ^ r
  | q + 1, r => (2 ^ 200) * pow2Steps q r

def pow2Fast (n : Nat) : Nat := pow2Steps (n / 200) (n % 200)

def checkNatMode (k l m : Nat) : Bool :=
  let N := k * l
  let i := 2 * m
  if (m - 1) * (k + l - 1) ≤ N then true
  else
    let a2 := m / 2
    let b2 := m - a2
    let c2l := l * (l - 1) / 2
    let mult := if a2 == b2 then c2l else 2 * c2l
    if 2 * b2 ≤ k && (k * c2l) ^ m ≤ factFast m 1 * mult * chooseFast k (2 * a2) * chooseFast k (2 * b2) then true
    else
      let gFac := pow2Fast (k - l + 1) - 2
      let cNi := chooseFast N i
      let rhs1 := cNi * (gFac * gFac)
      let ok1A := 4 * k * k * k * pow2Fast N ≤ rhs1 * chooseFast N l
      let ok1B := 4 * l * l * l * pow2Fast (N + 2 * (k - l)) ≤ rhs1 * chooseFast N k
      if ok1A && ok1B then true
      else
        let disc := 4 * i * (N - i)
        let s := sqrtCeil disc N
        let Tstar := (N - s) / 2
        let tCut := min (N / 2) (Tstar + 1)
        if tCut < l then false
        else if tCut == N / 2 then true
        else
          let t1 := min l (min (tCut - 1) (N / (4 * i)))
          let hNum := max (4 * i * (i - 1)) (i * (i - 1) * t1 * (t1 + 1))
          let hDen := N * (N - 1)
          let rhs2 := cNi * (hNum * hNum) * (gFac * gFac)
          let r0 := tCut / l + 1
          let s0' := tCut / k + 1
          let ok2A := r0 > k / 2 || 9 * k * (chooseFast k r0) ^ 2 * pow2Fast N * (hDen * hDen) ≤ rhs2 * chooseFast N (r0 * l)
          let ok2B := s0' > l / 2 || 9 * l * (chooseFast l s0') ^ 2 * pow2Fast (N + 2 * (k - l)) * (hDen * hDen) ≤ rhs2 * chooseFast N (s0' * k)
          let sumAq := 2 * sumChooseLe k (tCut / l)
          let sumBq := 2 * sumChooseLe l (tCut / k)
          let ok2Q := sumAq ≤ sumBq * pow2Fast (k - l) ||
            let dq := sumAq - sumBq * pow2Fast (k - l)
            9 * (dq * dq) * pow2Fast N * (hDen * hDen) ≤ rhs2 * chooseFast N tCut
          ok2A && ok2B && ok2Q

def checkAll (kLo kHi lLo lHi : Nat) (trunc : Bool) : Bool :=
  (List.range (kHi + 1 - kLo)).all fun dk =>
    let k := kLo + dk
    (List.range (min k (lHi + 1) - lLo)).all fun dl =>
      let l := lLo + dl
      let mMax :=
        let mf := (k * (l / 2) - 1) / 2
        if trunc then min mf (3 * k * l / 40) else mf
      (List.range mMax).all fun dm =>
        let m := dm + 1
        checkNatMode k l m || (k ≤ 17 && m ≤ 9 && checkTriplePoly k l m)

-- Soundness proofs for fast helpers

lemma chooseAux_eq (n fuel j : ℕ) :
    chooseAux n fuel j (n.choose j) = n.choose (j + fuel) := by
  induction fuel generalizing j with
  | zero => simp [chooseAux]
  | succ fuel ih =>
    simp only [chooseAux]
    have hstep : n.choose j * (n - j) / (j + 1) = n.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq n j, Nat.mul_div_cancel _ (Nat.succ_pos j)]
    rw [hstep, ih (j + 1)]
    congr 1; omega

lemma chooseFast_eq (n r : ℕ) : chooseFast n r = n.choose r := by
  unfold chooseFast
  split_ifs with hgt
  · exact (Nat.choose_eq_zero_of_lt hgt).symm
  · have hle : r ≤ n := Nat.le_of_not_lt hgt
    have h0 : (1 : ℕ) = n.choose 0 := by simp
    dsimp only
    rw [h0, chooseAux_eq, zero_add]
    by_cases hmin : r ≤ n - r
    · rw [min_eq_left hmin]
    · rw [min_eq_right (Nat.le_of_not_le hmin), Nat.choose_symm hle]

lemma factFast_eq (n acc : ℕ) : factFast n acc = acc * n.factorial := by
  induction n generalizing acc with
  | zero => simp [factFast]
  | succ n ih =>
    simp only [factFast, ih, Nat.factorial_succ]
    ring

lemma pow2Steps_eq (q r : ℕ) : pow2Steps q r = 2 ^ (200 * q + r) := by
  induction q with
  | zero => simp [pow2Steps]
  | succ q ih =>
    simp only [pow2Steps, ih, ← pow_add]
    congr 1; ring

lemma pow2Fast_eq (n : ℕ) : pow2Fast n = 2 ^ n := by
  unfold pow2Fast
  rw [pow2Steps_eq, Nat.div_add_mod]

lemma sumChooseAux_eq (n fuel j s : ℕ) :
    sumChooseAux n fuel j (n.choose j) s =
      s + ∑ t ∈ Finset.Icc (j + 1) (j + fuel), n.choose t := by
  induction fuel generalizing j s with
  | zero =>
    simp only [sumChooseAux, add_zero]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
  | succ fuel ih =>
    simp only [sumChooseAux]
    have hstep : n.choose j * (n - j) / (j + 1) = n.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq n j, Nat.mul_div_cancel _ (Nat.succ_pos j)]
    rw [hstep, ih (j + 1) (s + n.choose (j + 1))]
    have hIcc : Finset.Icc (j + 1) (j + (fuel + 1)) =
        insert (j + 1) (Finset.Icc (j + 1 + 1) (j + 1 + fuel)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
    ring

lemma sumChooseLe_eq (n hi : ℕ) (h : hi ≤ n) :
    sumChooseLe n hi = ∑ r ∈ Finset.range (hi + 1), n.choose r := by
  unfold sumChooseLe
  dsimp only
  rw [min_eq_left h]
  have h0 : (1 : ℕ) = n.choose 0 := by simp
  conv_lhs => arg 4; rw [h0]
  rw [sumChooseAux_eq, zero_add]
  have hr : Finset.range (hi + 1) = insert 0 (Finset.Icc 1 hi) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp), Nat.choose_zero_right, zero_add]

lemma sqrtCeilAux_spec (n fuel lo hi : ℕ) (hsq : n ≤ hi * hi) (hlohi : lo ≤ hi) :
    n ≤ sqrtCeilAux n fuel lo hi * sqrtCeilAux n fuel lo hi ∧ sqrtCeilAux n fuel lo hi ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hsq, le_rfl⟩
  | succ fuel ih =>
    simp only [sqrtCeilAux]
    split_ifs with hstop hlt
    · exact ⟨hsq, le_rfl⟩
    · exact ih ((lo + hi) / 2) hi hsq (by omega)
    · have hmid_sq : n ≤ (lo + hi) / 2 * ((lo + hi) / 2) := Nat.le_of_not_lt hlt
      obtain ⟨h1, h2⟩ := ih lo ((lo + hi) / 2) hmid_sq (by omega)
      exact ⟨h1, le_trans h2 (by omega)⟩

lemma sqrtCeil_spec (n hi : ℕ) (hsq : n ≤ hi * hi) :
    n ≤ sqrtCeil n hi * sqrtCeil n hi ∧ sqrtCeil n hi ≤ hi := by
  unfold sqrtCeil
  split_ifs with h0
  · simp only [beq_iff_eq] at h0; subst h0; exact ⟨le_rfl, Nat.zero_le _⟩
  · exact sqrtCeilAux_spec n 12 0 hi hsq (Nat.zero_le _)

lemma mulAdd_getD (a d : ℕ) (q acc : List ℕ) (j : ℕ) (hj : j < d) :
    (mulAdd a d q acc).getD j 0 = a * q.getD j 0 + acc.getD j 0 := by
  induction d generalizing q acc j with
  | zero => omega
  | succ d ih =>
    cases q with
    | nil =>
      simp [mulAdd]
    | cons b bs =>
      cases acc with
      | nil =>
        simp only [mulAdd]
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getD_cons_succ, List.getD_nil]
          have := ih bs [] j (by omega)
          simpa using this
      | cons c cs =>
        simp only [mulAdd]
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getD_cons_succ]
          exact ih bs cs j (by omega)

lemma polyMulF_getD (d : ℕ) (p q : List ℕ) (j : ℕ) (hj : j ≤ d) :
    (polyMulF d p q).getD j 0 =
      ∑ r ∈ Finset.range (j + 1), p.getD r 0 * q.getD (j - r) 0 := by
  induction d generalizing p j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    cases p with
    | nil => simp [polyMulF]
    | cons a as =>
      simp only [polyMulF]
      cases q with
      | nil => simp
      | cons b bs => simp
  | succ d ih =>
    cases p with
    | nil => simp [polyMulF]
    | cons a as =>
      simp only [polyMulF]
      rw [mulAdd_getD a (d + 2) q (0 :: polyMulF d as q) j (by omega)]
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getD_cons_succ]
        rw [ih as j (by omega)]
        rw [Finset.sum_range_succ' (fun r => (a :: as).getD r 0 * q.getD (j + 1 - r) 0) (j + 1)]
        simp only [Nat.sub_zero, List.getD_cons_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [List.getD_cons_succ, Nat.succ_sub_succ]

lemma polyPowF_getD (d : ℕ) (q : List ℕ) (Q : Polynomial ℕ)
    (hq : ∀ j ≤ d, q.getD j 0 = Q.coeff j) (n : ℕ) (acc : List ℕ) (Acc : Polynomial ℕ)
    (hacc : ∀ j ≤ d, acc.getD j 0 = Acc.coeff j) :
    ∀ j ≤ d, (polyPowF d q n acc).getD j 0 = (Acc * Q ^ n).coeff j := by
  induction n generalizing acc Acc with
  | zero =>
    intro j hj
    simp only [polyPowF, pow_zero, mul_one]
    exact hacc j hj
  | succ n ih =>
    intro j hj
    simp only [polyPowF]
    have hmul : ∀ u ≤ d, (polyMulF d acc q).getD u 0 = (Acc * Q).coeff u := by
      intro u hu
      rw [polyMulF_getD d acc q u hu, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Acc.coeff a * Q.coeff b)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hru : r ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [hacc r (by omega), hq (u - r) (by omega)]
    rw [ih (polyMulF d acc q) (Acc * Q) hmul j hj]
    rw [pow_succ', ← mul_assoc]

lemma polyPAux_getD (n fuel j r : ℕ) (hr : r < fuel) :
    (polyPAux n fuel j (n.choose (2 * j))).getD r 0 = n.choose (2 * (j + r)) := by
  induction fuel generalizing j r with
  | zero => omega
  | succ fuel ih =>
    simp only [polyPAux]
    cases r with
    | zero => simp
    | succ r =>
      simp only [List.getD_cons_succ]
      have hstep : n.choose (2 * j) * (n - 2 * j) * (n - 2 * j - 1) / ((2 * j + 1) * (2 * j + 2)) =
          n.choose (2 * (j + 1)) := by
        have h1 := Nat.choose_succ_right_eq n (2 * j)
        have h2 := Nat.choose_succ_right_eq n (2 * j + 1)
        have hsub : n - (2 * j + 1) = n - 2 * j - 1 := by omega
        rw [hsub] at h2
        have hprod : n.choose (2 * (j + 1)) * ((2 * j + 1) * (2 * j + 2)) =
            n.choose (2 * j) * (n - 2 * j) * (n - 2 * j - 1) := by
          calc n.choose (2 * (j + 1)) * ((2 * j + 1) * (2 * j + 2))
              = (n.choose (2 * j + 1 + 1) * (2 * j + 1 + 1)) * (2 * j + 1) := by ring_nf
            _ = (n.choose (2 * j + 1) * (n - 2 * j - 1)) * (2 * j + 1) := by rw [h2]
            _ = (n.choose (2 * j + 1) * (2 * j + 1)) * (n - 2 * j - 1) := by ring
            _ = (n.choose (2 * j) * (n - 2 * j)) * (n - 2 * j - 1) := by rw [h1]
        rw [← hprod, Nat.mul_div_cancel _ (by positivity)]
      rw [hstep, ih (j + 1) r (by omega)]
      congr 1; omega

lemma polyP_getD (n r : ℕ) : (polyP n).getD r 0 = (PPoly n).coeff r := by
  unfold polyP
  rw [coeff_PPoly]
  by_cases hr : r < n / 2 + 1
  · have h0 : (1 : ℕ) = n.choose (2 * 0) := by simp
    conv_lhs => arg 1; arg 4; rw [h0]
    rw [polyPAux_getD n (n / 2 + 1) 0 r hr, zero_add]
  · have hlen : ∀ (m j c : ℕ), (polyPAux n m j c).length = m := by
      intro m
      induction m with
      | zero => intro _ _; simp [polyPAux]
      | succ m ih => intro j c; simp [polyPAux, ih]
    have hge : (polyPAux n (n / 2 + 1) 0 1).length ≤ r := by rw [hlen]; omega
    rw [List.getD_eq_default _ _ hge]
    symm; exact Nat.choose_eq_zero_of_lt (by omega)

lemma checkTriplePoly_sound {k l m : ℕ} (h : checkTriplePoly k l m = true) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  unfold checkTriplePoly at h
  simp only [decide_eq_true_eq] at h
  have h1 : ∀ j ≤ m, ([1] : List ℕ).getD j 0 = (1 : Polynomial ℕ).coeff j := by
    intro j _; cases j <;> simp [Polynomial.coeff_one]
  have hA := polyPowF_getD m (polyP l) (PPoly l) (fun j _ => polyP_getD l j) k [1] 1 h1 m le_rfl
  have hB := polyPowF_getD m (polyP k) (PPoly k) (fun j _ => polyP_getD k j) l [1] 1 h1 m le_rfl
  simp only [one_mul] at hA hB
  rw [card_A_eq_coeff_PPoly_pow, card_B_eq_coeff_PPoly_pow, ← hA, ← hB]
  exact h

lemma sq_bound_mode2_same {u c p2k p2N cNi cNr hNum gFac hDen : ℝ}
    (hu : 0 ≤ u) (hp2k : 0 < p2k) (hp2N : 0 ≤ p2N)
    (hcNi : 0 < cNi) (hcNr : 0 < cNr) (hhNum : 0 ≤ hNum) (hgFac : 0 ≤ gFac) (hhDen : 0 < hDen)
    (h : 9 * u * c ^ 2 * p2N * (hDen * hDen) ≤ cNi * (hNum * hNum) * (gFac * gFac) * cNr) :
    Real.sqrt u * c / p2k * Real.sqrt (p2N / (cNi * cNr)) ≤ hNum * gFac / (3 * hDen * p2k) := by
  have hsq : (Real.sqrt u * c / p2k * Real.sqrt (p2N / (cNi * cNr))) ^ 2 ≤
      (hNum * gFac / (3 * hDen * p2k)) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, div_pow, Real.sq_sqrt hu, Real.sq_sqrt (by positivity)]
    rw [show u * c ^ 2 / p2k ^ 2 * (p2N / (cNi * cNr)) = (u * c ^ 2 * p2N) / (p2k ^ 2 * (cNi * cNr)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg p2k)
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

lemma sq_bound_mode2_shift {u c p2l p2k p2N p2Nshift cNi cNr hNum gFac hDen : ℝ}
    (hu : 0 ≤ u) (hp2l : 0 < p2l) (hp2k : 0 < p2k) (hp2N : 0 ≤ p2N)
    (hcNi : 0 < cNi) (hcNr : 0 < cNr) (hhNum : 0 ≤ hNum) (hgFac : 0 ≤ gFac) (hhDen : 0 < hDen)
    (hpow : p2N * p2k ^ 2 = p2Nshift * p2l ^ 2)
    (h : 9 * u * c ^ 2 * p2Nshift * (hDen * hDen) ≤ cNi * (hNum * hNum) * (gFac * gFac) * cNr) :
    Real.sqrt u * c / p2l * Real.sqrt (p2N / (cNi * cNr)) ≤ hNum * gFac / (3 * hDen * p2k) := by
  have hsq : (Real.sqrt u * c / p2l * Real.sqrt (p2N / (cNi * cNr))) ^ 2 ≤
      (hNum * gFac / (3 * hDen * p2k)) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, div_pow, Real.sq_sqrt hu, Real.sq_sqrt (by positivity)]
    rw [show u * c ^ 2 / p2l ^ 2 * (p2N / (cNi * cNr)) = (u * c ^ 2 * p2N) / (p2l ^ 2 * (cNi * cNr)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hLHS : u * c ^ 2 * p2N * (3 * hDen * p2k) ^ 2 =
        (9 * u * c ^ 2 * p2Nshift * (hDen * hDen)) * p2l ^ 2 := by
      calc u * c ^ 2 * p2N * (3 * hDen * p2k) ^ 2
          = 9 * u * c ^ 2 * (hDen * hDen) * (p2N * p2k ^ 2) := by ring
        _ = 9 * u * c ^ 2 * (hDen * hDen) * (p2Nshift * p2l ^ 2) := by rw [hpow]
        _ = (9 * u * c ^ 2 * p2Nshift * (hDen * hDen)) * p2l ^ 2 := by ring
    rw [hLHS]
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg p2l)
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

lemma checkNatMode_sound {k l m : ℕ} (hl : 3 ≤ l) (hlk : l < k) (hm1 : 1 ≤ m)
    (h4m : 4 * m < k * l) (h : checkNatMode k l m = true) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  unfold checkNatMode at h
  dsimp only at h
  set N := k * l
  set i := 2 * m
  have hi : i ≤ N := by omega
  by_cases hreg : (m - 1) * (k + l - 1) ≤ N
  · exact main_regime0 (by omega) (le_of_lt hlk) hm1 hreg
  rw [if_neg hreg] at h
  have hm2 : 2 ≤ m := by
    by_contra hm1'
    have hmEq : m = 1 := by omega
    subst hmEq; simp at hreg
  set a2 := m / 2
  set b2 := m - a2
  set c2l := l * (l - 1) / 2
  have hc2l : c2l = l.choose 2 := (Nat.choose_two_right l).symm
  set mult := if a2 == b2 then c2l else 2 * c2l
  have hmult_eq : mult = if a2 = b2 then l.choose 2 else 2 * l.choose 2 := by
    dsimp only [mult]; rw [hc2l]; by_cases hEq : a2 = b2 <;> simp [hEq]
  by_cases h2col : (2 * b2 ≤ k && (k * c2l) ^ m ≤ factFast m 1 * mult * chooseFast k (2 * a2) * chooseFast k (2 * b2)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2col
    apply main_2col_exact hm2
    dsimp only
    rw [factFast_eq, one_mul, chooseFast_eq, chooseFast_eq, hc2l, hmult_eq] at h2col
    exact h2col.2
  rw [if_neg (by simpa using h2col)] at h
  set gFac := pow2Fast (k - l + 1) - 2
  have hgFac_eq : (gFac : ℝ) / (2 : ℝ) ^ k = 2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k := by
    have hpow : pow2Fast (k - l + 1) = 2 ^ (k - l + 1) := pow2Fast_eq _
    have hge2 : 2 ≤ 2 ^ (k - l + 1) := by
      have : 1 ≤ k - l + 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - l + 1) := Nat.pow_le_pow_right (by norm_num) this
    have hcast : (gFac : ℝ) = (2 : ℝ) ^ (k - l + 1) - 2 := by
      dsimp only [gFac]; rw [hpow, Nat.cast_sub hge2]; push_cast; rfl
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlk)]
    have h2l_ne : (2 : ℝ) ^ l ≠ 0 := by positivity
    have h2kl_ne : (2 : ℝ) ^ (k - l) ≠ 0 := by positivity
    rw [hcast, sub_div, pow_succ, hsplit]
    field_simp
  have hgFac_pos : 0 < gFac := by
    have hpow : pow2Fast (k - l + 1) = 2 ^ (k - l + 1) := pow2Fast_eq _
    have hge4 : 4 ≤ 2 ^ (k - l + 1) := by
      have : 2 ≤ k - l + 1 := by omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k - l + 1) := Nat.pow_le_pow_right (by norm_num) this
    dsimp only [gFac]; omega
  set cNi := chooseFast N i
  have hcNi : cNi = N.choose i := chooseFast_eq N i
  set rhs1 := cNi * (gFac * gFac)
  set ok1A := decide (4 * k * k * k * pow2Fast N ≤ rhs1 * chooseFast N l)
  set ok1B := decide (4 * l * l * l * pow2Fast (N + 2 * (k - l)) ≤ rhs1 * chooseFast N k)
  by_cases hm1_ok : (ok1A && ok1B) = true
  · simp only [Bool.and_eq_true, ok1A, ok1B, decide_eq_true_eq, pow2Fast_eq, chooseFast_eq,
      rhs1, hcNi] at hm1_ok
    have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
    have hNl_pos : (0 : ℝ) < (N.choose l : ℝ) := by
      exact_mod_cast Nat.choose_pos (by dsimp [N]; nlinarith : l ≤ N)
    have hNk_pos : (0 : ℝ) < (N.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by dsimp [N]; nlinarith : k ≤ N)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    have hA1 : Real.sqrt k * (k : ℝ) / (2 : ℝ) ^ k *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose l : ℝ))) ≤ (gFac : ℝ) / (2 * (2 : ℝ) ^ k) := by
      have hsq : (Real.sqrt k * (k : ℝ) / (2 : ℝ) ^ k *
          Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose l : ℝ)))) ^ 2 ≤
          ((gFac : ℝ) / (2 * (2 : ℝ) ^ k)) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (by positivity)]
        rw [show (k : ℝ) * (k : ℝ) ^ 2 / ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose l : ℝ))) =
          ((k : ℝ) * (k : ℝ) * (k : ℝ) * (2 : ℝ) ^ N) / (((2 : ℝ) ^ k) ^ 2 * ((N.choose i : ℝ) * (N.choose l : ℝ))) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnatR : (4 : ℝ) * (k : ℝ) * (k : ℝ) * (k : ℝ) * (2 : ℝ) ^ N ≤
            (N.choose i : ℝ) * ((gFac : ℝ) * (gFac : ℝ)) * (N.choose l : ℝ) := by
          exact_mod_cast hm1_ok.1
        have h4k : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hB1 : Real.sqrt l * (l : ℝ) / (2 : ℝ) ^ l *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose k : ℝ))) ≤ (gFac : ℝ) / (2 * (2 : ℝ) ^ k) := by
      have hsq : (Real.sqrt l * (l : ℝ) / (2 : ℝ) ^ l *
          Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose k : ℝ)))) ^ 2 ≤
          ((gFac : ℝ) / (2 * (2 : ℝ) ^ k)) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (by positivity)]
        rw [show (l : ℝ) * (l : ℝ) ^ 2 / ((2 : ℝ) ^ l) ^ 2 * ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose k : ℝ))) =
          ((l : ℝ) * (l : ℝ) * (l : ℝ) * (2 : ℝ) ^ N) / (((2 : ℝ) ^ l) ^ 2 * ((N.choose i : ℝ) * (N.choose k : ℝ))) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnatR : (4 : ℝ) * (l : ℝ) * (l : ℝ) * (l : ℝ) * (2 : ℝ) ^ (N + 2 * (k - l)) ≤
            (N.choose i : ℝ) * ((gFac : ℝ) * (gFac : ℝ)) * (N.choose k : ℝ) := by
          exact_mod_cast hm1_ok.2
        have hpow_rel : (2 : ℝ) ^ N * ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (N + 2 * (k - l)) * ((2 : ℝ) ^ l) ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; omega
        have h4l : (0 : ℝ) < ((2 : ℝ) ^ l) ^ 2 := by positivity
        have hLHS : (l : ℝ) * (l : ℝ) * (l : ℝ) * (2 : ℝ) ^ N * (2 * (2 : ℝ) ^ k) ^ 2 =
            ((4 : ℝ) * (l : ℝ) * (l : ℝ) * (l : ℝ) * (2 : ℝ) ^ (N + 2 * (k - l))) * ((2 : ℝ) ^ l) ^ 2 := by
          have : (2 * (2 : ℝ) ^ k) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ 2 := by ring
          rw [this]
          calc (l : ℝ) * (l : ℝ) * (l : ℝ) * (2 : ℝ) ^ N * (4 * ((2 : ℝ) ^ k) ^ 2)
              = 4 * (l : ℝ) * (l : ℝ) * (l : ℝ) * ((2 : ℝ) ^ N * ((2 : ℝ) ^ k) ^ 2) := by ring
            _ = 4 * (l : ℝ) * (l : ℝ) * (l : ℝ) * ((2 : ℝ) ^ (N + 2 * (k - l)) * ((2 : ℝ) ^ l) ^ 2) := by
                rw [hpow_rel]
            _ = (4 * (l : ℝ) * (l : ℝ) * (l : ℝ) * (2 : ℝ) ^ (N + 2 * (k - l))) * ((2 : ℝ) ^ l) ^ 2 := by ring
        rw [hLHS]
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    apply main_mode1_real (by omega) hlk hi
    rw [← hgFac_eq]
    have : (gFac : ℝ) / (2 * (2 : ℝ) ^ k) + (gFac : ℝ) / (2 * (2 : ℝ) ^ k) = (gFac : ℝ) / (2 : ℝ) ^ k := by ring
    linarith
  rw [if_neg (by simpa using hm1_ok)] at h
  -- Mode 2
  set disc := 4 * i * (N - i)
  set s := sqrtCeil disc N
  set Tstar := (N - s) / 2
  set tCut := min (N / 2) (Tstar + 1)
  have hdisc_le_N2 : disc ≤ N * N := by
    dsimp only [disc]
    zify [hi]
    nlinarith [sq_nonneg ((N : ℤ) - 2 * (i : ℤ))]
  obtain ⟨hs_sq, hs_le⟩ := sqrtCeil_spec disc N hdisc_le_N2
  have h2Tstar : 2 * Tstar ≤ N := by dsimp only [Tstar]; omega
  have hdisc_real : 4 * (i : ℝ) * ((N - i : ℕ) : ℝ) ≤ ((N - 2 * Tstar : ℕ) : ℝ) ^ 2 := by
    have hs_le_D : s ≤ N - 2 * Tstar := by dsimp only [Tstar]; omega
    have hnat : 4 * i * (N - i) ≤ (N - 2 * Tstar) * (N - 2 * Tstar) :=
      le_trans hs_sq (Nat.mul_le_mul hs_le_D hs_le_D)
    have hR : (4 : ℝ) * (i : ℝ) * ((N - i : ℕ) : ℝ) ≤ ((N - 2 * Tstar : ℕ) : ℝ) * ((N - 2 * Tstar : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith [sq ((N - 2 * Tstar : ℕ) : ℝ)]
  by_cases htCut_lt_l : tCut < l
  · rw [if_pos htCut_lt_l] at h; exact absurd h (by decide)
  rw [if_neg htCut_lt_l] at h
  have htCut_ge_l : l ≤ tCut := Nat.le_of_not_lt htCut_lt_l
  by_cases htCut_half : tCut = N / 2
  · have hhalf : N / 2 ≤ Tstar + 1 := by
      dsimp only [tCut] at htCut_half; omega
    exact main_mode2_half (by omega) hlk hm1 h4m h2Tstar hdisc_real hhalf
  rw [if_neg (by simp [htCut_half])] at h
  have htCut_lt : tCut < N / 2 := by
    have : tCut ≤ N / 2 := min_le_left _ _
    omega
  have htCut_le : tCut ≤ Tstar + 1 := min_le_right _ _
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, chooseFast_eq, pow2Fast_eq, hcNi] at h
  obtain ⟨⟨hok2A, hok2B⟩, hok2Q⟩ := h
  set t1 := min l (min (tCut - 1) (N / (4 * i)))
  set hNum := max (4 * i * (i - 1)) (i * (i - 1) * t1 * (t1 + 1))
  set hDen := N * (N - 1)
  have hN_ge2 : 2 ≤ N := le_trans (by norm_num : 2 ≤ 3 * 3) (Nat.mul_le_mul (by omega) hl)
  have hDen_pos : (0 : ℝ) < (hDen : ℝ) := by
    have : 0 < hDen := Nat.mul_pos (by omega) (by omega)
    positivity
  have hNum_pos : 0 < hNum := by
    have h4i : 0 < 4 * i * (i - 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) (by dsimp [i]; omega)) (by dsimp [i]; omega)
    exact lt_of_lt_of_le h4i (le_max_left _ _)
  let H : ℝ := (hNum : ℝ) / (hDen : ℝ)
  let target : ℝ := H * (2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k) / 3
  have htarget_eq : target = (hNum : ℝ) * (gFac : ℝ) / (3 * (hDen : ℝ) * (2 : ℝ) ^ k) := by
    dsimp only [target, H]; rw [← hgFac_eq]; ring
  have htarget_nonneg : 0 ≤ target := by rw [htarget_eq]; positivity
  have hH_le : H ≤ max (4 * ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1))
      (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1) *
        ((min l (min (tCut - 1) (N / (8 * m))) : ℕ) : ℝ) *
        (((min l (min (tCut - 1) (N / (8 * m))) : ℕ) : ℝ) + 1)) /
      (((N : ℕ) : ℝ) * (((N : ℕ) : ℝ) - 1)) := by
    have ht1_eq : min l (min (tCut - 1) (N / (8 * m))) = t1 := by
      dsimp only [t1, i]; congr 2; congr 1; ring
    rw [ht1_eq]
    have hDen_cast : (hDen : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      dsimp only [hDen]; push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; ring
    have hNum_cast : (hNum : ℝ) = max (4 * (i : ℝ) * ((i : ℝ) - 1))
        ((i : ℝ) * ((i : ℝ) - 1) * (t1 : ℝ) * ((t1 : ℝ) + 1)) := by
      dsimp only [hNum]
      rw [Nat.cast_max]
      push_cast [Nat.cast_sub (by omega : 1 ≤ i)]
      rfl
    dsimp only [H]
    rw [hDen_cast, hNum_cast]
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have herrA : (tCut / l + 1 ≤ k / 2 →
      Real.sqrt k * (k.choose (tCut / l + 1) : ℝ) / (2 : ℝ) ^ k *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose ((tCut / l + 1) * l) : ℝ))) ≤ target) ∧
      0 ≤ target := by
    refine ⟨fun hr0 => ?_, htarget_nonneg⟩
    rcases hok2A with hgt | hle
    · omega
    · have hN_r0 : (0 : ℝ) < (N.choose ((tCut / l + 1) * l) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_right l (by omega : tCut / l + 1 ≤ k))
      rw [htarget_eq]
      exact sq_bound_mode2_same (Nat.cast_nonneg _) h2k_pos (by positivity)
        hNi_pos hN_r0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hDen_pos (by exact_mod_cast hle)
  have herrB : (tCut / k + 1 ≤ l / 2 →
      Real.sqrt l * (l.choose (tCut / k + 1) : ℝ) / (2 : ℝ) ^ l *
        Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose ((tCut / k + 1) * k) : ℝ))) ≤ target) ∧
      0 ≤ target := by
    refine ⟨fun hs0 => ?_, htarget_nonneg⟩
    rcases hok2B with hgt | hle
    · omega
    · have hN_s0 : (0 : ℝ) < (N.choose ((tCut / k + 1) * k) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by dsimp [N]; rw [mul_comm]; exact Nat.mul_le_mul_left k (by omega : tCut / k + 1 ≤ l))
      rw [htarget_eq]
      have hpow_rel : (2 : ℝ) ^ N * ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (N + 2 * (k - l)) * ((2 : ℝ) ^ l) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      exact sq_bound_mode2_shift (Nat.cast_nonneg _) h2l_pos h2k_pos (by positivity)
        hNi_pos hN_s0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hDen_pos hpow_rel (by exact_mod_cast hle)
  have herrQ : max (0 : ℝ)
      ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
       (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l) *
      Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose tCut : ℝ))) ≤ target := by
    have htCut_div_k : tCut / l ≤ k := by
      have : tCut ≤ k * l := by omega
      exact Nat.le_of_mul_le_mul_right (le_trans (Nat.div_mul_le_self tCut l) this) (by omega)
    have htCut_div_l : tCut / k ≤ l := by
      have : tCut ≤ l * k := by rw [mul_comm]; omega
      exact Nat.le_of_mul_le_mul_right (le_trans (Nat.div_mul_le_self tCut k) this) (by omega)
    have hsumA_eq : (2 * sumChooseLe k (tCut / l) : ℕ) =
        2 * ∑ r ∈ Finset.range (tCut / l + 1), k.choose r := by
      rw [sumChooseLe_eq k (tCut / l) htCut_div_k]
    have hsumB_eq : (2 * sumChooseLe l (tCut / k) : ℕ) =
        2 * ∑ s ∈ Finset.range (tCut / k + 1), l.choose s := by
      rw [sumChooseLe_eq l (tCut / k) htCut_div_l]
    have hdiff_eq : (2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
        (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l =
        (((2 * sumChooseLe k (tCut / l) : ℕ) : ℝ) -
          ((2 * sumChooseLe l (tCut / k) : ℕ) : ℝ) * (2 : ℝ) ^ (k - l)) / (2 : ℝ) ^ k := by
      rw [hsumA_eq, hsumB_eq]
      push_cast
      have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlk)]
      rw [hsplit]; field_simp
    rw [hdiff_eq]
    rcases hok2Q with hle | hsq_nat
    · have hnonpos : (((2 * sumChooseLe k (tCut / l) : ℕ) : ℝ) -
          ((2 * sumChooseLe l (tCut / k) : ℕ) : ℝ) * (2 : ℝ) ^ (k - l)) / (2 : ℝ) ^ k ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (le_of_lt h2k_pos)
        have hR : ((2 * sumChooseLe k (tCut / l) : ℕ) : ℝ) ≤
            ((2 * sumChooseLe l (tCut / k) * 2 ^ (k - l) : ℕ) : ℝ) := by exact_mod_cast hle
        simpa [Nat.cast_mul, Nat.cast_pow] using hR
      rw [max_eq_left hnonpos, zero_mul]
      exact htarget_nonneg
    · by_cases hpos : 2 * sumChooseLe k (tCut / l) ≤ 2 * sumChooseLe l (tCut / k) * 2 ^ (k - l)
      · have hnonpos : (((2 * sumChooseLe k (tCut / l) : ℕ) : ℝ) -
            ((2 * sumChooseLe l (tCut / k) : ℕ) : ℝ) * (2 : ℝ) ^ (k - l)) / (2 : ℝ) ^ k ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (le_of_lt h2k_pos)
          have hR : ((2 * sumChooseLe k (tCut / l) : ℕ) : ℝ) ≤
              ((2 * sumChooseLe l (tCut / k) * 2 ^ (k - l) : ℕ) : ℝ) := by exact_mod_cast hpos
          simpa [Nat.cast_mul, Nat.cast_pow] using hR
        rw [max_eq_left hnonpos, zero_mul]
        exact htarget_nonneg
      · set dq := 2 * sumChooseLe k (tCut / l) - 2 * sumChooseLe l (tCut / k) * 2 ^ (k - l)
        have hnum_eq : ((2 * sumChooseLe k (tCut / l) : ℕ) : ℝ) -
            ((2 * sumChooseLe l (tCut / k) : ℕ) : ℝ) * (2 : ℝ) ^ (k - l) = (dq : ℝ) := by
          dsimp only [dq]
          rw [Nat.cast_sub (Nat.le_of_not_le hpos)]; push_cast; ring
        rw [hnum_eq, max_eq_right (by positivity), htarget_eq]
        have hNtCut_pos : (0 : ℝ) < (N.choose tCut : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        have h2N : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
        have hR : (9 : ℝ) * ((dq : ℝ) * (dq : ℝ)) * (2 : ℝ) ^ N * ((hDen : ℝ) * (hDen : ℝ)) ≤
            (N.choose i : ℝ) * ((hNum : ℝ) * (hNum : ℝ)) * ((gFac : ℝ) * (gFac : ℝ)) *
              (N.choose tCut : ℝ) := by exact_mod_cast hsq_nat
        have hR' : (9 : ℝ) * 1 * (dq : ℝ) ^ 2 * (2 : ℝ) ^ N * ((hDen : ℝ) * (hDen : ℝ)) ≤
            (N.choose i : ℝ) * ((hNum : ℝ) * (hNum : ℝ)) * ((gFac : ℝ) * (gFac : ℝ)) *
              (N.choose tCut : ℝ) := by
          rw [mul_one, sq]; exact hR
        have h1 := sq_bound_mode2_same (u := 1) (c := (dq : ℝ)) (p2N := (2 : ℝ) ^ N)
          (by norm_num) h2k_pos h2N hNi_pos hNtCut_pos
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hDen_pos hR'
        rw [Real.sqrt_one, one_mul] at h1
        exact h1
  apply main_mode2_real (by omega) hlk hm1 h4m h2Tstar hdisc_real htCut_ge_l htCut_le htCut_lt
    H target target target hH_le herrA herrB herrQ
  dsimp only [target]; ring_nf; exact le_rfl

lemma checkAll_sound {kLo kHi lLo lHi : ℕ} {trunc : Bool}
    (h : checkAll kLo kHi lLo lHi trunc = true)
    {k l m : ℕ} (hl : 3 ≤ l) (hlk : l < k)
    (hkLo : kLo ≤ k) (hkHi : k ≤ kHi) (hlLo : lLo ≤ l) (hlHi : l ≤ lHi)
    (hm1 : 1 ≤ m) (hm_ub : 2 * m + 1 ≤ k * (l / 2))
    (htrunc : trunc = true → m ≤ 3 * k * l / 40) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  unfold checkAll at h
  rw [List.all_eq_true] at h
  have hdk_mem : k - kLo ∈ List.range (kHi + 1 - kLo) := List.mem_range.mpr (by omega)
  have hk_step := h (k - kLo) hdk_mem
  have hk_eq : kLo + (k - kLo) = k := by omega
  dsimp only at hk_step
  rw [hk_eq, List.all_eq_true] at hk_step
  have hdl_mem : l - lLo ∈ List.range (min k (lHi + 1) - lLo) := List.mem_range.mpr (by omega)
  have hl_step := hk_step (l - lLo) hdl_mem
  have hl_eq : lLo + (l - lLo) = l := by omega
  rw [hl_eq, List.all_eq_true] at hl_step
  have hmf : m ≤ (k * (l / 2) - 1) / 2 := by omega
  have hmMax : m - 1 < (if trunc = true then min ((k * (l / 2) - 1) / 2) (3 * k * l / 40)
      else (k * (l / 2) - 1) / 2) := by
    cases trunc with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true => simp only [↓reduceIte]; have := htrunc rfl; omega
  have hm_step := hl_step (m - 1) (List.mem_range.mpr hmMax)
  rw [show m - 1 + 1 = m by omega] at hm_step
  have h4m : 4 * m < k * l := by
    have hdiv : 2 * (l / 2) ≤ l := Nat.mul_div_le l 2
    have hmul : k * (2 * (l / 2)) ≤ k * l := Nat.mul_le_mul_left k hdiv
    nlinarith
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm_step
  rcases hm_step with hnat | ⟨⟨_, _⟩, hpoly⟩
  · exact checkNatMode_sound hl hlk hm1 h4m hnat
  · exact checkTriplePoly_sound hpoly

/-! ## Section 6A: Calculus helpers, log bounds, entropy toolkit E1-E5, and Branch 1 -/

lemma monotoneOn_of_hasDerivAt_nonneg {a b : ℝ} {f : ℝ → ℝ} (f' : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hderiv x hx).deriv]
    exact hnonneg x hx

lemma concave_Icc_nonneg {a b x : ℝ} {f : ℝ → ℝ} (f' f'' : ℝ → ℝ)
    (hax : a ≤ x) (hxb : x ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ y ∈ Set.Ioo a b, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Ioo a b, HasDerivAt f' (f'' y) y)
    (hnonpos : ∀ y ∈ Set.Ioo a b, f'' y ≤ 0)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) : 0 ≤ f x := by
  have hconc : ConcaveOn ℝ (Set.Icc a b) f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc a b) hf ?_ ?_ ?_
    · rw [interior_Icc]; exact fun y hy => (hf' y hy).hasDerivWithinAt
    · rw [interior_Icc]; exact fun y hy => (hf'' y hy).hasDerivWithinAt
    · rw [interior_Icc]; exact hnonpos
  rcases eq_or_lt_of_le (le_trans hax hxb) with rfl | hab
  · have : x = a := by linarith
    subst this; exact ha
  · let t : ℝ := (b - x) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hsum : t + (1 - t) = 1 := by ring
    have hx_eq : t • a + (1 - t) • b = x := by
      simp only [smul_eq_mul, t]; field_simp; ring
    have hle := hconc.2 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ ht0 ht1 hsum
    rw [hx_eq] at hle
    simp only [smul_eq_mul] at hle
    nlinarith

lemma hasDerivAt_eq_deriv {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

lemma hasDerivAt_const_add_id (c x : ℝ) : HasDerivAt (fun t => c + t) 1 x :=
  (hasDerivAt_id' x).const_add c

lemma hasDerivAt_const_sub_id (c x : ℝ) : HasDerivAt (fun t => c - t) (-1) x :=
  hasDerivAt_eq_deriv ((hasDerivAt_id' x).const_sub c) (by ring)

lemma hasDerivAt_const_div_id (C x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => C / t) (-C / x ^ 2) x := by
  have h1 : HasDerivAt (fun t => C * t⁻¹) (C * -(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx).const_mul C
  have hfn : (fun t => C * t⁻¹) = (fun t => C / t) := funext (fun t => (div_eq_mul_inv C t).symm)
  rw [hfn] at h1
  exact hasDerivAt_eq_deriv h1 (by field_simp)

lemma hasDerivAt_pow_div_const (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun t => t ^ n / c) ((n : ℝ) * x ^ (n - 1) / c) x :=
  (hasDerivAt_pow n x).div_const c

lemma nonneg_of_xlog_concave {a b x A B C D : ℝ}
    (ha0 : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hcurv : ∀ y ∈ Set.Ioo a b, 0 ≤ A * y + C)
    (hfa : 0 ≤ A * a * Real.log (1 / a) + B * a + C * Real.log a + D)
    (hfb : 0 ≤ A * b * Real.log (1 / b) + B * b + C * Real.log b + D) :
    0 ≤ A * x * Real.log (1 / x) + B * x + C * Real.log x + D := by
  let f : ℝ → ℝ := fun y => -A * y * Real.log y + B * y + C * Real.log y + D
  let f' : ℝ → ℝ := fun y => -A * (Real.log y + 1) + B + C / y
  let f'' : ℝ → ℝ := fun y => -(A * y + C) / y ^ 2
  have heq : ∀ y > 0, A * y * Real.log (1 / y) + B * y + C * Real.log y + D = f y := fun y hy => by
    dsimp only [f]; rw [Real.log_div one_ne_zero (ne_of_gt hy), Real.log_one]; ring
  rw [heq x (lt_of_lt_of_le ha0 hax)]
  rw [heq a ha0] at hfa
  rw [heq b (lt_of_lt_of_le ha0 (le_trans hax hxb))] at hfb
  refine concave_Icc_nonneg f' f'' hax hxb ?_ ?_ ?_ ?_ hfa hfb
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le ha0 hy.1)
    have hlog : ContinuousAt Real.log y := Real.continuousAt_log hy0
    exact (((((continuousAt_const.mul continuousAt_id).mul hlog).add
      (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul hlog)).add
      continuousAt_const).continuousWithinAt
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (lt_trans ha0 hy.1)
    have h1 : HasDerivAt (fun z => -A * z) (-A) y :=
      hasDerivAt_eq_deriv ((hasDerivAt_id' y).const_mul (-A)) (by ring)
    have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy0
    have h3 : HasDerivAt (fun z => -A * z * Real.log z) (-A * Real.log y + -A * y * y⁻¹) y :=
      h1.mul h2
    have h4 : HasDerivAt (fun z => B * z) B y :=
      hasDerivAt_eq_deriv ((hasDerivAt_id' y).const_mul B) (by ring)
    have h5 : HasDerivAt (fun z => C * Real.log z) (C * y⁻¹) y := h2.const_mul C
    have h6 : HasDerivAt f ((-A * Real.log y + -A * y * y⁻¹) + B + C * y⁻¹ + 0) y :=
      ((h3.add h4).add h5).add (hasDerivAt_const y D)
    exact hasDerivAt_eq_deriv h6 (by dsimp only [f']; field_simp; ring)
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (lt_trans ha0 hy.1)
    have h1 : HasDerivAt (fun z => -A * (Real.log z + 1)) (-A * (y⁻¹ + 0)) y :=
      ((Real.hasDerivAt_log hy0).add (hasDerivAt_const y 1)).const_mul (-A)
    have h2 : HasDerivAt (fun z => C / z) (-C / y ^ 2) y := hasDerivAt_const_div_id C y hy0
    have h3 : HasDerivAt f' (-A * (y⁻¹ + 0) + 0 + -C / y ^ 2) y :=
      (h1.add (hasDerivAt_const y B)).add h2
    exact hasDerivAt_eq_deriv h3 (by dsimp only [f'']; field_simp; ring)
  · intro y hy
    have hy0 : 0 < y := lt_trans ha0 hy.1
    dsimp only [f'']
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hcurv y hy)) (sq_nonneg y)

lemma mono_of_xlog {a b A B C D : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b)
    (hder : ∀ y ∈ Set.Ioo a b, 0 ≤ A * (Real.log y + 1) + B + C / y) :
    A * a * Real.log a + B * a + C * Real.log a + D ≤
      A * b * Real.log b + B * b + C * Real.log b + D := by
  let f : ℝ → ℝ := fun y => A * y * Real.log y + B * y + C * Real.log y + D
  let f' : ℝ → ℝ := fun y => A * (Real.log y + 1) + B + C / y
  have hmono : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivAt_nonneg f' ?_ ?_ hder
    · intro y hy
      have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le ha0 hy.1)
      have hlog : ContinuousAt Real.log y := Real.continuousAt_log hy0
      exact (((((continuousAt_const.mul continuousAt_id).mul hlog).add
        (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul hlog)).add
        continuousAt_const).continuousWithinAt
    · intro y hy
      have hy0 : y ≠ 0 := ne_of_gt (lt_trans ha0 hy.1)
      have h1 : HasDerivAt (fun z => A * z) A y :=
        hasDerivAt_eq_deriv ((hasDerivAt_id' y).const_mul A) (by ring)
      have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy0
      have h3 : HasDerivAt (fun z => A * z * Real.log z) (A * Real.log y + A * y * y⁻¹) y :=
        h1.mul h2
      have h4 : HasDerivAt (fun z => B * z) B y :=
        hasDerivAt_eq_deriv ((hasDerivAt_id' y).const_mul B) (by ring)
      have h5 : HasDerivAt (fun z => C * Real.log z) (C * y⁻¹) y := h2.const_mul C
      have h6 : HasDerivAt f ((A * Real.log y + A * y * y⁻¹) + B + C * y⁻¹ + 0) y :=
        ((h3.add h4).add h5).add (hasDerivAt_const y D)
      exact hasDerivAt_eq_deriv h6 (by dsimp only [f']; field_simp; ring)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

-- Elementary log bounds for small primes (all derived from Real.log_two_gt_d9/lt_d9 + log(1+x))
lemma log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivAt_nonneg (fun t => 1 / (1 + t) - (1 - t)) ?_ ?_ ?_
    · intro t ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      exact (((continuousAt_const.add continuousAt_id).log hpos).sub
        (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt
    · intro t ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t :=
        (hasDerivAt_const_add_id 1 t).log hpos
      have hsq : HasDerivAt (fun u => u ^ 2 / 2) t t :=
        hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 2 2 t) (by push_cast; ring)
      have h2 : HasDerivAt (fun u => u - u ^ 2 / 2) (1 - t) t := (hasDerivAt_id' t).sub hsq
      exact h1.sub h2
    · intro t ht
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have hsimp : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by field_simp; ring
      rw [hsimp]; positivity
  have hg0 : g 0 = 0 := by simp [g]
  have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [g] at this hg0
  linarith

lemma log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

lemma log_two_lo : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
lemma log_two_hi : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]

lemma log_three_lo : (1.098 : ℝ) < Real.log 3 := by
  have h1 : Real.log (9 : ℝ) = Real.log (8 * (1 + 1 / 8 : ℝ)) := by norm_num
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h8] at h1
  have hge := log_one_add_ge (x := (1 / 8 : ℝ)) (by norm_num)
  linarith [log_two_lo]

lemma log_three_hi : Real.log 3 < (1.1025 : ℝ) := by
  have h1 : Real.log (9 : ℝ) = Real.log (8 * (1 + 1 / 8 : ℝ)) := by norm_num
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h8] at h1
  have hle := log_one_add_le (x := (1 / 8 : ℝ)) (by norm_num)
  linarith [log_two_hi]

lemma log_five_lo : (1.609 : ℝ) < Real.log 5 := by
  have h1 : Real.log (128 : ℝ) = Real.log (125 * (1 + 3 / 125 : ℝ)) := by norm_num
  have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have h125 : Real.log (125 : ℝ) = 3 * Real.log 5 := by
    rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h125] at h1
  have hle := log_one_add_le (x := (3 / 125 : ℝ)) (by norm_num)
  linarith [log_two_lo]

lemma log_five_hi : Real.log 5 < (1.610 : ℝ) := by
  have h1 : Real.log (128 : ℝ) = Real.log (125 * (1 + 3 / 125 : ℝ)) := by norm_num
  have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have h125 : Real.log (125 : ℝ) = 3 * Real.log 5 := by
    rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h125] at h1
  have hge := log_one_add_ge (x := (3 / 125 : ℝ)) (by norm_num)
  linarith [log_two_hi]

lemma log_seven_lo : (1.945 : ℝ) < Real.log 7 := by
  have h1 : Real.log (49 : ℝ) = Real.log (48 * (1 + 1 / 48 : ℝ)) := by norm_num
  have h49 : Real.log (49 : ℝ) = 2 * Real.log 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h48 : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h48] at h1
  have hge := log_one_add_ge (x := (1 / 48 : ℝ)) (by norm_num)
  linarith [log_two_lo, log_three_lo]

lemma log_seven_hi : Real.log 7 < (1.949 : ℝ) := by
  have h1 : Real.log (49 : ℝ) = Real.log (48 * (1 + 1 / 48 : ℝ)) := by norm_num
  have h49 : Real.log (49 : ℝ) = 2 * Real.log 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h48 : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h48] at h1
  have hle := log_one_add_le (x := (1 / 48 : ℝ)) (by norm_num)
  linarith [log_two_hi, log_three_hi]

-- Binary entropy function and E1-E5
noncomputable def binEnt (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then -p * Real.log p - (1 - p) * Real.log (1 - p) else 0

lemma binEnt_eq_of_mem {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    binEnt p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  unfold binEnt; rw [if_pos ⟨h0, h1⟩]

lemma binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  unfold binEnt
  by_cases h : 0 < p ∧ p < 1
  · rw [if_pos ⟨by linarith [h.2], by linarith [h.1]⟩, if_pos h]
    ring_nf
  · have hnot : ¬ (0 < 1 - p ∧ 1 - p < 1) := by intro ⟨a, b⟩; exact h ⟨by linarith, by linarith⟩
    rw [if_neg hnot, if_neg h]

lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  rw [binEnt_eq_of_mem (by norm_num) (by norm_num)]
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

lemma binEnt_nonneg (p : ℝ) : 0 ≤ binEnt p := by
  unfold binEnt
  split_ifs with h
  · have h1 : Real.log p ≤ 0 := Real.log_nonpos (le_of_lt h.1) (le_of_lt h.2)
    have h2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith [h.2]) (by linarith [h.1])
    nlinarith [h.1, h.2]
  · exact le_rfl

lemma binEnt_monoOn : MonotoneOn binEnt (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · unfold binEnt; rw [if_neg (by norm_num)]; exact binEnt_nonneg b
  · have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    let g : ℝ → ℝ := fun p => -p * Real.log p - (1 - p) * Real.log (1 - p)
    have hmono : MonotoneOn g (Set.Icc a b) := by
      refine monotoneOn_of_hasDerivAt_nonneg (fun p => (-Real.log p - 1) - (-Real.log (1 - p) - 1)) ?_ ?_ ?_
      · intro p hp
        have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le ha0 hp.1)
        have hp1 : 1 - p ≠ 0 := by linarith [hp.2, hb.2]
        exact (((continuousAt_id.neg.mul (Real.continuousAt_log hp0)).sub
          ((continuousAt_const.sub continuousAt_id).mul
            ((continuousAt_const.sub continuousAt_id).log hp1)))).continuousWithinAt
      · intro p hp
        have hp0 : p ≠ 0 := ne_of_gt (lt_trans ha0 hp.1)
        have hp1 : 1 - p ≠ 0 := by linarith [hp.2, hb.2]
        have h1 : HasDerivAt (fun q => -q * Real.log q) (-Real.log p - 1) p := by
          have ha' : HasDerivAt (fun q => -q) (-1) p := (hasDerivAt_id' p).neg
          have hb' : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp0
          exact hasDerivAt_eq_deriv (ha'.mul hb') (by field_simp; ring)
        have h2 : HasDerivAt (fun q => (1 - q) * Real.log (1 - q)) (-Real.log (1 - p) - 1) p := by
          have ha' : HasDerivAt (fun q => 1 - q) (-1) p := hasDerivAt_const_sub_id 1 p
          have hb' : HasDerivAt (fun q => Real.log (1 - q)) (-1 / (1 - p)) p := ha'.log hp1
          exact hasDerivAt_eq_deriv (ha'.mul hb') (by field_simp; ring)
        exact h1.sub h2
      · intro p hp
        have hp0 : 0 < p := lt_trans ha0 hp.1
        have hp_le : p ≤ 1 - p := by linarith [hp.2, hb.2]
        have hlog : Real.log p ≤ Real.log (1 - p) := Real.log_le_log hp0 hp_le
        linarith
    have hga : binEnt a = g a := binEnt_eq_of_mem ha0 (by linarith [ha.2])
    have hgb : binEnt b = g b := binEnt_eq_of_mem hb0 (by linarith [hb.2])
    rw [hga, hgb]
    exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

-- E2: Binomial upper and lower bounds in terms of binEnt
lemma choose_le_exp_binEnt (n r : ℕ) (hr : r ≤ n) :
    (n.choose r : ℝ) ≤ Real.exp ((n : ℝ) * binEnt ((r : ℝ) / (n : ℝ))) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [binEnt]
  by_cases hrn : r = n
  · subst hrn
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    simp [div_self hr_ne, binEnt]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hrlt : r < n := lt_of_le_of_ne hr hrn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hrlt)
  set p : ℝ := (r : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (by positivity) hnpos
  have hp1 : p < 1 := (div_lt_one hnpos).mpr (by exact_mod_cast hrlt)
  have h1mp : 1 - p = ((n - r : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hr]; field_simp
  have hterm : (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) ≤ 1 := by
    have hmem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
    have hle := Finset.single_le_sum
      (f := fun j => p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ))
      (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hp0) j)
        (pow_nonneg (by linarith) (n - j))) (Nat.cast_nonneg _)) hmem
    have hsum : ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) = 1 := by
      rw [← add_pow]; have : p + (1 - p) = 1 := by ring
      rw [this, one_pow]
    linarith
  have hexp : p ^ r * (1 - p) ^ (n - r) = Real.exp (-((n : ℝ) * binEnt p)) := by
    rw [binEnt_eq_of_mem hp0 hp1]
    have hnr : ((n - r : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by rw [h1mp]; field_simp
    have hr_eq : (r : ℝ) = (n : ℝ) * p := by dsimp only [p]; field_simp
    rw [← Real.exp_log (pow_pos hp0 r), ← Real.exp_log (pow_pos (by linarith : 0 < 1 - p) (n - r)),
      ← Real.exp_add, Real.log_pow, Real.log_pow, hr_eq, hnr]
    congr 1; ring
  rw [mul_assoc, hexp] at hterm
  have hmul := mul_le_mul_of_nonneg_right hterm (le_of_lt (Real.exp_pos ((n : ℝ) * binEnt p)))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

lemma choose_ge_exp_binEnt {n r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ n) :
    Real.exp ((n : ℝ) * binEnt ((r : ℝ) / (n : ℝ))) / (3 * Real.sqrt r) ≤ (n.choose r : ℝ) := by
  have hrlt : r < n := by omega
  have hrle : r ≤ n := le_of_lt hrlt
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set p : ℝ := (r : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (by positivity) hnpos
  have hp1 : p < 1 := (div_lt_one hnpos).mpr (by exact_mod_cast hrlt)
  have hnr_pos : 1 ≤ n - r := by omega
  have h1mp : 1 - p = ((n - r : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hrle]; field_simp
  have hch_fac : (n.choose r : ℝ) * ((r.factorial : ℝ) * ((n - r).factorial : ℝ)) = (n.factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial hrle
    have hR : ((n.choose r * r.factorial * (n - r).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast this
    push_cast at hR; linarith
  have hn_st := factorial_ge_stirling n
  have hr_st := factorial_le_stirling r hr1
  have hnr_st := factorial_le_stirling (n - r) hnr_pos
  have hpi_lo : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have he_hi : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hrt2pi : (2.5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hconst : (Real.exp 1) ^ 2 ≤ 3 * Real.sqrt (2 * Real.pi) := by nlinarith [Real.exp_pos 1]
  have hexp_eq : Real.exp ((n : ℝ) * binEnt p) * ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) =
      (n : ℝ) ^ n := by
    rw [binEnt_eq_of_mem hp0 hp1]
    have hr_eq : (r : ℝ) = (n : ℝ) * p := by dsimp only [p]; field_simp
    have hnr_eq : ((n - r : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by rw [h1mp]; field_simp
    have hLHS_pos : 0 < (r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r) := by positivity
    rw [← Real.exp_log hLHS_pos, ← Real.exp_add, ← Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) ^ n)]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      hr_eq, hnr_eq, Real.log_mul hnpos.ne' hp0.ne', Real.log_mul hnpos.ne' (by linarith : (1 - p) ≠ 0)]
    ring
  have hpow_e : ((r : ℝ) / Real.exp 1) ^ r * (((n - r : ℕ) : ℝ) / Real.exp 1) ^ (n - r) =
      ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) / (Real.exp 1) ^ n := by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hrle]
  have hrt_n : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hrt_nr_le : Real.sqrt ((n - r : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n r)
  have hden_pos : (0 : ℝ) < 3 * Real.sqrt r := by positivity
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) * ((n - r).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  refine le_of_mul_le_mul_right ?_ hfac_pos
  have hprod_le : (r.factorial : ℝ) * ((n - r).factorial : ℝ) ≤
      (Real.exp 1) ^ 2 * Real.sqrt r * Real.sqrt (n : ℝ) *
        (((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) / (Real.exp 1) ^ n) := by
    calc (r.factorial : ℝ) * ((n - r).factorial : ℝ)
        ≤ (Real.exp 1 * Real.sqrt r * ((r : ℝ) / Real.exp 1) ^ r) *
            (Real.exp 1 * Real.sqrt ((n - r : ℕ) : ℝ) * (((n - r : ℕ) : ℝ) / Real.exp 1) ^ (n - r)) :=
          mul_le_mul hr_st hnr_st (by positivity) (by positivity)
      _ = (Real.exp 1) ^ 2 * Real.sqrt r * Real.sqrt ((n - r : ℕ) : ℝ) *
            (((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) / (Real.exp 1) ^ n) := by
          rw [← hpow_e]; ring
      _ ≤ (Real.exp 1) ^ 2 * Real.sqrt r * Real.sqrt (n : ℝ) *
            (((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) / (Real.exp 1) ^ n) := by
          gcongr
  calc Real.exp ((n : ℝ) * binEnt p) * ((r.factorial : ℝ) * ((n - r).factorial : ℝ))
      ≤ Real.exp ((n : ℝ) * binEnt p) *
          ((Real.exp 1) ^ 2 * Real.sqrt r * Real.sqrt (n : ℝ) *
            (((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) / (Real.exp 1) ^ n)) :=
        mul_le_mul_of_nonneg_left hprod_le (le_of_lt (Real.exp_pos _))
    _ = (Real.exp 1) ^ 2 * Real.sqrt r * Real.sqrt (n : ℝ) *
          ((Real.exp ((n : ℝ) * binEnt p) * ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r))) / (Real.exp 1) ^ n) := by
        ring
    _ = (Real.exp 1) ^ 2 * Real.sqrt r * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
        rw [hexp_eq, div_pow]
    _ ≤ (3 * Real.sqrt (2 * Real.pi)) * Real.sqrt r * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
        gcongr
    _ = 3 * Real.sqrt r * (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
        rw [hrt_n]; ring
    _ ≤ 3 * Real.sqrt r * (n.factorial : ℝ) := by gcongr
    _ = (n.choose r : ℝ) * (3 * Real.sqrt r) * ((r.factorial : ℝ) * ((n - r).factorial : ℝ)) := by
        rw [← hch_fac]; ring

-- E3: log 2 - binEnt ((1 - w) / 2) bounds
lemma hasDerivAt_log_two_sub_binEnt {w : ℝ} (hw0 : -1 < w) (hw1 : w < 1) :
    HasDerivAt (fun t => Real.log 2 - (-((1 - t) / 2) * Real.log ((1 - t) / 2) -
        ((1 + t) / 2) * Real.log ((1 + t) / 2)))
      ((1 / 2) * (Real.log (1 + w) - Real.log (1 - w))) w := by
  have h1m : 1 - w ≠ 0 := by linarith
  have h1p : 1 + w ≠ 0 := by linarith
  have h1m2 : (1 - w) / 2 ≠ 0 := by linarith
  have h1p2 : (1 + w) / 2 ≠ 0 := by linarith
  have ha : HasDerivAt (fun t => (1 - t) / 2) (-1 / 2) w :=
    (hasDerivAt_const_sub_id 1 w).div_const 2
  have hb : HasDerivAt (fun t => (1 + t) / 2) (1 / 2) w :=
    (hasDerivAt_const_add_id 1 w).div_const 2
  have hA : HasDerivAt (fun t => -((1 - t) / 2) * Real.log ((1 - t) / 2))
      ((1 / 2) * Real.log ((1 - w) / 2) + 1 / 2) w :=
    hasDerivAt_eq_deriv (ha.neg.mul (ha.log h1m2)) (by dsimp only [Pi.neg_apply]; field_simp)
  have hB : HasDerivAt (fun t => ((1 + t) / 2) * Real.log ((1 + t) / 2))
      ((1 / 2) * Real.log ((1 + w) / 2) + 1 / 2) w :=
    hasDerivAt_eq_deriv (hb.mul (hb.log h1p2)) (by field_simp)
  have htot := (hasDerivAt_const w (Real.log 2)).sub (hA.sub hB)
  exact hasDerivAt_eq_deriv htot (by
    rw [Real.log_div h1p (by norm_num), Real.log_div h1m (by norm_num)]; ring)

lemma log_two_sub_binEnt_ge {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    w ^ 2 / 2 ≤ Real.log 2 - binEnt ((1 - w) / 2) := by
  let f : ℝ → ℝ := fun t => Real.log 2 - (-((1 - t) / 2) * Real.log ((1 - t) / 2) -
      ((1 + t) / 2) * Real.log ((1 + t) / 2)) - t ^ 2 / 2
  let f' : ℝ → ℝ := fun t => (1 / 2) * (Real.log (1 + t) - Real.log (1 - t)) - t
  have hf'_mono : MonotoneOn f' (Set.Icc 0 w) := by
    refine monotoneOn_of_hasDerivAt_nonneg (fun t => (1 / 2) * (1 / (1 + t) - (-1) / (1 - t)) - 1) ?_ ?_ ?_
    · intro t ht
      have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hw1]
      exact ((continuousAt_const.mul (((continuousAt_const.add continuousAt_id).log h1p).sub
        ((continuousAt_const.sub continuousAt_id).log h1m))).sub continuousAt_id).continuousWithinAt
    · intro t ht
      have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hw1]
      have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t :=
        (hasDerivAt_const_add_id 1 t).log h1p
      have h2 : HasDerivAt (fun u => Real.log (1 - u)) ((-1) / (1 - t)) t :=
        (hasDerivAt_const_sub_id 1 t).log h1m
      exact ((h1.sub h2).const_mul (1 / 2)).sub (hasDerivAt_id' t)
    · intro t ht
      have h1p : 0 < 1 + t := by linarith [ht.1]
      have h1m : 0 < 1 - t := by linarith [ht.2, hw1]
      have hsimp : (1 / 2 : ℝ) * (1 / (1 + t) - (-1) / (1 - t)) - 1 = t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp; ring
      rw [hsimp]; positivity
  have hf_mono : MonotoneOn f (Set.Icc 0 w) := by
    refine monotoneOn_of_hasDerivAt_nonneg f' ?_ ?_ ?_
    · intro t ht
      have h1m : (1 - t) / 2 ≠ 0 := by linarith [ht.2, hw1]
      have h1p : (1 + t) / 2 ≠ 0 := by linarith [ht.1]
      have c1 : ContinuousAt (fun u => (1 - u) / 2) t := (continuousAt_const.sub continuousAt_id).div_const 2
      have c2 : ContinuousAt (fun u => (1 + u) / 2) t := (continuousAt_const.add continuousAt_id).div_const 2
      exact ((continuousAt_const.sub ((c1.neg.mul (c1.log h1m)).sub
        (c2.mul (c2.log h1p)))).sub
        ((continuousAt_id.pow 2).div_const 2)).continuousWithinAt
    · intro t ht
      have hbase := hasDerivAt_log_two_sub_binEnt (w := t) (by linarith [ht.1]) (by linarith [ht.2, hw1])
      have hsq : HasDerivAt (fun u => u ^ 2 / 2) t t :=
        hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 2 2 t) (by push_cast; ring)
      exact hbase.sub hsq
    · intro t ht
      have hf'0 : f' 0 = 0 := by simp [f']
      have := hf'_mono ⟨le_rfl, hw0⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1)
      linarith
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h1 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    have h2 : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    rw [h1, h2, Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
  have hfw := hf_mono ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
  have hbin : binEnt ((1 - w) / 2) = -((1 - w) / 2) * Real.log ((1 - w) / 2) -
      ((1 + w) / 2) * Real.log ((1 + w) / 2) := by
    rw [binEnt_eq_of_mem (by linarith) (by linarith)]
    have : 1 - (1 - w) / 2 = (1 + w) / 2 := by ring
    rw [this]
  rw [hbin]
  dsimp only [f] at hfw hf0
  linarith

lemma log_two_sub_binEnt_le {w : ℝ} (hw0 : 0 ≤ w) (hw2 : w ^ 2 ≤ 8 / 15) :
    Real.log 2 - binEnt ((1 - w) / 2) ≤ w ^ 2 / 2 + w ^ 4 / 12 + w ^ 6 / 14 := by
  have hw1 : w < 1 := by nlinarith
  let f : ℝ → ℝ := fun t => (t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 14) -
    (Real.log 2 - (-((1 - t) / 2) * Real.log ((1 - t) / 2) - ((1 + t) / 2) * Real.log ((1 + t) / 2)))
  let f' : ℝ → ℝ := fun t => (t + t ^ 3 / 3 + 3 / 7 * t ^ 5) - (1 / 2) * (Real.log (1 + t) - Real.log (1 - t))
  have hf'_mono : MonotoneOn f' (Set.Icc 0 w) := by
    refine monotoneOn_of_hasDerivAt_nonneg (fun t => (1 + t ^ 2 + 15 / 7 * t ^ 4) - (1 / 2) * (1 / (1 + t) - (-1) / (1 - t))) ?_ ?_ ?_
    · intro t ht
      have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hw1]
      exact (((continuousAt_id.add ((continuousAt_id.pow 3).div_const 3)).add
        (continuousAt_const.mul (continuousAt_id.pow 5))).sub
        (continuousAt_const.mul (((continuousAt_const.add continuousAt_id).log h1p).sub
          ((continuousAt_const.sub continuousAt_id).log h1m)))).continuousWithinAt
    · intro t ht
      have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hw1]
      have hp1 : HasDerivAt (fun u => u + u ^ 3 / 3 + 3 / 7 * u ^ 5) (1 + t ^ 2 + 15 / 7 * t ^ 4) t := by
        have h3 : HasDerivAt (fun u => u ^ 3 / 3) (t ^ 2) t :=
          hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 3 3 t) (by push_cast; ring)
        have h5 : HasDerivAt (fun u => 3 / 7 * u ^ 5) (15 / 7 * t ^ 4) t :=
          hasDerivAt_eq_deriv ((hasDerivAt_pow 5 t).const_mul (3 / 7)) (by push_cast; ring)
        exact ((hasDerivAt_id' t).add h3).add h5
      have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t :=
        (hasDerivAt_const_add_id 1 t).log h1p
      have h2 : HasDerivAt (fun u => Real.log (1 - u)) ((-1) / (1 - t)) t :=
        (hasDerivAt_const_sub_id 1 t).log h1m
      exact hp1.sub ((h1.sub h2).const_mul (1 / 2))
    · intro t ht
      have h1p : 0 < 1 + t := by linarith [ht.1]
      have h1m : 0 < 1 - t := by linarith [ht.2, hw1]
      have ht2 : t ^ 2 ≤ 8 / 15 := le_trans (pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) 2) hw2
      have hsimp : (1 + t ^ 2 + 15 / 7 * t ^ 4) - (1 / 2) * (1 / (1 + t) - (-1) / (1 - t)) =
          t ^ 4 * (8 - 15 * t ^ 2) / (7 * (1 + t) * (1 - t)) := by
        field_simp; ring
      rw [hsimp]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hf_mono : MonotoneOn f (Set.Icc 0 w) := by
    refine monotoneOn_of_hasDerivAt_nonneg f' ?_ ?_ ?_
    · intro t ht
      have h1m : (1 - t) / 2 ≠ 0 := by linarith [ht.2, hw1]
      have h1p : (1 + t) / 2 ≠ 0 := by linarith [ht.1]
      have c1 : ContinuousAt (fun u => (1 - u) / 2) t := (continuousAt_const.sub continuousAt_id).div_const 2
      have c2 : ContinuousAt (fun u => (1 + u) / 2) t := (continuousAt_const.add continuousAt_id).div_const 2
      exact ((((continuousAt_id.pow 2).div_const 2).add ((continuousAt_id.pow 4).div_const 12)).add
        ((continuousAt_id.pow 6).div_const 14)).sub
        (continuousAt_const.sub ((c1.neg.mul (c1.log h1m)).sub
          (c2.mul (c2.log h1p)))) |>.continuousWithinAt
    · intro t ht
      have hp : HasDerivAt (fun u => u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 14) (t + t ^ 3 / 3 + 3 / 7 * t ^ 5) t := by
        have h2 : HasDerivAt (fun u => u ^ 2 / 2) t t :=
          hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 2 2 t) (by push_cast; ring)
        have h4 : HasDerivAt (fun u => u ^ 4 / 12) (t ^ 3 / 3) t :=
          hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 4 12 t) (by push_cast; ring)
        have h6 : HasDerivAt (fun u => u ^ 6 / 14) (3 / 7 * t ^ 5) t :=
          hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 6 14 t) (by push_cast; ring)
        exact (h2.add h4).add h6
      exact hp.sub (hasDerivAt_log_two_sub_binEnt (w := t) (by linarith [ht.1]) (by linarith [ht.2, hw1]))
    · intro t ht
      have hf'0 : f' 0 = 0 := by simp [f']
      have := hf'_mono ⟨le_rfl, hw0⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1)
      linarith
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h1 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    have h2 : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    rw [h1, h2, Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
  have hfw := hf_mono ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
  have hbin : binEnt ((1 - w) / 2) = -((1 - w) / 2) * Real.log ((1 - w) / 2) -
      ((1 + w) / 2) * Real.log ((1 + w) / 2) := by
    rw [binEnt_eq_of_mem (by linarith) (by linarith)]
    have : 1 - (1 - w) / 2 = (1 + w) / 2 := by ring
    rw [this]
  rw [hbin]
  dsimp only [f] at hfw hf0
  linarith

-- E4: binEnt near 0
lemma binEnt_le_small {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    binEnt u ≤ u * (Real.log (1 / u) + 1) := by
  rw [binEnt_eq_of_mem hu0 hu1, Real.log_div one_ne_zero hu0.ne', Real.log_one]
  have h1mu : 1 - u ≠ 0 := by linarith
  have hlog : -u / (1 - u) ≤ Real.log (1 - u) := by
    have hinv : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith))
    rw [Real.log_div one_ne_zero h1mu, Real.log_one] at hinv
    have h1 : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp; ring
    have h2 : -(u / (1 - u)) = -u / (1 - u) := by ring
    linarith
  have hmul : -u ≤ (1 - u) * Real.log (1 - u) := by
    have := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 - u)
    have hcancel : (1 - u) * (-u / (1 - u)) = -u := by field_simp
    linarith
  linarith

lemma binEnt_ge_small {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 1 / 2) :
    u * Real.log (1 / u) + u - u ^ 2 / 2 - u ^ 3 / 3 ≤ binEnt u := by
  rw [binEnt_eq_of_mem hu0 (by linarith), Real.log_div one_ne_zero hu0.ne', Real.log_one]
  let g : ℝ → ℝ := fun t => -(1 - t) * Real.log (1 - t) - (t - t ^ 2 / 2 - t ^ 3 / 3)
  let g' : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hg'_mono : MonotoneOn g' (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivAt_nonneg (fun t => (-1) / (1 - t) + 1 + 2 * t) ?_ ?_ ?_
    · intro t ht
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hu2]
      exact ((((continuousAt_const.sub continuousAt_id).log h1m).add
        continuousAt_id).add (continuousAt_id.pow 2)).continuousWithinAt
    · intro t ht
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hu2]
      have h1 : HasDerivAt (fun v => Real.log (1 - v)) ((-1) / (1 - t)) t :=
        (hasDerivAt_const_sub_id 1 t).log h1m
      have h2 : HasDerivAt (fun v => v ^ 2) (2 * t) t :=
        hasDerivAt_eq_deriv (hasDerivAt_pow 2 t) (by push_cast; ring)
      exact (h1.add (hasDerivAt_id' t)).add h2
    · intro t ht
      have h1m : 0 < 1 - t := by linarith [ht.2, hu2]
      have hsimp : (-1) / (1 - t) + 1 + 2 * t = t * (1 - 2 * t) / (1 - t) := by field_simp; ring
      rw [hsimp]
      exact div_nonneg (mul_nonneg (le_of_lt ht.1) (by linarith [ht.2, hu2])) (le_of_lt h1m)
  have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivAt_nonneg g' ?_ ?_ ?_
    · intro t ht
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hu2]
      exact (((continuousAt_const.sub continuousAt_id).neg.mul
        ((continuousAt_const.sub continuousAt_id).log h1m)).sub
        ((continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2)).sub
          ((continuousAt_id.pow 3).div_const 3))).continuousWithinAt
    · intro t ht
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hu2]
      have ha : HasDerivAt (fun v => -(1 - v)) 1 t :=
        hasDerivAt_eq_deriv (hasDerivAt_const_sub_id 1 t).neg (by ring)
      have hb : HasDerivAt (fun v => Real.log (1 - v)) ((-1) / (1 - t)) t :=
        (hasDerivAt_const_sub_id 1 t).log h1m
      have hA : HasDerivAt (fun v => -(1 - v) * Real.log (1 - v)) (Real.log (1 - t) + 1) t :=
        hasDerivAt_eq_deriv (ha.mul hb) (by field_simp)
      have hB : HasDerivAt (fun v => v - v ^ 2 / 2 - v ^ 3 / 3) (1 - t - t ^ 2) t := by
        have h2 : HasDerivAt (fun v => v ^ 2 / 2) t t :=
          hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 2 2 t) (by push_cast; ring)
        have h3 : HasDerivAt (fun v => v ^ 3 / 3) (t ^ 2) t :=
          hasDerivAt_eq_deriv (hasDerivAt_pow_div_const 3 3 t) (by push_cast; ring)
        exact ((hasDerivAt_id' t).sub h2).sub h3
      exact hasDerivAt_eq_deriv (hA.sub hB) (by dsimp only [g']; ring)
    · intro t ht
      have hg'0 : g' 0 = 0 := by simp [g']
      have := hg'_mono ⟨le_rfl, le_of_lt hu0⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1)
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgu := hg_mono ⟨le_rfl, le_of_lt hu0⟩ ⟨le_of_lt hu0, le_rfl⟩ (le_of_lt hu0)
  dsimp only [g] at hgu hg0
  linarith

-- E5: Duality identity + lower bound binEnt u + binEnt v - log 2 >= u * (log (1/u) - 1)
lemma dual_symm {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    let v := 1 / 2 - Real.sqrt (u * (1 - u))
    0 ≤ v ∧ v ≤ 1 / 2 ∧ 1 / 2 - Real.sqrt (v * (1 - v)) = u := by
  intro v
  have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have hprod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hrt_le : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hv2 : v ≤ 1 / 2 := by dsimp only [v]; linarith [Real.sqrt_nonneg (u * (1 - u))]
  have hvprod : v * (1 - v) = (1 / 2 - u) ^ 2 := by
    dsimp only [v]
    have hsq : Real.sqrt (u * (1 - u)) ^ 2 = u * (1 - u) := Real.sq_sqrt hprod
    nlinarith
  have hrtv : Real.sqrt (v * (1 - v)) = 1 / 2 - u := by
    rw [hvprod, Real.sqrt_sq (by linarith)]
  exact ⟨hv0, hv2, by linarith⟩

lemma binEnt_dual_ge {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 0.1465) :
    u * (Real.log (1 / u) - 1) ≤
      binEnt u + binEnt (1 / 2 - Real.sqrt (u * (1 - u))) - Real.log 2 := by
  set w := 2 * Real.sqrt (u * (1 - u))
  have hprod : 0 ≤ u * (1 - u) := mul_nonneg (le_of_lt hu0) (by linarith)
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hw_sq : w ^ 2 = 4 * u * (1 - u) := by
    dsimp only [w]; rw [mul_pow, Real.sq_sqrt hprod]; ring
  have hw2 : w ^ 2 ≤ 8 / 15 := by rw [hw_sq]; nlinarith
  have hv_eq : 1 / 2 - Real.sqrt (u * (1 - u)) = (1 - w) / 2 := by dsimp only [w]; ring
  have hE3 := log_two_sub_binEnt_le hw0 hw2
  have hE4 := binEnt_ge_small hu0 (by linarith)
  rw [hv_eq]
  have hw4 : w ^ 4 = (4 * u * (1 - u)) ^ 2 := by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw_sq]
  have hw6 : w ^ 6 = (4 * u * (1 - u)) ^ 3 := by rw [show w ^ 6 = (w ^ 2) ^ 3 by ring, hw_sq]
  rw [hw_sq, hw4, hw6] at hE3
  have hpoly : 0 ≤ u ^ 2 * (1 / 6 + 7 / 3 * u - 4 / 3 * u ^ 2 - 32 / 7 * u * (1 - u) ^ 3) := by
    apply mul_nonneg (sq_nonneg u)
    have hcub : (1 - u) ^ 3 ≤ 1 - 3 * u + 3 * u ^ 2 := by
      have : (1 - u) ^ 3 = 1 - 3 * u + 3 * u ^ 2 - u ^ 3 := by ring
      have : 0 ≤ u ^ 3 := by positivity
      linarith
    have h1 : 32 / 7 * u * (1 - u) ^ 3 ≤ 32 / 7 * u * (1 - 3 * u + 3 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hcub (by positivity)
    have hu3 : u ^ 3 ≤ 0.15 * u ^ 2 := by nlinarith
    have hquad : 0 ≤ 1 / 6 - 47 / 21 * u + 10.3 * u ^ 2 := by
      nlinarith [sq_nonneg (u - 47 / (42 * 10.3))]
    nlinarith
  have halg : (u * Real.log (1 / u) + u - u ^ 2 / 2 - u ^ 3 / 3) -
      (4 * u * (1 - u) / 2 + (4 * u * (1 - u)) ^ 2 / 12 + (4 * u * (1 - u)) ^ 3 / 14) -
      u * (Real.log (1 / u) - 1) =
      u ^ 2 * (1 / 6 + 7 / 3 * u - 4 / 3 * u ^ 2 - 32 / 7 * u * (1 - u) ^ 3) := by ring
  linarith

-- Clean standalone algebraic inequalities for Branch 1
lemma branch1_ineq_A {k l : ℝ} (hl : 3 ≤ l) (hk : 18 ≤ k) (hlk : l + 1 ≤ k) :
    3.25 + 3.5 * Real.log k + Real.log l ≤
      l * (Real.log k - 1.16) + 2 * (k - l) * Real.log 2 := by
  have hlog18_lo : (2.88 : ℝ) < Real.log 18 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo]
  have hlog18_hi : Real.log 18 < (2.90 : ℝ) := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi]
  have hlogk_lo : (2.88 : ℝ) < Real.log k := lt_of_lt_of_le hlog18_lo (Real.log_le_log (by norm_num) hk)
  have hlogl_le : Real.log l ≤ Real.log k := Real.log_le_log (by linarith) (by linarith)
  have hstep1 : 3 * (Real.log k - 1.16) + 1.38 * (k - 3) ≤
      l * (Real.log k - 1.16) + 1.38 * (k - l) := by nlinarith
  have hmono := mono_of_xlog (a := 18) (b := k) (A := 0) (B := 1.38) (C := -1.5) (D := -10.87)
    (by norm_num) hk (fun y hy => by
      have hy18 : 18 ≤ y := le_of_lt hy.1
      have hdiv : 1.5 / y ≤ 1.5 / 18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy18
      have hneg : -1.5 / y = -(1.5 / y) := by ring
      linarith)
  have h2l2 : 1.38 * (k - l) ≤ 2 * (k - l) * Real.log 2 := by nlinarith [log_two_lo]
  linarith [hlog18_hi]

lemma branch1_ineq_B {k l : ℝ} (hl : 3 ≤ l) (hk : 18 ≤ k) (hlk : l + 1 ≤ k) :
    3.25 + 3.5 * Real.log l + Real.log k ≤ k * (Real.log l + 0.79) - 2.12 * l := by
  have hlog18_lo : (2.88 : ℝ) < Real.log 18 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo]
  have hlog18_hi : Real.log 18 < (2.90 : ℝ) := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi]
  have hlogl_lo : (1.098 : ℝ) < Real.log l :=
    lt_of_lt_of_le log_three_lo (Real.log_le_log (by norm_num) hl)
  have hk_mono : ∀ k0 : ℝ, 18 ≤ k0 → k0 ≤ k →
      k0 * (Real.log l + 0.79) - Real.log k0 ≤ k * (Real.log l + 0.79) - Real.log k := by
    intro k0 hk0 hle
    have hm := mono_of_xlog (a := k0) (b := k) (A := 0) (B := Real.log l + 0.79) (C := -1) (D := 0)
      (by linarith) hle (fun y hy => by
        have hy18 : 18 ≤ y := by linarith [hy.1]
        have hdiv : 1 / y ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) hy18
        have hneg : -1 / y = -(1 / y) := by ring
        linarith)
    linarith
  by_cases hl18 : l ≤ 18
  · have hm := hk_mono 18 le_rfl hk
    -- Concave in l ∈ [3, 18]: 0 ≤ 14.5 * log l - 2.12 * l + 8.07
    have hconc := nonneg_of_xlog_concave (a := 3) (b := 18) (x := l)
      (A := 0) (B := -2.12) (C := 14.5) (D := 8.07) (by norm_num) hl hl18
      (fun _ _ => by norm_num)
      (by linarith [log_three_lo])
      (by linarith [hlog18_lo])
    linarith [hlog18_hi]
  · have hl18' : 18 ≤ l := le_of_not_ge hl18
    have hm := hk_mono l hl18' (by linarith)
    have hmono := mono_of_xlog (a := 18) (b := l) (A := 1) (B := -1.33) (C := -4.5) (D := -3.25)
      (by norm_num) hl18' (fun y hy => by
        have hy18 : 18 ≤ y := le_of_lt hy.1
        have hly : (2.88 : ℝ) < Real.log y := lt_of_lt_of_le hlog18_lo (Real.log_le_log (by norm_num) hy18)
        have hdiv : 4.5 / y ≤ 4.5 / 18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy18
        have hneg : -4.5 / y = -(4.5 / y) := by ring
        linarith)
    linarith [hlog18_lo, hlog18_hi]

lemma exp_half_log {x : ℝ} (hx : 0 < x) : Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf

lemma mode1_err_bound {a b cNi cNr p2N p2d p2s eA eB : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hcNi : 0 < cNi) (hcNr : 0 < cNr)
    (hp2N : 0 < p2N) (hp2d : 0 < p2d) (hp2s : 0 < p2s) (heA : 0 < eA) (heB : 0 < eB)
    (hCi : eA / (3 * Real.sqrt (a * b / 2)) ≤ cNi)
    (hCr : eB / (3 * Real.sqrt b) ≤ cNr)
    (hlog : Real.log (36 / Real.sqrt 2) + 3.5 * Real.log a + Real.log b ≤
      Real.log eA + Real.log eB - Real.log p2N + 2 * Real.log p2s) :
    Real.sqrt a * a / p2d * Real.sqrt (p2N / (cNi * cNr)) ≤ (1 / 2 : ℝ) * (p2s / p2d) := by
  have hexp := Real.exp_le_exp.mpr hlog
  have hLHS : Real.exp (Real.log (36 / Real.sqrt 2) + 3.5 * Real.log a + Real.log b) =
      36 * a ^ 3 * Real.sqrt (a * b / 2) * Real.sqrt b := by
    have hrtN : Real.sqrt (a * b / 2) = Real.sqrt a * Real.sqrt b / Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt ha)]
    have ha35 : Real.exp (3.5 * Real.log a) = a ^ 3 * Real.sqrt a := by
      rw [show (3.5 : ℝ) * Real.log a = (3 : ℝ) * Real.log a + (1 / 2 : ℝ) * Real.log a by ring,
        Real.exp_add, show (3 : ℝ) * Real.log a = Real.log (a ^ 3) by rw [Real.log_pow]; norm_num,
        Real.exp_log (pow_pos ha 3), exp_half_log ha]
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hb, ha35, hrtN]
    have hbb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (le_of_lt hb)
    have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
    calc 36 / Real.sqrt 2 * (a ^ 3 * Real.sqrt a) * b
        = 36 / Real.sqrt 2 * (a ^ 3 * Real.sqrt a) * (Real.sqrt b * Real.sqrt b) := by rw [hbb]
      _ = 36 * a ^ 3 * (Real.sqrt a * Real.sqrt b / Real.sqrt 2) * Real.sqrt b := by field_simp
  have hRHS : Real.exp (Real.log eA + Real.log eB - Real.log p2N + 2 * Real.log p2s) =
      eA * eB * p2s ^ 2 / p2N := by
    have h2s : Real.exp (2 * Real.log p2s) = p2s ^ 2 := by
      rw [show (2 : ℝ) * Real.log p2s = Real.log (p2s ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (pow_pos hp2s 2)]
    rw [show Real.log eA + Real.log eB - Real.log p2N + 2 * Real.log p2s =
        (Real.log eA + Real.log eB + 2 * Real.log p2s) - Real.log p2N by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log heA, Real.exp_log heB,
      Real.exp_log hp2N, h2s]
  rw [hLHS, hRHS] at hexp
  have hprod : eA * eB / (9 * Real.sqrt (a * b / 2) * Real.sqrt b) ≤ cNi * cNr := by
    have h := mul_le_mul hCi hCr (by positivity) (by positivity)
    rw [div_mul_div_comm] at h
    exact le_trans (le_of_eq (by ring)) h
  have hmain4 : 4 * a ^ 3 * p2N ≤ p2s ^ 2 * (cNi * cNr) := by
    have hstep1 : 4 * a ^ 3 * p2N ≤ p2s ^ 2 * (eA * eB / (9 * Real.sqrt (a * b / 2) * Real.sqrt b)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hexp' := (le_div_iff₀ hp2N).mp hexp
      linarith [show 4 * a ^ 3 * p2N * (9 * Real.sqrt (a * b / 2) * Real.sqrt b) =
          36 * a ^ 3 * Real.sqrt (a * b / 2) * Real.sqrt b * p2N by ring,
        show p2s ^ 2 * (eA * eB) = eA * eB * p2s ^ 2 by ring]
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hprod (sq_nonneg p2s))
  have hsq : (Real.sqrt a * a / p2d * Real.sqrt (p2N / (cNi * cNr))) ^ 2 ≤
      ((1 / 2 : ℝ) * (p2s / p2d)) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (le_of_lt ha),
      Real.sq_sqrt (by positivity)]
    rw [show a * a ^ 2 / p2d ^ 2 * (p2N / (cNi * cNr)) = (a ^ 3 * p2N) / (p2d ^ 2 * (cNi * cNr)) by ring,
      show 1 ^ 2 / 2 ^ 2 * (p2s / p2d) ^ 2 = p2s ^ 2 / (4 * p2d ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hmain4 (sq_nonneg p2d)
    linarith [show a ^ 3 * p2N * (4 * p2d ^ 2) = (4 * a ^ 3 * p2N) * p2d ^ 2 by ring,
      show p2s ^ 2 * (p2d ^ 2 * (cNi * cNr)) = (p2s ^ 2 * (cNi * cNr)) * p2d ^ 2 by ring]
  exact le_of_sq_le_sq hsq (by positivity)

lemma binEnt_inv_ge {x c : ℝ} (hx : 2 ≤ x) (hc : c ≤ 1 - 1 / (2 * x) - 1 / (3 * x ^ 2)) :
    (1 / x) * (Real.log x + c) ≤ binEnt (1 / x) := by
  have hx0 : 0 < x := by linarith
  have hu2 : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
  have hE4 := binEnt_ge_small (u := 1 / x) (by positivity) hu2
  have h1 : 1 / (1 / x) = x := by field_simp
  rw [h1] at hE4
  have halg : (1 / x) * Real.log x + 1 / x - (1 / x) ^ 2 / 2 - (1 / x) ^ 3 / 3 =
      (1 / x) * (Real.log x + (1 - 1 / (2 * x) - 1 / (3 * x ^ 2))) := by field_simp; ring
  have hmul : (1 / x) * (Real.log x + c) ≤ (1 / x) * (Real.log x + (1 - 1 / (2 * x) - 1 / (3 * x ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

lemma two_pow_gap_ge {k l : ℕ} (hlk : l < k) :
    (2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k := by
  have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlk)]
  have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - l) := by
    have : 1 ≤ k - l := by omega
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k - l) := pow_le_pow_right₀ (by norm_num) this
    simpa using h2
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have h2kl_pos : (0 : ℝ) < (2 : ℝ) ^ (k - l) := by positivity
  rw [hsplit, div_sub_div _ _ h2l_pos.ne' (mul_pos h2kl_pos h2l_pos).ne',
    div_le_div_iff₀ (mul_pos h2kl_pos h2l_pos) (mul_pos h2l_pos (mul_pos h2kl_pos h2l_pos))]
  have h1 : (2 : ℝ) ^ (k - l) ≤ 2 * (2 : ℝ) ^ (k - l) - 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right h1
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ l * ((2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l))
  linarith [show (2 * ((2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l) - (2 : ℝ) ^ l * 2) *
      ((2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l) =
      (2 * (2 : ℝ) ^ (k - l) - 2) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l)) by ring]

lemma branch1_loss_le {k l α : ℝ} (hk : 18 ≤ k) (hl : 0 ≤ l) (hα0 : 0 < α) (hα2 : α ≤ 1 / 2)
    (hpc : 1 / 2 - Real.sqrt (α * (1 - α)) < 1 / k) :
    (k * l) * (Real.log 2 - binEnt α) ≤ 2.12 * l := by
  set pc : ℝ := 1 / 2 - Real.sqrt (α * (1 - α))
  obtain ⟨hpc0, hpc2, hdual⟩ := dual_symm (le_of_lt hα0) hα2
  change 0 ≤ pc at hpc0
  change pc ≤ 1 / 2 at hpc2
  change 1 / 2 - Real.sqrt (pc * (1 - pc)) = α at hdual
  set w := 2 * Real.sqrt (pc * (1 - pc))
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hw_sq : w ^ 2 = 4 * pc * (1 - pc) := by
    dsimp only [w]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hpc0 (by linarith))]; ring
  have hw_lt : w ^ 2 ≤ 4 / k := by
    rw [hw_sq]
    have h1 : pc * (1 - pc) ≤ pc := by nlinarith
    have h4 : 4 * (1 / k) = 4 / k := by ring
    linarith
  have hw2_le : w ^ 2 ≤ 2 / 9 :=
    le_trans hw_lt (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hα_eq : α = (1 - w) / 2 := by dsimp only [w]; linarith
  rw [hα_eq]
  have hE3 := log_two_sub_binEnt_le hw0 (by linarith : w ^ 2 ≤ 8 / 15)
  have hpoly : w ^ 2 / 2 + w ^ 4 / 12 + w ^ 6 / 14 ≤ 0.53 * w ^ 2 := by
    have h4 : w ^ 4 ≤ (2 / 9) * w ^ 2 := by nlinarith [sq_nonneg w]
    have h6 : w ^ 6 ≤ (4 / 81) * w ^ 2 := by nlinarith [sq_nonneg w]
    nlinarith
  have h1 : Real.log 2 - binEnt ((1 - w) / 2) ≤ 2.12 / k := by
    have : 0.53 * w ^ 2 ≤ 0.53 * (4 / k) := mul_le_mul_of_nonneg_left hw_lt (by norm_num)
    linarith [show (0.53 : ℝ) * (4 / k) = 2.12 / k by ring]
  have hk_ne : k ≠ 0 := by linarith
  calc k * l * (Real.log 2 - binEnt ((1 - w) / 2))
      ≤ k * l * (2.12 / k) := mul_le_mul_of_nonneg_left h1 (by nlinarith)
    _ = 2.12 * l := by field_simp

-- Branch 1: p_c < 1 / k, k ≥ 18, 3 ≤ l < k
lemma branch1_symbolic {k l m : ℕ} (hl : 3 ≤ l) (hk : 18 ≤ k) (hlk : l < k)
    (hm1 : 1 ≤ m) (h4m : 4 * m < k * l)
    (hpc : 1 / 2 - Real.sqrt (((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) *
      (1 - ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ))) < 1 / (k : ℝ)) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  set N := k * l
  set i := 2 * m
  have hi_le : 2 * i ≤ N := by omega
  have hi_pos : 1 ≤ i := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos (by omega) (by omega); positivity
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  have hkR : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlR : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlkR : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlk
  set α : ℝ := (i : ℝ) / (N : ℝ)
  have hα0 : 0 < α := div_pos (by positivity) hNpos
  have hα2 : α ≤ 1 / 2 := by
    dsimp only [α]; rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (2 * i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi_le
    linarith
  have hloss : (N : ℝ) * (Real.log 2 - binEnt α) ≤ 2.12 * (l : ℝ) := by
    rw [hNcast]; exact branch1_loss_le hkR (by linarith) hα0 hα2 hpc
  have hg_lb : (2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ l - 2 / (2 : ℝ) ^ k :=
    two_pow_gap_ge hlk
  have hCi : Real.exp ((N : ℝ) * binEnt α) / (3 * Real.sqrt ((k : ℝ) * (l : ℝ) / 2)) ≤ (N.choose i : ℝ) := by
    have h1 := choose_ge_exp_binEnt (n := N) (r := i) hi_pos hi_le
    have hrt : Real.sqrt (i : ℝ) ≤ Real.sqrt ((k : ℝ) * (l : ℝ) / 2) := by
      apply Real.sqrt_le_sqrt
      have : (2 * i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi_le
      linarith [hNcast]
    exact le_trans (div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity)
      (mul_le_mul_of_nonneg_left hrt (by norm_num))) h1
  have hCl : Real.exp ((N : ℝ) * binEnt (1 / (k : ℝ))) / (3 * Real.sqrt l) ≤ (N.choose l : ℝ) := by
    have h1 := choose_ge_exp_binEnt (n := N) (r := l) (by omega)
      (by dsimp [N]; exact le_trans (Nat.mul_le_mul_right l (by omega : 2 ≤ k)) le_rfl)
    have hdiv : (l : ℝ) / (N : ℝ) = 1 / (k : ℝ) := by rw [hNcast]; field_simp
    rw [hdiv] at h1; exact h1
  have hCk : Real.exp ((N : ℝ) * binEnt (1 / (l : ℝ))) / (3 * Real.sqrt k) ≤ (N.choose k : ℝ) := by
    have h1 := choose_ge_exp_binEnt (n := N) (r := k) (by omega)
      (by dsimp [N]; rw [Nat.mul_comm k l]; exact Nat.mul_le_mul_right k (by omega : 2 ≤ l))
    have hdiv : (k : ℝ) / (N : ℝ) = 1 / (l : ℝ) := by rw [hNcast]; field_simp
    rw [hdiv] at h1; exact h1
  have hlog36 : Real.log (36 / Real.sqrt 2) ≤ 3.25 := by
    have h36 : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by positivity), Real.log_sqrt (by norm_num), h36,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    linarith [log_two_lo, log_two_hi, log_three_hi]
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hNl_pos : (0 : ℝ) < (N.choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (by dsimp [N]; exact Nat.le_mul_of_pos_left l (by omega))
  have hNk_pos : (0 : ℝ) < (N.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by dsimp [N]; exact Nat.le_mul_of_pos_right k (by omega))
  have herrA1 : Real.sqrt k * (k : ℝ) / (2 : ℝ) ^ k *
      Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose l : ℝ))) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k) := by
    refine mode1_err_bound (a := k) (b := l) (cNi := N.choose i) (cNr := N.choose l)
      (p2N := (2 : ℝ) ^ N) (p2d := (2 : ℝ) ^ k) (p2s := (2 : ℝ) ^ (k - l))
      (eA := Real.exp ((N : ℝ) * binEnt α)) (eB := Real.exp ((N : ℝ) * binEnt (1 / (k : ℝ))))
      (by positivity) (by positivity) hNi_pos hNl_pos (by positivity) (by positivity) (by positivity)
      (Real.exp_pos _) (Real.exp_pos _) hCi hCl ?_
    rw [Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow, Nat.cast_sub (le_of_lt hlk)]
    have hNk : (l : ℝ) * (Real.log k + 0.96) ≤ (N : ℝ) * binEnt (1 / (k : ℝ)) := by
      have h1 : 1 / (2 * (k : ℝ)) ≤ 1 / 36 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hk2 : (18 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hkR 2
      have h2 : 1 / (3 * (k : ℝ) ^ 2) ≤ 1 / (3 * 18 ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hbi := binEnt_inv_ge (x := k) (c := 0.96) (by linarith) (by linarith)
      rw [hNcast]
      have hmul := mul_le_mul_of_nonneg_left hbi (by positivity : 0 ≤ (k : ℝ) * (l : ℝ))
      have hcancel : (k : ℝ) * (l : ℝ) * (1 / (k : ℝ) * (Real.log k + 0.96)) = (l : ℝ) * (Real.log k + 0.96) := by
        field_simp
      linarith
    have hA := branch1_ineq_A hlR hkR hlkR
    linarith [hloss, hNk, hlog36]
  have herrB1 : Real.sqrt l * (l : ℝ) / (2 : ℝ) ^ l *
      Real.sqrt ((2 : ℝ) ^ N / ((N.choose i : ℝ) * (N.choose k : ℝ))) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k) := by
    have hsplit_2 : (2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ l := by
      have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlk)]
      rw [hsplit]; field_simp
    rw [hsplit_2]
    have hCi' : Real.exp ((N : ℝ) * binEnt α) / (3 * Real.sqrt ((l : ℝ) * (k : ℝ) / 2)) ≤ (N.choose i : ℝ) := by
      rw [show (l : ℝ) * (k : ℝ) / 2 = (k : ℝ) * (l : ℝ) / 2 by ring]; exact hCi
    refine mode1_err_bound (a := l) (b := k) (cNi := N.choose i) (cNr := N.choose k)
      (p2N := (2 : ℝ) ^ N) (p2d := (2 : ℝ) ^ l) (p2s := 1)
      (eA := Real.exp ((N : ℝ) * binEnt α)) (eB := Real.exp ((N : ℝ) * binEnt (1 / (l : ℝ))))
      (by positivity) (by positivity) hNi_pos hNk_pos (by positivity) (by positivity) one_pos
      (Real.exp_pos _) (Real.exp_pos _) hCi' hCk ?_
    rw [Real.log_exp, Real.log_exp, Real.log_pow, Real.log_one]
    have hNl : (k : ℝ) * (Real.log l + 0.79) ≤ (N : ℝ) * binEnt (1 / (l : ℝ)) := by
      have h1 : 1 / (2 * (l : ℝ)) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hl2 : (3 : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hlR 2
      have h2 : 1 / (3 * (l : ℝ) ^ 2) ≤ 1 / (3 * 3 ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hbi := binEnt_inv_ge (x := l) (c := 0.79) (by linarith) (by linarith)
      rw [hNcast]
      have hmul := mul_le_mul_of_nonneg_left hbi (by positivity : 0 ≤ (k : ℝ) * (l : ℝ))
      have hcancel : (k : ℝ) * (l : ℝ) * (1 / (l : ℝ) * (Real.log l + 0.79)) = (k : ℝ) * (Real.log l + 0.79) := by
        field_simp
      linarith
    have hB := branch1_ineq_B hlR hkR hlkR
    linarith [hNl, hloss, hlog36]
  apply main_mode1_real (by omega) hlk (by omega)
  linarith

-- =========================================================================
-- SECTION 6B: Additional prime log bounds, Mode 2 entropy reduction,
--             Branch 2a (1/k ≤ p_c ≤ α), and Branch 2b (1/k ≤ p_c, α < p_c)
-- =========================================================================

lemma log_three_lo_t : (1.0984 : ℝ) < Real.log 3 := by
  have h1 : Real.log (81 : ℝ) = Real.log (80 * (1 + 1 / 80 : ℝ)) := by norm_num
  have h81 : Real.log (81 : ℝ) = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h80 : Real.log (80 : ℝ) = 4 * Real.log 2 + Real.log 5 := by
    rw [show (80 : ℝ) = 2 ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h80] at h1
  have hge := log_one_add_ge (x := (1 / 80 : ℝ)) (by norm_num)
  linarith [log_two_lo, log_five_lo]

lemma log_three_hi_t : Real.log 3 < (1.0989 : ℝ) := by
  have h1 : Real.log (81 : ℝ) = Real.log (80 * (1 + 1 / 80 : ℝ)) := by norm_num
  have h81 : Real.log (81 : ℝ) = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h80 : Real.log (80 : ℝ) = 4 * Real.log 2 + Real.log 5 := by
    rw [show (80 : ℝ) = 2 ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h80] at h1
  have hle := log_one_add_le (x := (1 / 80 : ℝ)) (by norm_num)
  linarith [log_two_hi, log_five_hi]

lemma log_eleven_lo : (2.397 : ℝ) < Real.log 11 := by
  have h1 : Real.log (121 : ℝ) = Real.log (120 * (1 + 1 / 120 : ℝ)) := by norm_num
  have h121 : Real.log (121 : ℝ) = 2 * Real.log 11 := by
    rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h120 : Real.log (120 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (120 : ℝ) = 2 ^ 3 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h120] at h1
  have hge := log_one_add_ge (x := (1 / 120 : ℝ)) (by norm_num)
  linarith [log_two_lo, log_three_lo_t, log_five_lo]

lemma log_eleven_hi : Real.log 11 < (2.399 : ℝ) := by
  have h1 : Real.log (121 : ℝ) = Real.log (120 * (1 + 1 / 120 : ℝ)) := by norm_num
  have h121 : Real.log (121 : ℝ) = 2 * Real.log 11 := by
    rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h120 : Real.log (120 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (120 : ℝ) = 2 ^ 3 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h120] at h1
  have hle := log_one_add_le (x := (1 / 120 : ℝ)) (by norm_num)
  linarith [log_two_hi, log_three_hi_t, log_five_hi]

lemma log_thirteen_lo : (2.564 : ℝ) < Real.log 13 := by
  have h1 : Real.log (169 : ℝ) = Real.log (168 * (1 + 1 / 168 : ℝ)) := by norm_num
  have h169 : Real.log (169 : ℝ) = 2 * Real.log 13 := by
    rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h168 : Real.log (168 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (168 : ℝ) = 2 ^ 3 * 3 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h168] at h1
  have hge := log_one_add_ge (x := (1 / 168 : ℝ)) (by norm_num)
  linarith [log_two_lo, log_three_lo_t, log_seven_lo]

lemma log_thirteen_hi : Real.log 13 < (2.567 : ℝ) := by
  have h1 : Real.log (169 : ℝ) = Real.log (168 * (1 + 1 / 168 : ℝ)) := by norm_num
  have h169 : Real.log (169 : ℝ) = 2 * Real.log 13 := by
    rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h168 : Real.log (168 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (168 : ℝ) = 2 ^ 3 * 3 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h168] at h1
  have hle := log_one_add_le (x := (1 / 168 : ℝ)) (by norm_num)
  linarith [log_two_hi, log_three_hi_t, log_seven_hi]

lemma log_seventeen_lo : (2.832 : ℝ) < Real.log 17 := by
  have h1 : Real.log (17 : ℝ) = Real.log (16 * (1 + 1 / 16 : ℝ)) := by norm_num
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h16] at h1
  have hge := log_one_add_ge (x := (1 / 16 : ℝ)) (by norm_num)
  linarith [log_two_lo]

lemma log_seventeen_hi : Real.log 17 < (2.836 : ℝ) := by
  have h1 : Real.log (17 : ℝ) = Real.log (16 * (1 + 1 / 16 : ℝ)) := by norm_num
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h16] at h1
  have hle := log_one_add_le (x := (1 / 16 : ℝ)) (by norm_num)
  linarith [log_two_hi]

lemma log_inv_1465_lo : (1.9195 : ℝ) < Real.log (1 / (0.1465 : ℝ)) := by
  have h1 : (1 / (0.1465 : ℝ)) = 7 / (1 + 51 / 2000 : ℝ) := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num)]
  have hle := log_one_add_le (x := (51 / 2000 : ℝ)) (by norm_num)
  linarith [log_seven_lo]

lemma log_inv_1465_hi : Real.log (1 / (0.1465 : ℝ)) < (1.924 : ℝ) := by
  have h1 : (1 / (0.1465 : ℝ)) = 7 / (1 + 51 / 2000 : ℝ) := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num)]
  have hge := log_one_add_ge (x := (51 / 2000 : ℝ)) (by norm_num)
  linarith [log_seven_hi]

lemma binEnt_1464_ge : (0.415 : ℝ) ≤ binEnt (0.1464 : ℝ) := by
  have hE4 := binEnt_ge_small (u := (0.1464 : ℝ)) (by norm_num) (by norm_num)
  have hlog : Real.log (1 / (0.1465 : ℝ)) ≤ Real.log (1 / (0.1464 : ℝ)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  linarith [log_inv_1465_lo]

lemma choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hstep : n.choose b ≤ n.choose (b + 1) := by
      have h1 := Nat.choose_succ_right_eq n b
      have hge : b + 1 ≤ n - b := by omega
      have hmul : (b + 1) * n.choose b ≤ (n - b) * n.choose b := Nat.mul_le_mul_right _ hge
      rw [Nat.mul_comm (n - b), ← h1] at hmul
      exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hmul) (Nat.succ_pos b)
    exact le_trans (ih (by omega)) hstep

lemma mode2_err_bound {K M eC cNi cNt p2N p2d p2s eA eT rI rT H : ℝ}
    (_hK : 0 ≤ K) (hM : 0 < M) (heC : 0 < eC) (hcNi : 0 < cNi) (_hcNt : 0 < cNt)
    (hp2N : 0 < p2N) (hp2d : 0 < p2d) (hp2s : 0 < p2s)
    (heA : 0 < eA) (heT : 0 < eT) (hrI : 0 < rI) (hrT : 0 < rT) (hH : 0 < H)
    (hK_le : K ≤ M * eC)
    (hCi : eA / (3 * rI) ≤ cNi)
    (hCt : eT / (3 * rT) ≤ cNt)
    (hlog : Real.log (9 * M * Real.sqrt (rI * rT) / H) ≤
      (1 / 2) * (Real.log eA + Real.log eT - Real.log p2N) - Real.log eC + Real.log p2s) :
    K / p2d * Real.sqrt (p2N / (cNi * cNt)) ≤ (1 / 3 : ℝ) * H * (p2s / p2d) := by
  have hexp := Real.exp_le_exp.mpr hlog
  have hLHS : Real.exp (Real.log (9 * M * Real.sqrt (rI * rT) / H)) =
      9 * M * Real.sqrt (rI * rT) / H := Real.exp_log (by positivity)
  have hRHS : Real.exp ((1 / 2) * (Real.log eA + Real.log eT - Real.log p2N) - Real.log eC + Real.log p2s) =
      Real.sqrt (eA * eT / p2N) * p2s / eC := by
    have hlog_ratio : Real.log eA + Real.log eT - Real.log p2N = Real.log (eA * eT / p2N) := by
      rw [Real.log_div (mul_pos heA heT).ne' hp2N.ne', Real.log_mul heA.ne' heT.ne']
    rw [show (1 / 2) * (Real.log eA + Real.log eT - Real.log p2N) - Real.log eC + Real.log p2s =
        ((1 / 2) * Real.log (eA * eT / p2N) + Real.log p2s) - Real.log eC by rw [hlog_ratio]; ring,
      Real.exp_sub, Real.exp_add, exp_half_log (by positivity), Real.exp_log hp2s, Real.exp_log heC]
  rw [hLHS, hRHS] at hexp
  have hprod : eA * eT / (9 * rI * rT) ≤ cNi * cNt := by
    have h := mul_le_mul hCi hCt (by positivity) (by positivity)
    rw [div_mul_div_comm] at h
    exact le_trans (le_of_eq (by ring)) h
  have hfrac : p2N / (cNi * cNt) ≤ 9 * (rI * rT) * (p2N / (eA * eT)) := by
    have h1 := div_le_div_of_nonneg_left (le_of_lt hp2N) (by positivity : 0 < eA * eT / (9 * rI * rT)) hprod
    exact le_trans h1 (le_of_eq (by field_simp))
  have hrt : Real.sqrt (p2N / (cNi * cNt)) ≤ 3 * Real.sqrt (rI * rT) * Real.sqrt (p2N / (eA * eT)) := by
    calc Real.sqrt (p2N / (cNi * cNt))
        ≤ Real.sqrt (9 * (rI * rT) * (p2N / (eA * eT))) := Real.sqrt_le_sqrt hfrac
      _ = Real.sqrt 9 * Real.sqrt (rI * rT) * Real.sqrt (p2N / (eA * eT)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 3 * Real.sqrt (rI * rT) * Real.sqrt (p2N / (eA * eT)) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt_inv : Real.sqrt (eA * eT / p2N) * Real.sqrt (p2N / (eA * eT)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show eA * eT / p2N * (p2N / (eA * eT)) = 1 by field_simp,
      Real.sqrt_one]
  have hstep1 : 9 * M * Real.sqrt (rI * rT) * eC ≤ H * p2s * Real.sqrt (eA * eT / p2N) := by
    have h1 := (div_le_div_iff₀ hH heC).mp hexp
    linarith [show Real.sqrt (eA * eT / p2N) * p2s * H = H * p2s * Real.sqrt (eA * eT / p2N) by ring]
  have hstep2 : 9 * M * eC * Real.sqrt (rI * rT) * Real.sqrt (p2N / (eA * eT)) ≤ H * p2s := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 (Real.sqrt_nonneg (p2N / (eA * eT)))
    calc 9 * M * eC * Real.sqrt (rI * rT) * Real.sqrt (p2N / (eA * eT))
        = 9 * M * Real.sqrt (rI * rT) * eC * Real.sqrt (p2N / (eA * eT)) := by ring
      _ ≤ H * p2s * Real.sqrt (eA * eT / p2N) * Real.sqrt (p2N / (eA * eT)) := hmul
      _ = H * p2s * (Real.sqrt (eA * eT / p2N) * Real.sqrt (p2N / (eA * eT))) := by ring
      _ = H * p2s := by rw [hrt_inv, mul_one]
  calc K / p2d * Real.sqrt (p2N / (cNi * cNt))
      ≤ (M * eC / p2d) * (3 * Real.sqrt (rI * rT) * Real.sqrt (p2N / (eA * eT))) :=
        mul_le_mul (div_le_div_of_nonneg_right hK_le (le_of_lt hp2d)) hrt (Real.sqrt_nonneg _) (by positivity)
    _ = (9 * M * eC * Real.sqrt (rI * rT) * Real.sqrt (p2N / (eA * eT))) / (3 * p2d) := by ring
    _ ≤ (H * p2s) / (3 * p2d) := div_le_div_of_nonneg_right hstep2 (by positivity)
    _ = (1 / 3 : ℝ) * H * (p2s / p2d) := by ring

-- Modular helper lemmas for Mode 2 error bounds (avoids heartbeat bloat in main_mode2_entropy)
lemma mode2_errA_aux {k l i tCut : ℕ} {α pc H : ℝ}
    (hl : 3 ≤ l) (hlk : l < k) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ k * l)
    (hα_eq : α = (i : ℝ) / ((k * l : ℕ) : ℝ))
    (hpc0 : 0 ≤ pc) (hpc2 : pc ≤ 1 / 2) (htCut_gt : ((k * l : ℕ) : ℝ) * pc < (tCut : ℝ))
    (hH_pos : 0 < H) (hr0_half : tCut / l + 1 ≤ k / 2)
    (hD_AQ : Real.log (9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * ((k * l : ℕ) : ℝ) / 2)) / H) ≤
      ((k * l : ℕ) : ℝ) / 2 * (binEnt α + binEnt pc - Real.log 2) - (k : ℝ) * binEnt pc +
        ((k - l : ℕ) : ℝ) * Real.log 2) :
    Real.sqrt k * (k.choose (tCut / l + 1) : ℝ) / (2 : ℝ) ^ k *
      Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose i : ℝ) * ((k * l).choose ((tCut / l + 1) * l) : ℝ))) ≤
      (1 / 3 : ℝ) * H * ((2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k) := by
  set N := k * l
  set r0 := tCut / l + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  have h2r0l : 2 * (r0 * l) ≤ N := by
    have h1 : 2 * r0 ≤ k := by omega
    dsimp [N]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right l h1
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ N)
  have hNr0_pos : (0 : ℝ) < (N.choose (r0 * l) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r0 * l ≤ N)
  set pA : ℝ := (r0 : ℝ) / (k : ℝ)
  have hpA_div : ((r0 * l : ℕ) : ℝ) / (N : ℝ) = pA := by
    rw [Nat.cast_mul, hNcast]; dsimp only [pA]; field_simp
  have hpA_ge_pc : pc ≤ pA := by
    have hgt : tCut < r0 * l := by
      dsimp only [r0]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by omega)
    have hgtR : (tCut : ℝ) < ((r0 * l : ℕ) : ℝ) := by exact_mod_cast hgt
    have h1 : pc < ((r0 * l : ℕ) : ℝ) / (N : ℝ) :=
      (lt_div_iff₀ hNpos).mpr (by linarith [htCut_gt, hgtR])
    rw [hpA_div] at h1; exact le_of_lt h1
  have hpA_le_half : pA ≤ 1 / 2 := by
    dsimp only [pA]; rw [div_le_div_iff₀ hk_pos (by norm_num)]
    have : (2 * r0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * r0 ≤ k)
    linarith
  have hCi : Real.exp ((N : ℝ) * binEnt α) / (3 * Real.sqrt (i : ℝ)) ≤ (N.choose i : ℝ) := by
    rw [hα_eq]; exact choose_ge_exp_binEnt hi1 hi2
  have hCt : Real.exp ((N : ℝ) * binEnt pA) / (3 * Real.sqrt ((N : ℝ) / 2)) ≤ (N.choose (r0 * l) : ℝ) := by
    have hr0l_pos : 1 ≤ r0 * l := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have h1 := choose_ge_exp_binEnt (n := N) (r := r0 * l) hr0l_pos h2r0l
    rw [hpA_div] at h1
    have hrt : Real.sqrt ((r0 * l : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / 2) := by
      apply Real.sqrt_le_sqrt
      have h2 : (2 : ℝ) * ((r0 * l : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2r0l
      linarith
    exact le_trans (div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity)
      (mul_le_mul_of_nonneg_left hrt (by norm_num))) h1
  have hK_le : Real.sqrt k * (k.choose r0 : ℝ) ≤ ((k : ℝ) + 1) * Real.exp ((k : ℝ) * binEnt pA) := by
    have hrtk : Real.sqrt k ≤ (k : ℝ) + 1 := by
      have h1 : Real.sqrt k ≤ (k : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg k)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have h2 := mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg k)
        linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
      linarith
    exact mul_le_mul hrtk (choose_le_exp_binEnt k r0 (by omega)) (Nat.cast_nonneg _) (by positivity)
  have hrt_eq : Real.sqrt (Real.sqrt (i : ℝ) * Real.sqrt ((N : ℝ) / 2)) =
      Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg i), mul_div_assoc]
  have hN2_sub_k : 0 ≤ (N : ℝ) / 2 - (k : ℝ) := by
    rw [hNcast]; have hlR : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hk_pos) (by linarith : (0 : ℝ) ≤ (l : ℝ) / 2 - 1)
    linarith [show (k : ℝ) * (l : ℝ) / 2 - (k : ℝ) = ((l : ℝ) / 2 - 1) * (k : ℝ) by ring]
  refine mode2_err_bound (K := Real.sqrt k * (k.choose r0 : ℝ)) (M := (k : ℝ) + 1)
    (eC := Real.exp ((k : ℝ) * binEnt pA)) (cNi := N.choose i) (cNt := N.choose (r0 * l))
    (p2N := (2 : ℝ) ^ N) (p2d := (2 : ℝ) ^ k) (p2s := (2 : ℝ) ^ (k - l))
    (eA := Real.exp ((N : ℝ) * binEnt α)) (eT := Real.exp ((N : ℝ) * binEnt pA))
    (rI := Real.sqrt (i : ℝ)) (rT := Real.sqrt ((N : ℝ) / 2)) (H := H)
    (by positivity) (by positivity) (Real.exp_pos _) hNi_pos hNr0_pos
    (by positivity) (by positivity) (by positivity) (Real.exp_pos _) (Real.exp_pos _)
    (by positivity) (by positivity) hH_pos hK_le hCi hCt ?_
  rw [hrt_eq, Real.log_exp, Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow]
  have hmono := binEnt_monoOn ⟨hpc0, hpc2⟩ ⟨le_trans hpc0 hpA_ge_pc, hpA_le_half⟩ hpA_ge_pc
  have hstep := mul_le_mul_of_nonneg_left hmono hN2_sub_k
  linarith

lemma mode2_errB_aux {k l i tCut : ℕ} {α pc H : ℝ}
    (hl : 3 ≤ l) (hlk : l < k) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ k * l)
    (hα_eq : α = (i : ℝ) / ((k * l : ℕ) : ℝ))
    (hpc0 : 0 ≤ pc) (htCut_gt : ((k * l : ℕ) : ℝ) * pc < (tCut : ℝ))
    (hH_pos : 0 < H) (hs0_half : tCut / k + 1 ≤ l / 2)
    (hD_B2 : Real.log (9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * ((k * l : ℕ) : ℝ) / 2)) / H) ≤
      ((k * l : ℕ) : ℝ) / 2 * (binEnt α + binEnt (max pc (1 / (l : ℝ))) - Real.log 2) -
        (l : ℝ) * binEnt (max pc (1 / (l : ℝ)))) :
    Real.sqrt l * (l.choose (tCut / k + 1) : ℝ) / (2 : ℝ) ^ l *
      Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose i : ℝ) * ((k * l).choose ((tCut / k + 1) * k) : ℝ))) ≤
      (1 / 3 : ℝ) * H * ((2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k) := by
  set N := k * l
  set s0 := tCut / k + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  have h2s0k : 2 * (s0 * k) ≤ N := by
    have h1 : 2 * s0 ≤ l := by omega
    dsimp [N]; rw [Nat.mul_comm k l, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right k h1
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ N)
  have hNs0_pos : (0 : ℝ) < (N.choose (s0 * k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s0 * k ≤ N)
  set pB_act : ℝ := (s0 : ℝ) / (l : ℝ)
  have hpB_div : ((s0 * k : ℕ) : ℝ) / (N : ℝ) = pB_act := by
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    rw [Nat.cast_mul, hNcast]; dsimp only [pB_act]; field_simp
  have hpB_ge_pc : pc ≤ pB_act := by
    have hgt : tCut < s0 * k := by
      dsimp only [s0]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by omega)
    have hgtR : (tCut : ℝ) < ((s0 * k : ℕ) : ℝ) := by exact_mod_cast hgt
    have h1 : pc < ((s0 * k : ℕ) : ℝ) / (N : ℝ) :=
      (lt_div_iff₀ hNpos).mpr (by linarith [htCut_gt, hgtR])
    rw [hpB_div] at h1; exact le_of_lt h1
  have hpB_ge_invl : 1 / (l : ℝ) ≤ pB_act := by
    dsimp only [pB_act]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (Nat.cast_nonneg l)
  have hpB_ge_max : max pc (1 / (l : ℝ)) ≤ pB_act := max_le hpB_ge_pc hpB_ge_invl
  have hpB_le_half : pB_act ≤ 1 / 2 := by
    dsimp only [pB_act]; rw [div_le_div_iff₀ hl_pos (by norm_num)]
    have : (2 * s0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 2 * s0 ≤ l)
    linarith
  have hCi : Real.exp ((N : ℝ) * binEnt α) / (3 * Real.sqrt (i : ℝ)) ≤ (N.choose i : ℝ) := by
    rw [hα_eq]; exact choose_ge_exp_binEnt hi1 hi2
  have hCt : Real.exp ((N : ℝ) * binEnt pB_act) / (3 * Real.sqrt ((N : ℝ) / 2)) ≤ (N.choose (s0 * k) : ℝ) := by
    have hs0k_pos : 1 ≤ s0 * k := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have h1 := choose_ge_exp_binEnt (n := N) (r := s0 * k) hs0k_pos h2s0k
    rw [hpB_div] at h1
    have hrt : Real.sqrt ((s0 * k : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / 2) := by
      apply Real.sqrt_le_sqrt
      have h2 : (2 : ℝ) * ((s0 * k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2s0k
      linarith
    exact le_trans (div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity)
      (mul_le_mul_of_nonneg_left hrt (by norm_num))) h1
  have hK_le : Real.sqrt l * (l.choose s0 : ℝ) ≤ Real.sqrt l * Real.exp ((l : ℝ) * binEnt pB_act) :=
    mul_le_mul_of_nonneg_left (choose_le_exp_binEnt l s0 (by omega)) (Real.sqrt_nonneg _)
  have hgap_eq : (2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ l := by
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlk)]
    rw [hsplit]; field_simp
  rw [hgap_eq]
  have hrt_eq : Real.sqrt (Real.sqrt (i : ℝ) * Real.sqrt ((N : ℝ) / 2)) =
      Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg i), mul_div_assoc]
  have hN2_sub_l : 0 ≤ (N : ℝ) / 2 - (l : ℝ) := by
    rw [hNcast]; have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hl_pos) (by linarith : (0 : ℝ) ≤ (k : ℝ) / 2 - 1)
    linarith [show (k : ℝ) * (l : ℝ) / 2 - (l : ℝ) = ((k : ℝ) / 2 - 1) * (l : ℝ) by ring]
  refine mode2_err_bound (K := Real.sqrt l * (l.choose s0 : ℝ)) (M := Real.sqrt l)
    (eC := Real.exp ((l : ℝ) * binEnt pB_act)) (cNi := N.choose i) (cNt := N.choose (s0 * k))
    (p2N := (2 : ℝ) ^ N) (p2d := (2 : ℝ) ^ l) (p2s := 1)
    (eA := Real.exp ((N : ℝ) * binEnt α)) (eT := Real.exp ((N : ℝ) * binEnt pB_act))
    (rI := Real.sqrt (i : ℝ)) (rT := Real.sqrt ((N : ℝ) / 2)) (H := H)
    (by positivity) (by positivity) (Real.exp_pos _) hNi_pos hNs0_pos
    (by positivity) (by positivity) one_pos (Real.exp_pos _) (Real.exp_pos _)
    (by positivity) (by positivity) hH_pos hK_le hCi hCt ?_
  rw [hrt_eq, Real.log_exp, Real.log_exp, Real.log_exp, Real.log_pow, Real.log_one]
  have hmax0 : 0 ≤ max pc (1 / (l : ℝ)) := le_trans hpc0 (le_max_left _ _)
  have hmax2 : max pc (1 / (l : ℝ)) ≤ 1 / 2 := le_trans hpB_ge_max hpB_le_half
  have hmono := binEnt_monoOn ⟨hmax0, hmax2⟩ ⟨le_trans hmax0 hpB_ge_max, hpB_le_half⟩ hpB_ge_max
  have hstep := mul_le_mul_of_nonneg_left hmono hN2_sub_l
  linarith

lemma mode2_errQ_aux {k l i tCut : ℕ} {α pc H : ℝ}
    (hl : 3 ≤ l) (hlk : l < k) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ k * l)
    (hα_eq : α = (i : ℝ) / ((k * l : ℕ) : ℝ))
    (hpc0 : 0 ≤ pc) (hpc2 : pc ≤ 1 / 2)
    (htCut_ge : l ≤ tCut) (htCut_lt : tCut < (k * l) / 2)
    (htCut_gt : ((k * l : ℕ) : ℝ) * pc < (tCut : ℝ))
    (hH_pos : 0 < H)
    (hD_AQ : Real.log (9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * ((k * l : ℕ) : ℝ) / 2)) / H) ≤
      ((k * l : ℕ) : ℝ) / 2 * (binEnt α + binEnt pc - Real.log 2) - (k : ℝ) * binEnt pc +
        ((k - l : ℕ) : ℝ) * Real.log 2) :
    max (0 : ℝ)
      ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
       (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l) *
      Real.sqrt ((2 : ℝ) ^ (k * l) / (((k * l).choose i : ℝ) * ((k * l).choose tCut : ℝ))) ≤
      (1 / 3 : ℝ) * H * ((2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k) := by
  set N := k * l
  set r_last := tCut / l
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  have hNi_pos : (0 : ℝ) < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ N)
  have hNt_pos : (0 : ℝ) < (N.choose tCut : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : tCut ≤ N)
  have h2rlast_lt : 2 * r_last < k := by
    have h1 : r_last * l ≤ tCut := Nat.div_mul_le_self tCut l
    have h2 : 2 * tCut < k * l := by dsimp [N] at htCut_lt; omega
    have h3 : (2 * r_last) * l < k * l := by rw [Nat.mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_right h3
  have hrlast_half : r_last ≤ k / 2 := by omega
  have h2r_le : 2 * (r_last + 1) ≤ k + 1 := by omega
  set pCut : ℝ := (tCut : ℝ) / (N : ℝ)
  have hpCut_ge_pc : pc ≤ pCut :=
    le_of_lt ((lt_div_iff₀ hNpos).mpr (by linarith [htCut_gt]))
  have hpCut_le_half : pCut ≤ 1 / 2 := by
    dsimp only [pCut]; rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (2 * tCut : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * tCut ≤ N)
    linarith
  have hsum_le : 2 * ∑ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * binEnt pCut) := by
    have hterm : ∀ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ) ≤ (k.choose r_last : ℝ) := fun r hr => by
      exact_mod_cast choose_mono_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hrlast_half
    have hsum1 : ∑ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ) ≤
        ((r_last + 1 : ℕ) : ℝ) * (k.choose r_last : ℝ) := by
      calc ∑ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ)
          ≤ ∑ _r ∈ Finset.range (r_last + 1), (k.choose r_last : ℝ) := Finset.sum_le_sum hterm
        _ = ((r_last + 1 : ℕ) : ℝ) * (k.choose r_last : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2rR : (2 : ℝ) * ((r_last + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast h2r_le
    have hch := choose_le_exp_binEnt k r_last (by omega)
    have hrl_le_pCut : (r_last : ℝ) / (k : ℝ) ≤ pCut := by
      dsimp only [pCut]
      have h1 : (r_last : ℝ) * (l : ℝ) ≤ (tCut : ℝ) := by exact_mod_cast Nat.div_mul_le_self tCut l
      rw [hNcast, div_le_div_iff₀ hk_pos (mul_pos hk_pos hl_pos)]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
      linarith [show (r_last : ℝ) * ((k : ℝ) * (l : ℝ)) = (k : ℝ) * ((r_last : ℝ) * (l : ℝ)) by ring,
        show (tCut : ℝ) * (k : ℝ) = (k : ℝ) * (tCut : ℝ) by ring]
    have hmono := binEnt_monoOn ⟨by positivity, le_trans hrl_le_pCut hpCut_le_half⟩
      ⟨le_trans hpc0 hpCut_ge_pc, hpCut_le_half⟩ hrl_le_pCut
    have hexp_le : Real.exp ((k : ℝ) * binEnt ((r_last : ℝ) / (k : ℝ))) ≤
        Real.exp ((k : ℝ) * binEnt pCut) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg k))
    calc 2 * ∑ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ)
        ≤ 2 * (((r_last + 1 : ℕ) : ℝ) * (k.choose r_last : ℝ)) := by linarith
      _ = (2 * ((r_last + 1 : ℕ) : ℝ)) * (k.choose r_last : ℝ) := by ring
      _ ≤ ((k : ℝ) + 1) * Real.exp ((k : ℝ) * binEnt pCut) :=
          mul_le_mul h2rR (le_trans hch hexp_le) (Nat.cast_nonneg _) (by positivity)
  have hmax_le : max (0 : ℝ)
      ((2 * ∑ r ∈ Finset.range (tCut / l + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k -
       (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l) ≤
      (2 * ∑ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k := by
    have hA0 : 0 ≤ (2 * ∑ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ)) / (2 : ℝ) ^ k :=
      div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
    have hB0 : 0 ≤ (2 * ∑ s ∈ Finset.range (tCut / k + 1), (l.choose s : ℝ)) / (2 : ℝ) ^ l :=
      div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
    exact max_le hA0 (by linarith)
  have hCi : Real.exp ((N : ℝ) * binEnt α) / (3 * Real.sqrt (i : ℝ)) ≤ (N.choose i : ℝ) := by
    rw [hα_eq]; exact choose_ge_exp_binEnt hi1 hi2
  have hCt : Real.exp ((N : ℝ) * binEnt pCut) / (3 * Real.sqrt ((N : ℝ) / 2)) ≤ (N.choose tCut : ℝ) := by
    have h1 := choose_ge_exp_binEnt (n := N) (r := tCut) (by omega) (by omega)
    have hrt : Real.sqrt (tCut : ℝ) ≤ Real.sqrt ((N : ℝ) / 2) := by
      apply Real.sqrt_le_sqrt
      have h2 : (2 : ℝ) * (tCut : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * tCut ≤ N)
      linarith
    have htCut_pos : (0 : ℝ) < (tCut : ℝ) := by exact_mod_cast (by omega : 0 < tCut)
    exact le_trans (div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity)
      (mul_le_mul_of_nonneg_left hrt (by norm_num))) h1
  have hrt_eq : Real.sqrt (Real.sqrt (i : ℝ) * Real.sqrt ((N : ℝ) / 2)) =
      Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg i), mul_div_assoc]
  have hN2_sub_k : 0 ≤ (N : ℝ) / 2 - (k : ℝ) := by
    rw [hNcast]; have hlR : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hk_pos) (by linarith : (0 : ℝ) ≤ (l : ℝ) / 2 - 1)
    linarith [show (k : ℝ) * (l : ℝ) / 2 - (k : ℝ) = ((l : ℝ) / 2 - 1) * (k : ℝ) by ring]
  have hbound := mode2_err_bound
    (K := 2 * ∑ r ∈ Finset.range (r_last + 1), (k.choose r : ℝ)) (M := (k : ℝ) + 1)
    (eC := Real.exp ((k : ℝ) * binEnt pCut)) (cNi := N.choose i) (cNt := N.choose tCut)
    (p2N := (2 : ℝ) ^ N) (p2d := (2 : ℝ) ^ k) (p2s := (2 : ℝ) ^ (k - l))
    (eA := Real.exp ((N : ℝ) * binEnt α)) (eT := Real.exp ((N : ℝ) * binEnt pCut))
    (rI := Real.sqrt (i : ℝ)) (rT := Real.sqrt ((N : ℝ) / 2)) (H := H)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    (by positivity) (Real.exp_pos _) hNi_pos hNt_pos
    (by positivity) (by positivity) (by positivity) (Real.exp_pos _) (Real.exp_pos _)
    (by positivity) (by positivity) hH_pos hsum_le hCi hCt (by
      rw [hrt_eq, Real.log_exp, Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow]
      have hmono := binEnt_monoOn ⟨hpc0, hpc2⟩ ⟨le_trans hpc0 hpCut_ge_pc, hpCut_le_half⟩ hpCut_ge_pc
      have hstep := mul_le_mul_of_nonneg_left hmono hN2_sub_k
      linarith)
  exact le_trans (mul_le_mul_of_nonneg_right hmax_le (Real.sqrt_nonneg _)) hbound

-- Unified Mode 2 entropy theorem: dispatches to main_mode2_half or main_mode2_real via E2 + monotonicity
lemma main_mode2_entropy {k l m : ℕ} (hl : 3 ≤ l) (hlk : l < k)
    (hm1 : 1 ≤ m) (h4m : 4 * m < k * l)
    (hpc_ge : 1 / (k : ℝ) ≤ 1 / 2 - Real.sqrt (((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) *
      (1 - ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ))))
    (H : ℝ) (hH_pos : 0 < H)
    (hH_le : H ≤ max (4 * ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1))
        (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1) *
          ((min l ((k * l) / (8 * m)) : ℕ) : ℝ) *
          (((min l ((k * l) / (8 * m)) : ℕ) : ℝ) + 1)) /
        (((k * l : ℕ) : ℝ) * (((k * l : ℕ) : ℝ) - 1)))
    (hD_AQ :
      let N := k * l
      let α : ℝ := ((2 * m : ℕ) : ℝ) / (N : ℝ)
      let pc : ℝ := 1 / 2 - Real.sqrt (α * (1 - α))
      Real.log (9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt (((2 * m : ℕ) : ℝ) * (N : ℝ) / 2)) / H) ≤
        (N : ℝ) / 2 * (binEnt α + binEnt pc - Real.log 2) - (k : ℝ) * binEnt pc +
          ((k - l : ℕ) : ℝ) * Real.log 2)
    (hD_B2 :
      let N := k * l
      let α : ℝ := ((2 * m : ℕ) : ℝ) / (N : ℝ)
      let pc : ℝ := 1 / 2 - Real.sqrt (α * (1 - α))
      let pB : ℝ := max pc (1 / (l : ℝ))
      Real.log (9 * Real.sqrt l * Real.sqrt (Real.sqrt (((2 * m : ℕ) : ℝ) * (N : ℝ) / 2)) / H) ≤
        (N : ℝ) / 2 * (binEnt α + binEnt pB - Real.log 2) - (l : ℝ) * binEnt pB) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  set N := k * l
  set i := 2 * m
  have hi_le : 2 * i ≤ N := by omega
  have hi_pos : 1 ≤ i := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  set α : ℝ := (i : ℝ) / (N : ℝ)
  have hα0 : 0 < α := div_pos (by positivity) hNpos
  have hα2 : α ≤ 1 / 2 := by
    dsimp only [α]; rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (2 * i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi_le
    linarith
  set pc : ℝ := 1 / 2 - Real.sqrt (α * (1 - α))
  obtain ⟨hpc0, hpc2, _⟩ := dual_symm (le_of_lt hα0) hα2
  change 0 ≤ pc at hpc0
  change pc ≤ 1 / 2 at hpc2
  set T : ℕ := Nat.floor ((N : ℝ) * pc)
  have hT_le : (T : ℝ) ≤ (N : ℝ) * pc := Nat.floor_le (mul_nonneg (le_of_lt hNpos) hpc0)
  have hT_gt : (N : ℝ) * pc < ((T + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one ((N : ℝ) * pc)
  have h2T : 2 * T ≤ N := by
    have hR : (2 * T : ℝ) ≤ (N : ℝ) := by
      have h1 : 2 * (T : ℝ) ≤ 2 * ((N : ℝ) * pc) := by linarith
      have h2 := mul_le_mul_of_nonneg_left hpc2 (le_of_lt hNpos)
      linarith
    exact_mod_cast hR
  have hdisc : 4 * (i : ℝ) * ((N - i : ℕ) : ℝ) ≤ ((N - 2 * T : ℕ) : ℝ) ^ 2 := by
    have hsubT : ((N - 2 * T : ℕ) : ℝ) = (N : ℝ) - 2 * (T : ℝ) := by
      rw [Nat.cast_sub h2T]; push_cast; ring
    have hsubi : ((N - i : ℕ) : ℝ) = (N : ℝ) * (1 - α) := by
      rw [Nat.cast_sub (by omega : i ≤ N)]; dsimp only [α]; field_simp
    have hge : 2 * (N : ℝ) * Real.sqrt (α * (1 - α)) ≤ (N : ℝ) - 2 * (T : ℝ) := by
      have h1 : (N : ℝ) - 2 * ((N : ℝ) * pc) = 2 * (N : ℝ) * Real.sqrt (α * (1 - α)) := by
        dsimp only [pc]; ring
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    rw [hsubT, hsubi]
    have hlhs : (2 * (N : ℝ) * Real.sqrt (α * (1 - α))) ^ 2 = 4 * (i : ℝ) * ((N : ℝ) * (1 - α)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hα0) (by linarith))]
      dsimp only [α]; field_simp; ring
    linarith
  by_cases hhalf : N / 2 ≤ T + 1
  · exact main_mode2_half (by omega) hlk hm1 h4m h2T hdisc hhalf
  · have htCut_lt : T + 1 < N / 2 := Nat.lt_of_not_ge hhalf
    set tCut := T + 1
    have htCut_gt_l : l < tCut := by
      have hlR : (l : ℝ) ≤ (N : ℝ) * pc := by
        rw [hNcast]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmul := mul_le_mul_of_nonneg_left hpc_ge (by positivity : 0 ≤ (k : ℝ) * (l : ℝ))
        have hc : (k : ℝ) * (l : ℝ) * (1 / (k : ℝ)) = (l : ℝ) := by field_simp
        linarith
      exact_mod_cast lt_of_le_of_lt hlR hT_gt
    have htCut_ge : l ≤ tCut := le_of_lt htCut_gt_l
    have hmin_eq : min l (min (tCut - 1) (N / (8 * m))) = min l (N / (8 * m)) := by omega
    rw [← hmin_eq] at hH_le
    set gap : ℝ := (2 : ℝ) ^ (k - l) / (2 : ℝ) ^ k
    have hgap_nonneg : 0 ≤ gap := by dsimp only [gap]; positivity
    have herrA := fun hr0 => mode2_errA_aux hl hlk hi_pos hi_le rfl hpc0 hpc2 hT_gt hH_pos hr0 hD_AQ
    have herrB := fun hs0 => mode2_errB_aux hl hlk hi_pos hi_le rfl hpc0 hT_gt hH_pos hs0 hD_B2
    have herrQ := mode2_errQ_aux hl hlk hi_pos hi_le rfl hpc0 hpc2 htCut_ge htCut_lt hT_gt hH_pos hD_AQ
    refine main_mode2_real (by omega) hlk hm1 h4m h2T hdisc htCut_ge le_rfl htCut_lt
      H ((1 / 3 : ℝ) * H * gap) ((1 / 3 : ℝ) * H * gap) ((1 / 3 : ℝ) * H * gap)
      hH_le ⟨herrA, by positivity⟩ ⟨herrB, by positivity⟩ herrQ ?_
    have hmul := mul_le_mul_of_nonneg_left (two_pow_gap_ge hlk) (le_of_lt hH_pos)
    linarith

-- Clean standalone algebraic lemmas for Branch 2a
lemma branch2a_AQ_at_invk {k l : ℝ}
    (hreg : (l = 3 ∧ 34 ≤ k) ∨ (4 ≤ l ∧ l ≤ 7 ∧ 28 ≤ k) ∨
      (8 ≤ l ∧ l ≤ 11 ∧ 22 ≤ k) ∨ (12 ≤ l ∧ 18 ≤ k ∧ l + 1 ≤ k)) :
    0 ≤ (l / 2 - 1) * Real.log k - (l / 2 + 1) + (k - l) * Real.log 2 -
      (4.51 + 1.5 * Real.log k + 0.5 * Real.log l) := by
  have hlog18_lo : (2.889 : ℝ) < Real.log 18 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo_t]
  have hlog18_hi : Real.log 18 < (2.892 : ℝ) := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog12_hi : Real.log 12 < (2.486 : ℝ) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog8_hi : Real.log 8 < (2.08 : ℝ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog4_hi : Real.log 4 < (1.387 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog22_lo : (3.09 : ℝ) < Real.log 22 := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lo, log_eleven_lo]
  have hlog22_hi : Real.log 22 < (3.093 : ℝ) := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_eleven_hi]
  have hlog28_lo : (3.33 : ℝ) < Real.log 28 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_seven_lo]
  have hlog28_hi : Real.log 28 < (3.336 : ℝ) := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_seven_hi]
  have hlog34_hi : Real.log 34 < (3.53 : ℝ) := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_seventeen_hi]
  have hk_mono : ∀ k0 l0 : ℝ, 18 ≤ k0 → k0 ≤ k → 3 ≤ l0 →
      (l0 / 2 - 2.5) * Real.log k0 + k0 * Real.log 2 ≤ (l0 / 2 - 2.5) * Real.log k + k * Real.log 2 := by
    intro k0 l0 hk0 hle hl0
    have hm := mono_of_xlog (a := k0) (b := k) (A := 0) (B := Real.log 2) (C := l0 / 2 - 2.5) (D := 0)
      (by linarith) hle (fun y hy => by
        have hy18 : 18 ≤ y := by linarith [hy.1]
        have hdiv : -1 / y ≥ -1 / 18 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 18) hy18
          have h1 : -1 / y = -(1 / y) := by ring
          linarith
        have hcoef : -1 / y ≤ (l0 / 2 - 2.5) / y :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        linarith [log_two_lo])
    linarith
  have hl_mono : ∀ k0 l0 : ℝ, 18 ≤ k0 → 3 ≤ l0 → l0 ≤ l →
      (0.5 * Real.log k0 - Real.log 2 - 0.5) * l0 - 0.5 * Real.log l0 ≤
        (0.5 * Real.log k0 - Real.log 2 - 0.5) * l - 0.5 * Real.log l := by
    intro k0 l0 hk0 hl0 hle
    have hlk0 : (2.889 : ℝ) < Real.log k0 :=
      lt_of_lt_of_le hlog18_lo (Real.log_le_log (by norm_num) hk0)
    have hm := mono_of_xlog (a := l0) (b := l) (A := 0) (B := 0.5 * Real.log k0 - Real.log 2 - 0.5)
      (C := -0.5) (D := 0) (by linarith) hle (fun y hy => by
        have hy3 : 3 ≤ y := by linarith [hy.1]
        have hdiv : 0.5 / y ≤ 0.5 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy3
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith [log_two_hi])
    linarith
  rcases hreg with ⟨rfl, hk⟩ | ⟨hl4, _, hk⟩ | ⟨hl8, _, hk⟩ | ⟨hl12, hk18, hlk⟩
  · have hm := hk_mono 34 3 (by norm_num) hk le_rfl
    linarith [log_two_lo, log_two_hi, log_three_hi_t, hlog34_hi]
  · have hm1 := hk_mono 28 l (by norm_num) hk (by linarith)
    have hm2 := hl_mono 28 4 (by norm_num) (by norm_num) hl4
    linarith [log_two_lo, log_two_hi, hlog28_lo, hlog28_hi, hlog4_hi]
  · have hm1 := hk_mono 22 l (by norm_num) hk (by linarith)
    have hm2 := hl_mono 22 8 (by norm_num) (by norm_num) hl8
    linarith [log_two_lo, log_two_hi, hlog22_lo, hlog22_hi, hlog8_hi]
  · have hm1 := hk_mono 18 l le_rfl hk18 (by linarith)
    have hm2 := hl_mono 18 12 le_rfl (by norm_num) hl12
    linarith [log_two_lo, log_two_hi, hlog18_lo, hlog18_hi, hlog12_hi]

lemma branch2a_AQ_at_1465 {k l : ℝ}
    (hreg : (l = 3 ∧ 34 ≤ k) ∨ (4 ≤ l ∧ l ≤ 7 ∧ 28 ≤ k) ∨
      (8 ≤ l ∧ l ≤ 11 ∧ 22 ≤ k) ∨ (12 ≤ l ∧ 18 ≤ k ∧ l + 1 ≤ k)) :
    0 ≤ k * (l / 2 - 1) * 0.1465 * Real.log (1 / (0.1465 : ℝ)) -
      k * (l / 2 + 1) * 0.1465 + (k - l) * Real.log 2 -
      (4.51 + 1.5 * Real.log k + 0.5 * Real.log l) := by
  have hk18 : 18 ≤ k := by rcases hreg with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> linarith
  have hl3 : 3 ≤ l := by rcases hreg with ⟨rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> linarith
  have hlog18_hi : Real.log 18 < (2.892 : ℝ) := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog12_hi : Real.log 12 < (2.486 : ℝ) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog8_hi : Real.log 8 < (2.08 : ℝ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog4_hi : Real.log 4 < (1.387 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog22_hi : Real.log 22 < (3.093 : ℝ) := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_eleven_hi]
  have hlog28_hi : Real.log 28 < (3.336 : ℝ) := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_seven_hi]
  have hlog34_hi : Real.log 34 < (3.53 : ℝ) := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_seventeen_hi]
  -- Bound linear coefficient using log(1/0.1465) > 1.9195 and log 2 > 0.6931:
  have hcoef_lb : k * (0.06735 * l + 0.2654) - 0.6932 * l ≤
      k * (l / 2 - 1) * 0.1465 * Real.log (1 / (0.1465 : ℝ)) -
        k * (l / 2 + 1) * 0.1465 + (k - l) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt log_inv_1465_lo)
      (by nlinarith : 0 ≤ k * (l / 2 - 1) * 0.1465)
    have h2 : k * 0.6931 ≤ k * Real.log 2 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lo) (by linarith)
    have h3 : l * Real.log 2 ≤ l * 0.6932 := mul_le_mul_of_nonneg_left (le_of_lt log_two_hi) (by linarith)
    nlinarith
  have hk_mono : ∀ k0 : ℝ, 18 ≤ k0 → k0 ≤ k →
      k0 * (0.06735 * l + 0.2654) - 1.5 * Real.log k0 ≤
        k * (0.06735 * l + 0.2654) - 1.5 * Real.log k := by
    intro k0 hk0 hle
    have hm := mono_of_xlog (a := k0) (b := k) (A := 0) (B := 0.06735 * l + 0.2654) (C := -1.5) (D := 0)
      (by linarith) hle (fun y hy => by
        have hy18 : 18 ≤ y := by linarith [hy.1]
        have hdiv : 1.5 / y ≤ 1.5 / 18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy18
        have hneg : -1.5 / y = -(1.5 / y) := by ring
        linarith)
    linarith
  have hl_mono : ∀ k0 l0 : ℝ, 18 ≤ k0 → 3 ≤ l0 → l0 ≤ l →
      (0.06735 * k0 - 0.6932) * l0 - 0.5 * Real.log l0 ≤
        (0.06735 * k0 - 0.6932) * l - 0.5 * Real.log l := by
    intro k0 l0 hk0 hl0 hle
    have hm := mono_of_xlog (a := l0) (b := l) (A := 0) (B := 0.06735 * k0 - 0.6932) (C := -0.5) (D := 0)
      (by linarith) hle (fun y hy => by
        have hy3 : 3 ≤ y := by linarith [hy.1]
        have hdiv : 0.5 / y ≤ 0.5 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy3
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith)
    linarith
  rcases hreg with ⟨rfl, hk⟩ | ⟨hl4, _, hk⟩ | ⟨hl8, _, hk⟩ | ⟨hl12, hk18', _⟩
  · have hm := hk_mono 34 (by norm_num) hk
    linarith [log_three_hi_t, hlog34_hi]
  · have hm1 := hk_mono 28 (by norm_num) hk
    have hm2 := hl_mono 28 4 (by norm_num) (by norm_num) hl4
    linarith [hlog28_hi, hlog4_hi]
  · have hm1 := hk_mono 22 (by norm_num) hk
    have hm2 := hl_mono 22 8 (by norm_num) (by norm_num) hl8
    linarith [hlog22_hi, hlog8_hi]
  · have hm1 := hk_mono 18 le_rfl hk18'
    have hm2 := hl_mono 18 12 le_rfl (by norm_num) hl12
    linarith [hlog18_hi, hlog12_hi]

lemma branch2a_B2_small_l {k l : ℝ}
    (hreg : (l = 3 ∧ 34 ≤ k) ∨ (4 ≤ l ∧ l ≤ 6 ∧ 28 ≤ k)) :
    4.45 + 0.5 * Real.log k + Real.log l ≤
      (k * l / 2) * (0.415 + binEnt (1 / l) - Real.log 2) - l * binEnt (1 / l) := by
  have hlog4_lo : (1.386 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lo]
  have hlog6_lo : (1.791 : ℝ) < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lo, log_three_lo_t]
  have hlog28_hi : Real.log 28 < (3.336 : ℝ) := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_seven_hi]
  have hlog34_hi : Real.log 34 < (3.53 : ℝ) := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_seventeen_hi]
  rcases hreg with ⟨rfl, hk⟩ | ⟨hl4, hl6, hk⟩
  · have hbi : (1 / (3 : ℝ)) * (Real.log 3 + 0.796) ≤ binEnt (1 / (3 : ℝ)) :=
      binEnt_inv_ge (x := 3) (c := 0.796) (by norm_num) (by norm_num)
    have hcoeff : 0 ≤ (k / 2 - 1) * 3 := by linarith
    have hstep1 : (k / 2 - 1) * (Real.log 3 + 0.796) ≤ (k / 2 - 1) * (3 * binEnt (1 / 3)) := by
      have h1 := mul_le_mul_of_nonneg_left hbi (by linarith : 0 ≤ (k / 2 - 1) * 3)
      linarith [show (k / 2 - 1) * 3 * (1 / 3 * (Real.log 3 + 0.796)) = (k / 2 - 1) * (Real.log 3 + 0.796) by ring,
        show (k / 2 - 1) * 3 * binEnt (1 / 3) = (k / 2 - 1) * (3 * binEnt (1 / 3)) by ring]
    have hstep2 : (k * 3 / 2) * (0.415 - 0.6932) ≤ (k * 3 / 2) * (0.415 - Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_hi]) (by linarith)
    have hmono := mono_of_xlog (a := 34) (b := k) (A := 0)
      (B := 1.5 * (0.415 - 0.6932) + 0.5 * (Real.log 3 + 0.796)) (C := -0.5) (D := 0)
      (by norm_num) hk (fun y hy => by
        have hy34 : 34 ≤ y := le_of_lt hy.1
        have hdiv : 0.5 / y ≤ 0.5 / 34 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy34
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith [log_three_lo_t])
    have halg : (k * 3 / 2) * (0.415 + binEnt (1 / 3) - Real.log 2) - 3 * binEnt (1 / 3) =
        (k * 3 / 2) * (0.415 - Real.log 2) + (k / 2 - 1) * (3 * binEnt (1 / 3)) := by ring
    linarith [log_three_lo_t, hlog34_hi]
  · have hl2 : (4 : ℝ) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) hl4 2
    have h1 : 1 / (2 * l) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 1 / (3 * l ^ 2) ≤ 1 / (3 * 4 ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hbi : (1 / l) * (Real.log l + 0.854) ≤ binEnt (1 / l) :=
      binEnt_inv_ge (x := l) (c := 0.854) (by linarith) (by linarith)
    have hstep1 : (k / 2 - 1) * (Real.log l + 0.854) ≤ (k / 2 - 1) * (l * binEnt (1 / l)) := by
      have hmul := mul_le_mul_of_nonneg_left hbi (by nlinarith : 0 ≤ (k / 2 - 1) * l)
      have hl_ne : l ≠ 0 := by linarith
      have hc : (k / 2 - 1) * l * (1 / l * (Real.log l + 0.854)) = (k / 2 - 1) * (Real.log l + 0.854) := by
        field_simp
      linarith [show (k / 2 - 1) * l * binEnt (1 / l) = (k / 2 - 1) * (l * binEnt (1 / l)) by ring]
    have hstep2 : (k * l / 2) * (0.415 - 0.6932) ≤ (k * l / 2) * (0.415 - Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_hi]) (by nlinarith)
    have hlogl_ge : (1.386 : ℝ) < Real.log l := lt_of_lt_of_le hlog4_lo (Real.log_le_log (by norm_num) hl4)
    have hmono := mono_of_xlog (a := 28) (b := k) (A := 0)
      (B := (l / 2) * (0.415 - 0.6932) + 0.5 * (Real.log l + 0.854)) (C := -0.5) (D := 0)
      (by norm_num) hk (fun y hy => by
        have hy28 : 28 ≤ y := le_of_lt hy.1
        have hdiv : 0.5 / y ≤ 0.5 / 28 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy28
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith)
    have hconc := nonneg_of_xlog_concave (a := 4) (b := 6) (x := l)
      (A := 0) (B := 14 * (0.415 - 0.6932)) (C := 12) (D := 13 * 0.854 - 4.45 - 0.5 * Real.log 28)
      (by norm_num) hl4 hl6 (fun _ _ => by norm_num)
      (by linarith [hlog4_lo, hlog28_hi])
      (by linarith [hlog6_lo, hlog28_hi])
    have halg : (k * l / 2) * (0.415 + binEnt (1 / l) - Real.log 2) - l * binEnt (1 / l) =
        (k * l / 2) * (0.415 - Real.log 2) + (k / 2 - 1) * (l * binEnt (1 / l)) := by ring
    linarith

lemma branch2a_B2_large_invl {k l : ℝ}
    (hreg : (l = 7 ∧ 28 ≤ k) ∨ (8 ≤ l ∧ l ≤ 11 ∧ 22 ≤ k) ∨ (12 ≤ l ∧ 18 ≤ k ∧ l + 1 ≤ k)) :
    0 ≤ (k / 2 - 1) * Real.log l - (k / 2 + 1) - (4.45 + 0.5 * Real.log k + Real.log l) := by
  have hl7 : 7 ≤ l := by rcases hreg with ⟨rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> linarith
  have hk18 : 18 ≤ k := by rcases hreg with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> linarith
  have hlogl_ge : (1.945 : ℝ) < Real.log l := lt_of_lt_of_le log_seven_lo (Real.log_le_log (by norm_num) hl7)
  have hlog8_lo : (2.079 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lo]
  have hlog12_lo : (2.484 : ℝ) < Real.log 12 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo_t]
  have hlog18_hi : Real.log 18 < (2.892 : ℝ) := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog22_hi : Real.log 22 < (3.093 : ℝ) := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_eleven_hi]
  have hlog28_hi : Real.log 28 < (3.336 : ℝ) := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_seven_hi]
  have hk_mono : ∀ k0 : ℝ, 18 ≤ k0 → k0 ≤ k →
      (0.5 * Real.log l - 0.5) * k0 - 0.5 * Real.log k0 ≤
        (0.5 * Real.log l - 0.5) * k - 0.5 * Real.log k := by
    intro k0 hk0 hle
    have hm := mono_of_xlog (a := k0) (b := k) (A := 0) (B := 0.5 * Real.log l - 0.5) (C := -0.5) (D := 0)
      (by linarith) hle (fun y hy => by
        have hy18 : 18 ≤ y := by linarith [hy.1]
        have hdiv : 0.5 / y ≤ 0.5 / 18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy18
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith)
    linarith
  rcases hreg with ⟨rfl, hk⟩ | ⟨hl8, _, hk⟩ | ⟨hl12, hk18', _⟩
  · have hm := hk_mono 28 (by norm_num) hk
    linarith [log_seven_lo, hlog28_hi]
  · have hm := hk_mono 22 (by norm_num) hk
    have hlogl8 : (2.079 : ℝ) < Real.log l := lt_of_lt_of_le hlog8_lo (Real.log_le_log (by norm_num) hl8)
    linarith [hlog22_hi]
  · have hm := hk_mono 18 le_rfl hk18'
    have hlogl12 : (2.484 : ℝ) < Real.log l := lt_of_lt_of_le hlog12_lo (Real.log_le_log (by norm_num) hl12)
    linarith [hlog18_hi]

lemma branch2a_B2_large_1465 {k l : ℝ}
    (hreg : (l = 7 ∧ 28 ≤ k) ∨ (8 ≤ l ∧ l ≤ 11 ∧ 22 ≤ k) ∨ (12 ≤ l ∧ 18 ≤ k ∧ l + 1 ≤ k)) :
    0 ≤ l * (k / 2 - 1) * 0.1465 * Real.log (1 / (0.1465 : ℝ)) -
      l * (k / 2 + 1) * 0.1465 - (4.45 + 0.5 * Real.log k + Real.log l) := by
  have hl7 : 7 ≤ l := by rcases hreg with ⟨rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> linarith
  have hk18 : 18 ≤ k := by rcases hreg with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> linarith
  have hlog8_hi : Real.log 8 < (2.08 : ℝ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog12_hi : Real.log 12 < (2.486 : ℝ) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog18_hi : Real.log 18 < (2.892 : ℝ) := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog22_hi : Real.log 22 < (3.093 : ℝ) := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_eleven_hi]
  have hlog28_hi : Real.log 28 < (3.336 : ℝ) := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_seven_hi]
  have hcoef_lb : l * (0.06735 * k - 0.4278) ≤
      l * (k / 2 - 1) * 0.1465 * Real.log (1 / (0.1465 : ℝ)) - l * (k / 2 + 1) * 0.1465 := by
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt log_inv_1465_lo)
      (by nlinarith : 0 ≤ l * (k / 2 - 1) * 0.1465)
    nlinarith
  have hk_mono : ∀ k0 : ℝ, 18 ≤ k0 → k0 ≤ k →
      0.06735 * l * k0 - 0.5 * Real.log k0 ≤ 0.06735 * l * k - 0.5 * Real.log k := by
    intro k0 hk0 hle
    have hm := mono_of_xlog (a := k0) (b := k) (A := 0) (B := 0.06735 * l) (C := -0.5) (D := 0)
      (by linarith) hle (fun y hy => by
        have hy18 : 18 ≤ y := by linarith [hy.1]
        have hdiv : 0.5 / y ≤ 0.5 / 18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy18
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith)
    linarith
  have hl_mono : ∀ k0 l0 : ℝ, 18 ≤ k0 → 7 ≤ l0 → l0 ≤ l →
      (0.06735 * k0 - 0.4278) * l0 - Real.log l0 ≤ (0.06735 * k0 - 0.4278) * l - Real.log l := by
    intro k0 l0 hk0 hl0 hle
    have hm := mono_of_xlog (a := l0) (b := l) (A := 0) (B := 0.06735 * k0 - 0.4278) (C := -1) (D := 0)
      (by linarith) hle (fun y hy => by
        have hy7 : 7 ≤ y := by linarith [hy.1]
        have hdiv : 1 / y ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hy7
        have hneg : -1 / y = -(1 / y) := by ring
        linarith)
    linarith
  rcases hreg with ⟨rfl, hk⟩ | ⟨hl8, _, hk⟩ | ⟨hl12, hk18', _⟩
  · have hm := hk_mono 28 (by norm_num) hk
    linarith [log_seven_hi, hlog28_hi]
  · have hm1 := hk_mono 22 (by norm_num) hk
    have hm2 := hl_mono 22 8 (by norm_num) (by norm_num) hl8
    linarith [hlog22_hi, hlog8_hi]
  · have hm1 := hk_mono 18 le_rfl hk18'
    have hm2 := hl_mono 18 12 le_rfl (by norm_num) hl12
    linarith [hlog18_hi, hlog12_hi]

-- Penalty log helpers for Branch 2a
lemma log_120_div_sqrt2_le : Real.log (120 / Real.sqrt 2) ≤ 4.45 := by
  have h120 : (120 : ℝ) = 2 ^ 3 * 3 * 5 := by norm_num
  rw [Real.log_div (by norm_num) (by positivity), Real.log_sqrt (by norm_num), h120,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith [log_two_lo, log_two_hi, log_three_hi_t, log_five_hi]

lemma branch2a_alpha_pc_bounds {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2)
    (hle : 1 / 2 - Real.sqrt (α * (1 - α)) ≤ α) :
    (0.1464 : ℝ) < α ∧ 1 / 2 - Real.sqrt (α * (1 - α)) ≤ 0.1465 := by
  have h1 : 1 / 2 - α ≤ Real.sqrt (α * (1 - α)) := by linarith
  have hsq : (1 / 2 - α) ^ 2 ≤ α * (1 - α) := by
    have := pow_le_pow_left₀ (by linarith) h1 2
    rwa [Real.sq_sqrt (mul_nonneg (le_of_lt hα0) (by linarith))] at this
  have hα_gt : (0.1464 : ℝ) < α := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (α - 0.1464)]
  have hpc_le : 1 / 2 - Real.sqrt (α * (1 - α)) ≤ 0.1465 := by
    have hprod : (0.3535 : ℝ) ^ 2 ≤ α * (1 - α) := by nlinarith
    have hrt : (0.3535 : ℝ) ≤ Real.sqrt (α * (1 - α)) := by
      rw [Real.le_sqrt (by norm_num) (mul_nonneg (le_of_lt hα0) (by linarith))]; exact hprod
    linarith
  exact ⟨hα_gt, hpc_le⟩

-- Branch 2a: 1 / k ≤ p_c ≤ α, outside finite boxes t_box1, t_box2a, t_box2b, t_box2c
lemma branch2a_symbolic {k l m : ℕ} (hlk : l < k) (hm1 : 1 ≤ m) (h4m : 4 * m < k * l)
    (hreg : (l = 3 ∧ 34 ≤ k) ∨ (4 ≤ l ∧ l ≤ 7 ∧ 28 ≤ k) ∨
      (8 ≤ l ∧ l ≤ 11 ∧ 22 ≤ k) ∨ (12 ≤ l ∧ 18 ≤ k))
    (hpc_ge : 1 / (k : ℝ) ≤ 1 / 2 - Real.sqrt (((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) *
      (1 - ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ))))
    (hpc_le : 1 / 2 - Real.sqrt (((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) *
      (1 - ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ))) ≤ ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ)) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  have hl3 : 3 ≤ l := by rcases hreg with ⟨rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
  have hk18 : 18 ≤ k := by rcases hreg with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  have hkR : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk18
  have hlR : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
  have hlkR : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlk
  have hregR : ((l : ℝ) = 3 ∧ 34 ≤ (k : ℝ)) ∨ (4 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 7 ∧ 28 ≤ (k : ℝ)) ∨
      (8 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 11 ∧ 22 ≤ (k : ℝ)) ∨ (12 ≤ (l : ℝ) ∧ 18 ≤ (k : ℝ) ∧ (l : ℝ) + 1 ≤ (k : ℝ)) := by
    rcases hreg with ⟨rfl, h⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · left; exact ⟨by norm_num, by exact_mod_cast h⟩
    · right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
    · right; right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
    · right; right; right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, hlkR⟩
  set N := k * l
  set i := 2 * m
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos (by omega) (by omega); positivity
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  set α : ℝ := (i : ℝ) / (N : ℝ)
  have hα0 : 0 < α := div_pos (by positivity) hNpos
  have hα2 : α ≤ 1 / 2 := by
    dsimp only [α]; rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (2 * i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ N)
    linarith
  set pc : ℝ := 1 / 2 - Real.sqrt (α * (1 - α))
  obtain ⟨hα_gt, hpc_le_1465⟩ := branch2a_alpha_pc_bounds hα0 hα2 hpc_le
  change pc ≤ 0.1465 at hpc_le_1465
  have hpc0 : 0 < pc := lt_of_lt_of_le (by positivity) hpc_ge
  have hi_ge8 : 8 ≤ i := by
    have hN54 : (54 : ℝ) ≤ (N : ℝ) := by
      have : 54 ≤ N := by dsimp [N]; exact le_trans (by norm_num : 54 ≤ 18 * 3) (Nat.mul_le_mul hk18 hl3)
      exact_mod_cast this
    have hiR : (7.9 : ℝ) < (i : ℝ) := by
      have h1 : (0.1464 : ℝ) * (N : ℝ) < (i : ℝ) := by
        have := (lt_div_iff₀ hNpos).mp hα_gt; linarith
      linarith
    have : 7 < i := by exact_mod_cast (by linarith : (7 : ℝ) < (i : ℝ))
    omega
  have hH_le : (3 / 40 : ℝ) ≤ max (4 * (i : ℝ) * ((i : ℝ) - 1))
      ((i : ℝ) * ((i : ℝ) - 1) * ((min l (N / (8 * m)) : ℕ) : ℝ) *
        (((min l (N / (8 * m)) : ℕ) : ℝ) + 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 2 ≤ 18 * 3) (Nat.mul_le_mul hk18 hl3)
    have hN1_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := mul_pos hNpos (by linarith)
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hN1_pos))
    have hi_sub : (7 / 8 : ℝ) * (i : ℝ) ≤ (i : ℝ) - 1 := by
      have hi8R : (8 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_ge8
      linarith
    have hnum : 3.5 * (i : ℝ) ^ 2 ≤ 4 * (i : ℝ) * ((i : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hi_sub (by positivity : (0 : ℝ) ≤ 4 * (i : ℝ))
      linarith [show 4 * (i : ℝ) * ((7 / 8 : ℝ) * (i : ℝ)) = 3.5 * (i : ℝ) ^ 2 by ring]
    have hden : (N : ℝ) * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (show (N : ℝ) - 1 ≤ (N : ℝ) by linarith) (le_of_lt hNpos)
      linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
    have hfrac : 3.5 * α ^ 2 ≤ 4 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
      calc 3.5 * α ^ 2 = 3.5 * (i : ℝ) ^ 2 / (N : ℝ) ^ 2 := by dsimp only [α]; rw [div_pow]; ring
        _ ≤ 3.5 * (i : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) :=
            div_le_div_of_nonneg_left (by positivity) hN1_pos hden
        _ ≤ 4 * (i : ℝ) * ((i : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hN1_pos)
    have hα_sq : (0.1464 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hα_gt) 2
    linarith
  have hrt4_le : Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) ≤ Real.sqrt ((N : ℝ) / 2) := by
    have h1 : (i : ℝ) * (N : ℝ) / 2 ≤ ((N : ℝ) / 2) ^ 2 := by
      have hiN2 : (i : ℝ) ≤ (N : ℝ) / 2 := by
        have h2iR : (2 * i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ N)
        linarith
      have := mul_le_mul_of_nonneg_right hiN2 (by positivity : 0 ≤ (N : ℝ) / 2)
      linarith [show (i : ℝ) * ((N : ℝ) / 2) = (i : ℝ) * (N : ℝ) / 2 by ring,
        show (N : ℝ) / 2 * ((N : ℝ) / 2) = ((N : ℝ) / 2) ^ 2 by ring]
    calc Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2))
        ≤ Real.sqrt (Real.sqrt (((N : ℝ) / 2) ^ 2)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
      _ = Real.sqrt ((N : ℝ) / 2) := by rw [Real.sqrt_sq (by positivity)]
  have hlog_rtN : Real.log (Real.sqrt ((N : ℝ) / 2)) =
      0.5 * Real.log k + 0.5 * Real.log l - Real.log (Real.sqrt 2) := by
    rw [hNcast, Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg k),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (Nat.cast_nonneg k), Real.log_sqrt (Nat.cast_nonneg l)]
    ring
  have hlog_k1 : Real.log ((k : ℝ) + 1) ≤ Real.log k + 0.06 := by
    have h1 : (k : ℝ) + 1 = (k : ℝ) * (1 + 1 / (k : ℝ)) := by field_simp
    rw [h1, Real.log_mul (by positivity) (by positivity)]
    have hle := log_one_add_le (x := 1 / (k : ℝ)) (by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity])
    have hk_inv : 1 / (k : ℝ) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) hkR
    linarith
  have hpen_AQ : Real.log (9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (3 / 40)) ≤
      4.51 + 1.5 * Real.log k + 0.5 * Real.log l := by
    have hle1 : 9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (3 / 40) ≤
        120 * ((k : ℝ) + 1) * Real.sqrt ((N : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left hrt4_le (by positivity : (0 : ℝ) ≤ 120 * ((k : ℝ) + 1))
      linarith [show 9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (3 / 40) =
          120 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) by ring]
    have hlog1 := Real.log_le_log (by positivity) hle1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      hlog_rtN] at hlog1
    have h120 : Real.log 120 - Real.log (Real.sqrt 2) = Real.log (120 / Real.sqrt 2) :=
      (Real.log_div (by norm_num) (by positivity)).symm
    linarith [log_120_div_sqrt2_le, hlog_k1]
  have hpen_B2 : Real.log (9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (3 / 40)) ≤
      4.45 + 0.5 * Real.log k + Real.log l := by
    have hle1 : 9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (3 / 40) ≤
        120 * Real.sqrt l * Real.sqrt ((N : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left hrt4_le (by positivity : (0 : ℝ) ≤ 120 * Real.sqrt l)
      linarith [show 9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (3 / 40) =
          120 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) by ring]
    have hlog1 := Real.log_le_log (by positivity) hle1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (Nat.cast_nonneg l), hlog_rtN] at hlog1
    have h120 : Real.log 120 - Real.log (Real.sqrt 2) = Real.log (120 / Real.sqrt 2) :=
      (Real.log_div (by norm_num) (by positivity)).symm
    linarith [log_120_div_sqrt2_le]
  refine main_mode2_entropy hl3 hlk hm1 h4m hpc_ge (3 / 40) (by norm_num) hH_le ?_ ?_
  · -- D_AQ
    dsimp only
    obtain ⟨_, _, hdual⟩ := dual_symm (le_of_lt hα0) hα2
    have hE5 := binEnt_dual_ge hpc0 hpc_le_1465
    change 1 / 2 - Real.sqrt (pc * (1 - pc)) = α at hdual
    rw [hdual] at hE5
    have hE4 := binEnt_le_small hpc0 (by linarith)
    have hconc := nonneg_of_xlog_concave (a := 1 / (k : ℝ)) (b := 0.1465) (x := pc)
      (A := (k : ℝ) * ((l : ℝ) / 2 - 1)) (B := -((k : ℝ) * ((l : ℝ) / 2 + 1))) (C := 0)
      (D := ((k : ℝ) - (l : ℝ)) * Real.log 2 - (4.51 + 1.5 * Real.log k + 0.5 * Real.log l))
      (by positivity) hpc_ge hpc_le_1465
      (fun y hy => by
        have hy0 : 0 < y := lt_trans (by positivity) hy.1
        have hA0 : 0 ≤ (k : ℝ) * ((l : ℝ) / 2 - 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
        rw [add_zero]; exact mul_nonneg hA0 (le_of_lt hy0))
      (by
        have h1 : 1 / (1 / (k : ℝ)) = (k : ℝ) := by field_simp
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        have h2 : (k : ℝ) * ((l : ℝ) / 2 - 1) * (1 / (k : ℝ)) * Real.log k +
            -((k : ℝ) * ((l : ℝ) / 2 + 1)) * (1 / (k : ℝ)) =
            ((l : ℝ) / 2 - 1) * Real.log k - ((l : ℝ) / 2 + 1) := by field_simp; ring
        rw [h1]
        linarith [branch2a_AQ_at_invk hregR])
      (by
        have := branch2a_AQ_at_1465 hregR
        linarith)
    have h1 : (N : ℝ) / 2 * (pc * (Real.log (1 / pc) - 1)) ≤
        (N : ℝ) / 2 * (binEnt α + binEnt pc - Real.log 2) := by
      have hcomm : binEnt pc + binEnt α - Real.log 2 = binEnt α + binEnt pc - Real.log 2 := by ring
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (k : ℝ) * binEnt pc ≤ (k : ℝ) * (pc * (Real.log (1 / pc) + 1)) :=
      mul_le_mul_of_nonneg_left hE4 (Nat.cast_nonneg k)
    rw [Nat.cast_sub (le_of_lt hlk)]
    have halg : (N : ℝ) / 2 * (pc * (Real.log (1 / pc) - 1)) - (k : ℝ) * (pc * (Real.log (1 / pc) + 1)) =
        (k : ℝ) * ((l : ℝ) / 2 - 1) * pc * Real.log (1 / pc) + -((k : ℝ) * ((l : ℝ) / 2 + 1)) * pc := by
      rw [hNcast]; ring
    linarith [hpen_AQ]
  · -- D_B2
    dsimp only
    by_cases hl6 : l ≤ 6
    · have hreg_small : ((l : ℝ) = 3 ∧ 34 ≤ (k : ℝ)) ∨ (4 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 6 ∧ 28 ≤ (k : ℝ)) := by
        rcases hreg with ⟨rfl, h⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩
        · left; exact ⟨by norm_num, by exact_mod_cast h⟩
        · right; exact ⟨by exact_mod_cast h1, by exact_mod_cast hl6, by exact_mod_cast h3⟩
        · omega
        · omega
      have hpc_lt_invl : pc ≤ 1 / (l : ℝ) := by
        have h1 : (0.1465 : ℝ) ≤ 1 / 6 := by norm_num
        have h2 : 1 / (6 : ℝ) ≤ 1 / (l : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl6)
        linarith
      rw [max_eq_right hpc_lt_invl]
      have hbin_α : (0.415 : ℝ) ≤ binEnt α :=
        le_trans binEnt_1464_ge (binEnt_monoOn ⟨by norm_num, by norm_num⟩ ⟨le_of_lt hα0, hα2⟩ (le_of_lt hα_gt))
      have hstep := mul_le_mul_of_nonneg_left (show 0.415 + binEnt (1 / (l : ℝ)) - Real.log 2 ≤
          binEnt α + binEnt (1 / (l : ℝ)) - Real.log 2 by linarith) (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
      have hcore := branch2a_B2_small_l hreg_small
      rw [← hNcast] at hcore
      change Real.log (9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (3 / 40)) ≤
        (N : ℝ) / 2 * (binEnt α + binEnt (1 / (l : ℝ)) - Real.log 2) - (l : ℝ) * binEnt (1 / (l : ℝ))
      linarith [hpen_B2, hstep, hcore]
    · have hl7 : 7 ≤ l := by omega
      have hreg_large : ((l : ℝ) = 7 ∧ 28 ≤ (k : ℝ)) ∨
          (8 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 11 ∧ 22 ≤ (k : ℝ)) ∨
          (12 ≤ (l : ℝ) ∧ 18 ≤ (k : ℝ) ∧ (l : ℝ) + 1 ≤ (k : ℝ)) := by
        rcases hreg with ⟨rfl, _⟩ | ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · omega
        · left; exact ⟨by exact_mod_cast (by omega : l = 7), by exact_mod_cast h3⟩
        · right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
        · right; right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, hlkR⟩
      have hinvl_le_1465 : 1 / (l : ℝ) ≤ 0.1465 := by
        have h1 : 1 / (l : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl7)
        linarith
      set pB : ℝ := max pc (1 / (l : ℝ))
      have hpB_ge_invl : 1 / (l : ℝ) ≤ pB := le_max_right _ _
      have hpB_le_1465 : pB ≤ 0.1465 := max_le hpc_le_1465 hinvl_le_1465
      have hpB0 : 0 < pB := lt_of_lt_of_le (by positivity) hpB_ge_invl
      have hα_ge_dual : 1 / 2 - Real.sqrt (pB * (1 - pB)) ≤ α := by
        obtain ⟨_, _, hdual⟩ := dual_symm (le_of_lt hα0) hα2
        change 1 / 2 - Real.sqrt (pc * (1 - pc)) = α at hdual
        have hpc_le_pB : pc ≤ pB := le_max_left _ _
        have hprod_le : pc * (1 - pc) ≤ pB * (1 - pB) := by
          have h1 : 0 ≤ (pB - pc) * (1 - pB - pc) := mul_nonneg (by linarith) (by linarith)
          linarith [show pB * (1 - pB) - pc * (1 - pc) = (pB - pc) * (1 - pB - pc) by ring]
        have hrt_le : Real.sqrt (pc * (1 - pc)) ≤ Real.sqrt (pB * (1 - pB)) := Real.sqrt_le_sqrt hprod_le
        linarith
      obtain ⟨hd0, hd2, _⟩ := dual_symm (le_of_lt hpB0) (by linarith)
      have hbin_α : binEnt (1 / 2 - Real.sqrt (pB * (1 - pB))) ≤ binEnt α :=
        binEnt_monoOn ⟨hd0, hd2⟩ ⟨le_of_lt hα0, hα2⟩ hα_ge_dual
      have hE5 := binEnt_dual_ge hpB0 hpB_le_1465
      have hE4 := binEnt_le_small hpB0 (by linarith)
      have hconc := nonneg_of_xlog_concave (a := 1 / (l : ℝ)) (b := 0.1465) (x := pB)
        (A := (l : ℝ) * ((k : ℝ) / 2 - 1)) (B := -((l : ℝ) * ((k : ℝ) / 2 + 1))) (C := 0)
        (D := -(4.45 + 0.5 * Real.log k + Real.log l))
        (by positivity) hpB_ge_invl hpB_le_1465
        (fun y hy => by
          have hy0 : 0 < y := lt_trans (by positivity) hy.1
          have hA0 : 0 ≤ (l : ℝ) * ((k : ℝ) / 2 - 1) := mul_nonneg (Nat.cast_nonneg l) (by linarith)
          rw [add_zero]; exact mul_nonneg hA0 (le_of_lt hy0))
        (by
          have h1 : 1 / (1 / (l : ℝ)) = (l : ℝ) := by field_simp
          have hl_ne : (l : ℝ) ≠ 0 := by positivity
          have h2 : (l : ℝ) * ((k : ℝ) / 2 - 1) * (1 / (l : ℝ)) * Real.log l +
              -((l : ℝ) * ((k : ℝ) / 2 + 1)) * (1 / (l : ℝ)) =
              ((k : ℝ) / 2 - 1) * Real.log l - ((k : ℝ) / 2 + 1) := by field_simp; ring
          rw [h1]
          linarith [branch2a_B2_large_invl hreg_large])
        (by linarith [branch2a_B2_large_1465 hreg_large])
      have h1 : (N : ℝ) / 2 * (pB * (Real.log (1 / pB) - 1)) ≤
          (N : ℝ) / 2 * (binEnt α + binEnt pB - Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (l : ℝ) * binEnt pB ≤ (l : ℝ) * (pB * (Real.log (1 / pB) + 1)) :=
        mul_le_mul_of_nonneg_left hE4 (Nat.cast_nonneg l)
      have halg : (N : ℝ) / 2 * (pB * (Real.log (1 / pB) - 1)) - (l : ℝ) * (pB * (Real.log (1 / pB) + 1)) =
          (l : ℝ) * ((k : ℝ) / 2 - 1) * pB * Real.log (1 / pB) + -((l : ℝ) * ((k : ℝ) / 2 + 1)) * pB := by
        rw [hNcast]; ring
      linarith [hpen_B2]

-- =========================================================================
-- SECTION 6B Part 2: Branch 2b (1/k ≤ p_c and α < p_c)
-- =========================================================================

lemma branch2b_alpha_lt {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2)
    (hlt : α < 1 / 2 - Real.sqrt (α * (1 - α))) : α < 0.1465 := by
  by_contra h
  push Not at h
  have hprod : (0.3535 : ℝ) ^ 2 ≤ α * (1 - α) := by nlinarith
  have hrt : (0.3535 : ℝ) ≤ Real.sqrt (α * (1 - α)) := by
    rw [Real.le_sqrt (by norm_num) (mul_nonneg (le_of_lt hα0) (by linarith))]; exact hprod
  linarith

lemma log_2304_div_7_le : Real.log (2304 / 7) ≤ 5.80 := by
  have h2304 : (2304 : ℝ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h2304,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  linarith [log_two_hi, log_three_hi_t, log_seven_lo]

lemma log_18_div_7_le : Real.log (18 / 7) ≤ 0.95 := by
  have h18 : (18 : ℝ) = 2 * 3 ^ 2 := by norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h18,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith [log_two_hi, log_three_hi_t, log_seven_lo]

lemma branch2b_H_interval_I {k l m : ℕ} (hl : 4 ≤ l) (hlk : l < k)
    (hm4 : 4 ≤ m) (h8m : 8 * m ≤ k) :
    (7 / 2 : ℝ) * ((m : ℝ) / (k : ℝ)) ^ 2 ≤
      max (4 * ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1))
        (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1) *
          ((min l ((k * l) / (8 * m)) : ℕ) : ℝ) *
          (((min l ((k * l) / (8 * m)) : ℕ) : ℝ) + 1)) /
        (((k * l : ℕ) : ℝ) * (((k * l : ℕ) : ℝ) - 1)) := by
  set N := k * l
  set i := 2 * m
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 2 ≤ 5 * 4) (Nat.mul_le_mul (by omega : 5 ≤ k) hl)
  have hN1_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := mul_pos hNpos (by linarith)
  have hmin : min l (N / (8 * m)) = l := by
    apply min_eq_left
    have hmul : l * (8 * m) ≤ N := by
      dsimp [N]; rw [Nat.mul_comm k l]; exact Nat.mul_le_mul_left l h8m
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  rw [hmin]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hN1_pos))
  have hi_sub : (7 / 8 : ℝ) * (i : ℝ) ≤ (i : ℝ) - 1 := by
    have hi8 : (8 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 8 ≤ i)
    linarith
  have hi_prod : (7 / 2 : ℝ) * (m : ℝ) ^ 2 ≤ (i : ℝ) * ((i : ℝ) - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hi_sub (Nat.cast_nonneg i)
    have hi_eq : (i : ℝ) = 2 * (m : ℝ) := by dsimp [i]; push_cast; ring
    rw [hi_eq] at h1 ⊢
    linarith [show 2 * (m : ℝ) * (7 / 8 * (2 * (m : ℝ))) = 7 / 2 * (m : ℝ) ^ 2 by ring]
  have hl_prod : (l : ℝ) ^ 2 ≤ (l : ℝ) * ((l : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left (show (l : ℝ) ≤ (l : ℝ) + 1 by linarith) (Nat.cast_nonneg l)
    linarith [show (l : ℝ) * (l : ℝ) = (l : ℝ) ^ 2 by ring]
  have hnum : (7 / 2 : ℝ) * (m : ℝ) ^ 2 * (l : ℝ) ^ 2 ≤ (i : ℝ) * ((i : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) := by
    have h1 := mul_le_mul hi_prod hl_prod (sq_nonneg _) (le_trans (by positivity) hi_prod)
    linarith [show (i : ℝ) * ((i : ℝ) - 1) * ((l : ℝ) * ((l : ℝ) + 1)) =
        (i : ℝ) * ((i : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) by ring]
  have hden : (N : ℝ) * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (N : ℝ) - 1 ≤ (N : ℝ) by linarith) (le_of_lt hNpos)
    linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (7 / 2 : ℝ) * ((m : ℝ) / (k : ℝ)) ^ 2
      = (7 / 2 : ℝ) * (m : ℝ) ^ 2 * (l : ℝ) ^ 2 / (N : ℝ) ^ 2 := by rw [hNcast]; field_simp
    _ ≤ (7 / 2 : ℝ) * (m : ℝ) ^ 2 * (l : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) :=
        div_le_div_of_nonneg_left (by positivity) hN1_pos hden
    _ ≤ (i : ℝ) * ((i : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hN1_pos)

lemma branch2b_H_interval_II {k l m : ℕ} (hl : 4 ≤ l) (hlk : l < k)
    (hm4 : 4 ≤ m) (h8m : k < 8 * m) (h8m_lt : 8 * m ≤ k * l) :
    (7 / 256 : ℝ) ≤
      max (4 * ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1))
        (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1) *
          ((min l ((k * l) / (8 * m)) : ℕ) : ℝ) *
          (((min l ((k * l) / (8 * m)) : ℕ) : ℝ) + 1)) /
        (((k * l : ℕ) : ℝ) * (((k * l : ℕ) : ℝ) - 1)) := by
  set N := k * l
  set i := 2 * m
  set t1 := N / (8 * m)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 2 ≤ 5 * 4) (Nat.mul_le_mul (by omega : 5 ≤ k) hl)
  have hN1_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := mul_pos hNpos (by linarith)
  have ht1_ge1 : 1 ≤ t1 := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using h8m_lt)
  have ht1_le_l : t1 ≤ l := by
    have hlt : N < l * (8 * m) := by
      dsimp [N]; rw [Nat.mul_comm k l]; exact Nat.mul_lt_mul_of_pos_left h8m (by omega)
    have hdiv : N / (8 * m) < l := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hlt)
    exact le_of_lt hdiv
  have hmin : min l t1 = t1 := min_eq_right ht1_le_l
  rw [hmin]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hN1_pos))
  have hi_sub : (7 / 8 : ℝ) * (i : ℝ) ≤ (i : ℝ) - 1 := by
    have hi8 : (8 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 8 ≤ i)
    linarith
  have hi_prod : (7 / 2 : ℝ) * (m : ℝ) ^ 2 ≤ (i : ℝ) * ((i : ℝ) - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hi_sub (Nat.cast_nonneg i)
    have hi_eq : (i : ℝ) = 2 * (m : ℝ) := by dsimp [i]; push_cast; ring
    rw [hi_eq] at h1 ⊢
    linarith [show 2 * (m : ℝ) * (7 / 8 * (2 * (m : ℝ))) = 7 / 2 * (m : ℝ) ^ 2 by ring]
  have ht1_gt : (N : ℝ) / (8 * (m : ℝ)) < (t1 : ℝ) + 1 := by
    have hnat : N < (t1 + 1) * (8 * m) := by
      dsimp only [t1]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by omega)
    have hR : (N : ℝ) < ((t1 : ℝ) + 1) * (8 * (m : ℝ)) := by exact_mod_cast hnat
    exact (div_lt_iff₀ (by positivity)).mpr hR
  have ht1_prod : (N : ℝ) ^ 2 / (128 * (m : ℝ) ^ 2) ≤ (t1 : ℝ) * ((t1 : ℝ) + 1) := by
    have hhalf : ((t1 : ℝ) + 1) / 2 ≤ (t1 : ℝ) := by
      have : (1 : ℝ) ≤ (t1 : ℝ) := by exact_mod_cast ht1_ge1
      linarith
    have hsq : ((N : ℝ) / (8 * (m : ℝ))) ^ 2 ≤ ((t1 : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt ht1_gt) 2
    have h1 := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ (t1 : ℝ) + 1)
    have h2 : (N : ℝ) ^ 2 / (128 * (m : ℝ) ^ 2) = (((N : ℝ) / (8 * (m : ℝ))) ^ 2) / 2 := by ring
    have h3 : ((t1 : ℝ) + 1) / 2 * ((t1 : ℝ) + 1) = ((t1 : ℝ) + 1) ^ 2 / 2 := by ring
    linarith
  have hnum : (7 / 256 : ℝ) * (N : ℝ) ^ 2 ≤ (i : ℝ) * ((i : ℝ) - 1) * (t1 : ℝ) * ((t1 : ℝ) + 1) := by
    have h1 := mul_le_mul hi_prod ht1_prod (by positivity) (le_trans (by positivity) hi_prod)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have halg : (7 / 2 : ℝ) * (m : ℝ) ^ 2 * ((N : ℝ) ^ 2 / (128 * (m : ℝ) ^ 2)) =
        (7 / 256 : ℝ) * (N : ℝ) ^ 2 := by field_simp; ring
    linarith [show (i : ℝ) * ((i : ℝ) - 1) * ((t1 : ℝ) * ((t1 : ℝ) + 1)) =
        (i : ℝ) * ((i : ℝ) - 1) * (t1 : ℝ) * ((t1 : ℝ) + 1) by ring]
  have hden : (N : ℝ) * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (N : ℝ) - 1 ≤ (N : ℝ) by linarith) (le_of_lt hNpos)
    linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  calc (7 / 256 : ℝ) = (7 / 256 : ℝ) * (N : ℝ) ^ 2 / (N : ℝ) ^ 2 := by field_simp
    _ ≤ (7 / 256 : ℝ) * (N : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) :=
        div_le_div_of_nonneg_left (by positivity) hN1_pos hden
    _ ≤ (i : ℝ) * ((i : ℝ) - 1) * (t1 : ℝ) * ((t1 : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hN1_pos)

-- Standalone Branch 2b algebraic definitions & helpers (opaque ℝ variables)
noncomputable def fII_AQ (k l m : ℝ) : ℝ :=
  m * (Real.log (k * l / (2 * m)) - 1) - l * Real.log 2 + 3.4 * m / l -
    (5.86 + 1.25 * Real.log k + 0.25 * Real.log l + 0.25 * Real.log m)

noncomputable def fII_B2 (k l m : ℝ) : ℝ :=
  m * (Real.log (k * l / (2 * m)) - 1) - l * Real.log 2 -
    (5.80 + 0.25 * Real.log k + 0.75 * Real.log l + 0.25 * Real.log m)

noncomputable def fI_AQ (k l m : ℝ) : ℝ :=
  m * (Real.log (k * l / (2 * m)) - 1) - l * Real.log 2 + 3.4 * m / l -
    (1.01 + 3.25 * Real.log k + 0.25 * Real.log l - 1.75 * Real.log m)

noncomputable def fI_B2 (k l m : ℝ) : ℝ :=
  m * (Real.log (k * l / (2 * m)) - 1) - l * Real.log 2 -
    (0.95 + 2.25 * Real.log k + 0.75 * Real.log l - 1.75 * Real.log m)

lemma fII_AQ_concave {k l a b m : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ha : 1 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (hfa : 0 ≤ fII_AQ k l a) (hfb : 0 ≤ fII_AQ k l b) : 0 ≤ fII_AQ k l m := by
  have hrewrite : ∀ x > 0, fII_AQ k l x =
      1 * x * Real.log (1 / x) + (Real.log (k * l / 2) - 1 + 3.4 / l) * x + (-0.25) * Real.log x +
        (-l * Real.log 2 - 5.86 - 1.25 * Real.log k - 0.25 * Real.log l) := fun x hx => by
    unfold fII_AQ
    rw [show k * l / (2 * x) = (k * l / 2) * (1 / x) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hrewrite m (by linarith)]
  rw [hrewrite a (by linarith)] at hfa
  rw [hrewrite b (by linarith)] at hfb
  exact nonneg_of_xlog_concave (by linarith) ham hmb (fun y hy => by linarith [hy.1]) hfa hfb

lemma fII_B2_concave {k l a b m : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ha : 1 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (hfa : 0 ≤ fII_B2 k l a) (hfb : 0 ≤ fII_B2 k l b) : 0 ≤ fII_B2 k l m := by
  have hrewrite : ∀ x > 0, fII_B2 k l x =
      1 * x * Real.log (1 / x) + (Real.log (k * l / 2) - 1) * x + (-0.25) * Real.log x +
        (-l * Real.log 2 - 5.80 - 0.25 * Real.log k - 0.75 * Real.log l) := fun x hx => by
    unfold fII_B2
    rw [show k * l / (2 * x) = (k * l / 2) * (1 / x) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hrewrite m (by linarith)]
  rw [hrewrite a (by linarith)] at hfa
  rw [hrewrite b (by linarith)] at hfb
  exact nonneg_of_xlog_concave (by linarith) ham hmb (fun y hy => by linarith [hy.1]) hfa hfb

lemma fI_AQ_concave {k l a b m : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ha : 1 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (hfa : 0 ≤ fI_AQ k l a) (hfb : 0 ≤ fI_AQ k l b) : 0 ≤ fI_AQ k l m := by
  have hrewrite : ∀ x > 0, fI_AQ k l x =
      1 * x * Real.log (1 / x) + (Real.log (k * l / 2) - 1 + 3.4 / l) * x + 1.75 * Real.log x +
        (-l * Real.log 2 - 1.01 - 3.25 * Real.log k - 0.25 * Real.log l) := fun x hx => by
    unfold fI_AQ
    rw [show k * l / (2 * x) = (k * l / 2) * (1 / x) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hrewrite m (by linarith)]
  rw [hrewrite a (by linarith)] at hfa
  rw [hrewrite b (by linarith)] at hfb
  exact nonneg_of_xlog_concave (by linarith) ham hmb (fun y hy => by linarith [hy.1]) hfa hfb

lemma fI_B2_concave {k l a b m : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ha : 1 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (hfa : 0 ≤ fI_B2 k l a) (hfb : 0 ≤ fI_B2 k l b) : 0 ≤ fI_B2 k l m := by
  have hrewrite : ∀ x > 0, fI_B2 k l x =
      1 * x * Real.log (1 / x) + (Real.log (k * l / 2) - 1) * x + 1.75 * Real.log x +
        (-l * Real.log 2 - 0.95 - 2.25 * Real.log k - 0.75 * Real.log l) := fun x hx => by
    unfold fI_B2
    rw [show k * l / (2 * x) = (k * l / 2) * (1 / x) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hrewrite m (by linarith)]
  rw [hrewrite a (by linarith)] at hfa
  rw [hrewrite b (by linarith)] at hfb
  exact nonneg_of_xlog_concave (by linarith) ham hmb (fun y hy => by linarith [hy.1]) hfa hfb

lemma fII_AQ_mono_k {k0 k l m : ℝ} (hk0 : 0 < k0) (hkk : k0 ≤ k) (hl : 0 < l) (hm : 4 ≤ m) :
    fII_AQ k0 l m ≤ fII_AQ k l m := by
  unfold fII_AQ
  have hlog : Real.log k0 ≤ Real.log k := Real.log_le_log hk0 hkk
  rw [show k0 * l / (2 * m) = k0 * (l / (2 * m)) by ring, Real.log_mul hk0.ne' (by positivity),
    show k * l / (2 * m) = k * (l / (2 * m)) by ring, Real.log_mul (by linarith) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (show (0 : ℝ) ≤ m - 1.25 by linarith) (sub_nonneg.mpr hlog)
  linarith

lemma fII_B2_mono_k {k0 k l m : ℝ} (hk0 : 0 < k0) (hkk : k0 ≤ k) (hl : 0 < l) (hm : 4 ≤ m) :
    fII_B2 k0 l m ≤ fII_B2 k l m := by
  unfold fII_B2
  have hlog : Real.log k0 ≤ Real.log k := Real.log_le_log hk0 hkk
  rw [show k0 * l / (2 * m) = k0 * (l / (2 * m)) by ring, Real.log_mul hk0.ne' (by positivity),
    show k * l / (2 * m) = k * (l / (2 * m)) by ring, Real.log_mul (by linarith) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (show (0 : ℝ) ≤ m - 0.25 by linarith) (sub_nonneg.mpr hlog)
  linarith

lemma fI_AQ_mono_k {k0 k l m : ℝ} (hk0 : 0 < k0) (hkk : k0 ≤ k) (hl : 0 < l) (hm : 4 ≤ m) :
    fI_AQ k0 l m ≤ fI_AQ k l m := by
  unfold fI_AQ
  have hlog : Real.log k0 ≤ Real.log k := Real.log_le_log hk0 hkk
  rw [show k0 * l / (2 * m) = k0 * (l / (2 * m)) by ring, Real.log_mul hk0.ne' (by positivity),
    show k * l / (2 * m) = k * (l / (2 * m)) by ring, Real.log_mul (by linarith) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (show (0 : ℝ) ≤ m - 3.25 by linarith) (sub_nonneg.mpr hlog)
  linarith

lemma fI_B2_mono_k {k0 k l m : ℝ} (hk0 : 0 < k0) (hkk : k0 ≤ k) (hl : 0 < l) (hm : 4 ≤ m) :
    fI_B2 k0 l m ≤ fI_B2 k l m := by
  unfold fI_B2
  have hlog : Real.log k0 ≤ Real.log k := Real.log_le_log hk0 hkk
  rw [show k0 * l / (2 * m) = k0 * (l / (2 * m)) by ring, Real.log_mul hk0.ne' (by positivity),
    show k * l / (2 * m) = k * (l / (2 * m)) by ring, Real.log_mul (by linarith) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (show (0 : ℝ) ≤ m - 2.25 by linarith) (sub_nonneg.mpr hlog)
  linarith

lemma fII_le_fI_at_k8 {k l : ℝ} (hk : 0 < k) :
    fII_AQ k l (k / 8) ≤ fI_AQ k l (k / 8) ∧ fII_B2 k l (k / 8) ≤ fI_B2 k l (k / 8) := by
  have hlog8 : Real.log (k / 8) = Real.log k - 3 * Real.log 2 := by
    rw [Real.log_div hk.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  unfold fII_AQ fI_AQ fII_B2 fI_B2
  rw [hlog8]
  exact ⟨by linarith [log_two_hi], by linarith [log_two_hi]⟩

-- 1. l = 4, k ≥ 48, 0.15 * k ≤ m ≤ 0.293 * k
lemma branch2b_l4_II {k m : ℝ} (hk : 48 ≤ k) (hm_lo : 0.15 * k ≤ m) (hm_hi : m ≤ 0.293 * k) :
    0 ≤ fII_AQ k 4 m ∧ 0 ≤ fII_B2 k 4 m := by
  have hlog48_hi : Real.log 48 < (3.873 : ℝ) := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog40_3_lo : (2.588 : ℝ) < Real.log (40 / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (40 : ℝ) = 2 ^ 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_five_lo, log_three_hi_t]
  have hlog4_hi : Real.log 4 < (1.387 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog72_hi : Real.log (0.15 * 48) < (1.976 : ℝ) := by
    rw [show (0.15 : ℝ) * 48 = 36 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t, log_five_lo]
  have hlog15_hi : Real.log 15 < (2.71 : ℝ) := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_three_hi_t, log_five_hi]
  have hlo : 0 ≤ fII_AQ k 4 (0.15 * k) ∧ 0 ≤ fII_B2 k 4 (0.15 * k) := by
    have hk0 : 0 < k := by linarith
    have hrat : k * 4 / (2 * (0.15 * k)) = 40 / 3 := by field_simp; ring
    have hlogm : Real.log (0.15 * k) = Real.log k + Real.log (0.15 * 48) - Real.log 48 := by
      have h1 : 0.15 * k = k * (0.15 * 48) / 48 := by ring
      rw [h1, Real.log_div (by positivity) (by norm_num), Real.log_mul hk0.ne' (by norm_num)]
    have hm_AQ := mono_of_xlog (a := 48) (b := k) (A := 0)
      (B := 0.15 * (Real.log (40 / 3) - 1) + 0.1275) (C := -1.5) (D := 0) (by norm_num) hk
      (fun y hy => by
        have hy48 : 48 ≤ y := le_of_lt hy.1
        have hdiv : 1.5 / y ≤ 1.5 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy48
        have hneg : -1.5 / y = -(1.5 / y) := by ring
        linarith)
    have hm_B2 := mono_of_xlog (a := 48) (b := k) (A := 0)
      (B := 0.15 * (Real.log (40 / 3) - 1)) (C := -0.5) (D := 0) (by norm_num) hk
      (fun y hy => by
        have hy48 : 48 ≤ y := le_of_lt hy.1
        have hdiv : 0.5 / y ≤ 0.5 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy48
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith)
    unfold fII_AQ fII_B2
    rw [hrat, hlogm]
    exact ⟨by linarith [log_two_hi, hlog48_hi, hlog40_3_lo, hlog4_hi, hlog72_hi],
           by linarith [log_two_hi, hlog48_hi, hlog40_3_lo, hlog4_hi, hlog72_hi]⟩
  have hhi : 0 ≤ fII_AQ k 4 (0.293 * k) ∧ 0 ≤ fII_B2 k 4 (0.293 * k) := by
    have hk0 : 0 < k := by linarith
    have hrat : k * 4 / (2 * (0.293 * k)) = 1 / 0.1465 := by field_simp; ring
    have hlogm : Real.log (0.293 * k) ≤ Real.log k + Real.log 15 - Real.log 48 := by
      have h1 : 0.293 * k ≤ k * 15 / 48 := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hk0.ne' (by norm_num)] at h2
      exact h2
    have hm_AQ := mono_of_xlog (a := 48) (b := k) (A := 0)
      (B := 0.293 * (Real.log (1 / 0.1465) - 1) + 0.24905) (C := -1.5) (D := 0) (by norm_num) hk
      (fun y hy => by
        have hy48 : 48 ≤ y := le_of_lt hy.1
        have hdiv : 1.5 / y ≤ 1.5 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy48
        have hneg : -1.5 / y = -(1.5 / y) := by ring
        linarith [log_inv_1465_lo])
    have hm_B2 := mono_of_xlog (a := 48) (b := k) (A := 0)
      (B := 0.293 * (Real.log (1 / 0.1465) - 1)) (C := -0.5) (D := 0) (by norm_num) hk
      (fun y hy => by
        have hy48 : 48 ≤ y := le_of_lt hy.1
        have hdiv : 0.5 / y ≤ 0.5 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy48
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith [log_inv_1465_lo])
    unfold fII_AQ fII_B2
    rw [hrat]
    exact ⟨by linarith [log_two_hi, log_inv_1465_lo, hlog48_hi, hlog4_hi, hlog15_hi],
           by linarith [log_two_hi, log_inv_1465_lo, hlog48_hi, hlog4_hi, hlog15_hi]⟩
  exact ⟨fII_AQ_concave (by linarith) (by norm_num) (by linarith) hm_lo hm_hi hlo.1 hhi.1,
         fII_B2_concave (by linarith) (by norm_num) (by linarith) hm_lo hm_hi hlo.2 hhi.2⟩

-- 2. m_hi = 0.07325 * k * l for l ≥ 5 outside finite boxes
lemma branch2b_mhi_II {k l : ℝ}
    (hreg : (5 ≤ l ∧ l ≤ 7 ∧ 48 ≤ k) ∨ (8 ≤ l ∧ l ≤ 16 ∧ 34 ≤ k) ∨
      (17 ≤ l ∧ l ≤ 24 ∧ 26 ≤ k) ∨ (25 ≤ l ∧ l + 1 ≤ k)) :
    0 ≤ fII_AQ k l (0.07325 * k * l) ∧ 0 ≤ fII_B2 k l (0.07325 * k * l) := by
  have hl5 : 5 ≤ l := by rcases hreg with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> linarith
  have hk26 : 26 ≤ k := by rcases hreg with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h1, h2⟩ <;> linarith
  have hlk : l ≤ k := by rcases hreg with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h⟩ <;> linarith
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < l := by linarith
  have hlog12_lo : (2.484 : ℝ) < Real.log 12 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo_t]
  have hlogm_le : Real.log (0.07325 * k * l) ≤ Real.log k + Real.log l - 2.484 := by
    have h1 : 0.07325 * k * l ≤ k * l / 12 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hk0.ne' hl0.ne'] at h2
    linarith
  have hrat : k * l / (2 * (0.07325 * k * l)) = 1 / 0.1465 := by field_simp; ring
  have hcommon : 0 ≤ l * (0.06735 * k - 0.6932) - 5.24 - 1.5 * Real.log k - 0.5 * Real.log l := by
    have hlog48_hi : Real.log 48 < (3.873 : ℝ) := by
      rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; linarith [log_two_hi, log_three_hi_t]
    have hlog34_hi : Real.log 34 < (3.53 : ℝ) := by
      rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_hi, log_seventeen_hi]
    have hlog26_hi : Real.log 26 < (3.261 : ℝ) := by
      rw [show (26 : ℝ) = 2 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_hi, log_thirteen_hi]
    have hlog8_hi : Real.log 8 < (2.08 : ℝ) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
    have hlog25_hi : Real.log 25 < (3.221 : ℝ) := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_five_hi]
    have hk_mono : ∀ k0 : ℝ, 26 ≤ k0 → k0 ≤ k →
        0.06735 * l * k0 - 1.5 * Real.log k0 ≤ 0.06735 * l * k - 1.5 * Real.log k := by
      intro k0 hk0' hle
      have hm := mono_of_xlog (a := k0) (b := k) (A := 0) (B := 0.06735 * l) (C := -1.5) (D := 0)
        (by linarith) hle (fun y hy => by
          have hy26 : 26 ≤ y := by linarith [hy.1]
          have hdiv : 1.5 / y ≤ 1.5 / 26 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy26
          have hneg : -1.5 / y = -(1.5 / y) := by ring
          linarith)
      linarith
    have hl_mono : ∀ k0 l0 : ℝ, 26 ≤ k0 → 5 ≤ l0 → l0 ≤ l →
        (0.06735 * k0 - 0.6932) * l0 - 0.5 * Real.log l0 ≤
          (0.06735 * k0 - 0.6932) * l - 0.5 * Real.log l := by
      intro k0 l0 hk0' hl0' hle
      have hm := mono_of_xlog (a := l0) (b := l) (A := 0) (B := 0.06735 * k0 - 0.6932) (C := -0.5) (D := 0)
        (by linarith) hle (fun y hy => by
          have hy5 : 5 ≤ y := by linarith [hy.1]
          have hdiv : 0.5 / y ≤ 0.5 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy5
          have hneg : -0.5 / y = -(0.5 / y) := by ring
          linarith)
      linarith
    rcases hreg with ⟨hl5', _, hk48⟩ | ⟨hl8, _, hk34⟩ | ⟨hl17, _, hk26'⟩ | ⟨hl25, _⟩
    · have hm1 := hk_mono 48 (by norm_num) hk48
      have hm2 := hl_mono 48 5 (by norm_num) le_rfl hl5'
      linarith [hlog48_hi, log_five_hi]
    · have hm1 := hk_mono 34 (by norm_num) hk34
      have hm2 := hl_mono 34 8 (by norm_num) (by norm_num) hl8
      linarith [hlog34_hi, hlog8_hi]
    · have hm1 := hk_mono 26 le_rfl hk26'
      have hm2 := hl_mono 26 17 le_rfl (by norm_num) hl17
      linarith [hlog26_hi, log_seventeen_hi]
    · have hm1 := hk_mono 26 le_rfl hk26
      have hm2 := hl_mono 26 25 le_rfl (by norm_num) hl25
      linarith [hlog26_hi, hlog25_hi]
  have hterm1 : 0.06735 * k * l ≤ (0.07325 * k * l) * (Real.log (1 / 0.1465) - 1) := by
    have h1 := mul_le_mul_of_nonneg_left (show (0.9195 : ℝ) ≤ Real.log (1 / 0.1465) - 1 by linarith [log_inv_1465_lo])
      (by positivity : 0 ≤ 0.07325 * k * l)
    nlinarith
  have hloglk : Real.log l ≤ Real.log k := Real.log_le_log hl0 hlk
  have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have h2l : l * Real.log 2 ≤ 0.6932 * l := by
    have := mul_le_mul_of_nonneg_left (le_of_lt log_two_hi) (le_of_lt hl0); linarith
  have hbon : 0 ≤ 3.4 * (0.07325 * k * l) / l := by positivity
  unfold fII_AQ fII_B2
  rw [hrat]
  exact ⟨by linarith, by linarith⟩

-- 3. m_mid = k / 8 for (l = 5, k ≥ 48) or (l ≥ 6, k ≥ 7*l + 8)
lemma branch2b_mmid_II {k l : ℝ} (hreg : (l = 5 ∧ 48 ≤ k) ∨ (6 ≤ l ∧ 7 * l + 8 ≤ k)) :
    0 ≤ fII_AQ k l (k / 8) ∧ 0 ≤ fII_B2 k l (k / 8) := by
  have hl5 : 5 ≤ l := by rcases hreg with ⟨rfl, _⟩ | ⟨h, _⟩ <;> linarith
  have hk48 : 48 ≤ k := by rcases hreg with ⟨_, h⟩ | ⟨h1, h2⟩ <;> linarith
  have hlog20_lo : (2.995 : ℝ) < Real.log 20 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_five_lo]
  have hlog4l_lo : (2.995 : ℝ) < Real.log (4 * l) :=
    lt_of_lt_of_le hlog20_lo (Real.log_le_log (by norm_num) (by linarith))
  have hk_mono : ∀ k0 : ℝ, 48 ≤ k0 → k0 ≤ k →
      fII_AQ k0 l (k0 / 8) ≤ fII_AQ k l (k / 8) ∧ fII_B2 k0 l (k0 / 8) ≤ fII_B2 k l (k / 8) := by
    intro k0 hk0 hle
    have hrat0 : k0 * l / (2 * (k0 / 8)) = 4 * l := by field_simp; ring
    have hrat1 : k * l / (2 * (k / 8)) = 4 * l := by field_simp; ring
    have hlog8_0 : Real.log (k0 / 8) = Real.log k0 - 3 * Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hlog8_1 : Real.log (k / 8) = Real.log k - 3 * Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hm_AQ := mono_of_xlog (a := k0) (b := k) (A := 0)
      (B := (Real.log (4 * l) - 1) / 8 + 3.4 / (8 * l)) (C := -1.5) (D := 0) (by linarith) hle
      (fun y hy => by
        have hy48 : 48 ≤ y := by linarith [hy.1]
        have hdiv : 1.5 / y ≤ 1.5 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy48
        have hneg : -1.5 / y = -(1.5 / y) := by ring
        have hbon : 0 ≤ 3.4 / (8 * l) := by positivity
        linarith)
    have hm_B2 := mono_of_xlog (a := k0) (b := k) (A := 0)
      (B := (Real.log (4 * l) - 1) / 8) (C := -0.5) (D := 0) (by linarith) hle
      (fun y hy => by
        have hy48 : 48 ≤ y := by linarith [hy.1]
        have hdiv : 0.5 / y ≤ 0.5 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy48
        have hneg : -0.5 / y = -(0.5 / y) := by ring
        linarith)
    unfold fII_AQ fII_B2
    rw [hrat0, hrat1, hlog8_0, hlog8_1]
    have h34_0 : 3.4 * (k0 / 8) / l = 3.4 / (8 * l) * k0 := by ring
    have h34_1 : 3.4 * (k / 8) / l = 3.4 / (8 * l) * k := by ring
    exact ⟨by linarith, by linarith⟩
  rcases hreg with ⟨rfl, hk⟩ | ⟨hl6, hk⟩
  · have hm := hk_mono 48 le_rfl hk
    have hlog48_hi : Real.log 48 < (3.873 : ℝ) := by
      rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; linarith [log_two_hi, log_three_hi_t]
    have hlog6_hi : Real.log 6 < (1.793 : ℝ) := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_hi, log_three_hi_t]
    have hbase : 0 ≤ fII_AQ 48 5 (48 / 8) ∧ 0 ≤ fII_B2 48 5 (48 / 8) := by
      unfold fII_AQ fII_B2
      rw [show (48 : ℝ) * 5 / (2 * (48 / 8)) = 20 by norm_num, show (48 : ℝ) / 8 = 6 by norm_num]
      exact ⟨by linarith [hlog20_lo, log_two_hi, hlog48_hi, log_five_hi, hlog6_hi],
             by linarith [hlog20_lo, log_two_hi, hlog48_hi, log_five_hi, hlog6_hi]⟩
    exact ⟨le_trans hbase.1 hm.1, le_trans hbase.2 hm.2⟩
  · have hm := hk_mono (7 * l + 8) (by linarith) hk
    have hlog6_lo : (1.791 : ℝ) < Real.log 6 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_lo, log_three_lo_t]
    have hlog6_hi : Real.log 6 < (1.793 : ℝ) := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_hi, log_three_hi_t]
    have hlogk_le : Real.log (7 * l + 8) ≤ 2 * Real.log 3 + Real.log l := by
      have h1 : 7 * l + 8 ≤ 9 * l := by linarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) (by linarith), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow] at h2
      push_cast at h2; linarith
    have hlogm_le : Real.log ((7 * l + 8) / 8) ≤ 2 * Real.log 3 + Real.log l - 3 * Real.log 2 := by
      have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      rw [Real.log_div (by linarith) (by norm_num), h8]
      linarith
    have hlog4l : Real.log (4 * l) = 2 * Real.log 2 + Real.log l := by
      rw [Real.log_mul (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hrat : (7 * l + 8) * l / (2 * ((7 * l + 8) / 8)) = 4 * l := by field_simp; ring
    have hbon : 2.975 ≤ 3.4 * ((7 * l + 8) / 8) / l := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hmono_AQ := mono_of_xlog (a := 6) (b := l) (A := 7 / 8)
      (B := (7 / 8) * (2 * Real.log 2 - 1) - Real.log 2) (C := -0.75) (D := 0) (by norm_num) hl6
      (fun y hy => by
        have hy6 : 6 ≤ y := le_of_lt hy.1
        have hly : (1.791 : ℝ) < Real.log y := lt_of_lt_of_le hlog6_lo (Real.log_le_log (by norm_num) hy6)
        have hdiv : 0.75 / y ≤ 0.75 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy6
        have hneg : -0.75 / y = -(0.75 / y) := by ring
        linarith [log_two_lo, log_two_hi])
    have hmono_B2 := mono_of_xlog (a := 6) (b := l) (A := 7 / 8)
      (B := (7 / 8) * (2 * Real.log 2 - 1) - Real.log 2) (C := -0.25) (D := 0) (by norm_num) hl6
      (fun y hy => by
        have hy6 : 6 ≤ y := le_of_lt hy.1
        have hly : (1.791 : ℝ) < Real.log y := lt_of_lt_of_le hlog6_lo (Real.log_le_log (by norm_num) hy6)
        have hdiv : 0.25 / y ≤ 0.25 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy6
        have hneg : -0.25 / y = -(0.25 / y) := by ring
        linarith [log_two_lo, log_two_hi])
    have hbase : 0 ≤ fII_AQ (7 * l + 8) l ((7 * l + 8) / 8) ∧ 0 ≤ fII_B2 (7 * l + 8) l ((7 * l + 8) / 8) := by
      unfold fII_AQ fII_B2
      rw [hrat, hlog4l]
      exact ⟨by linarith [log_two_lo, log_two_hi, log_three_hi_t, hlog6_lo, hlog6_hi],
             by linarith [log_two_lo, log_two_hi, log_three_hi_t, hlog6_lo, hlog6_hi]⟩
    exact ⟨le_trans hbase.1 hm.1, le_trans hbase.2 hm.2⟩

-- 4. Concavity helper for constant m0 on a box l ∈ [lo, hi] at fixed k0
lemma fII_box_const_m0 {k0 l lo hi m0 : ℝ}
    (hk0 : 0 < k0) (hlo_pos : 0 < lo) (hlo : lo ≤ l) (hhi : l ≤ hi) (hm0 : 4 ≤ m0)
    (hAQ_lo : 0 ≤ m0 * (Real.log (k0 * lo / (2 * m0)) - 1) - lo * Real.log 2 + 3.4 * m0 / hi -
        (5.86 + 1.25 * Real.log k0 + 0.25 * Real.log lo + 0.25 * Real.log m0))
    (hAQ_hi : 0 ≤ m0 * (Real.log (k0 * hi / (2 * m0)) - 1) - hi * Real.log 2 + 3.4 * m0 / hi -
        (5.86 + 1.25 * Real.log k0 + 0.25 * Real.log hi + 0.25 * Real.log m0))
    (hB2_lo : 0 ≤ fII_B2 k0 lo m0) (hB2_hi : 0 ≤ fII_B2 k0 hi m0) :
    0 ≤ fII_AQ k0 l m0 ∧ 0 ≤ fII_B2 k0 l m0 := by
  have hAQ : 0 ≤ fII_AQ k0 l m0 := by
    have hbon : 3.4 * m0 / hi ≤ 3.4 * m0 / l :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hhi
    have hconc := nonneg_of_xlog_concave (a := lo) (b := hi) (x := l)
      (A := 0) (B := -Real.log 2) (C := m0 - 0.25)
      (D := m0 * (Real.log (k0 / (2 * m0)) - 1) + 3.4 * m0 / hi - 5.86 - 1.25 * Real.log k0 - 0.25 * Real.log m0)
      hlo_pos hlo hhi (fun _ _ => by linarith)
      (by
        rw [show k0 * lo / (2 * m0) = lo * (k0 / (2 * m0)) by ring,
          Real.log_mul hlo_pos.ne' (by positivity)] at hAQ_lo
        linarith)
      (by
        rw [show k0 * hi / (2 * m0) = hi * (k0 / (2 * m0)) by ring,
          Real.log_mul (by linarith) (by positivity)] at hAQ_hi
        linarith)
    unfold fII_AQ
    rw [show k0 * l / (2 * m0) = l * (k0 / (2 * m0)) by ring,
      Real.log_mul (by linarith) (by positivity)]
    linarith
  have hB2 : 0 ≤ fII_B2 k0 l m0 := by
    have hconc := nonneg_of_xlog_concave (a := lo) (b := hi) (x := l)
      (A := 0) (B := -Real.log 2) (C := m0 - 0.75)
      (D := m0 * (Real.log (k0 / (2 * m0)) - 1) - 5.80 - 0.25 * Real.log k0 - 0.25 * Real.log m0)
      hlo_pos hlo hhi (fun _ _ => by linarith)
      (by
        unfold fII_B2 at hB2_lo
        rw [show k0 * lo / (2 * m0) = lo * (k0 / (2 * m0)) by ring,
          Real.log_mul hlo_pos.ne' (by positivity)] at hB2_lo
        linarith)
      (by
        unfold fII_B2 at hB2_hi
        rw [show k0 * hi / (2 * m0) = hi * (k0 / (2 * m0)) by ring,
          Real.log_mul (by linarith) (by positivity)] at hB2_hi
        linarith)
    unfold fII_B2
    rw [show k0 * l / (2 * m0) = l * (k0 / (2 * m0)) by ring,
      Real.log_mul (by linarith) (by positivity)]
    linarith
  exact ⟨hAQ, hB2⟩

-- 5. Specific box checks for Branch 2b Interval II lower endpoint (l ∈ [6, 24] and l ≥ 25)
lemma branch2b_II_boxes_A {k l : ℝ}
    (hcase : (l = 6 ∧ 48 ≤ k) ∨ (l = 7 ∧ 48 ≤ k) ∨ (8 ≤ l ∧ l ≤ 9 ∧ 34 ≤ k) ∨ (10 ≤ l ∧ l ≤ 12 ∧ 34 ≤ k)) :
    ∃ m0 : ℝ, 4 ≤ m0 ∧
      ((l = 6 → m0 = 7) ∧ (l = 7 → m0 = 8) ∧ (8 ≤ l ∧ l ≤ 9 → m0 = 8) ∧ (10 ≤ l ∧ l ≤ 12 → m0 = 9)) ∧
      0 ≤ fII_AQ k l m0 ∧ 0 ≤ fII_B2 k l m0 := by
  have hlog48_lo : (3.870 : ℝ) < Real.log 48 := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo_t]
  have hlog48_hi : Real.log 48 < (3.873 : ℝ) := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog34_lo : (3.525 : ℝ) < Real.log 34 := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lo, log_seventeen_lo]
  have hlog34_hi : Real.log 34 < (3.53 : ℝ) := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_seventeen_hi]
  have hlog6_lo : (1.791 : ℝ) < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lo, log_three_lo_t]
  have hlog6_hi : Real.log 6 < (1.793 : ℝ) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_three_hi_t]
  have hlog8_lo : (2.079 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lo]
  have hlog8_hi : Real.log 8 < (2.08 : ℝ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog9_lo : (2.196 : ℝ) < Real.log 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_three_lo_t]
  have hlog9_hi : Real.log 9 < (2.198 : ℝ) := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_three_hi_t]
  have hlog10_lo : (2.302 : ℝ) < Real.log 10 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lo, log_five_lo]
  have hlog10_hi : Real.log 10 < (2.304 : ℝ) := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_five_hi]
  have hlog12_lo : (2.484 : ℝ) < Real.log 12 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo_t]
  have hlog12_hi : Real.log 12 < (2.486 : ℝ) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  rcases hcase with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨hl8, hl9, hk⟩ | ⟨hl10, hl12, hk⟩
  · refine ⟨7, by norm_num, ⟨fun _ => rfl, fun h => by linarith, fun h => by linarith, fun h => by linarith⟩, ?_⟩
    have hbase : 0 ≤ fII_AQ 48 6 7 ∧ 0 ≤ fII_B2 48 6 7 := by
      unfold fII_AQ fII_B2
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      exact ⟨by linarith [hlog48_lo, hlog48_hi, hlog6_lo, hlog6_hi, log_two_hi, log_seven_hi],
             by linarith [hlog48_lo, hlog48_hi, hlog6_lo, hlog6_hi, log_two_hi, log_seven_hi]⟩
    exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by norm_num) hk (by norm_num) (by norm_num)),
           le_trans hbase.2 (fII_B2_mono_k (by norm_num) hk (by norm_num) (by norm_num))⟩
  · refine ⟨8, by norm_num, ⟨fun h => by linarith, fun _ => rfl, fun h => by linarith, fun h => by linarith⟩, ?_⟩
    have hbase : 0 ≤ fII_AQ 48 7 8 ∧ 0 ≤ fII_B2 48 7 8 := by
      unfold fII_AQ fII_B2
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      exact ⟨by linarith [hlog48_lo, hlog48_hi, log_seven_lo, log_seven_hi, log_two_hi, hlog8_hi],
             by linarith [hlog48_lo, hlog48_hi, log_seven_lo, log_seven_hi, log_two_hi, hlog8_hi]⟩
    exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by norm_num) hk (by norm_num) (by norm_num)),
           le_trans hbase.2 (fII_B2_mono_k (by norm_num) hk (by norm_num) (by norm_num))⟩
  · refine ⟨8, by norm_num, ⟨fun h => by linarith, fun h => by linarith, fun _ => rfl, fun h => by linarith⟩, ?_⟩
    have hbase := fII_box_const_m0 (k0 := 34) (l := l) (lo := 8) (hi := 9) (m0 := 8)
      (by norm_num) (by norm_num) hl8 hl9 (by norm_num)
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog8_lo, hlog8_hi, log_two_hi])
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog9_lo, hlog9_hi, hlog8_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog8_lo, hlog8_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog9_lo, hlog9_hi, hlog8_hi, log_two_hi])
    exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by norm_num) hk (by linarith) (by norm_num)),
           le_trans hbase.2 (fII_B2_mono_k (by norm_num) hk (by linarith) (by norm_num))⟩
  · refine ⟨9, by norm_num, ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith, fun _ => rfl⟩, ?_⟩
    have hbase := fII_box_const_m0 (k0 := 34) (l := l) (lo := 10) (hi := 12) (m0 := 9)
      (by norm_num) (by norm_num) hl10 hl12 (by norm_num)
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog10_lo, hlog10_hi, hlog9_hi, log_two_hi])
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog12_lo, hlog12_hi, hlog9_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog10_lo, hlog10_hi, hlog9_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog12_lo, hlog12_hi, hlog9_hi, log_two_hi])
    exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by norm_num) hk (by linarith) (by norm_num)),
           le_trans hbase.2 (fII_B2_mono_k (by norm_num) hk (by linarith) (by norm_num))⟩

lemma branch2b_II_large_l {k l : ℝ} (hl25 : 25 ≤ l) (hlk : l + 1 ≤ k) :
    0 ≤ fII_AQ k l (l / 2 + 1) ∧ 0 ≤ fII_B2 k l (l / 2 + 1) := by
  have hlog25_lo : (3.218 : ℝ) < Real.log 25 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_five_lo]
  have hlog25_hi : Real.log 25 < (3.221 : ℝ) := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_five_hi]
  have hbase : 0 ≤ fII_AQ (l + 1) l (l / 2 + 1) ∧ 0 ≤ fII_B2 (l + 1) l (l / 2 + 1) := by
    have hrat_ge : l * (26 / 27) ≤ (l + 1) * l / (2 * (l / 2 + 1)) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hlog_rat : Real.log l - 0.04 ≤ Real.log ((l + 1) * l / (2 * (l / 2 + 1))) := by
      have h1 := Real.log_le_log (by positivity) hrat_ge
      rw [Real.log_mul (by linarith) (by norm_num),
        show (26 / 27 : ℝ) = 1 / (1 + 1 / 26) by norm_num,
        Real.log_div one_ne_zero (by norm_num), Real.log_one] at h1
      have hle := log_one_add_le (x := (1 / 26 : ℝ)) (by norm_num)
      linarith
    have hlog_l1 : Real.log (l + 1) ≤ Real.log l + 0.04 := by
      have h1 : l + 1 = l * (1 + 1 / l) := by field_simp
      rw [h1, Real.log_mul (by linarith) (by positivity)]
      have hle := log_one_add_le (x := 1 / l) (by linarith [show (0 : ℝ) ≤ 1 / l by positivity])
      have hinv : 1 / l ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hl25
      linarith
    have hlog_m0 : Real.log (l / 2 + 1) ≤ Real.log l := Real.log_le_log (by linarith) (by linarith)
    have hbon : 1.7 ≤ 3.4 * (l / 2 + 1) / l := by rw [le_div_iff₀ (by linarith)]; linarith
    have hterm1 : (l / 2 + 1) * (Real.log l - 1.04) ≤
        (l / 2 + 1) * (Real.log ((l + 1) * l / (2 * (l / 2 + 1))) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2l : l * Real.log 2 ≤ 0.6932 * l := by
      have := mul_le_mul_of_nonneg_left (le_of_lt log_two_hi) (by linarith : 0 ≤ l); linarith
    have hmono_AQ := mono_of_xlog (a := 25) (b := l) (A := 0.5) (B := -1.2132) (C := -0.75) (D := 0)
      (by norm_num) hl25 (fun y hy => by
        have hy25 : 25 ≤ y := le_of_lt hy.1
        have hly : (3.218 : ℝ) < Real.log y := lt_of_lt_of_le hlog25_lo (Real.log_le_log (by norm_num) hy25)
        have hdiv : 0.75 / y ≤ 0.75 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy25
        have hneg : -0.75 / y = -(0.75 / y) := by ring
        linarith)
    have hmono_B2 := mono_of_xlog (a := 25) (b := l) (A := 0.5) (B := -1.2132) (C := -0.25) (D := 0)
      (by norm_num) hl25 (fun y hy => by
        have hy25 : 25 ≤ y := le_of_lt hy.1
        have hly : (3.218 : ℝ) < Real.log y := lt_of_lt_of_le hlog25_lo (Real.log_le_log (by norm_num) hy25)
        have hdiv : 0.25 / y ≤ 0.25 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy25
        have hneg : -0.25 / y = -(0.25 / y) := by ring
        linarith)
    unfold fII_AQ fII_B2
    exact ⟨by linarith [hlog25_lo, hlog25_hi], by linarith [hlog25_lo, hlog25_hi]⟩
  exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by linarith) hlk (by linarith) (by linarith)),
         le_trans hbase.2 (fII_B2_mono_k (by linarith) hlk (by linarith) (by linarith))⟩

lemma branch2b_II_boxes_B {k l : ℝ}
    (hcase : (13 ≤ l ∧ l ≤ 16 ∧ 34 ≤ k) ∨ (17 ≤ l ∧ l ≤ 20 ∧ 26 ≤ k) ∨
      (21 ≤ l ∧ l ≤ 24 ∧ 26 ≤ k) ∨ (25 ≤ l ∧ l + 1 ≤ k)) :
    ∃ m0 : ℝ, 4 ≤ m0 ∧
      ((13 ≤ l ∧ l ≤ 16 → m0 = 11) ∧ (17 ≤ l ∧ l ≤ 20 → m0 = 12) ∧
        (21 ≤ l ∧ l ≤ 24 → m0 = 13) ∧ (25 ≤ l → m0 = l / 2 + 1)) ∧
      0 ≤ fII_AQ k l m0 ∧ 0 ≤ fII_B2 k l m0 := by
  have hlog34_lo : (3.525 : ℝ) < Real.log 34 := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lo, log_seventeen_lo]
  have hlog34_hi : Real.log 34 < (3.53 : ℝ) := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_seventeen_hi]
  have hlog26_lo : (3.257 : ℝ) < Real.log 26 := by
    rw [show (26 : ℝ) = 2 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lo, log_thirteen_lo]
  have hlog26_hi : Real.log 26 < (3.261 : ℝ) := by
    rw [show (26 : ℝ) = 2 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_hi, log_thirteen_hi]
  have hlog12_hi : Real.log 12 < (2.486 : ℝ) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  have hlog16_lo : (2.772 : ℝ) < Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lo]
  have hlog16_hi : Real.log 16 < (2.773 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith [log_two_hi]
  have hlog20_lo : (2.995 : ℝ) < Real.log 20 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_five_lo]
  have hlog20_hi : Real.log 20 < (2.997 : ℝ) := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_five_hi]
  have hlog21_lo : (3.043 : ℝ) < Real.log 21 := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_three_lo_t, log_seven_lo]
  have hlog21_hi : Real.log 21 < (3.048 : ℝ) := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_three_hi_t, log_seven_hi]
  have hlog24_lo : (3.177 : ℝ) < Real.log 24 := by
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_lo, log_three_lo_t]
  have hlog24_hi : Real.log 24 < (3.179 : ℝ) := by
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [log_two_hi, log_three_hi_t]
  rcases hcase with ⟨hl13, hl16, hk⟩ | ⟨hl17, hl20, hk⟩ | ⟨hl21, hl24, hk⟩ | ⟨hl25, hlk⟩
  · refine ⟨11, by norm_num, ⟨fun _ => rfl, fun h => by linarith, fun h => by linarith, fun h => by linarith⟩, ?_⟩
    have hbase := fII_box_const_m0 (k0 := 34) (l := l) (lo := 13) (hi := 16) (m0 := 11)
      (by norm_num) (by norm_num) hl13 hl16 (by norm_num)
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, log_thirteen_lo, log_thirteen_hi, log_eleven_hi, log_two_hi])
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog16_lo, hlog16_hi, log_eleven_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, log_thirteen_lo, log_thirteen_hi, log_eleven_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog34_lo, hlog34_hi, hlog16_lo, hlog16_hi, log_eleven_hi, log_two_hi])
    exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by norm_num) hk (by linarith) (by norm_num)),
           le_trans hbase.2 (fII_B2_mono_k (by norm_num) hk (by linarith) (by norm_num))⟩
  · refine ⟨12, by norm_num, ⟨fun h => by linarith, fun _ => rfl, fun h => by linarith, fun h => by linarith⟩, ?_⟩
    have hbase := fII_box_const_m0 (k0 := 26) (l := l) (lo := 17) (hi := 20) (m0 := 12)
      (by norm_num) (by norm_num) hl17 hl20 (by norm_num)
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, log_seventeen_lo, log_seventeen_hi, hlog12_hi, log_two_hi])
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, hlog20_lo, hlog20_hi, hlog12_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, log_seventeen_lo, log_seventeen_hi, hlog12_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, hlog20_lo, hlog20_hi, hlog12_hi, log_two_hi])
    exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by norm_num) hk (by linarith) (by norm_num)),
           le_trans hbase.2 (fII_B2_mono_k (by norm_num) hk (by linarith) (by norm_num))⟩
  · refine ⟨13, by norm_num, ⟨fun h => by linarith, fun h => by linarith, fun _ => rfl, fun h => by linarith⟩, ?_⟩
    have hbase := fII_box_const_m0 (k0 := 26) (l := l) (lo := 21) (hi := 24) (m0 := 13)
      (by norm_num) (by norm_num) hl21 hl24 (by norm_num)
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, hlog21_lo, hlog21_hi, log_thirteen_hi, log_two_hi])
      (by rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, hlog24_lo, hlog24_hi, log_thirteen_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, hlog21_lo, hlog21_hi, log_thirteen_hi, log_two_hi])
      (by unfold fII_B2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
          linarith [hlog26_lo, hlog26_hi, hlog24_lo, hlog24_hi, log_thirteen_hi, log_two_hi])
    exact ⟨le_trans hbase.1 (fII_AQ_mono_k (by norm_num) hk (by linarith) (by norm_num)),
           le_trans hbase.2 (fII_B2_mono_k (by norm_num) hk (by linarith) (by norm_num))⟩
  · exact ⟨l / 2 + 1, by linarith, ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith, fun _ => rfl⟩,
      branch2b_II_large_l hl25 hlk⟩

-- Helper: reduce Branch 2b Mode 2 log inequalities to fI / fII
lemma branch2b_mode2_dispatch {k l m : ℕ} (hl : 4 ≤ l) (hk : 18 ≤ k) (hlk : l < k)
    (hm4 : 4 ≤ m) (h4m : 4 * m < k * l)
    (hpc_ge : 1 / (k : ℝ) ≤ 1 / 2 - Real.sqrt (((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) *
      (1 - ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ))))
    (hα_lt : ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) < 0.1465)
    (hf : (8 * m ≤ k → 0 ≤ fI_AQ k l m ∧ 0 ≤ fI_B2 k l m) ∧
          (k < 8 * m → 0 ≤ fII_AQ k l m ∧ 0 ≤ fII_B2 k l m)) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  set N := k * l
  set i := 2 * m
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hNcast : (N : ℝ) = (k : ℝ) * (l : ℝ) := by dsimp [N]; push_cast; ring
  have hicast : (i : ℝ) = 2 * (m : ℝ) := by dsimp [i]; push_cast; ring
  set α : ℝ := (i : ℝ) / (N : ℝ)
  have hα0 : 0 < α := div_pos (by positivity) hNpos
  have hα2 : α ≤ 1 / 2 := by linarith
  set pc : ℝ := 1 / 2 - Real.sqrt (α * (1 - α))
  obtain ⟨hpc0, hpc2, _⟩ := dual_symm (le_of_lt hα0) hα2
  change 0 ≤ pc at hpc0
  change pc ≤ 1 / 2 at hpc2
  -- E5 on α < 0.1465
  have hE5 : (m : ℝ) * (Real.log ((k : ℝ) * (l : ℝ) / (2 * (m : ℝ))) - 1) ≤
      (N : ℝ) / 2 * (binEnt α + binEnt pc - Real.log 2) := by
    have h1 := binEnt_dual_ge hα0 (le_of_lt hα_lt)
    have hinv : 1 / α = (k : ℝ) * (l : ℝ) / (2 * (m : ℝ)) := by
      dsimp only [α]; rw [hNcast, hicast]; field_simp
    rw [hinv] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N : ℝ) / 2)
    have halg : (N : ℝ) / 2 * (α * (Real.log ((k : ℝ) * (l : ℝ) / (2 * (m : ℝ))) - 1)) =
        (m : ℝ) * (Real.log ((k : ℝ) * (l : ℝ) / (2 * (m : ℝ))) - 1) := by
      dsimp only [α]; rw [hicast]; field_simp
    linarith
  -- E3 on pc gives binEnt pc ≤ log 2 - 3.4 * m / N
  have hpc_ent_le : binEnt pc ≤ Real.log 2 - 3.4 * (m : ℝ) / (N : ℝ) := by
    set w := 2 * Real.sqrt (α * (1 - α))
    have hw0 : 0 ≤ w := by dsimp only [w]; positivity
    have hw_sq : w ^ 2 = 4 * α * (1 - α) := by
      dsimp only [w]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hα0) (by linarith))]; ring
    have hw1 : w < 1 := by
      have : w ^ 2 < 1 := by rw [hw_sq]; nlinarith
      nlinarith
    have hE3 := log_two_sub_binEnt_ge hw0 hw1
    have hpc_eq : pc = (1 - w) / 2 := by dsimp only [pc, w]; ring
    rw [← hpc_eq] at hE3
    have h17 : 1.7 * α ≤ w ^ 2 / 2 := by rw [hw_sq]; nlinarith
    have h34 : 1.7 * α = 3.4 * (m : ℝ) / (N : ℝ) := by dsimp only [α]; rw [hicast]; ring
    linarith
  have hAQ_rhs : (m : ℝ) * (Real.log ((k : ℝ) * (l : ℝ) / (2 * (m : ℝ))) - 1) -
      (l : ℝ) * Real.log 2 + 3.4 * (m : ℝ) / (l : ℝ) ≤
      (N : ℝ) / 2 * (binEnt α + binEnt pc - Real.log 2) - (k : ℝ) * binEnt pc +
        ((k - l : ℕ) : ℝ) * Real.log 2 := by
    have hk_ent := mul_le_mul_of_nonneg_left hpc_ent_le (le_of_lt hk_pos)
    have hcancel : (k : ℝ) * (Real.log 2 - 3.4 * (m : ℝ) / (N : ℝ)) =
        (k : ℝ) * Real.log 2 - 3.4 * (m : ℝ) / (l : ℝ) := by rw [hNcast]; field_simp
    rw [Nat.cast_sub (le_of_lt hlk)]
    linarith
  have hB2_rhs : (m : ℝ) * (Real.log ((k : ℝ) * (l : ℝ) / (2 * (m : ℝ))) - 1) - (l : ℝ) * Real.log 2 ≤
      (N : ℝ) / 2 * (binEnt α + binEnt (max pc (1 / (l : ℝ))) - Real.log 2) -
        (l : ℝ) * binEnt (max pc (1 / (l : ℝ))) := by
    have hinvl_half : 1 / (l : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ l))
    have hmax_half : max pc (1 / (l : ℝ)) ≤ 1 / 2 := max_le hpc2 hinvl_half
    have hmono := binEnt_monoOn ⟨hpc0, hpc2⟩ ⟨le_trans hpc0 (le_max_left _ _), hmax_half⟩ (le_max_left _ _)
    have hN2_sub_l : 0 ≤ (N : ℝ) / 2 - (l : ℝ) := by
      rw [hNcast]; have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have := mul_le_mul_of_nonneg_left (le_of_lt hl_pos) (by linarith : (0 : ℝ) ≤ (k : ℝ) / 2 - 1)
      linarith [show (k : ℝ) * (l : ℝ) / 2 - (l : ℝ) = ((k : ℝ) / 2 - 1) * (l : ℝ) by ring]
    have hstep1 := mul_le_mul_of_nonneg_left hmono hN2_sub_l
    have hpc_le_log2 : binEnt pc ≤ Real.log 2 := by
      rw [← binEnt_half]; exact binEnt_monoOn ⟨hpc0, hpc2⟩ ⟨by norm_num, le_rfl⟩ hpc2
    have hstep2 := mul_le_mul_of_nonneg_left hpc_le_log2 (le_of_lt hl_pos)
    linarith
  have hlog_rt4 : Real.log (Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2))) =
      0.25 * Real.log m + 0.25 * Real.log k + 0.25 * Real.log l := by
    rw [hicast, hNcast, show 2 * (m : ℝ) * ((k : ℝ) * (l : ℝ)) / 2 = (m : ℝ) * (k : ℝ) * (l : ℝ) by ring,
      Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hl_pos.ne', Real.log_mul hm_pos.ne' hk_pos.ne']
    ring
  have hlog_k1 : Real.log ((k : ℝ) + 1) ≤ Real.log k + 0.06 := by
    have hkR : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (k : ℝ) + 1 = (k : ℝ) * (1 + 1 / (k : ℝ)) := by field_simp
    rw [h1, Real.log_mul hk_pos.ne' (by positivity)]
    have hle := log_one_add_le (x := 1 / (k : ℝ)) (by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity])
    have hk_inv : 1 / (k : ℝ) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) hkR
    linarith
  by_cases h8m : 8 * m ≤ k
  · obtain ⟨hI_AQ, hI_B2⟩ := hf.1 h8m
    set HI : ℝ := (7 / 2 : ℝ) * ((m : ℝ) / (k : ℝ)) ^ 2
    have hHI_pos : 0 < HI := by dsimp only [HI]; positivity
    have hH_le := branch2b_H_interval_I hl hlk hm4 h8m
    refine main_mode2_entropy (by omega) hlk (by omega) h4m hpc_ge HI hHI_pos hH_le ?_ ?_
    · dsimp only
      have hkm : Real.log ((k : ℝ) ^ 2 / (m : ℝ) ^ 2) = 2 * Real.log k - 2 * Real.log m := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
      have hpen : Real.log (9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / HI) ≤
          1.01 + 3.25 * Real.log k + 0.25 * Real.log l - 1.75 * Real.log m := by
        have hrew : 9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / HI =
            (18 / 7 : ℝ) * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) *
              ((k : ℝ) ^ 2 / (m : ℝ) ^ 2) := by dsimp only [HI]; field_simp; ring
        rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), hkm, hlog_rt4]
        linarith [log_18_div_7_le, hlog_k1]
      unfold fI_AQ at hI_AQ
      linarith
    · dsimp only
      have hkm : Real.log ((k : ℝ) ^ 2 / (m : ℝ) ^ 2) = 2 * Real.log k - 2 * Real.log m := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
      have hpen : Real.log (9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / HI) ≤
          0.95 + 2.25 * Real.log k + 0.75 * Real.log l - 1.75 * Real.log m := by
        have hrew : 9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / HI =
            (18 / 7 : ℝ) * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) *
              ((k : ℝ) ^ 2 / (m : ℝ) ^ 2) := by dsimp only [HI]; field_simp; ring
        rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), hkm,
          Real.log_sqrt (Nat.cast_nonneg l), hlog_rt4]
        linarith [log_18_div_7_le]
      unfold fI_B2 at hI_B2
      linarith
  · have h8m_gt : k < 8 * m := Nat.lt_of_not_ge h8m
    obtain ⟨hII_AQ, hII_B2⟩ := hf.2 h8m_gt
    have h8m_le_N : 8 * m ≤ N := by
      have h1 : (2 * m : ℝ) < 0.1465 * (N : ℝ) := by
        have := (div_lt_iff₀ hNpos).mp hα_lt; rw [hicast] at this; linarith
      have h2 : (8 * m : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast le_of_lt h2
    have hH_le := branch2b_H_interval_II hl hlk hm4 h8m_gt h8m_le_N
    refine main_mode2_entropy (by omega) hlk (by omega) h4m hpc_ge (7 / 256) (by norm_num) hH_le ?_ ?_
    · dsimp only
      have hpen : Real.log (9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (7 / 256)) ≤
          5.86 + 1.25 * Real.log k + 0.25 * Real.log l + 0.25 * Real.log m := by
        have hrew : 9 * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (7 / 256) =
            (2304 / 7 : ℝ) * ((k : ℝ) + 1) * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) := by ring
        rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          hlog_rt4]
        linarith [log_2304_div_7_le, hlog_k1]
      unfold fII_AQ at hII_AQ
      linarith
    · dsimp only
      have hpen : Real.log (9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (7 / 256)) ≤
          5.80 + 0.25 * Real.log k + 0.75 * Real.log l + 0.25 * Real.log m := by
        have hrew : 9 * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) / (7 / 256) =
            (2304 / 7 : ℝ) * Real.sqrt l * Real.sqrt (Real.sqrt ((i : ℝ) * (N : ℝ) / 2)) := by ring
        rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_sqrt (Nat.cast_nonneg l), hlog_rt4]
        linarith [log_2304_div_7_le]
      unfold fII_B2 at hII_B2
      linarith

-- Pure-ℕ arithmetic lower bounds on m from k * l < (m - 1) * (k + l - 1)
lemma not_regime0_m_ge {k l m c : ℕ} (hl : 1 ≤ l) (hk : c ≤ k) (hlc : c ≤ l)
    (hprod : c * c ≤ c + (k - c) * (l - c))
    (hnot0 : k * l < (m - 1) * (k + l - 1)) : c + 2 ≤ m := by
  by_contra hlt
  have hm_le : m - 1 ≤ c := by omega
  have h1 : (m - 1) * (k + l - 1) ≤ c * (k + l - 1) := Nat.mul_le_mul_right _ hm_le
  have h2 : c * (k + l - 1) ≤ k * l := by
    zify [hk, hlc, show 1 ≤ k + l by omega] at hprod ⊢
    nlinarith
  omega

lemma branch2b_interval_I_ok {k l m : ℕ} (hl5 : 5 ≤ l) (hk : 18 ≤ k) (hlk : l < k)
    (hreg5 : (5 ≤ l ∧ l ≤ 7 ∧ 48 ≤ k) ∨ (8 ≤ l ∧ l ≤ 16 ∧ 34 ≤ k) ∨
      (17 ≤ l ∧ l ≤ 24 ∧ 26 ≤ k) ∨ (25 ≤ l ∧ l + 1 ≤ k))
    (hnot0 : k * l < (m - 1) * (k + l - 1)) (h8m : 8 * m ≤ k) :
    0 ≤ fI_AQ k l m ∧ 0 ≤ fI_B2 k l m := by
  have h8mR : (m : ℝ) ≤ (k : ℝ) / 8 := by
    have h8 : (8 * m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h8m
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  by_cases hl5_eq : l = 5
  · subst hl5_eq
    have hk48 : 48 ≤ k := by rcases hreg5 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
    have hm6 : 6 ≤ m := not_regime0_m_ge (c := 4) (by omega) (by omega) (by omega)
      (by have : 44 * 1 ≤ (k - 4) * (5 - 4) := Nat.mul_le_mul (by omega) le_rfl; omega) hnot0
    have hmid_II := branch2b_mmid_II (k := k) (l := 5) (Or.inl ⟨rfl, by exact_mod_cast hk48⟩)
    have hmid_I := fII_le_fI_at_k8 (k := k) (l := 5) hk_pos
    have h48_II := branch2b_mmid_II (k := 48) (l := 5) (Or.inl ⟨rfl, le_rfl⟩)
    have h48_I := fII_le_fI_at_k8 (k := 48) (l := 5) (by norm_num)
    have h6_I_AQ : 0 ≤ fI_AQ k 5 6 :=
      le_trans (le_trans h48_II.1 (by simpa [show (48 : ℝ) / 8 = 6 by norm_num] using h48_I.1))
        (fI_AQ_mono_k (by norm_num) (by exact_mod_cast hk48) (by norm_num) (by norm_num))
    have h6_I_B2 : 0 ≤ fI_B2 k 5 6 :=
      le_trans (le_trans h48_II.2 (by simpa [show (48 : ℝ) / 8 = 6 by norm_num] using h48_I.2))
        (fI_B2_mono_k (by norm_num) (by exact_mod_cast hk48) (by norm_num) (by norm_num))
    exact ⟨fI_AQ_concave hk_pos (by norm_num) (by norm_num) (by exact_mod_cast hm6) h8mR h6_I_AQ (le_trans hmid_II.1 hmid_I.1),
           fI_B2_concave hk_pos (by norm_num) (by norm_num) (by exact_mod_cast hm6) h8mR h6_I_B2 (le_trans hmid_II.2 hmid_I.2)⟩
  · have hl6 : 6 ≤ l := by omega
    have hk_ge_7l8 : 7 * l + 8 ≤ k := by
      by_contra hlt
      have hk_le : k ≤ 7 * l + 7 := by omega
      have h1 : 8 * (m - 1) ≤ k - 8 := by omega
      have h2 : 8 * (m - 1) * (k + l - 1) ≤ (k - 8) * (k + l - 1) := Nat.mul_le_mul_right _ h1
      have h3 : 8 * (k * l) < 8 * ((m - 1) * (k + l - 1)) := Nat.mul_lt_mul_of_pos_left hnot0 (by norm_num)
      have h4 : 8 * (k * l) < (k - 8) * (k + l - 1) := by
        linarith [show 8 * ((m - 1) * (k + l - 1)) = 8 * (m - 1) * (k + l - 1) by ring]
      zify [show 8 ≤ k by omega, show 1 ≤ k + l by omega] at h4
      have hk_leZ : (k : ℤ) ≤ 7 * (l : ℤ) + 7 := by exact_mod_cast hk_le
      have hlZ : (6 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl6
      have hkZ : (18 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      nlinarith
    have hm_ge_lo : (7 / 8 : ℝ) * (l : ℝ) + 1 ≤ (m : ℝ) := by
      have hnot0R : ((k : ℝ) * (l : ℝ)) < ((m : ℝ) - 1) * ((k : ℝ) + (l : ℝ) - 1) := by
        have hm1' : 1 ≤ m := by
          by_contra h
          have hm0 : m = 0 := by omega
          rw [hm0] at hnot0
          simp at hnot0
        have h' : ((k * l : ℕ) : ℝ) < (((m - 1) * (k + l - 1) : ℕ) : ℝ) := by exact_mod_cast hnot0
        push_cast [Nat.cast_sub hm1', Nat.cast_sub (by omega : 1 ≤ k + l)] at h'
        linarith
      have h7l : 7 * (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 7 * l ≤ k)
      have h1 : (7 / 8 : ℝ) * (l : ℝ) * ((k : ℝ) + (l : ℝ)) ≤ (k : ℝ) * (l : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (show 7 * ((k : ℝ) + (l : ℝ)) ≤ 8 * (k : ℝ) by linarith)
          (by positivity : (0 : ℝ) ≤ (l : ℝ) / 8)
        linarith
      have h2 : (7 / 8 : ℝ) * (l : ℝ) * ((k : ℝ) + (l : ℝ) - 1) < ((m : ℝ) - 1) * ((k : ℝ) + (l : ℝ) - 1) := by
        have : 0 < (7 / 8 : ℝ) * (l : ℝ) := by positivity
        linarith
      have hkl1_pos : 0 < (k : ℝ) + (l : ℝ) - 1 := by
        have hkR : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have := lt_of_mul_lt_mul_right h2 (le_of_lt hkl1_pos)
      linarith
    have hmid_II := branch2b_mmid_II (k := k) (l := l) (Or.inr ⟨by exact_mod_cast hl6, by exact_mod_cast hk_ge_7l8⟩)
    have hmid_I := fII_le_fI_at_k8 (k := k) (l := l) hk_pos
    set k0 : ℝ := 7 * (l : ℝ) + 8
    have hk0_pos : 0 < k0 := by dsimp only [k0]; positivity
    have hk0_le_k : k0 ≤ (k : ℝ) := by dsimp only [k0]; exact_mod_cast hk_ge_7l8
    have hk0_div8 : k0 / 8 = (7 / 8 : ℝ) * (l : ℝ) + 1 := by dsimp only [k0]; ring
    have hl6R : (6 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl6
    have hk0_II := branch2b_mmid_II (k := k0) (l := l) (Or.inr ⟨hl6R, le_rfl⟩)
    have hk0_I := fII_le_fI_at_k8 (k := k0) (l := l) hk0_pos
    have hlo_I_AQ : 0 ≤ fI_AQ k l ((7 / 8 : ℝ) * (l : ℝ) + 1) := by
      rw [← hk0_div8]
      exact le_trans (le_trans hk0_II.1 hk0_I.1)
        (fI_AQ_mono_k hk0_pos hk0_le_k hl_pos (by rw [hk0_div8]; linarith))
    have hlo_I_B2 : 0 ≤ fI_B2 k l ((7 / 8 : ℝ) * (l : ℝ) + 1) := by
      rw [← hk0_div8]
      exact le_trans (le_trans hk0_II.2 hk0_I.2)
        (fI_B2_mono_k hk0_pos hk0_le_k hl_pos (by rw [hk0_div8]; linarith))
    exact ⟨fI_AQ_concave hk_pos hl_pos (by linarith) hm_ge_lo h8mR hlo_I_AQ (le_trans hmid_II.1 hmid_I.1),
           fI_B2_concave hk_pos hl_pos (by linarith) hm_ge_lo h8mR hlo_I_B2 (le_trans hmid_II.2 hmid_I.2)⟩

lemma branch2b_interval_II_ok {k l m : ℕ} (hl5 : 5 ≤ l) (hlk : l < k)
    (hreg5 : (5 ≤ l ∧ l ≤ 7 ∧ 48 ≤ k) ∨ (8 ≤ l ∧ l ≤ 16 ∧ 34 ≤ k) ∨
      (17 ≤ l ∧ l ≤ 24 ∧ 26 ≤ k) ∨ (25 ≤ l ∧ l + 1 ≤ k))
    (hnot0 : k * l < (m - 1) * (k + l - 1))
    (hm_hi : (m : ℝ) ≤ 0.07325 * (k : ℝ) * (l : ℝ)) :
    0 ≤ fII_AQ k l m ∧ 0 ≤ fII_B2 k l m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hreg5R : (5 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 7 ∧ 48 ≤ (k : ℝ)) ∨
      (8 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 16 ∧ 34 ≤ (k : ℝ)) ∨
      (17 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 24 ∧ 26 ≤ (k : ℝ)) ∨
      (25 ≤ (l : ℝ) ∧ (l : ℝ) + 1 ≤ (k : ℝ)) := by
    rcases hreg5 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
    · right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
    · right; right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
    · right; right; right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hmhi := branch2b_mhi_II hreg5R
  by_cases hl5_eq : l = 5
  · subst hl5_eq
    have hk48 : 48 ≤ k := by rcases hreg5 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
    have hm6 : 6 ≤ m := not_regime0_m_ge (c := 4) (by omega) (by omega) (by omega)
      (by have : 44 * 1 ≤ (k - 4) * (5 - 4) := Nat.mul_le_mul (by omega) le_rfl; omega) hnot0
    have h48 := branch2b_mmid_II (k := 48) (l := 5) (Or.inl ⟨rfl, le_rfl⟩)
    have h6_AQ : 0 ≤ fII_AQ k 5 6 :=
      le_trans (by simpa [show (48 : ℝ) / 8 = 6 by norm_num] using h48.1)
        (fII_AQ_mono_k (by norm_num) (by exact_mod_cast hk48) (by norm_num) (by norm_num))
    have h6_B2 : 0 ≤ fII_B2 k 5 6 :=
      le_trans (by simpa [show (48 : ℝ) / 8 = 6 by norm_num] using h48.2)
        (fII_B2_mono_k (by norm_num) (by exact_mod_cast hk48) (by norm_num) (by norm_num))
    exact ⟨fII_AQ_concave hk_pos (by norm_num) (by norm_num) (by exact_mod_cast hm6) (by simpa using hm_hi) h6_AQ hmhi.1,
           fII_B2_concave hk_pos (by norm_num) (by norm_num) (by exact_mod_cast hm6) (by simpa using hm_hi) h6_B2 hmhi.2⟩
  · by_cases hl12 : l ≤ 12
    · have hcaseA : ((l : ℝ) = 6 ∧ 48 ≤ (k : ℝ)) ∨ ((l : ℝ) = 7 ∧ 48 ≤ (k : ℝ)) ∨
          (8 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 9 ∧ 34 ≤ (k : ℝ)) ∨ (10 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 12 ∧ 34 ≤ (k : ℝ)) := by
        rcases hreg5 with ⟨_, h2, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩
        · by_cases h6 : l = 6
          · left; exact ⟨by exact_mod_cast h6, by exact_mod_cast h3⟩
          · right; left; exact ⟨by exact_mod_cast (by omega : l = 7), by exact_mod_cast h3⟩
        · by_cases h9 : l ≤ 9
          · right; right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h9, by exact_mod_cast h3⟩
          · right; right; right; exact ⟨by exact_mod_cast (by omega : 10 ≤ l), by exact_mod_cast hl12, by exact_mod_cast h3⟩
        · omega
        · omega
      obtain ⟨m0, hm0_4, ⟨hm6, hm7, hm89, hm1012⟩, hAQ0, hB20⟩ := branch2b_II_boxes_A hcaseA
      have hm0_le_m : m0 ≤ (m : ℝ) := by
        by_cases h6 : l = 6
        · rw [hm6 (by exact_mod_cast h6)]
          have hk48 : 48 ≤ k := by rcases hreg5 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
          have hm7' : 7 ≤ m := not_regime0_m_ge (c := 5) (by omega) (by omega) (by omega)
            (by have : 43 * 1 ≤ (k - 5) * (l - 5) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
          exact_mod_cast hm7'
        · by_cases h7 : l = 7
          · rw [hm7 (by exact_mod_cast h7)]
            have hk48 : 48 ≤ k := by rcases hreg5 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
            have hm8' : 8 ≤ m := not_regime0_m_ge (c := 6) (by omega) (by omega) (by omega)
              (by have : 42 * 1 ≤ (k - 6) * (l - 6) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
            exact_mod_cast hm8'
          · by_cases h9 : l ≤ 9
            · rw [hm89 ⟨by exact_mod_cast (by omega : 8 ≤ l), by exact_mod_cast h9⟩]
              have hk34 : 34 ≤ k := by rcases hreg5 with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
              have hm8' : 8 ≤ m := not_regime0_m_ge (c := 6) (by omega) (by omega) (by omega)
                (by have : 28 * 2 ≤ (k - 6) * (l - 6) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
              exact_mod_cast hm8'
            · rw [hm1012 ⟨by exact_mod_cast (by omega : 10 ≤ l), by exact_mod_cast hl12⟩]
              have hk34 : 34 ≤ k := by rcases hreg5 with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
              have hm9' : 9 ≤ m := not_regime0_m_ge (c := 7) (by omega) (by omega) (by omega)
                (by have : 27 * 3 ≤ (k - 7) * (l - 7) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
              exact_mod_cast hm9'
      exact ⟨fII_AQ_concave hk_pos hl_pos (by linarith) hm0_le_m hm_hi hAQ0 hmhi.1,
             fII_B2_concave hk_pos hl_pos (by linarith) hm0_le_m hm_hi hB20 hmhi.2⟩
    · have hl13 : 13 ≤ l := by omega
      have hcaseB : (13 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 16 ∧ 34 ≤ (k : ℝ)) ∨
          (17 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 20 ∧ 26 ≤ (k : ℝ)) ∨
          (21 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 24 ∧ 26 ≤ (k : ℝ)) ∨
          (25 ≤ (l : ℝ) ∧ (l : ℝ) + 1 ≤ (k : ℝ)) := by
        rcases hreg5 with ⟨_, h2, _⟩ | ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · omega
        · left; exact ⟨by exact_mod_cast hl13, by exact_mod_cast h2, by exact_mod_cast h3⟩
        · by_cases h20 : l ≤ 20
          · right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h20, by exact_mod_cast h3⟩
          · right; right; left; exact ⟨by exact_mod_cast (by omega : 21 ≤ l), by exact_mod_cast h2, by exact_mod_cast h3⟩
        · right; right; right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      obtain ⟨m0, hm0_4, ⟨hm1316, hm1720, hm2124, hm25⟩, hAQ0, hB20⟩ := branch2b_II_boxes_B hcaseB
      have hm0_le_m : m0 ≤ (m : ℝ) := by
        by_cases h16 : l ≤ 16
        · rw [hm1316 ⟨by exact_mod_cast hl13, by exact_mod_cast h16⟩]
          have hk34 : 34 ≤ k := by rcases hreg5 with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
          have hm11' : 11 ≤ m := not_regime0_m_ge (c := 9) (by omega) (by omega) (by omega)
            (by have : 25 * 4 ≤ (k - 9) * (l - 9) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
          exact_mod_cast hm11'
        · by_cases h20 : l ≤ 20
          · rw [hm1720 ⟨by exact_mod_cast (by omega : 17 ≤ l), by exact_mod_cast h20⟩]
            have hk26 : 26 ≤ k := by rcases hreg5 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _⟩ <;> omega
            have hm12' : 12 ≤ m := not_regime0_m_ge (c := 10) (by omega) (by omega) (by omega)
              (by have : 16 * 7 ≤ (k - 10) * (l - 10) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
            exact_mod_cast hm12'
          · by_cases h24 : l ≤ 24
            · rw [hm2124 ⟨by exact_mod_cast (by omega : 21 ≤ l), by exact_mod_cast h24⟩]
              have hk26 : 26 ≤ k := by rcases hreg5 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _⟩ <;> omega
              have hm13' : 13 ≤ m := not_regime0_m_ge (c := 11) (by omega) (by omega) (by omega)
                (by have : 15 * 10 ≤ (k - 11) * (l - 11) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
              exact_mod_cast hm13'
            · rw [hm25 (by exact_mod_cast (by omega : 25 ≤ l))]
              have h2m : l + 2 ≤ 2 * m := by
                by_contra hlt
                have h1 : 2 * (m - 1) ≤ l := by omega
                have h2 : 2 * ((m - 1) * (k + l - 1)) ≤ l * (k + l - 1) := by
                  rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h1
                have h3 : l * (k + l - 1) ≤ l * (2 * k) := Nat.mul_le_mul_left l (by omega)
                have h4 : 2 * (k * l) < 2 * ((m - 1) * (k + l - 1)) := Nat.mul_lt_mul_of_pos_left hnot0 (by norm_num)
                linarith [show l * (2 * k) = 2 * (k * l) by ring]
              have h2mR : (l : ℝ) + 2 ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
              linarith
      exact ⟨fII_AQ_concave hk_pos hl_pos (by linarith) hm0_le_m hm_hi hAQ0 hmhi.1,
             fII_B2_concave hk_pos hl_pos (by linarith) hm0_le_m hm_hi hB20 hmhi.2⟩

-- Main Branch 2b theorem: 1 / k ≤ p_c and α < p_c, outside finite boxes t_box1, t_box3a, t_box3b, t_box3c
lemma branch2b_symbolic {k l m : ℕ} (hl : 3 ≤ l) (hk : 18 ≤ k) (hlk : l < k)
    (hm1 : 1 ≤ m) (h4m : 4 * m < k * l)
    (hreg : l = 3 ∨ (4 ≤ l ∧ l ≤ 7 ∧ 48 ≤ k) ∨ (8 ≤ l ∧ l ≤ 16 ∧ 34 ≤ k) ∨
      (17 ≤ l ∧ l ≤ 24 ∧ 26 ≤ k) ∨ 25 ≤ l)
    (hpc_ge : 1 / (k : ℝ) ≤ 1 / 2 - Real.sqrt (((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) *
      (1 - ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ))))
    (hα_lt_pc : ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) <
      1 / 2 - Real.sqrt (((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) *
        (1 - ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ)))) :
    (OMA.S_mo_418507.A k l (2 * m)).card ≤ (OMA.S_mo_418507.B k l (2 * m)).card := by
  by_cases hreg0 : (m - 1) * (k + l - 1) ≤ k * l
  · exact main_regime0 (by omega) (le_of_lt hlk) hm1 hreg0
  have hnot0 : k * l < (m - 1) * (k + l - 1) := Nat.lt_of_not_ge hreg0
  have hNpos : (0 : ℝ) < ((k * l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
  have hα0 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) := div_pos (by positivity) hNpos
  have hα2 : ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have h4 : (4 * m : ℝ) ≤ ((k * l : ℕ) : ℝ) := by exact_mod_cast le_of_lt h4m
    push_cast at h4 ⊢; linarith
  have hα_lt : ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ) < 0.1465 :=
    branch2b_alpha_lt hα0 hα2 hα_lt_pc
  have hm_hi : (m : ℝ) ≤ 0.07325 * (k : ℝ) * (l : ℝ) := by
    have h1 := (div_lt_iff₀ hNpos).mp hα_lt
    push_cast at h1; linarith
  have hm4 : 4 ≤ m := not_regime0_m_ge (c := 2) (by omega) (by omega) (by omega)
    (by have : 16 * 1 ≤ (k - 2) * (l - 2) := Nat.mul_le_mul (by omega) (by omega); omega) hnot0
  -- l = 3: completely closed by main_2col_symbolic!
  by_cases hl3 : l = 3
  · subst hl3
    have hm_bound : 10 * (3 : ℕ).choose 2 * m ≤ 9 * k := by
      have h1 : (m : ℝ) ≤ 0.07325 * (k : ℝ) * 3 := by simpa using hm_hi
      have h2 : (30 * m : ℝ) ≤ 9 * (k : ℝ) := by linarith
      have : 30 * m ≤ 9 * k := by exact_mod_cast h2
      simpa [Nat.choose] using this
    have h3m : 3 * m ≤ k := by
      have h1 : (30 * m : ℕ) ≤ 9 * k := by simpa [Nat.choose] using hm_bound
      omega
    exact main_2col_symbolic le_rfl hk hm4 h3m hm_bound
  have hl4 : 4 ≤ l := by omega
  -- l = 4, k ≥ 48: close m ≤ 0.15*k via main_2col_symbolic, rest via branch2b_l4_II!
  by_cases hl4_eq : l = 4
  · subst hl4_eq
    have hk48 : 48 ≤ k := by rcases hreg with h | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | h <;> omega
    by_cases h60m : 60 * m ≤ 9 * k
    · exact main_2col_symbolic (by omega) hk hm4 (by omega) (by simpa [Nat.choose] using h60m)
    · have hm_gt : 0.15 * (k : ℝ) ≤ (m : ℝ) := by
        have hlt : 9 * k < 60 * m := Nat.lt_of_not_ge h60m
        have hltR : (9 * k : ℝ) < (60 * m : ℝ) := by exact_mod_cast hlt
        linarith
      have h8m_gt : k < 8 * m := by
        have : 9 * k < 60 * m := Nat.lt_of_not_ge h60m; omega
      refine branch2b_mode2_dispatch le_rfl hk hlk hm4 h4m hpc_ge hα_lt ⟨fun h => by omega, fun _ => ?_⟩
      exact branch2b_l4_II (by exact_mod_cast hk48) hm_gt (by linarith)
  -- l ≥ 5 outside finite boxes
  have hl5 : 5 ≤ l := by omega
  have hreg5 : (5 ≤ l ∧ l ≤ 7 ∧ 48 ≤ k) ∨ (8 ≤ l ∧ l ≤ 16 ∧ 34 ≤ k) ∨
      (17 ≤ l ∧ l ≤ 24 ∧ 26 ≤ k) ∨ (25 ≤ l ∧ l + 1 ≤ k) := by
    rcases hreg with h | ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h
    · omega
    · left; exact ⟨hl5, h2, h3⟩
    · right; left; exact ⟨h1, h2, h3⟩
    · right; right; left; exact ⟨h1, h2, h3⟩
    · right; right; right; exact ⟨h, hlk⟩
  exact branch2b_mode2_dispatch hl4 hk hlk hm4 h4m hpc_ge hα_lt
    ⟨fun h8m => branch2b_interval_I_ok hl5 hk hlk hreg5 hnot0 h8m,
     fun _ => branch2b_interval_II_ok hl5 hlk hreg5 hnot0 hm_hi⟩

-- =========================================================================
-- SECTION 7: Finite decide boxes and final theorem assembly
-- =========================================================================

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma t_box1 : checkAll 4 17 3 16 false = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma t_box2a : checkAll 18 21 3 11 false = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma t_box2b : checkAll 22 27 3 7 false = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma t_box2c : checkAll 28 33 3 3 false = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma t_box3a : checkAll 18 25 4 24 true = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma t_box3b : checkAll 26 33 4 16 true = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma t_box3c : checkAll 34 47 4 7 true = true := by decide

lemma main_m_eq_zero (k l : ℕ) :
    (OMA.S_mo_418507.A k l 0).card ≤ (OMA.S_mo_418507.B k l 0).card := by
  have h0A : (OMA.S_mo_418507.A k l 0).card = 1 := by
    have h := card_A_eq_coeff_PPoly_pow k l 0
    simp only [Nat.mul_zero] at h
    rw [h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_PPoly]
    simp
  have h0B : (OMA.S_mo_418507.B k l 0).card = 1 := by
    have h := card_B_eq_coeff_PPoly_pow k l 0
    simp only [Nat.mul_zero] at h
    rw [h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_PPoly]
    simp
  rw [h0A, h0B]

theorem main_proof : ∀ k l i : ℕ, l ≤ k → i + 1 ≤ k * (l / 2) →
    (OMA.S_mo_418507.A k l i).card ≤ (OMA.S_mo_418507.B k l i).card := by
  intro k l i hlk_le hi_ub
  rcases eq_or_lt_of_le hlk_le with rfl | hlk
  · exact le_of_eq (card_B_eq_card_A_swap l l i).symm
  by_cases hl1 : l ≤ 1
  · have h0 : l / 2 = 0 := by omega
    rw [h0, Nat.mul_zero] at hi_ub
    omega
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | hodd
  · rw [← two_mul] at hi_ub ⊢
    by_cases hm0 : m = 0
    · subst hm0; simpa using main_m_eq_zero k l
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    by_cases hl2 : l = 2
    · subst hl2
      have hmk : 2 * m + 1 ≤ k := by simpa using hi_ub
      exact main_l_eq_two (by omega) hm1 hmk
    have hl3 : 3 ≤ l := by omega
    have h4m : 4 * m < k * l := by
      have hdiv : 2 * (l / 2) ≤ l := Nat.mul_div_le l 2
      have hmul : k * (2 * (l / 2)) ≤ k * l := Nat.mul_le_mul_left k hdiv
      have : 4 * m + 2 ≤ 2 * (k * (l / 2)) := by omega
      linarith [show 2 * (k * (l / 2)) = k * (2 * (l / 2)) by ring]
    by_cases hk17 : k ≤ 17
    · exact checkAll_sound t_box1 hl3 hlk (by omega) hk17 hl3 (by omega) hm1 hi_ub (fun h => by cases h)
    have hk18 : 18 ≤ k := by omega
    set α : ℝ := ((2 * m : ℕ) : ℝ) / ((k * l : ℕ) : ℝ)
    set pc : ℝ := 1 / 2 - Real.sqrt (α * (1 - α))
    by_cases hpc1 : pc < 1 / (k : ℝ)
    · exact branch1_symbolic hl3 hk18 hlk hm1 h4m hpc1
    have hpc_ge : 1 / (k : ℝ) ≤ pc := le_of_not_gt hpc1
    by_cases hpc_le : pc ≤ α
    · -- Branch 2a: 1 / k ≤ p_c ≤ α
      by_cases h2a : k ≤ 21 ∧ l ≤ 11
      · exact checkAll_sound t_box2a hl3 hlk hk18 h2a.1 hl3 h2a.2 hm1 hi_ub (fun h => by cases h)
      by_cases h2b : k ≤ 27 ∧ l ≤ 7
      · exact checkAll_sound t_box2b hl3 hlk (by omega) h2b.1 hl3 h2b.2 hm1 hi_ub (fun h => by cases h)
      by_cases h2c : k ≤ 33 ∧ l = 3
      · exact checkAll_sound t_box2c hl3 hlk (by omega) h2c.1 hl3 (by omega) hm1 hi_ub (fun h => by cases h)
      have hreg2a : (l = 3 ∧ 34 ≤ k) ∨ (4 ≤ l ∧ l ≤ 7 ∧ 28 ≤ k) ∨
          (8 ≤ l ∧ l ≤ 11 ∧ 22 ≤ k) ∨ (12 ≤ l ∧ 18 ≤ k) := by omega
      exact branch2a_symbolic hlk hm1 h4m hreg2a hpc_ge hpc_le
    · -- Branch 2b: 1 / k ≤ p_c and α < p_c
      have hα_lt_pc : α < pc := lt_of_not_ge hpc_le
      have hNpos : (0 : ℝ) < ((k * l : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < l)
      have hα0 : 0 < α := div_pos (by positivity) hNpos
      have hα2 : α ≤ 1 / 2 := by
        dsimp only [α]; rw [div_le_div_iff₀ hNpos (by norm_num)]
        have h4 : (4 * m : ℝ) ≤ ((k * l : ℕ) : ℝ) := by exact_mod_cast le_of_lt h4m
        push_cast at h4 ⊢; linarith
      have hα_lt : α < 0.1465 := branch2b_alpha_lt hα0 hα2 hα_lt_pc
      have hm_trunc : m ≤ 3 * k * l / 40 := by
        have h1 : ((2 * m : ℕ) : ℝ) < 0.1465 * ((k * l : ℕ) : ℝ) := (div_lt_iff₀ hNpos).mp hα_lt
        have h2 : (40 * m : ℝ) ≤ (3 * k * l : ℝ) := by push_cast at h1 ⊢; linarith
        have h3 : 40 * m ≤ 3 * k * l := by exact_mod_cast h2
        omega
      by_cases hl3_eq : l = 3
      · exact branch2b_symbolic hl3 hk18 hlk hm1 h4m (Or.inl hl3_eq) hpc_ge hα_lt_pc
      have hl4 : 4 ≤ l := by omega
      by_cases h3a : k ≤ 25 ∧ l ≤ 24
      · exact checkAll_sound t_box3a hl3 hlk hk18 h3a.1 hl4 h3a.2 hm1 hi_ub (fun _ => hm_trunc)
      by_cases h3b : k ≤ 33 ∧ l ≤ 16
      · exact checkAll_sound t_box3b hl3 hlk (by omega) h3b.1 hl4 h3b.2 hm1 hi_ub (fun _ => hm_trunc)
      by_cases h3c : k ≤ 47 ∧ l ≤ 7
      · exact checkAll_sound t_box3c hl3 hlk (by omega) h3c.1 hl4 h3c.2 hm1 hi_ub (fun _ => hm_trunc)
      have hreg2b : l = 3 ∨ (4 ≤ l ∧ l ≤ 7 ∧ 48 ≤ k) ∨ (8 ≤ l ∧ l ≤ 16 ∧ 34 ≤ k) ∨
          (17 ≤ l ∧ l ≤ 24 ∧ 26 ≤ k) ∨ 25 ≤ l := by omega
      exact branch2b_symbolic hl3 hk18 hlk hm1 h4m hreg2b hpc_ge hα_lt_pc
  · rw [card_A_eq_zero_of_odd hodd]
    exact Nat.zero_le _

end MO418507Proof

theorem OMA.solution : OMA.R_mo_418507_R1.H2 := by
  intro k l i _ hlk _ hib
  exact MO418507Proof.main_proof k l i hlk hib
