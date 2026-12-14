import OMAStatements.S_mo_389208

namespace OMA.P_mo_389208

open OMA.S_mo_389208
open Polynomial

section Part1ArtinSchreierSplit

private theorem zmodCast_injective {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    Function.Injective (zmodCast k : ZMod p → k) := by
  intro j₁ j₂ h
  have hp : 0 < p := Fact.out (p := Nat.Prime p) |>.pos
  have hdiff : ((j₁.val : ℕ) : k) = ((j₂.val : ℕ) : k) := h
  have hle_case : ∀ a b : ZMod p, ((a.val : ℕ) : k) = ((b.val : ℕ) : k) → a.val ≤ b.val → a = b := by
    intro a b hab hle
    have hsub : ((b.val - a.val : ℕ) : k) = 0 := by
      rw [Nat.cast_sub hle, hab, sub_self]
    have hdvd : p ∣ b.val - a.val := (CharP.cast_eq_zero_iff k p _).mp hsub
    have hlt1 : a.val < p := ZMod.val_lt a
    have hlt2 : b.val < p := ZMod.val_lt b
    have heq_val : a.val = b.val := by
      rcases Nat.eq_zero_or_pos (b.val - a.val) with hz | hpos
      · omega
      · have hle_p := Nat.le_of_dvd hpos hdvd
        omega
    exact ZMod.val_injective p heq_val
  rcases le_or_gt j₁.val j₂.val with hle | hgt
  · exact hle_case j₁ j₂ hdiff hle
  · exact (hle_case j₂ j₁ hdiff.symm (le_of_lt hgt)).symm

private theorem zmodCast_pow_eq {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (j : ZMod p) : (zmodCast k j) ^ p = zmodCast k j := by
  have hpow : (j : ZMod p) ^ p = j := ZMod.pow_card j
  have hval : ((j ^ p).val : ℕ) = j.val := congr_arg ZMod.val hpow
  have hcast : ((j.val : ℕ) : k) ^ p = (((j.val ^ p % p : ℕ) : ℕ) : k) := by
    have hq : j.val ^ p = p * (j.val ^ p / p) + j.val ^ p % p := (Nat.div_add_mod _ _).symm
    have hmod : (((j.val ^ p : ℕ) : k)) = (((j.val ^ p % p : ℕ) : ℕ) : k) := by
      conv_lhs => rw [hq]
      rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add]
    rw [← Nat.cast_pow, hmod]
  have hval_pow : (j ^ p).val = j.val ^ p % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val j, ← Nat.cast_pow, ZMod.val_natCast]
  dsimp only [zmodCast]
  rw [hcast, ← hval_pow, hval]

private theorem artinSchreier_split {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (b : k) :
    (X ^ p - X - C (b ^ p - b) : Polynomial k) =
      ∏ j : ZMod p, (X - C (b + zmodCast k j)) ∧
    (∀ j₁ j₂ : ZMod p, j₁ ≠ j₂ →
      (b + zmodCast k j₁) - (b + zmodCast k j₂) ≠ 0) := by
  have hp_gt : 1 < p := (Fact.out (p := Nat.Prime p)).one_lt
  have hsep : ∀ j₁ j₂ : ZMod p, j₁ ≠ j₂ → (b + zmodCast k j₁) - (b + zmodCast k j₂) ≠ 0 := by
    intro j₁ j₂ hne heq
    have hc : zmodCast k j₁ = zmodCast k j₂ := by
      have : (b + zmodCast k j₁) - (b + zmodCast k j₂) = zmodCast k j₁ - zmodCast k j₂ := by ring
      rw [this] at heq
      exact sub_eq_zero.mp heq
    exact hne (zmodCast_injective k hc)
  refine ⟨?_, hsep⟩
  let P : Polynomial k := X ^ p - X - C (b ^ p - b)
  let Q : Polynomial k := ∏ j : ZMod p, (X - C (b + zmodCast k j))
  have hP_deg : P.natDegree = p := by
    dsimp only [P]
    rw [sub_sub]
    have hdeg_lt : (X + C (b ^ p - b) : Polynomial k).natDegree < (X ^ p : Polynomial k).natDegree := by
      rw [natDegree_X_pow]
      calc (X + C (b ^ p - b) : Polynomial k).natDegree
          ≤ max (X : Polynomial k).natDegree (C (b ^ p - b)).natDegree := natDegree_add_le _ _
        _ ≤ 1 := by simp [natDegree_X, natDegree_C]
        _ < p := hp_gt
    rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hP_monic : P.Monic := by
    dsimp only [P]
    rw [sub_sub]
    have hdeg_lt : (X + C (b ^ p - b) : Polynomial k).natDegree < (X ^ p : Polynomial k).natDegree := by
      rw [natDegree_X_pow]
      calc (X + C (b ^ p - b) : Polynomial k).natDegree
          ≤ max (X : Polynomial k).natDegree (C (b ^ p - b)).natDegree := natDegree_add_le _ _
        _ ≤ 1 := by simp [natDegree_X, natDegree_C]
        _ < p := hp_gt
    exact (monic_X_pow p).sub_of_left (degree_lt_degree hdeg_lt)
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hQ_deg : Q.natDegree = p := by
    dsimp only [Q]
    rw [natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
  have hdvd_each : ∀ j ∈ (Finset.univ : Finset (ZMod p)), (X - C (b + zmodCast k j)) ∣ P := by
    intro j _
    rw [dvd_iff_isRoot, IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, eval_C]
    have hchar : (b + zmodCast k j) ^ p = b ^ p + (zmodCast k j) ^ p := add_pow_char b (zmodCast k j) p
    rw [hchar, zmodCast_pow_eq k j]
    ring
  have hcoprime : ∀ i ∈ (Finset.univ : Finset (ZMod p)),
      ∀ j ∈ (Finset.univ : Finset (ZMod p)), i ≠ j →
      IsCoprime (X - C (b + zmodCast k i)) (X - C (b + zmodCast k j)) := by
    intro i _ j _ hij
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact isUnit_iff_ne_zero.mpr (hsep i j hij)
  have hQdvdP : Q ∣ P := Finset.prod_dvd_of_coprime hcoprime hdvd_each
  exact eq_of_monic_of_dvd_of_natDegree_le hQ_monic hP_monic hQdvdP (by rw [hP_deg, hQ_deg])

end Part1ArtinSchreierSplit

section Part2Valuation

private theorem val_one_eq_zero {R : Type} [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (h1 : (1 : R) ≠ 0) : v 1 = 0 := by
  have h := hmul 1 1 h1 h1
  rw [one_mul] at h
  omega

private theorem val_neg_eq {R : Type} [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (h1 : (1 : R) ≠ 0) (w : R) (hw : w ≠ 0) : v (-w) = v w := by
  have hneg1 : (-1 : R) ≠ 0 := by
    intro h
    have : (1 : R) = 0 := by simpa using congr_arg Neg.neg h
    exact h1 this
  have hsq : v ((-1 : R) * (-1)) = v (-1) + v (-1) := hmul (-1) (-1) hneg1 hneg1
  rw [neg_mul_neg, one_mul, val_one_eq_zero v hmul h1] at hsq
  have hvneg1 : v (-1) = 0 := by omega
  have hmw := hmul (-1) w hneg1 hw
  rw [neg_one_mul, hvneg1, zero_add] at hmw
  exact hmw

private theorem val_prod_eq_sum {R : Type} [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (h1 : (1 : R) ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hprod_nz : (∏ i ∈ s, f i) ≠ 0) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_one_eq_zero v hmul h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod_nz
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_nz : f a ≠ 0 := left_ne_zero_of_mul hprod_nz
    have hs_nz : (∏ i ∈ s, f i) ≠ 0 := right_ne_zero_of_mul hprod_nz
    rw [hmul (f a) (∏ i ∈ s, f i) ha_nz hs_nz, ih hs_nz]

private theorem valuation_localization {p : ℕ} [Fact p.Prime] (R : Type) [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
    (y : ZMod p → R) (r : R)
    (hprod : (∏ j : ZMod p, y j) = r)
    (hnz : ∀ j : ZMod p, y j ≠ 0) (hrnz : r ≠ 0)
    (hr : 1 ≤ v r)
    (hsep : ∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0) :
    ∃ j₀ : ZMod p,
      1 ≤ v (y j₀) ∧
      (∀ j : ZMod p, j ≠ j₀ → v (y j) = 0) ∧
      v (y j₀) = v r := by
  have h1 : (1 : R) ≠ 0 := by
    intro h
    apply hrnz
    rw [← mul_one r, h, mul_zero]
  have hsum : v r = ∑ j : ZMod p, v (y j) := by
    rw [← hprod]
    exact val_prod_eq_sum v hmul h1 Finset.univ y (by rw [hprod]; exact hrnz)
  have hex : ∃ j₀ : ZMod p, 1 ≤ v (y j₀) := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ j : ZMod p, v (y j) = 0 := fun j => Nat.lt_one_iff.mp (hnone j)
    have hr0 : v r = 0 := by rw [hsum]; exact Finset.sum_eq_zero (fun j _ => hall0 j)
    omega
  rcases hex with ⟨j₀, hj₀⟩
  have huniq : ∀ j : ZMod p, j ≠ j₀ → v (y j) = 0 := by
    intro j hj
    by_contra hpos
    have hj_ge : 1 ≤ v (y j) := Nat.one_le_iff_ne_zero.mpr hpos
    have hneg : v (-y j) = v (y j) := val_neg_eq v hmul h1 (y j) (hnz j)
    have hmin : 1 ≤ v (y j₀ - y j) := by
      have hu := hultra (y j₀) (-y j)
      rw [← sub_eq_add_neg, hneg] at hu
      omega
    have h0 := hsep j₀ j hj.symm
    omega
  refine ⟨j₀, hj₀, huniq, ?_⟩
  rw [hsum, Finset.sum_eq_single j₀]
  · intro j _ hj; exact huniq j hj
  · intro h; exact absurd (Finset.mem_univ j₀) h

end Part2Valuation

section Part3Multiplicity

private theorem rootMultiplicity_eq_one_iff_deriv_ne_zero {k : Type} [Field k]
    {P : Polynomial k} (hP : P ≠ 0) {a : k} (hroot : P.eval a = 0) :
    Polynomial.rootMultiplicity a P = 1 ↔ P.derivative.eval a ≠ 0 := by
  have h1 : 1 ≤ Polynomial.rootMultiplicity a P := by
    rw [Polynomial.le_rootMultiplicity_iff hP, pow_one, dvd_iff_isRoot, IsRoot.def]
    exact hroot
  have h2_iff : 2 ≤ Polynomial.rootMultiplicity a P ↔ (X - C a) ^ 2 ∣ P :=
    Polynomial.le_rootMultiplicity_iff hP
  have hdvd1 : (X - C a) ∣ P := dvd_iff_isRoot.mpr hroot
  rcases hdvd1 with ⟨Q, rfl⟩
  have hderiv : ((X - C a) * Q).derivative.eval a = Q.eval a := by
    simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
  rw [hderiv]
  constructor
  · intro hm1 hQ0
    have hQdvd : (X - C a) ∣ Q := dvd_iff_isRoot.mpr hQ0
    rcases hQdvd with ⟨R, rfl⟩
    have h2dvd : (X - C a) ^ 2 ∣ (X - C a) * ((X - C a) * R) :=
      ⟨R, by ring⟩
    have hge2 := h2_iff.mpr h2dvd
    omega
  · intro hQnz
    by_contra hne1
    have hge2 : 2 ≤ Polynomial.rootMultiplicity a ((X - C a) * Q) := by omega
    rcases h2_iff.mp hge2 with ⟨R, hR⟩
    have hQeq : Q = (X - C a) * R := by
      have hmul : (X - C a) * Q = (X - C a) * ((X - C a) * R) := by
        calc (X - C a) * Q = (X - C a) ^ 2 * R := hR
          _ = (X - C a) * ((X - C a) * R) := by ring
      exact mul_left_cancel₀ (X_sub_C_ne_zero a) hmul
    apply hQnz
    rw [hQeq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

private theorem asDenom_eval_ne_zero {k : Type} [Field k] {r : ℕ}
    (poles : Fin r → k) (mults : Fin r → ℕ) (a : k) (hpoles : ∀ i : Fin r, a ≠ poles i) :
    (asDenom poles mults).eval a ≠ 0 := by
  dsimp only [asDenom]
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hpoles i))

private theorem asDenom_natDegree {k : Type} [Field k] {r : ℕ}
    (poles : Fin r → k) (mults : Fin r → ℕ) :
    (asDenom poles mults).natDegree = ∑ i : Fin r, mults i := by
  dsimp only [asDenom]
  rw [natDegree_prod _ _ fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)]
  simp

private theorem multiplicity_and_deriv_criterion {k : Type} [Field k] (r : ℕ)
    (poles : Fin r → k) (mults : Fin r → ℕ) (f : Polynomial k) (a : k)
    (_hm_pos : ∀ i : Fin r, 1 ≤ mults i) (hpoles : ∀ i : Fin r, a ≠ poles i)
    (hf_nz : f ≠ 0) (hf_deg : f.natDegree < ∑ i : Fin r, mults i) :
    let q := asDenom poles mults
    let P := asDiffNum f q a
    P ≠ 0 ∧
    1 ≤ Polynomial.rootMultiplicity a P ∧
    Polynomial.rootMultiplicity a P ≤ ∑ i : Fin r, mults i ∧
    (Polynomial.rootMultiplicity a P = 1 ↔
      f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a ≠ 0) := by
  intro q P
  have hqa : q.eval a ≠ 0 := asDenom_eval_ne_zero poles mults a hpoles
  have hq_deg : q.natDegree = ∑ i : Fin r, mults i := asDenom_natDegree poles mults
  have hP_nz : P ≠ 0 := by
    dsimp only [P, asDiffNum]
    by_cases hfa : f.eval a = 0
    · rw [hfa, map_zero, zero_mul, sub_zero]
      exact mul_ne_zero hf_nz (C_ne_zero.mpr hqa)
    · have hdeg1 : (f * C (q.eval a)).natDegree < (C (f.eval a) * q).natDegree := by
        rw [natDegree_mul_C hqa, natDegree_C_mul hfa, hq_deg]
        exact hf_deg
      intro h0
      have heq : f * C (q.eval a) = C (f.eval a) * q := sub_eq_zero.mp h0
      rw [heq] at hdeg1
      exact lt_irrefl _ hdeg1
  have hP_deg : P.natDegree ≤ ∑ i : Fin r, mults i := by
    dsimp only [P, asDiffNum]
    calc (f * C (q.eval a) - C (f.eval a) * q).natDegree
        ≤ max (f * C (q.eval a)).natDegree (C (f.eval a) * q).natDegree := natDegree_sub_le _ _
      _ ≤ ∑ i : Fin r, mults i := by
          refine max_le ?_ ?_
          · rw [natDegree_mul_C hqa]; exact le_of_lt hf_deg
          · exact le_trans (natDegree_C_mul_le _ _) (le_of_eq hq_deg)
  have hP_root : P.eval a = 0 := by
    simp [P, asDiffNum, eval_sub, eval_mul, eval_C, mul_comm, sub_self]
  have hm_ge1 : 1 ≤ Polynomial.rootMultiplicity a P := by
    rw [Polynomial.le_rootMultiplicity_iff hP_nz, pow_one, dvd_iff_isRoot, IsRoot.def]
    exact hP_root
  have hm_le : Polynomial.rootMultiplicity a P ≤ ∑ i : Fin r, mults i := by
    have hdvd := Polynomial.pow_rootMultiplicity_dvd P a
    have hdeg_le := natDegree_le_of_dvd hdvd hP_nz
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg_le
    exact le_trans hdeg_le hP_deg
  have hderiv_P : P.derivative.eval a =
      f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a := by
    simp [P, asDiffNum, derivative_sub, derivative_mul, derivative_C]
  refine ⟨hP_nz, hm_ge1, hm_le, ?_⟩
  rw [← hderiv_P]
  exact rootMultiplicity_eq_one_iff_deriv_ne_zero hP_nz hP_root

end Part3Multiplicity

section Part4Counterexample

private theorem counterexample_exists :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : Polynomial (ZMod p)) (poles : Fin 1 → ZMod p)
      (mults : Fin 1 → ℕ) (a : ZMod p),
      (∀ i : Fin 1, 1 ≤ mults i) ∧
      (∀ i : Fin 1, a ≠ poles i) ∧
      f ≠ 0 ∧
      f.natDegree < ∑ i : Fin 1, mults i ∧
      let q := asDenom poles mults
      let P := asDiffNum f q a
      2 ≤ Polynomial.rootMultiplicity a P ∧
      ∀ (R : Type) [CommRing R] (v : R → ℕ)
        (_hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
        (_hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
        (y : ZMod p → R) (r : R),
        (∏ j : ZMod p, y j) = r →
        (∀ j : ZMod p, y j ≠ 0) → r ≠ 0 →
        v r = Polynomial.rootMultiplicity a P →
        (∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0) →
        ∀ j : ZMod p, v (y j) ≠ 1 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : Polynomial (ZMod 5) := (X - C 1) ^ 2
  let poles : Fin 1 → ZMod 5 := fun _ => 0
  let mults : Fin 1 → ℕ := fun _ => 3
  let a : ZMod 5 := 1
  have hm_pos : ∀ i : Fin 1, 1 ≤ mults i := fun _ => by simp [mults]
  have hpoles : ∀ i : Fin 1, a ≠ poles i := fun _ => by simp [a, poles]
  have hf_nz : f ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero 1)
  have hf_deg : f.natDegree < ∑ i : Fin 1, mults i := by
    dsimp only [f, mults]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, natDegree_pow, natDegree_X_sub_C]
    decide
  have hq_eval : (asDenom poles mults).eval a = 1 := by
    simp [asDenom, poles, mults, a]
  have hf_eval : f.eval a = 0 := by
    simp [f, a]
  have hP_eq : asDiffNum f (asDenom poles mults) a = f := by
    simp [asDiffNum, hq_eval, hf_eval]
  have hmult_eq : Polynomial.rootMultiplicity a (asDiffNum f (asDenom poles mults) a) = 2 := by
    rw [hP_eq]
    exact Polynomial.rootMultiplicity_X_sub_C_pow 1 2
  refine ⟨5, hp5, f, poles, mults, a, hm_pos, hpoles, hf_nz, hf_deg, ?_, ?_⟩
  · omega
  · intro R _ v hmul hultra y r hprod hnz hrnz hvr hsep j
    have hr1 : 1 ≤ v r := by rw [hvr, hmult_eq]; omega
    obtain ⟨j₀, _, huniq, hvj₀⟩ := valuation_localization (p := 5) R v hmul hultra
      y r hprod hnz hrnz hr1 hsep
    by_cases hj : j = j₀
    · subst hj; rw [hvj₀, hvr, hmult_eq]; omega
    · rw [huniq j hj]; omega

end Part4Counterexample

section Part5DifferentialOrders

private theorem twice_genus_even {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : 1 ≤ r)
    (mults : Fin r → ℕ) (_hm_pos : ∀ i : Fin r, 1 ≤ mults i)
    (hm_ndvd : ∀ i : Fin r, ¬ p ∣ mults i) :
    2 ∣ garciaTwiceGenus p mults := by
  dsimp only [garciaTwiceGenus]
  have hp_prime : Nat.Prime p := Fact.out
  rcases hp_prime.eq_two_or_odd with rfl | hodd
  · have heven_each : ∀ i : Fin r, 2 ∣ mults i + 1 := by
      intro i
      have hnd := hm_ndvd i
      omega
    have heven_sum : 2 ∣ ∑ i : Fin r, (mults i + 1) :=
      Finset.dvd_sum fun i _ => heven_each i
    have hge2 : 2 ≤ ∑ i : Fin r, (mults i + 1) := by
      have i0 : Fin r := ⟨0, hr⟩
      calc 2 ≤ mults i0 + 1 := by have := _hm_pos i0; omega
        _ ≤ ∑ i : Fin r, (mults i + 1) :=
            Finset.single_le_sum (f := fun i => mults i + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    rcases heven_sum with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    refine dvd_mul_of_dvd_right ⟨k - 1, ?_⟩ _
    omega
  · have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hpeven : 2 ∣ p - 1 := by omega
    exact dvd_mul_of_dvd_left hpeven _

private theorem uniformizer_pow_val {R : Type} [CommRing R] [IsDomain R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (t : R) (ht_nz : t ≠ 0) (ht_unif : v t = 1) :
    ∀ n : ℕ, t ^ n ≠ 0 ∧ v (t ^ n) = n := by
  intro n
  induction n with
  | zero =>
    refine ⟨by rw [pow_zero]; exact one_ne_zero, ?_⟩
    rw [pow_zero]
    exact val_one_eq_zero v hmul one_ne_zero
  | succ m ih =>
    have hpow_nz : t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ht_nz
    refine ⟨hpow_nz, ?_⟩
    rw [pow_succ, hmul (t ^ m) t ih.1 ht_nz, ih.2, ht_unif]

end Part5DifferentialOrders

end OMA.P_mo_389208

theorem OMA.solution : type_of% @OMA.S_mo_389208.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p _ k _ _ b
    exact OMA.P_mo_389208.artinSchreier_split k b
  · intro p _ R _ v hmul hultra y r hprod hnz hrnz hr hsep
    exact OMA.P_mo_389208.valuation_localization R v hmul hultra y r hprod hnz hrnz hr hsep
  · intro k _ r poles mults f a hm_pos hpoles hf_nz hf_deg
    exact OMA.P_mo_389208.multiplicity_and_deriv_criterion r poles mults f a hm_pos hpoles hf_nz hf_deg
  · exact OMA.P_mo_389208.counterexample_exists
  · intro p _ r hr mults hm_pos hm_ndvd
    refine ⟨OMA.P_mo_389208.twice_genus_even hr mults hm_pos hm_ndvd, ?_⟩
    intro R _ _ v hmul t ht_nz ht_unif n _
    exact OMA.P_mo_389208.uniformizer_pow_val v hmul t ht_nz ht_unif n
