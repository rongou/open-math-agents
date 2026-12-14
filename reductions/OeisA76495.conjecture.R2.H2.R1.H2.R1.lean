import OMAReductions.R_OeisA76495_conjecture_R2_H2_R1
import Mathlib

/-! Exponent boxes exclude eight primes. A uniform abundancy gap bounds the ninth. -/

namespace OMA.R_OeisA76495_conjecture_R2_H2_R1_H2_R1

open Finset ArithmeticFunction

private theorem eRatio_nonneg (p e : ℕ) : 0 ≤ (sigma 1 (p^e) : ℚ)/(p : ℚ)^e := by positivity

private theorem support_upper_of_vector {s : Finset ℕ} (hs : s.card=8)
    (v : Fin 8 → ℕ) (hmin : ∀ i, 3 ≤ v i)
    (hle : ∀ i, v i ≤ s.orderEmbOfFin hs i) :
    (∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) ≤ ∏ i : Fin 8, (v i:ℚ)/((v i:ℚ)-1) := by
  let f := s.orderEmbOfFin hs
  have hmap :
      (∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) = ∏ i : Fin 8, (f i:ℚ)/((f i:ℚ)-1) := by
    rw [← Finset.map_orderEmbOfFin_univ s hs,Finset.prod_map]
    simp [f]
  rw [hmap]
  apply Finset.prod_le_prod
  · intro i _
    have hf : 3 ≤ f i := (hmin i).trans (hle i)
    have hcast : (3:ℚ)≤f i := by exact_mod_cast hf
    exact div_nonneg (by linarith) (by linarith)
  · intro i _
    have hcast : (v i:ℚ)≤f i := by exact_mod_cast hle i
    have hv : (3:ℚ)≤v i := by exact_mod_cast hmin i
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

private theorem ranked_lower {s : Finset ℕ} (hs : s.card=8)
    (hps : ∀ p ∈ s, p.Prime ∧ 3≤p) :
    ∀ i : Fin 8, (![3,5,7,11,13,17,19,23] : Fin 8 → ℕ) i ≤ s.orderEmbOfFin hs i := by
  let v : Fin 8 → ℕ := ![3,5,7,11,13,17,19,23]
  have hfinite : ∀ i : Fin 8,
      ((Finset.range (v i)).filter (fun p => p.Prime ∧ 3≤p)).card ≤ i.val := by decide +kernel
  intro i
  change v i ≤ s.orderEmbOfFin hs i
  by_contra! hi
  let f := s.orderEmbOfFin hs
  let pre := Finset.Iic i
  have hsub : Finset.image f pre ⊆ (s.filter (· < v i)) := by
    apply Finset.image_subset_iff.mpr
    intro j hj
    have hji := Finset.mem_Iic.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, (f.monotone hji).trans_lt hi⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective pre f.injective,Fin.card_Iic] at hc
  have hsub' : s.filter (· < v i) ⊆ (Finset.range (v i)).filter (fun p => p.Prime ∧ 3≤p) := by
    intro p hp
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hps p hm⟩
  have := (Finset.card_le_card hsub').trans (hfinite i)
  omega

theorem eight_prime_upper {s : Finset ℕ} (hs : s.card=8)
    (hps : ∀ p ∈ s, p.Prime ∧ 3≤p) :
    (∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) < (10:ℚ)/3 := by
  have h := support_upper_of_vector hs (![3,5,7,11,13,17,19,23] : Fin 8 → ℕ)
    (by decide) (ranked_lower hs hps)
  exact h.trans_lt (by decide +kernel)

private theorem capped_support {s : Finset ℕ} (hs : s.card=8)
    (hps : ∀ p ∈ s, p.Prime ∧ 3≤p)
    (ha : (11997:ℚ)/4000 < ∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) :
    s ⊆ (Finset.range 41).filter (fun p => p.Prime ∧ 3≤p) := by
  have hlast : s.orderEmbOfFin hs 7 < 41 := by
    by_contra! h41
    let v : Fin 8 → ℕ := fun i => if i=7 then 41 else (![3,5,7,11,13,17,19,23] : Fin 8 → ℕ) i
    have hl : ∀ i, v i ≤ s.orderEmbOfFin hs i := by
      intro i
      by_cases hi : i=7
      · subst i
        simpa [v] using h41
      · simpa [v,hi] using ranked_lower hs hps i
    have h := support_upper_of_vector hs v (by decide) hl
    have hb : (∏ i : Fin 8, (v i:ℚ)/((v i:ℚ)-1)) ≤ (11997:ℚ)/4000 := by decide +kernel
    exact (not_le_of_gt ha) (h.trans hb)
  intro p hp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_,hps p hp⟩
  have hmap := Finset.map_orderEmbOfFin_univ s hs
  rw [← hmap] at hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
  exact ((s.orderEmbOfFin hs).monotone (show i ≤ (7 : Fin 8) from Fin.le_last i)).trans_lt hlast

set_option maxHeartbeats 500000 in
private theorem supports_checked :
    ∀ s ∈ ((Finset.range 41).filter (fun p => p.Prime ∧ 3≤p)).powersetCard 8,
       ((11997:ℚ)/4000 < ∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) →
       s={3,5,7,11,13,17,19,23} ∨ s={3,5,7,11,13,17,19,29} ∨
       s={3,5,7,11,13,17,19,31} ∨ s={3,5,7,11,13,17,19,37} := by decide +kernel

/-- The near-three upper product forces one of four supports. -/
theorem near_three_supports {s : Finset ℕ} (hs : s.card=8)
    (hps : ∀ p ∈ s, p.Prime ∧ 3≤p)
    (hprod : (11997:ℚ)/4000 < ∏ p ∈ s, (p:ℚ)/((p:ℚ)-1)) :
    s={3,5,7,11,13,17,19,23} ∨ s={3,5,7,11,13,17,19,29} ∨
    s={3,5,7,11,13,17,19,31} ∨ s={3,5,7,11,13,17,19,37} :=
  supports_checked _ (Finset.mem_powersetCard.mpr ⟨capped_support hs hps hprod,hs⟩) hprod

/-- Exactly eight factors force quotient three and one of four supports. -/
theorem eight_shapes {n : ℕ} (hn : Odd n) (hsq : ¬ IsSquare n)
    (hs : n.primeFactors.card=8) (hmod : sigma 1 n % n=5) :
    sigma 1 n=3*n+5 ∧
      (n.primeFactors={3,5,7,11,13,17,19,23} ∨ n.primeFactors={3,5,7,11,13,17,19,29} ∨
       n.primeFactors={3,5,7,11,13,17,19,31} ∨ n.primeFactors={3,5,7,11,13,17,19,37}) := by
  have hn0 : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
  have hnQ : (0:ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hps (p) (hp : p ∈ n.primeFactors) : p.Prime ∧ 3≤p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hne : p ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    exact ⟨hp',by have := hp'.two_le; omega⟩
  have hUpper : (sigma 1 n : ℚ)/n ≤ ∏ p ∈ n.primeFactors, (p:ℚ)/((p:ℚ)-1) := by
    have hh := SigmaFive.Four.ratio_prod_of_factorization hn0
    change (∏ p ∈ n.primeFactors, (sigma 1 (p^n.factorization p) : ℚ)/(p:ℚ)^n.factorization p)
      = (sigma 1 (n^1) : ℚ)/(n:ℚ)^1 at hh
    simp only [pow_one] at hh
    rw [←hh]
    exact Finset.prod_le_prod (fun p _ => eRatio_nonneg p _)
      (fun p hp => SigmaFive.Four.ratio_upper (hps p hp).1 _)
  have hEven := SigmaFive.even_sigma_of_odd_nonsquare hn0 hn hsq
  have hOdd := SigmaFive.odd_quotient_of_even_sigma hn hmod hEven
  have hnBig := SigmaFive.large_sigma_of_four_odd_factors hn (by omega)
  have he := Nat.mod_add_div (sigma 1 n) n
  rw [hmod] at he
  let k := sigma 1 n / n
  change 5+n*k=sigma 1 n at he
  have hlower : 1<k := by
    by_contra! hb
    have hm := Nat.mul_le_mul_left n hb
    omega
  have hratio := (hUpper.trans_lt (eight_prime_upper hs hps)).trans (by norm_num : (10:ℚ)/3 < 4)
  have hsig : sigma 1 n < 4*n := by
    have hm := (div_lt_iff₀ hnQ).mp hratio
    exact_mod_cast hm
  have hhigh : k<4 := by
    by_contra! hh
    have hm := Nat.mul_le_mul_left n hh
    omega
  have hk : k=3 := by
    change Odd k at hOdd
    obtain ⟨j,hj⟩ := hOdd
    omega
  have hEq : sigma 1 n=3*n+5 := by rw [←he,hk]; omega
  have h3 : (3:ℚ) < (sigma 1 n : ℚ)/n := by
    rw [lt_div_iff₀ hnQ,hEq]
    push_cast
    linarith
  have hprod := (show (11997:ℚ)/4000 < 3 by norm_num).trans (h3.trans_le hUpper)
  exact ⟨hEq,near_three_supports hs hps hprod⟩

theorem geometrical_ratio {p e : ℕ} (hp : p.Prime) :
    (((p:ℚ)-((p:ℚ)^e)⁻¹)/((p:ℚ)-1)) = (sigma 1 (p^e):ℚ)/(p:ℚ)^e := by
  exact (SigmaFive.Four.ratio_eq hp e).symm

theorem ratio_zero_le (p e : ℕ) (hp : p.Prime) :
    0 ≤ (((p:ℚ)-((p:ℚ)^e)⁻¹)/((p:ℚ)-1)) := by
  rw [geometrical_ratio hp]
  positivity

theorem ratio_mono_local {p e lo : ℕ} (hp : p.Prime) (hle : lo≤e) :
    (((p:ℚ)-((p:ℚ)^lo)⁻¹)/((p:ℚ)-1)) ≤ (((p:ℚ)-((p:ℚ)^e)⁻¹)/((p:ℚ)-1)) := by
  rw [geometrical_ratio hp,geometrical_ratio hp]
  exact SigmaFive.Four.ratio_mono hp hle

theorem ratio_le_limit {p e : ℕ} (hp : p.Prime) :
    (((p:ℚ)-((p:ℚ)^e)⁻¹)/((p:ℚ)-1)) ≤ (p:ℚ)/((p:ℚ)-1) := by
  rw [geometrical_ratio hp]
  exact SigmaFive.Four.ratio_upper hp e

theorem upper_box (p e lo : Fin 8 → ℕ) (fixed : Finset (Fin 8))
    (hp : ∀ i, (p i).Prime)
    (he : ∀ i ∈ fixed, e i=lo i)
    (hbox : (∏ i : Fin 8, if i∈fixed then (((p i:ℚ)-((p i:ℚ)^(lo i))⁻¹)/((p i:ℚ)-1))
          else (p i:ℚ)/((p i:ℚ)-1)) ≤ (11997:ℚ)/4000) :
    (∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) ≤ (11997:ℚ)/4000 := by
  apply le_trans _ hbox
  apply Finset.prod_le_prod (fun i _ => ratio_zero_le _ _ (hp i))
  intro i _
  split_ifs with hi
  · rw [he i hi]
  · exact ratio_le_limit (hp i)

theorem lower_box (p e lo : Fin 8 → ℕ) (hp : ∀ i, (p i).Prime)
    (he : ∀ i, lo i ≤ e i)
    (hbox : 3 + 5/(∏ i : Fin 8, (p i:ℚ)^(lo i)) <
      ∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(lo i))⁻¹)/((p i:ℚ)-1))) :
    3 + 5/(∏ i : Fin 8, (p i:ℚ)^(e i)) <
      ∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1)) := by
  have hle := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => ratio_zero_le _ (lo i) (hp i))
    (fun i _ => ratio_mono_local (hp i) (he i))
  change (∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(lo i))⁻¹)/((p i:ℚ)-1))) ≤
    (∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) at hle
  have hpos : 0 < ∏ i : Fin 8, (p i:ℚ)^(lo i) :=
    Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (hp i).pos) _)
  have hn : (∏ i : Fin 8, (p i:ℚ)^(lo i)) ≤ ∏ i : Fin 8, (p i:ℚ)^(e i) := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    exact fun i _ => pow_le_pow_right₀ (by exact_mod_cast (hp i).one_le) (he i)
  have hf := div_le_div_of_nonneg_left (show (0:ℚ)≤5 by decide) hpos hn
  linarith

/-- A factor of the divisor sum cannot have a support prime other than five. -/
theorem no_bad_factor {n p q : ℕ} (hn0 : n ≠ 0) (hmod : sigma 1 n % n=5)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hq5 : q≠5) :
    ¬ q ∣ ∑ i ∈ range (n.factorization p+1), p^i := by
  intro hd
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hfact : sigma 1 n = ∏ r ∈ n.primeFactors, sigma 1 (r ^ n.factorization r) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0]
    simp [Finsupp.prod, Nat.support_factorization]
  have hdivn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hdivs : q ∣ sigma 1 n := by
    rw [hfact]
    have hpart : q ∣ sigma 1 (p^n.factorization p) := by
      rw [sigma_one_apply_prime_pow hpp]
      exact hd
    exact hpart.trans (Finset.dvd_prod_of_mem _ hp)
  have hmul : q ∣ n*(sigma 1 n / n) := dvd_mul_of_dvd_left hdivn _
  have hdEq := Nat.mod_add_div (sigma 1 n) n
  rw [hmod] at hdEq
  have hdiv : q∣5 := (Nat.dvd_add_iff_left hmul).mpr (hdEq.symm ▸ hdivs)
  exact hq5 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_five).mp hdiv)

set_option maxHeartbeats 1500000 in
theorem certificate_23 (e : Fin 8 → ℕ) :
    let p : Fin 8 → ℕ := ![3,5,7,11,13,17,19,23]
    (∀ i, 1≤e i) → (∀ i j, p j ≠ 5 → ¬ p j ∣ ∑ a ∈ range (e i+1), (p i)^a) →
    ((∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) ≤ (11997:ℚ)/4000) ∨
      (3 + 5/(∏ i : Fin 8, (p i:ℚ)^(e i)) <
       ∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) := by
  intro p he avoid
  have hpr : ∀ i, (p i).Prime := by decide +kernel
  by_cases h0 : e (0:Fin 8)=1
  · refine Or.inl (upper_box p e ![1,1,1,1,1,1,1,1] {0} hpr ?_ (by decide +kernel))
    intro i hi
    fin_cases i
    · exact h0
    · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
  · by_cases h1 : e (1:Fin 8)=1
    · exfalso
      apply avoid 1 0 (by decide +kernel)
      rw [h1]
      decide +kernel
    · by_cases h2 : e (0:Fin 8)=2
      · exfalso
        apply avoid 0 4 (by decide +kernel)
        rw [h2]
        decide +kernel
      · by_cases h3 : e (2:Fin 8)=1
        · refine Or.inl (upper_box p e ![3,2,1,1,1,1,1,1] {2} hpr ?_ (by decide +kernel))
          intro i hi
          fin_cases i
          · exact ((by decide +kernel : ¬ (0:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact h3
          · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
        · by_cases h4 : e (0:Fin 8)=3
          · by_cases h5 : e (3:Fin 8)=1
            · exfalso
              apply avoid 3 0 (by decide +kernel)
              rw [h5]
              decide +kernel
            · by_cases h6 : e (1:Fin 8)=2
              · refine Or.inl (upper_box p e ![3,2,2,2,1,1,1,1] {0,1} hpr ?_ (by decide +kernel))
                intro i hi
                fin_cases i
                · exact h4
                · exact h6
                · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0,1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0,1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0,1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0,1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0,1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0,1}:Finset (Fin 8))) hi).elim
              · by_cases h7 : e (4:Fin 8)=1
                · exfalso
                  apply avoid 4 2 (by decide +kernel)
                  rw [h7]
                  decide +kernel
                · by_cases h8 : e (5:Fin 8)=1
                  · exfalso
                    apply avoid 5 0 (by decide +kernel)
                    rw [h8]
                    decide +kernel
                  · by_cases h9 : e (2:Fin 8)=2
                    · exfalso
                      apply avoid 2 0 (by decide +kernel)
                      rw [h9]
                      decide +kernel
                    · by_cases h10 : e (6:Fin 8)=1
                      · by_cases h11 : e (7:Fin 8)=1
                        · exfalso
                          apply avoid 7 0 (by decide +kernel)
                          rw [h11]
                          decide +kernel
                        · by_cases h12 : e (1:Fin 8)=3
                          · exfalso
                            apply avoid 1 0 (by decide +kernel)
                            rw [h12]
                            decide +kernel
                          · refine Or.inr (lower_box p e ![3,4,3,2,2,2,1,2] hpr ?_ (by decide +kernel))
                            intro i
                            fin_cases i
                            · exact Nat.le_of_eq h4.symm
                            · change 4 ≤ e (1:Fin 8)
                              have hb := he (1:Fin 8)
                              omega
                            · change 3 ≤ e (2:Fin 8)
                              have hb := he (2:Fin 8)
                              omega
                            · change 2 ≤ e (3:Fin 8)
                              have hb := he (3:Fin 8)
                              omega
                            · change 2 ≤ e (4:Fin 8)
                              have hb := he (4:Fin 8)
                              omega
                            · change 2 ≤ e (5:Fin 8)
                              have hb := he (5:Fin 8)
                              omega
                            · exact he 6
                            · change 2 ≤ e (7:Fin 8)
                              have hb := he (7:Fin 8)
                              omega
                      · refine Or.inr (lower_box p e ![3,3,3,2,2,2,2,1] hpr ?_ (by decide +kernel))
                        intro i
                        fin_cases i
                        · exact Nat.le_of_eq h4.symm
                        · change 3 ≤ e (1:Fin 8)
                          have hb := he (1:Fin 8)
                          omega
                        · change 3 ≤ e (2:Fin 8)
                          have hb := he (2:Fin 8)
                          omega
                        · change 2 ≤ e (3:Fin 8)
                          have hb := he (3:Fin 8)
                          omega
                        · change 2 ≤ e (4:Fin 8)
                          have hb := he (4:Fin 8)
                          omega
                        · change 2 ≤ e (5:Fin 8)
                          have hb := he (5:Fin 8)
                          omega
                        · change 2 ≤ e (6:Fin 8)
                          have hb := he (6:Fin 8)
                          omega
                        · exact he 7
          · by_cases h5 : e (3:Fin 8)=1
            · exfalso
              apply avoid 3 0 (by decide +kernel)
              rw [h5]
              decide +kernel
            · by_cases h6 : e (1:Fin 8)=2
              · by_cases h7 : e (4:Fin 8)=1
                · exfalso
                  apply avoid 4 2 (by decide +kernel)
                  rw [h7]
                  decide +kernel
                · by_cases h8 : e (0:Fin 8)=4
                  · exfalso
                    apply avoid 0 3 (by decide +kernel)
                    rw [h8]
                    decide +kernel
                  · by_cases h9 : e (5:Fin 8)=1
                    · exfalso
                      apply avoid 5 0 (by decide +kernel)
                      rw [h9]
                      decide +kernel
                    · refine Or.inr (lower_box p e ![5,2,2,2,2,2,1,1] hpr ?_ (by decide +kernel))
                      intro i
                      fin_cases i
                      · change 5 ≤ e (0:Fin 8)
                        have hb := he (0:Fin 8)
                        omega
                      · exact Nat.le_of_eq h6.symm
                      · change 2 ≤ e (2:Fin 8)
                        have hb := he (2:Fin 8)
                        omega
                      · change 2 ≤ e (3:Fin 8)
                        have hb := he (3:Fin 8)
                        omega
                      · change 2 ≤ e (4:Fin 8)
                        have hb := he (4:Fin 8)
                        omega
                      · change 2 ≤ e (5:Fin 8)
                        have hb := he (5:Fin 8)
                        omega
                      · exact he 6
                      · exact he 7
              · by_cases h7 : e (4:Fin 8)=1
                · exfalso
                  apply avoid 4 2 (by decide +kernel)
                  rw [h7]
                  decide +kernel
                · refine Or.inr (lower_box p e ![4,3,2,2,2,1,1,1] hpr ?_ (by decide +kernel))
                  intro i
                  fin_cases i
                  · change 4 ≤ e (0:Fin 8)
                    have hb := he (0:Fin 8)
                    omega
                  · change 3 ≤ e (1:Fin 8)
                    have hb := he (1:Fin 8)
                    omega
                  · change 2 ≤ e (2:Fin 8)
                    have hb := he (2:Fin 8)
                    omega
                  · change 2 ≤ e (3:Fin 8)
                    have hb := he (3:Fin 8)
                    omega
                  · change 2 ≤ e (4:Fin 8)
                    have hb := he (4:Fin 8)
                    omega
                  · exact he 5
                  · exact he 6
                  · exact he 7

set_option maxHeartbeats 1500000 in
theorem certificate_29 (e : Fin 8 → ℕ) :
    let p : Fin 8 → ℕ := ![3,5,7,11,13,17,19,29]
    (∀ i, 1≤e i) → (∀ i j, p j ≠ 5 → ¬ p j ∣ ∑ a ∈ range (e i+1), (p i)^a) →
    ((∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) ≤ (11997:ℚ)/4000) ∨
      (3 + 5/(∏ i : Fin 8, (p i:ℚ)^(e i)) <
       ∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) := by
  intro p he avoid
  have hpr : ∀ i, (p i).Prime := by decide +kernel
  by_cases h0 : e (0:Fin 8)=1
  · refine Or.inl (upper_box p e ![1,1,1,1,1,1,1,1] {0} hpr ?_ (by decide +kernel))
    intro i hi
    fin_cases i
    · exact h0
    · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
  · by_cases h1 : e (1:Fin 8)=1
    · exfalso
      apply avoid 1 0 (by decide +kernel)
      rw [h1]
      decide +kernel
    · by_cases h2 : e (0:Fin 8)=2
      · exfalso
        apply avoid 0 4 (by decide +kernel)
        rw [h2]
        decide +kernel
      · by_cases h3 : e (2:Fin 8)=1
        · refine Or.inl (upper_box p e ![3,2,1,1,1,1,1,1] {2} hpr ?_ (by decide +kernel))
          intro i hi
          fin_cases i
          · exact ((by decide +kernel : ¬ (0:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact h3
          · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
        · by_cases h4 : e (0:Fin 8)=3
          · refine Or.inl (upper_box p e ![3,2,2,1,1,1,1,1] {0} hpr ?_ (by decide +kernel))
            intro i hi
            fin_cases i
            · exact h4
            · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
          · by_cases h5 : e (3:Fin 8)=1
            · exfalso
              apply avoid 3 0 (by decide +kernel)
              rw [h5]
              decide +kernel
            · by_cases h6 : e (1:Fin 8)=2
              · by_cases h7 : e (4:Fin 8)=1
                · exfalso
                  apply avoid 4 2 (by decide +kernel)
                  rw [h7]
                  decide +kernel
                · by_cases h8 : e (0:Fin 8)=4
                  · exfalso
                    apply avoid 0 3 (by decide +kernel)
                    rw [h8]
                    decide +kernel
                  · by_cases h9 : e (5:Fin 8)=1
                    · exfalso
                      apply avoid 5 0 (by decide +kernel)
                      rw [h9]
                      decide +kernel
                    · by_cases h10 : e (2:Fin 8)=2
                      · exfalso
                        apply avoid 2 0 (by decide +kernel)
                        rw [h10]
                        decide +kernel
                      · by_cases h11 : e (6:Fin 8)=1
                        · refine Or.inl (upper_box p e ![5,2,3,2,2,2,1,1] {1,6} hpr ?_ (by decide +kernel))
                          intro i hi
                          fin_cases i
                          · exact ((by decide +kernel : ¬ (0:Fin 8) ∈ ({1,6}:Finset (Fin 8))) hi).elim
                          · exact h6
                          · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({1,6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({1,6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({1,6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({1,6}:Finset (Fin 8))) hi).elim
                          · exact h11
                          · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({1,6}:Finset (Fin 8))) hi).elim
                        · by_cases h12 : e (0:Fin 8)=5
                          · exfalso
                            apply avoid 0 2 (by decide +kernel)
                            rw [h12]
                            decide +kernel
                          · by_cases h13 : e (7:Fin 8)=1
                            · exfalso
                              apply avoid 7 0 (by decide +kernel)
                              rw [h13]
                              decide +kernel
                            · by_cases h14 : e (3:Fin 8)=2
                              · exfalso
                                apply avoid 3 2 (by decide +kernel)
                                rw [h14]
                                decide +kernel
                              · by_cases h15 : e (0:Fin 8)=6
                                · by_cases h16 : e (4:Fin 8)=2
                                  · exfalso
                                    apply avoid 4 0 (by decide +kernel)
                                    rw [h16]
                                    decide +kernel
                                  · by_cases h17 : e (2:Fin 8)=3
                                    · by_cases h18 : e (5:Fin 8)=2
                                      · by_cases h19 : e (6:Fin 8)=2
                                        · exfalso
                                          apply avoid 6 0 (by decide +kernel)
                                          rw [h19]
                                          decide +kernel
                                        · refine Or.inr (lower_box p e ![6,2,3,3,3,2,3,2] hpr ?_ (by decide +kernel))
                                          intro i
                                          fin_cases i
                                          · exact Nat.le_of_eq h15.symm
                                          · exact Nat.le_of_eq h6.symm
                                          · exact Nat.le_of_eq h17.symm
                                          · change 3 ≤ e (3:Fin 8)
                                            have hb := he (3:Fin 8)
                                            omega
                                          · change 3 ≤ e (4:Fin 8)
                                            have hb := he (4:Fin 8)
                                            omega
                                          · exact Nat.le_of_eq h18.symm
                                          · change 3 ≤ e (6:Fin 8)
                                            have hb := he (6:Fin 8)
                                            omega
                                          · change 2 ≤ e (7:Fin 8)
                                            have hb := he (7:Fin 8)
                                            omega
                                      · refine Or.inr (lower_box p e ![6,2,3,3,3,3,2,2] hpr ?_ (by decide +kernel))
                                        intro i
                                        fin_cases i
                                        · exact Nat.le_of_eq h15.symm
                                        · exact Nat.le_of_eq h6.symm
                                        · exact Nat.le_of_eq h17.symm
                                        · change 3 ≤ e (3:Fin 8)
                                          have hb := he (3:Fin 8)
                                          omega
                                        · change 3 ≤ e (4:Fin 8)
                                          have hb := he (4:Fin 8)
                                          omega
                                        · change 3 ≤ e (5:Fin 8)
                                          have hb := he (5:Fin 8)
                                          omega
                                        · change 2 ≤ e (6:Fin 8)
                                          have hb := he (6:Fin 8)
                                          omega
                                        · change 2 ≤ e (7:Fin 8)
                                          have hb := he (7:Fin 8)
                                          omega
                                    · refine Or.inr (lower_box p e ![6,2,4,3,3,2,2,2] hpr ?_ (by decide +kernel))
                                      intro i
                                      fin_cases i
                                      · exact Nat.le_of_eq h15.symm
                                      · exact Nat.le_of_eq h6.symm
                                      · change 4 ≤ e (2:Fin 8)
                                        have hb := he (2:Fin 8)
                                        omega
                                      · change 3 ≤ e (3:Fin 8)
                                        have hb := he (3:Fin 8)
                                        omega
                                      · change 3 ≤ e (4:Fin 8)
                                        have hb := he (4:Fin 8)
                                        omega
                                      · change 2 ≤ e (5:Fin 8)
                                        have hb := he (5:Fin 8)
                                        omega
                                      · change 2 ≤ e (6:Fin 8)
                                        have hb := he (6:Fin 8)
                                        omega
                                      · change 2 ≤ e (7:Fin 8)
                                        have hb := he (7:Fin 8)
                                        omega
                                · by_cases h16 : e (4:Fin 8)=2
                                  · exfalso
                                    apply avoid 4 0 (by decide +kernel)
                                    rw [h16]
                                    decide +kernel
                                  · refine Or.inr (lower_box p e ![7,2,3,3,3,2,2,2] hpr ?_ (by decide +kernel))
                                    intro i
                                    fin_cases i
                                    · change 7 ≤ e (0:Fin 8)
                                      have hb := he (0:Fin 8)
                                      omega
                                    · exact Nat.le_of_eq h6.symm
                                    · change 3 ≤ e (2:Fin 8)
                                      have hb := he (2:Fin 8)
                                      omega
                                    · change 3 ≤ e (3:Fin 8)
                                      have hb := he (3:Fin 8)
                                      omega
                                    · change 3 ≤ e (4:Fin 8)
                                      have hb := he (4:Fin 8)
                                      omega
                                    · change 2 ≤ e (5:Fin 8)
                                      have hb := he (5:Fin 8)
                                      omega
                                    · change 2 ≤ e (6:Fin 8)
                                      have hb := he (6:Fin 8)
                                      omega
                                    · change 2 ≤ e (7:Fin 8)
                                      have hb := he (7:Fin 8)
                                      omega
              · by_cases h7 : e (4:Fin 8)=1
                · exfalso
                  apply avoid 4 2 (by decide +kernel)
                  rw [h7]
                  decide +kernel
                · by_cases h8 : e (0:Fin 8)=4
                  · exfalso
                    apply avoid 0 3 (by decide +kernel)
                    rw [h8]
                    decide +kernel
                  · by_cases h9 : e (5:Fin 8)=1
                    · exfalso
                      apply avoid 5 0 (by decide +kernel)
                      rw [h9]
                      decide +kernel
                    · by_cases h10 : e (2:Fin 8)=2
                      · exfalso
                        apply avoid 2 0 (by decide +kernel)
                        rw [h10]
                        decide +kernel
                      · refine Or.inr (lower_box p e ![5,3,3,2,2,2,1,1] hpr ?_ (by decide +kernel))
                        intro i
                        fin_cases i
                        · change 5 ≤ e (0:Fin 8)
                          have hb := he (0:Fin 8)
                          omega
                        · change 3 ≤ e (1:Fin 8)
                          have hb := he (1:Fin 8)
                          omega
                        · change 3 ≤ e (2:Fin 8)
                          have hb := he (2:Fin 8)
                          omega
                        · change 2 ≤ e (3:Fin 8)
                          have hb := he (3:Fin 8)
                          omega
                        · change 2 ≤ e (4:Fin 8)
                          have hb := he (4:Fin 8)
                          omega
                        · change 2 ≤ e (5:Fin 8)
                          have hb := he (5:Fin 8)
                          omega
                        · exact he 6
                        · exact he 7

set_option maxHeartbeats 1500000 in
theorem certificate_31 (e : Fin 8 → ℕ) :
    let p : Fin 8 → ℕ := ![3,5,7,11,13,17,19,31]
    (∀ i, 1≤e i) → (∀ i j, p j ≠ 5 → ¬ p j ∣ ∑ a ∈ range (e i+1), (p i)^a) →
    ((∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) ≤ (11997:ℚ)/4000) ∨
      (3 + 5/(∏ i : Fin 8, (p i:ℚ)^(e i)) <
       ∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) := by
  intro p he avoid
  have hpr : ∀ i, (p i).Prime := by decide +kernel
  by_cases h0 : e (0:Fin 8)=1
  · refine Or.inl (upper_box p e ![1,1,1,1,1,1,1,1] {0} hpr ?_ (by decide +kernel))
    intro i hi
    fin_cases i
    · exact h0
    · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
  · by_cases h1 : e (1:Fin 8)=1
    · exfalso
      apply avoid 1 0 (by decide +kernel)
      rw [h1]
      decide +kernel
    · by_cases h2 : e (0:Fin 8)=2
      · exfalso
        apply avoid 0 4 (by decide +kernel)
        rw [h2]
        decide +kernel
      · by_cases h3 : e (2:Fin 8)=1
        · refine Or.inl (upper_box p e ![3,2,1,1,1,1,1,1] {2} hpr ?_ (by decide +kernel))
          intro i hi
          fin_cases i
          · exact ((by decide +kernel : ¬ (0:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact h3
          · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
        · by_cases h4 : e (0:Fin 8)=3
          · refine Or.inl (upper_box p e ![3,2,2,1,1,1,1,1] {0} hpr ?_ (by decide +kernel))
            intro i hi
            fin_cases i
            · exact h4
            · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
          · by_cases h5 : e (3:Fin 8)=1
            · exfalso
              apply avoid 3 0 (by decide +kernel)
              rw [h5]
              decide +kernel
            · by_cases h6 : e (1:Fin 8)=2
              · exfalso
                apply avoid 1 7 (by decide +kernel)
                rw [h6]
                decide +kernel
              · by_cases h7 : e (4:Fin 8)=1
                · exfalso
                  apply avoid 4 2 (by decide +kernel)
                  rw [h7]
                  decide +kernel
                · by_cases h8 : e (0:Fin 8)=4
                  · exfalso
                    apply avoid 0 3 (by decide +kernel)
                    rw [h8]
                    decide +kernel
                  · by_cases h9 : e (5:Fin 8)=1
                    · exfalso
                      apply avoid 5 0 (by decide +kernel)
                      rw [h9]
                      decide +kernel
                    · by_cases h10 : e (2:Fin 8)=2
                      · exfalso
                        apply avoid 2 0 (by decide +kernel)
                        rw [h10]
                        decide +kernel
                      · by_cases h11 : e (6:Fin 8)=1
                        · by_cases h12 : e (1:Fin 8)=3
                          · exfalso
                            apply avoid 1 0 (by decide +kernel)
                            rw [h12]
                            decide +kernel
                          · by_cases h13 : e (0:Fin 8)=5
                            · exfalso
                              apply avoid 0 2 (by decide +kernel)
                              rw [h13]
                              decide +kernel
                            · refine Or.inr (lower_box p e ![6,4,3,2,2,2,1,1] hpr ?_ (by decide +kernel))
                              intro i
                              fin_cases i
                              · change 6 ≤ e (0:Fin 8)
                                have hb := he (0:Fin 8)
                                omega
                              · change 4 ≤ e (1:Fin 8)
                                have hb := he (1:Fin 8)
                                omega
                              · change 3 ≤ e (2:Fin 8)
                                have hb := he (2:Fin 8)
                                omega
                              · change 2 ≤ e (3:Fin 8)
                                have hb := he (3:Fin 8)
                                omega
                              · change 2 ≤ e (4:Fin 8)
                                have hb := he (4:Fin 8)
                                omega
                              · change 2 ≤ e (5:Fin 8)
                                have hb := he (5:Fin 8)
                                omega
                              · exact he 6
                              · exact he 7
                        · refine Or.inr (lower_box p e ![5,3,3,2,2,2,2,1] hpr ?_ (by decide +kernel))
                          intro i
                          fin_cases i
                          · change 5 ≤ e (0:Fin 8)
                            have hb := he (0:Fin 8)
                            omega
                          · change 3 ≤ e (1:Fin 8)
                            have hb := he (1:Fin 8)
                            omega
                          · change 3 ≤ e (2:Fin 8)
                            have hb := he (2:Fin 8)
                            omega
                          · change 2 ≤ e (3:Fin 8)
                            have hb := he (3:Fin 8)
                            omega
                          · change 2 ≤ e (4:Fin 8)
                            have hb := he (4:Fin 8)
                            omega
                          · change 2 ≤ e (5:Fin 8)
                            have hb := he (5:Fin 8)
                            omega
                          · change 2 ≤ e (6:Fin 8)
                            have hb := he (6:Fin 8)
                            omega
                          · exact he 7

set_option maxHeartbeats 1500000 in
theorem certificate_37 (e : Fin 8 → ℕ) :
    let p : Fin 8 → ℕ := ![3,5,7,11,13,17,19,37]
    (∀ i, 1≤e i) → (∀ i j, p j ≠ 5 → ¬ p j ∣ ∑ a ∈ range (e i+1), (p i)^a) →
    ((∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) ≤ (11997:ℚ)/4000) ∨
      (3 + 5/(∏ i : Fin 8, (p i:ℚ)^(e i)) <
       ∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) := by
  intro p he avoid
  have hpr : ∀ i, (p i).Prime := by decide +kernel
  by_cases h0 : e (0:Fin 8)=1
  · refine Or.inl (upper_box p e ![1,1,1,1,1,1,1,1] {0} hpr ?_ (by decide +kernel))
    intro i hi
    fin_cases i
    · exact h0
    · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
    · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
  · by_cases h1 : e (1:Fin 8)=1
    · exfalso
      apply avoid 1 0 (by decide +kernel)
      rw [h1]
      decide +kernel
    · by_cases h2 : e (0:Fin 8)=2
      · exfalso
        apply avoid 0 4 (by decide +kernel)
        rw [h2]
        decide +kernel
      · by_cases h3 : e (2:Fin 8)=1
        · refine Or.inl (upper_box p e ![3,2,1,1,1,1,1,1] {2} hpr ?_ (by decide +kernel))
          intro i hi
          fin_cases i
          · exact ((by decide +kernel : ¬ (0:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact h3
          · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
          · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({2}:Finset (Fin 8))) hi).elim
        · by_cases h4 : e (0:Fin 8)=3
          · refine Or.inl (upper_box p e ![3,2,2,1,1,1,1,1] {0} hpr ?_ (by decide +kernel))
            intro i hi
            fin_cases i
            · exact h4
            · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
            · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({0}:Finset (Fin 8))) hi).elim
          · by_cases h5 : e (3:Fin 8)=1
            · exfalso
              apply avoid 3 0 (by decide +kernel)
              rw [h5]
              decide +kernel
            · by_cases h6 : e (1:Fin 8)=2
              · refine Or.inl (upper_box p e ![4,2,2,2,1,1,1,1] {1} hpr ?_ (by decide +kernel))
                intro i hi
                fin_cases i
                · exact ((by decide +kernel : ¬ (0:Fin 8) ∈ ({1}:Finset (Fin 8))) hi).elim
                · exact h6
                · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (6:Fin 8) ∈ ({1}:Finset (Fin 8))) hi).elim
                · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({1}:Finset (Fin 8))) hi).elim
              · by_cases h7 : e (4:Fin 8)=1
                · exfalso
                  apply avoid 4 2 (by decide +kernel)
                  rw [h7]
                  decide +kernel
                · by_cases h8 : e (0:Fin 8)=4
                  · exfalso
                    apply avoid 0 3 (by decide +kernel)
                    rw [h8]
                    decide +kernel
                  · by_cases h9 : e (5:Fin 8)=1
                    · exfalso
                      apply avoid 5 0 (by decide +kernel)
                      rw [h9]
                      decide +kernel
                    · by_cases h10 : e (2:Fin 8)=2
                      · exfalso
                        apply avoid 2 0 (by decide +kernel)
                        rw [h10]
                        decide +kernel
                      · by_cases h11 : e (6:Fin 8)=1
                        · refine Or.inl (upper_box p e ![5,3,3,2,2,2,1,1] {6} hpr ?_ (by decide +kernel))
                          intro i hi
                          fin_cases i
                          · exact ((by decide +kernel : ¬ (0:Fin 8) ∈ ({6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (1:Fin 8) ∈ ({6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (2:Fin 8) ∈ ({6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (3:Fin 8) ∈ ({6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (4:Fin 8) ∈ ({6}:Finset (Fin 8))) hi).elim
                          · exact ((by decide +kernel : ¬ (5:Fin 8) ∈ ({6}:Finset (Fin 8))) hi).elim
                          · exact h11
                          · exact ((by decide +kernel : ¬ (7:Fin 8) ∈ ({6}:Finset (Fin 8))) hi).elim
                        · by_cases h12 : e (1:Fin 8)=3
                          · exfalso
                            apply avoid 1 0 (by decide +kernel)
                            rw [h12]
                            decide +kernel
                          · by_cases h13 : e (0:Fin 8)=5
                            · exfalso
                              apply avoid 0 2 (by decide +kernel)
                              rw [h13]
                              decide +kernel
                            · by_cases h14 : e (3:Fin 8)=2
                              · exfalso
                                apply avoid 3 2 (by decide +kernel)
                                rw [h14]
                                decide +kernel
                              · by_cases h15 : e (7:Fin 8)=1
                                · exfalso
                                  apply avoid 7 6 (by decide +kernel)
                                  rw [h15]
                                  decide +kernel
                                · by_cases h16 : e (0:Fin 8)=6
                                  · by_cases h17 : e (4:Fin 8)=2
                                    · exfalso
                                      apply avoid 4 0 (by decide +kernel)
                                      rw [h17]
                                      decide +kernel
                                    · by_cases h18 : e (2:Fin 8)=3
                                      · by_cases h19 : e (1:Fin 8)=4
                                        · exfalso
                                          apply avoid 1 3 (by decide +kernel)
                                          rw [h19]
                                          decide +kernel
                                        · refine Or.inr (lower_box p e ![6,5,3,3,3,2,2,2] hpr ?_ (by decide +kernel))
                                          intro i
                                          fin_cases i
                                          · exact Nat.le_of_eq h16.symm
                                          · change 5 ≤ e (1:Fin 8)
                                            have hb := he (1:Fin 8)
                                            omega
                                          · exact Nat.le_of_eq h18.symm
                                          · change 3 ≤ e (3:Fin 8)
                                            have hb := he (3:Fin 8)
                                            omega
                                          · change 3 ≤ e (4:Fin 8)
                                            have hb := he (4:Fin 8)
                                            omega
                                          · change 2 ≤ e (5:Fin 8)
                                            have hb := he (5:Fin 8)
                                            omega
                                          · change 2 ≤ e (6:Fin 8)
                                            have hb := he (6:Fin 8)
                                            omega
                                          · change 2 ≤ e (7:Fin 8)
                                            have hb := he (7:Fin 8)
                                            omega
                                      · refine Or.inr (lower_box p e ![6,4,4,3,3,2,2,2] hpr ?_ (by decide +kernel))
                                        intro i
                                        fin_cases i
                                        · exact Nat.le_of_eq h16.symm
                                        · change 4 ≤ e (1:Fin 8)
                                          have hb := he (1:Fin 8)
                                          omega
                                        · change 4 ≤ e (2:Fin 8)
                                          have hb := he (2:Fin 8)
                                          omega
                                        · change 3 ≤ e (3:Fin 8)
                                          have hb := he (3:Fin 8)
                                          omega
                                        · change 3 ≤ e (4:Fin 8)
                                          have hb := he (4:Fin 8)
                                          omega
                                        · change 2 ≤ e (5:Fin 8)
                                          have hb := he (5:Fin 8)
                                          omega
                                        · change 2 ≤ e (6:Fin 8)
                                          have hb := he (6:Fin 8)
                                          omega
                                        · change 2 ≤ e (7:Fin 8)
                                          have hb := he (7:Fin 8)
                                          omega
                                  · by_cases h17 : e (4:Fin 8)=2
                                    · exfalso
                                      apply avoid 4 0 (by decide +kernel)
                                      rw [h17]
                                      decide +kernel
                                    · refine Or.inr (lower_box p e ![7,4,3,3,3,2,2,2] hpr ?_ (by decide +kernel))
                                      intro i
                                      fin_cases i
                                      · change 7 ≤ e (0:Fin 8)
                                        have hb := he (0:Fin 8)
                                        omega
                                      · change 4 ≤ e (1:Fin 8)
                                        have hb := he (1:Fin 8)
                                        omega
                                      · change 3 ≤ e (2:Fin 8)
                                        have hb := he (2:Fin 8)
                                        omega
                                      · change 3 ≤ e (3:Fin 8)
                                        have hb := he (3:Fin 8)
                                        omega
                                      · change 3 ≤ e (4:Fin 8)
                                        have hb := he (4:Fin 8)
                                        omega
                                      · change 2 ≤ e (5:Fin 8)
                                        have hb := he (5:Fin 8)
                                        omega
                                      · change 2 ≤ e (6:Fin 8)
                                        have hb := he (6:Fin 8)
                                        omega
                                      · change 2 ≤ e (7:Fin 8)
                                        have hb := he (7:Fin 8)
                                        omega

private theorem vector_gap {n : ℕ} {s : Finset ℕ} (p : Fin 8 → ℕ)
    (hinj : Function.Injective p) (hs : s=(univ : Finset (Fin 8)).image p)
    (hsub : s ⊆ n.primeFactors) (hn0 : n ≠ 0) (hmod : sigma 1 n % n=5)
    (check : ∀ e : Fin 8 → ℕ, (∀ i, 1≤e i) →
      (∀ i j, p j ≠ 5 → ¬ p j ∣ ∑ a ∈ range (e i+1), (p i)^a) →
      ((∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1))) ≤ (11997:ℚ)/4000) ∨
      (3 + 5/(∏ i : Fin 8, (p i:ℚ)^(e i)) <
        ∏ i : Fin 8, (((p i:ℚ)-((p i:ℚ)^(e i))⁻¹)/((p i:ℚ)-1)))) :
    ((∏ q ∈ s, (((q:ℚ)-((q:ℚ)^n.factorization q)⁻¹)/((q:ℚ)-1))) ≤ (11997:ℚ)/4000) ∨
      (3 + 5/(∏ q ∈ s, (q:ℚ)^n.factorization q) <
        ∏ q ∈ s, (((q:ℚ)-((q:ℚ)^n.factorization q)⁻¹)/((q:ℚ)-1))) := by
  have hm (i) : p i∈n.primeFactors := hsub (hs.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let e := fun i => n.factorization (p i)
  have hpos (i) : 1 ≤ e i := by
    have hi := hm i
    rw [← Nat.support_factorization] at hi
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hv := check e hpos (fun i j hj => no_bad_factor hn0 hmod (hm i) (hm j) hj)
  simpa only [hs,Finset.prod_image hinj.injOn,e] using hv

theorem eight_ratio_gap {n : ℕ} {s : Finset ℕ} (hs : s.card=8)
    (hsub : s ⊆ n.primeFactors) (hn : Odd n) (hn0 : n ≠ 0) (hmod : sigma 1 n % n=5) :
    ((∏ q ∈ s, (((q:ℚ)-((q:ℚ)^n.factorization q)⁻¹)/((q:ℚ)-1))) ≤ (11997:ℚ)/4000) ∨
      (3 + 5/(∏ q ∈ s, (q:ℚ)^n.factorization q) <
        ∏ q ∈ s, (((q:ℚ)-((q:ℚ)^n.factorization q)⁻¹)/((q:ℚ)-1))) := by
  have hprime (q) (hq : q∈s) : q.Prime :=
    Nat.prime_of_mem_primeFactors (hsub hq)
  have hps (q) (hq : q∈s) : q.Prime ∧ 3≤q := by
    have hp := hprime q hq
    have hne : q ≠ 2 := fun he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors (hsub hq))
    exact ⟨hp,by have := hp.two_le; omega⟩
  by_cases hl : (∏ q ∈ s, (q:ℚ)/((q:ℚ)-1)) ≤ (11997:ℚ)/4000
  · left
    exact (Finset.prod_le_prod (fun q hq => ratio_zero_le _ _ (hprime q hq))
      (fun q hq => ratio_le_limit (hprime q hq))).trans hl
  · rcases near_three_supports hs hps (lt_of_not_ge hl) with h23 | h29 | h31 | h37
    · exact vector_gap (![3,5,7,11,13,17,19,23]) (by decide +kernel)
        (by rw [h23]; decide +kernel) hsub hn0 hmod certificate_23
    · exact vector_gap (![3,5,7,11,13,17,19,29]) (by decide +kernel)
        (by rw [h29]; decide +kernel) hsub hn0 hmod certificate_29
    · exact vector_gap (![3,5,7,11,13,17,19,31]) (by decide +kernel)
        (by rw [h31]; decide +kernel) hsub hn0 hmod certificate_31
    · exact vector_gap (![3,5,7,11,13,17,19,37]) (by decide +kernel)
        (by rw [h37]; decide +kernel) hsub hn0 hmod certificate_37

private theorem sigma_ratio {n : ℕ} (hn : n≠0) :
    (∏ q ∈ n.primeFactors, (((q:ℚ)-((q:ℚ)^n.factorization q)⁻¹)/((q:ℚ)-1))) =
      (sigma 1 n:ℚ)/n := by
  have hr := SigmaFive.Four.ratio_prod_of_factorization hn
  change (∏ q ∈ n.primeFactors, (sigma 1 (q^n.factorization q):ℚ)/(q:ℚ)^n.factorization q) =
    (sigma 1 (n^1):ℚ)/(n:ℚ)^1 at hr
  simp only [pow_one] at hr
  rw [←hr]
  exact Finset.prod_congr rfl (fun q hq => geometrical_ratio (Nat.prime_of_mem_primeFactors hq))

private theorem prime_ratio_anti {p q : ℕ} (hp : 1<p) (hpq : p≤q) :
    (q:ℚ)/((q:ℚ)-1) ≤ (p:ℚ)/((p:ℚ)-1) := by
  have hpa : (1:ℚ)<p := by exact_mod_cast hp
  have hle : (p:ℚ)≤q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The audited exponent boxes eliminate exactly eight support primes. -/
theorem no_eight {n : ℕ} (hn : Odd n) (hnsq : ¬ IsSquare n)
    (hs : n.primeFactors.card=8) : sigma 1 n % n ≠ 5 := by
  intro hmod
  have hn0 : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  have hnPos : (0:ℚ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have heq := (eight_shapes hn hnsq hs hmod).1
  have hr := sigma_ratio hn0
  have hp : (∏ q ∈ n.primeFactors, (q:ℚ)^n.factorization q) = (n:ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have he : (sigma 1 n:ℚ)/n = 3 + 5/(n:ℚ) := by rw [heq]; push_cast; field_simp
  rcases eight_ratio_gap hs (by rfl) hn hn0 hmod with hlo | hup
  · rw [hr,he] at hlo
    have hpos : 0<(5:ℚ)/n := div_pos (by norm_num) hnPos
    linarith
  · rw [hr,he,hp] at hup
    exact (lt_irrefl _) hup

private theorem primeFacts_of_odd {n : ℕ} (hn : Odd n) {q : ℕ} (hq : q∈n.primeFactors) :
    q.Prime ∧ 3≤q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hne : q≠2 := fun he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hq)
  exact ⟨hp,by have := hp.two_le; omega⟩

/-- A nine-prime nonsquare still has quotient three. -/
theorem nine_sigma_eq {n : ℕ} (hn : Odd n) (hsq : ¬ IsSquare n)
    (hs : n.primeFactors.card=9) (hmod : sigma 1 n % n=5) :
    sigma 1 n=3*n+5 := by
  classical
  have hn0 : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  have h29 : ∃ r∈n.primeFactors, 29≤r := by
    by_contra! h
    have hsub : n.primeFactors ⊆ (range 29).filter (fun q => q.Prime ∧ 3≤q) :=
      fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h q hq),primeFacts_of_odd hn hq⟩
    have hc := Finset.card_le_card hsub
    rw [hs,show ((range 29).filter (fun q => q.Prime ∧ 3≤q)).card=8 by decide +kernel] at hc
    omega
  obtain ⟨r,hr,hr29⟩ := h29
  let s := n.primeFactors.erase r
  have hs8 : s.card=8 := by simp [s,Finset.card_erase_of_mem hr,hs]
  have hsub : s ⊆ n.primeFactors := Finset.erase_subset _ _
  have hu8 := eight_prime_upper hs8 (fun q hq => primeFacts_of_odd hn (hsub hq))
  have h29Q : (r:ℚ)/((r:ℚ)-1) ≤ (29:ℚ)/28 := by
    have hh := prime_ratio_anti (show 1<29 by decide) hr29
    norm_num at hh ⊢
    exact hh
  have hP : (∏ q ∈ n.primeFactors, (q:ℚ)/((q:ℚ)-1)) < 4 := by
    have hf : (∏ q ∈ s, (q:ℚ)/((q:ℚ)-1)) * ((r:ℚ)/((r:ℚ)-1)) =
        ∏ q ∈ n.primeFactors, (q:ℚ)/((q:ℚ)-1) := Finset.prod_erase_mul _ _ hr
    rw [← hf]
    have hrpos : 0 < (r:ℚ)/((r:ℚ)-1) := by
      have h := (show (29:ℚ)≤r by exact_mod_cast hr29)
      exact div_pos (by linarith) (by linarith)
    have h1 := mul_lt_mul_of_pos_right hu8 hrpos
    have h2 := mul_le_mul_of_nonneg_left h29Q (show 0≤(10:ℚ)/3 by norm_num)
    linarith
  have hu := Finset.prod_le_prod (s:=n.primeFactors)
    (fun q hq => ratio_zero_le q (n.factorization q) (Nat.prime_of_mem_primeFactors hq))
    (fun q hq => ratio_le_limit (Nat.prime_of_mem_primeFactors hq))
  rw [sigma_ratio hn0] at hu
  have hq := (div_lt_iff₀ (show (0:ℚ)<n by exact_mod_cast Nat.pos_of_ne_zero hn0)).mp (hu.trans_lt hP)
  have hsig : sigma 1 n<4*n := by exact_mod_cast hq
  have he := Nat.mod_add_div (sigma 1 n) n
  rw [hmod] at he
  let k := sigma 1 n / n
  change 5+n*k=sigma 1 n at he
  have hl := SigmaFive.large_sigma_of_four_odd_factors hn (by omega : 4≤n.primeFactors.card)
  have h1 : 1<k := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left n hh
    omega
  have h4 : k<4 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left n hh
    omega
  have hk := SigmaFive.odd_quotient_of_even_sigma hn hmod
    (SigmaFive.even_sigma_of_odd_nonsquare hn0 hn hsq)
  change Odd k at hk
  have h3 : k=3 := by obtain ⟨j,hj⟩ := hk; omega
  rw [←he,h3]
  omega

/-- A nine-prime counterexample with remainder five has no support prime
at or above four thousand. -/
theorem nine_prime_cap {n r : ℕ} (hn : Odd n) (hsq : ¬ IsSquare n)
    (hs : n.primeFactors.card=9) (hmod : sigma 1 n % n=5) (hr : r∈n.primeFactors) :
    r<4000 := by
  classical
  by_contra! h4000
  have hn0 : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  have hnPos : (0:ℚ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hpr := Nat.prime_of_mem_primeFactors hr
  let s := n.primeFactors.erase r
  let v (p : ℕ) := (((p:ℚ)-((p:ℚ)^n.factorization p)⁻¹)/((p:ℚ)-1))
  let B := ∏ p ∈ s, v p
  let P := ∏ p ∈ s, (p:ℚ)^n.factorization p
  have h8 : s.card=8 := by simp [s,Finset.card_erase_of_mem hr,hs]
  have hsub : s ⊆ n.primeFactors := Finset.erase_subset _ _
  have hprod : B*v r = ∏ p ∈ n.primeFactors, v p := Finset.prod_erase_mul _ _ hr
  have hEq : B*v r = 3+5/(n:ℚ) := by
    have hh := sigma_ratio hn0
    change (∏ p ∈ n.primeFactors, v p) = (sigma 1 n:ℚ)/n at hh
    rw [hprod,hh,nine_sigma_eq hn hsq hs hmod]
    push_cast
    field_simp
  have hrge : (1:ℚ) ≤ v r := by
    have h := ratio_mono_local hpr (Nat.zero_le (n.factorization r))
    rw [geometrical_ratio hpr] at h
    simpa [v] using h
  have hrle : v r ≤ (4000:ℚ)/3999 :=
    (ratio_le_limit hpr).trans (by
      have hh := prime_ratio_anti (show 1<4000 by decide) h4000
      norm_num at hh ⊢
      exact hh)
  have hB0 : 0≤B := Finset.prod_nonneg (fun p hp => ratio_zero_le p _
      (Nat.prime_of_mem_primeFactors (hsub hp)))
  have hPpos : 0<P := Finset.prod_pos (fun p hp =>
    pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub hp)).pos) _)
  have hnPow : P*((r:ℚ)^n.factorization r)=(n:ℚ) := by
    have hf := Finset.prod_erase_mul n.primeFactors (fun p => (p:ℚ)^n.factorization p) hr
    change P*((r:ℚ)^n.factorization r)=_ at hf
    rw [hf]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hPn : P≤n := by
    have hone : (1:ℚ)≤ (r:ℚ)^n.factorization r :=
      one_le_pow₀ (by exact_mod_cast hpr.one_le)
    have hh := mul_le_mul_of_nonneg_left hone hPpos.le
    rw [mul_one,hnPow] at hh
    exact hh
  have hgap := eight_ratio_gap h8 hsub hn hn0 hmod
  change B≤(11997:ℚ)/4000 ∨ 3+5/P<B at hgap
  rcases hgap with hlo | hhi
  · have hmul := mul_le_mul hlo hrle (by linarith) (by norm_num : (0:ℚ)≤11997/4000)
    have hpos : 0<(5:ℚ)/n := div_pos (by norm_num) hnPos
    rw [hEq] at hmul
    norm_num at hmul
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hrge hB0
    rw [mul_one,hEq] at hmul
    have hh := div_le_div_of_nonneg_left (show (0:ℚ)≤5 by norm_num) hPpos hPn
    linarith

/-- Nine primes, all confined to the finite support range. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card=9 → ¬ IsSquare n →
    (∀ p ∈ n.primeFactors, p<4000) →
    (∀ p : ℕ, p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p = 5 % p) →
    sigma 1 n ≠ 3*n+5

/-- The larger-support branch. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 10≤n.primeFactors.card → ¬ IsSquare n →
    (∀ p : ℕ, p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p = 5 % p) →
    sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H2_R1.H2 := by
  intro nine larger n ho hs hsq hl hmod
  by_cases he : n.primeFactors.card=8
  · exact no_eight ho hsq he hmod
  by_cases he' : n.primeFactors.card=9
  · exact nine n ho he' hsq (fun p hp => nine_prime_cap ho hsq he' hmod hp) hl
      (nine_sigma_eq ho hsq he' hmod)
  · exact larger n ho (by omega) hsq hl hmod

end OMA.R_OeisA76495_conjecture_R2_H2_R1_H2_R1
