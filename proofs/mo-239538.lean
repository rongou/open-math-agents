import OMAStatements.S_mo_239538

open MvPolynomial

namespace OMA_Helpers

open OMA.S_mo_239538

lemma dil_of_isHomogeneous (q : ℂ) {d : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous d) : dil q f = q ^ d • f := by
  have hsum : f = ∑ s ∈ f.support, monomial s (coeff s f) := as_sum f
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hs)
  simp only [dil, aeval_monomial, algebraMap_eq, smul_monomial, smul_eq_mul, Finsupp.prod]
  have hprod : (∏ i ∈ s.support, (C q * X i) ^ s i) =
      C (q ^ (∑ i ∈ s.support, s i)) * ∏ i ∈ s.support, (X i : MvPolynomial (Fin 2) ℂ) ^ s i := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hdeg, ← mul_assoc, ← map_mul, mul_comm (coeff s f) (q ^ d)]
  rw [monomial_eq, map_mul, Finsupp.prod]

lemma dil_homogeneousComponent (q : ℂ) (k : ℕ) (f : MvPolynomial (Fin 2) ℂ) :
    dil q (homogeneousComponent k f) = q ^ k • homogeneousComponent k f :=
  dil_of_isHomogeneous q (homogeneousComponent_isHomogeneous k f)

lemma homogeneousComponent_eq_self_of_isHomogeneous {n : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous n) : homogeneousComponent n f = f := by
  ext s
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · exact (hf.coeff_eq_zero h).symm

lemma homogeneousComponent_eq_zero_of_isHomogeneous_ne {n m : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous m) (hnm : m ≠ n) : homogeneousComponent n f = 0 := by
  ext s
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · exact hf.coeff_eq_zero (h ▸ hnm.symm)
  · rfl

lemma sum_homogeneousComponent_of_le (f : MvPolynomial (Fin 2) ℂ) {N : ℕ}
    (hN : f.totalDegree ≤ N) :
    ∑ i ∈ Finset.range (N + 1), homogeneousComponent i f = f := by
  conv_rhs => rw [← sum_homogeneousComponent f]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  have hgt : f.totalDegree < i := by
    rw [Finset.mem_range] at hi
    omega
  exact homogeneousComponent_eq_zero i f hgt

lemma homogeneousComponent_mul_eq (f g : MvPolynomial (Fin 2) ℂ) (N n : ℕ)
    (hf : ∑ i ∈ Finset.range (N + 1), homogeneousComponent i f = f)
    (hg : ∑ j ∈ Finset.range (N + 1), homogeneousComponent j g = g) :
    homogeneousComponent n (f * g) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        if i + j = n then homogeneousComponent i f * homogeneousComponent j g else 0 := by
  conv_lhs => rw [← hf, ← hg]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : (homogeneousComponent i f * homogeneousComponent j g).IsHomogeneous (i + j) :=
    (homogeneousComponent_isHomogeneous i f).mul (homogeneousComponent_isHomogeneous j g)
  split_ifs with h
  · subst h
    exact homogeneousComponent_eq_self_of_isHomogeneous hij
  · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hij h

lemma homogeneousComponent_dil (q : ℂ) (f : MvPolynomial (Fin 2) ℂ) (n : ℕ) :
    homogeneousComponent n (dil q f) = q ^ n • homogeneousComponent n f := by
  let N := max f.totalDegree n
  have hsum : ∑ i ∈ Finset.range (N + 1), homogeneousComponent i f = f :=
    sum_homogeneousComponent_of_le f (le_max_left _ _)
  conv_lhs => rw [← hsum]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single n]
  · rw [dil_homogeneousComponent, map_smul,
      homogeneousComponent_eq_self_of_isHomogeneous (homogeneousComponent_isHomogeneous n f)]
  · intro i _ hin
    rw [dil_homogeneousComponent, map_smul,
      homogeneousComponent_eq_zero_of_isHomogeneous_ne (homogeneousComponent_isHomogeneous i f) hin,
      smul_zero]
  · intro hn
    exact absurd (Finset.mem_range.mpr (by omega)) hn

lemma pow_inj_of_not_root_of_unity {q : ℂ} (hq0 : q ≠ 0) (hroot : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {a b : ℕ} (h : q ^ a = q ^ b) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    have hpos : 0 < b - a := by omega
    have hpow : q ^ a * q ^ (b - a) = q ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
    exact hroot (b - a) hpos (mul_left_cancel₀ (pow_ne_zero a hq0) hpow)
  · rfl
  · exfalso
    have hpos : 0 < a - b := by omega
    have hpow : q ^ b * q ^ (a - b) = q ^ b * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hba.le, mul_one, h.symm]
    exact hroot (a - b) hpos (mul_left_cancel₀ (pow_ne_zero b hq0) hpow)

lemma exists_max_component {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) :
    ∃ k : ℕ, k ≤ f.totalDegree ∧ homogeneousComponent k f ≠ 0 ∧
      ∀ i : ℕ, k < i → homogeneousComponent i f = 0 := by
  classical
  let S : Finset ℕ := (Finset.range (f.totalDegree + 1)).filter (fun i => homogeneousComponent i f ≠ 0)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hf
    rw [← sum_homogeneousComponent f]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hne
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨hi, hne⟩
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  refine ⟨S.max' hSne, by have := Finset.mem_range.mp hmax_mem.1; omega, hmax_mem.2, ?_⟩
  intro i hi
  by_contra hne
  have hle : i ≤ f.totalDegree := by
    by_contra hgt
    push Not at hgt
    exact hne (homogeneousComponent_eq_zero i f hgt)
  have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
  have hle' : i ≤ S.max' hSne := Finset.le_max' S i hmem
  omega

end OMA_Helpers

open OMA_Helpers OMA.S_mo_239538 in
theorem OMA.solution : type_of% @OMA.S_mo_239538.main := by
  intro q hq0 hroot P Q hQ hinv
  by_cases hP : P = 0
  · subst hP
    exact ⟨0, 0, 1, isHomogeneous_zero _ _ 0, isHomogeneous_one _ _, one_ne_zero, by simp⟩
  · obtain ⟨k, hk_le, hPk, hPmax⟩ := exists_max_component hP
    obtain ⟨m, hm_le, hQm, hQmax⟩ := exists_max_component hQ
    let N : ℕ := max P.totalDegree Q.totalDegree
    have hPsum : ∑ i ∈ Finset.range (N + 1), homogeneousComponent i P = P :=
      sum_homogeneousComponent_of_le P (le_max_left _ _)
    have hQsum : ∑ j ∈ Finset.range (N + 1), homogeneousComponent j Q = Q :=
      sum_homogeneousComponent_of_le Q (le_max_right _ _)
    have hdilPsum : ∑ i ∈ Finset.range (N + 1), homogeneousComponent i (dil q P) = dil q P := by
      conv_rhs => rw [← hPsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homogeneousComponent_dil, dil_homogeneousComponent]
    have hdilQsum : ∑ j ∈ Finset.range (N + 1), homogeneousComponent j (dil q Q) = dil q Q := by
      conv_rhs => rw [← hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [homogeneousComponent_dil, dil_homogeneousComponent]
    have hcomp_eq : ∀ n : ℕ,
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (if i + j = n then (q ^ i - q ^ j) • (homogeneousComponent i P * homogeneousComponent j Q)
           else 0) = 0 := by
      intro n
      have h1 := congrArg (homogeneousComponent n) hinv
      rw [homogeneousComponent_mul_eq (dil q P) Q N n hdilPsum hQsum,
          homogeneousComponent_mul_eq P (dil q Q) N n hPsum hdilQsum] at h1
      have h2 := sub_eq_zero.mpr h1
      rw [← Finset.sum_sub_distrib] at h2
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [homogeneousComponent_dil, homogeneousComponent_dil, smul_mul_assoc, mul_smul_comm,
          sub_smul]
      · exact (sub_self _).symm
    have hkm : k = m := by
      have htop := hcomp_eq (k + m)
      have hsingle :
          ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (if i + j = k + m then
              (q ^ i - q ^ j) • (homogeneousComponent i P * homogeneousComponent j Q)
             else 0) =
          (q ^ k - q ^ m) • (homogeneousComponent k P * homogeneousComponent m Q) := by
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro j _ hjm
            split_ifs with hsum
            · exfalso; omega
            · rfl
          · intro hm_not
            exact absurd (Finset.mem_range.mpr (by omega)) hm_not
        · intro i _ hik
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hsum
          · rcases lt_or_gt_of_ne hik with hlt | hgt
            · have hjm : m < j := by omega
              rw [hQmax j hjm, mul_zero, smul_zero]
            · rw [hPmax i hgt, zero_mul, smul_zero]
          · rfl
        · intro hk_not
          exact absurd (Finset.mem_range.mpr (by omega)) hk_not
      rw [hsingle, smul_eq_zero] at htop
      have hprod_ne : homogeneousComponent k P * homogeneousComponent m Q ≠ 0 :=
        mul_ne_zero hPk hQm
      have hqeq : q ^ k = q ^ m := sub_eq_zero.mp (htop.resolve_right hprod_ne)
      exact pow_inj_of_not_root_of_unity hq0 hroot hqeq
    subst hkm
    have hprop : ∀ t : ℕ, t ≤ k →
        homogeneousComponent k P * homogeneousComponent (k - t) Q =
        homogeneousComponent (k - t) P * homogeneousComponent k Q := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        by_cases ht0 : t = 0
        · subst ht0; simp
        · let r := k - t
          have hrk : r < k := by omega
          have hdeg := congrArg (fun f => f * homogeneousComponent k Q) (hcomp_eq (k + r))
          rw [zero_mul, Finset.sum_mul] at hdeg
          simp only [Finset.sum_mul] at hdeg
          have hpair : ∀ i j : ℕ, i + j = k + r → r < i → i < k →
              ((q ^ i - q ^ j) • (homogeneousComponent i P * homogeneousComponent j Q)) *
                homogeneousComponent k Q =
              (q ^ i - q ^ j) • (homogeneousComponent k P *
                (homogeneousComponent i Q * homogeneousComponent j Q)) := by
            intro i j hij hri hik
            have hti : k - i < t := by omega
            have hki : k - (k - i) = i := by omega
            have hi_eq := ih (k - i) hti (by omega)
            rw [hki] at hi_eq
            rw [smul_mul_assoc]
            congr 1
            calc homogeneousComponent i P * homogeneousComponent j Q * homogeneousComponent k Q
                = (homogeneousComponent i P * homogeneousComponent k Q) *
                    homogeneousComponent j Q := by ring
              _ = (homogeneousComponent k P * homogeneousComponent i Q) *
                    homogeneousComponent j Q := by rw [← hi_eq]
              _ = homogeneousComponent k P *
                    (homogeneousComponent i Q * homogeneousComponent j Q) := by ring
          have hzero_cancel :
              ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                (if i + j = k + r then
                  ((q ^ i - q ^ j) • (homogeneousComponent i P * homogeneousComponent j Q)) *
                    homogeneousComponent k Q
                 else 0) =
              ((q ^ k - q ^ r) •
                (homogeneousComponent k P * homogeneousComponent r Q -
                 homogeneousComponent r P * homogeneousComponent k Q)) *
                homogeneousComponent k Q := by
            let A : ℕ → ℕ → MvPolynomial (Fin 2) ℂ := fun i j =>
              if i + j = k + r then
                if r < i ∧ i < k then
                  (q ^ i - q ^ j) • (homogeneousComponent k P *
                    (homogeneousComponent i Q * homogeneousComponent j Q))
                else 0
              else 0
            have hAsum : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), A i j = 0 := by
              have hswap : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), A i j =
                  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), A j i := by
                rw [Finset.sum_comm]
              have hneg : ∀ i j : ℕ, A i j + A j i = 0 := by
                intro i j
                simp only [A]
                by_cases hij : i + j = k + r
                · have hji : j + i = k + r := by omega
                  simp only [hij, hji, ↓reduceIte]
                  have hiff : (r < i ∧ i < k) ↔ (r < j ∧ j < k) := by omega
                  by_cases hmid : r < i ∧ i < k
                  · have hmid' : r < j ∧ j < k := hiff.mp hmid
                    simp only [hmid, hmid', and_self, ↓reduceIte, mul_comm (homogeneousComponent j Q)]
                    rw [← add_smul]
                    have : (q ^ i - q ^ j) + (q ^ j - q ^ i) = 0 := by ring
                    rw [this, zero_smul]
                  · have hmid' : ¬ (r < j ∧ j < k) := fun h => hmid (hiff.mpr h)
                    simp [hmid, hmid']
                · have hji : j + i ≠ k + r := by omega
                  simp [hij, hji]
              have h2A : (2 : ℂ) •
                  (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), A i j) = 0 := by
                rw [two_smul]
                conv_rhs => rw [← Finset.sum_const_zero (s := Finset.range (N + 1))]
                conv_lhs => arg 2; rw [hswap]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun j _ => hneg i j
              exact (smul_eq_zero.mp h2A).resolve_left (by norm_num)
            have hsplit :
                ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                  (if i + j = k + r then
                    ((q ^ i - q ^ j) • (homogeneousComponent i P * homogeneousComponent j Q)) *
                      homogeneousComponent k Q
                   else 0) =
                (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), A i j) +
                ((q ^ k - q ^ r) •
                  (homogeneousComponent k P * homogeneousComponent r Q -
                   homogeneousComponent r P * homogeneousComponent k Q)) *
                  homogeneousComponent k Q := by
              let B : ℕ → ℕ → MvPolynomial (Fin 2) ℂ := fun i j =>
                if i = k ∧ j = r then
                  ((q ^ k - q ^ r) • (homogeneousComponent k P * homogeneousComponent r Q)) *
                    homogeneousComponent k Q
                else if i = r ∧ j = k then
                  ((q ^ r - q ^ k) • (homogeneousComponent r P * homogeneousComponent k Q)) *
                    homogeneousComponent k Q
                else 0
              have hBsum : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), B i j =
                  ((q ^ k - q ^ r) •
                    (homogeneousComponent k P * homogeneousComponent r Q -
                     homogeneousComponent r P * homogeneousComponent k Q)) *
                    homogeneousComponent k Q := by
                have hB1 : ∀ i ∈ Finset.range (N + 1),
                    ∑ j ∈ Finset.range (N + 1), B i j =
                    (if i = k then
                      ((q ^ k - q ^ r) • (homogeneousComponent k P * homogeneousComponent r Q)) *
                        homogeneousComponent k Q
                     else if i = r then
                      ((q ^ r - q ^ k) • (homogeneousComponent r P * homogeneousComponent k Q)) *
                        homogeneousComponent k Q
                     else 0) := by
                  intro i _
                  by_cases hik : i = k
                  · subst i
                    rw [if_pos rfl, Finset.sum_eq_single r]
                    · simp [B]
                    · intro j _ hjr
                      have hne : k ≠ r := Ne.symm (ne_of_lt hrk)
                      simp [B, hjr, hne]
                    · intro hr_not
                      exact absurd (Finset.mem_range.mpr (by omega)) hr_not
                  · by_cases hir : i = r
                    · subst hir
                      rw [if_neg hik, if_pos rfl, Finset.sum_eq_single k]
                      · simp [B, hik]
                      · intro j _ hjk
                        simp [B, hik, hjk]
                      · intro hk_not
                        exact absurd (Finset.mem_range.mpr (by omega)) hk_not
                    · rw [if_neg hik, if_neg hir]
                      refine Finset.sum_eq_zero fun j _ => by simp [B, hik, hir]
                rw [Finset.sum_congr rfl hB1]
                have hsum2 :
                    ∑ i ∈ Finset.range (N + 1),
                      (if i = k then
                        ((q ^ k - q ^ r) • (homogeneousComponent k P * homogeneousComponent r Q)) *
                          homogeneousComponent k Q
                       else if i = r then
                        ((q ^ r - q ^ k) • (homogeneousComponent r P * homogeneousComponent k Q)) *
                          homogeneousComponent k Q
                       else 0) =
                    ((q ^ k - q ^ r) • (homogeneousComponent k P * homogeneousComponent r Q)) *
                      homogeneousComponent k Q +
                    ((q ^ r - q ^ k) • (homogeneousComponent r P * homogeneousComponent k Q)) *
                      homogeneousComponent k Q := by
                  have hne : k ≠ r := Ne.symm (ne_of_lt hrk)
                  rw [← Finset.sum_subset (s₁ := {k, r})]
                  · rw [Finset.sum_pair hne]
                    simp [Ne.symm hne]
                  · intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact Finset.mem_range.mpr (by omega)
                    · rw [Finset.mem_singleton.mp hx']
                      exact Finset.mem_range.mpr (by omega)
                  · intro x _ hx
                    have hxk : x ≠ k := fun h => hx (by simp [h])
                    have hxr : x ≠ r := fun h => hx (by simp [h])
                    simp [hxk, hxr]
                rw [hsum2, smul_sub, sub_mul, ← neg_sub (q ^ k) (q ^ r), neg_smul, neg_mul,
                  ← sub_eq_add_neg]
              rw [← hBsum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hij : i + j = k + r
              · by_cases hmid : r < i ∧ i < k
                · have hik : i ≠ k := ne_of_lt hmid.2
                  have hir : i ≠ r := Ne.symm (ne_of_lt hmid.1)
                  simp only [hij, ↓reduceIte, A, hmid, B, hik, hir, false_and, add_zero]
                  exact hpair i j hij hmid.1 hmid.2
                · by_cases hik : i = k
                  · subst i
                    have hjr : j = r := by omega
                    subst j
                    simp [A, B]
                  · by_cases hir : i = r
                    · subst i
                      have hjk : j = k := by omega
                      subst j
                      simp [A, B, hik, hij]
                    · simp only [hij, ↓reduceIte, A, hmid, B, hik, hir, false_and, add_zero]
                      rcases lt_or_gt_of_ne hik with hlt | hgt
                      · have hj_gt : k < j := by omega
                        rw [hQmax j hj_gt, mul_zero, smul_zero, zero_mul]
                      · rw [hPmax i hgt, zero_mul, smul_zero, zero_mul]
              · have h1 : ¬ (i = k ∧ j = r) := fun ⟨a, b⟩ => hij (by omega)
                have h2 : ¬ (i = r ∧ j = k) := fun ⟨a, b⟩ => hij (by omega)
                simp [hij, A, B, h1, h2]
            rw [hsplit, hAsum, zero_add]
          simp only [ite_mul, zero_mul] at hdeg
          rw [hzero_cancel] at hdeg
          have h1 : (q ^ k - q ^ r) •
              (homogeneousComponent k P * homogeneousComponent r Q -
               homogeneousComponent r P * homogeneousComponent k Q) = 0 :=
            (mul_eq_zero.mp hdeg).resolve_right hQm
          have hqne : q ^ k - q ^ r ≠ 0 := by
            intro h
            have := pow_inj_of_not_root_of_unity hq0 hroot (sub_eq_zero.mp h)
            omega
          exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hqne)
    refine ⟨k, homogeneousComponent k P, homogeneousComponent k Q,
      homogeneousComponent_isHomogeneous k P, homogeneousComponent_isHomogeneous k Q, hQm, ?_⟩
    conv_lhs => rw [← hPsum]
    conv_rhs => rw [← hQsum]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i ≤ k
    · have h := hprop (k - i) (by omega)
      have hki : k - (k - i) = i := by omega
      rw [hki] at h
      calc homogeneousComponent i P * homogeneousComponent k Q
          = homogeneousComponent k P * homogeneousComponent i Q := h.symm
        _ = homogeneousComponent i Q * homogeneousComponent k P := mul_comm _ _
    · have hgt : k < i := by omega
      rw [hPmax i hgt, hQmax i hgt, zero_mul, zero_mul]
