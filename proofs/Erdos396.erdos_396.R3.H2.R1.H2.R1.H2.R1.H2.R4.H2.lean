import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4

open Finset

namespace H2Count

lemma div_square_step (T p : ℕ) (hp : 2 ≤ p) :
    T / p + T / (p * p) ≤ T / (p - 1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).2
  have h₁ := Nat.div_mul_le_self T p
  have h₂ : T / (p * p) * p ≤ T / p := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self (T / p) p
  have h₃ : T / (p * p) * (p - 1) ≤ T / p :=
    (Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans h₂
  calc
    (T / p + T / (p * p)) * (p - 1) =
        T / p * (p - 1) + T / (p * p) * (p - 1) := Nat.add_mul _ _ _
    _ ≤ T / p * (p - 1) + T / p := Nat.add_le_add_left h₃ _
    _ = T / p * p := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    _ ≤ T := h₁

lemma sum_div_square (T B R : ℕ) (hB : 1 ≤ B) :
    (∑ p ∈ Ioc B R, T / (p * p)) ≤ T / B := by
  by_cases hBR : B ≤ R
  · have hstrong : (∑ p ∈ Ioc B R, T / (p * p)) + T / R ≤ T / B := by
      induction R, hBR using Nat.le_induction with
      | base => simp
      | succ R hBR ih =>
        rw [Finset.sum_Ioc_succ_top hBR]
        have hstep := div_square_step T (R + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        omega
    exact (Nat.le_add_right _ _).trans hstrong
  · have hEmpty : Ioc B R = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    simp [hEmpty]

lemma card_le_div_add_one (S : Finset ℕ) (T q : ℕ)
    (hST : S ⊆ range T)
    (hmod : ∀ s ∈ S, ∀ t ∈ S, s % q = t % q) :
    S.card ≤ T / q + 1 := by
  have hcard : S.card ≤ (range (T / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ => t / q)
    · intro t ht
      apply mem_range.mpr
      change t / q < T / q + 1
      have htT := mem_range.mp (hST ht)
      have hdiv := (Nat.div_le_div_right (c := q) (Nat.le_of_lt htT))
      exact Nat.lt_succ_of_le hdiv
    · intro s hs t ht hq
      change s / q = t / q at hq
      have hm := hmod s hs t ht
      have hsdiv := Nat.mod_add_div s q
      have htdiv := Nat.mod_add_div t q
      rw [hq, hm] at hsdiv
      omega
  simpa using hcard


lemma square_congruence (M a p s t : ℕ) (hp : p.Prime)
    (hM : ¬ p ∣ M) (ha : a ≤ M)
    (hs : p ^ 2 ∣ M * (s + 1) - a)
    (ht : p ^ 2 ∣ M * (t + 1) - a) :
    s % (p ^ 2) = t % (p ^ 2) := by
  have hcop : (p ^ 2).Coprime M := (hp.coprime_pow_of_not_dvd hM).symm
  have has : a ≤ M * (s + 1) :=
    ha.trans (Nat.le_mul_of_pos_right M (by omega))
  have hat : a ≤ M * (t + 1) :=
    ha.trans (Nat.le_mul_of_pos_right M (by omega))
  have hcs : Nat.ModEq (p ^ 2) a (M * (s + 1)) := (Nat.modEq_iff_dvd' has).2 hs
  have hct : Nat.ModEq (p ^ 2) a (M * (t + 1)) := (Nat.modEq_iff_dvd' hat).2 ht
  have hst : Nat.ModEq (p ^ 2) (s + 1) (t + 1) :=
    Nat.ModEq.cancel_left_of_coprime hcop (hcs.symm.trans hct)
  exact Nat.ModEq.add_right_cancel' 1 hst


def badSet (B M T i : ℕ) : Finset ℕ :=
  ((Ioc B (Nat.sqrt (M * T))).filter Nat.Prime).biUnion
    (fun p => (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - (i + 1)))

lemma badSet_subset (B M T i : ℕ) : badSet B M T i ⊆ range T := by
  intro t ht
  obtain ⟨p, hp, ht⟩ := mem_biUnion.mp ht
  exact (mem_filter.mp ht).1

lemma badSet_card (B M T i : ℕ) (hB : 1 ≤ B) (hi : i + 1 < M)
    (hM : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    (badSet B M T i).card ≤ T / B + Nat.sqrt (M * T) + 1 := by
  let R := Nat.sqrt (M * T)
  let P := (Ioc B R).filter Nat.Prime
  let F := fun p => (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - (i + 1))
  have hP : P ⊆ Ioc B R := filter_subset _ _
  have hF : ∀ p ∈ P, (F p).card ≤ T / (p * p) + 1 := by
    intro p hp
    have hpP := mem_filter.mp hp
    have hpPrime : p.Prime := hpP.2
    have hpB : B < p := (mem_Ioc.mp hpP.1).1
    have hpM : ¬ p ∣ M := fun hpdiv => (not_le_of_gt hpB) (hM p hpPrime hpdiv)
    simpa only [pow_two] using card_le_div_add_one (F p) T (p ^ 2)
      (filter_subset _ _) (fun s hs t ht => square_congruence M (i + 1) p s t hpPrime hpM
        (Nat.le_of_lt hi) (mem_filter.mp hs).2 (mem_filter.mp ht).2)
  have hsum : (∑ p ∈ P, T / (p * p)) ≤ T / B :=
    (Finset.sum_le_sum_of_subset hP).trans (sum_div_square T B R hB)
  have hcard : P.card ≤ R := by
    have hle := Finset.card_le_card hP
    rw [Nat.card_Ioc] at hle
    exact hle.trans (Nat.sub_le _ _)
  change (P.biUnion F).card ≤ T / B + R + 1
  calc
    (P.biUnion F).card ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, (T / (p * p) + 1) := Finset.sum_le_sum hF
    _ = (∑ p ∈ P, T / (p * p)) + P.card := by simp [sum_add_distrib]
    _ ≤ T / B + R := Nat.add_le_add hsum hcard
    _ ≤ T / B + R + 1 := Nat.le_add_right _ _

lemma mem_badSet_of_square_dvd (B M T i t p : ℕ) (hi : i + 1 < M)
    (ht : t < T) (hp : p.Prime) (hpB : B < p)
    (hpdvd : p ^ 2 ∣ M * (t + 1) - (i + 1)) :
    t ∈ badSet B M T i := by
  have hpos : 0 < M * (t + 1) - (i + 1) := by
    have hmul := Nat.le_mul_of_pos_right M (by omega : 0 < t + 1)
    omega
  have hpBound : p ≤ Nat.sqrt (M * T) := by
    apply Nat.le_sqrt'.mpr
    have hp₂ := Nat.le_of_dvd hpos hpdvd
    have hprod := Nat.mul_le_mul_left M (Nat.succ_le_iff.mpr ht)
    exact hp₂.trans ((Nat.sub_le _ _).trans hprod)
  apply mem_biUnion.mpr
  refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB, hpBound⟩, hp⟩, ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr ht, hpdvd⟩

end H2Count

private lemma short_interval_dvd_unique {n k p i j : ℕ}
    (hkn : k < n) (hkp : k < p) (hi : i ≤ k) (hj : j ≤ k)
    (hip : p ∣ n - i) (hjp : p ∣ n - j) : i = j := by
  have his : i ≤ n := by omega
  have hjs : j ≤ n := by omega
  rcases le_total i j with hij | hji
  · have hd : p ∣ j - i := by
      have h := Nat.dvd_sub hip hjp
      have he : n - i - (n - j) = j - i := by omega
      simpa only [he] using h
    have hz : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : p ∣ i - j := by
      have h := Nat.dvd_sub hjp hip
      have he : n - j - (n - i) = i - j := by omega
      simpa only [he] using h
    have hz : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

private lemma short_interval_valuation {n k p : ℕ} (hp : p.Prime)
    (hkn : k < n) (hkp : k < p)
    (hsq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hi, hip⟩ := hex
    have hsum : ∑ j ∈ range (k + 1), padicValNat p (n - j) =
        padicValNat p (n - i) := by
      apply sum_eq_single i
      · intro j hj hji
        apply padicValNat.eq_zero_of_not_dvd
        intro hjp
        exact hji (short_interval_dvd_unique hkn hkp
          (by simpa only [mem_range, Nat.lt_succ_iff] using hj) hi hjp hip)
      · intro hn
        exact (hn (mem_range.mpr (by omega))).elim
    rw [hsum]
    have hnz : n - i ≠ 0 := by omega
    have hlt : ¬ 2 ≤ padicValNat p (n - i) := by
      intro h
      exact hsq i hi ((padicValNat_dvd_iff_le hnz).mpr h)
    omega
  · have hz : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
      apply sum_eq_zero
      intro i hi
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hex ⟨i, by simpa only [mem_range, Nat.lt_succ_iff] using hi, hd⟩
    rw [hz]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4.H2 := by
  intro k B M T hB hkB hkM hM
  classical
  let E := (range (k + 1)).biUnion (H2Count.badSet B M T)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi, hti⟩ := mem_biUnion.mp ht
    exact H2Count.badSet_subset B M T i hti
  · calc
      E.card ≤ ∑ i ∈ range (k + 1), (H2Count.badSet B M T i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), (T / B + Nat.sqrt (M * T) + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hi
        exact H2Count.badSet_card B M T i (by omega) (by omega) hM
      _ = (k + 1) * (T / B + Nat.sqrt (M * T) + 1) := by simp
  · intro t ht htE
    dsimp only
    intro p hp hpB
    have hmul : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    apply short_interval_valuation hp (by omega) (by omega)
    intro i hi hsq
    apply htE
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (by omega), ?_⟩
    apply H2Count.mem_badSet_of_square_dvd B M T i t p (by omega) ht hp hpB
    simpa only [Nat.sub_sub, Nat.add_comm 1 i] using hsq
