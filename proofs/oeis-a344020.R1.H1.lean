import OMAReductions.R_oeis_a344020_R1

namespace OMA.P_oeis_a344020_R1_H1

open OMA.S_oeis_a344020 OMA.R_oeis_a344020_R1

theorem fold_min_attained {α : Type} [DecidableEq α] (s : Finset α) (b : ℕ) (f : α → ℕ) :
    s.fold min b f = b ∨ ∃ x ∈ s, s.fold min b f = f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases min_choice (f x) (s.fold min b f) with h | h
    · exact Or.inr ⟨x, Finset.mem_insert_self x s, h⟩
    · rw [h]
      rcases ih with h' | ⟨y, hy, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, h'⟩

theorem next_eq_val (l : List ℕ) :
    ∃ S ∈ (Finset.range l.length).powerset, next l = val l S := by
  rcases fold_min_attained ((Finset.range l.length).powerset) (val l ∅) (val l) with h | ⟨S, hS, h⟩
  · exact ⟨∅, Finset.empty_mem_powerset _, h⟩
  · exact ⟨S, hS, h⟩

theorem a_one : a 1 = 2 := rfl

theorem split_val (m : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (m + 1)) :
    val (seqList m) S = Nat.minFac ((∏ j ∈ S, a (j + 1)) ^ 2 +
      (∏ j ∈ Finset.range (m + 1) \ S, a (j + 1)) ^ 2) := by
  have hS' : ∀ i ∈ S, (seqList m).getD i 0 = a (i + 1) := fun i hi =>
    getD_seqList_of_le (by have := hS hi; rw [Finset.mem_range] at this; omega)
  have hT' : ∀ i ∈ Finset.range (m + 1) \ S, (seqList m).getD i 0 = a (i + 1) := fun i hi =>
    getD_seqList_of_le (by rw [Finset.mem_sdiff, Finset.mem_range] at hi; omega)
  have e1 : (∏ i ∈ S, ((seqList m).getD i 0) ^ 2) = (∏ i ∈ S, a (i + 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i hi => by rw [hS' i hi])
  have e2 : (∏ i ∈ Finset.range (m + 1) \ S, ((seqList m).getD i 0) ^ 2) =
      (∏ i ∈ Finset.range (m + 1) \ S, a (i + 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i hi => by rw [hT' i hi])
  simp only [val]
  rw [length_seqList, e1, e2]

theorem new_prime (m : ℕ) (hp : ∀ j ≤ m, (a (j + 1)).Prime)
    (hd : ∀ i j, i ≤ m → j ≤ m → a (i + 1) = a (j + 1) → i = j)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (m + 1)) :
    let A := ∏ j ∈ S, a (j + 1)
    let B := ∏ j ∈ Finset.range (m + 1) \ S, a (j + 1)
    (Nat.minFac (A ^ 2 + B ^ 2)).Prime ∧ ¬ Nat.minFac (A ^ 2 + B ^ 2) ∣ A ∧
      ¬ Nat.minFac (A ^ 2 + B ^ 2) ∣ B ∧
      ∀ j ≤ m, Nat.minFac (A ^ 2 + B ^ 2) ≠ a (j + 1) := by
  intro A B
  have hmemS : ∀ j ∈ S, j ≤ m := fun j hj => by
    have := hS hj; rw [Finset.mem_range] at this; omega
  have hmemT : ∀ j ∈ Finset.range (m + 1) \ S, j ≤ m := fun j hj => by
    rw [Finset.mem_sdiff, Finset.mem_range] at hj; omega
  have hApos : 0 < A := Finset.prod_pos (fun j hj => (hp j (hmemS j hj)).pos)
  have hBpos : 0 < B := Finset.prod_pos (fun j hj => (hp j (hmemT j hj)).pos)
  set q := Nat.minFac (A ^ 2 + B ^ 2) with hqdef
  have hq : q.Prime := Nat.minFac_prime (by nlinarith)
  have hqd : q ∣ A ^ 2 + B ^ 2 := Nat.minFac_dvd _
  have hdA : ∀ j ∈ S, q ∣ a (j + 1) → q = a (j + 1) := fun j hj h =>
    (Nat.prime_dvd_prime_iff_eq hq (hp j (hmemS j hj))).mp h
  have hdB : ∀ j ∈ Finset.range (m + 1) \ S, q ∣ a (j + 1) → q = a (j + 1) := fun j hj h =>
    (Nat.prime_dvd_prime_iff_eq hq (hp j (hmemT j hj))).mp h
  have hnA : ¬ q ∣ A := by
    intro h
    obtain ⟨j, hj, hqj⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    have hB2 : q ∣ B ^ 2 := (Nat.dvd_add_right (dvd_pow h two_ne_zero)).mp hqd
    obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (hq.dvd_of_dvd_pow hB2)
    have hij := hd i j (hmemT i hi) (hmemS j hj) ((hdB i hi hqi).symm.trans (hdA j hj hqj))
    rw [Finset.mem_sdiff] at hi
    exact hi.2 (hij ▸ hj)
  have hnB : ¬ q ∣ B := by
    intro h
    obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    have hA2 : q ∣ A ^ 2 := (Nat.dvd_add_left (dvd_pow h two_ne_zero)).mp hqd
    obtain ⟨j, hj, hqj⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (hq.dvd_of_dvd_pow hA2)
    have hij := hd i j (hmemT i hi) (hmemS j hj) ((hdB i hi hqi).symm.trans (hdA j hj hqj))
    rw [Finset.mem_sdiff] at hi
    exact hi.2 (hij ▸ hj)
  refine ⟨hq, hnA, hnB, fun j hj hqj => ?_⟩
  by_cases hjS : j ∈ S
  · exact hnA (hqj ▸ Finset.dvd_prod_of_mem _ hjS)
  · have hjT : j ∈ Finset.range (m + 1) \ S := by
      rw [Finset.mem_sdiff, Finset.mem_range]; exact ⟨by omega, hjS⟩
    exact hnB (hqj ▸ Finset.dvd_prod_of_mem _ hjT)

theorem entries (k : ℕ) :
    (∀ j ≤ k, (a (j + 1)).Prime) ∧ (∀ i j, i ≤ k → j ≤ k → a (i + 1) = a (j + 1) → i = j) := by
  induction k with
  | zero =>
    refine ⟨fun j hj => ?_, fun i j hi hj _ => by omega⟩
    obtain rfl : j = 0 := by omega
    rw [a_one]
    exact Nat.prime_two
  | succ k ih =>
    obtain ⟨hp, hd⟩ := ih
    obtain ⟨S, hS, hval⟩ := next_eq_val (seqList k)
    rw [Finset.mem_powerset, length_seqList] at hS
    have hnew := new_prime k hp hd S hS
    have hak : a (k + 2) = Nat.minFac ((∏ j ∈ S, a (j + 1)) ^ 2 +
        (∏ j ∈ Finset.range (k + 1) \ S, a (j + 1)) ^ 2) := by
      rw [a_add_two, hval, split_val k S hS]
    refine ⟨fun j hj => ?_, fun i j hi hj hij => ?_⟩
    · rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
      · exact hp j (by omega)
      · obtain rfl : j = k + 1 := by omega
        rw [hak]
        exact hnew.1
    · rcases Nat.lt_or_ge i (k + 1) with hik | hik <;> rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
      · exact hd i j (by omega) (by omega) hij
      · obtain rfl : j = k + 1 := by omega
        exact absurd (hak.symm.trans hij.symm) (hnew.2.2.2 i (by omega))
      · obtain rfl : i = k + 1 := by omega
        exact absurd (hak.symm.trans hij) (hnew.2.2.2 j (by omega))
      · omega

theorem key (A B q P : ℕ) (hq : q.Prime) (hdvd : q ∣ A ^ 2 + B ^ 2) (hA : ¬ q ∣ A)
    (hB : ¬ q ∣ B) (hq2 : q ≠ 2) (hP : 2 * P = A * B) :
    q % 4 = 1 ∧ IsSquare ((P : ℕ) : ZMod q) ∧ ((P : ℕ) : ZMod q) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hA' : (A : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hB' : (B : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hN : (A : ZMod q) ^ 2 + (B : ZMod q) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (A ^ 2 + B ^ 2) q).mpr hdvd
    push_cast at this
    exact this
  have hBinv : (B : ZMod q) * (B : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hB'
  obtain ⟨t, ht⟩ : ∃ t : ZMod q, t = (A : ZMod q) * (B : ZMod q)⁻¹ := ⟨_, rfl⟩
  have ht2 : t ^ 2 = -1 := by
    linear_combination (t + (A : ZMod q) * (B : ZMod q)⁻¹) * ht + ((B : ZMod q)⁻¹) ^ 2 * hN -
      ((B : ZMod q) * (B : ZMod q)⁻¹ + 1) * hBinv
  have hAt : (A : ZMod q) = t * (B : ZMod q) := by
    linear_combination (-(A : ZMod q)) * hBinv - (B : ZMod q) * ht
  have h4 : q % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one ht2
  have hodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hq2
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hq.two_le
    omega
  obtain ⟨u, hu⟩ : ∃ u : ZMod q, 2 * u = 1 := ⟨(2 : ZMod q)⁻¹, mul_inv_cancel₀ h2⟩
  have hPq : (2 : ZMod q) * (P : ZMod q) = (A : ZMod q) * (B : ZMod q) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) hP
  refine ⟨by omega, ⟨(B : ZMod q) * (1 + t) * u, ?_⟩, ?_⟩
  · linear_combination (-(P : ZMod q) - t * u * (B : ZMod q) ^ 2) * hu + u * hPq +
      u * (B : ZMod q) * hAt - (B : ZMod q) ^ 2 * u ^ 2 * ht2
  · intro h0
    have hAB : (A : ZMod q) * (B : ZMod q) = 0 := by rw [← hPq, h0, mul_zero]
    rcases mul_eq_zero.mp hAB with h | h
    · exact hA' h
    · exact hB' h

theorem prod_Icc_two (m : ℕ) :
    ∏ i ∈ Finset.Icc 2 (m + 1), a i = ∏ k ∈ Finset.range m, a (k + 1 + 1) := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty]
    exact Finset.prod_eq_one (fun i hi => by rw [Finset.mem_Icc] at hi; omega)
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (a := 2) (b := m + 1) (by omega), ih, Finset.prod_range_succ]

theorem prod_split (m : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (m + 1)) :
    2 * (∏ i ∈ Finset.Icc 2 (m + 1), a i) =
      (∏ j ∈ S, a (j + 1)) * ∏ j ∈ Finset.range (m + 1) \ S, a (j + 1) := by
  rw [mul_comm (∏ j ∈ S, a (j + 1)), Finset.prod_sdiff hS, Finset.prod_range_succ', a_one,
    mul_comm]
  congr 1
  exact prod_Icc_two m

end OMA.P_oeis_a344020_R1_H1

open OMA.P_oeis_a344020_R1_H1 OMA.S_oeis_a344020 OMA.R_oeis_a344020_R1 in
theorem OMA.solution : OMA.R_oeis_a344020_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hp, hd⟩ := entries m
  obtain ⟨S, hS, hval⟩ := next_eq_val (seqList m)
  rw [Finset.mem_powerset, length_seqList] at hS
  have hnew := new_prime m hp hd S hS
  have hak : a (m + 2) = Nat.minFac ((∏ j ∈ S, a (j + 1)) ^ 2 +
      (∏ j ∈ Finset.range (m + 1) \ S, a (j + 1)) ^ 2) := by
    rw [a_add_two, hval, split_val m S hS]
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [hm, hak]
  obtain ⟨hq, hnA, hnB, hne⟩ := hnew
  have hq2 : Nat.minFac ((∏ j ∈ S, a (j + 1)) ^ 2 +
      (∏ j ∈ Finset.range (m + 1) \ S, a (j + 1)) ^ 2) ≠ 2 := by
    intro h
    exact hne 0 (Nat.zero_le m) (h.trans a_one.symm)
  obtain ⟨h4, hsq, hnz⟩ := key _ _ _ _ hq (Nat.minFac_dvd _) hnA hnB hq2 (prod_split m S hS)
  exact ⟨hq, h4, hsq, hnz⟩
