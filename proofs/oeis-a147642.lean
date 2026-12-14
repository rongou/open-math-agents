import OMAStatements.S_oeis_a147642

namespace OMA.S_oeis_a147642

private theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

private theorem rad_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    rad (a * b) = rad a * rad b := by
  simp only [rad, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private theorem pair_rad {a b x : ℕ} (hx : x ≠ 0) (h : IsPair a b (23 ^ x)) :
    rad (a * b * (a + b)) = 23 * (rad a * rad b) := by
  obtain ⟨_, _, hs, hc⟩ := h
  have ha : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.mpr hc
  have hb : Nat.Coprime b (a + b) := Nat.coprime_add_self_right.mpr hc.symm
  have hp : Nat.Prime 23 := by decide
  rw [rad_mul_of_coprime (ha.mul_left hb), rad_mul_of_coprime hc, mul_comm, hs]
  simp [rad, Nat.primeFactors_prime_pow hx hp]

/-- Enumerate products of powers of the given primes up to the bound. -/
private def smooth (bound : ℕ) : List ℕ → List ℕ
  | [] => if 1 ≤ bound then [1] else []
  | p :: ps => (List.range (Nat.log p bound + 1)).flatMap fun e =>
    (smooth (bound / p ^ e) ps).map fun m => p ^ e * m

private theorem mem_smooth {ps : List ℕ} {bound n : ℕ} (hn : n ≠ 0) (hb : n ≤ bound)
    (hps : ∀ p ∈ ps, Nat.Prime p) (h : ∀ p ∈ n.primeFactors, p ∈ ps) :
    n ∈ smooth bound ps := by
  induction ps generalizing bound n with
  | nil =>
    have he : n.primeFactors = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun p hp => List.not_mem_nil (h p hp)
    have hn' := (Nat.primeFactors_eq_empty.mp he).resolve_left hn
    subst n
    simp [smooth, hb]
  | cons p ps ih =>
    have hp := hps p List.mem_cons_self
    let e := n.factorization p
    have hpow : p ^ e ≤ bound := (Nat.ordProj_le p hn).trans hb
    have htail : ∀ q ∈ (n / p ^ e).primeFactors, q ∈ ps := by
      intro q hq
      have hqn : q ∈ n.primeFactors := Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn hq
      rcases List.mem_cons.mp (h q hqn) with rfl | hq'
      · exact (Nat.not_dvd_ordCompl hp hn (Nat.dvd_of_mem_primeFactors hq)).elim
      · exact hq'
    rw [smooth, List.mem_flatMap]
    refine ⟨e, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hpow)), ?_⟩
    refine List.mem_map.mpr ⟨n / p ^ e, ih (Nat.ordCompl_pos p hn).ne' ?_ ?_ htail,
      Nat.ordProj_mul_ordCompl_eq_self n p⟩
    · exact Nat.div_le_div_right hb
    · exact fun q hq => hps q (List.mem_cons_of_mem _ hq)

/-- Check pairs with a summand whose radical is at most `s`. -/
private def lowRadCheck (c m s : ℕ) : Bool :=
  (List.range (s + 1)).all fun r =>
    (smooth (c - 1) r.primeFactorsList.dedup).all fun a =>
      decide (Nat.Coprime a (c - a) → m ≤ 23 * (rad a * rad (c - a)))

private theorem checked_side {a b c m s : ℕ} (hcheck : lowRadCheck c m s = true)
    (ha : 0 < a) (hb : 0 < b) (hs : a + b = c) (hc : Nat.Coprime a b)
    (hr : rad a ≤ s) : m ≤ 23 * (rad a * rad b) := by
  have hm : a ∈ smooth (c - 1) (rad a).primeFactorsList.dedup := by
    refine mem_smooth ha.ne' (by omega) ?_ ?_
    · intro p hp
      exact Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hp)
    · intro p hp
      have hf : (rad a).primeFactors = a.primeFactors := Nat.primeFactors_prod_primeFactors a
      exact List.mem_dedup.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (hf ▸ hp))
  have hrange : rad a ∈ List.range (s + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hr)
  have h := List.all_eq_true.mp (List.all_eq_true.mp hcheck (rad a) hrange) a hm
  have hsub : c - a = b := by omega
  rw [hsub] at h
  exact of_decide_eq_true h hc

private theorem checked_lower {a b c m s : ℕ} (hcheck : lowRadCheck c m s = true)
    (hlarge : m ≤ 23 * ((s + 1) * (s + 1))) (h : IsPair a b c) :
    m ≤ 23 * (rad a * rad b) := by
  obtain ⟨ha, hb, hs, hc⟩ := h
  by_cases hra : rad a ≤ s
  · exact checked_side hcheck ha hb hs hc hra
  by_cases hrb : rad b ≤ s
  · rw [mul_comm (rad a)]
    exact checked_side hcheck hb ha ((add_comm b a).trans hs) hc.symm hrb
  · exact hlarge.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem check1 : lowRadCheck 23 322 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem check2 : lowRadCheck 529 782 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem check3 : lowRadCheck 12167 4830 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem check4 : lowRadCheck 279841 82110 59 = true := by decide +kernel

private def radBound (x : ℕ) : ℕ :=
  match x with
  | 1 => 322
  | 2 => 782
  | 3 => 4830
  | 4 => 82110
  | _ => 0

private theorem radBound_le {a b x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 4)
    (h : IsPair a b (23 ^ x)) : radBound x ≤ rad (a * b * (a + b)) := by
  rw [pair_rad (by omega) h]
  interval_cases x
  · exact checked_lower check1 (by decide) h
  · exact checked_lower check2 (by decide) h
  · exact checked_lower check3 (by decide) h
  · exact checked_lower check4 (by decide) h

private theorem one_lt_pair_rad {a b x : ℕ} (hx : 1 ≤ x) (h : IsPair a b (23 ^ x)) :
    1 < rad (a * b * (a + b)) := by
  rw [pair_rad (by omega) h]
  have hp := Nat.mul_pos (rad_pos a) (rad_pos b)
  omega

/-- The factor `log 23` cancels, and powers of the radicals give an integer comparison. -/
private theorem merit_le_iff {a b d e x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : IsPair a b (23 ^ x)) (h' : IsPair d e (23 ^ y)) :
    merit a b ≤ merit d e ↔
      rad (d * e * (d + e)) ^ x ≤ rad (a * b * (a + b)) ^ y := by
  let r := rad (a * b * (a + b))
  let s := rad (d * e * (d + e))
  have hr : 1 < (r : ℝ) := by exact_mod_cast one_lt_pair_rad hx h
  have hs : 1 < (s : ℝ) := by exact_mod_cast one_lt_pair_rad hy h'
  have h23 : 0 < Real.log (↑(23 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  change Real.log (↑(a + b) : ℝ) / Real.log (r : ℝ) ≤
    Real.log (↑(d + e) : ℝ) / Real.log (s : ℝ) ↔ s ^ x ≤ r ^ y
  rw [h.2.2.1, h'.2.2.1, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    div_le_div_iff₀ (Real.log_pos hr) (Real.log_pos hs)]
  rw [show (x : ℝ) * Real.log (↑(23 : ℕ) : ℝ) * Real.log (s : ℝ) =
      Real.log (↑(23 : ℕ) : ℝ) * ((x : ℝ) * Real.log (s : ℝ)) by ring,
    show (y : ℝ) * Real.log (↑(23 : ℕ) : ℝ) * Real.log (r : ℝ) =
      Real.log (↑(23 : ℕ) : ℝ) * ((y : ℝ) * Real.log (r : ℝ)) by ring,
    mul_le_mul_iff_right₀ h23, ← Real.log_pow, ← Real.log_pow,
    Real.log_le_log_iff (pow_pos (by positivity) _) (pow_pos (by positivity) _)]
  norm_cast

private theorem record_of_bound {a b x r : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 5)
    (h : IsPair a b (23 ^ x)) (hr : rad (a * b * (a + b)) = r)
    (hcomp : ∀ y : ℕ, 1 ≤ y → y < x → r ^ y < radBound y ^ x) :
    IsRecord x := by
  refine ⟨hx, a, b, h, ?_⟩
  intro y hy hyx d e h'
  apply lt_of_not_ge
  intro hmerit
  have hpow := (merit_le_iff hx hy h h').mp hmerit
  rw [hr] at hpow
  have hy' : y ≤ 4 := by omega
  exact (not_le_of_gt (hcomp y hy hyx))
    ((Nat.pow_le_pow_left (radBound_le hy hy' h') x).trans hpow)

private theorem pair1 : IsPair 7 16 (23 ^ 1) :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem pair2 : IsPair 17 512 (23 ^ 2) :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem pair3 : IsPair 162 12005 (23 ^ 3) :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem pair5 : IsPair 2 6436341 (23 ^ 5) :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem witness_rad3 : rad (162 * 12005 * (162 + 12005)) = 4830 := by
  rw [pair_rad (by decide) pair3]
  decide +kernel

private theorem record1 : IsRecord 1 := by
  refine ⟨by decide, 7, 16, pair1, ?_⟩
  intro y hy hlt
  omega

private theorem record2 : IsRecord 2 := by
  refine record_of_bound (r := 782) (by decide) (by decide) pair2 ?_ ?_
  · rw [pair_rad (by decide) pair2]
    decide +kernel
  · intro y hy hlt
    interval_cases y
    decide

private theorem record3 : IsRecord 3 := by
  refine record_of_bound (by decide) (by decide) pair3 witness_rad3 ?_
  intro y hy hlt
  interval_cases y <;> decide

private theorem not_record4 : ¬ IsRecord 4 := by
  rintro ⟨_, a, b, h, hmax⟩
  have hpow : 4830 ^ 4 ≤ rad (a * b * (a + b)) ^ 3 :=
    (by decide : 4830 ^ 4 ≤ 82110 ^ 3).trans
      (Nat.pow_le_pow_left (radBound_le (by decide) (by decide) h) 3)
  have hmerit := (merit_le_iff (by decide) (by decide) h pair3).mpr
    (witness_rad3.symm ▸ hpow)
  exact (not_le_of_gt (hmax 3 (by decide) (by decide) 162 12005 pair3)) hmerit

private theorem record5 : IsRecord 5 := by
  refine record_of_bound (r := 15042) (by decide) (by decide) pair5 ?_ ?_
  · rw [pair_rad (by decide) pair5]
    decide +kernel
  · intro y hy hlt
    interval_cases y <;> decide

end OMA.S_oeis_a147642

open OMA.S_oeis_a147642 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147642.main := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hc⟩
    have hlo := hx.1
    have hhi : x ≤ 5 := by
      by_contra! h
      have hh : 23 ^ 6 ≤ 23 ^ x := Nat.pow_le_pow_right (by decide) h
      exact (by decide : ¬ 23 ^ 6 ≤ 6436343) (hh.trans hc)
    interval_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (not_record4 hx).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨1, record1, rfl⟩, by decide⟩
    · exact ⟨⟨2, record2, rfl⟩, by decide⟩
    · exact ⟨⟨3, record3, rfl⟩, by decide⟩
    · exact ⟨⟨5, record5, rfl⟩, by decide⟩
