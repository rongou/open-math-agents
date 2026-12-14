import OMAReductions.R_oeis_a002387_R2_H1_R1

/-!
Proof of the leaf `oeis-a002387.R2.H1.R1.H1`.

For every 13 < n ≤ 100 the strip in the hypothesis is empty. Euler's constant is enclosed
to within about 4e-48 by two Euler–Maclaurin midpoint sequences
H_N - log (N + 1/2) - Σ c_j (N + 1/2)^(-2j) (six and seven correction terms) that are
monotone from N = 2048 on; monotonicity is a polynomial sign certificate in u = 1/(2N),
and the limit comes from `harmonic_midpoint_error`. Then exp (n - γ) is enclosed with
`Real.exp_bound`, and exact rational checks place it strictly inside (K, K + 1/2) or
(sqrt (K^2 + K + 1/3), K + 1) for an explicit integer K.
-/

namespace OMA.S190_a002387_R2_H1_R1_H1

open Real

private def pe : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, u => (c : ℝ) + u * pe cs u

private def peQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, u => c + u * peQ cs u

private lemma pe_abs (u0 : ℚ) (u : ℝ) (hu : 0 ≤ u) (hu0 : u ≤ u0) :
    ∀ cs : List ℚ, |pe cs u| ≤ (peQ (cs.map abs) u0 : ℝ)
  | [] => by simp [pe, peQ]
  | c :: cs => by
    have ih := pe_abs u0 u hu hu0 cs
    have h0 : 0 ≤ (peQ (cs.map abs) u0 : ℝ) := (abs_nonneg _).trans ih
    simp only [pe, peQ, List.map_cons]
    push_cast
    have hu0' : (0 : ℝ) ≤ u0 := hu.trans hu0
    calc |(c : ℝ) + u * pe cs u| ≤ |(c : ℝ)| + u * |pe cs u| := by
          have := abs_add_le (c : ℝ) (u * pe cs u)
          rwa [abs_mul, abs_of_nonneg hu] at this
      _ ≤ |(c : ℝ)| + (u0 : ℝ) * (peQ (cs.map abs) u0 : ℝ) := by gcongr

private lemma pe_dom (q0 : ℚ) (cs : List ℚ) (u0 : ℚ) (u : ℝ) (hu : 0 ≤ u) (hu0 : u ≤ u0)
    (hc : 0 < q0 - u0 * peQ (cs.map abs) u0) : 0 < (q0 : ℝ) + u * pe cs u := by
  have h := pe_abs u0 u hu hu0 cs
  have h0 : 0 ≤ (peQ (cs.map abs) u0 : ℝ) := (abs_nonneg _).trans h
  have hc' : (0 : ℝ) < q0 - u0 * peQ (cs.map abs) u0 := by exact_mod_cast hc
  have h1 : u * pe cs u ≥ -(u0 * peQ (cs.map abs) u0 : ℝ) := by
    have := neg_abs_le (pe cs u)
    have : -(u * peQ (cs.map abs) u0 : ℝ) ≤ u * pe cs u := by nlinarith
    have : (u * peQ (cs.map abs) u0 : ℝ) ≤ u0 * peQ (cs.map abs) u0 := mul_le_mul_of_nonneg_right hu0 h0
    linarith
  linarith


set_option maxHeartbeats 8000000 in
private lemma sign6_id (u : ℝ) (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0) :
    (2*u - (∑ i ∈ Finset.range 16, (u^(i+1)/(i+1) - (-u)^(i+1)/(i+1))) + 2*u^17/(1-u) - ((1 / 24 : ℝ) * (2*u)^2 * (1/(1+u)^2 - 1/(1-u)^2) + (-7 / 960 : ℝ) * (2*u)^4 * (1/(1+u)^4 - 1/(1-u)^4) + (31 / 8064 : ℝ) * (2*u)^6 * (1/(1+u)^6 - 1/(1-u)^6) + (-127 / 30720 : ℝ) * (2*u)^8 * (1/(1+u)^8 - 1/(1-u)^8) + (511 / 67584 : ℝ) * (2*u)^10 * (1/(1+u)^10 - 1/(1-u)^10) + (-1414477 / 67092480 : ℝ) * (2*u)^12 * (1/(1+u)^12 - 1/(1-u)^12))) * ((1-u)^13*(1+u)^12) = - u^15 * (((114674 / 3 : ℚ) : ℝ) + u * pe [(-114674 / 3 : ℚ), (2111006 / 15 : ℚ), (-2111036 / 15 : ℚ), (14319958 / 105 : ℚ), (-14317438 / 105 : ℚ), (125804594 / 3465 : ℚ), (-126261974 / 3465 : ℚ), (926108 / 385 : ℚ), (-756708 / 385 : ℚ), (-469516 / 455 : ℚ), (19066 / 455 : ℚ), (6720668 / 4095 : ℚ), (-234188 / 4095 : ℚ), (-2601428 / 1365 : ℚ), (78908 / 1365 : ℚ), (443836 / 273 : ℚ), (-11404 / 273 : ℚ), (-1301336 / 1287 : ℚ), (27206 / 1287 : ℚ), (319702 / 715 : ℚ), (-5102 / 715 : ℚ), (-8674 / 65 : ℚ), (94 / 65 : ℚ), (362 / 15 : ℚ), (-2 / 15 : ℚ), (-2 : ℚ)] u) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pe]
  field_simp
  push_cast
  ring

set_option maxHeartbeats 8000000 in
private lemma sign6 (u : ℝ) (hu : 0 < u) (hu0 : u ≤ (1 / 2048 : ℝ)) :
    2*u - (∑ i ∈ Finset.range 16, (u^(i+1)/(i+1) - (-u)^(i+1)/(i+1))) + 2*u^17/(1-u) - ((1 / 24 : ℝ) * (2*u)^2 * (1/(1+u)^2 - 1/(1-u)^2) + (-7 / 960 : ℝ) * (2*u)^4 * (1/(1+u)^4 - 1/(1-u)^4) + (31 / 8064 : ℝ) * (2*u)^6 * (1/(1+u)^6 - 1/(1-u)^6) + (-127 / 30720 : ℝ) * (2*u)^8 * (1/(1+u)^8 - 1/(1-u)^8) + (511 / 67584 : ℝ) * (2*u)^10 * (1/(1+u)^10 - 1/(1-u)^10) + (-1414477 / 67092480 : ℝ) * (2*u)^12 * (1/(1+u)^12 - 1/(1-u)^12)) < 0 := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 + u := by linarith
  have hM : 0 < (1-u)^13*(1+u)^12 := by positivity
  have hQ := pe_dom (114674 / 3 : ℚ) [(-114674 / 3 : ℚ), (2111006 / 15 : ℚ), (-2111036 / 15 : ℚ), (14319958 / 105 : ℚ), (-14317438 / 105 : ℚ), (125804594 / 3465 : ℚ), (-126261974 / 3465 : ℚ), (926108 / 385 : ℚ), (-756708 / 385 : ℚ), (-469516 / 455 : ℚ), (19066 / 455 : ℚ), (6720668 / 4095 : ℚ), (-234188 / 4095 : ℚ), (-2601428 / 1365 : ℚ), (78908 / 1365 : ℚ), (443836 / 273 : ℚ), (-11404 / 273 : ℚ), (-1301336 / 1287 : ℚ), (27206 / 1287 : ℚ), (319702 / 715 : ℚ), (-5102 / 715 : ℚ), (-8674 / 65 : ℚ), (94 / 65 : ℚ), (362 / 15 : ℚ), (-2 / 15 : ℚ), (-2 : ℚ)] (1 / 2048 : ℚ) u hu.le (by push_cast; linarith) (by decide +kernel)
  have hid := sign6_id u h1.ne' h2.ne'
  have hs : 0 < u^15 * (((114674 / 3 : ℚ) : ℝ) + u * pe [(-114674 / 3 : ℚ), (2111006 / 15 : ℚ), (-2111036 / 15 : ℚ), (14319958 / 105 : ℚ), (-14317438 / 105 : ℚ), (125804594 / 3465 : ℚ), (-126261974 / 3465 : ℚ), (926108 / 385 : ℚ), (-756708 / 385 : ℚ), (-469516 / 455 : ℚ), (19066 / 455 : ℚ), (6720668 / 4095 : ℚ), (-234188 / 4095 : ℚ), (-2601428 / 1365 : ℚ), (78908 / 1365 : ℚ), (443836 / 273 : ℚ), (-11404 / 273 : ℚ), (-1301336 / 1287 : ℚ), (27206 / 1287 : ℚ), (319702 / 715 : ℚ), (-5102 / 715 : ℚ), (-8674 / 65 : ℚ), (94 / 65 : ℚ), (362 / 15 : ℚ), (-2 / 15 : ℚ), (-2 : ℚ)] u) := by positivity
  by_contra hc; push Not at hc
  have hh := mul_nonneg hc hM.le
  rw [hid] at hh
  linarith
set_option maxHeartbeats 8000000 in
private lemma sign7_id (u : ℝ) (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0) :
    (2*u - (∑ i ∈ Finset.range 18, (u^(i+1)/(i+1) - (-u)^(i+1)/(i+1))) - 2*u^19/(1-u) - ((1 / 24 : ℝ) * (2*u)^2 * (1/(1+u)^2 - 1/(1-u)^2) + (-7 / 960 : ℝ) * (2*u)^4 * (1/(1+u)^4 - 1/(1-u)^4) + (31 / 8064 : ℝ) * (2*u)^6 * (1/(1+u)^6 - 1/(1-u)^6) + (-127 / 30720 : ℝ) * (2*u)^8 * (1/(1+u)^8 - 1/(1-u)^8) + (511 / 67584 : ℝ) * (2*u)^10 * (1/(1+u)^10 - 1/(1-u)^10) + (-1414477 / 67092480 : ℝ) * (2*u)^12 * (1/(1+u)^12 - 1/(1-u)^12) + (8191 / 98304 : ℝ) * (2*u)^14 * (1/(1+u)^14 - 1/(1-u)^14))) * ((1-u)^15*(1+u)^14) =  u^17 * (((237036478 / 255 : ℚ) : ℝ) + u * pe [(-237036478 / 255 : ℚ), (9947835752 / 1785 : ℚ), (-9947839322 / 1785 : ℚ), (79656890048 / 8415 : ℚ), (-79656654428 / 8415 : ℚ), (45445582922 / 8415 : ℚ), (-45447114452 / 8415 : ℚ), (105236368814 / 109395 : ℚ), (-105156729254 / 109395 : ℚ), (26305348996 / 765765 : ℚ), (-27838410526 / 765765 : ℚ), (2956568 / 765 : ℚ), (106492 / 765 : ℚ), (-4449862 / 765 : ℚ), (-144728 / 765 : ℚ), (56154968 / 8415 : ℚ), (1605592 / 8415 : ℚ), (-345280924 / 58905 : ℚ), (-8502506 / 58905 : ℚ), (33012818 / 8415 : ℚ), (680842 / 8415 : ℚ), (-71811902 / 36465 : ℚ), (-1191028 / 36465 : ℚ), (2383508 / 3315 : ℚ), (29812 / 3315 : ℚ), (-46024 / 255 : ℚ), (-386 / 255 : ℚ), (474 / 17 : ℚ), (2 / 17 : ℚ), (-2 : ℚ)] u) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pe]
  field_simp
  push_cast
  ring

set_option maxHeartbeats 8000000 in
private lemma sign7 (u : ℝ) (hu : 0 < u) (hu0 : u ≤ (1 / 2048 : ℝ)) :
    2*u - (∑ i ∈ Finset.range 18, (u^(i+1)/(i+1) - (-u)^(i+1)/(i+1))) - 2*u^19/(1-u) - ((1 / 24 : ℝ) * (2*u)^2 * (1/(1+u)^2 - 1/(1-u)^2) + (-7 / 960 : ℝ) * (2*u)^4 * (1/(1+u)^4 - 1/(1-u)^4) + (31 / 8064 : ℝ) * (2*u)^6 * (1/(1+u)^6 - 1/(1-u)^6) + (-127 / 30720 : ℝ) * (2*u)^8 * (1/(1+u)^8 - 1/(1-u)^8) + (511 / 67584 : ℝ) * (2*u)^10 * (1/(1+u)^10 - 1/(1-u)^10) + (-1414477 / 67092480 : ℝ) * (2*u)^12 * (1/(1+u)^12 - 1/(1-u)^12) + (8191 / 98304 : ℝ) * (2*u)^14 * (1/(1+u)^14 - 1/(1-u)^14)) > 0 := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 + u := by linarith
  have hM : 0 < (1-u)^15*(1+u)^14 := by positivity
  have hQ := pe_dom (237036478 / 255 : ℚ) [(-237036478 / 255 : ℚ), (9947835752 / 1785 : ℚ), (-9947839322 / 1785 : ℚ), (79656890048 / 8415 : ℚ), (-79656654428 / 8415 : ℚ), (45445582922 / 8415 : ℚ), (-45447114452 / 8415 : ℚ), (105236368814 / 109395 : ℚ), (-105156729254 / 109395 : ℚ), (26305348996 / 765765 : ℚ), (-27838410526 / 765765 : ℚ), (2956568 / 765 : ℚ), (106492 / 765 : ℚ), (-4449862 / 765 : ℚ), (-144728 / 765 : ℚ), (56154968 / 8415 : ℚ), (1605592 / 8415 : ℚ), (-345280924 / 58905 : ℚ), (-8502506 / 58905 : ℚ), (33012818 / 8415 : ℚ), (680842 / 8415 : ℚ), (-71811902 / 36465 : ℚ), (-1191028 / 36465 : ℚ), (2383508 / 3315 : ℚ), (29812 / 3315 : ℚ), (-46024 / 255 : ℚ), (-386 / 255 : ℚ), (474 / 17 : ℚ), (2 / 17 : ℚ), (-2 : ℚ)] (1 / 2048 : ℚ) u hu.le (by push_cast; linarith) (by decide +kernel)
  have hid := sign7_id u h1.ne' h2.ne'
  have hs : 0 < u^17 * (((237036478 / 255 : ℚ) : ℝ) + u * pe [(-237036478 / 255 : ℚ), (9947835752 / 1785 : ℚ), (-9947839322 / 1785 : ℚ), (79656890048 / 8415 : ℚ), (-79656654428 / 8415 : ℚ), (45445582922 / 8415 : ℚ), (-45447114452 / 8415 : ℚ), (105236368814 / 109395 : ℚ), (-105156729254 / 109395 : ℚ), (26305348996 / 765765 : ℚ), (-27838410526 / 765765 : ℚ), (2956568 / 765 : ℚ), (106492 / 765 : ℚ), (-4449862 / 765 : ℚ), (-144728 / 765 : ℚ), (56154968 / 8415 : ℚ), (1605592 / 8415 : ℚ), (-345280924 / 58905 : ℚ), (-8502506 / 58905 : ℚ), (33012818 / 8415 : ℚ), (680842 / 8415 : ℚ), (-71811902 / 36465 : ℚ), (-1191028 / 36465 : ℚ), (2383508 / 3315 : ℚ), (29812 / 3315 : ℚ), (-46024 / 255 : ℚ), (-386 / 255 : ℚ), (474 / 17 : ℚ), (2 / 17 : ℚ), (-2 : ℚ)] u) := by positivity
  by_contra hc; push Not at hc
  have hh := mul_nonpos_of_nonpos_of_nonneg hc hM.le
  rw [hid] at hh
  linarith
private noncomputable def C6 (x : ℝ) : ℝ :=
  (1 / 24 : ℝ) * (1 / x ^ 2) + (-7 / 960 : ℝ) * (1 / x ^ 4) + (31 / 8064 : ℝ) * (1 / x ^ 6) + (-127 / 30720 : ℝ) * (1 / x ^ 8) + (511 / 67584 : ℝ) * (1 / x ^ 10) + (-1414477 / 67092480 : ℝ) * (1 / x ^ 12)

private noncomputable def C7 (x : ℝ) : ℝ := C6 x + (8191 / 98304 : ℝ) * (1 / x ^ 14)

private noncomputable def a6 (N : ℕ) : ℝ := (harmonic N : ℝ) - log ((N : ℝ) + 1 / 2) - C6 ((N : ℝ) + 1 / 2)

private noncomputable def a7 (N : ℕ) : ℝ := (harmonic N : ℝ) - log ((N : ℝ) + 1 / 2) - C7 ((N : ℝ) + 1 / 2)

private lemma pw (y u v : ℝ) (hy : 0 < y) (hyu : 2 * u * y = 1) (hv : 0 < v) (k : ℕ) :
    1 / (y * v) ^ k = (2 * u) ^ k * (1 / v ^ k) := by
  have h2 : (2 * u) ^ k * y ^ k = 1 := by rw [← mul_pow, hyu, one_pow]
  have hyk : 0 < y ^ k := pow_pos hy k
  have hvk : 0 < v ^ k := pow_pos hv k
  rw [mul_pow, eq_comm, mul_one_div, div_eq_div_iff hvk.ne' (mul_pos hyk hvk).ne', ← mul_assoc, h2]

private lemma step_setup (N : ℕ) (hN : 1023 ≤ N) : ∃ y u : ℝ, 0 < y ∧ 0 < u ∧ u ≤ 1 / 2048 ∧
    2 * u * y = 1 ∧ ((N + 1 : ℕ) : ℝ) + 1 / 2 = y * (1 + u) ∧ (N : ℝ) + 1 / 2 = y * (1 - u) ∧
    (harmonic (N + 1) : ℝ) = harmonic N + 2 * u := by
  have hyN : (1024 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (1023 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine ⟨(N : ℝ) + 1, 1 / (2 * ((N : ℝ) + 1)), by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · field_simp
  · push_cast
    field_simp
  · field_simp
    ring
  · rw [harmonic_succ]
    push_cast
    field_simp

private lemma log_pair (u : ℝ) (hu : 0 < u) (hu1 : u < 1) (n : ℕ) :
    |(∑ i ∈ Finset.range n, u ^ (i + 1) / (i + 1)) + log (1 - u)| ≤ u ^ (n + 1) / (1 - u) ∧
    |(∑ i ∈ Finset.range n, (-u) ^ (i + 1) / (i + 1)) + log (1 + u)| ≤ u ^ (n + 1) / (1 - u) := by
  have hua : |u| < 1 := by rw [abs_of_pos hu]; exact hu1
  have hub : |-u| < 1 := by rw [abs_neg, abs_of_pos hu]; exact hu1
  have h1 := Real.abs_log_sub_add_sum_range_le hua n
  have h2 := Real.abs_log_sub_add_sum_range_le hub n
  rw [abs_of_pos hu] at h1
  rw [abs_neg, abs_of_pos hu, sub_neg_eq_add] at h2
  exact ⟨h1, h2⟩

set_option maxHeartbeats 4000000 in
private lemma step6 (N : ℕ) (hN : 1023 ≤ N) : a6 (N + 1) < a6 N := by
  obtain ⟨y, u, hy, hu, hu0, hyu, hp, hm, hh⟩ := step_setup N hN
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < 1 - u := by linarith
  have hC : C6 (y * (1 + u)) - C6 (y * (1 - u)) = ((1 / 24 : ℝ) * (2*u)^2 * (1/(1+u)^2 - 1/(1-u)^2) + (-7 / 960 : ℝ) * (2*u)^4 * (1/(1+u)^4 - 1/(1-u)^4) + (31 / 8064 : ℝ) * (2*u)^6 * (1/(1+u)^6 - 1/(1-u)^6) + (-127 / 30720 : ℝ) * (2*u)^8 * (1/(1+u)^8 - 1/(1-u)^8) + (511 / 67584 : ℝ) * (2*u)^10 * (1/(1+u)^10 - 1/(1-u)^10) + (-1414477 / 67092480 : ℝ) * (2*u)^12 * (1/(1+u)^12 - 1/(1-u)^12)) := by
    simp only [C6, pw y u (1 + u) hy hyu h1, pw y u (1 - u) hy hyu h2]
    ring
  obtain ⟨hA, hB⟩ := log_pair u hu (by linarith) 16
  obtain ⟨a1, b1⟩ := abs_le.mp hA
  obtain ⟨a2, b2⟩ := abs_le.mp hB
  have hsum := Finset.sum_sub_distrib (s := Finset.range 16)
    (f := fun i : ℕ => u ^ (i + 1) / ((i : ℝ) + 1)) (g := fun i : ℕ => (-u) ^ (i + 1) / ((i : ℝ) + 1))
  have hs := sign6 u hu hu0
  have hl1 : log (y * (1 + u)) = log y + log (1 + u) := log_mul hy.ne' h1.ne'
  have hl2 : log (y * (1 - u)) = log y + log (1 - u) := log_mul hy.ne' h2.ne'
  have he : 2 * u ^ 17 / (1 - u) = 2 * (u ^ (16 + 1) / (1 - u)) := by ring
  simp only [a6]
  rw [hp, hm, hh, hl1, hl2]
  linarith

set_option maxHeartbeats 4000000 in
private lemma step7 (N : ℕ) (hN : 1023 ≤ N) : a7 N < a7 (N + 1) := by
  obtain ⟨y, u, hy, hu, hu0, hyu, hp, hm, hh⟩ := step_setup N hN
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < 1 - u := by linarith
  have hC : C7 (y * (1 + u)) - C7 (y * (1 - u)) = ((1 / 24 : ℝ) * (2*u)^2 * (1/(1+u)^2 - 1/(1-u)^2) + (-7 / 960 : ℝ) * (2*u)^4 * (1/(1+u)^4 - 1/(1-u)^4) + (31 / 8064 : ℝ) * (2*u)^6 * (1/(1+u)^6 - 1/(1-u)^6) + (-127 / 30720 : ℝ) * (2*u)^8 * (1/(1+u)^8 - 1/(1-u)^8) + (511 / 67584 : ℝ) * (2*u)^10 * (1/(1+u)^10 - 1/(1-u)^10) + (-1414477 / 67092480 : ℝ) * (2*u)^12 * (1/(1+u)^12 - 1/(1-u)^12) + (8191 / 98304 : ℝ) * (2*u)^14 * (1/(1+u)^14 - 1/(1-u)^14)) := by
    simp only [C7, C6, pw y u (1 + u) hy hyu h1, pw y u (1 - u) hy hyu h2]
    ring
  obtain ⟨hA, hB⟩ := log_pair u hu (by linarith) 18
  obtain ⟨a1, b1⟩ := abs_le.mp hA
  obtain ⟨a2, b2⟩ := abs_le.mp hB
  have hsum := Finset.sum_sub_distrib (s := Finset.range 18)
    (f := fun i : ℕ => u ^ (i + 1) / ((i : ℝ) + 1)) (g := fun i : ℕ => (-u) ^ (i + 1) / ((i : ℝ) + 1))
  have hs := sign7 u hu hu0
  have hl1 : log (y * (1 + u)) = log y + log (1 + u) := log_mul hy.ne' h1.ne'
  have hl2 : log (y * (1 - u)) = log y + log (1 - u) := log_mul hy.ne' h2.ne'
  have he : 2 * u ^ 19 / (1 - u) = 2 * (u ^ (18 + 1) / (1 - u)) := by ring
  simp only [a7]
  rw [hp, hm, hh, hl1, hl2]
  linarith

private lemma a6_chain (j : ℕ) : a6 (2048 + j) ≤ a6 2048 := by
  induction j with
  | zero => simp
  | succ j ih => exact (step6 (2048 + j) (by omega)).le.trans ih

private lemma a7_chain (j : ℕ) : a7 2048 ≤ a7 (2048 + j) := by
  induction j with
  | zero => simp
  | succ j ih => exact ih.trans (step7 (2048 + j) (by omega)).le

private lemma inv_pow_le (x : ℝ) (hx : 1 ≤ x) (k : ℕ) (hk : k ≠ 0) : 1 / x ^ k ≤ 1 / x :=
  one_div_le_one_div_of_le (by linarith) (le_self_pow₀ hx hk)

private lemma tails (N : ℕ) (hN : 1 ≤ N) :
    eulerMascheroniConstant - 1 / (N : ℝ) ≤ a6 N ∧ a7 N ≤ eulerMascheroniConstant + 1 / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx : (1 : ℝ) ≤ (N : ℝ) + 1 / 2 := by linarith
  have hxN : 1 / ((N : ℝ) + 1 / 2) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨hl, hu⟩ := OMA.R_oeis_a002387_R2.harmonic_midpoint_error N (by omega)
  have hq : 1 / (24 * (N : ℝ) ^ 2) ≤ 1 / 24 * (1 / (N : ℝ)) := by
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have t2 := inv_pow_le _ hx 2 (by norm_num)
  have t4 := inv_pow_le _ hx 4 (by norm_num)
  have t6 := inv_pow_le _ hx 6 (by norm_num)
  have t8 := inv_pow_le _ hx 8 (by norm_num)
  have t10 := inv_pow_le _ hx 10 (by norm_num)
  have t12 := inv_pow_le _ hx 12 (by norm_num)
  have t14 := inv_pow_le _ hx 14 (by norm_num)
  have p2 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) ^ 2 := by positivity
  have p4 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) ^ 4 := by positivity
  have p6 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) ^ 6 := by positivity
  have p8 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) ^ 8 := by positivity
  have p10 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) ^ 10 := by positivity
  have p12 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) ^ 12 := by positivity
  have p14 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) ^ 14 := by positivity
  simp only [a6, a7, C7, C6]
  constructor <;> linarith

private lemma gamma_le_a6 : eulerMascheroniConstant ≤ a6 2048 := by
  by_contra h
  push Not at h
  have hpos : 0 < eulerMascheroniConstant - a6 2048 := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (eulerMascheroniConstant - a6 2048))
  have h1 := (tails (2048 + j) (by omega)).1
  have h2 := a6_chain j
  have hj' := (div_lt_iff₀ hpos).mp hj
  have h3 : 1 / ((2048 + j : ℕ) : ℝ) < eulerMascheroniConstant - a6 2048 := by
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith
  linarith

private lemma a7_le_gamma : a7 2048 ≤ eulerMascheroniConstant := by
  by_contra h
  push Not at h
  have hpos : 0 < a7 2048 - eulerMascheroniConstant := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (a7 2048 - eulerMascheroniConstant))
  have h1 := (tails (2048 + j) (by omega)).2
  have h2 := a7_chain j
  have hj' := (div_lt_iff₀ hpos).mp hj
  have h3 : 1 / ((2048 + j : ℕ) : ℝ) < a7 2048 - eulerMascheroniConstant := by
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith
  linarith

private def hs : ℕ → ℕ → ℚ
  | 0, a => 1 / ((a : ℚ) + 1)
  | d + 1, a => hs d a + hs d (a + 2 ^ d)

private lemma hs_eq (d : ℕ) : ∀ a : ℕ, hs d a = ∑ i ∈ Finset.range (2 ^ d), 1 / ((a : ℚ) + i + 1) := by
  induction d with
  | zero => intro a; simp [hs]
  | succ d ih =>
    intro a
    rw [pow_succ, mul_two, Finset.sum_range_add, hs, ih, ih]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring

private lemma harmonic_2048 : harmonic 2048 = hs 11 0 := by
  rw [hs_eq]
  simp only [harmonic]
  refine Finset.sum_congr (by norm_num) (fun i _ => ?_)
  push_cast
  ring

private def eLo : ℚ := (1359140914229522617680143735676331248878623546849979787483483 : ℚ) / 500000000000000000000000000000000000000000000000000000000000
private def eHi : ℚ := (2718281828459045235360287471352662497757247093699959574966969 : ℚ) / 1000000000000000000000000000000000000000000000000000000000000
private def tLo : ℚ := (101039380944229313452612952604084066786060989090830482522033 : ℚ) / 500000000000000000000000000000000000000000000000000000000000
private def tHi : ℚ := (40415752377691725381045181041633626714424395637059457152159 : ℚ) / 200000000000000000000000000000000000000000000000000000000000
private def xLo : ℚ := (408515287268496541685820214644599899233084309437501576422573 : ℚ) / 500000000000000000000000000000000000000000000000000000000000
private def xHi : ℚ := (817030574536993083371640429289199798466168618877974138049539 : ℚ) / 1000000000000000000000000000000000000000000000000000000000000

private def C6Q (x : ℚ) : ℚ :=
  (1 / 24 : ℚ) * (1 / x ^ 2) + (-7 / 960 : ℚ) * (1 / x ^ 4) + (31 / 8064 : ℚ) * (1 / x ^ 6) + (-127 / 30720 : ℚ) * (1 / x ^ 8) + (511 / 67584 : ℚ) * (1 / x ^ 10) + (-1414477 / 67092480 : ℚ) * (1 / x ^ 12)

private def C7Q (x : ℚ) : ℚ := C6Q x + (8191 / 98304 : ℚ) * (1 / x ^ 14)

private lemma C6_cast (x : ℚ) : C6 (x : ℝ) = (C6Q x : ℝ) := by
  simp only [C6, C6Q]
  push_cast
  ring

private lemma C7_cast (x : ℚ) : C7 (x : ℝ) = (C7Q x : ℝ) := by
  simp only [C7, C7Q, C6_cast]
  push_cast
  ring

private lemma t_bounds : hs 11 0 - C6Q (4097 / 2) - 8 ≤ tHi ∧ tLo ≤ hs 11 0 - C7Q (4097 / 2) - 8 := by
  decide +kernel

private lemma gamma_bounds :
    ((hs 11 0 : ℚ) : ℝ) - log (4097 / 2) - (C7Q (4097 / 2) : ℝ) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ ((hs 11 0 : ℚ) : ℝ) - log (4097 / 2) - (C6Q (4097 / 2) : ℝ) := by
  have h6 := gamma_le_a6
  have h7 := a7_le_gamma
  have hx : ((2048 : ℕ) : ℝ) + 1 / 2 = ((4097 / 2 : ℚ) : ℝ) := by push_cast; norm_num
  have hx' : ((4097 / 2 : ℚ) : ℝ) = 4097 / 2 := by push_cast; norm_num
  simp only [a6, a7] at h6 h7
  rw [hx, C6_cast, harmonic_2048, hx'] at h6
  rw [hx, C7_cast, harmonic_2048, hx'] at h7
  exact ⟨h7, h6⟩

private def taylorExp : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => taylorExp n x + x ^ n / (n.factorial : ℚ)

private lemma taylorExp_eq_sum (N : ℕ) (x : ℚ) :
    ((taylorExp N x : ℚ) : ℝ) = ∑ i ∈ Finset.range N, (x : ℝ) ^ i / (i.factorial : ℝ) := by
  induction N with
  | zero => simp [taylorExp]
  | succ N ih =>
    rw [taylorExp, Finset.sum_range_succ, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, ih]

private lemma exp_rat_bounds (x : ℚ) (hx : |x| ≤ 1) (N : ℕ) (hN : 0 < N) (lo hi : ℚ)
    (hlo : lo < taylorExp N x - |x| ^ N * ((N + 1 : ℚ) / (N.factorial * N)))
    (hhi : taylorExp N x + |x| ^ N * ((N + 1 : ℚ) / (N.factorial * N)) < hi) :
    (lo : ℝ) < exp (x : ℝ) ∧ exp (x : ℝ) < (hi : ℝ) := by
  have hb := Real.exp_bound (show |(x : ℝ)| ≤ 1 by exact_mod_cast hx) hN
  rw [← taylorExp_eq_sum] at hb
  have habs := abs_sub_le_iff.mp hb
  have hloR : (lo : ℝ) < (taylorExp N x : ℝ) - |(x : ℝ)| ^ N * (((N : ℝ) + 1) / ((N.factorial : ℝ) * N)) := by
    have h := Rat.cast_lt (K := ℝ).mpr hlo
    push_cast [Rat.cast_abs] at h
    exact h
  have hhiR : (taylorExp N x : ℝ) + |(x : ℝ)| ^ N * (((N : ℝ) + 1) / ((N.factorial : ℝ) * N)) < (hi : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hhi
    push_cast [Rat.cast_abs] at h
    exact h
  have hN1 : (N.succ : ℝ) = (N : ℝ) + 1 := by simp
  rw [hN1] at habs
  exact ⟨by linarith, by linarith⟩

private lemma x_bounds (m : ℕ) :
    (4097 / 2 : ℝ) * (eLo : ℝ) ^ m * (xLo : ℝ) < exp (((m + 8 : ℕ) : ℝ) - eulerMascheroniConstant) ∧
    exp (((m + 8 : ℕ) : ℝ) - eulerMascheroniConstant) < (4097 / 2 : ℝ) * (eHi : ℝ) ^ m * (xHi : ℝ) := by
  obtain ⟨g7, g6⟩ := gamma_bounds
  obtain ⟨tb6, tb7⟩ := t_bounds
  have tb6' : ((hs 11 0 : ℚ) : ℝ) - (C6Q (4097 / 2) : ℝ) - 8 ≤ (tHi : ℝ) := by exact_mod_cast tb6
  have tb7' : (tLo : ℝ) ≤ ((hs 11 0 : ℚ) : ℝ) - (C7Q (4097 / 2) : ℝ) - 8 := by exact_mod_cast tb7
  have he := exp_rat_bounds 1 (by decide +kernel) 50 (by norm_num) eLo eHi (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_one] at he
  have hxl := exp_rat_bounds (-tHi) (by decide +kernel) 36 (by norm_num) xLo 1 (by decide +kernel) (by decide +kernel)
  have hxh := exp_rat_bounds (-tLo) (by decide +kernel) 36 (by norm_num) 0 xHi (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_neg] at hxl hxh
  have heLo0 : (0 : ℝ) ≤ eLo := by exact_mod_cast (show (0 : ℚ) ≤ eLo by decide +kernel)
  have hxLo0 : (0 : ℝ) ≤ xLo := by exact_mod_cast (show (0 : ℚ) ≤ xLo by decide +kernel)
  have hsplit : ∀ s : ℝ, exp ((m : ℝ) + log (4097 / 2) + s) = (4097 / 2) * exp 1 ^ m * exp s := by
    intro s
    rw [exp_add, exp_add, exp_log (by norm_num), Real.exp_one_pow]
    ring
  have hcast : ((m + 8 : ℕ) : ℝ) = (m : ℝ) + 8 := by push_cast; ring
  constructor
  · calc (4097 / 2 : ℝ) * (eLo : ℝ) ^ m * (xLo : ℝ)
        ≤ (4097 / 2) * exp 1 ^ m * (xLo : ℝ) := by gcongr; exact he.1.le
      _ < (4097 / 2) * exp 1 ^ m * exp (-(tHi : ℝ)) := by gcongr; exact hxl.1
      _ = exp ((m : ℝ) + log (4097 / 2) + -(tHi : ℝ)) := (hsplit _).symm
      _ ≤ exp (((m + 8 : ℕ) : ℝ) - eulerMascheroniConstant) := by
        apply exp_le_exp.mpr
        rw [hcast]
        linarith
  · calc exp (((m + 8 : ℕ) : ℝ) - eulerMascheroniConstant)
        ≤ exp ((m : ℝ) + log (4097 / 2) + -(tLo : ℝ)) := by
          apply exp_le_exp.mpr
          rw [hcast]
          linarith
      _ = (4097 / 2) * exp 1 ^ m * exp (-(tLo : ℝ)) := hsplit _
      _ < (4097 / 2) * exp 1 ^ m * (xHi : ℝ) := by gcongr; exact hxh.2
      _ ≤ (4097 / 2 : ℝ) * (eHi : ℝ) ^ m * (xHi : ℝ) := by
          have hxHi0 : (0 : ℝ) ≤ xHi := (exp_pos _).le.trans hxh.2.le
          gcongr
          exact he.2.le

private def lowB (m : ℕ) : ℚ := 4097 / 2 * eLo ^ m * xLo

private def upB (m : ℕ) : ℚ := 4097 / 2 * eHi ^ m * xHi

private def checkRow (m : ℕ) (kb : ℕ × Bool) : Bool :=
  if kb.2 then decide (((kb.1 : ℚ) ^ 2 + kb.1 + 1 / 3) < lowB m ^ 2) && decide (upB m < (kb.1 : ℚ) + 1)
  else decide ((kb.1 : ℚ) < lowB m) && decide (upB m < (kb.1 : ℚ) + 1 / 2)

private def tbl : List (ℕ × Bool) := [(675213, true), (1835420, true), (4989191, false), (13562027, false), (36865412, false), (100210580, true), (272400600, false), (740461601, false), (2012783315, false), (5471312310, false), (14872568831, false), (40427833596, false), (109894245428, true), (298723530400, true), (812014744422, false), (2207284924203, false), (6000022499693, false), (16309752131261, true), (44334502845080, false), (120513673457547, true), (327590128640499, true), (890482293866031, false), (2420581837980560, true), (6579823624480555, false), (17885814992891026, false), (48618685882356024, false), (132159290357566703, false), (359246197441016284, false), (976532410446924922, true), (2654490306219185925, true), (7215652763216299614, false), (19614177786721165095, false), (53316863057809197640, false), (144930260000482107388, false), (393961292153155329065, false), (1070897821576167177938, false), (2911002088526872100231, false), (7912924079848925358601, false), (21509557736229344884236, false), (58469039932582905432687, false), (158935328776186391138258, false), (432031016112471451577157, false), (1174382060429228130465261, true), (3192301414533063196442768, true), (8677574926089331546241280, true), (23588094236680472471118020, true), (64119087931548061631271999, false), (174293751581694765651535159, true), (473779537738475855129933155, true), (1287866308130225372826504725, false), (3500783582875029181027036603, false), (9516116398696941841501814186, true), (25867486284079027778882966608, false), (70315117913925613256698835559, false), (191136307291379082511624692910, true), (519562350868919872217129342738, false), (1412316897118447520274872345233, true), (3839075357462738800375895709459, false), (10435688782275876319204679565481, false), (28367143184314416294476149278379, true), (77109889843217734371244199191996, true), (209606412355297463920369837672527, true), (569769301833898600601889960891565, false), (1548793539588883523672155998238745, true), (4210057334699226968111701228131113, true), (11444122349683629273152884131857776, true), (31108349825807040839802780879983900, false), (84561262044838384316747509193582007, true), (229861342008047745722830730247403276, false), (624827909045685970797051309751852405, true), (1698458351072949270779716460863436732, true), (4616888472116111518644282411211592430, false), (12550004037775271302466974506994737925, false), (34114447922972165086558975884968520121, false), (92732683876927654880596338797778137600, true), (252073569486889529428455928155758001446, false), (685207003371020263122059958005466586971, true), (1862585745996320133197441417245010973713, false), (5063032987288631885090741933873056647849, true), (13762750566235404213510357318770018360477, false), (37411034773812134716702297182276574136287, false), (101693736009502973349116272862661579593049, true), (276432234662743192748020298015175353222438, false), (751420720284061429699574124556466469559611, true), (2042573289475771283785445559104869149699180, false), (5552289856077806263406249735487322851932337, true), (15092688622113788323693563264538101449859497, false)]

private lemma tbl_ok : (List.range 87).all (fun i => checkRow (i + 6) (tbl.getD i (0, false))) = true := by
  decide +kernel

private lemma shape (n : ℕ) (h13 : 13 < n) (h100 : n ≤ 100) : ∃ K : ℕ,
    ((K : ℝ) < exp ((n : ℝ) - eulerMascheroniConstant) ∧
      exp ((n : ℝ) - eulerMascheroniConstant) < (K : ℝ) + 1 / 2) ∨
    ((K : ℝ) ^ 2 + K + 1 / 3 < exp ((n : ℝ) - eulerMascheroniConstant) ^ 2 ∧
      exp ((n : ℝ) - eulerMascheroniConstant) < (K : ℝ) + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 14 := ⟨n - 14, by omega⟩
  have hchk := List.all_eq_true.mp tbl_ok i (List.mem_range.mpr (by omega))
  obtain ⟨hlo, hhi⟩ := x_bounds (i + 6)
  rw [show i + 6 + 8 = i + 14 by omega] at hlo hhi
  have hL : ((lowB (i + 6) : ℚ) : ℝ) = 4097 / 2 * (eLo : ℝ) ^ (i + 6) * (xLo : ℝ) := by
    simp only [lowB]; push_cast; ring
  have hU : ((upB (i + 6) : ℚ) : ℝ) = 4097 / 2 * (eHi : ℝ) ^ (i + 6) * (xHi : ℝ) := by
    simp only [upB]; push_cast; ring
  have heLo0 : (0 : ℝ) ≤ eLo := by exact_mod_cast (show (0 : ℚ) ≤ eLo by decide +kernel)
  have hxLo0 : (0 : ℝ) ≤ xLo := by exact_mod_cast (show (0 : ℚ) ≤ xLo by decide +kernel)
  generalize tbl.getD i (0, false) = kb at hchk
  obtain ⟨K, b⟩ := kb
  refine ⟨K, ?_⟩
  cases b with
  | false =>
    left
    simp only [checkRow, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨c1, c2⟩ := hchk
    have c1' : (K : ℝ) < ((lowB (i + 6) : ℚ) : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr c1
      push_cast at h
      exact h
    have c2' : ((upB (i + 6) : ℚ) : ℝ) < (K : ℝ) + 1 / 2 := by
      have h := Rat.cast_lt (K := ℝ).mpr c2
      push_cast at h
      exact h
    rw [hL] at c1'
    rw [hU] at c2'
    exact ⟨c1'.trans hlo, hhi.trans c2'⟩
  | true =>
    right
    simp only [checkRow, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨c1, c2⟩ := hchk
    have c1' : (K : ℝ) ^ 2 + K + 1 / 3 < ((lowB (i + 6) : ℚ) : ℝ) ^ 2 := by
      have h := Rat.cast_lt (K := ℝ).mpr c1
      push_cast at h
      exact h
    have c2' : ((upB (i + 6) : ℚ) : ℝ) < (K : ℝ) + 1 := by
      have h := Rat.cast_lt (K := ℝ).mpr c2
      push_cast at h
      exact h
    rw [hL] at c1'
    rw [hU] at c2'
    have hp0 : (0 : ℝ) ≤ 4097 / 2 * (eLo : ℝ) ^ (i + 6) * (xLo : ℝ) := by positivity
    have hsq := pow_lt_pow_left₀ hlo hp0 (by norm_num : (2 : ℕ) ≠ 0)
    exact ⟨c1'.trans hsq, hhi.trans c2'⟩

private lemma sq_exp (t : ℝ) : exp (2 * t) = exp t ^ 2 := by rw [two_mul, exp_add, sq]

private lemma leaf1 (n k : ℕ) (h13 : 13 < n) (h100 : n ≤ 100)
    (hmid : ((k : ℝ) + 1 / 2) ^ 2 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)))
    (hstrip : exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3) : False := by
  obtain ⟨K, hK⟩ := shape n h13 h100
  rw [sq_exp] at hmid hstrip
  have hx0 : 0 < exp ((n : ℝ) - eulerMascheroniConstant) := exp_pos _
  generalize exp ((n : ℝ) - eulerMascheroniConstant) = x at hK hmid hstrip hx0
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hkx : (k : ℝ) + 1 / 2 ≤ x := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : (0 : ℝ) < k + 1 / 2 + x)]
  rcases hK with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hkK : k < K := by exact_mod_cast (show (k : ℝ) < K by linarith)
    have hkK' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK
    have e1 : (K : ℝ) ^ 2 < x ^ 2 := by gcongr
    have e2 : ((k : ℝ) + 1) ^ 2 ≤ (K : ℝ) ^ 2 := by gcongr
    nlinarith
  · have hkK : k < K + 1 := by exact_mod_cast (show (k : ℝ) < K + 1 by linarith)
    have hkK' : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp hkK
    have e2 : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by gcongr
    nlinarith

private lemma leaf2 (n k : ℕ) (h13 : 13 < n) (h100 : n ≤ 100)
    (hlow : (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) <
      exp (2 * ((n : ℝ) - eulerMascheroniConstant)))
    (hhigh : exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3) : False := by
  obtain ⟨K, hK⟩ := shape n h13 h100
  rw [sq_exp] at hlow hhigh
  have hx0 : 0 < exp ((n : ℝ) - eulerMascheroniConstant) := exp_pos _
  generalize exp ((n : ℝ) - eulerMascheroniConstant) = x at hK hlow hhigh hx0
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hq : 1 / (27 * ((k : ℝ) + 1) ^ 2) ≤ 1 / 27 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rcases hK with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : (K : ℝ) ^ 2 < x ^ 2 := by gcongr
    have e3 : x ^ 2 < ((K : ℝ) + 1 / 2) ^ 2 := by gcongr
    rcases le_or_gt K k with hkK | hkK
    · have hkK' : (K : ℝ) ≤ k := by exact_mod_cast hkK
      have e2 : (K : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
      nlinarith
    · have hkK' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK
      have e2 : ((k : ℝ) + 1) ^ 2 ≤ (K : ℝ) ^ 2 := by gcongr
      nlinarith
  · have e3 : x ^ 2 < ((K : ℝ) + 1) ^ 2 := by gcongr
    rcases le_or_gt k K with hkK | hkK
    · have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
      have e2 : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by gcongr
      nlinarith
    · have hkK' : (K : ℝ) + 1 ≤ k := by exact_mod_cast hkK
      have e2 : ((K : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
      nlinarith

end OMA.S190_a002387_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a002387_R2_H1_R1.H1 := by
  intro n k h13 h100 _ hmid hstrip
  exact (OMA.S190_a002387_R2_H1_R1_H1.leaf1 n k h13 h100 hmid hstrip).elim
