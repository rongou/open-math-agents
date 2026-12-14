import OMAStatements.S_oeis_a392200

-- The witness and reset argument are due to divmxnd0x, PR 127181.
namespace A392200Check
open OMA.S_oeis_a392200

def step (x m : ℕ) : ℕ := if Nat.gcd x m = 1 then x + m else m / Nat.gcd x m

lemma step_seq (m : ℕ) : b (m + 1) = step (b m) (m + 1) := rfl

def Good (m : ℕ) : Prop := b m ∣ m ∧ b m < m ∧ ¬ b m ∣ 6

lemma reset {m x : ℕ} (hm : 0 < m) (hx : b m = step x m)
    (hg : Nat.gcd x m ≠ 1) (hex : ¬ m ∣ 6 * x) : Good m := by
  have hd := Nat.gcd_dvd_right x m
  have hg' : 1 < Nat.gcd x m := by
    have := Nat.gcd_pos_of_pos_right x hm
    omega
  unfold Good
  rw [hx, step, if_neg hg]
  refine ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hm hg', ?_⟩
  intro h
  apply hex
  calc
    m = (m / Nat.gcd x m) * Nat.gcd x m := (Nat.div_mul_cancel hd).symm
    _ ∣ 6 * x := mul_dvd_mul h (Nat.gcd_dvd_left x m)

lemma arithmetic {u m d c : ℕ} (hm : 300 < m) (hu : u ∣ m)
    (hd : d ≤ 6) (hc : c ≤ 40) (hc' : 0 < c) (he : d * u = m + c) : False := by
  have huc : u ∣ c := (Nat.dvd_add_right hu).1 (he ▸ Nat.dvd_mul_left u d)
  have hule := Nat.le_of_dvd hc' huc
  have hmul : d * u ≤ 6 * u := Nat.mul_le_mul_right u hd
  omega

lemma shift2 {u m : ℕ} (hm : 300 < m) (hd : u ∣ m) (hu : 4 ≤ u) (hl : 2 * u ≤ m) :
    ¬ m + 2 ∣ 6 * (u + (m + 1)) := by
  rintro ⟨k, hk⟩
  have hlow : 6 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_left (m + 2) (show k ≤ 5 by omega)
    omega
  have hhigh : k < 9 := by
    by_contra! h
    have := Nat.mul_le_mul_left (m + 2) h
    omega
  interval_cases k
  · omega
  · exact arithmetic hm hd (d := 6) (c := 8) (by omega) (by omega) (by omega) (by omega)
  · exact arithmetic hm hd (d := 3) (c := 5) (by omega) (by omega) (by omega) (by omega)

lemma shift3 {u m : ℕ} (hm : 300 < m) (hd : u ∣ m) (hu : 4 ≤ u) (hl : 2 * u ≤ m) :
    ¬ m + 3 ∣ 6 * (u + (m + 1) + (m + 2)) := by
  rintro ⟨k, hk⟩
  have hlow : 12 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_left (m + 3) (show k ≤ 11 by omega)
    omega
  have hhigh : k < 15 := by
    by_contra! h
    have := Nat.mul_le_mul_left (m + 3) h
    omega
  interval_cases k
  · omega
  · exact arithmetic hm hd (d := 6) (c := 21) (by omega) (by omega) (by omega) (by omega)
  · exact arithmetic hm hd (d := 3) (c := 12) (by omega) (by omega) (by omega) (by omega)

lemma shift4 {u m : ℕ} (hm : 300 < m) (hd : u ∣ m) (hu : 4 ≤ u) (hn : u ≠ 6) (hl : 2 * u ≤ m) :
    ¬ m + 4 ∣ 6 * (u + (m + 1) + (m + 2) + (m + 3)) := by
  rintro ⟨k, hk⟩
  have hlow : 17 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_left (m + 4) (show k ≤ 16 by omega)
    omega
  have hhigh : k < 21 := by
    by_contra! h
    have := Nat.mul_le_mul_left (m + 4) h
    omega
  interval_cases k
  · omega
  · omega
  · exact arithmetic hm hd (d := 6) (c := 40) (by omega) (by omega) (by omega) (by omega)
  · exact arithmetic hm hd (d := 3) (c := 22) (by omega) (by omega) (by omega) (by omega)

lemma coprime_parity {x y : ℕ} (h : Nat.gcd x y = 1) : x % 2 = 1 ∨ y % 2 = 1 := by
  by_contra! he
  have he' := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (show x % 2 = 0 by omega))
    (Nat.dvd_of_mod_eq_zero (show y % 2 = 0 by omega))
  rw [h] at he'
  omega

lemma next {m : ℕ} (hm : 300 < m) (hg : Good m) : Good (m + 2) ∨ Good (m + 3) ∨ Good (m + 4) := by
  obtain ⟨hd, hlt, h6⟩ := hg
  generalize ue : b m = u at hd hlt h6
  have hu0 : 0 < u := by
    by_contra! hz
    have h0 : u = 0 := by omega
    rw [h0] at hd
    have := Nat.eq_zero_of_zero_dvd hd
    omega
  have hu : 4 ≤ u := by
    by_contra! h
    interval_cases u <;> exact h6 (by norm_num)
  have hn : u ≠ 6 := by
    intro he
    exact h6 (he.symm ▸ dvd_rfl)
  have hl : 2 * u ≤ m := by
    obtain ⟨q, hq⟩ := hd
    have hq' : 2 ≤ q := by
      by_contra! hh
      interval_cases q <;> simp only [Nat.mul_zero, Nat.mul_one] at hq <;> omega
    rw [hq, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left u hq'
  have h1 : Nat.gcd u (m + 1) = 1 :=
    Nat.Coprime.coprime_dvd_left hd (show Nat.Coprime m (m + 1) by simp)
  have e1 : b (m + 1) = u + (m + 1) := by
    rw [step_seq, ue, step, if_pos h1]
  have e2 : b (m + 2) = step (u + (m + 1)) (m + 2) := by
    rw [← e1]; exact step_seq (m + 1)
  by_cases h2 : Nat.gcd (u + (m + 1)) (m + 2) = 1
  · rw [step, if_pos h2] at e2
    have e3 : b (m + 3) = step (u + (m + 1) + (m + 2)) (m + 3) := by
      rw [← e2]; exact step_seq (m + 2)
    by_cases h3 : Nat.gcd (u + (m + 1) + (m + 2)) (m + 3) = 1
    · rw [step, if_pos h3] at e3
      have e4 : b (m + 4) = step (u + (m + 1) + (m + 2) + (m + 3)) (m + 4) := by
        rw [← e3]; exact step_seq (m + 3)
      refine Or.inr (Or.inr (reset (by omega) e4 ?_ (shift4 hm hd hu hn hl)))
      intro h4
      have p2 := coprime_parity h2
      have p3 := coprime_parity h3
      have p4 := coprime_parity h4
      have pp : u % 2 = 0 → m % 2 = 0 := fun h =>
        Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hd)
      omega
    · exact Or.inr (Or.inl (reset (by omega) e3 h3 (shift3 hm hd hu hl)))
  · exact Or.inl (reset (by omega) e2 h2 (shift2 hm hd hu hl))

lemma nearby {m₀ : ℕ} (h₀ : 300 < m₀) (hg : Good m₀) (n : ℕ) (hn : m₀ ≤ n) :
    ∃ m, Good m ∧ m ≤ n ∧ n < m + 4 ∧ 300 < m := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨m₀, hg, le_rfl, by omega, h₀⟩
  | succ n hn ih =>
    obtain ⟨m, hg, hm, hclose, hlarge⟩ := ih
    by_cases h : n + 1 < m + 4
    · exact ⟨m, hg, by omega, h, hlarge⟩
    · rcases next hlarge hg with hh | hh | hh
      · exact ⟨m + 2, hh, by omega, by omega, by omega⟩
      · exact ⟨m + 3, hh, by omega, by omega, by omega⟩
      · exact ⟨m + 4, hh, by omega, by omega, by omega⟩

def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, m, x => run k (m + 1) (step x (m + 1))

lemma run_correct (k m : ℕ) : b (m + k) = run k m (b m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [show m + (k + 1) = (m + 1) + k by omega, ih, step_seq m]
    rfl

set_option maxRecDepth 10000 in
lemma run_base : run 303 0 4 = 101 := by decide +kernel

lemma base_good : Good 303 := by
  have e := run_correct 303 0
  change b 303 = run 303 0 4 at e
  rw [run_base] at e
  unfold Good
  rw [e]
  norm_num

def divs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let d := divs ps; d ++ d.map (fun u => p * u)

lemma all_divisors (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (u : ℕ) (hu : u ∣ ps.prod) : u ∈ divs ps := by
  induction ps generalizing u with
  | nil =>
    have e : u = 1 := Nat.dvd_one.mp hu
    simp [divs, e]
  | cons p ps ih =>
    have pprime := hp p (List.mem_cons_self)
    have ih' := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    simp only [List.prod_cons] at hu
    simp only [divs, List.mem_append, List.mem_map]
    by_cases h : p ∣ u
    · obtain ⟨v, rfl⟩ := h
      exact Or.inr ⟨v, ih' v (Nat.dvd_of_mul_dvd_mul_left pprime.pos hu), rfl⟩
    · have hcop := (Nat.Prime.coprime_iff_not_dvd pprime).2 h
      exact Or.inl (ih' u (hcop.symm.dvd_of_dvd_mul_left hu))

def test (k m u : ℕ) : Bool :=
  (u == m) || (6 % u == 0) || (Nat.gcd (run k m u) 9138037331548164 == 214)

lemma checked {k m : ℕ} (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (he : ps.prod = m)
    (ht : (divs ps).all (test k m) = true) (hg : Good m) (hk : m + k = 9138037331548163) :
    Nat.gcd (b 9138037331548163) 9138037331548164 = 214 := by
  obtain ⟨hd, hlt, hn⟩ := hg
  have hmem := all_divisors ps hp (b m) (he.symm ▸ hd)
  have ht' := List.all_eq_true.mp ht (b m) hmem
  simp only [test, Bool.or_eq_true, beq_iff_eq] at ht'
  rcases ht' with (heq | hmod) | hval
  · omega
  · exact (hn (Nat.dvd_of_mod_eq_zero hmod)).elim
  · rw [← hk, run_correct]; exact hval

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma chk0 : (divs [2, 2, 2, 3, 23, 541, 13267, 2306449]).all (test 107 9138037331548056) = true := by decide +kernel

set_option maxRecDepth 10000 in
lemma chk1 : (divs [5, 7, 7, 617, 6653, 9086239]).all (test 108 9138037331548055) = true := by decide +kernel

set_option maxRecDepth 10000 in
lemma chk2 : (divs [2, 59, 8403089, 9215777]).all (test 109 9138037331548054) = true := by decide +kernel

set_option maxRecDepth 10000 in
lemma chk3 : (divs [3, 3, 733, 4129, 335476081]).all (test 110 9138037331548053) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma trial : ∀ i < 136, ∀ j < 136, 136 * i + j < 2 ∨ 335476081 % (136 * i + j) ≠ 0 := by decide +kernel

lemma prime_large : Nat.Prime 335476081 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by norm_num, fun d hd hb hdiv => ?_⟩
  have hsq := (Nat.le_sqrt).mp hb
  have hlt : d < 136 * 136 := by
    by_contra! hc
    have := Nat.mul_le_mul hc hc
    omega
  have hc := trial (d / 136) (by omega) (d % 136) (by omega)
  rw [Nat.div_add_mod] at hc
  rcases hc with hc | hc
  · omega
  · exact hc (Nat.mod_eq_zero_of_dvd hdiv)

lemma primes_last : ∀ p ∈ [3, 3, 733, 4129, 335476081], Nat.Prime p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_large | norm_num

set_option maxRecDepth 10000 in
lemma gcd_witness : Nat.gcd (b 9138037331548163) 9138037331548164 = 214 := by
  obtain ⟨m, hg, hlo, hhi, _⟩ := nearby (by norm_num) base_good 9138037331548056 (by norm_num)
  have hm : m = 9138037331548056 ∨ m = 9138037331548055 ∨ m = 9138037331548054 ∨ m = 9138037331548053 := by omega
  rcases hm with hm | hm | hm | hm
  · rw [hm] at hg
    refine checked (m := 9138037331548056) (k := 107) [2, 2, 2, 3, 23, 541, 13267, 2306449] ?_ ?_ chk0 hg ?_
    all_goals norm_num
  · rw [hm] at hg
    refine checked (m := 9138037331548055) (k := 108) [5, 7, 7, 617, 6653, 9086239] ?_ ?_ chk1 hg ?_
    all_goals norm_num
  · rw [hm] at hg
    refine checked (m := 9138037331548054) (k := 109) [2, 59, 8403089, 9215777] ?_ ?_ chk2 hg ?_
    all_goals norm_num
  · rw [hm] at hg
    refine checked (m := 9138037331548053) (k := 110) [3, 3, 733, 4129, 335476081] primes_last ?_ chk3 hg ?_
    all_goals norm_num

lemma via_fun {n v : ℕ} (hg : ∀ w, w + 1 = n → Nat.gcd (b w) n = v) (hn : 0 < n) : a n = v := by
  unfold a
  exact hg (n - 1) (by omega)

lemma predecessor (w : ℕ) (hw : w + 1 = 9138037331548164) : Nat.gcd (b w) 9138037331548164 = 214 := by
  have e : w = 9138037331548163 := by omega
  subst w
  exact gcd_witness

set_option maxRecDepth 10000 in
lemma witness : a 9138037331548164 = 214 :=
  via_fun (n := 9138037331548164) (v := 214) predecessor (by norm_num)

lemma bound : 1 + Real.log (9138037331548164 : ℝ) / Real.log (6 / 5 : ℝ) ≤ 214 := by
  have hp : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hl : Real.log (9138037331548164 : ℝ) ≤ Real.log ((6 / 5 : ℝ) ^ 213) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hl
  have hq : Real.log (9138037331548164 : ℝ) / Real.log (6 / 5 : ℝ) ≤ 213 :=
    (div_le_iff₀ hp).2 (by simpa using hl)
  linarith

end A392200Check

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392200.main) := by
  intro h
  have hw := h 9138037331548164 (by norm_num)
  rw [A392200Check.witness] at hw
  exact (not_lt_of_ge A392200Check.bound) (by simpa only [Nat.cast_ofNat] using hw)
