import OMAStatements.S_mo_429432
import Mathlib

namespace W220
open OMA.S_mo_429432

lemma ds_succ (a b : ℕ) (hb : b ≠ 0) : digitSum a b = a / b + digitSum b (a % b) := by
  rw [digitSum]; simp [hb]

lemma ds_zero (a : ℕ) : digitSum a 0 = 0 := by
  rw [digitSum]; simp

lemma lemA (a b : ℕ) (hb : 0 < b) : a ≤ digitSum a b * b := by
  rw [ds_succ a b hb.ne']
  have h1 := Nat.div_add_mod a b
  by_cases hr : a % b = 0
  · rw [hr] at h1; nlinarith
  · have hpos : 0 < a % b := Nat.pos_of_ne_zero hr
    have hlt : a % b < b := Nat.mod_lt _ hb
    have h2 : 1 ≤ digitSum b (a % b) := by
      rw [ds_succ b (a % b) hr]
      have : 1 ≤ b / (a % b) := (Nat.one_le_div_iff hpos).2 hlt.le
      omega
    have h3 := Nat.lt_div_mul_add (a := a) hb
    nlinarith

lemma lemB (b r : ℕ) (hr : 0 < r) (hrb : r < b) :
    b + digitSum b r * r ≤ digitSum b r * b := by
  rw [ds_succ b r hr.ne']
  have h1 := Nat.div_add_mod b r
  have hq : 1 ≤ b / r := (Nat.one_le_div_iff hr).2 hrb.le
  by_cases h2 : 2 ≤ b / r
  · have : 2 * r ≤ b := by
      have := (Nat.le_div_iff_mul_le hr).1 h2; linarith
    set t := b / r + digitSum r (b % r)
    have ht : 2 ≤ t := by simp only [t]; omega
    nlinarith
  · have hq1 : b / r = 1 := by omega
    rw [hq1] at h1 ⊢
    have hu : 0 < b % r := by omega
    have hA := lemA r (b % r) hu
    nlinarith

lemma lemC (a b M : ℕ) (ha : 0 < a) (hb : 0 < b) (hM : 3 ≤ M) (hx : (a : ℝ) / b < M) :
    (a : ℝ) / b + 1 / (digitSum a b : ℝ) < M := by
  have h1 := Nat.div_add_mod a b
  rw [ds_succ a b hb.ne']
  set q := a / b
  set r := a % b
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (a : ℝ) = b * q + r := by exact_mod_cast h1.symm
  have hqx : (q : ℝ) ≤ a / b := by
    rw [le_div_iff₀ hbR, haR]; have : (0:ℝ) ≤ r := by positivity
    nlinarith
  have hqM : q + 1 ≤ M := by
    have : (q : ℝ) < M := lt_of_le_of_lt hqx hx
    exact_mod_cast this
  have hMR : ((q : ℝ) + 1) ≤ M := by exact_mod_cast hqM
  by_cases hr : r = 0
  · rw [hr, ds_zero, add_zero]
    have hab : (a : ℝ) / b = q := by rw [haR, hr]; field_simp; simp
    rw [hab]
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h, hr] at h1; omega
      · exact h
    rcases Nat.eq_or_lt_of_le hq1 with h | h
    · rw [← h]; have : (3 : ℝ) ≤ M := by exact_mod_cast hM
      norm_num; linarith
    · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h
      have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      push_cast; linarith
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hrb : r < b := Nat.mod_lt _ hb
    have hB := lemB b r hrpos hrb
    set t := digitSum b r
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at hB; omega
      · exact h
    have hBR : (b : ℝ) + t * r ≤ t * b := by exact_mod_cast hB
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hrR : (r : ℝ) < b := by exact_mod_cast hrb
    have hab : (a : ℝ) / b = q + r / b := by rw [haR]; field_simp
    rw [hab]
    push_cast
    have hqt : (0 : ℝ) < q + t := by positivity
    -- r/b + 1/t ≤ 1
    have key : (r : ℝ) / b + 1 / t ≤ 1 := by
      rw [div_add_div _ _ hbR.ne' (by linarith), div_le_one (by positivity)]
      linarith
    rcases Nat.eq_zero_or_pos q with h | h
    · have : (q : ℝ) = 0 := by exact_mod_cast h
      simp only [this, zero_add]
      have : (3 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    · have hqR : (1 : ℝ) ≤ q := by exact_mod_cast h
      have : 1 / ((q : ℝ) + t) < 1 / t := by
        apply one_div_lt_one_div_of_lt (by linarith); linarith
      linarith

theorem part1 : ∀ x : ℕ → ℝ, IsOrbit x → ∃ l : ℝ, Filter.Tendsto x Filter.atTop (nhds l) := by
  intro x hx
  choose a b ha hb hxn hstep using hx
  obtain ⟨M, hM⟩ := exists_nat_gt (max (x 0) 3)
  have hM3 : 3 ≤ M := by
    have : (3 : ℝ) < M := lt_of_le_of_lt (le_max_right _ _) hM
    exact_mod_cast this.le
  have hbound : ∀ n, x n < M := by
    intro n
    induction n with
    | zero => exact lt_of_le_of_lt (le_max_left _ _) hM
    | succ n ih =>
      rw [hstep n, hxn n]
      rw [hxn n] at ih
      exact lemC _ _ _ (ha n) (hb n) hM3 ih
  have hmono : Monotone x := by
    apply monotone_nat_of_le_succ
    intro n; rw [hstep n]
    have : (0 : ℝ) ≤ 1 / (digitSum (a n) (b n) : ℝ) := by positivity
    linarith
  exact ⟨_, tendsto_atTop_ciSup hmono ⟨M, by rintro _ ⟨n, rfl⟩; exact (hbound n).le⟩⟩

lemma ds_one (n : ℕ) : digitSum n 1 = n := by
  rw [ds_succ n 1 one_ne_zero, Nat.mod_one, ds_zero]; simp

lemma ds_pred (q : ℕ) (hq : 2 ≤ q) : digitSum q (q - 1) = q := by
  rw [ds_succ q (q - 1) (by omega)]
  rcases Nat.eq_or_lt_of_le hq with h | h
  · subst h; simp [ds_zero]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have hp : p + 1 - 1 = p := by omega
    rw [hp]
    have hd : (p + 1) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hm : (p + 1) % p = 1 := by
      have := Nat.div_add_mod (p + 1) p
      rw [hd] at this; omega
    rw [hd, hm, ds_one]; omega

lemma ds_main (k q : ℕ) (hk : 1 ≤ k) (hq : 2 ≤ q) : digitSum (k * q - 1) q = k - 1 + q := by
  have he : k * q - 1 = (k - 1) * q + (q - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [add_mul, one_mul]; omega
  rw [ds_succ _ q (by omega), he]
  have hd : ((k - 1) * q + (q - 1)) / q = k - 1 := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hm : ((k - 1) * q + (q - 1)) % q = q - 1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hd, hm, ds_pred q hq]

def mm : ℕ → ℕ
  | 0 => 2
  | n + 1 => mm n * (mm n + 1)

lemma mm_ge (n : ℕ) : n + 2 ≤ mm n := by
  induction n with
  | zero => simp [mm]
  | succ n ih => simp only [mm]; nlinarith

theorem part2 : ∀ k : ℕ, 2 ≤ k → ∃ x : ℕ → ℝ, IsOrbit x ∧
    Filter.Tendsto x Filter.atTop (nhds (k : ℝ)) := by
  intro k hk
  set c : ℕ := k - 1 with hc
  have hc1 : 1 ≤ c := by omega
  have hkc : k = c + 1 := by omega
  refine ⟨fun n => (k : ℝ) - 1 / ((c * mm n : ℕ) : ℝ), ?_, ?_⟩
  · intro n
    have hm := mm_ge n
    have hQ : 2 ≤ c * mm n := by nlinarith
    have h0 : 2 * 2 ≤ k * (c * mm n) := Nat.mul_le_mul hk hQ
    refine ⟨k * (c * mm n) - 1, c * mm n, by omega, by omega, ?_, ?_⟩
    · have h1 : 1 ≤ k * (c * mm n) := by nlinarith
      rw [Nat.cast_sub h1]
      have : ((c * mm n : ℕ) : ℝ) ≠ 0 := by
        have : (0 : ℝ) < ((c * mm n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c * mm n)
        exact this.ne'
      field_simp
      push_cast; ring
    · rw [ds_main k _ (by omega) hQ]
      simp only [mm]
      rw [← hc]
      have hcR : (0 : ℝ) < c := by exact_mod_cast hc1
      have hmR : (0 : ℝ) < mm n := by exact_mod_cast (by omega : 0 < mm n)
      push_cast
      field_simp
      ring
  · have hf : Filter.Tendsto (fun n => c * mm n) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono (f := fun n => n)
      · intro n; have := mm_ge n; nlinarith
      · exact Filter.tendsto_id
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf
    have h2 := (tendsto_const_nhds (x := (k : ℝ))).sub this
    simpa using h2

end W220

theorem OMA.solution : type_of% @OMA.S_mo_429432.main := ⟨W220.part1, W220.part2⟩
