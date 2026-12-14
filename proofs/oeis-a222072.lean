import OMAStatements.S_oeis_a222072
import Mathlib

-- Problem: oeis-a222072
-- Upstream: https://oeis.org/A222072
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_oeis_a222072
open OMA.S_oeis_a222072

theorem odd_sum (k : ℕ) (z : ℝ)
    (hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) z) :
    HasSum (fun n : ℕ => oddPower k n) (z - z / 2 ^ k) := by
  have he : HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ k) (z / 2 ^ k) := by
    have hfun : (fun n : ℕ => (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ k) =
        fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k / 2 ^ k := by
      funext n
      push_cast
      rw [mul_pow]
      ring
    rw [hfun]
    exact hz.div_const (2 ^ k)
  have hos : Summable (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ k) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_nat_add_iff 1).2 hz.summable)
    have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
    exact one_div_le_one_div_of_le (pow_pos h0 k) (pow_le_pow_left₀ h0.le h1 k)
  obtain ⟨b, hb⟩ := hos
  have htot := HasSum.even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) he hb
  have hz' := htot.unique hz
  have : b = z - z / 2 ^ k := by linarith
  rw [← this]
  unfold oddPower
  exact hb

theorem s2 : HasSum (fun n : ℕ => oddPower 2 n) (Real.pi ^ 2 / 8) := by
  have h := odd_sum 2 _ hasSum_zeta_two
  rwa [show Real.pi ^ 2 / 6 - Real.pi ^ 2 / 6 / 2 ^ 2 = Real.pi ^ 2 / 8 by ring] at h

theorem s4 : HasSum (fun n : ℕ => oddPower 4 n) (Real.pi ^ 4 / 96) := by
  have h := odd_sum 4 _ hasSum_zeta_four
  rwa [show Real.pi ^ 4 / 90 - Real.pi ^ 4 / 90 / 2 ^ 4 = Real.pi ^ 4 / 96 by ring] at h

theorem nonneg (p n : ℕ) : 0 ≤ oddPower p n := by
  unfold oddPower; positivity

end OMA.Aux_oeis_a222072

open OMA.S_oeis_a222072 OMA.Aux_oeis_a222072 in
theorem OMA.solution : type_of% @OMA.S_oeis_a222072.main := by
  set a : ℕ → ℝ := fun n => oddPower 2 n with ha
  have hF : HasSum (fun p : ℕ × ℕ => a p.1 * a p.2) ((Real.pi ^ 2 / 8) * (Real.pi ^ 2 / 8)) := by
    refine s2.mul s2 ?_
    refine summable_mul_of_summable_norm (f := a) (g := a) ?_ ?_ <;>
      exact s2.summable.congr fun n => (Real.norm_of_nonneg (nonneg 2 n)).symm
  set L : ℕ × ℕ → ℝ := fun p => if p.1 < p.2 then a p.1 * a p.2 else 0 with hL
  set U : ℕ × ℕ → ℝ := fun p => if p.2 < p.1 then a p.1 * a p.2 else 0 with hU
  set D : ℕ × ℕ → ℝ := fun p => if p.1 = p.2 then a p.1 * a p.2 else 0 with hD
  have hFn : ∀ p : ℕ × ℕ, 0 ≤ a p.1 * a p.2 := fun p => mul_nonneg (nonneg 2 _) (nonneg 2 _)
  have hLs : Summable L := Summable.of_nonneg_of_le
    (fun p => by simp only [hL]; split_ifs <;> simp [hFn p])
    (fun p => by simp only [hL]; split_ifs <;> simp [hFn p]) hF.summable
  have hUs : Summable U := Summable.of_nonneg_of_le
    (fun p => by simp only [hU]; split_ifs <;> simp [hFn p])
    (fun p => by simp only [hU]; split_ifs <;> simp [hFn p]) hF.summable
  have hUL : HasSum U (∑' p, L p) := by
    have h1 : U = L ∘ Equiv.prodComm ℕ ℕ := by
      funext p
      simp only [hU, hL, Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      split_ifs <;> ring
    rw [h1, Equiv.hasSum_iff]
    exact hLs.hasSum
  have hDs : HasSum D (Real.pi ^ 4 / 96) := by
    have hinj : Function.Injective (fun i : ℕ => (i, i)) := fun i j h => by
      simpa using congrArg Prod.fst h
    rw [← hinj.hasSum_iff]
    · have hfun : (D ∘ fun i : ℕ => (i, i)) = fun n => oddPower 4 n := by
        funext i
        simp only [hD, Function.comp, if_true, ha, oddPower]
        ring
      rw [hfun]
      exact s4
    · intro p hp
      simp only [hD]
      rw [if_neg]
      intro h
      exact hp ⟨p.1, by ext <;> simp [h]⟩
  have hsplit : (fun p : ℕ × ℕ => a p.1 * a p.2) = fun p => L p + U p + D p := by
    funext p
    simp only [hL, hU, hD]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have htot : HasSum (fun p : ℕ × ℕ => a p.1 * a p.2) (∑' p, L p + ∑' p, L p + Real.pi ^ 4 / 96) := by
    rw [hsplit]
    exact (hLs.hasSum.add hUL).add hDs
  have hval : ∑' p, L p = Real.pi ^ 4 / 384 := by
    have := hF.unique htot
    linarith
  have hrow : ∀ i : ℕ, HasSum (fun j : ℕ => oddPower 2 i * oddPower 2 (i + j + 1))
      (∑' k, L (i, k)) := by
    intro i
    have h1 := (hLs.prod_factor i).hasSum
    rw [← hasSum_nat_add_iff' (i + 1)] at h1
    have h2 : ∑ k ∈ Finset.range (i + 1), L (i, k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [hL]
      rw [if_neg]
      simp only [Finset.mem_range] at hk
      omega
    rw [h2, sub_zero] at h1
    have h3 : (fun j : ℕ => oddPower 2 i * oddPower 2 (i + j + 1)) =
        fun n : ℕ => L (i, n + (i + 1)) := by
      funext j
      simp only [hL, ha]
      rw [if_pos (by omega), show j + (i + 1) = i + j + 1 by omega]
    rw [h3]
    exact h1
  refine ⟨fun i => (hrow i).summable, ?_⟩
  have hfib := HasSum.prod_fiberwise hLs.hasSum fun i => (hLs.prod_factor i).hasSum
  rw [hval] at hfib
  have h4 : (fun i : ℕ => ∑' j : ℕ, oddPower 2 i * oddPower 2 (i + j + 1)) =
      fun i : ℕ => ∑' k, L (i, k) := funext fun i => (hrow i).tsum_eq
  rw [h4]
  exact hfib
