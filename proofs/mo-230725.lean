import OMAStatements.S_mo_230725
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A counterexample to simultaneous small residues

Source: https://mathoverflow.net/questions/230725

Count moduli in a dyadic square interval by associating each successful modulus
to a record of the base, two Euclidean quotients, and one bounded integer.
The record determines the modulus. There are fewer records than moduli once
the scale is large enough.
-/

namespace ResidueWindow

/-- A bounded record determines the modulus once one base has three small residues. -/
private theorem boundedRecord {m s a b : ℕ} (hm : 0 < m) (ha : m ^ 2 ≤ a)
    (hba : a < b ^ 2) (hmb : m ≤ b) (hb : b < s * m)
    (hd : b ^ 2 % a < s * m) (he : b ^ 3 % a < s * m) :
    ∃ u t : ℕ, ∃ z : ℤ, u < s ^ 2 ∧ t < s ^ 2 ∧ 0 < u ∧
      -((s ^ 3 : ℕ) : ℤ) ≤ z ∧ z ≤ (s ^ 3 : ℕ) ∧
      (u : ℤ) ^ 2 * a = (u : ℤ) * (b : ℤ) ^ 2 - (t : ℤ) * b - z := by
  let d := b ^ 2 % a
  let e := b ^ 3 % a
  let u := b ^ 2 / a
  let t := (b * d) / a
  let z : ℤ := (u : ℤ) * d - (t : ℤ) * b
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hmb
  have hrem : (b * d) % a = e := by
    simp only [d, e, Nat.mul_mod_mod, pow_succ' b 2]
  have hdiv₁ : b ^ 2 = u * a + d := by
    simpa [u, d, add_comm, mul_comm] using (Nat.mod_add_div (b ^ 2) a).symm
  have hdiv₂ : b * d = t * a + e := by
    simpa [t, hrem, add_comm, mul_comm] using (Nat.mod_add_div (b * d) a).symm
  have hu : u < s ^ 2 := by
    apply (Nat.div_lt_iff_lt_mul ha0).2
    calc
      b ^ 2 < (s * m) ^ 2 := pow_lt_pow_left₀ hb (by omega) (by decide)
      _ = s ^ 2 * m ^ 2 := by ring
      _ ≤ s ^ 2 * a := Nat.mul_le_mul_left _ ha
  have ht : t < s ^ 2 := by
    apply (Nat.div_lt_iff_lt_mul ha0).2
    calc
      b * d < (s * m) * (s * m) :=
        mul_lt_mul_of_pos_left (show d < s * m from hd) hb0 |>.trans_le
          (Nat.mul_le_mul_right _ hb.le)
      _ = s ^ 2 * m ^ 2 := by ring
      _ ≤ s ^ 2 * a := Nat.mul_le_mul_left _ ha
  have hu0 : 0 < u := by
    apply (Nat.le_div_iff_mul_le ha0).2
    simpa using hba.le
  have h₁ : (b : ℤ) ^ 2 = (u : ℤ) * a + d := by exact_mod_cast hdiv₁
  have h₂ : (b : ℤ) * d = (t : ℤ) * a + e := by exact_mod_cast hdiv₂
  have hdef : z = (u : ℤ) * d - (t : ℤ) * b := rfl
  have hz : (b : ℤ) * z = (u : ℤ) * e - (t : ℤ) * d := by
    linear_combination (u : ℤ) * h₂ - (t : ℤ) * h₁ + (b : ℤ) * hdef
  have hbound {q r : ℕ} (hq : q < s ^ 2) (hr : r < s * m) :
      (q : ℤ) * r ≤ (b : ℤ) * ((s ^ 3 : ℕ) : ℤ) := by
    exact_mod_cast (calc
      q * r ≤ s ^ 2 * (s * m) := Nat.mul_le_mul hq.le hr.le
      _ = m * s ^ 3 := by ring
      _ ≤ b * s ^ 3 := Nat.mul_le_mul_right _ hmb)
  have he' := hbound hu (show e < s * m from he)
  have hd' := hbound ht (show d < s * m from hd)
  have hb0' : 0 < (b : ℤ) := by exact_mod_cast hb0
  have htd : 0 ≤ (t : ℤ) * d := by positivity
  have hue : 0 ≤ (u : ℤ) * e := by positivity
  have hzhi : z ≤ ((s ^ 3 : ℕ) : ℤ) :=
    le_of_mul_le_mul_left (by linarith only [hz, he', htd]) hb0'
  have hzlo : -((s ^ 3 : ℕ) : ℤ) ≤ z :=
    le_of_mul_le_mul_left (by rw [mul_neg]; linarith only [hz, hd', hue]) hb0'
  refine ⟨u, t, z, hu, ht, hu0, hzlo, hzhi, ?_⟩
  linear_combination -(u : ℤ) * h₁ + hdef

/-- If every modulus in an interval has a record, their number is bounded by the record space. -/
private theorem card_le_of_records (L N B U Z : ℕ)
    (h : ∀ x : Fin N, ∃ b u t : ℕ, ∃ z : ℤ,
      b < B ∧ u < U ∧ t < U ∧ 0 < u ∧ -(Z : ℤ) ≤ z ∧ z ≤ (Z : ℤ) ∧
      (u : ℤ) ^ 2 * ((L : ℤ) + (x.val : ℤ)) =
        (u : ℤ) * (b : ℤ) ^ 2 - (t : ℤ) * (b : ℤ) - z) :
    N ≤ B * U * U * (2 * Z + 1) := by
  classical
  let Record := Fin B × Fin U × Fin U × Fin (2 * Z + 1)
  have hrecord : ∀ x : Fin N, ∃ r : Record,
      0 < r.2.1.val ∧
      (r.2.1.val : ℤ) ^ 2 * ((L : ℤ) + (x.val : ℤ)) =
        (r.2.1.val : ℤ) * (r.1.val : ℤ) ^ 2 -
          (r.2.2.1.val : ℤ) * (r.1.val : ℤ) - ((r.2.2.2.val : ℤ) - (Z : ℤ)) := by
    intro x
    obtain ⟨b, u, t, z, hb, hu, ht, hu0, hzlo, hzhi, heq⟩ := h x
    have hz0 : 0 ≤ z + (Z : ℤ) := by omega
    have hc : (((z + (Z : ℤ)).toNat : ℕ) : ℤ) = z + (Z : ℤ) :=
      Int.toNat_of_nonneg hz0
    have hzcode : (z + (Z : ℤ)).toNat < 2 * Z + 1 := by omega
    refine ⟨(⟨b, hb⟩, ⟨u, hu⟩, ⟨t, ht⟩, ⟨_, hzcode⟩), hu0, ?_⟩
    change (u : ℤ) ^ 2 * ((L : ℤ) + (x.val : ℤ)) =
      (u : ℤ) * (b : ℤ) ^ 2 - (t : ℤ) * (b : ℤ) - (((z + (Z : ℤ)).toNat : ℤ) - (Z : ℤ))
    simpa only [hc, add_sub_cancel_right] using heq
  choose f hf using hrecord
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hx := (hf x).2
    have hy := (hf y).2
    rw [← hxy] at hy
    have hu : (0 : ℤ) < ((f x).2.1.val : ℤ) := by exact_mod_cast (hf x).1
    have hpos := pow_ne_zero 2 (ne_of_gt hu)
    have hxy' := mul_left_cancel₀ hpos (hx.trans hy.symm)
    exact Fin.ext (by omega)
  simpa [Record, Nat.mul_assoc] using Fintype.card_le_of_injective f hfinj

/-- The real upper endpoint is at most six times the block parameter times its square-root scale. -/
private theorem windowBound {k a : ℕ} (hk : 1 ≤ k)
    (ha : (2 ^ k : ℕ) ^ 2 ≤ a) (ha' : a < 2 * (2 ^ k : ℕ) ^ 2) :
    (2 ^ k : ℕ) ≤ Real.sqrt (a : ℝ) ∧
      Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ ((6 * k * (2 ^ k : ℕ) : ℕ) : ℝ) := by
  let m : ℝ := (2 : ℝ) ^ k
  have hm : 0 < m := by dsimp [m]; positivity
  have haR : m ^ 2 ≤ (a : ℝ) := by dsimp only [m]; exact_mod_cast ha
  have haR' : (a : ℝ) < 2 * m ^ 2 := by dsimp only [m]; exact_mod_cast ha'
  have ha0 : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) haR
  have hlow : m ≤ Real.sqrt (a : ℝ) := by
    simpa only [Real.sqrt_sq hm.le] using Real.sqrt_le_sqrt haR
  have hhigh : Real.sqrt (a : ℝ) ≤ 2 * m :=
    ((Real.sqrt_lt ha0.le (by positivity)).2 (by nlinarith [sq_nonneg m])).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hlog : Real.log (a : ℝ) ≤ 3 * (k : ℝ) := calc
    _ ≤ Real.log (2 * m ^ 2) := (Real.log_le_log_iff ha0 (by positivity)).2 haR'.le
    _ = (2 * (k : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      dsimp [m]
      rw [Real.log_pow]
      ring
    _ ≤ 2 * (k : ℝ) + 1 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2
        (show 0 ≤ 2 * (k : ℝ) + 1 by positivity)
    _ ≤ 3 * (k : ℝ) := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  refine ⟨?_, ?_⟩
  · dsimp only [m] at hlow
    exact_mod_cast hlow
  · calc
      _ ≤ (2 * m) * (3 * (k : ℝ)) :=
        (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hhigh (by positivity))
      _ = _ := by push_cast; dsimp [m]; ring

private theorem exists_large_scale (A : ℕ) :
    ∃ k : ℕ, A < k ∧ 10000000 * k ^ 8 < 2 ^ k := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1 : ℝ) < 2 by norm_num)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ 8 / (2 : ℝ) ^ k < 1 / 10000000 :=
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10000000 by norm_num))
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 hev
  let k := max j (A + 1)
  have hk := (div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)).1
    (hj k (le_max_left _ _))
  refine ⟨k, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), ?_⟩
  have hk' : (10000000 : ℝ) * (k : ℝ) ^ 8 < (2 : ℝ) ^ k := by linarith
  exact_mod_cast hk'

/-- There are arbitrarily large moduli for which even one base cannot have all three residues in the window. -/
theorem noEventuallySmallPowers :
    ¬ (∃ A : ℕ, ∀ a : ℕ, A < a → ∃ b : ℕ, b < a ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
        Real.sqrt (a : ℝ) < ((b ^ i % a : ℕ) : ℝ) ∧
        ((b ^ i % a : ℕ) : ℝ) < Real.sqrt (a : ℝ) * Real.log (a : ℝ)) := by
  rintro ⟨A, hA⟩
  obtain ⟨k, hkA, hlarge⟩ := exists_large_scale A
  have hk : 1 ≤ k := by omega
  let m := 2 ^ k
  have hm : 0 < m := by dsimp [m]; positivity
  let s := 6 * k
  have hAm : A < m ^ 2 := calc
    A < k := hkA
    _ ≤ m := (Nat.lt_two_pow_self (n := k)).le
    _ ≤ m ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left m hm
  have hcount : m ^ 2 ≤ (s * m) * s ^ 2 * s ^ 2 * (2 * s ^ 3 + 1) := by
    apply card_le_of_records (m ^ 2)
    intro x
    let a := m ^ 2 + x.val
    have ha : m ^ 2 ≤ a := Nat.le_add_right _ _
    have ha' : a < 2 * m ^ 2 := by dsimp [a]; have := x.isLt; omega
    obtain ⟨b, hba, hres⟩ := hA a (hAm.trans_le ha)
    have h1 := hres 1 (by decide) (by decide)
    rw [pow_one, Nat.mod_eq_of_lt hba] at h1
    have h2 := hres 2 (by decide) (by decide)
    have h3 := hres 3 (by decide) (by decide)
    obtain ⟨hlo, hhi⟩ := windowBound hk ha ha'
    have hmle : m ≤ b := by exact_mod_cast (hlo.trans h1.1.le)
    have hb : b < s * m := by exact_mod_cast (h1.2.trans_le hhi)
    have hd : b ^ 2 % a < s * m := by exact_mod_cast (h2.2.trans_le hhi)
    have he : b ^ 3 % a < s * m := by exact_mod_cast (h3.2.trans_le hhi)
    have hb2R : (a : ℝ) < (b : ℝ) ^ 2 :=
      (Real.sqrt_lt (by positivity) (by positivity)).1 h1.1
    have hb2 : a < b ^ 2 := by exact_mod_cast hb2R
    obtain ⟨u, t, z, hu, ht, hu0, hzlo, hzhi, hrecord⟩ := boundedRecord hm ha hb2 hmle hb hd he
    exact ⟨b, u, t, z, hb, hu, ht, hu0, hzlo, hzhi, by simpa only [a, Nat.cast_add] using hrecord⟩
  have hs : 0 < s := by dsimp [s]; omega
  have hs3 : 0 < s ^ 3 := pow_pos hs _
  have hfactor : 2 * s ^ 3 + 1 ≤ 3 * s ^ 3 := by omega
  have hupper : (s * m) * s ^ 2 * s ^ 2 * (2 * s ^ 3 + 1) < m ^ 2 := calc
    _ ≤ (s * m) * s ^ 2 * s ^ 2 * (3 * s ^ 3) := Nat.mul_le_mul_left _ hfactor
    _ = m * (5038848 * k ^ 8) := by dsimp [s]; ring
    _ ≤ m * (10000000 * k ^ 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    _ < m ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hlarge hm
  exact (not_lt_of_ge hcount) hupper

/-- The answer to the quantified MathOverflow question is negative. -/
theorem noEventuallyDistinctSmallPowers :
    ¬ (∀ n : ℕ, ∃ A : ℕ, ∀ a : ℕ, A < a → ∃ b c : ℕ,
      0 < b ∧ b < c ∧ c < a ∧ ∀ i ∈ Finset.Icc 1 n,
        (Real.sqrt (a : ℝ) < ((b ^ i % a : ℕ) : ℝ) ∧
          ((b ^ i % a : ℕ) : ℝ) < Real.sqrt (a : ℝ) * Real.log (a : ℝ)) ∧
        (Real.sqrt (a : ℝ) < ((c ^ i % a : ℕ) : ℝ) ∧
          ((c ^ i % a : ℕ) : ℝ) < Real.sqrt (a : ℝ) * Real.log (a : ℝ))) := by
  intro h
  apply noEventuallySmallPowers
  obtain ⟨A, hA⟩ := h 3
  refine ⟨A, ?_⟩
  intro a ha
  obtain ⟨b, c, _, hbc, hca, hwindow⟩ := hA a ha
  refine ⟨b, hbc.trans hca, ?_⟩
  intro i hi₁ hi₃
  exact (hwindow i (Finset.mem_Icc.mpr ⟨hi₁, hi₃⟩)).1

end ResidueWindow

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230725.main) := by
  exact ResidueWindow.noEventuallyDistinctSmallPowers
