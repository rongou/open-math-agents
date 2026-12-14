import OMAStatements.S_mo_251647

open Nat Set Int
/- References:
Vesselin Dimitrov, Metric extensions of Littlewood's conjecture, 2016, https://mathoverflow.net/questions/251647
J. W. S. Cassels and H. P. F. Swinnerton-Dyer, On the product of three homogeneous linear forms and indefinite ternary quadratic forms, 1955, https://doi.org/10.1098/rsta.1955.0010
-/

namespace MO251647

def cn {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 3 - 3 * a * b ^ 2 - b ^ 3 + 6 * a ^ 2 * c + 3 * a * b * c +
    9 * a * c ^ 2 + 3 * b * c ^ 2 + c ^ 3

lemma cnm (a b c : ZMod 2) (h : cn a b c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hcases (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases a with rfl | rfl <;>
    rcases hcases b with rfl | rfl <;>
    rcases hcases c with rfl | rfl <;>
    revert h <;> decide

lemma cnz (a b c : ℤ) (h : cn a b c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  generalize hk : a.natAbs + b.natAbs + c.natAbs = k
  induction k using Nat.strong_induction_on generalizing a b c with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst k
      have ha : a.natAbs = 0 := by omega
      have hb : b.natAbs = 0 := by omega
      have hc : c.natAbs = 0 := by omega
      simpa using And.intro ha (And.intro hb hc)
    have hz : cn (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) = 0 := by
      have hm := congrArg (fun z : ℤ => (z : ZMod 2)) h
      simpa [cn] using hm
    obtain ⟨ha, hb, hc⟩ := cnm _ _ _ hz
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hc
    have hhalf : cn a' b' c' = 0 := by
      have he : cn (2 * a') (2 * b') (2 * c') = 8 * cn a' b' c' := by
        unfold cn
        ring
      change cn (2 * a') (2 * b') (2 * c') = 0 at h
      rw [he] at h
      omega
    simp only [natAbs_mul] at hk
    change 2 * a'.natAbs + 2 * b'.natAbs + 2 * c'.natAbs = k at hk
    obtain ⟨ha', hb', hc'⟩ := ih _ (by omega) a' b' c' hhalf rfl
    simp [ha', hb', hc']

def Q (t a b c : ℝ) : ℝ := a + b * t + c * t ^ 2

lemma cne (t : ℝ) (ht : t ^ 3 = 3 * t - 1) (a b c : ℝ) :
    Q t a b c * Q (t ^ 2 - 2) a b c *
      Q (2 - t - t ^ 2) a b c = cn a b c := by
  have ht4 : t ^ 4 = 3 * t ^ 2 - t := by linear_combination t * ht
  have ht5 : t ^ 5 = 9 * t - 3 - t ^ 2 := by linear_combination t ^ 2 * ht + 3 * ht
  have ht6 : t ^ 6 = 9 * t ^ 2 - 6 * t + 1 := by
    linear_combination (t ^ 3 + 3 * t - 1) * ht
  have hu : (t ^ 2 - 2) ^ 2 = 4 - t - t ^ 2 := by linear_combination ht4
  have hv : (2 - t - t ^ 2) ^ 2 = 2 + t := by linear_combination ht4 + 2 * ht
  unfold Q cn
  rw [hu, hv]
  ring_nf
  simp only [ht, ht4, ht5, ht6]
  ring


lemma fe (z : ℝ) : |(⌊z⌋ : ℝ) - z| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [floor_le z, Int.lt_floor_add_one z]

lemma asb (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

lemma cubic_root : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t ^ 3 = 3 * t - 1 := by
  let f (t : ℝ) := t ^ 3 - 3 * t + 1
  have hcont : Continuous f := by unfold f; fun_prop
  have hz : (0 : ℝ) ∈ Icc (f 1) (f 0) := by norm_num [f]
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hz
  refine ⟨t, ht0, ht1, ?_⟩
  dsimp [f] at ht
  linarith

end MO251647

open MO251647

theorem OMA.solution : type_of% @OMA.S_mo_251647.main := by
  obtain ⟨t, ht0, ht1, ht⟩ := cubic_root
  let u := t ^ 2 - 2
  let v := 2 - t - t ^ 2
  have ht_abs : |t| ≤ 2 := by rw [abs_of_nonneg ht0]; linarith
  have hu_abs : |u| ≤ 2 := by
    dsimp [u]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hv_abs : |v| ≤ 2 := by
    dsimp [v]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  let a (n : ℕ) : ℤ := ⌊(n : ℝ) * t * u⌋
  let b (n : ℕ) : ℤ := ⌊-(n : ℝ) * (t + u)⌋
  let p (r : ℝ) (n : ℕ) : ℝ := Q r (a n) (b n) n
  let e (r : ℝ) (n : ℕ) : ℝ :=
    ((a n : ℝ) - (n : ℝ) * t * u) + ((b n : ℝ) - (-(n : ℝ) * (t + u))) * r
  have hp (r : ℝ) (n : ℕ) : p r n = (n : ℝ) * (r - t) * (r - u) + e r n := by
    dsimp [p, e, Q]
    ring
  have he (r : ℝ) (hr : |r| ≤ 2) (n : ℕ) : |e r n| ≤ 3 := by
    dsimp [e]
    calc
      _ ≤ |(a n : ℝ) - (n : ℝ) * t * u| +
          |(b n : ℝ) - (-(n : ℝ) * (t + u))| * |r| := by
        simpa only [abs_mul] using
          abs_add_le ((a n : ℝ) - (n : ℝ) * t * u)
            (((b n : ℝ) - (-(n : ℝ) * (t + u))) * r)
      _ ≤ 1 + 1 * 2 := by
        have ha := fe ((n : ℝ) * t * u)
        have hb := fe (-(n : ℝ) * (t + u))
        change |(a n : ℝ) - (n : ℝ) * t * u| ≤ 1 at ha
        change |(b n : ℝ) - (-(n : ℝ) * (t + u))| ≤ 1 at hb
        gcongr
      _ = 3 := by norm_num
  have hpt (n : ℕ) : p t n = e t n := by rw [hp]; simp
  have hpu (n : ℕ) : p u n = e u n := by rw [hp]; simp
  refine ⟨15, fun n => 5 * p t n, fun n => 5 * p u n, by norm_num, ?_, ?_⟩
  · intro n
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), hpt, hpu]
    constructor <;> linarith [he t ht_abs n, he u hu_abs n]
  intro n m hnm
  have hnm_int : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hnm
  have hd : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    have hi : (1 : ℤ) ≤ |(n : ℤ) - (m : ℤ)| := by
      have hne := sub_ne_zero.mpr hnm_int
      have hpos := abs_pos.mpr hne
      omega
    exact_mod_cast hi
  have hnorm :
      1 ≤ |p t n - p t m| * |p u n - p u m| * |p v n - p v m| := by
    let A := a n - a m
    let B := b n - b m
    let C := (n : ℤ) - (m : ℤ)
    have hdif (r : ℝ) : p r n - p r m = Q r (A : ℝ) (B : ℝ) (C : ℝ) := by
      dsimp [p, Q, A, B, C]
      push_cast
      ring
    rw [hdif t, hdif u, hdif v, ← abs_mul, ← abs_mul]
    change 1 ≤ |Q t (A : ℝ) (B : ℝ) (C : ℝ) *
      Q (t ^ 2 - 2) (A : ℝ) (B : ℝ) (C : ℝ) *
      Q (2 - t - t ^ 2) (A : ℝ) (B : ℝ) (C : ℝ)|
    rw [cne t ht]
    have hcast : ((cn A B C : ℤ) : ℝ) = cn (A : ℝ) (B : ℝ) (C : ℝ) := by
      simp [cn]
    rw [← hcast, ← cast_abs]
    have hne : cn A B C ≠ 0 := fun h =>
      sub_ne_zero.mpr hnm_int (cnz _ _ _ h).2.2
    have hpos : 0 < |cn A B C| := abs_pos.mpr hne
    have hi : 1 ≤ |cn A B C| := by omega
    exact_mod_cast hi
  have hz : |p v n - p v m| ≤ 22 * |(n : ℝ) - (m : ℝ)| := by
    have hvt : |v - t| ≤ 4 := (asb _ _).trans (by linarith)
    have hvu : |v - u| ≤ 4 := (asb _ _).trans (by linarith)
    have herr : |e v n - e v m| ≤ 6 :=
      (asb _ _).trans (by linarith [he v hv_abs n, he v hv_abs m])
    calc
      _ = |((n : ℝ) - (m : ℝ)) * (v - t) * (v - u) + (e v n - e v m)| := by
        congr 1
        rw [hp v n, hp v m]
        ring
      _ ≤ |((n : ℝ) - (m : ℝ)) * (v - t) * (v - u)| + |e v n - e v m| :=
        abs_add_le _ _
      _ ≤ (|(n : ℝ) - (m : ℝ)| * 4) * 4 + 6 := by
        rw [abs_mul, abs_mul]
        gcongr
      _ ≤ 22 * |(n : ℝ) - (m : ℝ)| := by linarith
  rw [div_le_iff₀ (by linarith : 0 < |(n : ℝ) - (m : ℝ)|)]
  calc
    1 ≤ |p t n - p t m| * |p u n - p u m| * |p v n - p v m| := hnorm
    _ ≤ |p t n - p t m| * |p u n - p u m| * (25 * |(n : ℝ) - (m : ℝ)|) := by
      gcongr
      exact hz.trans (by linarith)
    _ = |5 * p t n - 5 * p t m| * |5 * p u n - 5 * p u m| * |(n : ℝ) - (m : ℝ)| := by
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      ring
