import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3
import Mathlib.Data.Nat.Dist

/-! A reduction of the square-member case using integer approximations to square roots. -/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1

/-- An integer near the square root of `d^2 * s` gives a separation estimate
for `s^3 * v^2` from every square. The identity behind the estimate is
`4*T^3 - r^2*(3*T-r^2)^2 = (T-r^2)^2*(4*T-r^2)`. -/
def H1 : Prop :=
  ∀ s v q d r : ℕ, 0 < v → 0 < d → r ^ 2 ≤ 2 * (d ^ 2 * s) →
    r ^ 2 ≠ d ^ 2 * s → 4 * v * (Nat.dist (d ^ 2 * s) (r ^ 2)) ^ 2 ≤ r →
    v ^ 2 * s ≤ 2 * d ^ 4 * Nat.dist (s ^ 3 * v ^ 2) (q ^ 2)

/-- The remaining simultaneous approximation problem. When two distinct
squarefree cubic coefficients place values within `h` of the same large
square, one coefficient must have a rational approximation of the indicated
quality to its square root, with denominator at most `h`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ q h s t v w : ℕ, 2 ≤ h → h ^ k < q ^ 2 →
    1 < s → 1 < t → Squarefree s → Squarefree t → s ≠ t → 0 < v → 0 < w →
    Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) ≤ h → Nat.dist (t ^ 3 * w ^ 2) (q ^ 2) ≤ h →
    ∃ S V d r : ℕ, ((S = s ∧ V = v) ∨ (S = t ∧ V = w)) ∧ 0 < d ∧ d ≤ h ∧
      r ^ 2 ≤ 2 * (d ^ 2 * S) ∧ r ^ 2 ≠ d ^ 2 * S ∧
      4 * V * (Nat.dist (d ^ 2 * S) (r ^ 2)) ^ 2 ≤ r

section Proof

private theorem bound_from_approximation (h1 : H1) {a q h s v d r : ℕ}
    (hbig : 2 ≤ h) (hstart : a ≤ s ^ 3 * v ^ 2) (hv : 0 < v)
    (hclose : Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) ≤ h) (hd : 0 < d) (hdh : d ≤ h)
    (hr : r ^ 2 ≤ 2 * (d ^ 2 * s)) (hne : r ^ 2 ≠ d ^ 2 * s)
    (hsmall : 4 * v * (Nat.dist (d ^ 2 * s) (r ^ 2)) ^ 2 ≤ r) : a ≤ h ^ 18 := by
  have hvs : v ^ 2 * s ≤ 2 * h ^ 4 * h :=
    (h1 s v q d r hv hd hr hne hsmall).trans (by gcongr)
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hv.ne')
  have hv6 : v ^ 2 ≤ (v ^ 2) ^ 3 := by
    simpa using (Nat.pow_le_pow_right hv2 (by decide : 1 ≤ 3))
  calc
    a ≤ s ^ 3 * v ^ 2 := hstart
    _ ≤ s ^ 3 * (v ^ 2) ^ 3 := Nat.mul_le_mul_left _ hv6
    _ = (v ^ 2 * s) ^ 3 := by ring
    _ ≤ (2 * h ^ 4 * h) ^ 3 := by gcongr
    _ ≤ (h * h ^ 4 * h) ^ 3 := by gcongr
    _ = h ^ 18 := by ring

private theorem three_values (h1 : H1) {k : ℕ}
    (h2 : ∀ q h s t v w : ℕ, 2 ≤ h → h ^ k < q ^ 2 →
      1 < s → 1 < t → Squarefree s → Squarefree t → s ≠ t → 0 < v → 0 < w →
      Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) ≤ h → Nat.dist (t ^ 3 * w ^ 2) (q ^ 2) ≤ h →
      ∃ S V d r : ℕ, ((S = s ∧ V = v) ∨ (S = t ∧ V = w)) ∧ 0 < d ∧ d ≤ h ∧
        r ^ 2 ≤ 2 * (d ^ 2 * S) ∧ r ^ 2 ≠ d ^ 2 * S ∧
        4 * V * (Nat.dist (d ^ 2 * S) (r ^ 2)) ^ 2 ≤ r)
    {a c q s t v w : ℕ} (ha : 2 ≤ a) (hspan : a + 2 ≤ c)
    (hqlo : a ≤ q ^ 2) (hqhi : q ^ 2 ≤ c)
    (hslo : a ≤ s ^ 3 * v ^ 2) (hshi : s ^ 3 * v ^ 2 ≤ c)
    (htlo : a ≤ t ^ 3 * w ^ 2) (hthi : t ^ 3 * w ^ 2 ≤ c)
    (hs : Squarefree s) (ht : Squarefree t) (hs1 : s ≠ 1) (ht1 : t ≠ 1) (hst : s ≠ t) :
    a ≤ (c - a) ^ (max 18 k) := by
  let h := c - a
  have hh : 2 ≤ h := by dsimp [h]; omega
  have hs' : 1 < s := by have := hs.ne_zero; omega
  have ht' : 1 < t := by have := ht.ne_zero; omega
  have hv : 0 < v := by by_contra! hz; simp [show v = 0 by omega] at hslo; omega
  have hw : 0 < w := by by_contra! hz; simp [show w = 0 by omega] at htlo; omega
  have d1 : Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) ≤ h := by dsimp [Nat.dist, h]; omega
  have d2 : Nat.dist (t ^ 3 * w ^ 2) (q ^ 2) ≤ h := by dsimp [Nat.dist, h]; omega
  change a ≤ h ^ (max 18 k)
  by_contra! bad
  have low : h ^ k < q ^ 2 :=
    (Nat.pow_le_pow_right (by omega : 0 < h) (le_max_right 18 k)).trans_lt (bad.trans_le hqlo)
  obtain ⟨S,V,d,r, pair, hd, hdh, hr, hne, hsmall⟩ :=
    h2 q h s t v w hh low hs' ht' hs ht hst hv hw d1 d2
  have habound : a ≤ h ^ 18 := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bound_from_approximation h1 hh hslo hv d1 hd hdh hr hne hsmall
    · exact bound_from_approximation h1 hh htlo hw d2 hd hdh hr hne hsmall
  exact (not_lt_of_ge (habound.trans (Nat.pow_le_pow_right (by omega) (le_max_left 18 k)))) bad

private theorem canonical_cube {n s x : ℕ} (h : x ^ 2 * s = n) (hd : s ∣ x) :
    ∃ v : ℕ, s ^ 3 * v ^ 2 = n := by
  obtain ⟨v,rfl⟩ := hd
  exact ⟨v, by rw [← h]; ring⟩

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R3.H1 := by
  rintro h1 ⟨k,h2⟩
  let K := max 18 k
  refine ⟨1 / ((K : ℝ) + 1), by positivity, 2, ?_⟩
  intro a b c s t u x y z ha hab hbc hwin hpa hpb hpc hs ht hu hst hsu htu hx hy hz hd he hf hsq
  obtain ⟨v,hv⟩ := canonical_cube hx hd
  obtain ⟨w,hw⟩ := canonical_cube hy he
  obtain ⟨l,hl⟩ := canonical_cube hz hf
  have hstart : a ≤ (c-a) ^ K := by
    rcases hsq with rfl | rfl | rfl
    · simp only [mul_one] at hx
      exact three_values h1 h2 ha (by omega) (q := x) (s := t) (t := u) (v := w) (w := l)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht hu hst.symm hsu.symm htu
    · simp only [mul_one] at hy
      exact three_values h1 h2 ha (by omega) (q := y) (s := s) (t := u) (v := v) (w := l)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs hu hst htu.symm hsu
    · simp only [mul_one] at hz
      exact three_values h1 h2 ha (by omega) (q := z) (s := s) (t := t) (v := v) (w := w)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs ht hsu htu hst
  have hdif : 1 < c-a := by omega
  have hstrict : a < (c-a) ^ (K+1) := hstart.trans_lt (Nat.pow_lt_pow_right hdif (Nat.lt_succ_self K))
  have hreal : (a : ℝ) < ((c : ℝ)-(a : ℝ)) ^ (K+1) := by
    rw [← Nat.cast_sub (show a ≤ c by omega)]
    exact_mod_cast hstrict
  have hgap : (0 : ℝ) ≤ (c : ℝ)-(a : ℝ) := by
    apply sub_nonneg.mpr
    exact_mod_cast (show a ≤ c by omega)
  calc
    (a : ℝ) ^ (1 / ((K : ℝ)+1)) < (((c : ℝ)-(a : ℝ)) ^ (K+1)) ^ (1 / ((K : ℝ)+1)) :=
      Real.rpow_lt_rpow (Nat.cast_nonneg _) hreal (by positivity)
    _ = (c : ℝ) - (a : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgap]
      push_cast
      field_simp
      exact Real.rpow_one _

end Proof

end OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1
