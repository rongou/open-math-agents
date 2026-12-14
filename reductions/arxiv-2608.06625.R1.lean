import OMAStatements.S_arxiv_2608_06625
import Mathlib

-- Credit: @chaselario
-- Source: Hom and Park, Ribbon concordance and cabling,
-- https://arxiv.org/html/2608.06625v1, Conjecture 1.1, Theorems 1.3
-- and 1.9, and Appendix A (equation A.2 and Remark A.3).
namespace OMA.R_arxiv_2608_06625_R1

open OMA.S_arxiv_2608_06625

private lemma meridian_ne_zero {p : ℕ} {q : ℤ} (hp : 1 < p)
    (h : p.Coprime q.natAbs) : q ≠ 0 := by
  rintro rfl
  have : p = 1 := by simpa using h
  omega

-- The zero coefficient detects unit meridians. Otherwise both arguments
-- lie in the same open branch of the tangent, and the product is determined.
private lemma recover_magnitude (p a b : ℕ) (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (he : (if a = 1 then 0 else (Real.tan (Real.pi / ((p : ℝ) * a)))⁻¹) =
      (if b = 1 then 0 else (Real.tan (Real.pi / ((p : ℝ) * b)))⁻¹)) : a = b := by
  have angle (n : ℕ) (hn : 1 < n) :
      0 < Real.pi / ((p : ℝ) * n) ∧ Real.pi / ((p : ℝ) * n) < Real.pi / 2 := by
    have ht : 2 < (p : ℝ) * n := by
      exact_mod_cast (show 2 < p * n by nlinarith)
    exact ⟨div_pos Real.pi_pos (by linarith),
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) ht⟩
  have pos (n : ℕ) (hn : 1 < n) : 0 < (Real.tan (Real.pi / ((p : ℝ) * n)))⁻¹ :=
    inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two (angle n hn).1 (angle n hn).2)
  by_cases h : a = 1
  · rw [if_pos h] at he
    by_cases h' : b = 1
    · exact h.trans h'.symm
    rw [if_neg h'] at he
    exact ((pos b (by omega)).ne he).elim
  rw [if_neg h] at he
  by_cases h' : b = 1
  · rw [if_pos h'] at he
    exact ((pos a (by omega)).ne' he).elim
  rw [if_neg h'] at he
  have htan := congrArg (fun z : ℝ => z⁻¹) he
  simp only [inv_inv] at htan
  obtain ⟨ha₀, ha₁⟩ := angle a (by omega)
  obtain ⟨hb₀, hb₁⟩ := angle b (by omega)
  have harg := Real.strictMonoOn_tan.injOn
    ⟨(neg_lt_zero.mpr (by positivity : 0 < Real.pi / 2)).trans ha₀, ha₁⟩
    ⟨(neg_lt_zero.mpr (by positivity : 0 < Real.pi / 2)).trans hb₀, hb₁⟩ htan
  have hprod := (div_eq_div_iff (by positivity) (by positivity)).mp harg
  have hn := mul_left_cancel₀ Real.pi_pos.ne' hprod
  have hab := mul_left_cancel₀ (by positivity : (p : ℝ) ≠ 0) hn
  exact_mod_cast hab.symm

/-- Cable detection without prescribing either winding parameter.
Theorem 1.3 gives evidence for this step with a restriction on the companion. -/
def H1 : Prop :=
  ∀ (p : ℕ) (q : ℤ) (K C J : ℝ → E), 1 < p → IsCable p q K C →
    ¬ KnotIsotopic J unknot → RibbonConcordant J C →
    ∃ (L : ℝ → E) (r : ℕ) (s : ℤ), 1 < r ∧ IsCable r s L J

/-- The torus-knot case of Theorem 1.9. Here the two winding coordinates
can be exchanged, so one should not try to identify the original framing. -/
def H2 : Prop :=
  ∀ (p r : ℕ) (q s : ℤ) (K C L J : ℝ → E), 1 < p → 1 < r →
    IsCable p q K C → IsCable r s L J → KnotIsotopic L unknot →
    ¬ KnotIsotopic J unknot → RibbonConcordant J C → IsCable p q unknot J

/-- An absolute first Fourier coefficient of the signature, scaled by π.
The companion term disappears at frequency one (Appendix A). The torus
pattern is trivial for either unit meridian; the cotangent formula only
applies away from that exceptional case. -/
def H3 : Prop :=
  ∃ Φ : (ℝ → E) → ℝ,
    (∀ J C, RibbonConcordant J C → Φ J = Φ C) ∧
    ∀ (p : ℕ) (q : ℤ) (K C : ℝ → E), 1 < p → IsCable p q K C →
      Φ C = if q.natAbs = 1 then 0
        else (Real.tan (Real.pi / ((p : ℝ) * (q.natAbs : ℝ))))⁻¹

/-- The remaining rigidity question for genuine satellite presentations:
preservation of longitudinal winding with the sign of the meridian.
No constraint on the magnitude of the meridional winding is assumed. -/
def H4 : Prop :=
  ∀ (p r : ℕ) (q s : ℤ) (K C L J : ℝ → E), 1 < p → 1 < r →
    IsCable p q K C → IsCable r s L J → ¬ KnotIsotopic L unknot →
    ¬ KnotIsotopic J unknot → RibbonConcordant J C →
    (r : ℤ) * s.sign = (p : ℤ) * q.sign

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2608_06625.main := by
  intro detect torus coeff winding p q hp _ K C J hc _ hj hrc
  obtain ⟨L, r, s, hr, hsrc⟩ := detect p q K C J hp hc hj hrc
  by_cases hL : KnotIsotopic L unknot
  · exact ⟨unknot, torus p r q s K C L J hp hr hc hsrc hL hj hrc⟩
  have hs := meridian_ne_zero hr hsrc.2.1
  have hq := meridian_ne_zero hp hc.2.1
  have hw := winding p r q s K C L J hp hr hc hsrc hL hj hrc
  have hwabs := congrArg Int.natAbs hw
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_sign_of_ne_zero hs,
    Int.natAbs_sign_of_ne_zero hq, mul_one] at hwabs
  subst r
  have hsign := mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hw
  obtain ⟨Φ, hinv, hval⟩ := coeff
  have he := hinv J C hrc
  rw [hval p s L J hp hsrc, hval p q K C hp hc] at he
  have habs := recover_magnitude p s.natAbs q.natAbs hp
    (Int.natAbs_pos.mpr hs) (Int.natAbs_pos.mpr hq) he
  have hsq : s = q := by
    calc
      s = s.sign * (s.natAbs : ℤ) := (Int.sign_mul_natAbs s).symm
      _ = q.sign * (q.natAbs : ℤ) := by rw [hsign, habs]
      _ = q := Int.sign_mul_natAbs q
  subst s
  exact ⟨L, hsrc⟩

end OMA.R_arxiv_2608_06625_R1
