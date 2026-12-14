-- Upstream: statements/mo-509627.lean (declaration OMA.S_mo_509627.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_509627
import Mathlib

open OMA.S_mo_509627

namespace SB509627

variable {K : Type} [Field K]

lemma cext {u v : CubicAlg K} (h0 : u.a0 = v.a0) (h1 : u.a1 = v.a1) (h2 : u.a2 = v.a2) :
    u = v := by
  cases u; cases v; simp only at h0 h1 h2; subst h0 h1 h2; rfl

lemma l_aa (a b c : CubicAlg K) : algAdd (algAdd a b) c = algAdd a (algAdd b c) := by
  apply cext <;> simp only [algAdd] <;> ring

lemma l_za (a : CubicAlg K) : algAdd (algScalar 0) a = a := by
  apply cext <;> simp only [algAdd, algScalar] <;> ring

lemma l_na (a : CubicAlg K) : algAdd ⟨-a.a0, -a.a1, -a.a2⟩ a = algScalar 0 := by
  apply cext <;> simp only [algAdd, algScalar] <;> ring

lemma l_ma (x y : K) (a b c : CubicAlg K) :
    algMul x y (algMul x y a b) c = algMul x y a (algMul x y b c) := by
  apply cext <;> simp only [algMul] <;> ring

lemma l_mc (x y : K) (a b : CubicAlg K) : algMul x y a b = algMul x y b a := by
  apply cext <;> simp only [algMul] <;> ring

lemma l_om (x y : K) (a : CubicAlg K) : algMul x y (algScalar 1) a = a := by
  apply cext <;> simp only [algMul, algScalar] <;> ring

lemma l_ld (x y : K) (a b c : CubicAlg K) :
    algMul x y a (algAdd b c) = algAdd (algMul x y a b) (algMul x y a c) := by
  apply cext <;> simp only [algMul, algAdd] <;> ring

def inst (x y : K) : CommRing (CubicAlg K) :=
  letI : Add (CubicAlg K) := ⟨algAdd⟩
  letI : Mul (CubicAlg K) := ⟨algMul x y⟩
  letI : Neg (CubicAlg K) := ⟨fun u => ⟨-u.a0, -u.a1, -u.a2⟩⟩
  letI : Zero (CubicAlg K) := ⟨algScalar 0⟩
  letI : One (CubicAlg K) := ⟨algScalar 1⟩
  CommRing.ofMinimalAxioms l_aa l_za l_na (l_ma x y) (l_mc x y) (l_om x y) (l_ld x y)

lemma four_ne (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

lemma sig_mul (x y : K) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u v : CubicAlg K) :
    algSigma x y (algMul x y u v) = algMul x y (algSigma x y u) (algSigma x y v) := by
  have h4 := four_ne h2
  apply cext <;> simp only [algSigma, algMul, normForm] <;> field_simp <;> ring

lemma sig_add (x y : K) (u v : CubicAlg K) :
    algSigma x y (algAdd u v) = algAdd (algSigma x y u) (algSigma x y v) := by
  apply cext <;> simp only [algSigma, algAdd] <;> ring

lemma sig3 (x y : K) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y (algSigma x y (algSigma x y u)) = u := by
  have h4 := four_ne h2
  apply cext <;> simp only [algSigma, normForm] <;> field_simp <;> ring

lemma sig_scalar (x y : K) (c : K) : algSigma x y (algScalar c) = algScalar c := by
  apply cext <;> simp only [algSigma, algScalar] <;> ring

lemma fixed (x y : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y u = u ↔ ∃ c : K, u = algScalar c := by
  constructor
  · intro h
    have e1 := congrArg CubicAlg.a1 h
    have e2 := congrArg CubicAlg.a2 h
    simp only [algSigma, normForm] at e1 e2
    have h4 := four_ne h2
    have g1 : (-u.a1 * (x + y) / (2 * y) - u.a2 * (x ^ 2 + 3 * y ^ 2) / (4 * y)) * (4 * y) =
        -2 * u.a1 * (x + y) - u.a2 * (x ^ 2 + 3 * y ^ 2) := by field_simp; try ring
    have g2 : (u.a1 / y + u.a2 * (x - y) / (2 * y)) * (2 * y) = 2 * u.a1 + u.a2 * (x - y) := by
      field_simp; try ring
    rw [e1] at g1
    rw [e2] at g2
    have f1 : 2 * u.a1 * (x + 3 * y) + u.a2 * (x ^ 2 + 3 * y ^ 2) = 0 := by linear_combination g1
    have f2 : 2 * u.a1 + u.a2 * (x - 3 * y) = 0 := by linear_combination -g2
    have E : 12 * y ^ 2 * u.a2 = 0 := by linear_combination f1 - (x + 3 * y) * f2
    have h12 : (12 : K) ≠ 0 := by
      rw [show (12 : K) = 4 * 3 by norm_num]; exact mul_ne_zero h4 h3
    have ha2 : u.a2 = 0 := by
      rcases mul_eq_zero.mp E with h | h
      · exact absurd h (mul_ne_zero h12 (pow_ne_zero 2 hy))
      · exact h
    have ha1 : u.a1 = 0 := by
      have : 2 * u.a1 = 0 := by linear_combination f2 - (x - 3 * y) * ha2
      exact (mul_eq_zero.mp this).resolve_left h2
    exact ⟨u.a0, cext rfl ha1 ha2⟩
  · rintro ⟨c, rfl⟩
    exact sig_scalar x y c

end SB509627

open SB509627

theorem OMA.solution : type_of% @OMA.S_mo_509627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ x y
    simp only [cubicDisc, normForm]
    ring
  · intro K _ x y h2 hy
    have h4 := four_ne h2
    refine ⟨sig_mul x y h2 hy, sig3 x y h2 hy, sig_scalar x y, ?_, ?_⟩
    · apply cext <;> simp only [algTrace, algAdd, algSigma, algGen, algScalar, normForm] <;>
        field_simp <;> ring
    · apply cext <;> simp only [algNorm, algMul, algSigma, algGen, algScalar, normForm] <;>
        field_simp <;> ring
  · intro K _ x y h2 h3 hy
    refine ⟨fixed x y h2 h3 hy, ?_⟩
    intro u w hN
    letI := inst x y
    have hm : ∀ a b : CubicAlg K, algMul x y a b = a * b := fun _ _ => rfl
    have ha : ∀ a b : CubicAlg K, algAdd a b = a + b := fun _ _ => rfl
    have h1 : algScalar (1 : K) = (1 : CubicAlg K) := rfl
    simp only [ht90Resolvent, algNorm, sig_mul x y h2 hy, sig_add, sig3 x y h2 hy] at hN ⊢
    simp only [hm, ha, h1] at hN ⊢
    linear_combination (-(u * w)) * hN
  · intro K _ x y h2 h3 hy v vInv u w hv hu
    letI := inst x y
    have hm : ∀ a b : CubicAlg K, algMul x y a b = a * b := fun _ _ => rfl
    have ha : ∀ a b : CubicAlg K, algAdd a b = a + b := fun _ _ => rfl
    have h1 : algScalar (1 : K) = (1 : CubicAlg K) := rfl
    have hQ : algSigma x y v * algSigma x y vInv = 1 := by
      rw [← hm, ← sig_mul x y h2 hy, hv, sig_scalar]
      try exact h1
    have hR : algSigma x y (algSigma x y v) * algSigma x y (algSigma x y vInv) = 1 := by
      rw [← hm, ← sig_mul x y h2 hy, ← sig_mul x y h2 hy, hv, sig_scalar, sig_scalar]
      try exact h1
    obtain ⟨q, hq⟩ : ∃ q, algMul x y (algSigma x y vInv) w +
        algSigma x y (algMul x y (algSigma x y vInv) w) +
        algSigma x y (algSigma x y (algMul x y (algSigma x y vInv) w)) = algScalar q := by
      rw [← fixed x y h2 h3 hy]
      rw [← ha, ← ha, sig_add, sig_add, sig3 x y h2 hy]
      simp only [ha]
      ring
    have hc : ht90Resolvent x y u w = algMul x y (algScalar q) v := by
      rw [← hq]
      simp only [ht90Resolvent, hu, sig_mul x y h2 hy, sig_add, sig3 x y h2 hy]
      simp only [hm, ha]
      linear_combination (v * algSigma x y (algSigma x y vInv) * algSigma x y w
          + algSigma x y (algSigma x y w) * (v * vInv)) * hQ
        + algSigma x y (algSigma x y w) * (v * vInv) * (algSigma x y v * algSigma x y vInv) * hR
    refine ⟨q, hc, ?_⟩
    have hp : algScalar (q ^ 3) =
        algMul x y (algScalar q) (algMul x y (algScalar q) (algScalar q)) := by
      apply cext <;> simp only [algMul, algScalar] <;> ring
    rw [hc, hp]
    simp only [algNorm]
    simp only [sig_mul x y h2 hy, sig_scalar]
    simp only [hm]
    ring
  · intro R _ a b x y
    simp only [normForm]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro K _ a b x y h2 ha hb hx hy
    by_contra h
    push Not at h
    have : 2 * a * y = 0 := by linear_combination h.1 + h.2
    exact mul_ne_zero (mul_ne_zero h2 ha) hy this
