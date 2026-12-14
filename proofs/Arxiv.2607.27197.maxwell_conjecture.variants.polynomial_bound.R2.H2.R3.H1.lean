import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R3
import Mathlib

/-!
# A polynomial bound for equilibria in the same-sign double-cone regime

Credit: @RiverMint78. Target from reduction #177380.
The derivative identity comes from the credited Maxwell R1 lemmas below.

For a pair of sites where the field is evaluated, put r and s for
the distances to a source and e,f for the two corresponding unit rays.
The secant acts with opposite signs on e+f and e-f and with magnitudes
comparable to (r+s)/(r²s²). Reflecting in the hyperplane normal to a
fixed cone axis restores coercivity. Mixed weights let us discard all
sources small at both ends without assuming comparable distances.

We encode the rays by the ranks of a bounded number of projections,
using a compactness argument on pairs of directions in the sphere.
Thus the number of possible codes is polynomial in the number of charges.
-/

namespace OMA.MaxwellCone
open scoped RealInnerProductSpace
noncomputable section

open InnerProductSpace
open scoped Gradient

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R1.lean#L50-L95 (via LTS Wiki)
-- This differentiation argument in R1 credits brandonyee-cs.

private lemma charge_hasGradient (q : ℝ) (a x : (EuclideanSpace ℝ (Fin 3))) (hxa : x ≠ a) :
    HasGradientAt (fun y : (EuclideanSpace ℝ (Fin 3)) => q / dist y a) ((-q / ‖x-a‖^3) • (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hd : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
    convert! hs.sqrt (pow_ne_zero 2 hn) using 1
    · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      field_simp
      norm_num
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hi using 1
  ext v
  simp [div_eq_mul_inv, toDual_apply_apply, smul_smul]
  field_simp [hn]
  simp

private lemma potential_hasGradient {n : ℕ} (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) (hx : x ∉ Set.range a) :
    HasGradientAt (Arxiv.«2607.27197».potential q a) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) x := by
  have hn (j : Fin n) : x ≠ a j := fun h => hx ⟨j, h.symm⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hf : Arxiv.«2607.27197».potential q a = fun y => ∑ j, q j / dist y (a j) := rfl
  rw [hf]
  have := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (charge_hasGradient (q j) (a j) x (hn j)).hasFDerivAt)
  have key : (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) =
      ∑ i, (toDual ℝ (EuclideanSpace ℝ (Fin 3))) ((-q i / ‖x - a i‖ ^ 3) • (x - a i)) := by
    rw [← Finset.sum_neg_distrib, map_sum]
    simp only [neg_div, neg_smul]
  rw [key]
  exact this

private lemma mem_equilibria_iff {n : ℕ} (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) :
    x ∈ Arxiv.«2607.27197».equilibria q a ↔ x ∉ Set.range a ∧ (∑ j, (q j / ‖x - a j‖^3) • (x - a j)) = 0 := by
  constructor
  · rintro ⟨hx, hg⟩
    refine ⟨hx, ?_⟩
    have := (potential_hasGradient q a x hx).gradient
    rw [hg] at this
    exact neg_eq_zero.mp this.symm
  · rintro ⟨hx, hg⟩
    refine ⟨hx, ?_⟩
    rw [(potential_hasGradient q a x hx).gradient, hg, neg_zero]

lemma balance {n : ℕ} (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ Arxiv.«2607.27197».equilibria q a) :
    (∑ j, (q j / ‖x - a j‖^3) • (x - a j)) = 0 := ((mem_equilibria_iff q a x).mp hx).2

end
end OMA.MaxwellCone

namespace OMA.MaxwellCone
open scoped RealInnerProductSpace
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)

def reflectAlong (v h : V) : V := h - (2 * (inner ℝ (v) (h))) • v

lemma reflect_norm {v : V} (hv : ‖v‖ = 1) (h : V) : ‖reflectAlong v h‖ = ‖h‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [reflectAlong,norm_sub_sq_real,norm_smul,real_inner_smul_right,
    hv,Real.norm_eq_abs, mul_one,sq_abs,real_inner_comm v h]
  ring

lemma secant_scalar (A B p q t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 9/10 * A ≤ |p|) (hp' : |p| ≤ A)
    (hw : |q| ≤ 9/20 * B) (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    (A^2+B^2)/16 ≤ -A^2+t*B^2+2*p^2-2*t*q^2+2*(1-t)*p*q := by
  have p2 : (9/10 * A)^2 ≤ p^2 := by
    simpa using pow_le_pow_left₀ (by positivity) hp 2
  have q2 : q^2 ≤ (9/20 * B)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have c : -(9/20)*(A*B) ≤ p*q := by
    have hh : |p*q| ≤ A * (9/20 * B) := by
      rw [abs_mul]
      exact mul_le_mul hp' hw (abs_nonneg _) hA
    nlinarith [neg_le_abs (p*q)]
  have m : -(9/20)*(A*B) ≤ 2*(1-t)*p*q := by
    nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ 2*(1-t) by linarith),
      mul_nonneg (show 0 ≤ t-1/2 by linarith) (mul_nonneg hA hB)]
  have b : (B^2-2*(9/20 * B)^2)/2 ≤ t*B^2-2*t*q^2 := by
    nlinarith [mul_le_mul_of_nonneg_left q2 (show 0 ≤ t by linarith),
      mul_nonneg (show 0 ≤ t-1/2 by linarith) (sq_nonneg B)]
  nlinarith [sq_nonneg (A-B),sq_nonneg A,sq_nonneg B]

lemma secant_pos {v a b : V} (hv : ‖v‖ = 1) (hab : (inner ℝ (a) (b)) = 0)
    (ha : 9/10 * ‖a‖ ≤ |(inner ℝ (v) (a))|) (hb : |(inner ℝ (v) (b))| ≤ 9/20 * ‖b‖)
    {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    ‖a+b‖^2 / 16 ≤ (inner ℝ (reflectAlong v (a+b)) ( -a + t • b)) := by
  have ha' := abs_real_inner_le_norm v a
  rw [hv,one_mul] at ha'
  have h := secant_scalar _ _ _ _ t (norm_nonneg _) (norm_nonneg _) ha ha' hb ht ht'
  rw [norm_add_sq_real,hab]
  simp only [reflectAlong,inner_sub_left,inner_add_left,inner_add_right,inner_neg_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hab,
    show (inner ℝ (b) (a)) = 0 from (real_inner_comm _ _).trans hab]
  linarith

lemma secant_norm {a b : V} (hab : (inner ℝ (a) (b)) = 0)
    {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    ‖-a + t • b‖ ≤ ‖a + b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [norm_add_sq_real,norm_add_sq_real,norm_neg,norm_smul,inner_neg_left,
    real_inner_smul_right,hab,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith [mul_nonneg (show 0 ≤ 1-t^2 by nlinarith) (sq_nonneg ‖b‖)]

end
end OMA.MaxwellCone

namespace OMA.MaxwellCone
open scoped RealInnerProductSpace
noncomputable section

def unitRay (x : V) := ‖x‖⁻¹ • x

lemma unit_length {x : V} (hx : x ≠ 0) : ‖unitRay x‖ = 1 := by
  simp [unitRay,norm_smul, norm_ne_zero_iff.mpr hx]

lemma ray_at (x : V) (hx : x ≠ 0) : ‖x‖ • unitRay x = x := by
  rw [unitRay,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

lemma ray_test {v x : V} (hx : x ≠ 0) (hc : 15/16 * ‖x‖ ≤ |inner ℝ v x|) :
    15/16 ≤ |inner ℝ v (unitRay x)| := by
  rw [unitRay,real_inner_smul_right,abs_mul,abs_inv,abs_norm,inv_mul_eq_div]
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mpr hc

lemma ray_orth {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    inner ℝ (e+f) (e-f) = 0 := by
  rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_comm e f,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,he,hf]
  ring

lemma cone_mid {v w e f : V} (hv : ‖v‖ = 1) (_he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hvw : ‖v-w‖ ≤ 1/100) (hef : ‖e-f‖ ≤ 1/100)
    (hc : 15/16 ≤ |inner ℝ v e| ∨ 15/16 ≤ |inner ℝ w f|) :
    9/5 ≤ |inner ℝ v (e+f)| := by
  have h1 := abs_real_inner_le_norm v (e-f)
  rw [inner_sub_right,hv,one_mul] at h1
  have h2 := abs_real_inner_le_norm (v-w) f
  rw [inner_sub_left,hf,mul_one] at h2
  rw [inner_add_right]
  have t := abs_le.mp (h1.trans hef)
  have t' := abs_le.mp (h2.trans hvw)
  rcases hc with h|h <;> rcases le_abs.mp h with z|z
  · exact le_abs.mpr (.inl (by linarith))
  · exact le_abs.mpr (.inr (by linarith))
  · exact le_abs.mpr (.inl (by linarith))
  · exact le_abs.mpr (.inr (by linarith))

lemma cone_geometry {v g k : V} (hv : ‖v‖ = 1) (hg : ‖g‖ ≤ 2)
    (ho : inner ℝ g k = 0) (hc : 9/5 ≤ |inner ℝ v g|) :
    9/10 * ‖g‖ ≤ |inner ℝ v g| ∧ |inner ℝ v k| ≤ 9/20 * ‖k‖ := by
  refine ⟨by linarith, ?_⟩
  obtain ⟨c,hc'⟩ : ∃ c : ℝ, ‖v - c • g‖ ≤ 9/20 := by
    rcases le_abs.mp hc with h|h
    · refine ⟨1/2,?_⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),norm_sub_sq_real,
        hv,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      nlinarith [norm_nonneg g]
    · refine ⟨-(1/2),?_⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),norm_sub_sq_real,
        hv,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_neg,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      nlinarith [norm_nonneg g]
  have h := abs_real_inner_le_norm (v - c • g) k
  rw [inner_sub_left,real_inner_smul_left,ho,mul_zero,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))

lemma cone_scaled {v e f : V} (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hc : 9/5 ≤ |inner ℝ v (e+f)|) (u z t : ℝ) (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    let a := u • (e+f)
    let b := z • (e-f)
    ‖a+b‖^2/16 ≤ inner ℝ (reflectAlong v (a+b)) (-a + t • b) := by
  have g := cone_geometry hv ((norm_add_le e f).trans (by rw [he,hf]; norm_num))
    (ray_orth he hf) hc
  apply secant_pos hv _ _ _ ht ht'
  · rw [real_inner_smul_left,real_inner_smul_right,ray_orth he hf,mul_zero,mul_zero]
  · rw [norm_smul,Real.norm_eq_abs,real_inner_smul_right,abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left g.1 (abs_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs,real_inner_smul_right,abs_mul,
      mul_left_comm (9/20:ℝ)]
    exact mul_le_mul_of_nonneg_left g.2 (abs_nonneg _)

end
end OMA.MaxwellCone

namespace OMA.MaxwellCone
open scoped RealInnerProductSpace
noncomputable section

def blend (r s : ℝ) : ℝ := (r+s)/(r^2*s^2)

def bend (r s : ℝ) : ℝ := (r^2+s^2)/(r+s)^2

lemma bend_bounds {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    1/2 ≤ bend r s ∧ bend r s ≤ 1 := by
  have h : 0 < (r+s)^2 := by positivity
  unfold bend
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith [sq_nonneg (r-s)]

def rayPart (x y : V) := ((‖x‖-‖y‖)/2) • (unitRay x + unitRay y)
def tanPart (x y : V) := ((‖x‖+‖y‖)/2) • (unitRay x - unitRay y)

lemma delta_parts {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    rayPart x y + tanPart x y = x - y := by
  calc
    _ = ‖x‖ • unitRay x - ‖y‖ • unitRay y := by unfold rayPart tanPart; module
    _ = _ := by rw [ray_at x hx,ray_at y hy]

def fieldPt (q : ℝ) (x : V) := (q / ‖x‖^3) • x

/-- The exact secant has opposite signs along the sum and difference of
the unit rays, with principal magnitudes within a factor two. -/
lemma split_field (q : ℝ) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    fieldPt q x - fieldPt q y =
      (q * blend ‖x‖ ‖y‖) • (-rayPart x y + bend ‖x‖ ‖y‖ • tanPart x y) := by
  have hr := norm_pos_iff.mpr hx
  have hs := norm_pos_iff.mpr hy
  have h := add_pos hr hs
  have h1 :
      (q * blend ‖x‖ ‖y‖) * (-((‖x‖-‖y‖)/2) + bend ‖x‖ ‖y‖ * ((‖x‖+‖y‖)/2))
        = q / ‖x‖^2 := by
    unfold blend bend
    field_simp
    ring
  have h2 :
      (q * blend ‖x‖ ‖y‖) * (-((‖x‖-‖y‖)/2) - bend ‖x‖ ‖y‖ * ((‖x‖+‖y‖)/2))
        = -(q / ‖y‖^2) := by
    unfold blend bend
    field_simp
    ring
  have fx (a : V) (ha : a ≠ 0) : fieldPt q a = (q / ‖a‖^2) • unitRay a := by
    have ha' := norm_pos_iff.mpr ha
    rw [fieldPt,unitRay,smul_smul]
    congr 1
    field_simp
  rw [fx x hx,fx y hy,sub_eq_add_neg,← neg_smul,← h1,← h2]
  unfold rayPart tanPart
  module

lemma force_bound {x y v : V} (hv : ‖v‖ = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (q : ℝ) :
    |inner ℝ (reflectAlong v (x-y)) (fieldPt q x - fieldPt q y)| ≤
      |q| * blend ‖x‖ ‖y‖ * ‖x-y‖^2 := by
  have hb := bend_bounds (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have ho : inner ℝ (rayPart x y) (tanPart x y) = 0 := by
    rw [rayPart,tanPart,real_inner_smul_left,real_inner_smul_right,
      ray_orth (unit_length hx) (unit_length hy),mul_zero,mul_zero]
  have ht := secant_norm ho hb.1 hb.2
  rw [delta_parts hx hy] at ht
  have hp : 0 ≤ blend ‖x‖ ‖y‖ := by unfold blend; positivity
  rw [split_field q hx hy,real_inner_smul_right,abs_mul,abs_mul,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_real_inner_le_norm _ _).trans
  rw [reflect_norm hv,sq]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

lemma force_lower {x y v w : V} (hv : ‖v‖ = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hvw : ‖v-w‖ ≤ 1/100) (hxy : ‖unitRay x - unitRay y‖ ≤ 1/100)
    (hc : 15/16 * ‖x‖ ≤ |inner ℝ v x| ∨ 15/16 * ‖y‖ ≤ |inner ℝ w y|)
    (q : ℝ) (hq : 0 ≤ q) :
    |q| * blend ‖x‖ ‖y‖ * ‖x-y‖^2 / 16 ≤
      inner ℝ (reflectAlong v (x-y)) (fieldPt q x - fieldPt q y) := by
  have hb := bend_bounds (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have hm := cone_mid hv (unit_length hx) (unit_length hy) hvw hxy
    (hc.imp (ray_test hx) (ray_test hy))
  have L : ‖rayPart x y + tanPart x y‖^2 / 16 ≤
      inner ℝ (reflectAlong v (rayPart x y + tanPart x y))
        (-rayPart x y + bend ‖x‖ ‖y‖ • tanPart x y) :=
    cone_scaled hv (unit_length hx) (unit_length hy) hm _ _ _ hb.1 hb.2
  rw [delta_parts hx hy] at L
  rw [split_field q hx hy,real_inner_smul_right,abs_of_nonneg hq,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left L (by unfold blend; positivity)

end
end OMA.MaxwellCone

namespace OMA.MaxwellCone

lemma weak_blend {q p r s u v t : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (ha : q/r^3 ≤ t*(p/u^3)) (hb : q/s^3 ≤ t*(p/v^3)) :
    q*((r+s)/(r^2*s^2)) ≤ t*(p*((u+v)/(u^2*v^2))) := by
  have mix {a b c d : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (d0 : 0 < d)
      (h₁ : q/a^3 ≤ t*(p/c^3)) (h₂ : q/b^3 ≤ t*(p/d^3)) :
      q/(a^2*b) ≤ t*(p/(c^2*d)) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
    calc
      _ = (q/a^3)^2 * (q/b^3) := by field_simp
      _ ≤ (t*(p/c^3))^2 * (t*(p/d^3)) := by gcongr
      _ = _ := by field_simp
  calc
    _ = q/(r^2*s) + q/(s^2*r) := by field_simp; ring
    _ ≤ t*(p/(u^2*v)) + t*(p/(v^2*u)) :=
      add_le_add (mix hr hs hu hv ha hb) (mix hs hr hv hu hb ha)
    _ = _ := by field_simp; ring

end OMA.MaxwellCone

/- Pairwise exclusion of two equilibria with the same finite data. -/
namespace OMA.MaxwellCone
open scoped RealInnerProductSpace
noncomputable section

open Arxiv.«2607.27197»

lemma strict_sum {n : ℕ} (hn : 0 < n) (p : Fin n) (G : Fin n → ℝ) (D : ℝ)
    (hD : 0 < D) (hp : D/16 ≤ G p)
    (hl : ∀ i, -(((1/1024:ℝ)/n)*D) ≤ G i) :
    0 < ∑ i, G i := by
  let a := ((1/1024:ℝ)/n)*D
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : G p + a ≤ ∑ i, (G i + a) :=
    Finset.single_le_sum (f := fun i => G i+a)
      (fun i _ => neg_le_iff_add_nonneg.mp (hl i)) (Finset.mem_univ p)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have he : (n:ℝ) * a = D/1024 := by unfold a; field_simp
  have ha : 0 ≤ a := by unfold a; positivity
  linarith

def Located {n : ℕ} (q : Fin n → ℝ) (a : Fin n → V) (x : V)
    (p : Fin n) (v : V) (sg : ℝ) : Prop :=
  ‖v‖ = 1 ∧ |sg| = 1 ∧
  ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q p|/‖x-a p‖^3 ∧
  ∀ i, ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q i|/‖x-a i‖^3 →
    0 ≤ sg*q i ∧ (15/16 : ℝ)*‖x-a i‖ ≤ |inner ℝ v (x-a i)|

lemma collision {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → V)
    (hq : ∀ j, q j ≠ 0) (x y : V) (hx : x ∈ equilibria q a) (hy : y ∈ equilibria q a)
    (p : Fin n) (v w : V) (sg : ℝ) (hl : Located q a x p v sg)
    (hr : Located q a y p w sg) (hc : ‖v-w‖ ≤ (1/100 : ℝ))
    (hd : ∀ i, x ≠ a i → y ≠ a i →
      ‖(‖x-a i‖⁻¹ • (x-a i)) - (‖y-a i‖⁻¹ • (y-a i))‖ ≤ (1/100 : ℝ)) :
    x = y := by
  by_contra ne
  have X (i : Fin n) : x-a i ≠ 0 :=
    sub_ne_zero.mpr (fun h => hx.1 ⟨i,h.symm⟩)
  have Y (i : Fin n) : y-a i ≠ 0 :=
    sub_ne_zero.mpr (fun h => hy.1 ⟨i,h.symm⟩)
  have rx (i) := norm_pos_iff.mpr (X i)
  have ry (i) := norm_pos_iff.mpr (Y i)
  let t : ℝ := (1/1024:ℝ)/n
  have ht : 0 < t := by unfold t; positivity
  let W (i : Fin n) := |q i| * blend ‖x-a i‖ ‖y-a i‖
  have hW (i : Fin n) : 0 < W i := by
    have := abs_pos.mpr (hq i)
    have := rx i
    have := ry i
    unfold W blend
    positivity
  let M := ‖x-y‖^2
  have hM : 0 < M := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _
  let G (i : Fin n) := inner ℝ (reflectAlong v (x-y))
      (fieldPt (sg*q i) (x-a i) - fieldPt (sg*q i) (y-a i))
  let big (z : V) (i : Fin n) := t * (|q p|/‖z-a p‖^3) ≤ |q i|/‖z-a i‖^3
  have big_bound (i : Fin n) (h : big x i ∨ big y i) :
      W i * M / 16 ≤ G i := by
    have H : 0 ≤ sg*q i ∧
        (15/16*‖x-a i‖ ≤ |inner ℝ v (x-a i)| ∨ 15/16*‖y-a i‖ ≤ |inner ℝ w (y-a i)|) := by
      rcases h with h|h
      · exact ⟨(hl.2.2.2 i h).1,.inl (hl.2.2.2 i h).2⟩
      · exact ⟨(hr.2.2.2 i h).1,.inr (hr.2.2.2 i h).2⟩
    have b := force_lower hl.1 (X i) (Y i) hc
      (hd i (sub_ne_zero.mp (X i)) (sub_ne_zero.mp (Y i))) H.2 _ H.1
    rw [abs_mul,hl.2.1,one_mul,sub_sub_sub_cancel_right] at b
    exact b
  have low (i : Fin n) : -(t * (W p * M)) ≤ G i := by
    by_cases hi : big x i ∨ big y i
    · exact le_trans (neg_nonpos.mpr (mul_nonneg ht.le (mul_nonneg (hW p).le hM.le)))
        (le_trans (div_nonneg (mul_nonneg (hW i).le hM.le) (by norm_num)) (big_bound i hi))
    have hh : W i ≤ t*W p :=
      weak_blend (abs_pos.mpr (hq i)) (abs_pos.mpr (hq p))
        (rx i) (ry i) (rx p) (ry p) ht (le_of_not_ge fun h => hi (.inl h))
          (le_of_not_ge fun h => hi (.inr h))
    have b := force_bound hl.1 (X i) (Y i) (sg*q i)
    rw [abs_mul,hl.2.1,one_mul,sub_sub_sub_cancel_right] at b
    rw [← mul_assoc]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right hh hM.le)).trans (abs_le.mp b).1
  have pos := strict_sum hn p G _ (mul_pos (hW p) hM) (big_bound p (.inl hl.2.2.1)) low
  have bal (z : V) (hz : z ∈ equilibria q a) :
      ∑ i, fieldPt (sg*q i) (z-a i) = 0 := by
    simpa only [fieldPt,smul_zero,Finset.smul_sum,smul_smul,mul_div_assoc]
      using congrArg (sg • ·) (balance q a z hz)
  have he : ∑ i, G i = 0 := by
    unfold G
    rw [← inner_sum,Finset.sum_sub_distrib,bal x hx,bal y hy,sub_zero,inner_zero_right]
  exact (ne_of_gt pos) he
end
end OMA.MaxwellCone

namespace MaxwellOptFinite
open scoped RealInnerProductSpace
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Compactness on pairs of separated unit vectors gives finitely many
strictly separating directions, with no dependence on the charge locations. -/
private lemma separators : ∃ s : Finset V, ∀ u w : V, ‖u‖ = 1 → ‖w‖ = 1 →
    (1/100:ℝ) ≤ ‖u-w‖ → ∃ z ∈ s, 0 < ⟪z, u⟫ ∧ ⟪z, w⟫ < 0 := by
  let K := (Metric.sphere (0:V) 1 ×ˢ Metric.sphere (0:V) 1) ∩
    {p : V × V | (1/100:ℝ) ≤ ‖p.1-p.2‖}
  have hc : IsCompact K :=
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
      (isClosed_le continuous_const (by fun_prop))
  let U (z : V) := {p : V × V | 0 < ⟪z, p.1⟫} ∩ {p : V × V | ⟪z, p.2⟫ < 0}
  have ho (z : V) : IsOpen (U z) :=
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  have h : K ⊆ ⋃ z, U z := by
    rintro ⟨u,w⟩ ⟨⟨hu,hw⟩,hd⟩
    change (1/100:ℝ) ≤ ‖u-w‖ at hd
    have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    have hl : ⟪u,w⟫ < 1 := by
      nlinarith [norm_sub_sq_real u w, congrArg (fun r : ℝ => r^2) hu',
        congrArg (fun r : ℝ => r^2) hw']
    refine Set.mem_iUnion.mpr ⟨u-w, ?_⟩
    change 0 < ⟪u-w,u⟫ ∧ ⟪u-w,w⟫ < 0
    rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu', hw', real_inner_comm u w]
    constructor <;> linarith
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho h
  refine ⟨s, fun u w hu hw hd => ?_⟩
  have hm : (u,w) ∈ K := ⟨⟨by simpa using hu, by simpa using hw⟩, hd⟩
  obtain ⟨z,hz,hp,hq⟩ := Set.mem_iUnion₂.mp (hs hm)
  exact ⟨z,hz,hp,hq⟩

/-- For a given direction the subsets of charges cut off by projection
are nested. Their cardinalities suffice to recover the subsets. -/
private def level {n : ℕ} (a : Fin n → V) (z x : V) :=
  Finset.univ.filter fun i => ⟪z,a i⟫ ≤ ⟪z,x⟫

private def bucket {n : ℕ} (a : Fin n → V) (z x : V) : Fin (n+1) :=
  ⟨(level a z x).card, Nat.lt_succ_of_le (by
    simpa only [level, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ⟪z,a i⟫ ≤ ⟪z,x⟫))⟩

private lemma distinguish {n : ℕ} {a : Fin n → V} {x y z : V} (i : Fin n)
    (hx : 0 < ⟪z, ‖x-a i‖⁻¹ • (x-a i)⟫)
    (hy : ⟪z, ‖y-a i‖⁻¹ • (y-a i)⟫ < 0) :
    bucket a z x ≠ bucket a z y := by
  rw [inner_smul_right, inner_sub_right] at hx hy
  have hp : ⟪z, a i⟫ < ⟪z, x⟫ :=
    sub_pos.mp (pos_of_mul_pos_right hx (by positivity))
  have hq : ⟪z, y⟫ < ⟪z, a i⟫ := by
    by_contra! h
    exact hy.not_ge (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  intro he
  have hs : level a z y ⊆ level a z x := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hj).2.trans (hq.trans hp).le⟩
  have hxy := Finset.eq_of_subset_of_card_le hs (le_of_eq (congrArg Fin.val he))
  have hi : i ∈ level a z y := hxy.symm ▸
    (show i ∈ level a z x from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.le⟩)
  exact hq.not_ge (Finset.mem_filter.mp hi).2

private lemma unit_norm {x y : V} (h : x ≠ y) : ‖‖x-y‖⁻¹ • (x-y)‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)

lemma coding : ∃ d : ℕ, ∀ (n : ℕ) (a : Fin n → V), ∃ f : V → (Fin d → Fin (n+1)),
    ∀ x y : V, f x = f y → ∀ i, x ≠ a i → y ≠ a i →
      ‖(‖x-a i‖⁻¹ • (x-a i)) - (‖y-a i‖⁻¹ • (y-a i))‖ ≤ (1/100 : ℝ) := by
  obtain ⟨s,hs⟩ := separators
  let e := Fintype.equivFin s
  refine ⟨_, fun n a => ⟨fun x k => bucket a (e.symm k) x, ?_⟩⟩
  intro x y h i hx hy
  by_contra! hn
  obtain ⟨z,hz,hx',hy'⟩ := hs _ _ (unit_norm hx) (unit_norm hy) hn.le
  apply distinguish i hx' hy'
  simpa using congrFun h (e ⟨z,hz⟩)

lemma direction_code : ∃ N : ℕ, ∃ f : V → Fin N,
    ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → f x = f y → ‖x-y‖ ≤ (1/100 : ℝ) := by
  obtain ⟨d,hd⟩ := coding
  obtain ⟨f,hf⟩ := hd 1 (fun _ => 0)
  let e := Fintype.equivFin (Fin d → Fin (1+1))
  refine ⟨_, e ∘ f, ?_⟩
  intro x y hx hy h
  have x0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have y0 : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  simpa [hx, hy] using hf x y (e.injective h) 0 x0 y0

end
end MaxwellOptFinite

/- Counting equilibria with the finite codes -/

namespace MaxwellOptFinite

private lemma bounded_size {n d N : ℕ} {S : Set V}
    (hn : 0 < n) (g : S → Fin n × Fin N × (Fin d → Fin (n+1)))
    (hg : Function.Injective g) :
    S.encard ≤ ((N*2^d * n^(d+1) : ℕ) : ℕ∞) := by
  refine (ENat.card_le_card_of_injective hg).trans ?_
  rw [ENat.card_eq_coe_fintype_card, Nat.cast_le]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  have h : n+1 ≤ 2*n := by omega
  calc
    _ ≤ n * (N * (2*n)^d) := by gcongr
    _ = N*2^d * n^(d+1) := by rw [mul_pow, pow_succ]; ring


private lemma sign_forced {sg q : ℝ} (hs : |sg| = 1) (hp : 0 ≤ sg*q) : sg*q = |q| := by
  calc
    _ = |sg*q| := (abs_of_nonneg hp).symm
    _ = |q| := by rw [abs_mul, hs, one_mul]

end MaxwellOptFinite

open MaxwellOptFinite Arxiv.«2607.27197»
open OMA.MaxwellCone (Located collision)

/-- Each triple of charge-location code, axis code and chosen pivot supports at most
one of these equilibria. The pivot also determines the sign. -/
theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R3.H1 := by
  classical
  obtain ⟨d, hd⟩ := coding
  obtain ⟨N, k, hk⟩ := direction_code
  refine ⟨N * 2^d, d+1, ?_⟩
  intro n hn q a hq
  obtain ⟨f,hf⟩ := hd n a
  let S := {x ∈ equilibria q a | ∃ p v sg, Located q a x p v sg}
  have hex (x : S) : ∃ p v sg, Located q a x.val p v sg := x.property.2
  choose p v sg h using hex
  let g (x : S) := (p x, k (v x), f x.val)
  apply bounded_size hn g
  intro x y he
  obtain ⟨hp,hk',hf'⟩ := (show p x = p y ∧ k (v x) = k (v y) ∧ f x.val = f y.val from by
    simpa only [g, Prod.mk.injEq] using he)
  have py := h y
  rw [← hp] at py
  have hs : sg x = sg y := by
    apply mul_right_cancel₀ (hq (p x))
    exact (sign_forced (h x).2.1 ((h x).2.2.2 _ (h x).2.2.1).1).trans
      (sign_forced py.2.1 (py.2.2.2 _ py.2.2.1).1).symm
  rw [← hs] at py
  exact Subtype.ext (collision hn q a hq _ _ x.property.1 y.property.1 _ _ _ _ (h x) py
    (hk _ _ (h x).1 py.1 hk') (hf _ _ hf'))
