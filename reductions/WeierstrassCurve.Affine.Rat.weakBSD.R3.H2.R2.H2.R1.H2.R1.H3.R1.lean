import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement

/-! For odd congruent-number curves, one duplication of any rational affine point
with nonzero ordinate has negative 2-adic x-valuation. Further duplication strictly
decreases that valuation. The resulting infinite-order point can be used in the
odd Coates–Wiles Gaussian trace obstruction.

The point formulas and finite-multiples minimum argument follow @ysanatomic's
Tunnell reduction (PR 1578). The lattice trace is the existing Tunnell-even
trace identity. Its odd arithmetic extension and the period normalization are
from @minimumnz, research commit d33ffd935af6e5d4413d3bfcfd140a7c22b4ff0a. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H3
-- Credit: @yuyongsh

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1
open Finset Filter Topology Set MeasureTheory WeierstrassCurve WeierstrassCurve.Affine
open scoped ComplexConjugate Classical

private theorem of_real_half_line {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (h : ∀ s : ℝ, 2 < s → f s = g s) : f = g := by
  have ht : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (3:ℝ)) (𝓝[≠] (3:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 3
      exact_mod_cast ne_of_gt (show (3:ℝ) < x from hx)
  apply hf.eq_of_frequently_eq hg (ht.frequently ?_)
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x (lt_trans (by norm_num : (2:ℝ) < 3) hx)

private theorem euler_unique {ι : Type*} (A : ℝ → ι → ℂ) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hF : ∀ s : ℝ, 2 < s → HasProd (A s) (f s))
    (hG : ∀ s : ℝ, 2 < s → HasProd (A s) (g s)) : f = g :=
  of_real_half_line hf hg fun s hs ↦ (hF s hs).unique (hG s hs)

private theorem fiber_count {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (v : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p ↦ y^2 = v).card : ℤ) = quadraticChar (ZMod p) v + 1 := by
  have he : {y : ZMod p | y^2 = v}.toFinset = Finset.univ.filter (fun y : ZMod p ↦ y^2 = v) := by
    ext y
    simp
  rw [← he]
  exact quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp) v

private theorem inert_trace {p : ℕ} [Fact p.Prime] (h : p % 4 = 3) (n : ZMod p) :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p ↦ xy.2^2 = xy.1^3-n^2*xy.1)).card = p := by
  classical
  have hp : p ≠ 2 := by intro he; subst p; norm_num at h
  let f (x : ZMod p) := x^3 - n^2*x
  let χ := quadraticChar (ZMod p)
  have hm : χ (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun hs ↦ (ZMod.exists_sq_eq_neg_one_iff.mp hs) h)
  have hneg (x : ZMod p) : χ (f (-x)) = -χ (f x) := by
    have e : f (-x) = (-1)*f x := by dsimp [f]; ring
    rw [e, map_mul, hm, neg_one_mul]
  have he : (∑ x : ZMod p, χ (f (-x))) = ∑ x : ZMod p, χ (f x) :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x ↦ χ (f x))
  simp_rw [hneg] at he
  rw [sum_neg_distrib] at he
  have hz : ∑ x : ZMod p, χ (f x) = 0 := by omega
  have hcard : (Finset.univ.filter (fun xy : ZMod p × ZMod p ↦ xy.2^2 = f xy.1)).card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p ↦ y^2 = f x)).card := by
    simp only [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  change (Finset.univ.filter (fun xy : ZMod p × ZMod p ↦ xy.2^2 = f xy.1)).card = p
  rw [hcard]
  apply Int.ofNat_inj.mp
  push_cast
  simp_rw [fiber_count hp]
  change (∑ x : ZMod p, (χ (f x) + 1)) = _
  rw [sum_add_distrib, hz]
  simp

private theorem inert_factor {p : ℕ} [Fact p.Prime] (h : p % 4 = 3) (n : ZMod p) (T : ℂ) :
    let a : ℤ := (p:ℤ) - (Finset.univ.filter (fun xy : ZMod p × ZMod p ↦ xy.2^2=xy.1^3-n^2*xy.1)).card
    (1 - (a:ℂ)*T + (p:ℂ)*T^2)⁻¹ = (1+(p:ℂ)*T^2)⁻¹ := by
  simp only [inert_trace h n, sub_self, Int.cast_zero, zero_mul, sub_zero]

private theorem odd_unit {n : ℕ} (hn : Odd n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ n by
    have := Nat.odd_iff.mp hn
    omega)]
  rfl

private theorem alternative_formula {n x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y^2 = x^3-n^2*x) :
    let u := (y/x)^2
    ((x^2+n^2)/(2*y))^2 = (u^2 + (2*n)^2)/(4*u) := by
  dsimp only
  field_simp
  linear_combination -4*(x^3-n^2*x+y^2)*h

private theorem square_parameter {n u : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (hu : u ≠ 0) (hv : padicValRat 2 u ≠ 1) :
    padicValRat 2 ((u^2+(2*n)^2)/(4*u)) = min (2*padicValRat 2 u) 2 - 2 - padicValRat 2 u := by
  have h2 : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have h4 : padicValRat 2 (4:ℚ) = 2 := by rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow,h2]; norm_num
  have ha : (2:ℚ)*n ≠ 0 := mul_ne_zero (by norm_num) hn0
  have hv2 : padicValRat 2 ((2:ℚ)*n) = 1 := by rw [padicValRat.mul (by norm_num) hn0,h2,hn,add_zero]
  have hsum : u^2 + (2*n)^2 ≠ 0 := by positivity
  rw [padicValRat.div hsum (mul_ne_zero (by norm_num) hu),
    padicValRat.mul (by norm_num) hu,h4,
    padicValRat.add_eq_min hsum (pow_ne_zero 2 hu) (pow_ne_zero 2 ha)]
  · simp [padicValRat.pow, hv2]
    omega
  · simp [padicValRat.pow, hv2]
    omega

private theorem double_negative {n x y : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (hy : y ≠ 0) (h : y^2 = x^3-n^2*x) : padicValRat 2 (((x^2+n^2)/(2*y))^2) < 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp_all
  let u := (y/x)^2
  have hu : u ≠ 0 := pow_ne_zero 2 (div_ne_zero hy hx)
  have hv : padicValRat 2 u ≠ 1 := by dsimp [u]; rw [padicValRat.pow]; omega
  rw [alternative_formula hx hy h]
  change padicValRat 2 ((u^2+(2*n)^2)/(4*u)) < 0
  rw [square_parameter hn0 hn hu hv]
  omega

private theorem double_drop {n x y : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (hx : padicValRat 2 x < 0) (h : y^2 = x^3-n^2*x) :
    y ≠ 0 ∧ padicValRat 2 (((x^2+n^2)/(2*y))^2) = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy2 : y^2 = x*(x^2-n^2) := by linear_combination h
  have hsub : x^2-n^2 ≠ 0 := by
    intro e
    have v := congrArg (padicValRat 2) (sub_eq_zero.mp e)
    simp [padicValRat.pow,hn] at v
    omega
  have hy : y ≠ 0 := by intro e; rw [e,zero_pow (by decide : 2≠0)] at hy2; exact mul_ne_zero hx0 hsub hy2.symm
  refine ⟨hy, ?_⟩
  let u := (y/x)^2
  have hu : u ≠ 0 := pow_ne_zero 2 (div_ne_zero hy hx0)
  have he : u = (x^2-n^2)/x := by dsimp [u]; field_simp; linear_combination h
  have vsub : padicValRat 2 (x^2-n^2) = 2*padicValRat 2 x := by
    rw [sub_eq_add_neg] at hsub ⊢
    rw [padicValRat.add_eq_min hsub (pow_ne_zero 2 hx0) (neg_ne_zero.mpr (pow_ne_zero 2 hn0))]
    · simp [padicValRat.pow, hn]; omega
    · simp [padicValRat.pow, hn]; omega
  have vu : padicValRat 2 u = padicValRat 2 x := by rw [he,padicValRat.div hsub hx0,vsub]; omega
  rw [alternative_formula hx0 hy h]
  change padicValRat 2 ((u^2+(2*n)^2)/(4*u)) = _
  rw [square_parameter hn0 hn hu (by omega), vu]
  omega

private theorem E_discriminant {K : Type*} [CommRing K] (n : K) : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).Δ = 64*n^6 := by
  simp [Δ, b₂,b₄,b₆,b₈]
  ring

private theorem E_equation {K : Type*} [CommRing K] (n x y : K) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff,sub_eq_add_neg]

private theorem E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

private theorem xCoord_double {n x y : ℚ} (H : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (((2:ℕ) • (Affine.Point.some x y H)).xRep 0) = ((x^2+n^2)/(2*y))^2 := by
  have h := (E_equation n x y).mp H.1
  have hn : y ≠ (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.negY x y := by
    simp only [Affine.negY,zero_mul,sub_zero]
    exact fun e => hy (by linarith)
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hn]
  change (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.addX _ _ _ = _
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [Affine.addX, Affine.negY,zero_mul,mul_zero,add_zero,sub_zero]
  field_simp
  linear_combination -(32 * x) * h

private theorem infinite_order_of_negative {n : ℚ} (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0)
    (P : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point)
    (hP : padicValRat 2 (P.xRep 0) < 0) : ¬ IsOfFinAddOrder P := by
  intro hfin
  let M := AddSubmonoid.multiples P
  obtain ⟨Q,hQ,hmin⟩ := Set.exists_min_image
    (M : Set (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point)
    (fun R ↦ padicValRat 2 (R.xRep 0)) hfin.finite_multiples ⟨P,AddSubmonoid.mem_multiples P⟩
  have hx := (hmin P (AddSubmonoid.mem_multiples P)).trans_lt hP
  have hnext := hmin (2 • Q) (M.nsmul_mem hQ 2)
  cases Q with
  | zero => change padicValRat 2 1 < 0 at hx; norm_num at hx
  | some x y H =>
    change padicValRat 2 x < 0 at hx
    obtain ⟨hy,hd⟩ := double_drop hn0 hn hx ((E_equation n x y).mp H.1)
    rw [xCoord_double H hy, hd] at hnext
    change padicValRat 2 x ≤ padicValRat 2 x - 2 at hnext
    omega

private theorem infinite_order_of_nonzero_y {n : ℕ} (hn : Odd n) {x y : ℚ} (hy : y ≠ 0)
    (h : y^2 = x^3-(n:ℚ)^2*x) :
    ∃ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P := by
  have hn0 : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  let W : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
  haveI : W.IsElliptic := E_elliptic (by norm_num) hn0
  have H : W.toAffine.Nonsingular x y := (Affine.equation_iff_nonsingular).mp ((E_equation _ _ _).mpr h)
  let P := Affine.Point.some x y H
  refine ⟨2 • P, infinite_order_of_negative hn0 (odd_unit hn) _ ?_⟩
  change padicValRat 2 (((2:ℕ) • Affine.Point.some x y H).xRep 0) < 0
  rw [xCoord_double H hy]
  exact double_negative hn0 (odd_unit hn) hy h

private theorem infinite_order_of_infinite_coordinates {n : ℕ} (hn : Odd n)
    (h : {p : ℚ × ℚ | p.2^2=p.1^3-(n:ℚ)^2*p.1}.Infinite) :
    ∃ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P := by
  have hex : ∃ x y : ℚ, y ≠ 0 ∧ y^2=x^3-(n:ℚ)^2*x := by
    by_contra! hall
    have hsmall : {p : ℚ × ℚ | p.2^2=p.1^3-(n : ℚ)^2*p.1} ⊆
        {(0,0),((n:ℚ),0),(-(n:ℚ),0)} := by
      rintro ⟨x,y⟩ heq
      change y^2=x^3-(n : ℚ)^2*x at heq
      have hy : y=0 := by by_contra hy; exact hall x y hy heq
      subst y
      have hprod : x * (x-n)*(x+n) = 0 := by linear_combination -heq
      rcases (mul_eq_zero.mp hprod) with hnz|hnz
      · rcases (mul_eq_zero.mp hnz) with u|u
        · simp [u]
        · simp [sub_eq_zero.mp u]
      · simp [eq_neg_of_add_eq_zero_left hnz]
    exact h ((Set.toFinite _).subset hsmall)
  obtain ⟨x,y,hy,heq⟩ := hex
  exact infinite_order_of_nonzero_y hn hy heq

private theorem factor_equality (n : ℕ) (s : ℝ) :
    (fun p : Nat.Primes ↦
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val ↦
          xy.2^2 = xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        if p.val % 4 = 3 then (1+(p.val : ℂ)*T^2)⁻¹ else (1-(a : ℂ)*T+(p.val : ℂ)*T^2)⁻¹) = (fun p : Nat.Primes ↦
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val ↦
          xy.2^2 = xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        (1-(a : ℂ)*T+(p.val : ℂ)*T^2)⁻¹) := by
  funext p
  letI : Fact p.val.Prime := ⟨p.property⟩
  by_cases hb : p.val ∣ 2*n
  · simp [hb]
  by_cases hi : p.val % 4 = 3
  · simp [hb,hi,inert_trace hi (n : ZMod p.val)]
  · simp [hb,hi]

/-- One continuation for each twist, with an explicit inert factor and a central
value that is a rational multiple of the real period. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → (n%8=1 ∨ n%8=3) → 2<n →
  ∃ (G : ℂ → ℂ) (q : ℚ), (AnalyticOnNhd ℂ G Set.univ ∧ ∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes ↦
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val ↦
          xy.2^2 = xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        if p.val % 4 = 3 then (1+(p.val : ℂ)*T^2)⁻¹ else (1-(a : ℂ)*T+(p.val : ℂ)*T^2)⁻¹) (G s)) ∧ G 1 = (q:ℂ)*(((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) : ℝ) : ℂ)

/-- Central value as a Gaussian lattice trace, for every positive parameter. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
    letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
    let f : ℂ := (4*n:ℕ)
    let a : ℂ := (1+3*(4*n):ℕ)
    let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
    let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
    let U := ∑ v : ZMod (4*n) × ZMod (4*n),
      let b : GaussianInt := ⟨v.1.val,v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
        (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
    ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
      HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
        (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U

/-- The odd elliptic-unit obstruction for a rational point of infinite order. -/
def H3 : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
    letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
    let f : ℂ := (4*n:ℕ)
    let a : ℂ := (1+3*(4*n):ℕ)
    let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
    let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
    let U := ∑ v : ZMod (4*n) × ZMod (4*n),
      let b : GaussianInt := ⟨v.1.val,v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
        (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
    (Odd n ∧ Squarefree n ∧ 1<n) → 2<n →
      ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
      ∀ r : ℚ, (a^2-a)*((r:ℂ)*(((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ):ℂ))=U → r=0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H3 := by
  intro periods traces obstruction n hs hmod hlarge hcoords L hL
  have hn : 0 < n := by omega
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨G,q,hG,hq⟩ := periods n hs hmod hlarge
  have hgprod (s : ℝ) (h : 2 < s) := hG.2 s h
  simp only [factor_equality] at hgprod
  have eg : L = G := euler_unique _ hL.1 hG.1 hL.2 hgprod
  obtain ⟨P,hP⟩ := infinite_order_of_infinite_coordinates ho hcoords
  have tr := traces n hn G hG.1 hgprod
  rw [hq] at tr
  have hzero := obstruction n hn ⟨ho,hs,by omega⟩ hlarge P hP q tr
  rw [eg,hq,hzero]
  simp

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1
