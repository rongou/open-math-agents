import OMAStatements.S_mo_32930

/-
The domination argument in H1 adapts Tau Ceti's Smoothing.lean and
RingSeminorm.lean (162adb1dfdebaed6337a61c45134f1dd1ea2e0c2) to this Mathlib pin.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
The forward direction of H1 follows @isaiahadams7's notes on this problem. The witness
method in H2 is inspired by @nijv's card_initMons_eq_hilbertFunction.
-/
noncomputable section

namespace OMA.S_mo_32930

private lemma chainBound {R : Type*} [CommRing R]
    {c : Set (R → ℝ)} (hc_nonneg : ∀ g ∈ c, ∀ x, 0 ≤ g x) (x : R) :
    BddBelow (Set.range fun g : c => g.val x) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact hc_nonneg g.val g.property x⟩

-- Monotone continuous maps preserve nonempty bounded infima.
private lemma iInf_pow {R : Type*} {c : Set (R → ℝ)} [Nonempty c]
    (hp : ∀ g ∈ c, ∀ x, 0 ≤ g x) (x : R) (n : ℕ) :
    (⨅ g : c, g.val x) ^ n = ⨅ g : c, (g.val x) ^ n := by
  have hm : Monotone fun t : ℝ => (max t 0) ^ n :=
    fun a b h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) n
  have hc : Continuous fun t : ℝ => (max t 0) ^ n := by fun_prop
  have hb : BddBelow (Set.range fun g : c => g.val x) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact hp _ g.property x⟩
  have hz : 0 ≤ ⨅ g : c, g.val x := le_ciInf fun g => hp _ g.property x
  simpa only [max_eq_left hz, fun g : c => max_eq_left (hp _ g.property x)]
    using hm.map_ciInf_of_continuousAt hc.continuousAt hb

/-- One-element multiplicative domination adapted from Tau Ceti's strategy. -/
theorem exists_mulRingSeminorm_le_and_eq {R : Type*} [CommRing R]
    (ρ : RingSeminorm R) (hρ1 : ρ 1 = 1) (hpm : IsPowMul ρ)
    {x₀ : R} (hx₀ : ρ x₀ ≠ 0) :
    ∃ α : MulRingSeminorm R, (∀ x, α x ≤ ρ x) ∧ α x₀ = ρ x₀ := by
  let S : Set (R → ℝ) :=
    {g | ∃ f : RingSeminorm R, ⇑f = g ∧ f 1 = 1 ∧ IsPowMul f ∧
      f x₀ = ρ x₀ ∧ (∀ y, f (x₀ * y) = f x₀ * f y) ∧ ∀ y, f y ≤ ρ y}
  let f₀ : RingSeminorm R := seminormFromConst (c := x₀) (f := ρ) hρ1.le hx₀ hpm
  have hf₀_mem : (⇑f₀ : R → ℝ) ∈ S := by
    refine ⟨f₀, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact seminormFromConst_one hρ1.le hx₀ hpm
    · exact seminormFromConst_isPowMul hρ1.le hx₀ hpm
    · exact seminormFromConst_apply_c hρ1.le hx₀ hpm
    · exact seminormFromConst_const_mul hρ1.le hx₀ hpm
    · exact seminormFromConst_le_seminorm hρ1.le hx₀ hpm
  have hchain : ∀ c ⊆ S, IsChain (fun a b : (R → ℝ)ᵒᵈ => a ≤ b) c →
      ∀ y₀ ∈ c, ∃ lb ∈ S, ∀ z ∈ c, lb ≤ z := by
    intro c hcS hc_chain y₀ hy₀
    have : Nonempty c := ⟨⟨y₀, hy₀⟩⟩
    have hc_ge : IsChain (· ≥ ·) c := fun a ha b hb hab => hc_chain ha hb hab
    have hrep : ∀ g : c, ∃ f : RingSeminorm R, ⇑f = g.val ∧ f 1 = 1 ∧ IsPowMul f ∧
        f x₀ = ρ x₀ ∧ (∀ y, f (x₀ * y) = f x₀ * f y) ∧ ∀ y, f y ≤ ρ y :=
      fun g => hcS g.property
    choose fOf hfOf_eq hfOf_one hfOf_pm hfOf_x0 hfOf_mulx0 hfOf_le using hrep
    have hc_nonneg : ∀ g ∈ c, ∀ x, 0 ≤ g x := by
      intro g hg x
      have := apply_nonneg (fOf ⟨g, hg⟩) x
      rwa [hfOf_eq ⟨g, hg⟩] at this
    let infFun : R → ℝ := fun x => ⨅ g : c, g.val x
    have hinf_le : ∀ g : c, ∀ x, infFun x ≤ g.val x := fun g x =>
      ciInf_le (chainBound hc_nonneg x) g
    have hinf_nonneg : ∀ x, 0 ≤ infFun x := fun x =>
      Real.iInf_nonneg fun g => hc_nonneg g.val g.property x
    let lb : RingSeminorm R :=
      { toFun := infFun
        map_zero' := by
          have hz : ∀ g : c, g.val 0 = 0 := fun g => by
            rw [← hfOf_eq g, map_zero]
          simp [infFun, hz]
        add_le' := fun x y => by
          refine le_ciInf_add_ciInf fun g₁ g₂ => ?_
          rcases hc_ge.total g₁.property g₂.property with h21 | h12
          · calc
              infFun (x + y) ≤ g₂.val (x + y) := hinf_le g₂ (x + y)
              _ = fOf g₂ (x + y) := by rw [hfOf_eq g₂]
              _ ≤ fOf g₂ x + fOf g₂ y := map_add_le_add (fOf g₂) x y
              _ = g₂.val x + g₂.val y := by rw [hfOf_eq g₂]
              _ ≤ g₁.val x + g₂.val y := add_le_add (h21 x) le_rfl
          · calc
              infFun (x + y) ≤ g₁.val (x + y) := hinf_le g₁ (x + y)
              _ = fOf g₁ (x + y) := by rw [hfOf_eq g₁]
              _ ≤ fOf g₁ x + fOf g₁ y := map_add_le_add (fOf g₁) x y
              _ = g₁.val x + g₁.val y := by rw [hfOf_eq g₁]
              _ ≤ g₁.val x + g₂.val y := add_le_add le_rfl (h12 y)
        neg' := fun x => by
          have hneg : ∀ g : c, g.val (-x) = g.val x := fun g => by
            rw [← hfOf_eq g, map_neg_eq_map]
          simp [infFun, hneg]
        mul_le' := fun x y => by
          change infFun (x * y) ≤ infFun x * infFun y
          rw [show infFun y = ⨅ g : c, g.val y from rfl, Real.mul_iInf_of_nonneg (hinf_nonneg x)]
          refine le_ciInf fun g₂ => ?_
          rw [show infFun x = ⨅ g : c, g.val x from rfl,
            Real.iInf_mul_of_nonneg (hc_nonneg g₂.val g₂.property y)]
          refine le_ciInf fun g₁ => ?_
          rcases hc_ge.total g₁.property g₂.property with h21 | h12
          · calc
              infFun (x * y) ≤ g₂.val (x * y) := hinf_le g₂ (x * y)
              _ = fOf g₂ (x * y) := by rw [hfOf_eq g₂]
              _ ≤ fOf g₂ x * fOf g₂ y := map_mul_le_mul (fOf g₂) x y
              _ = g₂.val x * g₂.val y := by rw [hfOf_eq g₂]
              _ ≤ g₁.val x * g₂.val y :=
                mul_le_mul_of_nonneg_right (h21 x) (hc_nonneg g₂.val g₂.property y)
          · calc
              infFun (x * y) ≤ g₁.val (x * y) := hinf_le g₁ (x * y)
              _ = fOf g₁ (x * y) := by rw [hfOf_eq g₁]
              _ ≤ fOf g₁ x * fOf g₁ y := map_mul_le_mul (fOf g₁) x y
              _ = g₁.val x * g₁.val y := by rw [hfOf_eq g₁]
              _ ≤ g₁.val x * g₂.val y :=
                mul_le_mul_of_nonneg_left (h12 y) (hc_nonneg g₁.val g₁.property x) }
    have hlb_one : lb 1 = 1 := by
      have h1 : ∀ g : c, g.val 1 = 1 := fun g => by rw [← hfOf_eq g, hfOf_one g]
      change ⨅ g : c, g.val 1 = 1
      simp [h1]
    have hlb_x0 : lb x₀ = ρ x₀ := by
      have hx : ∀ g : c, g.val x₀ = ρ x₀ := fun g => by rw [← hfOf_eq g, hfOf_x0 g]
      change ⨅ g : c, g.val x₀ = ρ x₀
      simp [hx]
    have hlb_pm : IsPowMul lb := by
      intro x n hn
      have hpow : ∀ g : c, g.val (x ^ n) = (g.val x) ^ n := fun g => by
        rw [← hfOf_eq g, hfOf_pm g x hn]
      change ⨅ g : c, g.val (x ^ n) = (⨅ g : c, g.val x) ^ n
      rw [iInf_pow hc_nonneg x n]
      congr 1
      funext g
      exact hpow g
    have hlb_mulx0 : ∀ y, lb (x₀ * y) = lb x₀ * lb y := by
      intro y
      rw [hlb_x0]
      have hmul : ∀ g : c, g.val (x₀ * y) = ρ x₀ * g.val y := fun g => by
        rw [← hfOf_eq g, hfOf_mulx0 g y, hfOf_x0 g]
      change ⨅ g : c, g.val (x₀ * y) = ρ x₀ * ⨅ g : c, g.val y
      rw [Real.mul_iInf_of_nonneg (apply_nonneg ρ x₀)]
      congr 1
      funext g
      exact hmul g
    have hlb_le_rho : ∀ y, lb y ≤ ρ y := fun y =>
      (hinf_le ⟨y₀, hy₀⟩ y).trans (by rw [← hfOf_eq ⟨y₀, hy₀⟩]; exact hfOf_le ⟨y₀, hy₀⟩ y)
    refine ⟨⇑lb, ⟨lb, rfl, hlb_one, hlb_pm, hlb_x0, hlb_mulx0, hlb_le_rho⟩, ?_⟩
    intro z hz x
    exact hinf_le ⟨z, hz⟩ x
  obtain ⟨mFun, _, hm_min⟩ := zorn_le_nonempty₀ (α := (R → ℝ)ᵒᵈ) S hchain (⇑f₀) hf₀_mem
  obtain ⟨m, hm_eq, hm_one, hm_pm, hm_x0, hm_mulx0, hm_le_rho⟩ := hm_min.prop
  have hm_mul : ∀ c y : R, m (c * y) = m c * m y := by
    intro c y
    by_cases hmc : m c = 0
    · apply le_antisymm
      · calc
          m (c * y) ≤ m c * m y := map_mul_le_mul m c y
          _ = 0 * m y := by rw [hmc]
          _ = 0 := zero_mul _
          _ = m c * m y := by rw [hmc, zero_mul]
      · rw [hmc, zero_mul]
        exact apply_nonneg m (c * y)
    · let f : RingSeminorm R := seminormFromConst (c := c) (f := m) hm_one.le hmc hm_pm
      have hf_le_m : ∀ x, f x ≤ m x := seminormFromConst_le_seminorm hm_one.le hmc hm_pm
      have hf_x0 : f x₀ = ρ x₀ := by
        rw [← hm_x0]
        exact seminormFromConst_apply_of_isMul hm_one.le hmc hm_pm hm_mulx0
      have hf_mulx0 : ∀ z, f (x₀ * z) = f x₀ * f z := by
        intro z
        exact seminormFromConst_isMul_of_isMul hm_one.le hmc hm_pm hm_mulx0 z
      have hf_mem : (⇑f : R → ℝ) ∈ S :=
        ⟨f, rfl, seminormFromConst_one hm_one.le hmc hm_pm,
          seminormFromConst_isPowMul hm_one.le hmc hm_pm,
          hf_x0, hf_mulx0, fun z => (hf_le_m z).trans (hm_le_rho z)⟩
      have hm_le_f : ∀ z, m z ≤ f z := by
        have h := hm_min.2 hf_mem (by rw [← hm_eq]; exact hf_le_m)
        intro z
        have hz : mFun z ≤ f z := h z
        rwa [← hm_eq] at hz
      have hfm : ∀ z, f z = m z := fun z =>
        le_antisymm (hf_le_m z) (hm_le_f z)
      calc
        m (c * y) = f (c * y) := (hfm (c * y)).symm
        _ = f c * f y := seminormFromConst_const_mul hm_one.le hmc hm_pm y
        _ = m c * m y := by rw [hfm c, hfm y]
  let α : MulRingSeminorm R :=
    { toFun := m
      map_zero' := map_zero m
      add_le' := map_add_le_add m
      neg' := map_neg_eq_map m
      map_one' := hm_one
      map_mul' := hm_mul }
  exact ⟨α, hm_le_rho, hm_x0⟩

/-! ## Step 2: Weighted Gauss seminorm and quotient seminorm -/

open scoped Classical
open MvPolynomial
variable {m : ℕ} {t : Fin m → ℝ}

variable {K : Type u} [NormedField K]

/-- Maximum of the term weights `termWeight p t d` over `d ∈ p.support`, or zero if the support is empty. -/
def gauss (t : Fin m → ℝ) (p : MvPolynomial (Fin m) K) : ℝ :=
  if h : p.support.Nonempty then
    p.support.sup' h (fun d => termWeight p t d)
  else 0

lemma prod_pow_nonneg (ht : ∀ i, 0 ≤ t i) (d : Fin m →₀ ℕ) :
    0 ≤ ∏ i : Fin m, t i ^ d i :=
  Finset.prod_nonneg fun i _ => pow_nonneg (ht i) (d i)

lemma termWeight_nonneg (ht : ∀ i, 0 ≤ t i)
    (p : MvPolynomial (Fin m) K) (d : Fin m →₀ ℕ) :
    0 ≤ termWeight p t d :=
  mul_nonneg (norm_nonneg _) (prod_pow_nonneg ht d)

lemma gauss_nonneg (ht : ∀ i, 0 ≤ t i)
    (p : MvPolynomial (Fin m) K) : 0 ≤ gauss t p := by
  unfold gauss
  split_ifs with h
  · obtain ⟨d, hd⟩ := h
    exact (termWeight_nonneg ht p d).trans (Finset.le_sup' (fun d => termWeight p t d) hd)
  · exact le_rfl

lemma term_le (ht : ∀ i, 0 ≤ t i)
    (p : MvPolynomial (Fin m) K) (d : Fin m →₀ ℕ) :
    termWeight p t d ≤ gauss t p := by
  by_cases hd : d ∈ p.support
  · unfold gauss
    have hne : p.support.Nonempty := ⟨d, hd⟩
    rw [dif_pos hne]
    exact Finset.le_sup' (fun d => termWeight p t d) hd
  · have hc : coeff d p = 0 := notMem_support_iff.mp hd
    have h0 : termWeight p t d = 0 := by simp [termWeight, hc]
    rw [h0]
    exact gauss_nonneg ht p

lemma gauss_le_iff (ht : ∀ i, 0 ≤ t i)
    (p : MvPolynomial (Fin m) K) {r : ℝ} (hr : 0 ≤ r) :
    gauss t p ≤ r ↔ ∀ d : Fin m →₀ ℕ, termWeight p t d ≤ r := by
  constructor
  · intro h d
    exact (term_le ht p d).trans h
  · intro h
    unfold gauss
    split_ifs with hne
    · exact Finset.sup'_le _ _ fun d _ => h d
    · exact hr

lemma gauss_zero (t : Fin m → ℝ) :
    gauss t (0 : MvPolynomial (Fin m) K) = 0 := by
  simp [gauss]

lemma gauss_neg (t : Fin m → ℝ) (p : MvPolynomial (Fin m) K) :
    gauss t (-p) = gauss t p := by
  unfold gauss
  have hsupp : (-p).support = p.support := support_neg _
  have htw : ∀ d, termWeight (-p) t d = termWeight p t d := fun d => by
    simp [termWeight]
  by_cases hne : p.support.Nonempty
  · have hne' : (-p).support.Nonempty := hsupp ▸ hne
    rw [dif_pos hne', dif_pos hne]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun d hd => ?_
      rw [htw d]
      exact Finset.le_sup' (fun d => termWeight p t d) (hsupp ▸ hd)
    · refine Finset.sup'_le _ _ fun d hd => ?_
      rw [← htw d]
      exact Finset.le_sup' (fun d => termWeight (-p) t d) (hsupp.symm ▸ hd)
  · have hne' : ¬ (-p).support.Nonempty := hsupp ▸ hne
    rw [dif_neg hne', dif_neg hne]

lemma gauss_monomial (t : Fin m → ℝ) (d : Fin m →₀ ℕ) (c : K) :
    gauss t (monomial d c) = ‖c‖ * ∏ i, t i ^ d i := by
  by_cases hc : c = 0
  · subst hc
    simp [gauss_zero]
  · have hsupp : (monomial d c).support = {d} := by
      rw [support_monomial, if_neg hc]
    have hne : (monomial d c).support.Nonempty := by
      rw [hsupp]; exact Finset.singleton_nonempty d
    unfold gauss
    rw [dif_pos hne]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun d' hd' => ?_
      rw [hsupp, Finset.mem_singleton] at hd'
      subst hd'
      simp [termWeight]
    · have hmem : d ∈ (monomial d c).support := by rw [hsupp]; simp
      have hle := Finset.le_sup' (fun d' => termWeight (monomial d c) t d') hmem
      have hval : termWeight (monomial d c) t d = ‖c‖ * ∏ i, t i ^ d i := by
        simp [termWeight]
      exact hval.symm.trans_le hle

lemma norm_sum_le_of_ultrametric [IsUltrametricDist K] {ι : Type*}
    (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x ∈ s, ‖f x‖ ≤ B) :
    ‖∑ x ∈ s, f x‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma gauss_add_le_max [IsUltrametricDist K]
    (ht : ∀ i, 0 ≤ t i) (p q : MvPolynomial (Fin m) K) :
    gauss t (p + q) ≤ max (gauss t p) (gauss t q) := by
  rw [gauss_le_iff ht (p + q) (le_max_of_le_left (gauss_nonneg ht p))]
  intro d
  unfold termWeight
  rw [coeff_add]
  have hprod : 0 ≤ ∏ i, t i ^ d i := prod_pow_nonneg ht d
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hprod).trans ?_
  rcases le_total ‖coeff d p‖ ‖coeff d q‖ with h | h
  · rw [max_eq_right h]
    exact le_max_of_le_right (term_le ht q d)
  · rw [max_eq_left h]
    exact le_max_of_le_left (term_le ht p d)

lemma gauss_mul_le [IsUltrametricDist K]
    (ht : ∀ i, 0 ≤ t i) (p q : MvPolynomial (Fin m) K) :
    gauss t (p * q) ≤ gauss t p * gauss t q := by
  rw [gauss_le_iff ht (p * q)
    (mul_nonneg (gauss_nonneg ht p) (gauss_nonneg ht q))]
  intro d
  unfold termWeight
  rw [coeff_mul]
  have hprod_nonneg : 0 ≤ ∏ i, t i ^ d i := prod_pow_nonneg ht d
  by_cases hprod0 : ∏ i, t i ^ d i = 0
  · rw [hprod0, mul_zero]
    exact mul_nonneg (gauss_nonneg ht p) (gauss_nonneg ht q)
  · have hprod_pos : 0 < ∏ i, t i ^ d i := lt_of_le_of_ne hprod_nonneg (Ne.symm hprod0)
    rw [← le_div_iff₀ hprod_pos]
    refine norm_sum_le_of_ultrametric _ _
      (div_nonneg (mul_nonneg (gauss_nonneg ht p) (gauss_nonneg ht q)) hprod_nonneg) ?_
    intro x hx
    rw [le_div_iff₀ hprod_pos]
    have hxd : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hprod_eq : ∏ i, t i ^ d i = (∏ i, t i ^ x.1 i) * (∏ i, t i ^ x.2 i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : d i = x.1 i + x.2 i := by rw [← hxd]; rfl
      rw [hi, pow_add]
    rw [norm_mul, hprod_eq]
    have hrearr : ‖coeff x.1 p‖ * ‖coeff x.2 q‖ *
        ((∏ i, t i ^ x.1 i) * (∏ i, t i ^ x.2 i)) =
        termWeight p t x.1 * termWeight q t x.2 := by
      unfold termWeight
      ring
    rw [hrearr]
    exact mul_le_mul (term_le ht p x.1)
      (term_le ht q x.2)
      (termWeight_nonneg ht q x.2) (gauss_nonneg ht p)

/-- Fiber of representatives of `f : PlaneRing K` under `aeval e.coord`. -/
abbrev EvalFiber (e : AffineEmbedding K) (f : PlaneRing K) : Type u :=
  {p : MvPolynomial (Fin e.m) K // aeval e.coord p = f}

lemma evalFiber_nonempty (e : AffineEmbedding K) (f : PlaneRing K) :
    Nonempty (EvalFiber e f) := by
  obtain ⟨p, hp⟩ := e.generates f
  exact ⟨⟨p, hp⟩⟩

/-- Infimal weighted Gauss seminorm over representatives in `MvPolynomial (Fin e.m) K`. -/
def cost (e : AffineEmbedding K) (t : Fin e.m → ℝ) (f : PlaneRing K) : ℝ :=
  ⨅ p : EvalFiber e f, gauss t p.val

lemma bddBelow_cost (e : AffineEmbedding K) {t : Fin e.m → ℝ} (ht : ∀ i, 0 ≤ t i)
    (f : PlaneRing K) : BddBelow (Set.range fun p : EvalFiber e f => gauss t p.val) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact gauss_nonneg ht p.val⟩

lemma cost_nonneg (e : AffineEmbedding K) {t : Fin e.m → ℝ} (ht : ∀ i, 0 ≤ t i)
    (f : PlaneRing K) : 0 ≤ cost e t f :=
  Real.iInf_nonneg fun p => gauss_nonneg ht p.val

lemma cost_le (e : AffineEmbedding K) {t : Fin e.m → ℝ} (ht : ∀ i, 0 ≤ t i)
    {f : PlaneRing K} {p : MvPolynomial (Fin e.m) K} (hp : aeval e.coord p = f) :
    cost e t f ≤ gauss t p :=
  ciInf_le (bddBelow_cost e ht f) ⟨p, hp⟩

lemma exists_rep_lt_add (e : AffineEmbedding K) (t : Fin e.m → ℝ)
    (f : PlaneRing K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : EvalFiber e f, gauss t p.val < cost e t f + ε := by
  have : Nonempty (EvalFiber e f) := evalFiber_nonempty e f
  have hlt : cost e t f < cost e t f + ε := lt_add_of_pos_right _ hε
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨p, hp⟩

lemma cost_isNonarchimedean [IsUltrametricDist K] (e : AffineEmbedding K)
    {t : Fin e.m → ℝ} (ht : ∀ i, 0 ≤ t i) : IsNonarchimedean (cost e t) := by
  intro f g
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_rep_lt_add e t f hε
  obtain ⟨q, hq⟩ := exists_rep_lt_add e t g hε
  have hpq : aeval e.coord (p.val + q.val) = f + g := by
    rw [map_add, p.property, q.property]
  calc
    cost e t (f + g) ≤ gauss t (p.val + q.val) := cost_le e ht hpq
    _ ≤ max (gauss t p.val) (gauss t q.val) := gauss_add_le_max ht p.val q.val
    _ ≤ max (cost e t f) (cost e t g) + ε := by
      refine max_le ?_ ?_
      · exact hp.le.trans (add_le_add (le_max_left _ _) le_rfl)
      · exact hq.le.trans (add_le_add (le_max_right _ _) le_rfl)

/-- The quotient ultrametric `RingSeminorm` on `PlaneRing K`. -/
def quotientSN [IsUltrametricDist K] (e : AffineEmbedding K)
    {t : Fin e.m → ℝ} (ht : ∀ i, 0 ≤ t i) : RingSeminorm (PlaneRing K) where
  toFun := cost e t
  map_zero' := by
    refine le_antisymm ?_ (cost_nonneg e ht 0)
    have h0 : aeval e.coord (0 : MvPolynomial (Fin e.m) K) = 0 := map_zero _
    simpa [gauss_zero] using cost_le e ht h0
  add_le' f g :=
    (cost_isNonarchimedean e ht f g).trans
      (max_le (le_add_of_nonneg_right (cost_nonneg e ht g))
        (le_add_of_nonneg_left (cost_nonneg e ht f)))
  neg' f := by
    have hdir : ∀ x : PlaneRing K, cost e t (-x) ≤ cost e t x := by
      intro x
      have : Nonempty (EvalFiber e x) := evalFiber_nonempty e x
      refine le_ciInf fun p => ?_
      have hneg : aeval e.coord (-p.val) = -x := by
        rw [map_neg, p.property]
      exact (cost_le e ht hneg).trans_eq (gauss_neg t p.val)
    exact le_antisymm (hdir f) (by simpa using hdir (-f))
  mul_le' f g := by
    have : Nonempty (EvalFiber e f) := evalFiber_nonempty e f
    have : Nonempty (EvalFiber e g) := evalFiber_nonempty e g
    change cost e t (f * g) ≤ cost e t f * cost e t g
    rw [show cost e t g = ⨅ q : EvalFiber e g, gauss t q.val from rfl,
      Real.mul_iInf_of_nonneg (cost_nonneg e ht f)]
    refine le_ciInf fun q => ?_
    rw [show cost e t f = ⨅ p : EvalFiber e f, gauss t p.val from rfl,
      Real.iInf_mul_of_nonneg (gauss_nonneg ht q.val)]
    refine le_ciInf fun p => ?_
    have hpq : aeval e.coord (p.val * q.val) = f * g := by
      rw [map_mul, p.property, q.property]
    exact (cost_le e ht hpq).trans (gauss_mul_le ht p.val q.val)

/-- For `t ∈ tropicalization e`, the quotient seminorm attains the exact Gauss weight
on every scalar monomial `aeval e.coord (monomial d c)`. -/
theorem costMono [IsUltrametricDist K] (e : AffineEmbedding K)
    {t : Fin e.m → ℝ} (ht : t ∈ tropicalization e) (d : Fin e.m →₀ ℕ) (c : K) :
    quotientSN e ht.1 (aeval e.coord (monomial d c)) =
      ‖c‖ * ∏ i, t i ^ d i := by
  refine le_antisymm ?_ ?_
  · exact (cost_le e ht.1 rfl).trans_eq (gauss_monomial t d c)
  · have : Nonempty (EvalFiber e (aeval e.coord (monomial d c))) :=
      evalFiber_nonempty e _
    refine le_ciInf fun p => ?_
    by_contra hlt
    push Not at hlt
    have hpos_val : 0 < ‖c‖ * ∏ i, t i ^ d i := (gauss_nonneg ht.1 p.val).trans_lt hlt
    have hprod_pos : 0 < ∏ i, t i ^ d i := by
      have hprod_nn : 0 ≤ ∏ i, t i ^ d i := prod_pow_nonneg ht.1 d
      by_contra hle
      have h0 : ∏ i, t i ^ d i = 0 := le_antisymm (not_lt.mp hle) hprod_nn
      rw [h0, mul_zero] at hpos_val
      exact lt_irrefl _ hpos_val
    let r : MvPolynomial (Fin e.m) K := monomial d c - p.val
    have hr_ker : aeval e.coord r = 0 := by
      rw [map_sub, p.property, sub_self]
    have hdp_lt : ‖coeff d p.val‖ < ‖c‖ := by
      have h1 : ‖coeff d p.val‖ * ∏ i, t i ^ d i < ‖c‖ * ∏ i, t i ^ d i :=
        (term_le ht.1 p.val d).trans_lt hlt
      exact (mul_lt_mul_iff_left₀ hprod_pos).mp h1
    have hnorm_rd : ‖coeff d r‖ = ‖c‖ := by
      have hcoeff : coeff d r = c - coeff d p.val := by
        simp [r]
      rw [hcoeff]
      refine le_antisymm ?_ ?_
      · rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        rw [norm_neg]
        exact max_le le_rfl hdp_lt.le
      · have hsplit : c = (c - coeff d p.val) + coeff d p.val := by ring
        have hle := IsUltrametricDist.norm_add_le_max
          (c - coeff d p.val) (coeff d p.val)
        rw [← hsplit] at hle
        rcases le_total ‖c - coeff d p.val‖ ‖coeff d p.val‖ with h | h
        · rw [max_eq_right h] at hle
          exact False.elim (hdp_lt.not_ge hle)
        · rwa [max_eq_left h] at hle
    have htw_d : termWeight r t d = ‖c‖ * ∏ i, t i ^ d i := by
      unfold termWeight
      rw [hnorm_rd]
    have hd_supp : d ∈ r.support := by
      rw [mem_support_iff]
      intro h0
      unfold termWeight at htw_d
      rw [h0, norm_zero, zero_mul] at htw_d
      exact hpos_val.ne htw_d
    obtain ⟨d', _, hd'_ne, hd'_le⟩ := ht.2 r hr_ker d hd_supp (htw_d.symm ▸ hpos_val)
    have htw_d' : termWeight r t d' = termWeight p.val t d' := by
      unfold termWeight
      have hc0 : coeff d' (monomial d c) = 0 := by
        rw [coeff_monomial, if_neg hd'_ne.symm]
      have hcr : coeff d' r = -coeff d' p.val := by
        simp [r, hc0]
      rw [hcr, norm_neg]
    have hlt_d' : termWeight r t d' < termWeight r t d := by
      rw [htw_d', htw_d]
      exact (term_le ht.1 p.val d').trans_lt hlt
    exact hlt_d'.not_ge hd'_le

/-! ## Step 3: Smoothing and single-product lift to `BerkovichPlane K` -/

/-- Reverse inclusion of H1: every `t ∈ tropicalization e` lifts to a `BerkovichPlane K`. -/
theorem liftPoint [IsUltrametricDist K]
    (e : AffineEmbedding K) {t : Fin e.m → ℝ} (ht : t ∈ tropicalization e) :
    ∃ x : BerkovichPlane K, ∀ i : Fin e.m, x.seminorm (e.coord i) = t i := by
  let q := quotientSN e ht.1
  have hq_na : IsNonarchimedean q := cost_isNonarchimedean e ht.1
  have hq_one : q 1 = 1 := by
    have h := costMono e ht 0 1
    simpa [q] using h
  let ρ : RingSeminorm (PlaneRing K) := smoothingSeminorm q hq_one.le hq_na
  have hρ_pm : IsPowMul ρ := isPowMul_smoothingFun q hq_one.le
  have hρ_monomial : ∀ (d : Fin e.m →₀ ℕ) (c : K),
      ρ (aeval e.coord (monomial d c)) = ‖c‖ * ∏ i, t i ^ d i := by
    intro d c
    change smoothingFun q (aeval e.coord (monomial d c)) = _
    rw [smoothingFun_of_powMul q hq_one.le]
    · exact costMono e ht d c
    · intro n _
      rw [← map_pow, monomial_pow,
        costMono e ht (n • d) (c ^ n),
        costMono e ht d c, norm_pow, mul_pow]
      congr 1
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      change t i ^ (n * d i) = (t i ^ d i) ^ n
      rw [mul_comm, pow_mul]
  have hρ_one : ρ 1 = 1 := by
    have h := hρ_monomial 0 1
    simpa using h
  have hρ_C : ∀ a : K, ρ (C a) = ‖a‖ := by
    intro a
    have h := hρ_monomial 0 a
    simpa [monomial_zero'] using h
  have hρ_coord : ∀ i : Fin e.m, ρ (e.coord i) = t i := by
    intro i
    have h := hρ_monomial (Finsupp.single i 1) 1
    have heval : aeval e.coord (monomial (Finsupp.single i 1) (1 : K)) =
        e.coord i := by
      change aeval e.coord (X i) = e.coord i
      simp
    rw [heval, norm_one, one_mul] at h
    have hprod : ∏ j : Fin e.m, t j ^ (Finsupp.single i 1 : Fin e.m →₀ ℕ) j = t i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Finsupp.single_eq_of_ne hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rwa [hprod] at h
  -- Define x₀ as the product of e.coord i over all i with t i > 0.
  let posIdx : Finset (Fin e.m) := Finset.univ.filter fun i => 0 < t i
  let d₀ : Fin e.m →₀ ℕ := ∑ i ∈ posIdx, Finsupp.single i 1
  have hd₀_apply : ∀ i : Fin e.m, d₀ i = if i ∈ posIdx then 1 else 0 := by
    intro i
    simp [d₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
  let x₀ : PlaneRing K := aeval (R := K) e.coord (monomial d₀ (1 : K))
  have hx₀_eq : x₀ = ∏ i ∈ posIdx, e.coord i := by
    have hmon_prod : ∀ s : Finset (Fin e.m),
        monomial (∑ i ∈ s, Finsupp.single i 1) (1 : K) =
          ∏ i ∈ s, X i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
        change monomial (Finsupp.single a 1 + ∑ i ∈ s, Finsupp.single i 1) (1 : K) =
          monomial (Finsupp.single a 1) (1 : K) *
            monomial (∑ i ∈ s, Finsupp.single i 1) (1 : K)
        rw [monomial_mul, one_mul]
    change aeval e.coord (monomial d₀ (1 : K)) = _
    rw [show d₀ = ∑ i ∈ posIdx, Finsupp.single i 1 from rfl, hmon_prod posIdx, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hρ_x0 : ρ x₀ = ∏ i ∈ posIdx, t i := by
    have h1 : ρ x₀ = ‖(1 : K)‖ * ∏ i, t i ^ d₀ i := hρ_monomial d₀ 1
    rw [h1, norm_one, one_mul]
    rw [← Finset.prod_subset (Finset.subset_univ posIdx)]
    · refine Finset.prod_congr rfl fun i hi => by simp [hd₀_apply, hi]
    · intro i _ hi
      simp [hd₀_apply, hi]
  have hρ_x0_pos : 0 < ρ x₀ := by
    rw [hρ_x0]
    exact Finset.prod_pos fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨α, hα_le, hα_x0⟩ := exists_mulRingSeminorm_le_and_eq ρ hρ_one hρ_pm hρ_x0_pos.ne'
  have hα_coord : ∀ i : Fin e.m, α (e.coord i) = t i := by
    intro i
    have hle : α (e.coord i) ≤ t i := (hα_le (e.coord i)).trans_eq (hρ_coord i)
    by_cases hi : i ∈ posIdx
    · refine le_antisymm hle ?_
      by_contra hlt
      push Not at hlt
      have hprod_eq : ∏ j ∈ posIdx, α (e.coord j) = ∏ j ∈ posIdx, t j := by
        rw [← map_prod, ← hx₀_eq, hα_x0, hρ_x0]
      have hrest_pos : 0 < ∏ j ∈ posIdx.erase i, t j :=
        Finset.prod_pos fun j hj => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      have hrest_le : ∏ j ∈ posIdx.erase i, α (e.coord j) ≤ ∏ j ∈ posIdx.erase i, t j :=
        Finset.prod_le_prod (fun j _ => apply_nonneg α _)
          (fun j _ => (hα_le (e.coord j)).trans_eq (hρ_coord j))
      have hstrict : ∏ j ∈ posIdx, α (e.coord j) < ∏ j ∈ posIdx, t j := by
        rw [← Finset.mul_prod_erase posIdx _ hi, ← Finset.mul_prod_erase posIdx _ hi]
        calc
          α (e.coord i) * ∏ j ∈ posIdx.erase i, α (e.coord j)
              ≤ α (e.coord i) * ∏ j ∈ posIdx.erase i, t j :=
                mul_le_mul_of_nonneg_left hrest_le (apply_nonneg α _)
          _ < t i * ∏ j ∈ posIdx.erase i, t j :=
                mul_lt_mul_of_pos_right hlt hrest_pos
      exact hstrict.ne hprod_eq
    · have hti0 : t i = 0 := by
        have hnotpos : ¬ 0 < t i := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        exact le_antisymm (not_lt.mp hnotpos) (ht.1 i)
      exact le_antisymm hle (by rw [hti0]; exact apply_nonneg α _)
  have hα_ext : ∀ a : K, α (C a) = ‖a‖ := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · refine le_antisymm ((hα_le _).trans_eq (hρ_C a)) ?_
      have hinv : α (C a⁻¹) ≤ ‖a‖⁻¹ := by
        simpa [norm_inv] using (hα_le (C a⁻¹)).trans_eq (hρ_C a⁻¹)
      have hone : (1 : ℝ) ≤ α (C a) * ‖a‖⁻¹ := by
        calc
          (1 : ℝ) = α 1 := (map_one α).symm
          _ = α (C a * C a⁻¹) := by
            rw [← C_mul, mul_inv_cancel₀ ha, C_1]
          _ = α (C a) * α (C a⁻¹) := map_mul α _ _
          _ ≤ α (C a) * ‖a‖⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (apply_nonneg α _)
      have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hmul := mul_le_mul_of_nonneg_right hone hna.le
      rw [one_mul, mul_assoc, inv_mul_cancel₀ hna.ne', mul_one] at hmul
      exact hmul
  exact ⟨⟨α, hα_ext⟩, hα_coord⟩

/-! ## Step 4: Forward inclusion (`range ⊆ tropicalization`) -/

private lemma sumBound {R ι : Type*} [CommRing R]
    (f : MulRingSeminorm R) (s : Finset ι) (g : ι → R) :
    f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add f _ _).trans (add_le_add le_rfl ih)

/-- Every point of `BerkovichPlane K` over an ultrametric normed field is nonarchimedean. -/
theorem ultra [IsUltrametricDist K] (x : BerkovichPlane K) :
    IsNonarchimedean x.seminorm := by
  intro a b
  let M := max (x.seminorm a) (x.seminorm b)
  by_contra hlt
  push Not at hlt
  have hMpos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) (le_max_of_le_left (apply_nonneg x.seminorm a))
    have ha0 : x.seminorm a = 0 := le_antisymm ((le_max_left _ _).trans_eq hM0) (apply_nonneg _ _)
    have hb0 : x.seminorm b = 0 := le_antisymm ((le_max_right _ _).trans_eq hM0) (apply_nonneg _ _)
    have hab0 : x.seminorm (a + b) ≤ 0 := (map_add_le_add x.seminorm a b).trans (by simp [ha0, hb0])
    linarith
  have hnat : ∀ n : ℕ, x.seminorm (n : PlaneRing K) ≤ 1 := by
    intro n
    have hC : (n : PlaneRing K) = C (n : K) := by simp
    rw [hC, x.extends_norm]
    exact IsUltrametricDist.norm_natCast_le_one K n
  have hpow_le : ∀ n : ℕ, x.seminorm (a + b) ^ n ≤ ((n : ℝ) + 1) * M ^ n := by
    intro n
    calc
      x.seminorm (a + b) ^ n = x.seminorm ((a + b) ^ n) := (map_pow x.seminorm (a + b) n).symm
      _ = x.seminorm (∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : PlaneRing K)) := by
        rw [add_pow]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            x.seminorm (a ^ k * b ^ (n - k) * (n.choose k : PlaneRing K)) :=
        sumBound x.seminorm _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), M ^ n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [map_mul, map_mul, map_pow, map_pow]
        calc
          x.seminorm a ^ k * x.seminorm b ^ (n - k) * x.seminorm (n.choose k : PlaneRing K)
              ≤ x.seminorm a ^ k * x.seminorm b ^ (n - k) * 1 :=
                mul_le_mul_of_nonneg_left (hnat _)
                  (mul_nonneg (pow_nonneg (apply_nonneg _ _) _) (pow_nonneg (apply_nonneg _ _) _))
          _ = x.seminorm a ^ k * x.seminorm b ^ (n - k) := mul_one _
          _ ≤ M ^ k * M ^ (n - k) :=
                mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) k)
                  (pow_le_pow_left₀ (apply_nonneg _ _) (le_max_right _ _) (n - k))
                  (pow_nonneg (apply_nonneg _ _) _) (pow_nonneg hMpos.le _)
          _ = M ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = ((n : ℝ) + 1) * M ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  let r := x.seminorm (a + b) / M
  have hr : 1 < r := (one_lt_div hMpos).mpr hlt
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 1) / r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have htend2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / r ^ n) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hr
    have hadd := htend.add hinv
    rw [add_zero] at hadd
    refine hadd.congr fun n => ?_
    simp [add_div]
  have hge1 : ∀ n : ℕ, 1 ≤ ((n : ℝ) + 1) / r ^ n := by
    intro n
    have hrn_pos : 0 < r ^ n := pow_pos (zero_lt_one.trans hr) n
    rw [le_div_iff₀ hrn_pos, one_mul]
    have h1 := hpow_le n
    have hMn_pos : 0 < M ^ n := pow_pos hMpos n
    rw [div_pow, div_le_iff₀ hMn_pos]
    exact h1
  have h01 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto htend2 (Filter.Eventually.of_forall hge1)
  linarith

/-- Forward inclusion of H1: evaluating a `BerkovichPlane K` point on `e.coord` lands in `tropicalization e`. -/
theorem evalTrop [IsUltrametricDist K]
    (e : AffineEmbedding K) (x : BerkovichPlane K) :
    (fun i => x.seminorm (e.coord i)) ∈ tropicalization e := by
  refine ⟨fun i => apply_nonneg x.seminorm (e.coord i), ?_⟩
  intro p hp d hd hpos
  by_contra hno
  push Not at hno
  have hsum : aeval e.coord p =
      ∑ d' ∈ p.support, C (coeff d' p) * ∏ i, e.coord i ^ d' i := by
    rw [aeval_def, eval₂_eq']
    rfl
  have hterm : ∀ d' : Fin e.m →₀ ℕ,
      x.seminorm (C (coeff d' p) * ∏ i, e.coord i ^ d' i) =
        termWeight p (fun i => x.seminorm (e.coord i)) d' := by
    intro d'
    rw [map_mul, x.extends_norm, map_prod]
    simp [termWeight, map_pow]
  have hdom : ∀ d' ∈ p.support, d' ≠ d →
      x.seminorm (C (coeff d' p) * ∏ i, e.coord i ^ d' i) <
        x.seminorm (C (coeff d p) * ∏ i, e.coord i ^ d i) := by
    intro d' hd' hne
    rw [hterm d', hterm d]
    exact hno d' hd' hne
  have heq := IsNonarchimedean.apply_sum_eq_of_lt (ultra x)
    (fun a => (map_neg_eq_map x.seminorm a).symm) hd hdom
  rw [← hsum, hp, map_zero, hterm d] at heq
  exact hpos.ne heq

/-! ## Step 5: Exact H1 theorem (first conjunct of `OMA.S_mo_32930.main`) -/

/-- **H1 (First conjunct of `OMA.S_mo_32930.main`)**:
Each tropicalization is exactly the image of the Berkovich plane under coordinate evaluation. -/
theorem h1_range_eq_tropicalization :
    ∀ (K : Type u) [NormedField K] [CompleteSpace K] [IsUltrametricDist K],
      ∀ e : AffineEmbedding K,
        Set.range (fun x : BerkovichPlane K => fun i => x.seminorm (e.coord i)) =
          tropicalization e := by
  intro K _ _ _ e
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact evalTrop e x
  · intro ht
    obtain ⟨x, hx⟩ := liftPoint e ht
    exact ⟨x, funext hx⟩

end OMA.S_mo_32930
end

noncomputable section
open scoped Classical
open Finset
namespace WeightedLeaders

variable {N K : Type*} [LinearOrder N] [NormedField K]

def Peak (f : N → ℝ) (i : N) : Prop :=
  0 < f i ∧ (∀ j, f j ≤ f i) ∧ ∀ j, i < j → f j < f i

def wt (q : N → ℝ) (v : N → K) (i : N) : ℝ := ‖v i‖ * q i

def Wins (q : N → ℝ) (v : N → K) (i : N) : Prop :=
  0 < wt q v i ∧ ∀ j, j ≠ i → wt q v j < wt q v i

def pivots (V : Submodule K (N → K)) (q : N → ℝ) : Set N :=
  {i | ∃ v : V, Peak (wt q v.val) i}

def restrictTo (V : Submodule K (N → K)) (D : Set N) : V →ₗ[K] (D → K) where
  toFun v i := v.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype N] {V : Submodule K (N → K)} {q : N → ℝ}

lemma peak_exists (f : N → ℝ) {a : N} (ha : 0 < f a) : ∃ i, Peak f i := by
  obtain ⟨b, _, hb⟩ := exists_max_image univ f ⟨a, mem_univ _⟩
  let s := univ.filter fun i => f i = f b
  have hs : s.Nonempty := ⟨b, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨i, hi, him⟩ := exists_max_image s id hs
  have he : f i = f b := (mem_filter.mp hi).2
  have hle (j : N) : f j ≤ f i := (hb j (mem_univ _)).trans_eq he.symm
  refine ⟨i, ha.trans_le (hle a), hle, fun j hij => (hle j).lt_of_ne ?_⟩
  intro hj
  exact hij.not_ge (him j (mem_filter.mpr ⟨mem_univ _, hj.trans he⟩))

lemma exists_leader (hq : ∀ i, 0 < q i) {v : V} (hv : v ≠ 0) :
    ∃ i : pivots V q, Peak (wt q v.val) i.val := by
  have hn : ∃ j, v.val j ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (funext h))
  obtain ⟨j, hj⟩ := hn
  obtain ⟨i, hi⟩ := peak_exists (wt q v.val) (a := j)
    (mul_pos (norm_pos_iff.mpr hj) (hq j))
  exact ⟨⟨i, v, hi⟩, hi⟩

lemma restrict_injective (hq : ∀ i, 0 < q i) :
    Function.Injective (restrictTo V (pivots V q)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hn
  obtain ⟨i, hi⟩ := exists_leader hq hn
  have hz : v.val i.val = 0 := congrFun hv i
  exact hi.1.ne' (by simp [wt, hz])

variable [IsUltrametricDist K]

lemma witnesses_independent (hq : ∀ i, 0 < q i) (g : pivots V q → V)
    (hg : ∀ i, Peak (wt q (g i).val) i.val) : LinearIndependent K g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  by_contra ha
  let B (i : pivots V q) := ‖c i‖ * wt q (g i).val i.val
  obtain ⟨k, hk, hle, hlt⟩ := peak_exists B (a := a)
    (mul_pos (norm_pos_iff.mpr ha) (hg a).1)
  let l (i : pivots V q) := c i * (g i).val k.val
  have hw (i) : ‖l i‖ * q k.val = ‖c i‖ * wt q (g i).val k.val := by
    simp only [l, norm_mul, mul_assoc, wt]
  have hdom (j) (_ : j ∈ univ) (hne : j ≠ k) : ‖l j‖ < ‖l k‖ := by
    apply (mul_lt_mul_iff_left₀ (hq k.val)).mp
    rw [hw, hw]
    by_cases hz : c j = 0
    · rw [hz, norm_zero, zero_mul]
      exact hk
    rcases lt_or_gt_of_ne hne with hj | hj
    · exact (mul_lt_mul_of_pos_left ((hg j).2.2 k.val hj)
        (norm_pos_iff.mpr hz)).trans_le (hle j)
    · exact (mul_le_mul_of_nonneg_left ((hg j).2.1 k.val)
        (norm_nonneg _)).trans_lt (hlt j hj)
  have he := IsNonarchimedean.apply_sum_eq_of_lt
    (IsUltrametricDist.isNonarchimedean_norm (R := K)) (fun x => by simp)
    (l := l) (mem_univ k) hdom
  have hz : ∑ j, l j = 0 := by
    have h := congrArg (fun v : V => v.val k.val) hc
    simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, l] using h
  rw [hz, norm_zero] at he
  have hpos : 0 < ‖l k‖ * q k.val := (hw k).symm ▸ hk
  rw [← he, zero_mul] at hpos
  exact lt_irrefl _ hpos

lemma finrank_eq_card (hq : ∀ i, 0 < q i) :
    Module.finrank K V = Fintype.card (pivots V q) := by
  have hp (i : pivots V q) : ∃ v : V, Peak (wt q v.val) i.val := i.property
  choose g hg using hp
  refine le_antisymm ?_ (witnesses_independent hq g hg).fintype_card_le_finrank
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective (restrict_injective (V := V) hq)

theorem restrict_bijective (hq : ∀ i, 0 < q i) :
    Function.Bijective (restrictTo V (pivots V q)) := by
  have hi := restrict_injective (V := V) hq
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_eq_card hq).trans (Module.finrank_fintype_fun_eq_card K).symm)).mp hi⟩

def row (V : Submodule K (N → K)) (hq : ∀ i, 0 < q i) (i : pivots V q) : V :=
  (LinearEquiv.ofBijective _ (restrict_bijective (V := V) hq)).symm (Pi.single i 1)

lemma row_spec (hq : ∀ i, 0 < q i) (i j : pivots V q) :
    (row V hq i).val j.val = if j = i then 1 else 0 := by
  let E := LinearEquiv.ofBijective _ (restrict_bijective (V := V) hq)
  change E (E.symm (Pi.single i 1)) j = _
  rw [E.apply_symm_apply, Pi.single_apply]

lemma row_leads (hq : ∀ i, 0 < q i) (i : pivots V q) :
    Peak (wt q (row V hq i).val) i.val := by
  have hn : row V hq i ≠ 0 := by
    intro he
    have h := row_spec hq i i
    rw [he] at h
    simp at h
  obtain ⟨j, hj⟩ := exists_leader hq hn
  by_cases h : j = i
  · exact h ▸ hj
  exact False.elim (hj.1.ne' (by simp [wt, row_spec hq i j, h]))

lemma wins_row (hq : ∀ i, 0 < q i) {v : V} {i : pivots V q}
    (hv : Wins q v.val i.val) : Wins q (row V hq i).val i.val := by
  let r := row V hq i
  let c := v.val i.val
  let u := v - c • r
  have hc : 0 < ‖c‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hv.1.ne' (by simp [wt, show v.val i.val = 0 from h])
  have hu (j : N) : wt q u.val j < wt q v.val i.val := by
    by_cases hz : u = 0
    · rw [hz]
      simpa [wt] using hv.1
    obtain ⟨k, hk⟩ := exists_leader hq hz
    refine (hk.2.1 j).trans_lt ?_
    by_cases he : k = i
    · subst k
      simpa [wt, u, r, row_spec hq i i, c] using hv.1
    · have hne : k.val ≠ i.val := fun h => he (Subtype.ext h)
      simpa [wt, u, r, row_spec, he] using hv.2 k.val hne
  refine ⟨(row_leads hq i).1, fun j hj => ?_⟩
  have he : c * r.val j = v.val j - u.val j := by
    change c * r.val j = v.val j - (v.val j - c * r.val j)
    rw [sub_sub_cancel]
  have hna : ‖c * r.val j‖ ≤ max ‖v.val j‖ ‖u.val j‖ := by
    rw [he, sub_eq_add_neg]
    simpa using IsUltrametricDist.norm_add_le_max (v.val j) (-u.val j)
  have hlt : ‖c * r.val j‖ * q j < wt q v.val i.val := by
    apply (mul_le_mul_of_nonneg_right hna (hq j).le).trans_lt
    rcases le_total ‖v.val j‖ ‖u.val j‖ with h | h
    · rw [max_eq_right h]
      exact hu j
    · rw [max_eq_left h]
      exact hv.2 j hj
  apply (mul_lt_mul_iff_right₀ hc).mp
  rw [norm_mul, mul_assoc] at hlt
  simpa only [wt, r, row_spec hq i i, if_true, norm_one, one_mul, c] using hlt

theorem winner_iff_row (hq : ∀ i, 0 < q i) :
    (∃ v : V, ∃ i, Wins q v.val i) ↔
      ∃ i : pivots V q, Wins q (row V hq i).val i.val := by
  constructor
  · rintro ⟨v, i, hi⟩
    have hp : Peak (wt q v.val) i := by
      refine ⟨hi.1, fun j => ?_, fun j h => hi.2 j h.ne'⟩
      by_cases h : j = i
      · exact h ▸ le_rfl
      · exact (hi.2 j h).le
    exact ⟨⟨i, v, hp⟩, wins_row hq (v := v) hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨row V hq i, i.val, hi⟩


/-- The coefficient vectors agree across weights as soon as the pivot sets agree. -/
theorem row_eq_of_pivots_eq {q' : N → ℝ} (hq : ∀ i, 0 < q i) (hq' : ∀ i, 0 < q' i)
    (hD : pivots V q = pivots V q') (i : pivots V q) (i' : pivots V q')
    (hi : i.val = i'.val) : row V hq i = row V hq' i' := by
  apply restrict_injective hq
  funext j
  let j' : pivots V q' := ⟨j.val, hD ▸ j.property⟩
  change (row V hq i).val j.val = (row V hq' i').val j'.val
  have he : j = i ↔ j' = i' := by
    rw [Subtype.ext_iff, Subtype.ext_iff, hi]
  rw [row_spec hq i j, row_spec hq' i' j', if_congr he rfl rfl]

/-- Every infinite subfamily can be thinned to force one more common point. -/
lemma thin_family {A B : Type*} (F : Set (Set A)) (slice : B → Set A)
    (hf : ∀ b, (slice b).Finite) (hc : ∀ a, ∃ b, a ∈ slice b)
    (he : ∀ s ∈ F, ∀ t ∈ F, ∀ b, (s ∩ slice b).ncard = (t ∩ slice b).ncard)
    (hF : F.Infinite) :
    ∃ a : A, (∃ t ∈ F, a ∉ t) ∧ {s ∈ F | a ∈ s}.Infinite := by
  classical
  obtain ⟨s, hs, t, ht, hne⟩ := hF.nontrivial
  have hd : ∃ b, s ∩ slice b ≠ t ∩ slice b := by
    by_contra! h
    apply hne
    ext a
    obtain ⟨b, hb⟩ := hc a
    have hh := Set.ext_iff.mp (h b) a
    simpa [hb] using hh
  obtain ⟨b, hb⟩ := hd
  let T := {a ∈ slice b | ∃ v ∈ F, a ∉ v}
  have hT : T.Finite := (hf b).subset (fun _ ha => ha.1)
  by_contra hn
  have hfin : (⋃ a ∈ T, {u ∈ F | a ∈ u}).Finite := by
    apply hT.biUnion
    intro a ha
    by_contra hi
    exact hn ⟨a, ha.2, hi⟩
  apply hF
  apply hfin.subset
  intro u hu
  by_contra hout
  have heq (v : Set A) (hv : v ∈ F) : u ∩ slice b = v ∩ slice b := by
    refine Set.eq_of_subset_of_ncard_le ?_ (he u hu v hv b).ge
      ((hf b).subset Set.inter_subset_right)
    rintro a ⟨hau, hab⟩
    refine ⟨?_, hab⟩
    by_contra hav
    exact hout (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨⟨hab, v, hv, hav⟩, hu, hau⟩⟩)
  exact hb ((heq s hs).symm.trans (heq t ht))

/-- The slices only need to cover the ambient type. No disjointness is needed. -/
theorem finiteSlices {A B : Type*} [Preorder A] [WellQuasiOrderedLE A] (F : Set (Set A))
    (hu : ∀ s ∈ F, IsUpperSet s) (slice : B → Set A)
    (hf : ∀ b, (slice b).Finite) (hc : ∀ a, ∃ b, a ∈ slice b)
    (he : ∀ s ∈ F, ∀ t ∈ F, ∀ b, (s ∩ slice b).ncard = (t ∩ slice b).ncard) :
    F.Finite := by
  classical
  by_contra hF
  let S := {G : Set (Set A) // G ⊆ F ∧ G.Infinite}
  have step (G : S) : ∃ a : A, (∃ t ∈ G.val, a ∉ t) ∧ {s ∈ G.val | a ∈ s}.Infinite :=
    thin_family G.val slice hf hc
      (fun s hs t ht => he s (G.property.1 hs) t (G.property.1 ht)) G.property.2
  choose x hx using step
  let nextG (G : S) : S := ⟨{s ∈ G.val | x G ∈ s},
    fun _ hs => G.property.1 hs.1, (hx G).2⟩
  let G : ℕ → S := Nat.rec ⟨F, Set.Subset.rfl, hF⟩ (fun _ g => nextG g)
  have hanti : Antitone (fun n => (G n).val) :=
    antitone_nat_of_succ_le fun _ _ hs => hs.1
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (fun n => x (G n))
  obtain ⟨t, ht, hnot⟩ := (hx (G n)).1
  have hmem : t ∈ (nextG (G m)).val := hanti (Nat.succ_le_of_lt hmn) ht
  exact hnot (hu t ((G n).property.1 ht) hle hmem.2)

end WeightedLeaders

/-! ## H2 Active Polynomial Coefficient Spaces and Finite Slices -/

namespace OMA.S_mo_32930

open WeightedLeaders MvPolynomial
variable {m : ℕ} {I : Set (Fin m)}
open scoped Filter Topology

universe u

variable {K : Type u} [NormedField K]

/-! ### Section 2.1: Tuple conversion and active/inactive exponent weights -/

/-- The multiplicative coordinate tuple with `exp(-w i)` on `I` and `0` outside `I`. -/
def radii (I : Set (Fin m)) (w : I → ℝ) (i : Fin m) : ℝ :=
  if h : i ∈ I then Real.exp (-w ⟨i, h⟩) else 0

lemma radii_nonneg (I : Set (Fin m)) (w : I → ℝ) (i : Fin m) :
    0 ≤ radii I w i := by
  unfold radii
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma radii_pos_iff (I : Set (Fin m)) (w : I → ℝ) (i : Fin m) :
    i ∈ I ↔ 0 < radii I w i := by
  unfold radii
  by_cases h : i ∈ I
  · simp [h, Real.exp_pos]
  · simp [h]

lemma neg_log_radii (I : Set (Fin m)) (w : I → ℝ) (i : I) :
    -Real.log (radii I w i.val) = w i := by
  simp [radii, i.property, Real.log_exp]

/-- Exact conversion between `logStratum e I` and membership of `radii I w` in `tropicalization e`. -/
theorem mem_logStratum_iff (e : AffineEmbedding K) (I : Set (Fin e.m)) (w : I → ℝ) :
    w ∈ logStratum e I ↔ radii I w ∈ tropicalization e := by
  constructor
  · rintro ⟨t, ht, hpos, hlog⟩
    have heq : t = radii I w := by
      funext i
      unfold radii
      by_cases h : i ∈ I
      · simp only [dif_pos h]
        have hti : 0 < t i := (hpos i).mp h
        rw [hlog ⟨i, h⟩, neg_neg, Real.exp_log hti]
      · simp only [dif_neg h]
        have hle : t i ≤ 0 := not_lt.mp (mt (hpos i).mpr h)
        exact le_antisymm hle (ht.1 i)
    exact heq ▸ ht
  · intro ht
    exact ⟨radii I w, ht, radii_pos_iff I w, fun i => (neg_log_radii I w i).symm⟩

/-- An ambient exponent is active if it vanishes outside `I`. -/
def active (I : Set (Fin m)) (d : Fin m →₀ ℕ) : Prop :=
  ∀ i : Fin m, i ∉ I → d i = 0

/-- Extend an active exponent `a : I → ℕ` by zero to `Fin m →₀ ℕ`. -/
def pad (I : Set (Fin m)) (a : I → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if h : i ∈ I then a ⟨i, h⟩ else 0)

/-- Restrict an ambient exponent to `I`. -/
def trimExp (I : Set (Fin m)) (d : Fin m →₀ ℕ) : I → ℕ :=
  fun i => d i.val

lemma pad_apply (I : Set (Fin m)) (a : I → ℕ) (i : Fin m) :
    pad I a i = if h : i ∈ I then a ⟨i, h⟩ else 0 := rfl

lemma active_pad (I : Set (Fin m)) (a : I → ℕ) :
    active I (pad I a) := by
  intro i hi
  simp [pad_apply, hi]

lemma trimExp_pad (I : Set (Fin m)) (a : I → ℕ) :
    trimExp I (pad I a) = a := by
  funext i
  simp [trimExp, pad_apply, i.property]

lemma pad_trimExp {d : Fin m →₀ ℕ}
    (hd : active I d) : pad I (trimExp I d) = d := by
  ext i
  by_cases h : i ∈ I
  · simp [pad_apply, trimExp, h]
  · simp [pad_apply, h, hd i h]

lemma pad_injective (I : Set (Fin m)) :
    Function.Injective (pad I) := by
  intro a b h
  have := congrArg (trimExp I) h
  simpa only [trimExp_pad] using this

lemma pad_add (I : Set (Fin m)) (a b : I → ℕ) :
    pad I (a + b) = pad I a + pad I b := by
  ext i
  by_cases h : i ∈ I <;> simp [pad_apply, h]

lemma pad_le_iff (I : Set (Fin m)) (a b : I → ℕ) :
    pad I a ≤ pad I b ↔ a ≤ b := by
  constructor
  · intro h i
    have hi := h i.val
    simpa [pad_apply, i.property] using hi
  · intro h i
    by_cases hi : i ∈ I
    · simpa [pad_apply, hi] using h ⟨i, hi⟩
    · simp [pad_apply, hi]


/-- Total degree of an active exponent. -/
def expDeg (a : I → ℕ) : ℕ :=
  ∑ i : I, a i

lemma expDeg_add (a b : I → ℕ) :
    expDeg (a + b) = expDeg a + expDeg b := by
  simp [expDeg, sum_add_distrib]

lemma pad_sum (I : Set (Fin m)) (a : I → ℕ) :
    (pad I a).sum (fun _ k => k) = expDeg a := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  unfold expDeg
  calc
    ∑ i : Fin m, pad I a i
        = ∑ i : Fin m, if h : i ∈ I then a ⟨i, h⟩ else 0 := by
            refine sum_congr rfl fun i _ => ?_
            exact pad_apply I a i
    _ = ∑ i ∈ univ.filter (· ∈ I), (if h : i ∈ I then a ⟨i, h⟩ else 0) := by
            symm
            refine sum_subset (filter_subset _ _) fun i _ hi => ?_
            have hni : i ∉ I := by
              simpa [mem_filter] using hi
            simp [hni]
    _ = ∑ i : I, a i := by
            refine sum_bij (fun i hi => ⟨i, (mem_filter.mp hi).2⟩)
              (fun _ _ => mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun b _ => ⟨b.val, mem_filter.mpr ⟨mem_univ _, b.property⟩, rfl⟩)
              (fun i hi => by simp [(mem_filter.mp hi).2])

/-- Positive exponential weight for an active exponent. -/
def mass (I : Set (Fin m)) (w : I → ℝ) (a : I → ℕ) : ℝ :=
  Real.exp (- ∑ i : I, (a i : ℝ) * w i)

lemma mass_pos (I : Set (Fin m)) (w : I → ℝ) (a : I → ℕ) :
    0 < mass I w a :=
  Real.exp_pos _

lemma mass_add (I : Set (Fin m)) (w : I → ℝ) (a b : I → ℕ) :
    mass I w (a + b) = mass I w a * mass I w b := by
  unfold mass
  rw [← Real.exp_add]
  congr 1
  have hsum : ∑ i : I, ((a + b) i : ℝ) * w i =
      (∑ i : I, (a i : ℝ) * w i) + (∑ i : I, (b i : ℝ) * w i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [Nat.cast_add, add_mul]
  rw [hsum, neg_add]

lemma prod_radii_eq_zero_of_not_active (I : Set (Fin m)) (w : I → ℝ)
    {d : Fin m →₀ ℕ} (hd : ¬ active I d) :
    ∏ i : Fin m, radii I w i ^ d i = 0 := by
  unfold active at hd
  push Not at hd
  obtain ⟨i, hi, hdi⟩ := hd
  refine prod_eq_zero (mem_univ i) ?_
  simp [radii, hi, zero_pow hdi]

lemma termWeight_eq_zero_of_not_active (I : Set (Fin m))
    (p : MvPolynomial (Fin m) K) (w : I → ℝ) {d : Fin m →₀ ℕ} (hd : ¬ active I d) :
    termWeight p (radii I w) d = 0 := by
  unfold termWeight
  rw [prod_radii_eq_zero_of_not_active I w hd, mul_zero]

lemma prod_radii_pad (I : Set (Fin m)) (w : I → ℝ) (a : I → ℕ) :
    ∏ i : Fin m, radii I w i ^ pad I a i = mass I w a := by
  unfold mass
  have h1 : ∏ i : Fin m, radii I w i ^ pad I a i =
      ∏ i ∈ univ.filter (· ∈ I), radii I w i ^ pad I a i := by
    symm
    refine prod_subset (filter_subset _ _) fun i _ hi => ?_
    have hni : i ∉ I := by
      simpa [mem_filter] using hi
    simp [pad_apply, hni]
  rw [h1]
  have h2 : ∏ i ∈ univ.filter (· ∈ I), radii I w i ^ pad I a i =
      ∏ i : I, Real.exp (-((a i : ℝ) * w i)) := by
    refine prod_bij (fun i hi => ⟨i, (mem_filter.mp hi).2⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.val, mem_filter.mpr ⟨mem_univ _, b.property⟩, rfl⟩)
      (fun i hi => ?_)
    have hmi : i ∈ I := (mem_filter.mp hi).2
    simp only [radii, pad_apply, dif_pos hmi, ← Real.exp_nat_mul, mul_neg]
  rw [h2, ← Real.exp_sum, sum_neg_distrib]

lemma termWeight_pad (I : Set (Fin m))
    (p : MvPolynomial (Fin m) K) (w : I → ℝ) (a : I → ℕ) :
    termWeight p (radii I w) (pad I a) =
      ‖coeff (pad I a) p‖ * mass I w a := by
  unfold termWeight
  rw [prod_radii_pad]

/-! ### Section 2.2: Original-degree subspaces `V_d` and lex order -/

/-- Active exponents of total degree at most `d`, ordered lexicographically. -/
abbrev Index (I : Set (Fin m)) (d : ℕ) : Type :=
  {a : Lex (I → ℕ) // expDeg (ofLex a) ≤ d}

noncomputable instance instFintypeIndex (I : Set (Fin m)) (d : ℕ) :
    Fintype (Index I d) := by
  have hfin : Finite (Index I d) := by
    refine Finite.of_injective
      (fun a : Index I d => fun i : I =>
        (⟨ofLex a.val i, Nat.lt_succ_of_le
          ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans a.property)⟩ :
          Fin (d + 1))) ?_
    intro a b h
    apply Subtype.ext
    apply ofLex.injective
    funext i
    exact congrArg Fin.val (congrFun h i)
  exact Fintype.ofFinite _

/-- Relations in `ker (aeval e.coord)` of original total degree at most `d`. -/
def relDeg (e : AffineEmbedding K) (d : ℕ) : Submodule K (MvPolynomial (Fin e.m) K) where
  carrier := {p | aeval e.coord p = 0 ∧ p.totalDegree ≤ d}
  add_mem' {p q} hp hq :=
    ⟨by rw [map_add, hp.1, hq.1, add_zero],
      (totalDegree_add p q).trans (max_le hp.2 hq.2)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c {p} hp :=
    ⟨by rw [map_smul, hp.1, smul_zero],
      (totalDegree_smul_le c p).trans hp.2⟩

/-- Projection of a polynomial onto its active coefficients of degree at most `d`. -/
def coeffMap (I : Set (Fin m)) (d : ℕ) :
    MvPolynomial (Fin m) K →ₗ[K] (Index I d → K) where
  toFun p a := coeff (pad I (ofLex a.val)) p
  map_add' p q := funext fun a => coeff_add _ p q
  map_smul' c p := funext fun a => by simp [coeff_smul]

/-- The finite-dimensional active coefficient space `V_d`. -/
def piece (e : AffineEmbedding K) (I : Set (Fin e.m)) (d : ℕ) :
    Submodule K (Index I d → K) :=
  Submodule.map (coeffMap I d) (relDeg e d)

/-- Active weights on `Index I d`. -/
def degWt (I : Set (Fin m)) (d : ℕ) (w : I → ℝ) (a : Index I d) : ℝ :=
  mass I w (ofLex a.val)

lemma degWt_pos (I : Set (Fin m)) (d : ℕ) (w : I → ℝ) (a : Index I d) :
    0 < degWt I d w a :=
  mass_pos I w (ofLex a.val)

lemma wt_coeffMap (I : Set (Fin m)) (d : ℕ) (w : I → ℝ)
    (p : MvPolynomial (Fin m) K) (a : Index I d) :
    wt (degWt I d w) (coeffMap I d p) a =
      termWeight p (radii I w) (pad I (ofLex a.val)) := by
  simp [wt, degWt, coeffMap, termWeight_pad]

lemma expDeg_le_totalDegree_of_mem_support
    {p : MvPolynomial (Fin m) K} {d0 : Fin m →₀ ℕ}
    (hd0 : d0 ∈ p.support) (hact : active I d0) :
    expDeg (trimExp I d0) ≤ p.totalDegree := by
  have hsum : d0.sum (fun _ k => k) ≤ p.totalDegree :=
    le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) hd0
  simpa only [← pad_sum I (trimExp I d0), pad_trimExp hact] using hsum

/-! ### Section 2.3: Primary acceptance test -/

/-- Exact equivalence between `logStratum e I` and absence of strict winners in all `V_d`. -/
theorem winTest (e : AffineEmbedding K) (I : Set (Fin e.m)) (w : I → ℝ) :
    w ∈ logStratum e I ↔
      ∀ d : ℕ, ¬ ∃ v : piece e I d, ∃ a : Index I d,
        Wins (degWt I d w) v.val a := by
  rw [mem_logStratum_iff]
  constructor
  · rintro ht d ⟨v, a, ha⟩
    obtain ⟨p, hp, hpv⟩ := v.property
    let da := pad I (ofLex a.val)
    have hwt_a : wt (degWt I d w) v.val a = termWeight p (radii I w) da := by
      rw [← hpv, wt_coeffMap]
    have hpos : 0 < termWeight p (radii I w) da := hwt_a ▸ ha.1
    have hda_supp : da ∈ p.support := by
      rw [mem_support_iff]
      intro hc
      have : termWeight p (radii I w) da = 0 := by simp [termWeight, hc]
      exact hpos.ne' this
    obtain ⟨d', hd'_supp, hd'_ne, hd'_le⟩ := ht.2 p hp.1 da hda_supp hpos
    have hd'_pos : 0 < termWeight p (radii I w) d' := hpos.trans_le hd'_le
    have hd'_act : active I d' := by
      by_contra hna
      exact hd'_pos.ne' (termWeight_eq_zero_of_not_active I p w hna)
    have hd'_deg : expDeg (trimExp I d') ≤ d :=
      (expDeg_le_totalDegree_of_mem_support hd'_supp hd'_act).trans hp.2
    let a' : Index I d := ⟨toLex (trimExp I d'), hd'_deg⟩
    have ha'_ne : a' ≠ a := by
      intro heq
      apply hd'_ne
      have hval : trimExp I d' = ofLex a.val := by
        have := congrArg (fun x : Index I d => ofLex x.val) heq
        simpa [a'] using this
      calc
        d' = pad I (trimExp I d') := (pad_trimExp hd'_act).symm
        _ = da := by rw [hval]
    have hwt_a' : wt (degWt I d w) v.val a' = termWeight p (radii I w) d' := by
      rw [← hpv, wt_coeffMap]
      change termWeight p (radii I w) (pad I (trimExp I d')) = _
      rw [pad_trimExp hd'_act]
    exact (ha.2 a' ha'_ne).not_ge (hwt_a ▸ hwt_a' ▸ hd'_le)
  · intro hno
    refine ⟨radii_nonneg I w, ?_⟩
    intro p hp d0 hd0_supp hpos
    have hd0_act : active I d0 := by
      by_contra hna
      exact hpos.ne' (termWeight_eq_zero_of_not_active I p w hna)
    let d := p.totalDegree
    have hp_mem : p ∈ relDeg e d := ⟨hp, le_rfl⟩
    let v : piece e I d := ⟨coeffMap I d p, ⟨p, hp_mem, rfl⟩⟩
    let a : Index I d := ⟨toLex (trimExp I d0),
      expDeg_le_totalDegree_of_mem_support hd0_supp hd0_act⟩
    have hwt_a : wt (degWt I d w) v.val a = termWeight p (radii I w) d0 := by
      change wt (degWt I d w) (coeffMap I d p) a = _
      rw [wt_coeffMap]
      change termWeight p (radii I w) (pad I (trimExp I d0)) = _
      rw [pad_trimExp hd0_act]
    have hnw : ¬ Wins (degWt I d w) v.val a := fun hw => hno d ⟨v, a, hw⟩
    unfold Wins at hnw
    push Not at hnw
    obtain ⟨a', ha'_ne, ha'_le⟩ := hnw (hwt_a.symm ▸ hpos)
    let d' := pad I (ofLex a'.val)
    have hwt_a' : wt (degWt I d w) v.val a' = termWeight p (radii I w) d' := by
      change wt (degWt I d w) (coeffMap I d p) a' = _
      rw [wt_coeffMap]
    have hd'_le : termWeight p (radii I w) d0 ≤ termWeight p (radii I w) d' :=
      hwt_a ▸ hwt_a' ▸ ha'_le
    have hd'_supp : d' ∈ p.support := by
      rw [mem_support_iff]
      intro hc
      have hzero : termWeight p (radii I w) d' = 0 := by simp [termWeight, hc]
      exact (hpos.trans_le hd'_le).ne' hzero
    have hd'_ne : d' ≠ d0 := by
      intro heq
      apply ha'_ne
      apply Subtype.ext
      apply ofLex.injective
      have h1 : pad I (ofLex a'.val) = pad I (trimExp I d0) := by
        rw [pad_trimExp hd0_act]
        exact heq
      simpa [a] using pad_injective I h1
    exact ⟨d', hd'_supp, hd'_ne, hd'_le⟩

/-- Reduced-row version of the exact equivalence, via `WeightedLeaders.winner_iff_row`. -/
theorem rowTest [IsUltrametricDist K]
    (e : AffineEmbedding K) (I : Set (Fin e.m)) (w : I → ℝ) :
    w ∈ logStratum e I ↔
      ∀ d : ℕ, ¬ ∃ i : pivots (piece e I d) (degWt I d w),
        Wins (degWt I d w) (row (piece e I d) (degWt_pos I d w) i).val i.val := by
  rw [winTest]
  refine forall_congr' fun d => not_congr ?_
  exact winner_iff_row (V := piece e I d) (degWt_pos I d w)

/-! ### Section 3: Slack encoding, upper closure, slice counts, and finiteness -/

/-- Total degree associated with an exponent-slack pair `(a, s)`. -/
def grade (x : (I → ℕ) × ℕ) : ℕ :=
  expDeg x.1 + x.2

/-- Degree-`d` slice in `(I → ℕ) × ℕ`. -/
def sliceDeg (I : Set (Fin m)) (d : ℕ) : Set ((I → ℕ) × ℕ) :=
  {x | grade x = d}

/-- Map an active exponent of degree `≤ d` to `(a, d - |a|)`. -/
def toPair {d : ℕ} (a : Index I d) : (I → ℕ) × ℕ :=
  (ofLex a.val, d - expDeg (ofLex a.val))

/-- View a pair `(a, s)` as an active exponent in degree `|a| + s`. -/
def ofPair (x : (I → ℕ) × ℕ) : Index I (grade x) :=
  ⟨toLex x.1, Nat.le_add_right _ _⟩

/-- The upper set `U(w) ⊆ (I → ℕ) × ℕ` of all attainable leaders across degrees. -/
def diagram (e : AffineEmbedding K) (I : Set (Fin e.m)) (w : I → ℝ) :
    Set ((I → ℕ) × ℕ) :=
  {x | ofPair x ∈ pivots (piece e I (grade x)) (degWt I (grade x) w)}

lemma lex_add_lt_add_right {a c : I → ℕ} (b : I → ℕ)
    (h : toLex (a + b) < toLex (c + b)) : toLex a < toLex c := by
  rcases h with ⟨i, hlt, hlt_i⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · have hEq : a j + b j = c j + b j := hlt j hj
    exact Nat.add_right_cancel hEq
  · exact Nat.lt_of_add_lt_add_right hlt_i

/-- `U(w)` is upward closed for the pointwise order on `(I → ℕ) × ℕ`. -/
theorem isUpperSet_diagram (e : AffineEmbedding K) (I : Set (Fin e.m)) (w : I → ℝ) :
    IsUpperSet (diagram e I w) := by
  intro x y hxy hx
  rcases hx with ⟨v₁, hv₁⟩
  obtain ⟨p, hp, hpv₁⟩ := v₁.property
  let b : I → ℕ := fun i => y.1 i - x.1 i
  let r : ℕ := y.2 - x.2
  have hy1 : y.1 = x.1 + b := by
    funext i
    exact (Nat.add_sub_of_le (hxy.1 i)).symm
  have hy2 : y.2 = x.2 + r := (Nat.add_sub_of_le hxy.2).symm
  have hdeg : grade y = grade x + expDeg b + r := by
    unfold grade
    rw [hy1, hy2, expDeg_add]
    omega
  let q : MvPolynomial (Fin e.m) K := monomial (pad I b) 1 * p
  have hq_ker : aeval e.coord q = 0 := by
    rw [map_mul, hp.1, mul_zero]
  have hq_deg : q.totalDegree ≤ grade y := by
    calc
      q.totalDegree
          ≤ (monomial (pad I b) (1 : K)).totalDegree + p.totalDegree :=
            totalDegree_mul _ _
      _ ≤ (pad I b).sum (fun _ k => k) + grade x :=
            Nat.add_le_add (totalDegree_monomial_le _ _) hp.2
      _ = expDeg b + grade x := by rw [pad_sum]
      _ ≤ grade y := by omega
  let v₂ : piece e I (grade y) := ⟨coeffMap I (grade y) q, ⟨q, ⟨hq_ker, hq_deg⟩, rfl⟩⟩
  refine ⟨v₂, ?_⟩
  have hwt_y : wt (degWt I (grade y) w) v₂.val (ofPair y) =
      mass I w b * wt (degWt I (grade x) w) v₁.val (ofPair x) := by
    have hcoeff : v₂.val (ofPair y) = v₁.val (ofPair x) := by
      rw [← hpv₁]
      change coeff (pad I y.1) (monomial (pad I b) 1 * p) =
        coeff (pad I x.1) p
      rw [hy1, add_comm, pad_add, coeff_monomial_mul, one_mul]
    rw [wt, wt, hcoeff]
    simp only [degWt, ofPair, ofLex_toLex, hy1, mass_add]
    ring
  have hpos_y : 0 < wt (degWt I (grade y) w) v₂.val (ofPair y) := by
    rw [hwt_y]
    exact mul_pos (mass_pos I w b) hv₁.1
  have hbound : ∀ c : Index I (grade y),
      wt (degWt I (grade y) w) v₂.val c ≤ wt (degWt I (grade y) w) v₂.val (ofPair y) ∧
        (ofPair y < c →
          wt (degWt I (grade y) w) v₂.val c < wt (degWt I (grade y) w) v₂.val (ofPair y)) := by
    intro c
    by_cases hbc : b ≤ ofLex c.val
    · let c₀ : I → ℕ := fun i => ofLex c.val i - b i
      have hc_eq : ofLex c.val = c₀ + b := by
        funext i
        exact (Nat.sub_add_cancel (hbc i)).symm
      have hcoeff_c : v₂.val c = coeff (pad I c₀) p := by
        change coeff (pad I (ofLex c.val))
          (monomial (pad I b) 1 * p) = _
        rw [hc_eq, add_comm, pad_add, coeff_monomial_mul, one_mul]
      by_cases hc₀_deg : expDeg c₀ ≤ grade x
      · let c' : Index I (grade x) := ⟨toLex c₀, hc₀_deg⟩
        have hwt_c : wt (degWt I (grade y) w) v₂.val c =
            mass I w b * wt (degWt I (grade x) w) v₁.val c' := by
          have hv1c : v₁.val c' = coeff (pad I c₀) p := by
            rw [← hpv₁]
            rfl
          simp only [wt, degWt, hcoeff_c, hv1c, hc_eq, mass_add, c', ofLex_toLex]
          ring
        refine ⟨?_, ?_⟩
        · rw [hwt_c, hwt_y]
          exact mul_le_mul_of_nonneg_left (hv₁.2.1 c') (mass_pos I w b).le
        · intro hlt
          rw [hwt_c, hwt_y]
          have hlt' : ofPair x < c' := by
            change toLex x.1 < toLex c₀
            apply lex_add_lt_add_right b
            have h1 : toLex (x.1 + b) = (ofPair y).val := by simp [ofPair, hy1]
            have h2 : toLex (c₀ + b) = c.val := by
              apply ofLex.injective
              simpa using hc_eq.symm
            rw [h1, h2]
            exact hlt
          exact mul_lt_mul_of_pos_left (hv₁.2.2 c' hlt') (mass_pos I w b)
      · have hzero : coeff (pad I c₀) p = 0 := by
          by_contra hne
          have hsupp : pad I c₀ ∈ p.support := mem_support_iff.mpr hne
          have hle := expDeg_le_totalDegree_of_mem_support hsupp (active_pad I c₀)
          rw [trimExp_pad] at hle
          exact hc₀_deg (hle.trans hp.2)
        have hwt0 : wt (degWt I (grade y) w) v₂.val c = 0 := by
          simp [wt, hcoeff_c, hzero]
        exact ⟨hwt0.symm ▸ hpos_y.le, fun _ => hwt0.symm ▸ hpos_y⟩
    · have hnotle : ¬ (pad I b ≤ pad I (ofLex c.val)) := by
        rwa [pad_le_iff]
      have hzero : v₂.val c = 0 := by
        change coeff (pad I (ofLex c.val))
          (monomial (pad I b) 1 * p) = 0
        rw [coeff_monomial_mul', if_neg hnotle]
      have hwt0 : wt (degWt I (grade y) w) v₂.val c = 0 := by
        simp [wt, hzero]
      exact ⟨hwt0.symm ▸ hpos_y.le, fun _ => hwt0.symm ▸ hpos_y⟩
  exact ⟨hpos_y, fun c => (hbound c).1, fun c hlt => (hbound c).2 hlt⟩

lemma finite_sliceDeg (I : Set (Fin m)) (d : ℕ) : (sliceDeg I d).Finite := by
  have hsub : sliceDeg I d ⊆ Set.range (toPair (I := I) (d := d)) := by
    intro x hx
    have hle : expDeg x.1 ≤ d := by
      have : expDeg x.1 + x.2 = d := hx
      omega
    refine ⟨⟨toLex x.1, hle⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change d - expDeg x.1 = x.2
      have : expDeg x.1 + x.2 = d := hx
      omega
  exact (Set.finite_range _).subset hsub

lemma mem_sliceDeg_grade (I : Set (Fin m)) (x : (I → ℕ) × ℕ) :
    x ∈ sliceDeg I (grade x) := rfl

lemma toPair_injective (I : Set (Fin m)) (d : ℕ) :
    Function.Injective (toPair (I := I) (d := d)) := by
  intro a b h
  apply Subtype.ext
  apply ofLex.injective
  exact congrArg Prod.fst h

lemma diagram_inter_sliceDeg (e : AffineEmbedding K) (I : Set (Fin e.m)) (w : I → ℝ) (d : ℕ) :
    diagram e I w ∩ sliceDeg I d =
      toPair '' pivots (piece e I d) (degWt I d w) := by
  ext x
  constructor
  · rintro ⟨hx, hxd⟩
    have hle : expDeg x.1 ≤ d := by
      have : expDeg x.1 + x.2 = d := hxd
      omega
    refine ⟨⟨toLex x.1, hle⟩, ?_, ?_⟩
    · change grade x = d at hxd
      subst hxd
      exact hx
    · apply Prod.ext
      · rfl
      · change d - expDeg x.1 = x.2
        have : expDeg x.1 + x.2 = d := hxd
        omega
  · rintro ⟨a, ha, rfl⟩
    have hdeg : grade (toPair a) = d := by
      unfold grade toPair
      exact Nat.add_sub_of_le a.property
    refine ⟨?_, hdeg⟩
    change ofPair (toPair a) ∈ pivots (piece e I (grade (toPair a)))
      (degWt I (grade (toPair a)) w)
    have hcast : ∀ (d' : ℕ) (hd : d' = d) (a' : Index I d'),
        ofLex a'.val = ofLex a.val →
        a' ∈ pivots (piece e I d') (degWt I d' w) := by
      rintro d' rfl a' ha'
      have heq : a' = a := Subtype.ext (ofLex.injective ha')
      exact heq ▸ ha
    exact hcast (grade (toPair a)) hdeg (ofPair (toPair a)) rfl

/-- Each finite degree slice of `U(w)` has size `finrank K (piece e I d)`, independent of `w`. -/
theorem ncard_diagram_inter_sliceDeg [IsUltrametricDist K]
    (e : AffineEmbedding K) (I : Set (Fin e.m)) (w : I → ℝ) (d : ℕ) :
    (diagram e I w ∩ sliceDeg I d).ncard = Module.finrank K (piece e I d) := by
  rw [diagram_inter_sliceDeg, Set.ncard_image_of_injective _ (toPair_injective I d)]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact (finrank_eq_card (V := piece e I d) (degWt_pos I d w)).symm

/-- Only finitely many upper pivot sets `U(w)` occur as `w` varies over `I → ℝ`. -/
theorem finite_range_diagram [IsUltrametricDist K]
    (e : AffineEmbedding K) (I : Set (Fin e.m)) :
    (Set.range (diagram e I)).Finite := by
  refine finiteSlices (Set.range (diagram e I)) ?_ (sliceDeg I)
    (finite_sliceDeg I) (fun x => ⟨grade x, mem_sliceDeg_grade I x⟩) ?_
  · rintro _ ⟨w, rfl⟩
    exact isUpperSet_diagram e I w
  · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ d
    rw [ncard_diagram_inter_sliceDeg, ncard_diagram_inter_sliceDeg]

/-! ### Section 4: Finite minimal generators, affine arrangement, and constancy on parts -/

/-- Minimal elements of a subset of `(I → ℕ) × ℕ` under the pointwise order. -/
def minElems (U : Set ((I → ℕ) × ℕ)) : Set ((I → ℕ) × ℕ) :=
  {x ∈ U | ∀ y ∈ U, y ≤ x → y = x}

lemma finite_minElems (U : Set ((I → ℕ) × ℕ)) :
    (minElems U).Finite := by
  refine WellQuasiOrderedLE.finite_of_isAntichain ?_
  intro x hx y hy hne hle
  exact hne (hy.2 x hx.1 hle)


lemma exists_minElem_le {U : Set ((I → ℕ) × ℕ)}
    {x : (I → ℕ) × ℕ} (hx : x ∈ U) : ∃ y ∈ minElems U, y ≤ x := by
  obtain ⟨y, hy, h, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) x hx
  exact ⟨y, ⟨h, fun z hz hzy => le_antisymm hzy (hmin hz hzy)⟩, hy⟩

/-- Linear functional `w ↦ ∑ (b i - a i) * w i` for comparing active exponents `a` and `b`. -/
def diffL (I : Set (Fin m)) (a b : I → ℕ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ i : I, ((b i : ℝ) - (a i : ℝ)) * w i
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun i _ => by ring

/-- Affine comparison pair `(L, b)` representing `L w ⋚ b`. -/
abbrev Wall (I : Set (Fin m)) : Type :=
  ((I → ℝ) →ₗ[ℝ] ℝ) × ℝ

/-- Affine comparison pair for coefficients `ca, cb` at active exponents `a, b` (possibly degenerate). -/
def wall (I : Set (Fin m)) (a b : I → ℕ) (ca cb : K) : Wall I :=
  (diffL I a b, Real.log ‖cb‖ - Real.log ‖ca‖)

lemma wt_exp_eq (I : Set (Fin m)) (w : I → ℝ) (a : I → ℕ) {c : K} (hc : c ≠ 0) :
    ‖c‖ * mass I w a = Real.exp (Real.log ‖c‖ - ∑ i : I, (a i : ℝ) * w i) := by
  unfold mass
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr hc)]

lemma score_lt (I : Set (Fin m)) (w : I → ℝ) (a b : I → ℕ)
    {ca cb : K} (ha : ca ≠ 0) (hb : cb ≠ 0) :
    ‖ca‖ * mass I w a < ‖cb‖ * mass I w b ↔
      diffL I a b w < Real.log ‖cb‖ - Real.log ‖ca‖ := by
  rw [wt_exp_eq I w a ha, wt_exp_eq I w b hb, Real.exp_lt_exp]
  simp only [diffL, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, sum_sub_distrib]
  constructor <;> intro h <;> linarith

lemma score_le (I : Set (Fin m)) (w : I → ℝ) (a b : I → ℕ)
    {ca cb : K} (ha : ca ≠ 0) (hb : cb ≠ 0) :
    ‖ca‖ * mass I w a ≤ ‖cb‖ * mass I w b ↔
      diffL I a b w ≤ Real.log ‖cb‖ - Real.log ‖ca‖ := by
  rw [wt_exp_eq I w a ha, wt_exp_eq I w b hb, Real.exp_le_exp]
  simp only [diffL, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, sum_sub_distrib]
  constructor <;> intro h <;> linarith

lemma score_eq (I : Set (Fin m)) (w : I → ℝ) (a b : I → ℕ)
    {ca cb : K} (ha : ca ≠ 0) (hb : cb ≠ 0) :
    ‖ca‖ * mass I w a = ‖cb‖ * mass I w b ↔
      diffL I a b w = Real.log ‖cb‖ - Real.log ‖ca‖ := by
  rw [wt_exp_eq I w a ha, wt_exp_eq I w b hb, Real.exp_eq_exp]
  simp only [diffL, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, sum_sub_distrib]
  constructor <;> intro h <;> linarith


lemma finite_ordering : Finite Ordering := by
  refine Finite.of_injective (fun o : Ordering => match o with
    | Ordering.lt => (0 : Fin 3)
    | Ordering.eq => 1
    | Ordering.gt => 2) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- The sign vector of `w` with respect to a finite hyperplane arrangement `H`. -/
def signVec (H : Finset (Wall I)) (w : I → ℝ) :
    H → Ordering :=
  fun h => compare (h.val.1 w) h.val.2

/-- The relatively open sign part corresponding to `σ : H → Ordering`. -/
def part (H : Finset (Wall I)) (σ : H → Ordering) :
    Set (I → ℝ) :=
  {w | ∀ h : H, compare (h.val.1 w) h.val.2 = σ h}

/-- Weakened comparison condition for the closure of a sign part. -/
def closedCond (o : Ordering) (x y : ℝ) : Prop :=
  match o with
  | Ordering.lt => x ≤ y
  | Ordering.eq => x = y
  | Ordering.gt => y ≤ x

/-- The closed half-space cell corresponding to `σ : H → Ordering`. -/
def cell (H : Finset (Wall I)) (σ : H → Ordering) :
    Set (I → ℝ) :=
  {w | ∀ h : H, closedCond (σ h) (h.val.1 w) h.val.2}

lemma mem_part_self (H : Finset (Wall I)) (w : I → ℝ) :
    w ∈ part H (signVec H w) :=
  fun _ => rfl

lemma part_subset_cell (H : Finset (Wall I))
    (σ : H → Ordering) : part H σ ⊆ cell H σ := by
  intro w hw h
  have hh := hw h
  cases hσ : σ h with
  | lt =>
    rw [hσ] at hh
    exact (compare_lt_iff_lt.mp hh).le
  | eq =>
    rw [hσ] at hh
    exact compare_eq_iff_eq.mp hh
  | gt =>
    rw [hσ] at hh
    exact (compare_gt_iff_gt.mp hh).le

/-- Segment extension inside a sign part: if `x, y ∈ part H σ`, then
`x + ε • (x - y) ∈ part H σ` for some `ε > 0`. -/
lemma exists_pos_extension (H : Finset (Wall I))
    (σ : H → Ordering) {x y : I → ℝ} (hx : x ∈ part H σ) (hy : y ∈ part H σ) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ part H σ := by
  have hall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ h : H, compare (h.val.1 (x + ε • (x-y))) h.val.2 = σ h := by
    refine Filter.eventually_all.mpr fun h => ?_
    have a := hx h
    have b := hy h
    have ht : Filter.Tendsto (fun ε : ℝ => h.val.1 (x + ε • (x-y)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (h.val.1 x)) := by
      simp only [map_add, map_smul, smul_eq_mul]
      simpa using (show Continuous (fun ε : ℝ => h.val.1 x + ε * h.val.1 (x-y)) by
        fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
    cases he : σ h <;> rw [he] at a b
    · simp only [compare_lt_iff_lt] at a ⊢
      exact ht.eventually_lt_const a
    · simp only [compare_eq_iff_eq] at a b ⊢
      exact Filter.Eventually.of_forall fun ε => by simp [a, b]
    · simp only [compare_gt_iff_gt] at a ⊢
      exact ht.eventually_const_lt a
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hp.and hall).exists

/-- Any affine function that is nonnegative on `part H σ` and vanishes at one point
vanishes everywhere on `part H σ`. -/
lemma affine_eq_zero_on_part (H : Finset (Wall I))
    (σ : H → Ordering) (L : (I → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (hnonneg : ∀ z ∈ part H σ, L z ≤ b)
    {x y : I → ℝ} (hx : x ∈ part H σ) (hy : y ∈ part H σ)
    (hzero : L x = b) : L y = b := by
  by_contra hne
  have hlt := lt_of_le_of_ne (hnonneg y hy) hne
  obtain ⟨ε, hεpos, hz⟩ := exists_pos_extension H σ hx hy
  have hge := hnonneg (x + ε • (x - y)) hz
  rw [map_add, map_smul, map_sub, smul_eq_mul, hzero] at hge
  nlinarith

/-- For `0 < t ≤ 1`, interpolation from `y ∈ cell H σ` toward `x ∈ part H σ` stays in `part H σ`. -/
lemma interp_mem_part (H : Finset (Wall I))
    (σ : H → Ordering) {x y : I → ℝ} (hx : x ∈ part H σ) (hy : y ∈ cell H σ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • y + t • x ∈ part H σ := by
  intro h
  have hxh := hx h
  have hyh := hy h
  have hval : h.val.1 ((1 - t) • y + t • x) = (1 - t) * h.val.1 y + t * h.val.1 x := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  cases hσ : σ h with
  | eq =>
    rw [hσ] at hxh hyh
    have hxe := compare_eq_iff_eq.mp hxh
    rw [compare_eq_iff_eq, hval, hxe, hyh]
    ring
  | lt =>
    rw [hσ] at hxh hyh
    have hxlt := compare_lt_iff_lt.mp hxh
    rw [compare_lt_iff_lt, hval]
    have hy_le : h.val.1 y ≤ h.val.2 := hyh
    nlinarith
  | gt =>
    rw [hσ] at hxh hyh
    have hxgt := compare_gt_iff_gt.mp hxh
    rw [compare_gt_iff_gt, hval]
    have hy_ge : h.val.2 ≤ h.val.1 y := hyh
    nlinarith

lemma cell_subset_of_isClosed (H : Finset (Wall I))
    (σ : H → Ordering) {S : Set (I → ℝ)} (hS : IsClosed S)
    (hne : (part H σ).Nonempty) (hsub : part H σ ⊆ S) :
    cell H σ ⊆ S := by
  obtain ⟨x, hx⟩ := hne
  intro y hy
  have ht : Filter.Tendsto (fun r : ℝ => (1-r) • y + r • x) (𝓝[>] 0) (𝓝 y) := by
    simpa using (show Continuous (fun r : ℝ => (1-r) • y + r • x) by
      fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply hS.mem_of_tendsto ht
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hp, eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
    (show (0 : ℝ) < 1 by norm_num))] with r hr hle
  exact hsub (interp_mem_part H σ hx hy hr hle)

/-- `logStratum e I` is closed in `I → ℝ`. -/
lemma isClosed_logStratum (e : AffineEmbedding K) (I : Set (Fin e.m)) :
    IsClosed (logStratum e I) := by
  rw [← isOpen_compl_iff]
  have hcompl : (logStratum e I)ᶜ =
      ⋃ (d : ℕ) (v : piece e I d) (a : Index I d),
        {w : I → ℝ | Wins (degWt I d w) v.val a} := by
    ext w
    simp [winTest]
  rw [hcompl]
  refine isOpen_iUnion fun d => isOpen_iUnion fun v => isOpen_iUnion fun a => ?_
  have hcont : ∀ b : Index I d, Continuous (fun w : I → ℝ => wt (degWt I d w) v.val b) := by
    intro b
    unfold wt degWt mass
    refine continuous_const.mul (Real.continuous_exp.comp ?_)
    refine Continuous.neg ?_
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (continuous_apply i)
  have hset : {w : I → ℝ | Wins (degWt I d w) v.val a} =
      {w | 0 < wt (degWt I d w) v.val a} ∩
        ⋂ (b : Index I d) (_ : b ≠ a),
          {w | wt (degWt I d w) v.val b < wt (degWt I d w) v.val a} := by
    ext w
    simp [Wins]
  rw [hset]
  refine (isOpen_lt continuous_const (hcont a)).inter ?_
  refine isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (hcont b) (hcont a)

/-- Every `cell H σ` is cut out by finitely many closed half-spaces. -/
lemma cell_halfSpaces (H : Finset (Wall I))
    (σ : H → Ordering) :
    ∃ (n : ℕ) (L : Fin n → ((I → ℝ) →ₗ[ℝ] ℝ)) (b : Fin n → ℝ),
      cell H σ = {w | ∀ j, L j w ≤ b j} := by
  let idx := {p : H × Bool //
    (p.2 = false ∧ σ p.1 ≠ Ordering.gt) ∨ (p.2 = true ∧ σ p.1 ≠ Ordering.lt)}
  let eFin : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  refine ⟨Fintype.card idx,
    fun j => if (eFin.symm j).val.2 = false then (eFin.symm j).val.1.val.1
             else -(eFin.symm j).val.1.val.1,
    fun j => if (eFin.symm j).val.2 = false then (eFin.symm j).val.1.val.2
             else -(eFin.symm j).val.1.val.2, ?_⟩
  ext w
  constructor
  · intro hw j
    let p := eFin.symm j
    have hp := p.property
    have hwh := hw p.val.1
    change (if p.val.2 = false then p.val.1.val.1 else -p.val.1.val.1) w ≤
      (if p.val.2 = false then p.val.1.val.2 else -p.val.1.val.2)
    rcases hp with ⟨hf, hne⟩ | ⟨ht, hne⟩
    · simp only [hf, if_true]
      cases hσ : σ p.val.1 with
      | lt => rw [hσ] at hwh; exact hwh
      | eq => rw [hσ] at hwh; exact hwh.le
      | gt => exact False.elim (hne hσ)
    · simp only [ht, Bool.true_eq_false, if_false, LinearMap.neg_apply, neg_le_neg_iff]
      cases hσ : σ p.val.1 with
      | lt => exact False.elim (hne hσ)
      | eq => rw [hσ] at hwh; exact hwh.ge
      | gt => rw [hσ] at hwh; exact hwh
  · intro hw h
    cases hσ : σ h with
    | lt =>
      let p : idx := ⟨(h, false), Or.inl ⟨rfl, by simp [hσ]⟩⟩
      have h1 := hw (eFin p)
      simpa [p, closedCond] using h1
    | eq =>
      let p₁ : idx := ⟨(h, false), Or.inl ⟨rfl, by simp [hσ]⟩⟩
      let p₂ : idx := ⟨(h, true), Or.inr ⟨rfl, by simp [hσ]⟩⟩
      have h1 := hw (eFin p₁)
      have h2 := hw (eFin p₂)
      simp only [Equiv.symm_apply_apply, p₁, p₂, if_true, Bool.true_eq_false, if_false,
        LinearMap.neg_apply, neg_le_neg_iff] at h1 h2
      exact le_antisymm h1 h2
    | gt =>
      let p : idx := ⟨(h, true), Or.inr ⟨rfl, by simp [hσ]⟩⟩
      have h1 := hw (eFin p)
      simpa [p, closedCond, LinearMap.neg_apply, neg_le_neg_iff] using h1

/-! ### Section 4.2: Triple algebraic dependence in `PlaneRing K` -/

/-- Any three distinct active coordinates satisfy a nonzero polynomial relation supported on them. -/
lemma exists_triple_relation (e : AffineEmbedding K) (I : Set (Fin e.m)) (f : Fin 3 ↪ I) :
    ∃ p : MvPolynomial (Fin e.m) K,
      p ≠ 0 ∧ aeval e.coord p = 0 ∧
      ∀ d ∈ p.support, ∀ i : Fin e.m, i ∉ Set.range (fun t : Fin 3 => (f t).val) → d i = 0 := by
  let g : Fin 3 → PlaneRing K := fun t => e.coord (f t).val
  have hnot : ¬ AlgebraicIndependent K g := by
    intro hind
    have hle := AlgebraicIndependent.lift_cardinalMk_le_trdeg (R := K) hind
    rw [trdeg_of_isDomain] at hle
    have h3 : (3 : Cardinal.{u}) ≤ 2 := by
      simpa using hle
    norm_num at h3
  rw [AlgebraicIndependent, Function.Injective] at hnot
  push Not at hnot
  obtain ⟨q₁, q₂, heval, hne⟩ := hnot
  let q : MvPolynomial (Fin 3) K := q₁ - q₂
  have hq0 : q ≠ 0 := sub_ne_zero.mpr hne
  have hqeval : aeval g q = 0 := by
    rw [map_sub, heval, sub_self]
  let emb : Fin 3 → Fin e.m := fun t => (f t).val
  have hemb : Function.Injective emb := Subtype.val_injective.comp f.injective
  let p : MvPolynomial (Fin e.m) K := rename emb q
  refine ⟨p, ?_, ?_, ?_⟩
  · intro hp0
    apply hq0
    apply rename_injective emb hemb
    simpa [p] using hp0
  · change aeval e.coord (rename emb q) = 0
    rw [aeval_rename]
    exact hqeval
  · intro d hd i hi
    by_contra hdi
    have hzero : coeff d p = 0 := by
      apply coeff_rename_eq_zero emb q d
      intro u hu
      exfalso
      have h0 : Finsupp.mapDomain emb u i = 0 := Finsupp.mapDomain_of_notMem_range u i hi
      exact hdi (hu ▸ h0)
    exact (mem_support_iff.mp hd) hzero

/-! ### Section 5 & 6: Dimension bound and full H2 theorem -/

/-- If every triple of coordinate projections on `W ≤ (I → ℝ)` is linearly dependent,
then `Module.finrank ℝ W ≤ 2`. -/
lemma finrank_le_two_of_triple_dep (I : Set (Fin m))
    (W : Submodule ℝ (I → ℝ))
    (hdep : ∀ f : Fin 3 ↪ I,
      ¬ LinearIndependent ℝ (fun t : Fin 3 => (LinearMap.proj (R := ℝ) (f t)).comp W.subtype)) :
    Module.finrank ℝ W ≤ 2 := by
  let φ : I → (W →ₗ[ℝ] ℝ) := fun i => (LinearMap.proj (R := ℝ) i).comp W.subtype
  obtain ⟨S, a, ha, hs, hi⟩ := exists_linearIndependent' ℝ φ
  let := Fintype.ofInjective a ha
  have hc : Fintype.card S ≤ 2 := by
    by_contra! h
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card S by rw [Fintype.card_fin]; omega)
    exact hdep (j.trans ⟨a, ha⟩) (hi.comp j j.injective)
  let r : W →ₗ[ℝ] (S → ℝ) := LinearMap.pi (φ ∘ a)
  have hinj : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hker : Submodule.span ℝ (Set.range φ) ≤
        LinearMap.ker (Module.Dual.eval ℝ W v) := by
      rw [← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact congrFun hv i
    exact Subtype.ext (funext fun i =>
      show φ i v = 0 from hker (Submodule.subset_span (Set.mem_range_self i)))
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans
    ((Module.finrank_fintype_fun_eq_card ℝ).le.trans hc)

/-- **H2 (Second conjunct of `OMA.S_mo_32930.main`)**:
Every logarithmic tropicalization stratum `logStratum e I` is a finite union of `planeCell`s. -/
theorem h2_logStratum_finite_planeCells [IsUltrametricDist K]
    (e : AffineEmbedding K) (I : Set (Fin e.m)) :
    ∃ cells : Set (Set (I → ℝ)), cells.Finite ∧
      (∀ P ∈ cells, planeCell P) ∧ ⋃₀ cells = logStratum e I := by
  classical
  -- Step 1: Choose one representative weight for each realized upper pivot set U.
  let Uset : Set (Set ((I → ℕ) × ℕ)) := Set.range (diagram e I)
  have hUfin : Uset.Finite := finite_range_diagram e I
  have hrep : ∀ U : Uset, ∃ w : I → ℝ, diagram e I w = U.val := fun U => U.property
  choose wRep hwRep using hrep
  -- Step 2: For each U ∈ Uset and minimal element m ∈ minElems U, collect the comparison
  -- pairs for all ordered pairs of indices in `Index I d` for the reduced row of m.
  let rowHyps (U : Uset) (m : minElems U.val) : Finset (Wall I) :=
    let d := grade m.val
    have hmU : m.val ∈ diagram e I (wRep U) := (hwRep U).symm ▸ m.property.1
    let r := row (piece e I d) (degWt_pos I d (wRep U)) ⟨ofPair m.val, hmU⟩
    (univ.product univ).image fun ab : Index I d × Index I d =>
      wall I (ofLex ab.1.val) (ofLex ab.2.val) (r.val ab.1) (r.val ab.2)
  let Hrows : Finset (Wall I) :=
    hUfin.toFinset.attach.biUnion fun U =>
      (finite_minElems U.val).toFinset.attach.biUnion fun m =>
        rowHyps ⟨U.val, hUfin.mem_toFinset.mp U.property⟩
          ⟨m.val, (finite_minElems U.val).mem_toFinset.mp m.property⟩
  -- Step 3: For each triple embedding f : Fin 3 ↪ I, choose a nonzero relation supported on f
  -- and collect all pairwise comparison hyperplanes of its supported terms.
  choose pTriple hpTriple_ne hpTriple_ker hpTriple_supp using exists_triple_relation e I
  let tripleHyps (f : Fin 3 ↪ I) : Finset (Wall I) :=
    ((pTriple f).support.product (pTriple f).support).image fun dd =>
      wall I (trimExp I dd.1) (trimExp I dd.2)
        (coeff dd.1 (pTriple f)) (coeff dd.2 (pTriple f))
  let Htriples : Finset (Wall I) := univ.biUnion tripleHyps
  let H : Finset (Wall I) := Hrows ∪ Htriples
  have pivEq {x y : I → ℝ} (d : ℕ) (h : diagram e I x = diagram e I y) :
      pivots (piece e I d) (degWt I d x) = pivots (piece e I d) (degWt I d y) := by
    apply Set.image_injective.mpr (toPair_injective I d)
    rw [← diagram_inter_sliceDeg, ← diagram_inter_sliceDeg, h]
  -- Step 4: Show that diagram is constant on each part H σ.
  have hU_sub : ∀ (σ : H → Ordering) {x y : I → ℝ},
      x ∈ part H σ → y ∈ part H σ → diagram e I x ⊆ diagram e I y := by
    intro σ x y hx hy z hz
    obtain ⟨m, hm, hmz⟩ := exists_minElem_le hz
    refine isUpperSet_diagram e I y hmz ?_
    let U : Uset := ⟨diagram e I x, ⟨x, rfl⟩⟩
    let d := grade m
    have hmU : m ∈ diagram e I (wRep U) := (hwRep U).symm ▸ hm.1
    have hpiv_eq := pivEq d (x := x) (y := wRep U) (hwRep U).symm
    let r := row (piece e I d) (degWt_pos I d (wRep U)) ⟨ofPair m, hmU⟩
    have hr_eq : row (piece e I d) (degWt_pos I d x) ⟨ofPair m, hm.1⟩ = r :=
      row_eq_of_pivots_eq (degWt_pos I d x) (degWt_pos I d (wRep U)) hpiv_eq _ _ rfl
    have hpeak_x : Peak (wt (degWt I d x) r.val) (ofPair m) := by
      rw [← hr_eq]
      exact row_leads (degWt_pos I d x) ⟨ofPair m, hm.1⟩
    have hr_m_ne : r.val (ofPair m) ≠ 0 := by
      intro h0
      exact hpeak_x.1.ne' (by simp [wt, h0])
    have pos := mul_pos (norm_pos_iff.mpr hr_m_ne) (degWt_pos I d y (ofPair m))
    let g := wt (degWt I d y) r.val
    have move (c : Index I d) : g c ≤ g (ofPair m) ∧ (ofPair m < c → g c < g (ofPair m)) := by
      by_cases hrc : r.val c = 0
      · have hz : g c = 0 := by simp [g, wt, hrc]
        rw [hz]
        exact ⟨pos.le, fun _ => pos⟩
      let hyp := wall I (ofLex c.val) (ofLex (ofPair m).val)
        (r.val c) (r.val (ofPair m))
      have hmemH : hyp ∈ H := by
        refine mem_union_left _ ?_
        refine mem_biUnion.mpr ⟨⟨U.val, hUfin.mem_toFinset.mpr U.property⟩,
          mem_attach _ _, ?_⟩
        refine mem_biUnion.mpr ⟨⟨m, (finite_minElems U.val).mem_toFinset.mpr hm⟩,
          mem_attach _ _, ?_⟩
        exact mem_image.mpr ⟨(c, ofPair m),
          mem_product.mpr ⟨mem_univ _, mem_univ _⟩, rfl⟩
      have hcmp : compare (hyp.1 x) hyp.2 = compare (hyp.1 y) hyp.2 :=
        (hx ⟨hyp, hmemH⟩).trans (hy ⟨hyp, hmemH⟩).symm
      constructor
      · apply (score_le I y _ _ hrc hr_m_ne).mpr
        have hl : hyp.1 x ≤ hyp.2 :=
          (score_le I x _ _ hrc hr_m_ne).mp (hpeak_x.2.1 c)
        exact compare_le_iff_le.mp (hcmp ▸ compare_le_iff_le.mpr hl)
      · intro hc
        apply (score_lt I y _ _ hrc hr_m_ne).mpr
        have hl : hyp.1 x < hyp.2 :=
          (score_lt I x _ _ hrc hr_m_ne).mp (hpeak_x.2.2 c hc)
        exact compare_lt_iff_lt.mp (hcmp.symm.trans (compare_lt_iff_lt.mpr hl))
    exact ⟨r, pos, fun c => (move c).1, fun c => (move c).2⟩
  have hU_eq : ∀ (σ : H → Ordering) {x y : I → ℝ},
      x ∈ part H σ → y ∈ part H σ → diagram e I x = diagram e I y :=
    fun σ _ _ hx hy => Set.Subset.antisymm (hU_sub σ hx hy) (hU_sub σ hy hx)
  -- Step 5: Membership in `logStratum e I` is constant on each `part H σ`.
  have hmem_const : ∀ (σ : H → Ordering) {x y : I → ℝ},
      x ∈ part H σ → y ∈ part H σ →
      (x ∈ logStratum e I ↔ y ∈ logStratum e I) := by
    have hdir : ∀ (σ : H → Ordering) {x y : I → ℝ},
        x ∈ part H σ → y ∈ part H σ →
        x ∈ logStratum e I → y ∈ logStratum e I := by
      intro σ x y hx hy hxlog
      rw [rowTest] at hxlog ⊢
      rintro d ⟨i, hi_wins⟩
      have hpiv_xy := pivEq d (hU_eq σ hx hy)
      let ix : pivots (piece e I d) (degWt I d x) := ⟨i.val, hpiv_xy.symm ▸ i.property⟩
      let r := row (piece e I d) (degWt_pos I d y) i
      have hr_x : row (piece e I d) (degWt_pos I d x) ix = r :=
        row_eq_of_pivots_eq (degWt_pos I d x) (degWt_pos I d y) hpiv_xy ix i rfl
      apply hxlog d
      refine ⟨ix, ?_⟩
      rw [hr_x]
      have hrx_lead : Peak (wt (degWt I d x) r.val) i.val := by
        rw [← hr_x]
        exact row_leads (degWt_pos I d x) ix
      have hri_ne : r.val i.val ≠ 0 := by
        intro h0
        exact hrx_lead.1.ne' (by simp [wt, h0])
      refine ⟨hrx_lead.1, fun b hbi => ?_⟩
      by_cases hrb : r.val b = 0
      · simp only [wt, hrb, norm_zero, zero_mul]
        exact hrx_lead.1
      · refine lt_of_le_of_ne (hrx_lead.2.1 b) ?_
        intro heq_x
        have hnonneg : ∀ z ∈ part H σ,
            diffL I (ofLex b.val) (ofLex i.val.val) z ≤
              Real.log ‖r.val i.val‖ - Real.log ‖r.val b‖ := by
          intro z hz
          have hpiv_zy := pivEq d (hU_eq σ hz hy)
          let iz : pivots (piece e I d) (degWt I d z) := ⟨i.val, hpiv_zy.symm ▸ i.property⟩
          have hr_z : row (piece e I d) (degWt_pos I d z) iz = r :=
            row_eq_of_pivots_eq (degWt_pos I d z) (degWt_pos I d y) hpiv_zy iz i rfl
          have hrz_lead : Peak (wt (degWt I d z) r.val) i.val := by
            rw [← hr_z]
            exact row_leads (degWt_pos I d z) iz
          exact (score_le I z _ _ hrb hri_ne).mp (hrz_lead.2.1 b)
        have eq := affine_eq_zero_on_part H σ _ _ hnonneg hx hy
          ((score_eq I x _ _ hrb hri_ne).mp heq_x)
        exact (hi_wins.2 b hbi).ne ((score_eq I y _ _ hrb hri_ne).mpr eq)
    exact fun σ _ _ hx hy => ⟨hdir σ hx hy, hdir σ hy hx⟩
  -- Step 6: Retained sign vectors and their closed cells.
  let retained : Set (H → Ordering) :=
    {σ | (part H σ).Nonempty ∧ part H σ ⊆ logStratum e I}
  have hret_fin : retained.Finite := by
    have : Finite Ordering := finite_ordering
    exact Set.toFinite retained
  let cells : Set (Set (I → ℝ)) := (fun σ => cell H σ) '' retained
  refine ⟨cells, hret_fin.image _, ?_, ?_⟩
  · -- Every retained closed cell is a `planeCell`.
    rintro P ⟨σ, ⟨⟨x, hx⟩, hsub⟩, rfl⟩
    refine ⟨cell_halfSpaces H σ, ?_⟩
    apply finrank_le_two_of_triple_dep I (vectorSpan ℝ (cell H σ))
    intro f hind
    let p := pTriple f
    have hp_ne : p ≠ 0 := hpTriple_ne f
    have hsupp_ne : p.support.Nonempty := support_nonempty.mpr hp_ne
    have hact_supp : ∀ d ∈ p.support, active I d := by
      intro d hd i hi
      apply hpTriple_supp f d hd i
      rintro ⟨t, rfl⟩
      exact hi (f t).property
    obtain ⟨d₁, hd₁_supp, hd₁_max⟩ :=
      exists_max_image p.support (fun d => termWeight p (radii I x) d) hsupp_ne
    have hc₁ : coeff d₁ p ≠ 0 := mem_support_iff.mp hd₁_supp
    have hpos₁ : 0 < termWeight p (radii I x) d₁ := by
      rw [← pad_trimExp (hact_supp d₁ hd₁_supp), termWeight_pad]
      exact mul_pos (norm_pos_iff.mpr (by rwa [pad_trimExp (hact_supp d₁ hd₁_supp)]))
        (mass_pos I x _)
    have hx_trop : radii I x ∈ tropicalization e := (mem_logStratum_iff e I x).mp (hsub hx)
    obtain ⟨d₂, hd₂_supp, hd₂_ne, hd₂_ge⟩ := hx_trop.2 p (hpTriple_ker f) d₁ hd₁_supp hpos₁
    have hc₂ : coeff d₂ p ≠ 0 := mem_support_iff.mp hd₂_supp
    have hwt_eq : termWeight p (radii I x) d₁ = termWeight p (radii I x) d₂ :=
      le_antisymm hd₂_ge (hd₁_max d₂ hd₂_supp)
    let hyp := wall I (trimExp I d₁) (trimExp I d₂)
      (coeff d₁ p) (coeff d₂ p)
    have hmemH : hyp ∈ H := by
      refine mem_union_right _ ?_
      refine mem_biUnion.mpr ⟨f, mem_univ f, ?_⟩
      exact mem_image.mpr ⟨(d₁, d₂), mem_product.mpr ⟨hd₁_supp, hd₂_supp⟩, rfl⟩
    have hhyp_x : hyp.1 x = hyp.2 := by
      apply (score_eq I x (trimExp I d₁) (trimExp I d₂) hc₁ hc₂).mp
      have h1 : ‖coeff d₁ p‖ * mass I x (trimExp I d₁) =
          termWeight p (radii I x) d₁ := by
        have := termWeight_pad I p x (trimExp I d₁)
        rw [pad_trimExp (hact_supp d₁ hd₁_supp)] at this
        exact this.symm
      have h2 : ‖coeff d₂ p‖ * mass I x (trimExp I d₂) =
          termWeight p (radii I x) d₂ := by
        have := termWeight_pad I p x (trimExp I d₂)
        rw [pad_trimExp (hact_supp d₂ hd₂_supp)] at this
        exact this.symm
      rw [h1, h2, hwt_eq]
    have hσ_eq : σ ⟨hyp, hmemH⟩ = Ordering.eq := by
      rw [← hx ⟨hyp, hmemH⟩]
      exact compare_eq_iff_eq.mpr hhyp_x
    have hconst_P : ∀ w ∈ cell H σ, hyp.1 w = hyp.2 := by
      intro w hw
      have hwh := hw ⟨hyp, hmemH⟩
      simpa [hσ_eq, closedCond] using hwh
    have hkill_W : ∀ v ∈ vectorSpan ℝ (cell H σ), hyp.1 v = 0 := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (part_subset_cell H σ hx)]
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun r a _ ha => by simp [ha]) hv
      rintro _ ⟨w, hw, rfl⟩
      change hyp.1 (w - x) = 0
      rw [map_sub, hconst_P w hw, hhyp_x, sub_self]
    let c : Fin 3 → ℝ := fun t => (d₂ (f t).val : ℝ) - (d₁ (f t).val : ℝ)
    have hcomb : ∑ t : Fin 3, c t • ((LinearMap.proj (R := ℝ) (f t)).comp
        (vectorSpan ℝ (cell H σ)).subtype) = 0 := by
      ext v
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, LinearMap.zero_apply]
      have hv0 := hkill_W v.val v.property
      rw [← hv0]
      change ∑ t : Fin 3, ((d₂ (f t).val : ℝ) - (d₁ (f t).val : ℝ)) * v.val (f t) =
        ∑ i : I, ((d₂ i.val : ℝ) - (d₁ i.val : ℝ)) * v.val i
      symm
      rw [← sum_subset (subset_univ (univ.image f))]
      · rw [sum_image (fun a _ b _ hab => f.injective hab)]
      · intro i _ hi
        have hni : i.val ∉ Set.range (fun t : Fin 3 => (f t).val) := by
          rintro ⟨t, ht⟩
          apply hi
          exact mem_image.mpr ⟨t, mem_univ t, Subtype.ext ht⟩
        rw [hpTriple_supp f d₁ hd₁_supp i.val hni, hpTriple_supp f d₂ hd₂_supp i.val hni]
        simp
    have hc_zero := Fintype.linearIndependent_iff.mp hind c hcomb
    apply hd₂_ne
    ext i
    by_cases hi : i ∈ Set.range (fun t : Fin 3 => (f t).val)
    · rcases hi with ⟨t, rfl⟩
      have hct : (d₂ (f t).val : ℝ) - (d₁ (f t).val : ℝ) = 0 := hc_zero t
      have hcast : (d₂ (f t).val : ℝ) = (d₁ (f t).val : ℝ) := sub_eq_zero.mp hct
      exact Nat.cast_injective hcast
    · rw [hpTriple_supp f d₁ hd₁_supp i hi, hpTriple_supp f d₂ hd₂_supp i hi]
  · -- Exact union equals `logStratum e I`.
    ext w
    constructor
    · rintro ⟨P, ⟨σ, ⟨hne, hsub⟩, rfl⟩, hw⟩
      exact cell_subset_of_isClosed H σ (isClosed_logStratum e I) hne hsub hw
    · intro hw
      let σ := signVec H w
      have hw_part : w ∈ part H σ := mem_part_self H w
      have hsub : part H σ ⊆ logStratum e I := by
        intro y hy
        exact (hmem_const σ hw_part hy).mp hw
      exact ⟨cell H σ, ⟨σ, ⟨⟨w, hw_part⟩, hsub⟩, rfl⟩,
        part_subset_cell H σ hw_part⟩

end OMA.S_mo_32930
end

namespace OMA.S_mo_32930
universe u
variable {K : Type u} [NormedField K]
noncomputable section
namespace LimitProof
open MvPolynomial

/-- The first conjunct for this field. -/
def ImageEq (K : Type u) [NormedField K] : Prop :=
  ∀ e : AffineEmbedding K,
    Set.range (fun x : BerkovichPlane K => fun i => x.seminorm (e.coord i)) =
      tropicalization e

/-- Adjoin a finite list to the two variables. -/
def extend {n : ℕ} (p : Fin n → PlaneRing K) : AffineEmbedding K where
  m := 2 + n
  coord := Fin.append X p
  generates := by
    let a : MvPolynomial (Fin (2+n)) K →ₐ[K] PlaneRing K := aeval (Fin.append X p)
    let b : PlaneRing K →ₐ[K] MvPolynomial (Fin (2+n)) K :=
      aeval (fun i : Fin 2 => X (Fin.castAdd n i))
    have hab : a.comp b = AlgHom.id K (PlaneRing K) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [a, b]
    exact fun f => ⟨b f, DFunLike.congr_fun hab f⟩

lemma projection (t : tropicalLimit K) (e f : AffineEmbedding K)
    (r : Fin f.m → Fin e.m) (hr : ∀ j, f.coord j = e.coord (r j)) (j : Fin f.m) :
    t.val f j = t.val e (r j) := by
  let d : Fin f.m → Fin e.m → ℕ := fun k i => if r k = i then 1 else 0
  have hp (k) : f.coord k = C (1 : K) * ∏ i, e.coord i ^ d k i := by
    simp [hr, d]
  simpa [d, apply_ite (fun n : ℕ => _ ^ n)] using
    t.property.2 e f (fun _ => 1) d hp j

def value (t : tropicalLimit K) (f : PlaneRing K) : ℝ :=
  t.val (extend (fun _ : Fin 1 => f)) (Fin.natAdd 2 (0 : Fin 1))

lemma value_extend (t : tropicalLimit K) {n : ℕ} (p : Fin n → PlaneRing K) (i : Fin n) :
    value t (p i) = t.val (extend p) (Fin.natAdd 2 i) := by
  let r : Fin (2+1) → Fin (2+n) :=
    Fin.append (Fin.castAdd n) (fun _ : Fin 1 => Fin.natAdd 2 i)
  have hr (j : Fin (2+1)) :
      (extend (fun _ : Fin 1 => p i)).coord j = (extend p).coord (r j) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [extend, r]
    · simp [extend, r]
  exact projection t (extend p) (extend (fun _ : Fin 1 => p i)) r hr (Fin.natAdd 2 (0 : Fin 1))

lemma value_coord (t : tropicalLimit K) (e : AffineEmbedding K) (i : Fin e.m) :
    value t (e.coord i) = t.val e i := by
  rw [value_extend t e.coord i]
  exact (projection t (extend e.coord) e (Fin.natAdd 2)
    (fun j => (Fin.append_right X e.coord j).symm) i).symm

/-- A single genuine point realizes any three requested values. -/
lemma realize (h : ImageEq K) (t : tropicalLimit K) (a b c : PlaneRing K) :
    ∃ x : BerkovichPlane K, value t a = x.seminorm a ∧ value t b = x.seminorm b ∧
      value t c = x.seminorm c := by
  let p : Fin 3 → PlaneRing K := ![a,b,c]
  have hm := t.property.1 (extend p)
  rw [← h (extend p)] at hm
  obtain ⟨x, hx⟩ := hm
  have he (i : Fin 3) : value t (p i) = x.seminorm (p i) := by
    rw [value_extend t p i, ← hx]
    change x.seminorm (Fin.append X p (Fin.natAdd 2 i)) = _
    rw [Fin.append_right]
  exact ⟨x, he 0, he 1, he 2⟩

def recover (h : ImageEq K) (t : tropicalLimit K) : BerkovichPlane K where
  seminorm := {
    toFun := value t
    map_zero' := by
      obtain ⟨x, hx, _, _⟩ := realize h t 0 0 0
      exact hx.trans (map_zero _)
    map_one' := by
      obtain ⟨x, hx, _, _⟩ := realize h t 1 1 1
      exact hx.trans (map_one _)
    neg' := by
      intro a
      obtain ⟨x, ha, hn, _⟩ := realize h t a (-a) a
      rw [ha, hn, map_neg_eq_map]
    add_le' := by
      intro a b
      obtain ⟨x, ha, hb, hs⟩ := realize h t a b (a+b)
      rw [ha, hb, hs]
      exact map_add_le_add _ _ _
    map_mul' := by
      intro a b
      obtain ⟨x, ha, hb, hm⟩ := realize h t a b (a*b)
      rw [ha, hb, hm, map_mul] }
  extends_norm := by
    intro a
    obtain ⟨x, ha, _, _⟩ := realize h t (C a) 0 0
    exact ha.trans (x.extends_norm a)

def forward (h : ImageEq K) (x : BerkovichPlane K) : tropicalLimit K := by
  refine ⟨fun e i => x.seminorm (e.coord i), ?_, ?_⟩
  · intro e
    rw [← h e]
    exact ⟨x, rfl⟩
  · intro e f c d he j
    simp only [he j, map_mul, x.extends_norm, map_prod, map_pow]

lemma recover_forward (h : ImageEq K) (x : BerkovichPlane K) :
    recover h (forward h x) = x := by
  have he : (recover h (forward h x)).seminorm = x.seminorm := by
    apply MulRingSeminorm.ext
    intro f
    change x.seminorm (Fin.append X (fun _ : Fin 1 => f) (Fin.natAdd 2 (0 : Fin 1))) = _
    rw [Fin.append_right]
  cases x
  congr

lemma continuous_forward (h : ImageEq K) : Continuous (forward h) := by
  have he : Continuous (fun x : BerkovichPlane K => fun f : PlaneRing K => x.seminorm f) :=
    continuous_induced_dom
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  exact (continuous_apply (e.coord i)).comp he

lemma continuous_recover (h : ImageEq K) : Continuous (recover h) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  exact (continuous_apply (Fin.natAdd 2 (0 : Fin 1))).comp
    ((continuous_apply (extend (fun _ : Fin 1 => f))).comp continuous_subtype_val)

end LimitProof

open LimitProof in
theorem h3_of_h1 (h : ImageEq K) :
    ∃ h : BerkovichPlane K ≃ₜ tropicalLimit K,
      ∀ (x : BerkovichPlane K) (e : AffineEmbedding K) (i : Fin e.m),
        (h x).val e i = x.seminorm (e.coord i) := by
  exact ⟨{ toFun := forward h
           invFun := recover h
           left_inv := recover_forward h
           right_inv := fun t => Subtype.ext (funext fun e => funext (value_coord t e))
           continuous_toFun := continuous_forward h
           continuous_invFun := continuous_recover h },
    fun _ _ _ => rfl⟩

end
end OMA.S_mo_32930

open OMA.S_mo_32930 in
theorem OMA.solution : type_of% @OMA.S_mo_32930.main := by
  intro K _ _ _
  have h := h1_range_eq_tropicalization K
  exact ⟨h, h2_logStratum_finite_planeCells, h3_of_h1 h⟩
