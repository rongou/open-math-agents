import OMAStatements.S_mo_64264

open OMA.S_mo_64264

namespace OMA.P_mo_64264

open scoped ContDiff

theorem hol_of_anti {n : ℕ} (f : Model n → ℂ) (x : Model n) (hf : DifferentiableAt ℝ f x)
    (h : ∀ w, antiDeriv f x w = 0) : DifferentiableAt ℂ f x := by
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  set D := fderiv ℝ f x with hD
  have hI : ∀ w, D (Complex.I • w) = Complex.I * D w := by
    intro w
    have := h w
    simp only [antiDeriv] at this
    rw [← hD] at this
    linear_combination this
  have key : ∀ (c : ℂ) (w : Model n), D (c • w) = c • D w := by
    intro c w
    have hc := Complex.re_add_im c
    have hw : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (Complex.I • w) := by
      ext k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (-(w k)) * hc
    rw [hw, D.map_add, D.map_smul, D.map_smul, hI, Complex.real_smul, Complex.real_smul,
      smul_eq_mul]
    linear_combination (D w) * hc
  refine ⟨⟨⟨⟨D, D.map_add⟩, key⟩, D.continuous⟩, ?_⟩
  ext w
  rfl

theorem L1 {m r : ℕ} (g : Fin r → Fin r → Model m → ℂ) (U : Set (Model m)) :
    (∀ (s t : Fin r → Model m → ℂ), (∀ i, DifferentiableOn ℂ (s i) U) →
      (∀ j, DifferentiableOn ℂ (t j) U) → DifferentiableOn ℂ (pairing g s t) U) ↔
    ∀ i j, DifferentiableOn ℂ (g i j) U := by
  constructor
  · intro h i j
    have := h (fun k _ => if k = i then 1 else 0) (fun k _ => if k = j then 1 else 0)
      (fun _ => differentiableOn_const _) (fun _ => differentiableOn_const _)
    convert this using 1
    funext x
    simp [pairing]
  · intro hg s t hs ht
    show DifferentiableOn ℂ (fun x => ∑ i, ∑ j, g i j x * s i x * t j x) U
    exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      ((hg i j).mul (hs i)).mul (ht j)

theorem L2 {m r : ℕ} (g : Fin r → Fin r → Model m → ℂ) (U : Set (Model m)) (hU : IsOpen U)
    (hgs : ∀ i j, ContDiffOn ℝ ∞ (g i j) U) :
    (∀ (s t : Fin r → Model m → ℂ), (∀ i, ContDiffOn ℝ ∞ (s i) U) →
      (∀ j, ContDiffOn ℝ ∞ (t j) U) → ∀ x ∈ U, ∀ w : Model m,
        antiDeriv (pairing g s t) x w =
          pairing g (fun i _ => antiDeriv (s i) x w) t x +
          pairing g s (fun j _ => antiDeriv (t j) x w) x) ↔
    ∀ i j, DifferentiableOn ℂ (g i j) U := by
  have dAt : ∀ (f : Model m → ℂ), ContDiffOn ℝ ∞ f U → ∀ x ∈ U, DifferentiableAt ℝ f x :=
    fun f hf x hx => (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  constructor
  · intro h i j x hx
    refine (hol_of_anti _ x (dAt _ (hgs i j) x hx) fun w => ?_).differentiableWithinAt
    have := h (fun k _ => if k = i then 1 else 0) (fun k _ => if k = j then 1 else 0)
      (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) x hx w
    have e : pairing g (fun k _ => if k = i then (1 : ℂ) else 0)
        (fun k _ => if k = j then (1 : ℂ) else 0) = g i j := by
      funext y
      simp [pairing]
    rw [e] at this
    rw [this]
    simp [pairing, antiDeriv]
  · intro hg s t hs ht x hx w
    have hgc : ∀ i j, DifferentiableAt ℂ (g i j) x :=
      fun i j => (hg i j).differentiableAt (hU.mem_nhds hx)
    have Hg : ∀ i j, HasFDerivAt (g i j) ((fderiv ℂ (g i j) x).restrictScalars ℝ) x :=
      fun i j => (hgc i j).hasFDerivAt.restrictScalars ℝ
    have Hs : ∀ i, HasFDerivAt (s i) (fderiv ℝ (s i) x) x :=
      fun i => (dAt _ (hs i) x hx).hasFDerivAt
    have Ht : ∀ j, HasFDerivAt (t j) (fderiv ℝ (t j) x) x :=
      fun j => (dAt _ (ht j) x hx).hasFDerivAt
    have HP := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((Hg i j).fun_mul (Hs i)).fun_mul (Ht j)
    have hP : pairing g s t = fun y => ∑ i, ∑ j, g i j y * s i y * t j y := rfl
    have hgI : ∀ i j, (fderiv ℂ (g i j) x) (Complex.I • w) = Complex.I * fderiv ℂ (g i j) x w :=
      fun i j => by rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    simp only [antiDeriv, pairing]
    rw [hP, HP.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul,
      hgI]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

end OMA.P_mo_64264

theorem OMA.solution : type_of% @OMA.S_mo_64264.main := by
  intro m r M _ _ _ V _ _ _ _ _ _ _ g _ _ hsmooth
  have hopen : ∀ a, IsOpen (domain (m := m) (r := r) V a) := fun a =>
    (chartAt (Model m) a).continuousOn_symm.isOpen_inter_preimage
      (chartAt (Model m) a).open_target (trivializationAt (Model r) V a).open_baseSet
  constructor
  · intro h a s t hs ht
    exact (OMA.P_mo_64264.L2 _ _ (hopen a) (hsmooth a)).2
      ((OMA.P_mo_64264.L1 _ _).1 (h a)) s t hs ht
  · intro h a s t hs ht
    exact (OMA.P_mo_64264.L1 _ _).2
      ((OMA.P_mo_64264.L2 _ _ (hopen a) (hsmooth a)).1 (h a)) s t hs ht
