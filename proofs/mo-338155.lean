import OMAStatements.S_mo_338155

/-!
# Counterexample to MO #338155

We refute the statement using `X = Set.Icc (0 : ℝ) 1`, the involution `α(x) = 1 - x`,
`H = lp (fun _ : Fin 3 => ℂ) 2`, and diagonal multiplication `π f x n = f (q n) * x n`, where
`q 0 = q 1 = 0`, `q 2 = 1`, and `q (n + 3)` enumerates all rationals in `(0, 1)`.
-/

noncomputable section

namespace MO338155

abbrev X : Type := Fin 2

abbrev H : Type := lp (fun _ : Fin 3 => ℂ) 2

def α : X ≃ₜ X := { Equiv.swap 0 1 with }

def q : Fin 3 → X := ![0, 0, 1]

def mulLM (f : C(X, ℂ)) : H →ₗ[ℂ] H where
  toFun x := ⟨fun i => f (q i) * x i, by
    refine ((lp.memℓp x).norm.const_smul ‖f‖).mono fun i => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f (q i)) (norm_nonneg _)⟩
  map_add' x y := by ext i; simp [mul_add]; rfl
  map_smul' c x := by ext i; simp [lp.coeFn_smul, mul_left_comm]

lemma mulLM_bound (f : C(X, ℂ)) (x : H) : ‖mulLM f x‖ ≤ ‖f‖ * ‖x‖ := by
  have h : ‖mulLM f x‖ ≤ ‖(‖f‖ : ℂ) • x‖ := by
    refine lp.norm_mono (by norm_num) fun i => ?_
    change ‖f (q i) * x i‖ ≤ ‖((‖f‖ : ℂ) • x) i‖
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f (q i)) (norm_nonneg _)
  refine h.trans ?_
  rw [lp.norm_const_smul (by norm_num), Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]

def mulCLM (f : C(X, ℂ)) : H →L[ℂ] H :=
  (mulLM f).mkContinuous ‖f‖ (mulLM_bound f)

def π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := mulCLM
  map_one' := by ext x i; simp [mulCLM, mulLM]
  map_mul' f g := by ext x i; simp [mulCLM, mulLM, mul_assoc]
  map_zero' := by ext x i; simp [mulCLM, mulLM]
  map_add' f g := by ext x i; simp [mulCLM, mulLM, add_mul]; rfl
  commutes' c := by ext x i; simp [mulCLM, mulLM]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [lp.inner_eq_tsum]
    congr 1
    ext i
    simp [mulCLM, mulLM, RCLike.inner_apply, mul_comm, mul_left_comm]

lemma isometry_π : Isometry π := by
  refine AddMonoidHomClass.isometry_of_norm π fun f => le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le (mulLM f) (norm_nonneg f) (mulLM_bound f)
  · rw [ContinuousMap.norm_le f (norm_nonneg _)]
    intro x
    have hq : ∀ n : Fin 3, ‖f (q n)‖ ≤ ‖π f‖ := fun n => by
      have he : ‖lp.single (E := fun _ : Fin 3 => ℂ) 2 n (1 : ℂ)‖ = 1 := by
        rw [lp.norm_single (by norm_num)]
        simp
      have hmul : π f (lp.single 2 n (1 : ℂ)) = f (q n) • lp.single 2 n (1 : ℂ) := by
        ext i
        change f (q i) * lp.single (E := fun _ : Fin 3 => ℂ) 2 n (1 : ℂ) i =
          (f (q n) • lp.single (E := fun _ : Fin 3 => ℂ) 2 n (1 : ℂ)) i
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
        split_ifs with h
        · subst h; simp
        · simp
      calc ‖f (q n)‖ = ‖f (q n) • lp.single (E := fun _ : Fin 3 => ℂ) 2 n (1 : ℂ)‖ := by
            rw [lp.norm_const_smul (by norm_num), he, mul_one]
        _ = ‖π f (lp.single 2 n (1 : ℂ))‖ := by rw [hmul]
        _ ≤ ‖π f‖ * ‖lp.single (E := fun _ : Fin 3 => ℂ) 2 n (1 : ℂ)‖ :=
            (π f).le_opNorm _
        _ = ‖π f‖ := by rw [he, mul_one]
    fin_cases x
    exacts [hq 0, hq 2]

end MO338155

open MO338155 in
theorem OMA.solution : type_of% @OMA.S_mo_338155.main := by
  intro hall
  obtain ⟨T, hT⟩ := hall H X α π isometry_π
  let f₀ : C(X, ℂ) :=
    ⟨fun x => ((x : ℕ) : ℂ), continuous_of_discreteTopology⟩
  let e : Fin 3 → H := fun n => lp.single 2 n (1 : ℂ)
  have hconj : ∀ v : H,
      π f₀ (T v) = T (π (f₀.comp (α : C(X, X))) v) := by
    intro v
    have h1 := congrArg (fun A : H →L[ℂ] H => A (T v))
      (hT (f₀.comp (α : C(X, X))))
    have hcomp : (f₀.comp (α : C(X, X))).comp
        (α.symm : C(X, X)) = f₀ := by
      ext x
      simp
    simpa [hcomp] using h1.symm
  have heig : ∀ k : Fin 3, k = 0 ∨ k = 1 → T (e k) = (T (e k)) 2 • e 2 := by
    intro k hk
    have hfix : π (f₀.comp (α : C(X, X))) (e k) = e k := by
      ext i
      change f₀ (α (q i)) * (e k) i = (e k) i
      by_cases hi : i = k
      · subst hi
        show ((Equiv.swap (0 : Fin 2) 1 (q i) : ℕ) : ℂ) * _ = _
        rcases hk with rfl | rfl <;> simp [q]
      · simp [e, lp.single_apply, hi]
    have hpf := (hconj (e k)).trans (by rw [hfix])
    ext i
    by_cases hi : i = 2
    · subst hi
      simp [e]
    · have hcoord := congrArg (fun v : H => v i) hpf
      change f₀ (q i) * (T (e k)) i = (T (e k)) i at hcoord
      have hne : ((q i).1 : ℂ) ≠ 1 := by
        fin_cases i <;> simp_all [q]
      have hzero : (T (e k)) i = 0 := by
        by_contra hnz
        have : ((q i).1 : ℂ) = 1 := mul_right_cancel₀ hnz (by simpa [f₀] using hcoord)
        exact hne this
      simp [e, lp.single_apply, hi, hzero]
  have h0 := heig 0 (Or.inl rfl)
  have h1 := heig 1 (Or.inr rfl)
  let c₀ : ℂ := (T (e 0)) 2
  let c₁ : ℂ := (T (e 1)) 2
  have hTzero : T (c₁ • e 0 - c₀ • e 1) = 0 := by
    rw [map_sub, map_smul, map_smul, h0, h1]
    change c₁ • (c₀ • e 2) - c₀ • (c₁ • e 2) = 0
    rw [smul_smul, smul_smul, mul_comm c₁ c₀, sub_self]
  have hlin : c₁ • e 0 - c₀ • e 1 = 0 := T.injective (by simpa using hTzero)
  have hc1 : c₁ = 0 := by
    have := congrArg (fun v : H => v 0) hlin
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul] at this
    simpa [e, lp.single_apply] using this
  have hTe1 : T (e 1) = 0 := by
    rw [h1]
    change c₁ • e 2 = 0
    rw [hc1, zero_smul]
  have he1 : e 1 = 0 := T.injective (by simpa using hTe1)
  have := congrArg (fun v : H => v 1) he1
  simp [e] at this
