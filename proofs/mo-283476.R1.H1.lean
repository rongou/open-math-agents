import OMAReductions.R_mo_283476_R1
import Mathlib

-- Credit: @longvvy

/-!
Every complete warped-product surface `ds² = dx² + f(x)² dy²` (`f : ℝ → (0, ∞)` smooth)
satisfying Euclid's fifth postulate is isometric to the Euclidean plane:
1. Compute the Christoffel symbols explicitly (`Γ⁰₁₁ = -f(x) f'(x)`, `Γ¹₀₁ = Γ¹₁₀ = f'(x)/f(x)`, others `0`).
2. Establish Clairaut's first integral `f(x(t))² y'(t) = const` and energy `x'(t)² + f(x(t))² y'(t)² = const`.
3. Every horizontal line `t ↦ ![a + v * t, b]` (`v ≠ 0`) is a complete geodesic, so `FifthPostulate`
   forces every non-horizontal geodesic to have `y`-coordinate surjecting onto `ℝ`.
4. Rule out non-constancy of `f` in three cases:
   - `∃ a, f'(a) = 0 ∧ ∃ b, f a < f b` (continuum of geodesics disjoint from `x ≡ a`),
   - `∃ a, f'(a) = 0 ∧ ∀ x, f x ≤ f a` and `∃ b, f b < f a` (bounded convex `x(t)` forces `x ≡ b`),
   - `∀ x, f'(x) ≠ 0` (every geodesic through `(1, 0)` meets the U-shaped geodesic at `(0, 0)`).
5. Constant `f ≡ c > 0` yields `IsEuclideanPlane g` via `φ x = ![x 0, c * x 1]`.
-/

namespace Mo283476H1Proof

open OMA.S_mo_283476 Filter Topology

private lemma single0_0 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := by simp
private lemma single0_1 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by simp
private lemma single1_0 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
private lemma single1_1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1 := by simp

private lemma inv_diag_metric (f : ℝ → ℝ) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (x : Fin 2 → ℝ) :
    (Matrix.of (g x))⁻¹ 0 0 = 1 ∧
    (Matrix.of (g x))⁻¹ 0 1 = 0 ∧
    (Matrix.of (g x))⁻¹ 1 0 = 0 ∧
    (Matrix.of (g x))⁻¹ 1 1 = (f (x 0) ^ 2)⁻¹ := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, (f (x 0) ^ 2)⁻¹]
  have hne : f (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 (hf_pos (x 0)).ne'
  have hmul : Matrix.of (g x) * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two, (hg x).1, (hg x).2.1, (hg x).2.2.1, (hg x).2.2.2, hne]
  have hinv : (Matrix.of (g x))⁻¹ = N := Matrix.inv_eq_right_inv hmul
  rw [hinv]
  simp [N]

private lemma dg_eq (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (x : Fin 2 → ℝ) :
    dg g x 0 0 0 = 0 ∧ dg g x 1 0 0 = 0 ∧
    dg g x 0 0 1 = 0 ∧ dg g x 1 0 1 = 0 ∧
    dg g x 0 1 0 = 0 ∧ dg g x 1 1 0 = 0 ∧
    dg g x 0 1 1 = 2 * f (x 0) * deriv f (x 0) ∧ dg g x 1 1 1 = 0 := by
  have h00 : (fun y : Fin 2 → ℝ => g y 0 0) = fun _ => 1 := funext fun y => (hg y).1
  have h01 : (fun y : Fin 2 → ℝ => g y 0 1) = fun _ => 0 := funext fun y => (hg y).2.1
  have h10 : (fun y : Fin 2 → ℝ => g y 1 0) = fun _ => 0 := funext fun y => (hg y).2.2.1
  have h11 : (fun y : Fin 2 → ℝ => g y 1 1) = fun y => f (y 0) ^ 2 :=
    funext fun y => (hg y).2.2.2
  have hf_diff : DifferentiableAt ℝ f (x 0) :=
    (hf.differentiable (by simp)).differentiableAt
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  have hfx0 := hf_diff.hasDerivAt.comp_hasFDerivAt x p0.hasFDerivAt
  have hsq := hfx0.pow 2
  have hfderiv11 : ∀ v : Fin 2 → ℝ, fderiv ℝ (fun y : Fin 2 → ℝ => g y 1 1) x v =
      2 * f (x 0) * deriv f (x 0) * v 0 := by
    intro v
    rw [h11]
    change fderiv ℝ (fun y => (f ∘ p0) y ^ 2) x v = _
    rw [hsq.fderiv]
    simp [p0, nsmul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dg, h00]
  · simp [dg, h00]
  · simp [dg, h01]
  · simp [dg, h01]
  · simp [dg, h10]
  · simp [dg, h10]
  · simp [dg, hfderiv11]
  · simp [dg, hfderiv11]

private lemma christoffel_eq (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (x : Fin 2 → ℝ) :
    christoffel g x 0 0 0 = 0 ∧
    christoffel g x 0 0 1 = 0 ∧
    christoffel g x 0 1 0 = 0 ∧
    christoffel g x 0 1 1 = -f (x 0) * deriv f (x 0) ∧
    christoffel g x 1 0 0 = 0 ∧
    christoffel g x 1 0 1 = deriv f (x 0) / f (x 0) ∧
    christoffel g x 1 1 0 = deriv f (x 0) / f (x 0) ∧
    christoffel g x 1 1 1 = 0 := by
  obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_diag_metric f hf_pos g hg x
  obtain ⟨d000, d100, d001, d101, d010, d110, d011, d111⟩ := dg_eq f hf g hg x
  have hne : f (x 0) ≠ 0 := (hf_pos (x 0)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [christoffel, Fin.sum_univ_two, hi00, hi01, d000, d100]
  · simp [christoffel, Fin.sum_univ_two, hi00, hi01, d001, d101, d010, d100, d011]
  · simp [christoffel, Fin.sum_univ_two, hi00, hi01, d101, d010, d110, d100, d011]
  · simp only [christoffel, Fin.sum_univ_two, hi00, hi01, d011, d111, d110]
    ring
  · simp [christoffel, Fin.sum_univ_two, hi10, hi11, d000, d100, d001]
  · simp only [christoffel, Fin.sum_univ_two, hi10, hi11, d001, d101, d010, d011]
    field_simp [hne]
    ring
  · simp only [christoffel, Fin.sum_univ_two, hi10, hi11, d101, d010, d110, d011]
    field_simp [hne]
    ring
  · simp [christoffel, Fin.sum_univ_two, hi10, hi11, d011, d111]

private lemma isGeodesic_iff_coords (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (γ : ℝ → Fin 2 → ℝ) :
    IsGeodesic g γ ↔
      ContDiff ℝ 2 γ ∧
      (∀ t : ℝ,
        deriv (deriv fun s => γ s 0) t =
          f (γ t 0) * deriv f (γ t 0) * deriv (fun s => γ s 1) t ^ 2) ∧
      (∀ t : ℝ,
        deriv (deriv fun s => γ s 1) t =
          -2 * (deriv f (γ t 0) / f (γ t 0)) *
            deriv (fun s => γ s 0) t * deriv (fun s => γ s 1) t) := by
  constructor
  · rintro ⟨hc, heq⟩
    refine ⟨hc, fun t => ?_, fun t => ?_⟩
    · have h0 := heq t 0
      obtain ⟨c000, c001, c010, c011, _, _, _, _⟩ := christoffel_eq f hf hf_pos g hg (γ t)
      simp only [Fin.sum_univ_two, c000, c001, c010, c011] at h0
      linarith
    · have h1 := heq t 1
      obtain ⟨_, _, _, _, c100, c101, c110, c111⟩ := christoffel_eq f hf hf_pos g hg (γ t)
      simp only [Fin.sum_univ_two, c100, c101, c110, c111] at h1
      linarith
  · rintro ⟨hc, hx, hy⟩
    refine ⟨hc, fun t k => ?_⟩
    obtain ⟨c000, c001, c010, c011, c100, c101, c110, c111⟩ :=
      christoffel_eq f hf hf_pos g hg (γ t)
    fin_cases k
    · simp only [Fin.zero_eta, Fin.sum_univ_two, c000, c001, c010, c011]
      linarith [hx t]
    · simp only [Fin.mk_one, Fin.sum_univ_two, c100, c101, c110, c111]
      linarith [hy t]

private lemma geodesic_coords_smooth {γ : ℝ → Fin 2 → ℝ} (hc : ContDiff ℝ 2 γ) :
    ContDiff ℝ 2 (fun s => γ s 0) ∧ ContDiff ℝ 2 (fun s => γ s 1) := by
  exact ⟨by simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.comp hc,
    by simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.comp hc⟩

private lemma deriv_coord_eq {γ : ℝ → Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ γ t) (k : Fin 2) :
    deriv (fun s => γ s k) t = deriv γ t k := by
  let pk : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k
  have h : HasDerivAt (fun s => pk (γ s)) (pk (deriv γ t)) t :=
    pk.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  exact h.deriv

private lemma clairaut_constant (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (γ : ℝ → Fin 2 → ℝ) (hγ : IsGeodesic g γ) (t : ℝ) :
    f (γ t 0) ^ 2 * deriv (fun s => γ s 1) t =
      f (γ 0 0) ^ 2 * deriv (fun s => γ s 1) 0 := by
  obtain ⟨hc, _, hy⟩ := (isGeodesic_iff_coords f hf hf_pos g hg γ).mp hγ
  obtain ⟨hx2, hy2⟩ := geodesic_coords_smooth hc
  let x : ℝ → ℝ := fun s => γ s 0
  let y : ℝ → ℝ := fun s => γ s 1
  let C : ℝ → ℝ := fun s => f (x s) ^ 2 * deriv y s
  have hd_C : ∀ s : ℝ, deriv C s = 0 := by
    intro s
    have hfx : HasDerivAt (fun u => f (x u)) (deriv f (x s) * deriv x s) s :=
      ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).comp s
        (hx2.differentiable (by simp)).differentiableAt.hasDerivAt
    have hfx2 : HasDerivAt (fun u => f (x u) ^ 2)
        (2 * f (x s) ^ 1 * (deriv f (x s) * deriv x s)) s := hfx.pow 2
    have hdy_diff : Differentiable ℝ (deriv y) := hy2.differentiable_deriv_two
    have hdy : HasDerivAt (deriv y) (deriv (deriv y) s) s :=
      hdy_diff.differentiableAt.hasDerivAt
    have hmul := hfx2.mul hdy
    have hfn : C = (fun u => f (x u) ^ 2) * deriv y := rfl
    rw [hfn, hmul.deriv]
    have hys := hy s
    have hne : f (x s) ≠ 0 := (hf_pos (x s)).ne'
    dsimp only [x, y] at hys ⊢
    rw [hys]
    field_simp [hne]
    ring
  exact is_const_of_deriv_eq_zero (fun s => by
    have hfx : DifferentiableAt ℝ (fun u => f (x u) ^ 2) s :=
      ((hf.differentiable (by simp)).differentiableAt.comp s
        (hx2.differentiable (by simp)).differentiableAt).pow 2
    exact hfx.mul hy2.differentiable_deriv_two.differentiableAt) hd_C t 0

private lemma energy_constant (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (γ : ℝ → Fin 2 → ℝ) (hγ : IsGeodesic g γ) (t : ℝ) :
    deriv (fun s => γ s 0) t ^ 2 + f (γ t 0) ^ 2 * deriv (fun s => γ s 1) t ^ 2 =
      deriv (fun s => γ s 0) 0 ^ 2 + f (γ 0 0) ^ 2 * deriv (fun s => γ s 1) 0 ^ 2 := by
  obtain ⟨hc, hx, hy⟩ := (isGeodesic_iff_coords f hf hf_pos g hg γ).mp hγ
  obtain ⟨hx2, hy2⟩ := geodesic_coords_smooth hc
  let x : ℝ → ℝ := fun s => γ s 0
  let y : ℝ → ℝ := fun s => γ s 1
  let E : ℝ → ℝ := fun s => deriv x s ^ 2 + f (x s) ^ 2 * deriv y s ^ 2
  have hdx_diff : Differentiable ℝ (deriv x) := hx2.differentiable_deriv_two
  have hdy_diff : Differentiable ℝ (deriv y) := hy2.differentiable_deriv_two
  have hdiff_E : ∀ s : ℝ, DifferentiableAt ℝ E s := by
    intro s
    have h1 : DifferentiableAt ℝ (fun u => deriv x u ^ 2) s :=
      hdx_diff.differentiableAt.pow 2
    have h2 : DifferentiableAt ℝ (fun u => f (x u) ^ 2) s :=
      ((hf.differentiable (by simp)).differentiableAt.comp s
        (hx2.differentiable (by simp)).differentiableAt).pow 2
    have h3 : DifferentiableAt ℝ (fun u => deriv y u ^ 2) s :=
      hdy_diff.differentiableAt.pow 2
    exact h1.add (h2.mul h3)
  have hd_E : ∀ s : ℝ, deriv E s = 0 := by
    intro s
    have hdx : HasDerivAt (fun u => deriv x u ^ 2) (2 * deriv x s ^ 1 * deriv (deriv x) s) s :=
      hdx_diff.differentiableAt.hasDerivAt.pow 2
    have hfx : HasDerivAt (fun u => f (x u)) (deriv f (x s) * deriv x s) s :=
      ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).comp s
        (hx2.differentiable (by simp)).differentiableAt.hasDerivAt
    have hfx2 : HasDerivAt (fun u => f (x u) ^ 2)
        (2 * f (x s) ^ 1 * (deriv f (x s) * deriv x s)) s := hfx.pow 2
    have hdy2 : HasDerivAt (fun u => deriv y u ^ 2)
        (2 * deriv y s ^ 1 * deriv (deriv y) s) s :=
      hdy_diff.differentiableAt.hasDerivAt.pow 2
    have hadd := hdx.add (hfx2.mul hdy2)
    have hfn : E = (fun u => deriv x u ^ 2) + (fun u => f (x u) ^ 2) * (fun u => deriv y u ^ 2) := rfl
    rw [hfn, hadd.deriv]
    have hxs := hx s
    have hys := hy s
    have hne : f (x s) ≠ 0 := (hf_pos (x s)).ne'
    dsimp only [x, y] at hxs hys ⊢
    rw [hxs, hys]
    field_simp [hne]
    ring
  exact is_const_of_deriv_eq_zero hdiff_E hd_E t 0

private lemma horizontal_geodesic (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (a b v : ℝ) (hv : v ≠ 0) :
    IsCompleteGeodesic g (fun t : ℝ => ![a + v * t, b]) := by
  let γ : ℝ → Fin 2 → ℝ := fun t => ![a + v * t, b]
  have hc : ContDiff ℝ 2 γ := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · change ContDiff ℝ 2 (fun t : ℝ => a + v * t)
      exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · change ContDiff ℝ 2 (fun _ : ℝ => b)
      exact contDiff_const
  have hgeo : IsGeodesic g γ := by
    rw [isGeodesic_iff_coords f hf hf_pos g hg]
    refine ⟨hc, fun t => ?_, fun t => ?_⟩
    · have h0 : (fun s => γ s 0) = fun s => a + v * s := rfl
      have h1 : (fun s => γ s 1) = fun _ => b := rfl
      have hd0 : deriv (fun s => γ s 0) = fun _ => v := by
        ext s
        change deriv (fun u => a + v * u) s = v
        exact (hasDerivAt_const s a |>.add (hasDerivAt_id s |>.const_mul v)).deriv.trans (by simp)
      rw [hd0, h1]
      simp
    · have h1 : (fun s => γ s 1) = fun _ => b := rfl
      rw [h1]
      simp
  refine ⟨hgeo, ?_⟩
  intro h0
  have hd0 : deriv (fun s => γ s 0) 0 = deriv γ 0 0 :=
    deriv_coord_eq (hc.differentiable (by simp)).differentiableAt 0
  rw [h0] at hd0
  have hd0' : deriv (fun s => γ s 0) 0 = v := by
    change deriv (fun u => a + v * u) 0 = v
    exact (hasDerivAt_const (0 : ℝ) a |>.add (hasDerivAt_id (0 : ℝ) |>.const_mul v)).deriv.trans (by simp)
  exact hv (hd0'.symm.trans hd0)

private lemma vertical_geodesic (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (a : ℝ) (ha : deriv f a = 0) :
    IsCompleteGeodesic g (fun t : ℝ => ![a, t]) := by
  let γ : ℝ → Fin 2 → ℝ := fun t => ![a, t]
  have hc : ContDiff ℝ 2 γ := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
  have hgeo : IsGeodesic g γ := by
    rw [isGeodesic_iff_coords f hf hf_pos g hg]
    refine ⟨hc, fun t => ?_, fun t => ?_⟩
    · have h0 : (fun s => γ s 0) = fun _ => a := rfl
      have ht0 : γ t 0 = a := rfl
      rw [h0, ht0, ha]
      simp
    · have h0 : (fun s => γ s 0) = fun _ => a := rfl
      have h1 : (fun s => γ s 1) = id := rfl
      rw [h0, h1]
      simp
  refine ⟨hgeo, ?_⟩
  intro h0
  have hd1 : deriv (fun s => γ s 1) 0 = deriv γ 0 1 :=
    deriv_coord_eq (hc.differentiable (by simp)).differentiableAt 1
  rw [h0] at hd1
  simp only [Pi.zero_apply] at hd1
  have hd1' : deriv (fun s => γ s 1) 0 = 1 := by
    change deriv id (0 : ℝ) = 1
    simp
  linarith

private lemma reparam_complete_geodesic (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (γ : ℝ → Fin 2 → ℝ) (hγ : IsCompleteGeodesic g γ) (a : ℝ) (ha : a ≠ 0) :
    IsCompleteGeodesic g (fun t => γ (a * t)) := by
  obtain ⟨hc, hx, hy⟩ := (isGeodesic_iff_coords f hf hf_pos g hg γ).mp hγ.1
  let τ : ℝ → Fin 2 → ℝ := fun t => γ (a * t)
  have hcτ : ContDiff ℝ 2 τ := hc.comp (contDiff_const.mul contDiff_id)
  have hd_scale : ∀ (φ : ℝ → ℝ), ContDiff ℝ 2 φ →
      ∀ s : ℝ, deriv (fun u => φ (a * u)) s = a * deriv φ (a * s) := by
    intro φ hφ s
    have h1 : HasDerivAt (fun u => φ (a * u)) (deriv φ (a * s) * a) s :=
      (hφ.differentiable (by simp)).differentiableAt.hasDerivAt.comp s
        (by simpa using (hasDerivAt_id s).const_mul a)
    rw [h1.deriv, mul_comm]
  have hd2_scale : ∀ (φ : ℝ → ℝ), ContDiff ℝ 2 φ →
      ∀ s : ℝ, deriv (deriv (fun u => φ (a * u))) s = a ^ 2 * deriv (deriv φ) (a * s) := by
    intro φ hφ s
    have hfn : deriv (fun u => φ (a * u)) = fun u => a * deriv φ (a * u) :=
      funext (hd_scale φ hφ)
    rw [hfn]
    have h1 : HasDerivAt (fun u => deriv φ (a * u)) (deriv (deriv φ) (a * s) * a) s :=
      hφ.differentiable_deriv_two.differentiableAt.hasDerivAt.comp s
        (by simpa using (hasDerivAt_id s).const_mul a)
    have h2 := h1.const_mul a
    rw [h2.deriv]
    ring
  obtain ⟨hx2, hy2⟩ := geodesic_coords_smooth hc
  have hgeo : IsGeodesic g τ := by
    rw [isGeodesic_iff_coords f hf hf_pos g hg]
    refine ⟨hcτ, fun t => ?_, fun t => ?_⟩
    · change deriv (deriv (fun u => (γ (a * u)) 0)) t = _
      rw [hd2_scale _ hx2, hd_scale _ hy2, hx (a * t)]
      ring
    · change deriv (deriv (fun u => (γ (a * u)) 1)) t = _
      rw [hd2_scale _ hy2, hd_scale _ hx2, hd_scale _ hy2, hy (a * t)]
      ring
  refine ⟨hgeo, ?_⟩
  intro h0
  apply hγ.2
  ext i
  have h1 := (deriv_coord_eq (hc.differentiable (by simp)).differentiableAt (t := 0) i).symm
  have h2 := (deriv_coord_eq (hcτ.differentiable (by simp)).differentiableAt (t := 0) i).symm
  rw [h0] at h2
  simp only [Pi.zero_apply] at h2
  fin_cases i
  · dsimp only at h1 h2 ⊢
    change deriv γ 0 0 = 0
    have hsc := hd_scale (fun u => γ u 0) hx2 0
    rw [mul_zero] at hsc
    change deriv (fun u => τ u 0) 0 = a * deriv (fun u => γ u 0) 0 at hsc
    change 0 = deriv (fun u => τ u 0) 0 at h2
    rw [← h2] at hsc
    have h0' : deriv (fun u => γ u 0) 0 = 0 := (mul_eq_zero.mp hsc.symm).resolve_left ha
    change deriv γ 0 0 = deriv (fun s => γ s 0) 0 at h1
    rw [h1, h0']
  · dsimp only at h1 h2 ⊢
    change deriv γ 0 1 = 0
    have hsc := hd_scale (fun u => γ u 1) hy2 0
    rw [mul_zero] at hsc
    change deriv (fun u => τ u 1) 0 = a * deriv (fun u => γ u 1) 0 at hsc
    change 0 = deriv (fun u => τ u 1) 0 at h2
    rw [← h2] at hsc
    have h1' : deriv (fun u => γ u 1) 0 = 0 := (mul_eq_zero.mp hsc.symm).resolve_left ha
    change deriv γ 0 1 = deriv (fun s => γ s 1) 0 at h1
    rw [h1, h1']

private lemma range_reparam_eq {α : Type*} (γ : ℝ → α) {a : ℝ} (ha : a ≠ 0) :
    Set.range (fun t => γ (a * t)) = Set.range γ := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨a * t, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨s / a, by simp [mul_div_cancel₀ _ ha]⟩

private lemma nonhoriz_y_surjective (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hfifth : FifthPostulate g) (τ : ℝ → Fin 2 → ℝ) (hτ : IsCompleteGeodesic g τ)
    (hy0 : deriv (fun s => τ s 1) 0 ≠ 0) :
    ∀ c : ℝ, ∃ t : ℝ, τ t 1 = c := by
  intro c
  by_cases hcb : τ 0 1 = c
  · exact ⟨0, hcb⟩
  let γc : ℝ → Fin 2 → ℝ := fun t => ![0 + 1 * t, c]
  have hγc : IsCompleteGeodesic g γc := horizontal_geodesic f hf hf_pos g hg 0 c 1 one_ne_zero
  have hp_not : τ 0 ∉ Set.range γc := by
    rintro ⟨t, ht⟩
    have := congrArg (fun q : Fin 2 → ℝ => q 1) ht
    simp [γc] at this
    exact hcb this.symm
  obtain ⟨σ, _, hσ0, _, huniq⟩ := hfifth γc hγc (τ 0) hp_not
  let σh : ℝ → Fin 2 → ℝ := fun t => ![τ 0 0 + 1 * t, τ 0 1]
  have hσh : IsCompleteGeodesic g σh :=
    horizontal_geodesic f hf hf_pos g hg (τ 0 0) (τ 0 1) 1 one_ne_zero
  have hσh_disj : Disjoint (Set.range σh) (Set.range γc) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    have := congrArg (fun q : Fin 2 → ℝ => q 1) ht₂
    simp [σh, γc] at this
    exact hcb this.symm
  obtain ⟨a₀, ha₀, hσh_eq⟩ := huniq σh hσh (by ext i; fin_cases i <;> simp [σh]) hσh_disj
  by_contra! hmiss
  have hτ_disj : Disjoint (Set.range τ) (Set.range γc) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    have := congrArg (fun q : Fin 2 → ℝ => q 1) ht₂
    simp [γc] at this
    exact hmiss t₁ this.symm
  obtain ⟨a₁, ha₁, hτ_eq⟩ := huniq τ hτ rfl hτ_disj
  have hconst : (fun t => τ t 1) = fun _ => τ 0 1 := by
    ext t
    have h1 := congrArg (fun q : Fin 2 → ℝ => q 1) (hτ_eq t)
    have h2 := congrArg (fun q : Fin 2 → ℝ => q 1) (hσh_eq (a₁ * t / a₀))
    rw [mul_div_cancel₀ _ ha₀] at h2
    rw [h1, ← h2]
    rfl
  rw [hconst] at hy0
  simp at hy0

private lemma nonhoriz_y_tendsto (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hfifth : FifthPostulate g) (τ : ℝ → Fin 2 → ℝ) (hτ : IsCompleteGeodesic g τ)
    (hy0 : 0 < deriv (fun s => τ s 1) 0) :
    StrictMono (fun s => τ s 1) ∧
    Tendsto (fun s => τ s 1) atTop atTop ∧
    Tendsto (fun s => τ s 1) atBot atBot := by
  have hsurj : ∀ c : ℝ, ∃ t : ℝ, τ t 1 = c :=
    nonhoriz_y_surjective f hf hf_pos g hg hfifth τ hτ hy0.ne'
  have hpos_deriv : ∀ t : ℝ, 0 < deriv (fun s => τ s 1) t := by
    intro t
    have hcl := clairaut_constant f hf hf_pos g hg τ hτ.1 t
    have hC0 : 0 < f (τ 0 0) ^ 2 * deriv (fun s => τ s 1) 0 :=
      mul_pos (pow_pos (hf_pos _) 2) hy0
    rw [← hcl] at hC0
    exact pos_of_mul_pos_right hC0 (pow_nonneg (hf_pos _).le 2)
  have hy2 := (geodesic_coords_smooth hτ.1.1).2
  have hmono : StrictMono (fun s => τ s 1) :=
    strictMono_of_deriv_pos (fun t => hpos_deriv t)
  refine ⟨hmono, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨t₀, ht₀⟩ := hsurj M
    exact ⟨t₀, fun t ht => ht₀ ▸ hmono.monotone ht⟩
  · rw [tendsto_atBot_atBot]
    intro M
    obtain ⟨t₀, ht₀⟩ := hsurj M
    exact ⟨t₀, fun t ht => ht₀ ▸ hmono.monotone ht⟩

private lemma reflect_geodesic (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (g' : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg' : ∀ x : Fin 2 → ℝ,
      g' x 0 0 = 1 ∧ g' x 0 1 = 0 ∧ g' x 1 0 = 0 ∧ g' x 1 1 = f (-x 0) ^ 2)
    (γ : ℝ → Fin 2 → ℝ) :
    IsCompleteGeodesic g γ ↔ IsCompleteGeodesic g' (fun t => ![-γ t 0, γ t 1]) := by
  let f' : ℝ → ℝ := fun u => f (-u)
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f' := hf.comp contDiff_neg
  have hf'_pos : ∀ u, 0 < f' u := fun u => hf_pos (-u)
  have hderiv_f' : ∀ u, deriv f' u = -deriv f (-u) := by
    intro u
    have h := (hf.differentiable (by simp)).differentiableAt (x := -u).hasDerivAt.comp u
      (hasDerivAt_neg u)
    simpa only [Function.comp_def, mul_neg_one] using h.deriv
  let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![-x 0, x 1]
  have hR_sm : ContDiff ℝ 2 R := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_neg.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff
  have hR_inv : ∀ x, R (R x) = x := by
    intro x; ext i; fin_cases i <;> simp [R]
  have hR_inj : Function.Injective R := fun x y h => by
    have := congrArg R h; rwa [hR_inv, hR_inv] at this
  have hcoord : ∀ (γ₀ : ℝ → Fin 2 → ℝ),
      (IsGeodesic g γ₀ ↔ IsGeodesic g' (fun t => R (γ₀ t))) := by
    intro γ₀
    rw [isGeodesic_iff_coords f hf hf_pos g hg, isGeodesic_iff_coords f' hf' hf'_pos g' hg']
    have hneg_d : ContDiff ℝ 2 (fun s => γ₀ s 0) →
        ∀ t, deriv (fun s => -γ₀ s 0) t = -deriv (fun s => γ₀ s 0) t := fun _ t => deriv.neg
    have hneg_d2 : ContDiff ℝ 2 (fun s => γ₀ s 0) →
        ∀ t, deriv (deriv (fun s => -γ₀ s 0)) t = -deriv (deriv (fun s => γ₀ s 0)) t := by
      intro hc t
      have hfn : deriv (fun s => -γ₀ s 0) = -deriv (fun u => γ₀ u 0) :=
        funext fun s => deriv.neg
      rw [hfn, deriv.neg]
    constructor
    · rintro ⟨hc, hx, hy⟩
      have hsm := geodesic_coords_smooth hc
      refine ⟨hR_sm.comp hc, fun t => ?_, fun t => ?_⟩
      · change deriv (deriv (fun s => -γ₀ s 0)) t =
          f' (-γ₀ t 0) * deriv f' (-γ₀ t 0) * deriv (fun s => γ₀ s 1) t ^ 2
        rw [hneg_d2 hsm.1, hx t, hderiv_f']
        simp [f']
      · change deriv (deriv (fun s => γ₀ s 1)) t =
          -2 * (deriv f' (-γ₀ t 0) / f' (-γ₀ t 0)) *
            deriv (fun s => -γ₀ s 0) t * deriv (fun s => γ₀ s 1) t
        rw [hy t, hneg_d hsm.1, hderiv_f']
        simp [f']
        ring
    · rintro ⟨hc', hx', hy'⟩
      have hγ₀_eq : γ₀ = fun t => R (R (γ₀ t)) := funext fun t => (hR_inv _).symm
      have hc : ContDiff ℝ 2 γ₀ := hγ₀_eq ▸ hR_sm.comp hc'
      have hsm := geodesic_coords_smooth hc
      refine ⟨hc, fun t => ?_, fun t => ?_⟩
      · have hx't := hx' t
        change deriv (deriv (fun s => -γ₀ s 0)) t =
          f' (-γ₀ t 0) * deriv f' (-γ₀ t 0) * deriv (fun s => γ₀ s 1) t ^ 2 at hx't
        rw [hneg_d2 hsm.1, hderiv_f'] at hx't
        simp [f'] at hx't
        linarith
      · have hy't := hy' t
        change deriv (deriv (fun s => γ₀ s 1)) t =
          -2 * (deriv f' (-γ₀ t 0) / f' (-γ₀ t 0)) *
            deriv (fun s => -γ₀ s 0) t * deriv (fun s => γ₀ s 1) t at hy't
        rw [hneg_d hsm.1, hderiv_f'] at hy't
        simp [f'] at hy't
        rw [hy't]
        ring
  constructor
  · rintro ⟨hgeo, hnz⟩
    refine ⟨(hcoord γ).mp hgeo, ?_⟩
    intro h0
    apply hnz
    have hc := (isGeodesic_iff_coords f hf hf_pos g hg γ).mp hgeo |>.1
    have hc' := (isGeodesic_iff_coords f' hf' hf'_pos g' hg' (fun t => R (γ t))).mp
      ((hcoord γ).mp hgeo) |>.1
    ext i
    have hd0 := (deriv_coord_eq (hc.differentiable (by simp)).differentiableAt (t := 0) i).symm
    have hd0' := (deriv_coord_eq (hc'.differentiable (by simp)).differentiableAt (t := 0) i).symm
    rw [h0] at hd0'
    simp only [Pi.zero_apply] at hd0'
    fin_cases i
    · dsimp only at hd0 hd0' ⊢
      have : deriv (fun s => -γ s 0) 0 = -deriv (fun s => γ s 0) 0 := deriv.neg
      change 0 = deriv (fun s => -γ s 0) 0 at hd0'
      rw [this] at hd0'
      change deriv γ 0 0 = 0
      change deriv γ 0 0 = deriv (fun s => γ s 0) 0 at hd0
      linarith [hd0, hd0']
    · dsimp only at hd0 hd0' ⊢
      change 0 = deriv (fun s => γ s 1) 0 at hd0'
      change deriv γ 0 1 = 0
      change deriv γ 0 1 = deriv (fun s => γ s 1) 0 at hd0
      linarith [hd0, hd0']
  · rintro ⟨hgeo', hnz'⟩
    refine ⟨(hcoord γ).mpr hgeo', ?_⟩
    intro h0
    apply hnz'
    have hc' := (isGeodesic_iff_coords f' hf' hf'_pos g' hg' (fun t => R (γ t))).mp hgeo' |>.1
    have hc := (isGeodesic_iff_coords f hf hf_pos g hg γ).mp ((hcoord γ).mpr hgeo') |>.1
    ext i
    have hd0 := (deriv_coord_eq (hc.differentiable (by simp)).differentiableAt (t := 0) i).symm
    have hd0' := (deriv_coord_eq (hc'.differentiable (by simp)).differentiableAt (t := 0) i).symm
    rw [h0] at hd0
    simp only [Pi.zero_apply] at hd0
    fin_cases i
    · dsimp only at hd0 hd0' ⊢
      rw [hd0']
      have : deriv (fun s => -γ s 0) 0 = -deriv (fun s => γ s 0) 0 := deriv.neg
      change deriv (fun s => -γ s 0) 0 = 0
      change 0 = deriv (fun s => γ s 0) 0 at hd0
      rw [this, ← hd0, neg_zero]
    · dsimp only at hd0 hd0' ⊢
      rw [hd0']
      change deriv (fun s => γ s 1) 0 = 0
      change 0 = deriv (fun s => γ s 1) 0 at hd0
      exact hd0.symm

private lemma case_crit_not_global_max (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hcomp : IsGeodesicallyComplete g) (hfifth : FifthPostulate g)
    (a : ℝ) (ha : deriv f a = 0) (b : ℝ) (hab : f a < f b) : False := by
  have hne : b ≠ a := by rintro rfl; exact (lt_irrefl _ hab)
  let γ : ℝ → Fin 2 → ℝ := fun t => ![a, t]
  have hγ : IsCompleteGeodesic g γ := vertical_geodesic f hf hf_pos g hg a ha
  let p : Fin 2 → ℝ := ![b, 0]
  have hp : p ∉ Set.range γ := by
    rintro ⟨t, ht⟩
    have := congrArg (fun q : Fin 2 → ℝ => q 0) ht
    simp [p, γ] at this
    exact hne this.symm
  obtain ⟨σ, hσ, hσ0, _, huniq⟩ := hfifth γ hγ p hp
  have hfa_lt : f a / f b < 1 := (div_lt_one (hf_pos b)).mpr hab
  let v₁ : ℝ := (1 + f a / f b) / 2
  let v₂ : ℝ := (1 + 2 * (f a / f b)) / 3
  have hv₁_lo : f a / f b < v₁ := by dsimp [v₁]; linarith
  have hv₁_hi : v₁ < 1 := by dsimp [v₁]; linarith
  have hv₂_lo : f a / f b < v₂ := by dsimp [v₂]; linarith
  have hv₂_hi : v₂ < 1 := by dsimp [v₂]; linarith
  have hv₁_pos : 0 < v₁ := lt_trans (div_pos (hf_pos a) (hf_pos b)) hv₁_lo
  have hv₂_pos : 0 < v₂ := lt_trans (div_pos (hf_pos a) (hf_pos b)) hv₂_lo
  have hne_v : v₁ ≠ v₂ := by
    dsimp [v₁, v₂]
    linarith
  have mk_disj : ∀ v : ℝ, f a / f b < v → v < 1 →
      ∃ τ : ℝ → Fin 2 → ℝ, IsCompleteGeodesic g τ ∧ τ 0 = p ∧
        Disjoint (Set.range τ) (Set.range γ) ∧
        deriv (fun s => τ s 0) 0 = Real.sqrt (1 - v ^ 2) ∧
        deriv (fun s => τ s 1) 0 = v / f b := by
    intro v hv_lo hv_hi
    have hv_pos : 0 < v := lt_trans (div_pos (hf_pos a) (hf_pos b)) hv_lo
    let u₀ : ℝ := Real.sqrt (1 - v ^ 2)
    have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (by nlinarith)
    have hu₀_sq : u₀ ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by nlinarith)
    obtain ⟨τ, hτ_geo, hτ0, hτ_d⟩ := hcomp p ![u₀, v / f b]
    have hτ_nz : deriv τ 0 ≠ 0 := by
      intro h0
      rw [h0] at hτ_d
      have := congrArg (fun q : Fin 2 → ℝ => q 0) hτ_d
      simp at this
      linarith
    have hτ : IsCompleteGeodesic g τ := ⟨hτ_geo, hτ_nz⟩
    have hd0 : deriv (fun s => τ s 0) 0 = u₀ := by
      rw [deriv_coord_eq (hτ_geo.1.differentiable (by simp)).differentiableAt 0, hτ_d]; rfl
    have hd1 : deriv (fun s => τ s 1) 0 = v / f b := by
      rw [deriv_coord_eq (hτ_geo.1.differentiable (by simp)).differentiableAt 1, hτ_d]; rfl
    have hC0 : f (τ 0 0) ^ 2 * deriv (fun s => τ s 1) 0 = f b * v := by
      rw [hτ0, hd1]
      change f b ^ 2 * (v / f b) = f b * v
      field_simp [(hf_pos b).ne']
    have hE0 : deriv (fun s => τ s 0) 0 ^ 2 + f (τ 0 0) ^ 2 * deriv (fun s => τ s 1) 0 ^ 2 = 1 := by
      rw [hτ0, hd0, hd1, hu₀_sq]
      change 1 - v ^ 2 + f b ^ 2 * (v / f b) ^ 2 = 1
      field_simp [(hf_pos b).ne']
      ring
    have hdisj : Disjoint (Set.range τ) (Set.range γ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
      have hxt : τ t 0 = a := by
        have := congrArg (fun q : Fin 2 → ℝ => q 0) hs
        simpa [γ] using this.symm
      have hCt := clairaut_constant f hf hf_pos g hg τ hτ_geo t
      have hEt := energy_constant f hf hf_pos g hg τ hτ_geo t
      rw [hC0] at hCt
      rw [hE0] at hEt
      have hsq_le : f (τ t 0) ^ 2 * deriv (fun s => τ s 1) t ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (deriv (fun s => τ s 0) t)]
      have hC_sq : (f b * v) ^ 2 ≤ f (τ t 0) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsq_le (pow_nonneg (hf_pos (τ t 0)).le 2)
        have hsq' : (f (τ t 0) ^ 2 * deriv (fun s => τ s 1) t) ^ 2 =
            f (τ t 0) ^ 2 * (f (τ t 0) ^ 2 * deriv (fun s => τ s 1) t ^ 2) := by ring
        rw [← hsq', hCt] at hm
        linarith
      rw [hxt] at hC_sq
      have hlt : f a < f b * v := by
        have := (div_lt_iff₀ (hf_pos b)).mp hv_lo
        linarith
      have hlt_sq : f a ^ 2 < (f b * v) ^ 2 :=
        pow_lt_pow_left₀ hlt (hf_pos a).le two_ne_zero
      linarith
    exact ⟨τ, hτ, hτ0, hdisj, hd0, hd1⟩
  obtain ⟨τ₁, hτ₁, hτ₁0, hτ₁d, h1d0, h1d1⟩ := mk_disj v₁ hv₁_lo hv₁_hi
  obtain ⟨τ₂, hτ₂, hτ₂0, hτ₂d, h2d0, h2d1⟩ := mk_disj v₂ hv₂_lo hv₂_hi
  obtain ⟨c₁, hc₁, heq₁⟩ := huniq τ₁ hτ₁ hτ₁0 hτ₁d
  obtain ⟨c₂, hc₂, heq₂⟩ := huniq τ₂ hτ₂ hτ₂0 hτ₂d
  have hcσ₁0 : deriv (fun s => τ₁ s 0) 0 = c₁ * deriv (fun s => σ s 0) 0 := by
    have hfn : (fun s => τ₁ s 0) = (fun s => σ s 0) ∘ (fun s => c₁ * s) :=
      funext fun s => congrFun (heq₁ s) 0
    have hσ0c : HasDerivAt (fun s => σ s 0) (deriv (fun s => σ s 0) (c₁ * 0)) (c₁ * 0) :=
      ((geodesic_coords_smooth hσ.1.1).1.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [hfn, (hσ0c.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).deriv]
    simp [mul_comm]
  have hcσ₁1 : deriv (fun s => τ₁ s 1) 0 = c₁ * deriv (fun s => σ s 1) 0 := by
    have hfn : (fun s => τ₁ s 1) = (fun s => σ s 1) ∘ (fun s => c₁ * s) :=
      funext fun s => congrFun (heq₁ s) 1
    have hσ1c : HasDerivAt (fun s => σ s 1) (deriv (fun s => σ s 1) (c₁ * 0)) (c₁ * 0) :=
      ((geodesic_coords_smooth hσ.1.1).2.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [hfn, (hσ1c.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).deriv]
    simp [mul_comm]
  have hcσ₂0 : deriv (fun s => τ₂ s 0) 0 = c₂ * deriv (fun s => σ s 0) 0 := by
    have hfn : (fun s => τ₂ s 0) = (fun s => σ s 0) ∘ (fun s => c₂ * s) :=
      funext fun s => congrFun (heq₂ s) 0
    have hσ0c : HasDerivAt (fun s => σ s 0) (deriv (fun s => σ s 0) (c₂ * 0)) (c₂ * 0) :=
      ((geodesic_coords_smooth hσ.1.1).1.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [hfn, (hσ0c.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c₂)).deriv]
    simp [mul_comm]
  have hcσ₂1 : deriv (fun s => τ₂ s 1) 0 = c₂ * deriv (fun s => σ s 1) 0 := by
    have hfn : (fun s => τ₂ s 1) = (fun s => σ s 1) ∘ (fun s => c₂ * s) :=
      funext fun s => congrFun (heq₂ s) 1
    have hσ1c : HasDerivAt (fun s => σ s 1) (deriv (fun s => σ s 1) (c₂ * 0)) (c₂ * 0) :=
      ((geodesic_coords_smooth hσ.1.1).2.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [hfn, (hσ1c.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c₂)).deriv]
    simp [mul_comm]
  have hsq1 : (c₁ ^ 2) * (deriv (fun s => σ s 0) 0 ^ 2 + f b ^ 2 * deriv (fun s => σ s 1) 0 ^ 2) = 1 := by
    have hE : deriv (fun s => τ₁ s 0) 0 ^ 2 + f b ^ 2 * deriv (fun s => τ₁ s 1) 0 ^ 2 = 1 := by
      rw [h1d0, h1d1, Real.sq_sqrt (by nlinarith)]
      field_simp [(hf_pos b).ne']
      ring
    rw [← hE, hcσ₁0, hcσ₁1]
    ring
  have hsq2 : (c₂ ^ 2) * (deriv (fun s => σ s 0) 0 ^ 2 + f b ^ 2 * deriv (fun s => σ s 1) 0 ^ 2) = 1 := by
    have hE : deriv (fun s => τ₂ s 0) 0 ^ 2 + f b ^ 2 * deriv (fun s => τ₂ s 1) 0 ^ 2 = 1 := by
      rw [h2d0, h2d1, Real.sq_sqrt (by nlinarith)]
      field_simp [(hf_pos b).ne']
      ring
    rw [← hE, hcσ₂0, hcσ₂1]
    ring
  have hc_sq : c₁ ^ 2 = c₂ ^ 2 := by
    have hpos : deriv (fun s => σ s 0) 0 ^ 2 + f b ^ 2 * deriv (fun s => σ s 1) 0 ^ 2 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hsq1
      norm_num at hsq1
    exact mul_right_cancel₀ hpos (hsq1.trans hsq2.symm)
  have hc_sign : c₁ = c₂ ∨ c₁ = -c₂ := sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq
  have hd0_1_pos : 0 < deriv (fun s => τ₁ s 0) 0 := h1d0 ▸ Real.sqrt_pos.mpr (by nlinarith)
  have hd0_2_pos : 0 < deriv (fun s => τ₂ s 0) 0 := h2d0 ▸ Real.sqrt_pos.mpr (by nlinarith)
  have hdσ_ne : deriv (fun s => σ s 0) 0 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hcσ₁0
    linarith
  have hc_eq : c₁ = c₂ := by
    rcases hc_sign with rfl | hneg
    · rfl
    · exfalso
      rw [hneg, neg_mul] at hcσ₁0
      nlinarith [hcσ₁0, hcσ₂0, hd0_1_pos, hd0_2_pos]
  rw [hc_eq] at hcσ₁1
  have h12 : v₁ / f b = v₂ / f b := by
    rw [← h1d1, ← h2d1, hcσ₁1, hcσ₂1]
  exact hne_v ((div_left_inj' (hf_pos b).ne').mp h12)

private lemma case_global_max_left (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hfifth : FifthPostulate g)
    (h_no_crit_lt : ∀ c, deriv f c = 0 → ∀ x, f x ≤ f c)
    (a b : ℝ) (ha : deriv f a = 0) (hba : b < a) (hfb : f b < f a) : False := by
  have hnondec : ∀ x ≤ a, 0 ≤ deriv f x := by
    intro x hx
    by_contra! hneg
    have hxa : x < a := lt_of_le_of_ne hx (by rintro rfl; linarith)
    have hlim : Tendsto (fun t => t⁻¹ * (f (x + t) - f x)) (𝓝[>] 0) (𝓝 (deriv f x)) := by
      simpa [smul_eq_mul] using
        ((hf.differentiable (by simp)).differentiableAt (x := x)).hasDerivAt.tendsto_slope_zero_right
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (-deriv f x) (by linarith)
    let t : ℝ := min (δ / 2) ((a - x) / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
    have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (by linarith)
    have ht_lt_ax : t < a - x := (min_le_right _ _).trans_lt (by linarith)
    have hdist : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ
    have hslope := hδ ht_pos hdist
    have hneg_slope : t⁻¹ * (f (x + t) - f x) < 0 := by
      have := (abs_lt.mp (by simpa [Real.dist_eq] using hslope)).2
      linarith
    have hflt : f (x + t) < f x := by
      have hsub : f (x + t) - f x < 0 := by
        by_contra! hge
        have : 0 ≤ t⁻¹ * (f (x + t) - f x) := mul_nonneg (inv_nonneg.mpr ht_pos.le) hge
        linarith
      linarith
    have hfa_ge : f x ≤ f a := h_no_crit_lt a ha x
    obtain ⟨c, hc_mem, hc_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨x, Set.left_mem_Icc.mpr hxa.le⟩ hf.continuous.continuousOn
    have hc_le_xt : f c ≤ f (x + t) :=
      hc_min ⟨by linarith, by linarith⟩
    have hc_ne_x : c ≠ x := by
      rintro rfl
      linarith
    have hc_ne_a : c ≠ a := by
      rintro rfl
      linarith
    have hc_oo : c ∈ Set.Ioo x a :=
      ⟨lt_of_le_of_ne hc_mem.1 hc_ne_x.symm, lt_of_le_of_ne hc_mem.2 hc_ne_a⟩
    have hloc : IsLocalMin f c := hc_min.isLocalMin (Icc_mem_nhds hc_oo.1 hc_oo.2)
    have hderiv_c : deriv f c = 0 := hloc.deriv_eq_zero
    have hca := h_no_crit_lt c hderiv_c a
    linarith
  let γ : ℝ → Fin 2 → ℝ := fun t => ![a, t]
  have hγ : IsCompleteGeodesic g γ := vertical_geodesic f hf hf_pos g hg a ha
  let p : Fin 2 → ℝ := ![b, 0]
  have hp : p ∉ Set.range γ := by
    rintro ⟨t, ht⟩
    have := congrArg (fun q : Fin 2 → ℝ => q 0) ht
    simp [p, γ] at this
    linarith
  obtain ⟨τ, hτ, hτ0, hτ_disj, _⟩ := hfifth γ hγ p hp
  have hτ_ne : ∀ t : ℝ, τ t 0 ≠ a := by
    intro t ht
    apply Set.disjoint_left.mp hτ_disj ⟨t, rfl⟩
    refine ⟨τ t 1, ?_⟩
    ext i
    fin_cases i
    · exact ht.symm
    · rfl
  have hτ_lt : ∀ t : ℝ, τ t 0 < a := by
    intro t
    by_contra! hge
    have h0_lt : τ 0 0 < a := by simp [hτ0, p, hba]
    rcases le_total 0 t with ht | ht
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht
        ((geodesic_coords_smooth hτ.1.1).1.continuous.continuousOn) ⟨h0_lt.le, hge⟩
      exact hτ_ne s hs
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht
        ((geodesic_coords_smooth hτ.1.1).1.continuous.continuousOn) ⟨h0_lt.le, hge⟩
      exact hτ_ne s hs
  obtain ⟨hc, hx2, hy2⟩ := (isGeodesic_iff_coords f hf hf_pos g hg τ).mp hτ.1
  let x : ℝ → ℝ := fun s => τ s 0
  let y : ℝ → ℝ := fun s => τ s 1
  have hdx_nonneg : ∀ t : ℝ, 0 ≤ deriv (deriv x) t := by
    intro t
    rw [hx2 t]
    exact mul_nonneg (mul_nonneg (hf_pos _).le (hnondec (x t) (hτ_lt t).le)) (sq_nonneg _)
  have hdx_mono : Monotone (deriv x) :=
    monotone_of_deriv_nonneg (geodesic_coords_smooth hc).1.differentiable_deriv_two hdx_nonneg
  have hdx_zero : ∀ t : ℝ, deriv x t = 0 := by
    intro t
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
    · let T : ℝ := t + (a - x t) / deriv x t - 1
      have hdiv_neg : (a - x t) / deriv x t < 0 :=
        div_neg_of_pos_of_neg (sub_pos.mpr (hτ_lt t)) hlt0
      have hT_lt : T < t := by dsimp [T]; linarith
      have hanti : ∀ s ∈ Set.Icc T t, deriv x s ≤ deriv x t := fun s hs => hdx_mono hs.2
      have hmvt := exists_hasDerivAt_eq_slope x (deriv x) hT_lt
        (geodesic_coords_smooth hc).1.continuous.continuousOn
        (fun s _ => ((geodesic_coords_smooth hc).1.differentiable (by simp)).differentiableAt.hasDerivAt)
      obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
      have hle_slope : deriv x c ≤ deriv x t := hanti c ⟨hc_mem.1.le, hc_mem.2.le⟩
      rw [hc_eq] at hle_slope
      have htT_pos : 0 < t - T := sub_pos.mpr hT_lt
      have hdiff_le : x t - x T ≤ (t - T) * deriv x t := by
        have := (div_le_iff₀ htT_pos).mp hle_slope
        linarith
      have hbad : a ≤ x T := by
        dsimp [T] at hdiff_le
        have hcalc : (t - (t + (a - x t) / deriv x t - 1)) * deriv x t =
            -(a - x t) + deriv x t := by
          have hne' : deriv x t ≠ 0 := hlt0.ne
          field_simp [hne']
          ring
        rw [hcalc] at hdiff_le
        linarith
      exact (hτ_lt T).not_ge hbad
    · let T : ℝ := t + (a - x t) / deriv x t + 1
      have hdiv_pos : 0 < (a - x t) / deriv x t :=
        div_pos (sub_pos.mpr (hτ_lt t)) hgt0
      have hT_gt : t < T := by dsimp [T]; linarith
      have hmono_on : ∀ s ∈ Set.Icc t T, deriv x t ≤ deriv x s := fun s hs => hdx_mono hs.1
      have hmvt := exists_hasDerivAt_eq_slope x (deriv x) hT_gt
        (geodesic_coords_smooth hc).1.continuous.continuousOn
        (fun s _ => ((geodesic_coords_smooth hc).1.differentiable (by simp)).differentiableAt.hasDerivAt)
      obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
      have hge_slope : deriv x t ≤ deriv x c := hmono_on c ⟨hc_mem.1.le, hc_mem.2.le⟩
      rw [hc_eq] at hge_slope
      have hTt_pos : 0 < T - t := sub_pos.mpr hT_gt
      have hdiff_ge : (T - t) * deriv x t ≤ x T - x t := by
        have := (le_div_iff₀ hTt_pos).mp hge_slope
        linarith
      have hbad : a ≤ x T := by
        dsimp [T] at hdiff_ge
        have hcalc : (t + (a - x t) / deriv x t + 1 - t) * deriv x t =
            (a - x t) + deriv x t := by
          have hne' : deriv x t ≠ 0 := hgt0.ne'
          field_simp [hne']
          ring
        rw [hcalc] at hdiff_ge
        linarith
      exact (hτ_lt T).not_ge hbad
  have hdx2_0 : deriv (deriv x) 0 = 0 := by
    have hfn : deriv x = fun _ => 0 := funext hdx_zero
    rw [hfn]
    simp
  have hdy_ne : deriv y 0 ≠ 0 := by
    intro hdy0
    apply hτ.2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.zero_apply]
      rw [← deriv_coord_eq (hc.differentiable (by simp)).differentiableAt 0]
      exact hdx_zero 0
    · simp only [Fin.mk_one, Pi.zero_apply]
      rw [← deriv_coord_eq (hc.differentiable (by simp)).differentiableAt 1]
      exact hdy0
  have hxeq : x 0 = b := by simp [x, hτ0, p]
  have hprod0 := hx2 0
  dsimp only [x] at hxeq
  rw [hdx2_0, hxeq] at hprod0
  have hdfb0 : deriv f b = 0 := by
    rcases mul_eq_zero.mp hprod0.symm with h1 | h2
    · rcases mul_eq_zero.mp h1 with hf0 | hdfb
      · exact absurd hf0 (hf_pos b).ne'
      · exact hdfb
    · exact absurd (sq_eq_zero_iff.mp h2) hdy_ne
  exact (h_no_crit_lt b hdfb0 a).not_gt hfb

private lemma deriv_ge_on_Ici_of_convex {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ'' : ∀ t, 0 ≤ deriv (deriv φ) t) {s t : ℝ} (hst : s ≤ t) :
    (t - s) * deriv φ s ≤ φ t - φ s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hmono : Monotone (deriv φ) :=
      monotone_of_deriv_nonneg hφ.differentiable_deriv_two hφ''
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt
      hφ.continuous.continuousOn
      (fun u _ => (hφ.differentiable (by simp)).differentiableAt.hasDerivAt)
    have hle : deriv φ s ≤ (φ t - φ s) / (t - s) := by
      rw [← hc_eq]
      exact hmono hc_mem.1.le
    rw [mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hle

private lemma isometry_flip_y (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (γ : ℝ → Fin 2 → ℝ) (hγ : IsCompleteGeodesic g γ) :
    IsCompleteGeodesic g (fun t => ![γ (-t) 0, -γ (-t) 1]) := by
  let τ : ℝ → Fin 2 → ℝ := fun t => ![γ (-t) 0, -γ (-t) 1]
  obtain ⟨hc, hx, hy⟩ := (isGeodesic_iff_coords f hf hf_pos g hg γ).mp hγ.1
  obtain ⟨hx2, hy2⟩ := geodesic_coords_smooth hc
  have hcτ : ContDiff ℝ 2 τ := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact hx2.comp contDiff_neg
    · exact (hy2.comp contDiff_neg).neg
  have hd0 : ∀ t, deriv (fun s => τ s 0) t = -deriv (fun s => γ s 0) (-t) := by
    intro t
    have h := (hx2.differentiable (by simp)).differentiableAt (x := -t).hasDerivAt.comp t
      (hasDerivAt_neg t)
    rw [show (fun s => τ s 0) = (fun s => γ s 0) ∘ Neg.neg from rfl, h.deriv]
    ring
  have hd1 : ∀ t, deriv (fun s => τ s 1) t = deriv (fun s => γ s 1) (-t) := by
    intro t
    have h := ((hy2.differentiable (by simp)).differentiableAt (x := -t).hasDerivAt.comp t
      (hasDerivAt_neg t)).neg
    rw [show (fun s => τ s 1) = -(fun s => γ s 1) ∘ Neg.neg from rfl, h.deriv]
    ring
  have hd20 : ∀ t, deriv (deriv (fun s => τ s 0)) t = deriv (deriv (fun s => γ s 0)) (-t) := by
    intro t
    have hfn : deriv (fun s => τ s 0) = -(deriv (fun u => γ u 0)) ∘ Neg.neg := funext hd0
    have h := (hx2.differentiable_deriv_two.differentiableAt (x := -t).hasDerivAt.comp t
      (hasDerivAt_neg t)).neg
    rw [hfn, h.deriv]
    ring
  have hd21 : ∀ t, deriv (deriv (fun s => τ s 1)) t = -deriv (deriv (fun s => γ s 1)) (-t) := by
    intro t
    have hfn : deriv (fun s => τ s 1) = (deriv (fun u => γ u 1)) ∘ Neg.neg := funext hd1
    have h := hy2.differentiable_deriv_two.differentiableAt (x := -t).hasDerivAt.comp t
      (hasDerivAt_neg t)
    rw [hfn, h.deriv]
    ring
  have hgeo : IsGeodesic g τ := by
    rw [isGeodesic_iff_coords f hf hf_pos g hg]
    refine ⟨hcτ, fun t => ?_, fun t => ?_⟩
    · rw [hd20 t, hd1 t, hx (-t)]
      rfl
    · rw [hd21 t, hd0 t, hd1 t, hy (-t)]
      change _ = -2 * (deriv f (γ (-t) 0) / f (γ (-t) 0)) *
          (-deriv (fun s => γ s 0) (-t)) * deriv (fun s => γ s 1) (-t)
      ring
  refine ⟨hgeo, ?_⟩
  intro h0
  apply hγ.2
  ext i
  have hti := (deriv_coord_eq (hcτ.differentiable (by simp)).differentiableAt (t := 0) i).symm
  have hgi := (deriv_coord_eq (hc.differentiable (by simp)).differentiableAt (t := 0) i).symm
  rw [h0] at hti
  simp only [Pi.zero_apply] at hti
  fin_cases i
  · dsimp only at hti hgi ⊢
    change deriv γ 0 0 = 0
    change deriv γ 0 0 = deriv (fun s => γ s 0) 0 at hgi
    have := hd0 0
    simp only [neg_zero] at this
    change 0 = deriv (fun s => τ s 0) 0 at hti
    rw [this] at hti
    linarith [hti, hgi]
  · dsimp only at hti hgi ⊢
    change deriv γ 0 1 = 0
    change deriv γ 0 1 = deriv (fun s => γ s 1) 0 at hgi
    have := hd1 0
    simp only [neg_zero] at this
    change 0 = deriv (fun s => τ s 1) 0 at hti
    rw [this] at hti
    linarith [hti, hgi]

private lemma dx_sq_lt_aux (a b c y₁ y₂ C₁ C₂ : ℝ)
    (ha : a ^ 2 + c * y₁ ^ 2 = 1) (hb : b ^ 2 + c * y₂ ^ 2 = 1)
    (hc1 : c * y₁ = C₁) (hc2 : c * y₂ = C₂)
    (hc_pos : 0 < c) (hC2_nn : 0 ≤ C₂) (hC_lt : C₂ < C₁) : a ^ 2 < b ^ 2 := by
  have hCsq : C₂ ^ 2 < C₁ ^ 2 := pow_lt_pow_left₀ hC_lt hC2_nn two_ne_zero
  have hc1_sq : c * (c * y₁ ^ 2) = C₁ ^ 2 := by rw [← hc1]; ring
  have hc2_sq : c * (c * y₂ ^ 2) = C₂ ^ 2 := by rw [← hc2]; ring
  have hc_lt : c * y₂ ^ 2 < c * y₁ ^ 2 := by nlinarith
  linarith

private lemma case_strictly_increasing_large_C (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hfifth : FifthPostulate g) (hf_inc : ∀ u, 0 < deriv f u)
    (γ τ : ℝ → Fin 2 → ℝ) (hγ : IsCompleteGeodesic g γ) (hτ : IsCompleteGeodesic g τ)
    (hdisj : Disjoint (Set.range τ) (Set.range γ))
    (hγ0 : γ 0 = ![0, 0]) (hdγ0 : deriv (fun s => γ s 0) 0 = 0)
    (hdγ1 : deriv (fun s => γ s 1) 0 = 1 / f 0)
    (hτ0 : τ 0 = ![1, 0]) (hdτ0 : 0 ≤ deriv (fun s => τ s 0) 0)
    (hCτ_gt : f 0 < f 1 ^ 2 * deriv (fun s => τ s 1) 0)
    (hEτ0 : deriv (fun s => τ s 0) 0 ^ 2 + f 1 ^ 2 * deriv (fun s => τ s 1) 0 ^ 2 = 1) :
    False := by
  have hxγ_0 : γ 0 0 = 0 := by simp [hγ0]
  have hyγ_0 : γ 0 1 = 0 := by simp [hγ0]
  have hxτ_0 : τ 0 0 = 1 := by simp [hτ0]
  have hyτ_0 : τ 0 1 = 0 := by simp [hτ0]
  have hEγ' : ∀ s, deriv (fun u => γ u 0) s ^ 2 +
      f (γ s 0) ^ 2 * deriv (fun u => γ u 1) s ^ 2 = 1 := fun s => by
    rw [energy_constant f hf hf_pos g hg γ hγ.1 s, hxγ_0, hdγ0, hdγ1]
    field_simp [(hf_pos 0).ne']
    ring
  have hCγ' : ∀ s, f (γ s 0) ^ 2 * deriv (fun u => γ u 1) s = f 0 := fun s => by
    rw [clairaut_constant f hf hf_pos g hg γ hγ.1 s, hxγ_0, hdγ1]
    field_simp [(hf_pos 0).ne']
  let Cτ : ℝ := f 1 ^ 2 * deriv (fun u => τ u 1) 0
  have hCτ_pos : 0 < Cτ := lt_trans (hf_pos 0) hCτ_gt
  have hCτ_eq : ∀ t, f (τ t 0) ^ 2 * deriv (fun u => τ u 1) t = Cτ := fun t => by
    rw [clairaut_constant f hf hf_pos g hg τ hτ.1 t, hxτ_0]
  have hEτ' : ∀ t, deriv (fun u => τ u 0) t ^ 2 +
      f (τ t 0) ^ 2 * deriv (fun u => τ u 1) t ^ 2 = 1 := fun t => by
    rw [energy_constant f hf hf_pos g hg τ hτ.1 t, hxτ_0]
    exact hEτ0
  have hdyγ'_pos : ∀ s, 0 < deriv (fun u => γ u 1) s := fun s =>
    pos_of_mul_pos_right ((hCγ' s).symm ▸ hf_pos 0) (pow_nonneg (hf_pos _).le 2)
  have hyγ'_top : Tendsto (fun s => γ s 1) atTop atTop :=
    (nonhoriz_y_tendsto f hf hf_pos g hg hfifth γ hγ (hdyγ'_pos 0)).2.1
  have hdxγ'_pos_deriv : ∀ s, 0 < deriv (deriv (fun u => γ u 0)) s := fun s => by
    rw [((isGeodesic_iff_coords f hf hf_pos g hg γ).mp hγ.1).2.1 s]
    exact mul_pos (mul_pos (hf_pos _) (hf_inc _)) (pow_pos (hdyγ'_pos s) 2)
  have hdxγ'_mono : StrictMono (deriv (fun u => γ u 0)) :=
    strictMono_of_deriv_pos hdxγ'_pos_deriv
  have hdxγ'_pos : ∀ s, 0 < s → 0 < deriv (fun u => γ u 0) s := fun s hs => by
    rw [← hdγ0]; exact hdxγ'_mono hs
  have hxγ'_mono : StrictMonoOn (fun u => γ u 0) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (geodesic_coords_smooth hγ.1.1).1.continuous.continuousOn
      fun u hu => hdxγ'_pos u (by rw [interior_Ici] at hu; exact hu)
  have hxγ'_top : Tendsto (fun s => γ s 0) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have h1 := hdxγ'_pos 1 zero_lt_one
    let T := max 1 (1 + (M - γ 1 0) / deriv (fun u => γ u 0) 1)
    refine ⟨T, fun s hs => ?_⟩
    have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
    have hconv := deriv_ge_on_Ici_of_convex (geodesic_coords_smooth hγ.1.1).1
      (fun t => (hdxγ'_pos_deriv t).le) hs1
    have hT2 : 1 + (M - γ 1 0) / deriv (fun u => γ u 0) 1 ≤ s := (le_max_right _ _).trans hs
    have hmul : M - γ 1 0 ≤ (s - 1) * deriv (fun u => γ u 0) 1 := by
      have := mul_le_mul_of_nonneg_right
        (show (M - γ 1 0) / deriv (fun u => γ u 0) 1 ≤ s - 1 by linarith) h1.le
      rwa [div_mul_cancel₀ _ h1.ne'] at this
    linarith
  have hdyτ'_pos : ∀ t, 0 < deriv (fun u => τ u 1) t := fun t =>
    pos_of_mul_pos_right ((hCτ_eq t).symm ▸ hCτ_pos) (pow_nonneg (hf_pos _).le 2)
  have hdxτ'_pos_deriv : ∀ t, 0 < deriv (deriv (fun u => τ u 0)) t := fun t => by
    rw [((isGeodesic_iff_coords f hf hf_pos g hg τ).mp hτ.1).2.1 t]
    exact mul_pos (mul_pos (hf_pos _) (hf_inc _)) (pow_pos (hdyτ'_pos t) 2)
  have hdxτ'_mono : StrictMono (deriv (fun u => τ u 0)) :=
    strictMono_of_deriv_pos hdxτ'_pos_deriv
  have hdxτ'_pos : ∀ t, 0 < t → 0 < deriv (fun u => τ u 0) t := fun t ht =>
    lt_of_le_of_lt hdτ0 (hdxτ'_mono ht)
  have hxτ'_mono : StrictMonoOn (fun u => τ u 0) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (geodesic_coords_smooth hτ.1.1).1.continuous.continuousOn
      fun u hu => hdxτ'_pos u (by rw [interior_Ici] at hu; exact hu)
  have hxτ'_ge1 : ∀ t, 0 ≤ t → 1 ≤ τ t 0 := fun t ht => by
    simpa [hxτ_0] using hxτ'_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht
  have hxτ'_top : Tendsto (fun t => τ t 0) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have h1 := hdxτ'_pos 1 zero_lt_one
    let T := max 1 (1 + (M - τ 1 0) / deriv (fun u => τ u 0) 1)
    refine ⟨T, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have hconv := deriv_ge_on_Ici_of_convex (geodesic_coords_smooth hτ.1.1).1
      (fun u => (hdxτ'_pos_deriv u).le) ht1
    have hT2 : 1 + (M - τ 1 0) / deriv (fun u => τ u 0) 1 ≤ t := (le_max_right _ _).trans ht
    have hmul : M - τ 1 0 ≤ (t - 1) * deriv (fun u => τ u 0) 1 := by
      have := mul_le_mul_of_nonneg_right
        (show (M - τ 1 0) / deriv (fun u => τ u 0) 1 ≤ t - 1 by linarith) h1.le
      rwa [div_mul_cancel₀ _ h1.ne'] at this
    linarith
  have hex_inv_fn : ∃ inv_x : ℝ → ℝ,
      Continuous inv_x ∧
      (∀ u, 0 < u → 0 < inv_x u) ∧
      (∀ u, 0 < u → γ (inv_x u) 0 = u) ∧
      (∀ u, 0 < u → HasDerivAt inv_x (deriv (fun s => γ s 0) (inv_x u))⁻¹ u) := by
    let ψ : ℝ → ℝ := fun s => if 0 ≤ s then γ s 0 else s
    have hψ_mono : StrictMono ψ := by
      intro a b hab
      by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
      · simp only [ψ, ha, hb, ↓reduceIte]
        exact hxγ'_mono ha hb hab
      · exfalso; exact hb (ha.trans hab.le)
      · simp only [ψ, ha, hb, ↓reduceIte]
        have ha_lt : a < 0 := lt_of_not_ge ha
        have h0_le : 0 ≤ γ b 0 := by
          simpa [hxγ_0] using hxγ'_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) hb hb
        linarith
      · simp only [ψ, ha, hb, ↓reduceIte]
        exact hab
    have hψ_surj : Function.Surjective ψ := by
      intro y
      by_cases hy : y < 0
      · exact ⟨y, by simp [ψ, hy.not_ge]⟩
      · push Not at hy
        obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp hxγ'_top) y
        have hM0 : 0 ≤ max 0 M := le_max_left _ _
        have hyM : y ≤ γ (max 0 M) 0 := hM (max 0 M) (le_max_right _ _)
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hM0
          (geodesic_coords_smooth hγ.1.1).1.continuous.continuousOn
          ⟨by simpa [hxγ_0] using hy, hyM⟩
        exact ⟨s, by simp [ψ, hs_mem.1, hs_eq]⟩
    let ψHomeo : ℝ ≃ₜ ℝ := (hψ_mono.orderIsoOfSurjective ψ hψ_surj).toHomeomorph
    have hψ_inv_pos : ∀ u : ℝ, 0 < u → 0 < ψHomeo.symm u := by
      intro u hu
      by_contra! hle
      have hmem : ψ (ψHomeo.symm u) ≤ 0 := by
        by_cases h0 : ψHomeo.symm u = 0
        · simp [ψ, h0, hxγ_0]
        · have hlt : ψHomeo.symm u < 0 := lt_of_le_of_ne hle h0
          simp [ψ, hlt.not_ge, hlt.le]
      have heq : ψ (ψHomeo.symm u) = u := ψHomeo.apply_symm_apply u
      linarith
    refine ⟨ψHomeo.symm, ψHomeo.symm.continuous, hψ_inv_pos, fun u hu => ?_, fun u hu => ?_⟩
    · have h1 : ψ (ψHomeo.symm u) = u := ψHomeo.apply_symm_apply u
      simpa [ψ, (hψ_inv_pos u hu).le] using h1
    · let s₀ := ψHomeo.symm u
      have hs₀_pos : 0 < s₀ := hψ_inv_pos u hu
      have h_has : HasDerivAt ψ (deriv (fun s => γ s 0) s₀) s₀ := by
        have hγ_deriv : HasDerivAt (fun s => γ s 0) (deriv (fun s => γ s 0) s₀) s₀ :=
          ((geodesic_coords_smooth hγ.1.1).1.differentiable (by simp)).differentiableAt.hasDerivAt
        refine hγ_deriv.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hs₀_pos] with s hs
        simp [ψ, (Set.mem_Ioi.mp hs).le]
      have h_ne : deriv (fun s => γ s 0) s₀ ≠ 0 := (hdxγ'_pos s₀ hs₀_pos).ne'
      have hfg : ∀ᶠ y in 𝓝 u, ψ (ψHomeo.symm y) = y :=
        Eventually.of_forall fun y => ψHomeo.apply_symm_apply y
      exact HasDerivAt.of_local_left_inverse ψHomeo.symm.continuous.continuousAt h_has h_ne hfg
  obtain ⟨inv_x, hinv_cont, hinv_pos, hinv_match, hinv_deriv⟩ := hex_inv_fn
  let s_fn : ℝ → ℝ := fun t => inv_x (τ t 0)
  have hs_pos : ∀ t, 0 ≤ t → 0 < s_fn t := fun t ht =>
    hinv_pos (τ t 0) (lt_of_lt_of_le zero_lt_one (hxτ'_ge1 t ht))
  have hx_match : ∀ t, 0 ≤ t → γ (s_fn t) 0 = τ t 0 := fun t ht =>
    hinv_match (τ t 0) (lt_of_lt_of_le zero_lt_one (hxτ'_ge1 t ht))
  have hs_cont : Continuous s_fn :=
    hinv_cont.comp (geodesic_coords_smooth hτ.1.1).1.continuous
  let φ : ℝ → ℝ := fun t => τ t 1 - (Cτ / f 0) * γ (s_fn t) 1
  have hφ_cont : Continuous φ :=
    (geodesic_coords_smooth hτ.1.1).2.continuous.sub
      (continuous_const.mul ((geodesic_coords_smooth hγ.1.1).2.continuous.comp hs_cont))
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    let φ' : ℝ → ℝ := fun t =>
      deriv (fun u => τ u 1) t -
        (Cτ / f 0) * (deriv (fun u => γ u 1) (s_fn t) *
          ((deriv (fun u => γ u 0) (s_fn t))⁻¹ * deriv (fun u => τ u 0) t))
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Ici 0) hφ_cont.continuousOn
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      have hτ_pos : 0 < τ t 0 := lt_of_lt_of_le zero_lt_one (hxτ'_ge1 t ht.le)
      have hs_deriv : HasDerivAt s_fn
          ((deriv (fun u => γ u 0) (s_fn t))⁻¹ * deriv (fun u => τ u 0) t) t := by
        have h1 : HasDerivAt inv_x (deriv (fun s => γ s 0) (inv_x (τ t 0)))⁻¹ (τ t 0) :=
          hinv_deriv (τ t 0) hτ_pos
        have h2 : HasDerivAt (fun u => τ u 0) (deriv (fun u => τ u 0) t) t :=
          ((geodesic_coords_smooth hτ.1.1).1.differentiable (by simp)).differentiableAt.hasDerivAt
        exact h1.comp t h2
      have hyγ_deriv : HasDerivAt (fun u => γ u 1) (deriv (fun u => γ u 1) (s_fn t)) (s_fn t) :=
        ((geodesic_coords_smooth hγ.1.1).2.differentiable (by simp)).differentiableAt.hasDerivAt
      have hyγ_comp : HasDerivAt (fun u => γ (s_fn u) 1)
          (deriv (fun u => γ u 1) (s_fn t) *
            ((deriv (fun u => γ u 0) (s_fn t))⁻¹ * deriv (fun u => τ u 0) t)) t :=
        hyγ_deriv.comp t hs_deriv
      have hyτ_deriv : HasDerivAt (fun u => τ u 1) (deriv (fun u => τ u 1) t) t :=
        ((geodesic_coords_smooth hτ.1.1).2.differentiable (by simp)).differentiableAt.hasDerivAt
      exact (hyτ_deriv.sub (hyγ_comp.const_mul (Cτ / f 0))).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have hxm : γ (s_fn t) 0 = τ t 0 := hx_match t ht.le
      have hdyτ_eq : deriv (fun u => τ u 1) t = Cτ / f (τ t 0) ^ 2 := by
        rw [← hCτ_eq t]; field_simp [(hf_pos _).ne']
      have hdyγ_eq : deriv (fun u => γ u 1) (s_fn t) = f 0 / f (τ t 0) ^ 2 := by
        rw [← hCγ' (s_fn t), hxm]; field_simp [(hf_pos _).ne']
      have hdxγ_pos_t : 0 < deriv (fun u => γ u 0) (s_fn t) :=
        hdxγ'_pos (s_fn t) (hs_pos t ht.le)
      have hdxτ_pos_t : 0 < deriv (fun u => τ u 0) t := hdxτ'_pos t ht
      have hdx_sq_lt : deriv (fun u => τ u 0) t ^ 2 < deriv (fun u => γ u 0) (s_fn t) ^ 2 :=
        dx_sq_lt_aux _ _ (f (τ t 0) ^ 2) _ _ Cτ (f 0) (hEτ' t)
          (by simpa [hxm] using hEγ' (s_fn t)) (hCτ_eq t) (by simpa [hxm] using hCγ' (s_fn t))
          (pow_pos (hf_pos _) 2) (hf_pos 0).le hCτ_gt
      have hdx_lt : deriv (fun u => τ u 0) t < deriv (fun u => γ u 0) (s_fn t) := by
        nlinarith [hdxγ_pos_t, hdxτ_pos_t]
      have hratio_le : deriv (fun u => τ u 0) t * (deriv (fun u => γ u 0) (s_fn t))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one hdxγ_pos_t).mpr hdx_lt.le
      have hcalc : φ' t =
          (Cτ / f (τ t 0) ^ 2) *
            (1 - deriv (fun u => τ u 0) t * (deriv (fun u => γ u 0) (s_fn t))⁻¹) := by
        dsimp [φ']
        rw [hdyτ_eq, hdyγ_eq]
        field_simp [(hf_pos 0).ne', (hf_pos _).ne']
      rw [hcalc]
      exact mul_nonneg (div_nonneg hCτ_pos.le (sq_nonneg _)) (sub_nonneg.mpr hratio_le)
  have hs_top : Tendsto s_fn atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let M' := max 0 M
    obtain ⟨T0, hT0⟩ := (tendsto_atTop_atTop.mp hxτ'_top) (γ M' 0)
    refine ⟨max 0 T0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have htT : T0 ≤ t := (le_max_right _ _).trans ht
    have hle : γ M' 0 ≤ γ (s_fn t) 0 := by
      rw [hx_match t ht0]
      exact hT0 t htT
    have hM' : M' ≤ s_fn t := by
      by_contra! hlt
      exact hle.not_gt (hxγ'_mono (hs_pos t ht0).le (le_max_left 0 M) hlt)
    exact (le_max_right 0 M).trans hM'
  have hyγs_top : Tendsto (fun t => γ (s_fn t) 1) atTop atTop :=
    hyγ'_top.comp hs_top
  have hcoeff_pos : 0 < Cτ / f 0 - 1 := by
    have : 1 < Cτ / f 0 := (one_lt_div (hf_pos 0)).mpr hCτ_gt
    linarith
  let B : ℝ := ((Cτ / f 0) * γ (s_fn 0) 1 + 1) / (Cτ / f 0 - 1)
  obtain ⟨T1, hT1⟩ := (tendsto_atTop_atTop.mp hyγs_top) B
  let T : ℝ := max 1 T1
  have hT_nonneg : 0 ≤ T := le_trans zero_le_one (le_max_left _ _)
  have hφ_0_le_T : φ 0 ≤ φ T := hφ_mono (Set.mem_Ici.mpr le_rfl) hT_nonneg hT_nonneg
  have hφ0_eq : φ 0 = -(Cτ / f 0) * γ (s_fn 0) 1 := by
    simp [φ, hyτ_0]
  have h_diff_T : 0 < τ T 1 - γ (s_fn T) 1 := by
    have h1 : (Cτ / f 0 - 1) * γ (s_fn T) 1 ≥ (Cτ / f 0) * γ (s_fn 0) 1 + 1 := by
      have hB := hT1 T (le_max_right _ _)
      have := mul_le_mul_of_nonneg_left hB hcoeff_pos.le
      dsimp [B] at this
      rwa [mul_div_cancel₀ _ hcoeff_pos.ne'] at this
    have h2 : -(Cτ / f 0) * γ (s_fn 0) 1 ≤ τ T 1 - (Cτ / f 0) * γ (s_fn T) 1 := by
      simpa [φ, hφ0_eq] using hφ_0_le_T
    linarith
  have h_diff_0 : τ 0 1 - γ (s_fn 0) 1 < 0 := by
    have hs0_pos : 0 < s_fn 0 := hs_pos 0 le_rfl
    have hyγ_s0 : 0 < γ (s_fn 0) 1 := by
      have hmono_y := (nonhoriz_y_tendsto f hf hf_pos g hg hfifth γ hγ (hdyγ'_pos 0)).1
      simpa [hyγ_0] using hmono_y hs0_pos
    rw [hyτ_0]
    linarith
  obtain ⟨t_hit, ht_mem, ht_eq⟩ := intermediate_value_Icc hT_nonneg
    ((geodesic_coords_smooth hτ.1.1).2.continuous.sub
      ((geodesic_coords_smooth hγ.1.1).2.continuous.comp hs_cont)).continuousOn
    ⟨h_diff_0.le, h_diff_T.le⟩
  have hxt_eq : τ t_hit 0 = γ (s_fn t_hit) 0 := (hx_match t_hit ht_mem.1).symm
  have hyt_eq : τ t_hit 1 = γ (s_fn t_hit) 1 := sub_eq_zero.mp ht_eq
  apply Set.disjoint_left.mp hdisj ⟨t_hit, rfl⟩
  refine ⟨s_fn t_hit, ?_⟩
  ext i; fin_cases i <;> [exact hxt_eq.symm; exact hyt_eq.symm]

private lemma case_strictly_increasing (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hcomp : IsGeodesicallyComplete g) (hfifth : FifthPostulate g)
    (hf_inc : ∀ u, 0 < deriv f u) : False := by
  have hf_mono : StrictMono f :=
    strictMono_of_deriv_pos hf_inc
  obtain ⟨γ₀, hγ₀_geo, hγ₀0, hγ₀d⟩ := hcomp ![0, 0] ![0, 1 / f 0]
  have hγ₀_nz : deriv γ₀ 0 ≠ 0 := by
    intro h0
    rw [h0] at hγ₀d
    have := congrArg (fun q : Fin 2 → ℝ => q 1) hγ₀d
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this
    exact absurd this.symm (one_div_ne_zero (hf_pos 0).ne')
  have hγ₀ : IsCompleteGeodesic g γ₀ := ⟨hγ₀_geo, hγ₀_nz⟩
  have hxγ0 : γ₀ 0 0 = 0 := by simp [hγ₀0]
  have hyγ0 : γ₀ 0 1 = 0 := by simp [hγ₀0]
  have hdxγ0 : deriv (fun s => γ₀ s 0) 0 = 0 := by
    rw [deriv_coord_eq (hγ₀_geo.1.differentiable (by simp)).differentiableAt 0, hγ₀d]; rfl
  have hdyγ0 : deriv (fun s => γ₀ s 1) 0 = 1 / f 0 := by
    rw [deriv_coord_eq (hγ₀_geo.1.differentiable (by simp)).differentiableAt 1, hγ₀d]; rfl
  have hdyγ0_pos : 0 < deriv (fun s => γ₀ s 1) 0 := by
    rw [hdyγ0]; exact one_div_pos.mpr (hf_pos 0)
  have hCγ : ∀ t, f (γ₀ t 0) ^ 2 * deriv (fun s => γ₀ s 1) t = f 0 := by
    intro t
    rw [clairaut_constant f hf hf_pos g hg γ₀ hγ₀_geo t, hxγ0, hdyγ0]
    field_simp [(hf_pos 0).ne']
  have hEγ : ∀ t, deriv (fun s => γ₀ s 0) t ^ 2 +
      f (γ₀ t 0) ^ 2 * deriv (fun s => γ₀ s 1) t ^ 2 = 1 := by
    intro t
    rw [energy_constant f hf hf_pos g hg γ₀ hγ₀_geo t, hxγ0, hdxγ0, hdyγ0]
    field_simp [(hf_pos 0).ne']
    ring
  obtain ⟨hyγ_mono, hyγ_top, hyγ_bot⟩ :=
    nonhoriz_y_tendsto f hf hf_pos g hg hfifth γ₀ hγ₀ hdyγ0_pos
  have hyγ_surj : Function.Surjective (fun s => γ₀ s 1) :=
    nonhoriz_y_surjective f hf hf_pos g hg hfifth γ₀ hγ₀ hdyγ0_pos.ne'
  let yγHomeo : ℝ ≃ₜ ℝ := (hyγ_mono.orderIsoOfSurjective _ hyγ_surj).toHomeomorph
  have hyγHomeo_apply : ∀ s, yγHomeo s = γ₀ s 1 := fun _ => rfl
  have hdxγ_pos_deriv : ∀ t, 0 < deriv (deriv (fun s => γ₀ s 0)) t := by
    intro t
    obtain ⟨_, hx_eq, _⟩ := (isGeodesic_iff_coords f hf hf_pos g hg γ₀).mp hγ₀_geo
    rw [hx_eq t]
    have hdy_pos : 0 < deriv (fun s => γ₀ s 1) t := by
      have := hCγ t
      exact pos_of_mul_pos_right (this ▸ hf_pos 0) (pow_nonneg (hf_pos _).le 2)
    exact mul_pos (mul_pos (hf_pos _) (hf_inc _)) (pow_pos hdy_pos 2)
  have hdxγ_mono : StrictMono (deriv (fun s => γ₀ s 0)) :=
    strictMono_of_deriv_pos hdxγ_pos_deriv
  have hdxγ_pos : ∀ s, 0 < s → 0 < deriv (fun u => γ₀ u 0) s := fun s hs => by
    rw [← hdxγ0]; exact hdxγ_mono hs
  have hdxγ_neg : ∀ s, s < 0 → deriv (fun u => γ₀ u 0) s < 0 := fun s hs => by
    rw [← hdxγ0]; exact hdxγ_mono hs
  have hxγ_pos_of_ne : ∀ s, s ≠ 0 → 0 < γ₀ s 0 := by
    intro s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hanti : StrictAntiOn (fun u => γ₀ u 0) (Set.Iic 0) :=
        strictAntiOn_of_deriv_neg (convex_Iic 0)
          (geodesic_coords_smooth hγ₀_geo.1).1.continuous.continuousOn
          fun u hu => hdxγ_neg u (by rw [interior_Iic] at hu; exact hu)
      simpa [hxγ0] using hanti hlt.le (Set.mem_Iic.mpr le_rfl) hlt
    · have hmon : StrictMonoOn (fun u => γ₀ u 0) (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0)
          (geodesic_coords_smooth hγ₀_geo.1).1.continuous.continuousOn
          fun u hu => hdxγ_pos u (by rw [interior_Ici] at hu; exact hu)
      simpa [hxγ0] using hmon (Set.mem_Ici.mpr le_rfl) hgt.le hgt
  have hxγ_top : Tendsto (fun s => γ₀ s 0) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have h1 := hdxγ_pos 1 zero_lt_one
    let T := max 1 (1 + (M - γ₀ 1 0) / deriv (fun u => γ₀ u 0) 1)
    refine ⟨T, fun s hs => ?_⟩
    have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
    have hconv := deriv_ge_on_Ici_of_convex (geodesic_coords_smooth hγ₀_geo.1).1
      (fun t => (hdxγ_pos_deriv t).le) hs1
    have hT2 : 1 + (M - γ₀ 1 0) / deriv (fun u => γ₀ u 0) 1 ≤ s := (le_max_right _ _).trans hs
    have hmul : M - γ₀ 1 0 ≤ (s - 1) * deriv (fun u => γ₀ u 0) 1 := by
      have := mul_le_mul_of_nonneg_right (show (M - γ₀ 1 0) / deriv (fun u => γ₀ u 0) 1 ≤ s - 1 by linarith) h1.le
      rwa [div_mul_cancel₀ _ h1.ne'] at this
    linarith
  let p : Fin 2 → ℝ := ![1, 0]
  have hp_not : p ∉ Set.range γ₀ := by
    rintro ⟨s, hs⟩
    have hs1 : γ₀ s 1 = 0 := by
      have := congrArg (fun q : Fin 2 → ℝ => q 1) hs
      simpa [p] using this
    have hs0 : s = 0 := hyγ_mono.injective (hs1.trans hyγ0.symm)
    subst hs0
    have := congrArg (fun q : Fin 2 → ℝ => q 0) hs
    simp [p, hxγ0] at this
  obtain ⟨τ₀, hτ₀, hτ₀0, hτ₀_disj, _⟩ := hfifth γ₀ hγ₀ p hp_not
  by_cases hdy_zero : deriv (fun s => τ₀ s 1) 0 = 0
  · have hCτ0 : ∀ t, deriv (fun s => τ₀ s 1) t = 0 := by
      intro t
      have hcl := clairaut_constant f hf hf_pos g hg τ₀ hτ₀.1 t
      rw [hdy_zero, mul_zero] at hcl
      exact (mul_eq_zero.mp hcl).resolve_left (pow_ne_zero 2 (hf_pos _).ne')
    have hyτ_const : ∀ t, τ₀ t 1 = 0 := fun t => by
      have hc := is_const_of_deriv_eq_zero
        ((geodesic_coords_smooth hτ₀.1.1).2.differentiable (by simp)) hCτ0 t 0
      simpa [hτ₀0, p] using hc
    have hdx2_0 : ∀ t, deriv (deriv (fun s => τ₀ s 0)) t = 0 := by
      intro t
      rw [((isGeodesic_iff_coords f hf hf_pos g hg τ₀).mp hτ₀.1).2.1 t, hCτ0 t]
      simp
    have hdx_const : ∀ t, deriv (fun s => τ₀ s 0) t = deriv (fun s => τ₀ s 0) 0 := fun t =>
      is_const_of_deriv_eq_zero
        (geodesic_coords_smooth hτ₀.1.1).1.differentiable_deriv_two hdx2_0 t 0
    have hdx0_ne : deriv (fun s => τ₀ s 0) 0 ≠ 0 := by
      intro h0
      apply hτ₀.2
      ext i
      rw [← deriv_coord_eq (hτ₀.1.1.differentiable (by simp)).differentiableAt i]
      fin_cases i
      · exact h0
      · exact hdy_zero
    have hx_lin : ∀ t, τ₀ t 0 = 1 + deriv (fun s => τ₀ s 0) 0 * t := by
      intro t
      let φ : ℝ → ℝ := fun s => τ₀ s 0 - deriv (fun u => τ₀ u 0) 0 * s
      have hφ' : ∀ s, deriv φ s = 0 := by
        intro s
        have h1 := ((geodesic_coords_smooth hτ₀.1.1).1.differentiable (by simp)).differentiableAt (x := s).hasDerivAt
        have h2 := (hasDerivAt_id s).const_mul (deriv (fun u => τ₀ u 0) 0)
        have hfn : φ = (fun s => τ₀ s 0) - fun y => deriv (fun u => τ₀ u 0) 0 * id y := rfl
        rw [hfn, (h1.sub h2).deriv, hdx_const s]
        simp
      have hconst := is_const_of_deriv_eq_zero (fun s =>
        ((geodesic_coords_smooth hτ₀.1.1).1.differentiable (by simp)).differentiableAt.sub
          ((differentiableAt_id).const_mul _)) hφ' t 0
      change τ₀ t 0 - deriv (fun s => τ₀ s 0) 0 * t = τ₀ 0 0 - deriv (fun s => τ₀ s 0) 0 * 0 at hconst
      rw [hτ₀0] at hconst
      simp only [p, Matrix.cons_val_zero, mul_zero, sub_zero] at hconst
      linarith
    let t_hit : ℝ := -1 / deriv (fun s => τ₀ s 0) 0
    apply Set.disjoint_left.mp hτ₀_disj ⟨t_hit, rfl⟩
    refine ⟨0, ?_⟩
    ext i
    fin_cases i
    · change γ₀ 0 0 = τ₀ t_hit 0
      rw [hxγ0, hx_lin t_hit]
      dsimp [t_hit]
      field_simp [hdx0_ne]
      ring
    · change γ₀ 0 1 = τ₀ t_hit 1
      rw [hyγ0, hyτ_const t_hit]
  · -- Normalize `τ₀` to unit speed and positive `y'`
    let E₀ : ℝ := deriv (fun s => τ₀ s 0) 0 ^ 2 + f 1 ^ 2 * deriv (fun s => τ₀ s 1) 0 ^ 2
    have hxτ₀0 : τ₀ 0 0 = 1 := by simp [hτ₀0, p]
    have hE₀_pos : 0 < E₀ := by
      have h1 : 0 < f 1 ^ 2 * deriv (fun s => τ₀ s 1) 0 ^ 2 :=
        mul_pos (pow_pos (hf_pos 1) 2) (sq_pos_of_ne_zero hdy_zero)
      linarith [sq_nonneg (deriv (fun s => τ₀ s 0) 0)]
    let sgn : ℝ := if 0 < deriv (fun s => τ₀ s 1) 0 then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    let a_sc : ℝ := sgn / Real.sqrt E₀
    have ha_sc_ne : a_sc ≠ 0 := by
      dsimp [a_sc, sgn]
      split_ifs <;> exact div_ne_zero (by norm_num) (Real.sqrt_pos.mpr hE₀_pos).ne'
    let τ₁ : ℝ → Fin 2 → ℝ := fun t => τ₀ (a_sc * t)
    have hτ₁ : IsCompleteGeodesic g τ₁ :=
      reparam_complete_geodesic f hf hf_pos g hg τ₀ hτ₀ a_sc ha_sc_ne
    have hτ₁0 : τ₁ 0 = p := by simp [τ₁, hτ₀0]
    have hτ₁_disj : Disjoint (Set.range τ₁) (Set.range γ₀) := by
      simpa [τ₁, range_reparam_eq τ₀ ha_sc_ne] using hτ₀_disj
    have hdyτ₁0 : deriv (fun s => τ₁ s 1) 0 = a_sc * deriv (fun s => τ₀ s 1) 0 := by
      have h1 : HasDerivAt (fun s => τ₀ s 1) (deriv (fun s => τ₀ s 1) (a_sc * 0)) (a_sc * 0) :=
        ((geodesic_coords_smooth hτ₀.1.1).2.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s => a_sc * s) a_sc 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul a_sc
      rw [show (fun s => τ₁ s 1) = (fun s => τ₀ s 1) ∘ (fun s => a_sc * s) from rfl, (h1.comp (0 : ℝ) h2).deriv]
      simp [mul_comm]
    have hdyτ₁0_pos : 0 < deriv (fun s => τ₁ s 1) 0 := by
      rw [hdyτ₁0]
      dsimp [a_sc, sgn]
      split_ifs with hpos
      · exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hE₀_pos)) hpos
      · have hneg : deriv (fun s => τ₀ s 1) 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdy_zero
        rw [neg_div, neg_mul]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos one_pos (Real.sqrt_pos.mpr hE₀_pos)) hneg)
    have hdxτ₁0 : deriv (fun s => τ₁ s 0) 0 = a_sc * deriv (fun s => τ₀ s 0) 0 := by
      have h1 : HasDerivAt (fun s => τ₀ s 0) (deriv (fun s => τ₀ s 0) (a_sc * 0)) (a_sc * 0) :=
        ((geodesic_coords_smooth hτ₀.1.1).1.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s => a_sc * s) a_sc 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul a_sc
      rw [show (fun s => τ₁ s 0) = (fun s => τ₀ s 0) ∘ (fun s => a_sc * s) from rfl, (h1.comp (0 : ℝ) h2).deriv]
      simp [mul_comm]
    have hEτ₁ : ∀ t, deriv (fun s => τ₁ s 0) t ^ 2 +
        f (τ₁ t 0) ^ 2 * deriv (fun s => τ₁ s 1) t ^ 2 = 1 := by
      intro t
      rw [energy_constant f hf hf_pos g hg τ₁ hτ₁.1 t, hτ₁0]
      change deriv (fun s => τ₁ s 0) 0 ^ 2 + f 1 ^ 2 * deriv (fun s => τ₁ s 1) 0 ^ 2 = 1
      rw [hdxτ₁0, hdyτ₁0]
      have hcalc : (a_sc * deriv (fun s => τ₀ s 0) 0) ^ 2 +
          f 1 ^ 2 * (a_sc * deriv (fun s => τ₀ s 1) 0) ^ 2 = a_sc ^ 2 * E₀ := by
        dsimp [E₀]; ring
      rw [hcalc]
      dsimp [a_sc]
      rw [div_pow, hsgn_sq, Real.sq_sqrt hE₀_pos.le, one_div_mul_cancel hE₀_pos.ne']
    let C₁ : ℝ := f 1 ^ 2 * deriv (fun s => τ₁ s 1) 0
    have hC₁_pos : 0 < C₁ := mul_pos (pow_pos (hf_pos 1) 2) hdyτ₁0_pos
    have hC₁_eq : ∀ t, f (τ₁ t 0) ^ 2 * deriv (fun s => τ₁ s 1) t = C₁ := fun t => by
      rw [clairaut_constant f hf hf_pos g hg τ₁ hτ₁.1 t, hτ₁0]
      simp [p, C₁]
    have hC₁_le : C₁ ≤ f 1 := by
      have hE0 := hEτ₁ 0
      rw [hτ₁0] at hE0
      simp only [p, Matrix.cons_val_zero] at hE0
      have hsq : C₁ ^ 2 ≤ f 1 ^ 2 := by
        have h1 : f 1 ^ 2 * deriv (fun s => τ₁ s 1) 0 ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (deriv (fun s => τ₁ s 0) 0)]
        have := mul_le_mul_of_nonneg_left h1 (pow_nonneg (hf_pos 1).le 2)
        dsimp [C₁]
        nlinarith
      nlinarith [hf_pos 1, hC₁_pos]
    by_cases hC_le : C₁ ≤ f 0
    · -- `C₁ ≤ f 0`: `τ₁` hits `x = 0` at some `t₀`, then IVT gives intersection with `γ₀`
      have hyτ₁_tend := nonhoriz_y_tendsto f hf hf_pos g hg hfifth τ₁ hτ₁ hdyτ₁0_pos
      have h_hits_le : ∃ t₀ : ℝ, τ₁ t₀ 0 ≤ 0 := by
        by_contra! hpos_x
        have hmin_f : ∀ t : ℝ, deriv (deriv (fun s => τ₁ s 0)) t > 0 := by
          intro t
          rw [((isGeodesic_iff_coords f hf hf_pos g hg τ₁).mp hτ₁.1).2.1 t]
          have hdy_pos : 0 < deriv (fun s => τ₁ s 1) t :=
            pos_of_mul_pos_right (hC₁_eq t ▸ hC₁_pos) (pow_nonneg (hf_pos _).le 2)
          exact mul_pos (mul_pos (hf_pos _) (hf_inc _)) (pow_pos hdy_pos 2)
        -- On `[0, 1]`, `C₁^2 * deriv f / f^3 ≥ δ > 0`. If `τ₁ t 0 ∈ (0, 1]` for all `t ≤ 0`, convex bound blows up!
        have hcont_f' : Continuous (deriv f) := hf.continuous_deriv (by simp)
        obtain ⟨x_m, hx_m, hmin_d⟩ := isCompact_Icc.exists_isMinOn
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont_f'.continuousOn
        obtain ⟨x_M, hx_M, hmax_f⟩ := isCompact_Icc.exists_isMaxOn
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hf.continuous.continuousOn
        let δ : ℝ := C₁ ^ 2 * deriv f x_m / f x_M ^ 3
        have hδ_pos : 0 < δ :=
          div_pos (mul_pos (pow_pos hC₁_pos 2) (hf_inc x_m)) (pow_pos (hf_pos x_M) 3)
        have hdd_ge : ∀ t, τ₁ t 0 ≤ 1 → δ ≤ deriv (deriv (fun s => τ₁ s 0)) t := by
          intro t ht1
          have hmem : τ₁ t 0 ∈ Set.Icc 0 1 := ⟨(hpos_x t).le, ht1⟩
          rw [((isGeodesic_iff_coords f hf hf_pos g hg τ₁).mp hτ₁.1).2.1 t]
          have hdy_eq : deriv (fun s => τ₁ s 1) t = C₁ / f (τ₁ t 0) ^ 2 := by
            rw [← hC₁_eq t]
            field_simp [(hf_pos _).ne']
          rw [hdy_eq]
          have heq : f (τ₁ t 0) * deriv f (τ₁ t 0) * (C₁ / f (τ₁ t 0) ^ 2) ^ 2 =
              C₁ ^ 2 * deriv f (τ₁ t 0) / f (τ₁ t 0) ^ 3 := by
            field_simp [(hf_pos _).ne']
          rw [heq]
          have h1 : deriv f x_m ≤ deriv f (τ₁ t 0) := hmin_d hmem
          have h2 : f (τ₁ t 0) ^ 3 ≤ f x_M ^ 3 :=
            pow_le_pow_left₀ (hf_pos _).le (hmax_f hmem) 3
          exact div_le_div₀ (mul_nonneg (pow_nonneg hC₁_pos.le 2) (hf_inc _).le)
            (mul_le_mul_of_nonneg_left h1 (pow_nonneg hC₁_pos.le 2))
            (pow_pos (hf_pos _) 3) h2
        have hno0 : ∀ u, deriv (fun s => τ₁ s 0) u ≠ 0 := by
          intro u hu
          have hEu := hEτ₁ u
          rw [hu, zero_pow two_ne_zero, zero_add] at hEu
          have hdy_u : deriv (fun s => τ₁ s 1) u = C₁ / f (τ₁ u 0) ^ 2 := by
            rw [← hC₁_eq u]; field_simp [(hf_pos _).ne']
          rw [hdy_u] at hEu
          have hsq : f (τ₁ u 0) ^ 2 = C₁ ^ 2 := by
            have hne := (hf_pos (τ₁ u 0)).ne'
            field_simp [hne] at hEu
            linarith
          have hfeq : f (τ₁ u 0) = C₁ := (sq_eq_sq₀ (hf_pos _).le hC₁_pos.le).mp hsq
          have hle0' : τ₁ u 0 ≤ 0 := by
            by_contra! hgt0
            exact (hf_mono hgt0).not_ge (hfeq ▸ hC_le)
          exact (hpos_x u).not_ge hle0'
        by_cases hle0 : deriv (fun s => τ₁ s 0) 0 ≤ 0
        · have hstay : ∀ t ≥ 0, τ₁ t 0 ≤ 1 := by
            intro t ht
            have hall_neg : ∀ u, deriv (fun s => τ₁ s 0) u < 0 := fun u =>
              lt_of_le_of_ne (by
                by_contra! hpos_u
                rcases lt_or_gt_of_ne (show u ≠ 0 by rintro rfl; linarith) with hu0 | hu0
                · have hlt_m : deriv (fun s => τ₁ s 0) u < deriv (fun s => τ₁ s 0) 0 :=
                    (strictMono_of_deriv_pos hmin_f) hu0
                  linarith
                · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc hu0.le
                    (geodesic_coords_smooth hτ₁.1.1).1.differentiable_deriv_two.continuous.continuousOn
                    ⟨hle0, hpos_u.le⟩
                  exact hno0 z hz0) (hno0 u)
            have hanti := antitone_of_deriv_nonpos ((geodesic_coords_smooth hτ₁.1.1).1.differentiable (by simp))
              (fun u => (hall_neg u).le)
            simpa [hτ₁0, p] using hanti ht
          have hdd0 : ∀ t ≥ 0, δ ≤ deriv (deriv (fun s => τ₁ s 0)) t :=
            fun t ht => hdd_ge t (hstay t ht)
          let T := max 1 ((1 - deriv (fun s => τ₁ s 0) 0) / δ + 1)
          have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hmvt := exists_hasDerivAt_eq_slope (deriv (fun s => τ₁ s 0))
            (deriv (deriv (fun s => τ₁ s 0))) hT_pos
            (geodesic_coords_smooth hτ₁.1.1).1.differentiable_deriv_two.continuous.continuousOn
            (fun u _ => (geodesic_coords_smooth hτ₁.1.1).1.differentiable_deriv_two.differentiableAt.hasDerivAt)
          obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
          have hc_ge : δ ≤ deriv (deriv (fun s => τ₁ s 0)) c := hdd0 c hc_mem.1.le
          rw [hc_eq, sub_zero] at hc_ge
          have hslope : T * δ ≤ deriv (fun s => τ₁ s 0) T - deriv (fun s => τ₁ s 0) 0 := by
            have := (le_div_iff₀ hT_pos).mp hc_ge
            linarith
          have hE_T := hEτ₁ T
          have hdx_T_sq : deriv (fun s => τ₁ s 0) T ^ 2 ≤ 1 := by
            have hsq2 : 0 ≤ f (τ₁ T 0) ^ 2 * deriv (fun s => τ₁ s 1) T ^ 2 :=
              mul_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
          have hdx_T_le : deriv (fun s => τ₁ s 0) T ≤ 1 := by
            by_contra! hgt1
            have : 1 < deriv (fun s => τ₁ s 0) T ^ 2 := by nlinarith
            linarith
          have hT_big : (1 - deriv (fun s => τ₁ s 0) 0) / δ + 1 ≤ T := le_max_right _ _
          have hprod : 1 - deriv (fun s => τ₁ s 0) 0 + δ ≤ T * δ := by
            have := mul_le_mul_of_nonneg_right hT_big hδ_pos.le
            rwa [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at this
          linarith
        · push Not at hle0
          have hall_pos : ∀ u, 0 < deriv (fun s => τ₁ s 0) u := fun u =>
            lt_of_le_of_ne (by
              by_contra! hneg_u
              have hu_le : u ≤ 0 := by
                by_contra! hgt0
                have hlt_m : deriv (fun s => τ₁ s 0) 0 < deriv (fun s => τ₁ s 0) u :=
                  (strictMono_of_deriv_pos hmin_f) hgt0
                linarith
              obtain ⟨z, _, hz0⟩ := intermediate_value_Icc hu_le
                (geodesic_coords_smooth hτ₁.1.1).1.differentiable_deriv_two.continuous.continuousOn
                ⟨hneg_u.le, hle0.le⟩
              exact hno0 z hz0) (hno0 u).symm
          have hstay : ∀ t ≤ 0, τ₁ t 0 ≤ 1 := fun t ht => by
            have hmon := monotone_of_deriv_nonneg ((geodesic_coords_smooth hτ₁.1.1).1.differentiable (by simp))
              (fun u => (hall_pos u).le)
            simpa [hτ₁0, p] using hmon ht
          let T := max 1 ((deriv (fun s => τ₁ s 0) 0 + 1) / δ + 1)
          have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hmvt := exists_hasDerivAt_eq_slope (deriv (fun s => τ₁ s 0))
            (deriv (deriv (fun s => τ₁ s 0))) (neg_lt_zero.mpr hT0)
            (geodesic_coords_smooth hτ₁.1.1).1.differentiable_deriv_two.continuous.continuousOn
            (fun u _ => (geodesic_coords_smooth hτ₁.1.1).1.differentiable_deriv_two.differentiableAt.hasDerivAt)
          obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
          have hc_ge : δ ≤ deriv (deriv (fun s => τ₁ s 0)) c := hdd_ge c (hstay c hc_mem.2.le)
          rw [hc_eq, zero_sub, neg_neg] at hc_ge
          have hslope : T * δ ≤ deriv (fun s => τ₁ s 0) 0 - deriv (fun s => τ₁ s 0) (-T) := by
            have := (le_div_iff₀ hT0).mp hc_ge
            linarith
          have hE_T := hEτ₁ (-T)
          have hdx_T_sq : deriv (fun s => τ₁ s 0) (-T) ^ 2 ≤ 1 := by
            have hsq2 : 0 ≤ f (τ₁ (-T) 0) ^ 2 * deriv (fun s => τ₁ s 1) (-T) ^ 2 :=
              mul_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
          have hdx_T_ge : -1 ≤ deriv (fun s => τ₁ s 0) (-T) := by
            by_contra! hlt1
            have : 1 < deriv (fun s => τ₁ s 0) (-T) ^ 2 := by nlinarith
            linarith
          have hT_big : (deriv (fun s => τ₁ s 0) 0 + 1) / δ + 1 ≤ T := le_max_right _ _
          have hprod : deriv (fun s => τ₁ s 0) 0 + 1 + δ ≤ T * δ := by
            have := mul_le_mul_of_nonneg_right hT_big hδ_pos.le
            rwa [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at this
          linarith
      obtain ⟨t_le, ht_le⟩ := h_hits_le
      have hx0_1 : τ₁ 0 0 = 1 := by simp [hτ₁0, p]
      have hex_t0 : ∃ t₀, τ₁ t₀ 0 = 0 := by
        rcases le_total 0 t_le with ht | ht
        · obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' ht
            ((geodesic_coords_smooth hτ₁.1.1).1.continuous.continuousOn)
            ⟨ht_le, hx0_1.symm ▸ zero_le_one⟩
          exact ⟨t₀, ht₀⟩
        · obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc ht
            ((geodesic_coords_smooth hτ₁.1.1).1.continuous.continuousOn)
            ⟨ht_le, hx0_1.symm ▸ zero_le_one⟩
          exact ⟨t₀, ht₀⟩
      obtain ⟨t₀, ht₀⟩ := hex_t0
      have hyt₀_ne : τ₁ t₀ 1 ≠ 0 := by
        intro hy0
        apply Set.disjoint_left.mp hτ₁_disj ⟨t₀, rfl⟩
        refine ⟨0, ?_⟩
        ext i; fin_cases i <;> simp [ht₀, hy0, hxγ0, hyγ0]
      let h : ℝ → ℝ := fun t => τ₁ t 0 - γ₀ (yγHomeo.symm (τ₁ t 1)) 0
      have hh_cont : Continuous h :=
        (geodesic_coords_smooth hτ₁.1.1).1.continuous.sub
          ((geodesic_coords_smooth hγ₀_geo.1).1.continuous.comp
            (yγHomeo.symm.continuous.comp (geodesic_coords_smooth hτ₁.1.1).2.continuous))
      have hh_0 : h 0 = 1 := by
        have hy0_eq : yγHomeo.symm (τ₁ 0 1) = 0 := by
          apply yγHomeo.injective
          rw [yγHomeo.apply_symm_apply, hyγHomeo_apply, hτ₁0]
          simp [p, hyγ0]
        dsimp only [h]
        rw [hy0_eq, hxγ0]
        simp [hτ₁0, p]
      have hh_t₀ : h t₀ < 0 := by
        have hne0 : yγHomeo.symm (τ₁ t₀ 1) ≠ 0 := by
          intro h0
          apply hyt₀_ne
          have := congrArg yγHomeo h0
          rw [yγHomeo.apply_symm_apply, hyγHomeo_apply, hyγ0] at this
          exact this
        have hpos_γ := hxγ_pos_of_ne _ hne0
        dsimp [h]
        linarith
      have hex_thit : ∃ t_hit, h t_hit = 0 := by
        rcases le_total 0 t₀ with ht | ht
        · obtain ⟨t_hit, _, ht_hit⟩ := intermediate_value_Icc' ht hh_cont.continuousOn ⟨hh_t₀.le, by linarith⟩
          exact ⟨t_hit, ht_hit⟩
        · obtain ⟨t_hit, _, ht_hit⟩ := intermediate_value_Icc ht hh_cont.continuousOn ⟨hh_t₀.le, by linarith⟩
          exact ⟨t_hit, ht_hit⟩
      obtain ⟨t_hit, ht_hit⟩ := hex_thit
      have hxt_eq : τ₁ t_hit 0 = γ₀ (yγHomeo.symm (τ₁ t_hit 1)) 0 := sub_eq_zero.mp ht_hit
      have hyt_eq : τ₁ t_hit 1 = γ₀ (yγHomeo.symm (τ₁ t_hit 1)) 1 :=
        (yγHomeo.apply_symm_apply (τ₁ t_hit 1)).symm
      apply Set.disjoint_left.mp hτ₁_disj ⟨t_hit, rfl⟩
      refine ⟨yγHomeo.symm (τ₁ t_hit 1), ?_⟩
      ext i; fin_cases i <;> [exact hxt_eq.symm; exact hyt_eq.symm]
    · push Not at hC_le
      -- `f 0 < C₁ ≤ f 1`: reflect `(t, y) ↦ (-t, -y)` if `deriv x_τ₁ 0 < 0` so `deriv x ≥ 0`!
      have hex_pos_branch : ∃ (γ τ : ℝ → Fin 2 → ℝ),
          IsCompleteGeodesic g γ ∧ IsCompleteGeodesic g τ ∧
          Disjoint (Set.range τ) (Set.range γ) ∧
          γ 0 = ![0, 0] ∧ deriv (fun s => γ s 0) 0 = 0 ∧ deriv (fun s => γ s 1) 0 = 1 / f 0 ∧
          τ 0 = ![1, 0] ∧ 0 ≤ deriv (fun s => τ s 0) 0 ∧
          f 0 < f 1 ^ 2 * deriv (fun s => τ s 1) 0 ∧
          deriv (fun s => τ s 0) 0 ^ 2 + f 1 ^ 2 * deriv (fun s => τ s 1) 0 ^ 2 = 1 := by
        have hEτ₁0 : deriv (fun s => τ₁ s 0) 0 ^ 2 + f 1 ^ 2 * deriv (fun s => τ₁ s 1) 0 ^ 2 = 1 := by
          simpa [hτ₁0, p] using hEτ₁ 0
        by_cases hdx_nn : 0 ≤ deriv (fun s => τ₁ s 0) 0
        · exact ⟨γ₀, τ₁, hγ₀, hτ₁, hτ₁_disj, hγ₀0, hdxγ0, hdyγ0, hτ₁0, hdx_nn, hC_le, hEτ₁0⟩
        · push Not at hdx_nn
          let γ' : ℝ → Fin 2 → ℝ := fun t => ![γ₀ (-t) 0, -γ₀ (-t) 1]
          let τ' : ℝ → Fin 2 → ℝ := fun t => ![τ₁ (-t) 0, -τ₁ (-t) 1]
          have hγ' : IsCompleteGeodesic g γ' := isometry_flip_y f hf hf_pos g hg γ₀ hγ₀
          have hτ' : IsCompleteGeodesic g τ' := isometry_flip_y f hf hf_pos g hg τ₁ hτ₁
          have hdisj' : Disjoint (Set.range τ') (Set.range γ') := by
            rw [Set.disjoint_left]
            rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
            apply Set.disjoint_left.mp hτ₁_disj ⟨-t, rfl⟩
            refine ⟨-s, ?_⟩
            have h0 := congrArg (fun q : Fin 2 → ℝ => q 0) hs
            have h1 := congrArg (fun q : Fin 2 → ℝ => q 1) hs
            simp only [τ', γ', Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
            ext i; fin_cases i
            · exact h0
            · exact neg_inj.mp h1
          have hdγ'0 : deriv (fun s => γ' s 0) 0 = 0 := by
            have h1 : HasDerivAt (fun s => γ₀ s 0) (deriv (fun s => γ₀ s 0) ((fun s : ℝ => -s) 0))
                ((fun s : ℝ => -s) 0) :=
              ((geodesic_coords_smooth hγ₀_geo.1).1.differentiable (by simp)).differentiableAt.hasDerivAt
            have h := h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
            rw [show (fun s => γ' s 0) = (fun s => γ₀ s 0) ∘ Neg.neg from rfl, h.deriv]
            simp [hdxγ0]
          have hdγ'1 : deriv (fun s => γ' s 1) 0 = 1 / f 0 := by
            have h1 : HasDerivAt (fun s => γ₀ s 1) (deriv (fun s => γ₀ s 1) ((fun s : ℝ => -s) 0))
                ((fun s : ℝ => -s) 0) :=
              ((geodesic_coords_smooth hγ₀_geo.1).2.differentiable (by simp)).differentiableAt.hasDerivAt
            have h := (h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).neg
            rw [show (fun s => γ' s 1) = -(fun s => γ₀ s 1) ∘ Neg.neg from rfl, h.deriv]
            simp [hdyγ0]
          have hdτ'0 : deriv (fun s => τ' s 0) 0 = -deriv (fun s => τ₁ s 0) 0 := by
            have h1 : HasDerivAt (fun s => τ₁ s 0) (deriv (fun s => τ₁ s 0) ((fun s : ℝ => -s) 0))
                ((fun s : ℝ => -s) 0) :=
              ((geodesic_coords_smooth hτ₁.1.1).1.differentiable (by simp)).differentiableAt.hasDerivAt
            have h := h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
            rw [show (fun s => τ' s 0) = (fun s => τ₁ s 0) ∘ Neg.neg from rfl, h.deriv]
            simp
          have hdτ'1 : deriv (fun s => τ' s 1) 0 = deriv (fun s => τ₁ s 1) 0 := by
            have h1 : HasDerivAt (fun s => τ₁ s 1) (deriv (fun s => τ₁ s 1) ((fun s : ℝ => -s) 0))
                ((fun s : ℝ => -s) 0) :=
              ((geodesic_coords_smooth hτ₁.1.1).2.differentiable (by simp)).differentiableAt.hasDerivAt
            have h := (h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).neg
            rw [show (fun s => τ' s 1) = -(fun s => τ₁ s 1) ∘ Neg.neg from rfl, h.deriv]
            simp
          refine ⟨γ', τ', hγ', hτ', hdisj', ?_, hdγ'0, hdγ'1, ?_, by linarith, ?_, ?_⟩
          · ext i; fin_cases i <;> simp [γ', hγ₀0]
          · ext i; fin_cases i <;> simp [τ', hτ₁0, p]
          · rw [hdτ'1]; exact hC_le
          · rw [hdτ'0, hdτ'1, neg_sq]; exact hEτ₁0
      obtain ⟨γ, τ, hγ, hτ, hdisj, hγ0, hdγ0, hdγ1, hτ0, hdτ0, hCτ_gt, hEτ0⟩ := hex_pos_branch
      exact case_strictly_increasing_large_C f hf hf_pos g hg hfifth hf_inc γ τ hγ hτ hdisj
        hγ0 hdγ0 hdγ1 hτ0 hdτ0 hCτ_gt hEτ0

private lemma reflect_geodesically_complete (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (g' : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg' : ∀ x : Fin 2 → ℝ,
      g' x 0 0 = 1 ∧ g' x 0 1 = 0 ∧ g' x 1 0 = 0 ∧ g' x 1 1 = f (-x 0) ^ 2)
    (hcomp : IsGeodesicallyComplete g) : IsGeodesicallyComplete g' := by
  intro p v
  by_cases hv : v = 0
  · subst hv
    refine ⟨fun _ => p, ⟨contDiff_const, fun t k => ?_⟩, rfl, by simp⟩
    have hd1 : ∀ i : Fin 2, deriv (fun _ : ℝ => p i) t = 0 := fun _ => deriv_const t _
    have hd2 : deriv (deriv (fun _ : ℝ => p k)) t = 0 := by
      have : (deriv fun _ : ℝ => p k) = fun _ => 0 := funext fun u => deriv_const u _
      rw [this]
      exact deriv_const t _
    simp [hd1]
  · obtain ⟨γ, hγ, hγ0, hγd⟩ := hcomp ![-p 0, p 1] ![-v 0, v 1]
    have hγ_nz : deriv γ 0 ≠ 0 := by
      intro h0
      rw [h0] at hγd
      apply hv
      ext i; fin_cases i
      · change v 0 = 0
        have := congrArg (fun q : Fin 2 → ℝ => q 0) hγd
        simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
        linarith
      · change v 1 = 0
        have := congrArg (fun q : Fin 2 → ℝ => q 1) hγd
        simpa using this.symm
    let γ' : ℝ → Fin 2 → ℝ := fun t => ![-γ t 0, γ t 1]
    have hγ'_comp : IsCompleteGeodesic g' γ' :=
      (reflect_geodesic f hf hf_pos g hg g' hg' γ).mp ⟨hγ, hγ_nz⟩
    refine ⟨γ', hγ'_comp.1, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [γ', hγ0]
    · ext i
      rw [← deriv_coord_eq (hγ'_comp.1.1.differentiable (by simp)).differentiableAt (t := 0) i]
      have hgi := (deriv_coord_eq (hγ.1.differentiable (by simp)).differentiableAt (t := 0) i).symm
      rw [hγd] at hgi
      fin_cases i
      · dsimp only at hgi ⊢
        change deriv (fun s => -γ s 0) 0 = v 0
        rw [show (fun s => -γ s 0) = -(fun s => γ s 0) from rfl, deriv.neg]
        change -v 0 = deriv (fun s => γ s 0) 0 at hgi
        linarith
      · dsimp only at hgi ⊢
        change deriv (fun s => γ s 1) 0 = v 1
        change v 1 = deriv (fun s => γ s 1) 0 at hgi
        exact hgi.symm

private lemma reflect_fifth_postulate (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (g' : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg' : ∀ x : Fin 2 → ℝ,
      g' x 0 0 = 1 ∧ g' x 0 1 = 0 ∧ g' x 1 0 = 0 ∧ g' x 1 1 = f (-x 0) ^ 2)
    (hfifth : FifthPostulate g) : FifthPostulate g' := by
  intro γ' hγ' p hp
  let γ : ℝ → Fin 2 → ℝ := fun t => ![-γ' t 0, γ' t 1]
  have hγ : IsCompleteGeodesic g γ := by
    refine (reflect_geodesic f hf hf_pos g hg g' hg' γ).mpr ?_
    convert hγ' using 1
    ext t i; fin_cases i <;> simp [γ]
  let p0 : Fin 2 → ℝ := ![-p 0, p 1]
  have hp0 : p0 ∉ Set.range γ := by
    rintro ⟨t, ht⟩
    apply hp
    refine ⟨t, ?_⟩
    ext i; fin_cases i
    · change γ' t 0 = p 0
      have := congrArg (fun q : Fin 2 → ℝ => q 0) ht
      simp only [γ, p0, Matrix.cons_val_zero] at this; linarith
    · change γ' t 1 = p 1
      have := congrArg (fun q : Fin 2 → ℝ => q 1) ht
      simpa [γ, p0] using this
  obtain ⟨σ, hσ, hσ0, hσ_disj, huniq⟩ := hfifth γ hγ p0 hp0
  let σ' : ℝ → Fin 2 → ℝ := fun t => ![-σ t 0, σ t 1]
  have hσ' : IsCompleteGeodesic g' σ' :=
    (reflect_geodesic f hf hf_pos g hg g' hg' σ).mp hσ
  have hσ'0 : σ' 0 = p := by
    ext i; fin_cases i <;> simp [σ', hσ0, p0]
  have hσ'_disj : Disjoint (Set.range σ') (Set.range γ') := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    apply Set.disjoint_left.mp hσ_disj ⟨t, rfl⟩
    refine ⟨s, ?_⟩
    ext i; fin_cases i
    · have := congrArg (fun q : Fin 2 → ℝ => q 0) hs
      simp [σ', γ] at this ⊢; linarith
    · have := congrArg (fun q : Fin 2 → ℝ => q 1) hs
      simpa [σ', γ] using this
  refine ⟨σ', hσ', hσ'0, hσ'_disj, fun τ' hτ' hτ'0 hτ'_disj => ?_⟩
  let τ : ℝ → Fin 2 → ℝ := fun t => ![-τ' t 0, τ' t 1]
  have hτ : IsCompleteGeodesic g τ := by
    refine (reflect_geodesic f hf hf_pos g hg g' hg' τ).mpr ?_
    convert hτ' using 1
    ext t i; fin_cases i <;> simp [τ]
  have hτ0 : τ 0 = p0 := by
    ext i; fin_cases i <;> simp [τ, hτ'0, p0]
  have hτ_disj : Disjoint (Set.range τ) (Set.range γ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    apply Set.disjoint_left.mp hτ'_disj ⟨t, rfl⟩
    refine ⟨s, ?_⟩
    ext i; fin_cases i
    · have := congrArg (fun q : Fin 2 → ℝ => q 0) hs
      simp [τ, γ] at this ⊢; linarith
    · have := congrArg (fun q : Fin 2 → ℝ => q 1) hs
      simpa [τ, γ] using this
  obtain ⟨a, ha, heq⟩ := huniq τ hτ hτ0 hτ_disj
  refine ⟨a, ha, fun t => ?_⟩
  ext i; fin_cases i
  · have := congrArg (fun q : Fin 2 → ℝ => q 0) (heq t)
    simp [τ, σ'] at this ⊢; linarith
  · have := congrArg (fun q : Fin 2 → ℝ => q 1) (heq t)
    simpa [τ, σ'] using this

private lemma case_strictly_decreasing (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hcomp : IsGeodesicallyComplete g) (hfifth : FifthPostulate g)
    (hf_dec : ∀ u, deriv f u < 0) : False := by
  let f' : ℝ → ℝ := fun u => f (-u)
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f' := hf.comp contDiff_neg
  have hf'_pos : ∀ u, 0 < f' u := fun u => hf_pos (-u)
  let g' : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
    fun x i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then f' (x 0) ^ 2 else 0
  have hg' : ∀ x : Fin 2 → ℝ,
      g' x 0 0 = 1 ∧ g' x 0 1 = 0 ∧ g' x 1 0 = 0 ∧ g' x 1 1 = f' (x 0) ^ 2 := by
    intro x; simp [g']
  have hcomp' : IsGeodesicallyComplete g' :=
    reflect_geodesically_complete f hf hf_pos g hg g' hg' hcomp
  have hfifth' : FifthPostulate g' :=
    reflect_fifth_postulate f hf hf_pos g hg g' hg' hfifth
  have hf'_inc : ∀ u, 0 < deriv f' u := by
    intro u
    have h := ((hf.differentiable (by simp)).differentiableAt (x := -u).hasDerivAt.comp u
      (hasDerivAt_neg u))
    have hd : deriv f' u = -deriv f (-u) := by
      simpa only [Function.comp_def, mul_neg_one] using h.deriv
    rw [hd]
    have := hf_dec (-u)
    linarith
  exact case_strictly_increasing f' hf' hf'_pos g' hg' hcomp' hfifth' hf'_inc

private lemma case_global_max_right (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hfifth : FifthPostulate g)
    (h_no_crit_lt : ∀ c, deriv f c = 0 → ∀ x, f x ≤ f c)
    (a b : ℝ) (ha : deriv f a = 0) (hab : a < b) (hfb : f b < f a) : False := by
  let f' : ℝ → ℝ := fun u => f (-u)
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f' := hf.comp contDiff_neg
  have hf'_pos : ∀ u, 0 < f' u := fun u => hf_pos (-u)
  let g' : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
    fun x i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then f' (x 0) ^ 2 else 0
  have hg' : ∀ x : Fin 2 → ℝ,
      g' x 0 0 = 1 ∧ g' x 0 1 = 0 ∧ g' x 1 0 = 0 ∧ g' x 1 1 = f' (x 0) ^ 2 := by
    intro x; simp [g']
  have hfifth' : FifthPostulate g' :=
    reflect_fifth_postulate f hf hf_pos g hg g' hg' hfifth
  have hderiv_f' : ∀ u, deriv f' u = -deriv f (-u) := fun u => by
    have h := ((hf.differentiable (by simp)).differentiableAt (x := -u).hasDerivAt.comp u
      (hasDerivAt_neg u))
    simpa only [Function.comp_def, mul_neg_one] using h.deriv
  have h_no_crit_lt' : ∀ c, deriv f' c = 0 → ∀ x, f' x ≤ f' c := by
    intro c hc x
    rw [hderiv_f' c, neg_eq_zero] at hc
    exact h_no_crit_lt (-c) hc (-x)
  have ha' : deriv f' (-a) = 0 := by rw [hderiv_f', neg_neg, ha, neg_zero]
  exact case_global_max_left f' hf' hf'_pos g' hg' hfifth' h_no_crit_lt'
    (-a) (-b) ha' (neg_lt_neg hab) (show f' (-b) < f' (-a) from by simpa [f'] using hfb)

private lemma warped_const_of_fifth (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ u, 0 < f u) (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hcomp : IsGeodesicallyComplete g) (hfifth : FifthPostulate g) :
    ∀ u : ℝ, f u = f 0 := by
  by_cases hex_crit : ∃ a : ℝ, deriv f a = 0
  · obtain ⟨a, ha⟩ := hex_crit
    have h_global_max : ∀ c : ℝ, deriv f c = 0 → ∀ x : ℝ, f x ≤ f c := by
      intro c hc x
      by_contra! hlt
      exact case_crit_not_global_max f hf hf_pos g hg hcomp hfifth c hc x hlt
    have h_eq_a : ∀ x : ℝ, f x = f a := by
      intro x
      refine le_antisymm (h_global_max a ha x) ?_
      by_contra! hlt
      rcases lt_trichotomy x a with hxa | rfl | hax
      · exact case_global_max_left f hf hf_pos g hg hfifth h_global_max a x ha hxa hlt
      · exact (lt_irrefl _ hlt)
      · exact case_global_max_right f hf hf_pos g hg hfifth h_global_max a x ha hax hlt
    intro u
    rw [h_eq_a u, h_eq_a 0]
  · push Not at hex_crit
    exfalso
    have hcont : Continuous (deriv f) := hf.continuous_deriv (by simp)
    rcases lt_or_gt_of_ne (hex_crit 0) with h0_neg | h0_pos
    · have hall_neg : ∀ u : ℝ, deriv f u < 0 := by
        intro u
        by_contra! hge
        have hgt : 0 < deriv f u := lt_of_le_of_ne hge (hex_crit u).symm
        rcases le_total 0 u with hu | hu
        · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hu hcont.continuousOn ⟨h0_neg.le, hgt.le⟩
          exact hex_crit z hz
        · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hu hcont.continuousOn ⟨h0_neg.le, hgt.le⟩
          exact hex_crit z hz
      exact case_strictly_decreasing f hf hf_pos g hg hcomp hfifth hall_neg
    · have hall_pos : ∀ u : ℝ, 0 < deriv f u := by
        intro u
        by_contra! hle
        have hlt : deriv f u < 0 := lt_of_le_of_ne hle (hex_crit u)
        rcases le_total 0 u with hu | hu
        · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hu hcont.continuousOn ⟨hlt.le, h0_pos.le⟩
          exact hex_crit z hz
        · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hu hcont.continuousOn ⟨hlt.le, h0_pos.le⟩
          exact hex_crit z hz
      exact case_strictly_increasing f hf hf_pos g hg hcomp hfifth hall_pos

private lemma euclidean_of_const_warping (f : ℝ → ℝ) (hf_pos : ∀ u, 0 < f u)
    (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ x : Fin 2 → ℝ,
      g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2)
    (hconst : ∀ u : ℝ, f u = f 0) :
    IsEuclideanPlane g := by
  let c : ℝ := f 0
  have hc_pos : 0 < c := hf_pos 0
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![p0, c • p1]
  refine ⟨fun x => L x, ?_, L.contDiff, fun x i j => ?_⟩
  · constructor
    · intro x y hxy
      have h0 := congrArg (fun q : Fin 2 → ℝ => q 0) hxy
      have h1 := congrArg (fun q : Fin 2 → ℝ => q 1) hxy
      simp only [L, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_apply, smul_eq_mul, p0, p1, ContinuousLinearMap.proj_apply] at h0 h1
      ext k; fin_cases k
      · exact h0
      · exact mul_left_cancel₀ hc_pos.ne' h1
    · intro y
      refine ⟨![y 0, y 1 / c], ?_⟩
      ext k; fin_cases k
      · simp [L, p0]
      · simp [L, p1, mul_div_cancel₀ _ hc_pos.ne']
  · have hfd : fderiv ℝ (fun x => L x) x = L := L.hasFDerivAt.fderiv
    rw [hfd]
    have hL00 : L (Pi.single 0 1) 0 = 1 := by simp [L, p0]
    have hL01 : L (Pi.single 0 1) 1 = 0 := by simp [L, p1]
    have hL10 : L (Pi.single 1 1) 0 = 0 := by simp [L, p0]
    have hL11 : L (Pi.single 1 1) 1 = c := by simp [L, p1]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, hL00, hL01, hL10, hL11, (hg x).1, (hg x).2.1, (hg x).2.2.1,
        (hg x).2.2.2, hconst (x 0), c, sq]

end Mo283476H1Proof

theorem OMA.solution : OMA.R_mo_283476_R1.H1 := by
  intro f hf hf_pos g hg _ hcomp hfifth
  have hconst := Mo283476H1Proof.warped_const_of_fifth f hf hf_pos g hg hcomp hfifth
  exact Mo283476H1Proof.euclidean_of_const_warping f hf_pos g hg hconst

