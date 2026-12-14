import OMAStatements.S_mo_483720
import Mathlib

-- Problem: mo-483720
-- Upstream: https://mathoverflow.net/questions/483720
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_483720.main := by
  intro E _ _ _ H _ hsym hpos _ B hB K _ u hu
  have sym : ∀ x x' : H.domain,
      inner ℂ ((x : E) + H x) (x' : E) = inner ℂ (x : E) ((x' : E) + H x') := by
    intro x x'
    rw [inner_add_left, inner_add_right, hsym x x']
  have nsq : ∀ v : E, (inner ℂ v v).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have resymm : ∀ a b : E, (inner ℂ a b).re = (inner ℂ b a).re :=
    fun a b => inner_re_symm (𝕜 := ℂ) a b
  have Pmem : ∀ v, K.starProjection v ∈ K := fun v => K.starProjection_apply_mem v
  have Pfix : ∀ v ∈ K, K.starProjection v = v := fun v hv =>
    Submodule.starProjection_eq_self_iff.mpr hv
  have Psym : ∀ a b : E, inner ℂ (K.starProjection a) b = inner ℂ a (K.starProjection b) :=
    fun a b => K.inner_starProjection_left_eq_right a b
  have hBinj : ∀ v, B v = 0 → v = 0 := by
    intro v hv
    obtain ⟨h1, h2⟩ := hB v
    have h3 : (⟨B v, h1⟩ : H.domain) = 0 := Subtype.ext hv
    rw [h3, H.map_zero, hv, add_zero] at h2
    exact h2.symm
  have hre : ∀ v, B v ≠ 0 → 0 < (inner ℂ v (B v)).re := by
    intro v hv
    obtain ⟨h1, h2⟩ := hB v
    have e : inner ℂ v (B v) = inner ℂ (B v) (B v) + inner ℂ (H ⟨B v, h1⟩) (B v) := by
      rw [← inner_add_left, h2]
    rw [e, Complex.add_re, nsq, resymm]
    have p2 := hpos ⟨B v, h1⟩
    have p1 : 0 < ‖B v‖ ^ 2 := by positivity
    simp only at p2
    linarith
  let T : K →ₗ[ℂ] K := LinearMap.codRestrict K
    (K.starProjection.toLinearMap.comp (B.toLinearMap.comp K.subtype)) (fun y => Pmem _)
  have hT : ∀ y : K, ((T y : K) : E) = K.starProjection (B y) := fun y => rfl
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : K.starProjection (B y) = 0 := by rw [← hT, hy]; rfl
    have h1 : inner ℂ (y : E) (B y) = 0 := by
      calc inner ℂ (y : E) (B y) = inner ℂ (K.starProjection (y : E)) (B y) := by rw [Pfix y y.2]
        _ = inner ℂ (y : E) (K.starProjection (B y)) := Psym _ _
        _ = 0 := by rw [h0, inner_zero_right]
    have h2 : B y = 0 := by
      by_contra hne
      have := hre y hne
      rw [h1] at this
      simp at this
    exact Subtype.ext (hBinj y h2)
  have surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp inj
  obtain ⟨y, hy⟩ := surj ⟨u, hu⟩
  have hy' : K.starProjection (B y) = u := by rw [← hT, hy]
  obtain ⟨x0, hx0, h2⟩ : ∃ x0 : H.domain, (x0 : E) = B y ∧ (x0 : E) + H x0 = y := by
    obtain ⟨h1, h2⟩ := hB y
    exact ⟨⟨B y, h1⟩, rfl, h2⟩
  have hPx0 : K.starProjection (x0 : E) = u := by rw [hx0, hy']
  have hPy : K.starProjection (y : E) = y := Pfix y y.2
  have huy : inner ℂ (x0 : E) (y : E) = inner ℂ u (y : E) := by
    calc inner ℂ (x0 : E) (y : E) = inner ℂ (x0 : E) (K.starProjection (y : E)) := by rw [hPy]
      _ = inner ℂ (K.starProjection (x0 : E)) (y : E) := (Psym _ _).symm
      _ = inner ℂ u (y : E) := by rw [hPx0]
  refine ⟨y, y.2, ?_, hy', ⟨x0, hPx0, ?_⟩, ?_⟩
  · intro y' hy'K hy'u
    have : T ⟨y', hy'K⟩ = T y := Subtype.ext (by rw [hT, hT, hy'u, hy'])
    exact congrArg Subtype.val (inj this)
  · rw [h2, huy]
  · intro x hx
    have he : x = x0 + (x - x0) := by abel
    have hPe : K.starProjection ((x - x0 : H.domain) : E) = 0 := by
      rw [Submodule.coe_sub, map_sub, hx, hPx0, sub_self]
    generalize (x - x0 : H.domain) = e at he hPe
    have hxE : (x : E) = x0 + e := by rw [he]; rfl
    have h3 : (x : E) + H x = y + ((e : E) + H e) := by
      rw [he, H.map_add, ← h2]
      simp only [Submodule.coe_add]
      abel
    have t1 : inner ℂ (x : E) (y : E) = inner ℂ u (y : E) := by
      calc inner ℂ (x : E) (y : E) = inner ℂ (x : E) (K.starProjection (y : E)) := by rw [hPy]
        _ = inner ℂ (K.starProjection (x : E)) (y : E) := (Psym _ _).symm
        _ = inner ℂ u (y : E) := by rw [hx]
    have t2 : inner ℂ (x0 : E) ((e : E) + H e) = 0 := by
      calc inner ℂ (x0 : E) ((e : E) + H e) = inner ℂ ((x0 : E) + H x0) (e : E) := (sym x0 e).symm
        _ = inner ℂ (K.starProjection (y : E)) (e : E) := by rw [h2, hPy]
        _ = inner ℂ (y : E) (K.starProjection (e : E)) := Psym _ _
        _ = 0 := by rw [hPe, inner_zero_right]
    have t3 : 0 ≤ (inner ℂ (e : E) ((e : E) + H e)).re := by
      rw [inner_add_right, Complex.add_re, nsq]
      have := hpos e
      positivity
    rw [h3, inner_add_right, t1]
    conv_rhs => rw [hxE, inner_add_left, t2, zero_add]
    rw [Complex.add_re]
    linarith
