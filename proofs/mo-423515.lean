import OMAStatements.S_mo_423515
import Mathlib

private def NW {X K : Type} [TopologicalSpace X] (f : X → K) := ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)

private lemma bump {X : Type} [TopologicalSpace X] [h : CompletelyRegularSpace X] {U : Set X} (ho : IsOpen U) {x : X} (hx : x ∈ U) : ∃ g : BoundedContinuousFunction X ℝ, g x = 1 ∧ ∀ y, y ∉ U → g y = 0 := by
  obtain ⟨f, hf, hfx, hfU⟩ := h.completely_regular x Uᶜ ho.isClosed_compl (by simpa using hx)
  let g : BoundedContinuousFunction X ℝ := ⟨⟨fun y => 1 - (f y : ℝ), by fun_prop⟩, 1, by
    intro a b
    change |(1 - (f a : ℝ)) - (1 - (f b : ℝ))| ≤ 1
    rw [abs_le]; constructor <;> linarith [(f a).property.1, (f a).property.2, (f b).property.1, (f b).property.2]⟩
  refine ⟨g, ?_, ?_⟩
  · change 1 - (f x : ℝ) = 1
    simp [hfx]
  · intro y hy
    change 1 - (f y : ℝ) = 0
    simp [hfU hy]

private noncomputable def boundedF {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) : BoundedContinuousFunction X ℝ := ⟨⟨fun x => Real.arctan (f x), by fun_prop⟩, Real.pi, by
  intro a b
  change |Real.arctan (f a) - Real.arctan (f b)| ≤ Real.pi
  rw [abs_le]; constructor <;> linarith [Real.arctan_lt_pi_div_two (f a), Real.neg_pi_div_two_lt_arctan (f a), Real.arctan_lt_pi_div_two (f b), Real.neg_pi_div_two_lt_arctan (f b)]⟩

private lemma transportNW {X K L : Type} [TopologicalSpace X] {f : X → K} (h : NW f) {j : K → L} (hj : Function.Injective j) : NW (fun x => j (f x)) := by
  intro U ho hn hs
  apply h U ho hn
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact hj (hs ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

private lemma vanish {X K : Type} [TopologicalSpace X] [Field K] [TopologicalSpace K] [T2Space K] [T1Space K] {f g : X → K} (h : NW f) (hg : Continuous g) (c : K) (he : ∀ x, f x * g x = c * g x) (x : X) : g x = 0 := by
  by_contra hx
  apply h {y | g y ≠ 0} (isOpen_ne_fun hg continuous_const) ⟨x, hx⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (mul_right_cancel₀ ha (he a)).trans (mul_right_cancel₀ hb (he b)).symm

private noncomputable def complexF {X : Type} [TopologicalSpace X] (f : BoundedContinuousFunction X ℝ) : BoundedContinuousFunction X ℂ := ⟨⟨fun x => (f x : ℂ), by fun_prop⟩, by
  obtain ⟨C, hC⟩ := f.map_bounded'
  refine ⟨C, ?_⟩
  intro x y
  change dist (f x : ℂ) (f y : ℂ) ≤ C
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  exact hC x y⟩

theorem OMA.solution : type_of% @OMA.S_mo_423515.main := by
  intro X ht hc
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨f,h⟩
    refine ⟨f, fun g c he => ?_⟩
    ext x
    exact vanish h g.continuous c (fun y => DFunLike.congr_fun he y) x
  · rintro ⟨f,h⟩
    refine ⟨f, fun U ho ⟨x,hx⟩ hs => ?_⟩
    obtain ⟨g,hg,hu⟩ := bump ho hx
    have he := h g.toContinuousMap (f x) (by
      ext y
      change f y * g y = f x * g y
      by_cases hy : y ∈ U
      · rw [hs ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩]
      · simp [hu y hy])
    have hz : g x = 0 := DFunLike.congr_fun he x
    linarith
  · rintro ⟨f,h⟩
    refine ⟨boundedF f, fun g c he => ?_⟩
    ext x
    exact vanish (transportNW h Real.arctan_injective) g.continuous c (fun y => DFunLike.congr_fun he y) x
  · rintro ⟨f,h⟩
    refine ⟨f.toContinuousMap, fun U ho ⟨x,hx⟩ hs => ?_⟩
    obtain ⟨g,hg,hu⟩ := bump ho hx
    have he := h g (f x) (by
      ext y
      change f y * g y = f x * g y
      by_cases hy : y ∈ U
      · exact congrArg (· * g y) (hs ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩)
      · simp [hu y hy])
    have hz : g x = 0 := DFunLike.congr_fun he x
    linarith
  · rintro ⟨f,h⟩
    refine ⟨complexF (boundedF f), fun x => Complex.conj_ofReal _, fun g c he => ?_⟩
    apply DFunLike.ext
    intro x
    exact vanish (transportNW (transportNW h Real.arctan_injective) Complex.ofReal_injective) g.continuous c (fun y => DFunLike.congr_fun he y) x
  · rintro ⟨f, hf, h⟩
    let r : C(X, ℝ) := ⟨fun y => (f y).re, by fun_prop⟩
    refine ⟨r, fun U ho ⟨x,hx⟩ hs => ?_⟩
    obtain ⟨g,hg,hu⟩ := bump ho hx
    have hi (z : X) : (f z).im = 0 := by
      have hh := congrArg Complex.im (hf z)
      change -(f z).im = (f z).im at hh
      linarith
    have he := h (complexF g) (f x) (by
      apply DFunLike.ext
      intro y
      change f y * (g y : ℂ) = f x * (g y : ℂ)
      by_cases hy : y ∈ U
      · exact congrArg (· * (g y : ℂ)) (Complex.ext (hs ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩) ((hi y).trans (hi x).symm))
      · simp [hu y hy])
    have hz : (g x : ℂ) = 0 := DFunLike.congr_fun he x
    simp [hg] at hz
