import OMAStatements.S_mo_167745

open OMA.S_mo_167745
open Set

theorem OMA.solution : type_of% @OMA.S_mo_167745.main := by
  intro n f D hf hD x hx
  constructor
  · intro hm
    let E := EuclideanSpace ℝ (Fin n)
    let A : Set (E × ℝ) := {p | f p.1 < p.2}
    let B : Set (E × ℝ) := D ×ˢ {f x}
    have hA : Convex ℝ A := by
      simpa [A] using hf.convex_strict_epigraph
    have hc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    have hAo : IsOpen A := isOpen_lt (hc.comp continuous_fst) continuous_snd
    have hB : Convex ℝ B := hD.prod (convex_singleton (f x))
    have hd : Disjoint A B := by
      rw [Set.disjoint_left]
      intro p hp hq
      have hp' : f p.1 < p.2 := hp
      have hq' : p.1 ∈ D ∧ p.2 = f x := by simpa [B] using hq
      have hh := (isMinOn_iff.mp hm) p.1 hq'.1
      linarith [hq'.2]
    obtain ⟨L, u, hL, hU⟩ := geometric_hahn_banach_open hA hAo hB hd
    let g : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let c : ℝ := L (0, 1)
    have splitL (y : E) (t : ℝ) : L (y,t) = g y + c * t := by
      have heq : (y,t) = (y,0) + t • ((0,1) : E × ℝ) := by simp
      rw [heq, map_add, map_smul]
      change L (y,0) + t • c = g y + c * t
      change L (y,0) + t * c = L (y,0) + c * t
      ring
    have hU' (y : E) (hy : y ∈ D) : u ≤ g y + c * f x := by
      rw [← splitL]
      exact hU (y,f x) (by simp [B, hy])
    have hL' (y : E) (t : ℝ) (ht : f y < t) : g y + c * t < u := by
      rw [← splitL]
      exact hL (y,t) ht
    have hcn : c < 0 := by
      have h₁ := hL' x (f x + 1) (by linarith)
      have h₂ := hU' x hx
      linarith
    have hn : 0 < -c := by linarith
    have hw (y : E) : g y + c * f y ≤ u := by
      by_contra! h
      let d := (g y + c * f y - u) / (-c)
      have hdpos : 0 < d := div_pos (by linarith) hn
      have he : d * (-c) = g y + c * f y - u :=
        div_mul_cancel₀ _ (ne_of_gt hn)
      have hl := hL' y (f y + d) (by linarith)
      linarith only [he, hl]
    have hu : u = g x + c * f x := le_antisymm (hU' x hx) (hw x)
    let q : E →L[ℝ] ℝ := (-c)⁻¹ • g
    let v : E := (InnerProductSpace.toDual ℝ E).symm q
    have hv (y : E) : inner ℝ v (y - x) = (g y - g x) / (-c) := by
      change inner ℝ ((InnerProductSpace.toDual ℝ E).symm q) (y - x) = _
      rw [InnerProductSpace.toDual_symm_apply]
      change (-c)⁻¹ * g (y - x) = _
      rw [map_sub, div_eq_mul_inv, mul_comm]
    refine ⟨v, ?_, ?_⟩
    · intro y
      rw [hv]
      have hyy := hw y
      have hq : (g y - g x) / (-c) ≤ f y - f x := by
        apply (div_le_iff₀ hn).mpr
        linarith only [hyy, hu]
      linarith
    · intro y hy
      rw [hv]
      apply div_nonneg _ hn.le
      linarith [hU' y hy, hu]
  · rintro ⟨v, hv, hD'⟩
    apply isMinOn_iff.mpr
    intro y hy
    linarith [hv y, hD' y hy]
