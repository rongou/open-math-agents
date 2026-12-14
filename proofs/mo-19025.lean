import OMAStatements.S_mo_19025
import Mathlib

namespace OMA.S_mo_19025

/-- Any two maps into a contractible space are homotopic. -/
theorem homotopic_of_contractible {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (a b : C(X, Y)) : a.Homotopic b := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have ha : a.Homotopic ((ContinuousMap.const Y y).comp a) := by
    simpa using (hy.comp (ContinuousMap.Homotopic.refl a))
  have hb : b.Homotopic ((ContinuousMap.const Y y).comp b) := by
    simpa using (hy.comp (ContinuousMap.Homotopic.refl b))
  exact ha.trans hb.symm

/-- The real line is not homeomorphic to the closed half-line. -/
theorem no_homeo (h : ℝ ≃ₜ Set.Ici (0 : ℝ)) : False := by
  have hc : Continuous (fun x : ℝ => ((h x : Set.Ici (0 : ℝ)) : ℝ)) :=
    continuous_subtype_val.comp h.continuous
  have hi : Function.Injective (fun x : ℝ => ((h x : Set.Ici (0 : ℝ)) : ℝ)) :=
    Subtype.val_injective.comp h.injective
  set c : ℝ := h.symm ⟨0, Set.self_mem_Ici⟩ with hcdef
  have h0 : ((h c : Set.Ici (0 : ℝ)) : ℝ) = 0 := by
    simp [hcdef]
  rcases hc.strictMono_of_inj hi with hm | ha
  · have h1 := hm (show c - 1 < c by linarith)
    have h2 : (0 : ℝ) ≤ ((h (c - 1) : Set.Ici (0 : ℝ)) : ℝ) := (h (c - 1)).2
    simp only at h1
    linarith
  · have h1 := ha (show c < c + 1 by linarith)
    have h2 : (0 : ℝ) ≤ ((h (c + 1) : Set.Ici (0 : ℝ)) : ℝ) := (h (c + 1)).2
    simp only at h1
    linarith

/-- The map `x ↦ x cos (π x)` sends the half-line onto the real line. -/
theorem osc_surj (t : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x * Real.cos (x * Real.pi) = t := by
  obtain ⟨n, hn⟩ := exists_nat_ge |t|
  have hcont : ContinuousOn (fun x : ℝ => x * Real.cos (x * Real.pi))
      (Set.Icc ((2 * n : ℕ) : ℝ) ((2 * n + 1 : ℕ) : ℝ)) := by
    apply Continuous.continuousOn
    fun_prop
  have hle : ((2 * n : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have key := intermediate_value_Icc' hle hcont
  have ha : ((2 * n : ℕ) : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * Real.pi) = 2 * n := by
    rw [Real.cos_nat_mul_pi]
    simp
  have hb : ((2 * n + 1 : ℕ) : ℝ) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * Real.pi)
      = -(2 * n + 1) := by
    rw [Real.cos_nat_mul_pi]
    simp [pow_succ]
  have habs := abs_le.mp hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmem : t ∈ Set.Icc
      (((2 * n + 1 : ℕ) : ℝ) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * Real.pi))
      (((2 * n : ℕ) : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * Real.pi)) := by
    rw [ha, hb]
    constructor <;> linarith
  obtain ⟨x, hx, hxt⟩ := key hmem
  refine ⟨x, ?_, hxt⟩
  have := hx.1
  push_cast at this
  linarith

end OMA.S_mo_19025

open OMA.S_mo_19025 in
theorem OMA.solution : type_of% @OMA.S_mo_19025.main := by
  have hcs : ContractibleSpace (Set.Ici (0 : ℝ)) :=
    (convex_Ici (0 : ℝ)).contractibleSpace ⟨0, Set.self_mem_Ici⟩
  have hlc : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  let f : C(ℝ, Set.Ici (0 : ℝ)) :=
    ⟨fun x => ⟨|x|, abs_nonneg x⟩, Continuous.subtype_mk continuous_abs _⟩
  let g : C(Set.Ici (0 : ℝ), ℝ) :=
    ⟨fun y => (y : ℝ) * Real.cos ((y : ℝ) * Real.pi), by fun_prop⟩
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y : ℝ), ?_⟩
    apply Subtype.ext
    exact abs_of_nonneg y.2
  have hg : Function.Surjective g := by
    intro t
    obtain ⟨x, hx, hxt⟩ := osc_surj t
    exact ⟨⟨x, hx⟩, hxt⟩
  have hgf : ∀ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n]) = Set.univ := fun n =>
    ((hg.comp hf).iterate n).range_eq
  have hfg : ∀ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n]) = Set.univ := fun n =>
    ((hf.comp hg).iterate n).range_eq
  have h1 : (⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) = Set.univ := by
    exact Set.iInter_eq_univ.mpr (fun n => hgf (n + 1))
  have h2 : (⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1])) = Set.univ := by
    exact Set.iInter_eq_univ.mpr (fun n => hfg (n + 1))
  refine ⟨ℝ, Set.Ici (0 : ℝ), inferInstance, inferInstance, inferInstance, hlc,
    inferInstance, inferInstance, f, g, ?_, ?_, ?_, ?_⟩
  · exact ⟨ContinuousMap.Homotopy.affine _ _⟩
  · exact homotopic_of_contractible _ _
  · rintro ⟨N, N', hN, -⟩
    have h := hN 1 (by rw [hgf N]; trivial)
    have h' : |(1 : ℝ)| * Real.cos (|(1 : ℝ)| * Real.pi) = 1 := h
    rw [abs_one, one_mul, one_mul, Real.cos_pi] at h'
    norm_num at h'
  · rintro ⟨e⟩
    exact no_homeo ((((Homeomorph.Set.univ ℝ).symm.trans (Homeomorph.setCongr h1.symm)).trans
      e).trans ((Homeomorph.setCongr h2).trans (Homeomorph.Set.univ _)))
