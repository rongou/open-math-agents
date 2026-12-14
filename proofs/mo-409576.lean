import OMAStatements.S_mo_409576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409576.main := by
  intro V _ _ _ B hB ι _ δ hδ hspan hfin
  set G := Subgroup.closure (Set.range fun i => Module.reflection (hδ i))
  have := Fintype.ofFinite G
  let e := (Module.finBasis ℝ V).equivFun
  let ip : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ (fun x y => dotProduct (e x) (e y))
    (by intros; simp [add_dotProduct]) (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add]) (by intros; simp [dotProduct_smul])
  have ip_apply : ∀ x y, ip x y = dotProduct (e x) (e y) := fun _ _ => rfl
  have ip_symm : ∀ x y, ip x y = ip y x := fun x y => by
    rw [ip_apply, ip_apply, dotProduct_comm]
  have ip_pos : ∀ x : V, x ≠ 0 → 0 < ip x x := by
    intro x hx
    rw [ip_apply]
    have : e x ≠ 0 := by simpa using hx
    exact lt_of_le_of_ne (by unfold dotProduct; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (e x i))) (fun h => this (dotProduct_self_eq_zero.1 h.symm))
  clear_value ip
  let Q : LinearMap.BilinForm ℝ V := ∑ g : G, ip.compl₁₂ (g.1 : V →ₗ[ℝ] V) (g.1 : V →ₗ[ℝ] V)
  have hQ : ∀ x y, Q x y = ∑ g : G, ip (g.1 x) (g.1 y) := by
    intro x y; simp [Q]
  clear_value Q
  have ip_nn : ∀ v, 0 ≤ ip v v := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (ip_pos v hv).le
  have Qinv : ∀ g ∈ G, ∀ x y, Q (g x) (g y) = Q x y := by
    intro g hg x y
    rw [hQ, hQ]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hg⟩) _ _
      (fun h => by simp only [Equiv.coe_mulRight, Subgroup.coe_mul, LinearEquiv.mul_apply])
  have Qsymm : ∀ x y, Q x y = Q y x := fun x y => by
    rw [hQ, hQ]; exact Finset.sum_congr rfl (fun g _ => ip_symm _ _)
  have Qpos : ∀ x : V, x ≠ 0 → 0 < Q x x := by
    intro x hx
    rw [hQ]
    exact Finset.sum_pos' (fun g _ => ip_nn _) ⟨1, Finset.mem_univ _, by simpa using ip_pos x hx⟩
  have Qnn : ∀ x : V, 0 ≤ Q x x := fun x => by
    rw [hQ]; exact Finset.sum_nonneg (fun g _ => ip_nn _)
  have rmem : ∀ i, Module.reflection (hδ i) ∈ G := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  let c : ι → ℝ := fun i => Q (δ i) (δ i) / 2
  have key : ∀ i y, Q (δ i) y = c i * B (δ i) y := by
    intro i y
    set y' := y - (B (δ i) y / 2) • δ i with hy'
    have hB' : B (δ i) y' = 0 := by
      rw [hy', map_sub, map_smul, hδ i, smul_eq_mul]; ring
    have hs1 : Module.reflection (hδ i) y' = y' := by
      rw [Module.reflection_apply, hB', zero_smul, sub_zero]
    have hs2 : Module.reflection (hδ i) (δ i) = - δ i := Module.reflection_apply_self _
    have h1 := Qinv _ (rmem i) (δ i) y'
    rw [hs1, hs2, map_neg, LinearMap.neg_apply] at h1
    have h0 : Q (δ i) y' = 0 := by linarith
    rw [hy', map_sub, map_smul, smul_eq_mul] at h0
    simp only [c]
    linear_combination h0
  have cpos : ∀ i, 0 < c i := by
    intro i
    have : δ i ≠ 0 := by
      intro h; have := hδ i; rw [h] at this; simp at this
    exact div_pos (Qpos _ this) two_pos
  intro x hx
  have := Fintype.ofFinite ι
  have hxmem : x ∈ Submodule.span ℝ (Set.range δ) := hspan ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hxmem
  let L := Finset.univ.image c
  let xs : ℝ → V := fun l => ∑ i ∈ Finset.univ.filter (fun i => c i = l), a i • δ i
  have hxs : x = ∑ l ∈ L, xs l := by
    rw [← ha]
    exact (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i)) _).symm
  have keyl : ∀ l y, Q (xs l) y = l * B (xs l) y := by
    intro l y
    simp only [xs, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rw [key, hi.2]; ring
  have orth : ∀ l m, l ≠ m → B (xs l) (xs m) = 0 := by
    intro l m hlm
    have h1 := keyl l (xs m)
    have h2 := keyl m (xs l)
    rw [Qsymm, h2, hB.eq] at h1
    have : (m - l) * B (xs l) (xs m) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hlm
    · exact h
  have Lpos : ∀ l ∈ L, 0 < l := by
    intro l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hl
    exact cpos i
  have hBx : B x x = ∑ l ∈ L, Q (xs l) (xs l) / l := by
    rw [hxs]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [Finset.sum_eq_single l (fun m _ hml => orth m l hml)
      (fun h => absurd hl h)]
    rw [keyl]; field_simp [(Lpos l hl).ne']
  rw [hBx]
  have hne : ∃ l ∈ L, xs l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx
    rw [hxs]
    exact Finset.sum_eq_zero hcon
  obtain ⟨l, hl, hl0⟩ := hne
  exact Finset.sum_pos' (fun m hm => div_nonneg (Qnn _) (Lpos m hm).le)
    ⟨l, hl, div_pos (Qpos _ hl0) (Lpos l hl)⟩
