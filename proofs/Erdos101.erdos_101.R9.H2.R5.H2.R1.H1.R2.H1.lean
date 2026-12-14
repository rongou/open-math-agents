import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1 := by
  classical
  intro V hv hp
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun v : V => v.val) (fun v => hv v.val v.property)
  let P := {p : V × V // p.1.val ≠ p.2.val}
  let d (p : P) := p.val.1.val - (g p.val.1.val / g p.val.2.val) • p.val.2.val
  have hd (p : P) : d p ≠ 0 := fun h =>
    hp _ p.val.1.property _ p.val.2.property p.property _ (sub_eq_zero.mp h)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  refine ⟨f, g, fun v h => hg ⟨v, h⟩, ?_⟩
  intro u hu v hvm heq
  by_contra huv
  let p : P := ⟨(⟨u, hu⟩, ⟨v, hvm⟩), huv⟩
  apply hf p
  change f (u - (g u / g v) • v) = 0
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  have hgu := hg ⟨u, hu⟩
  have hgv := hg ⟨v, hvm⟩
  change f u / g u = f v / g v at heq
  have hcross := (div_eq_div_iff hgu hgv).mp heq
  field_simp [hgv]
  linarith only [hcross]
