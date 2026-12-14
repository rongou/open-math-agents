import OMAStatements.S_mo_128822

open OMA.S_mo_128822

theorem OMA.solution : type_of% @OMA.S_mo_128822.main := by
  intro G I _ _ A P _ _ w hA hfree hw i j
  classical
  rw [hA i j]
  haveI : Fintype (MulAction.orbitRel.Quotient G (P i j)) := Fintype.ofFinite _
  let f : G × MulAction.orbitRel.Quotient G (P i j) → P i j := fun x => x.1 • x.2.out
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, q⟩ ⟨h, q'⟩ hgh
      simp only [f] at hgh
      have hq : q = q' := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        apply Quotient.sound
        refine (MulAction.orbitRel_apply).2 ⟨g⁻¹ * h, ?_⟩
        show (g⁻¹ * h) • q'.out = q.out
        rw [mul_smul, ← hgh, inv_smul_smul]
      subst hq
      have := hfree i j q.out hgh
      simp [this]
    · intro p
      have hm := Quotient.mk_out (s := MulAction.orbitRel G (P i j)) p
      rw [MulAction.orbitRel_apply] at hm
      obtain ⟨g, hg⟩ := hm
      refine ⟨(g⁻¹, Quotient.mk _ p), ?_⟩
      show g⁻¹ • (Quotient.mk _ p : MulAction.orbitRel.Quotient G (P i j)).out = p
      rw [← hg, inv_smul_smul]
  rw [← Fintype.sum_bijective f hf (fun x => w i j (f x)) (w i j) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [f, hw]
  exact ⟨∑ q : MulAction.orbitRel.Quotient G (P i j), w i j q.out, by
    simp [Finset.sum_const]⟩
