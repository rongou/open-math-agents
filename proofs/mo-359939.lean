import OMAStatements.S_mo_359939

open OMA.S_mo_359939

namespace OMA.P_mo_359939

lemma harm_const (c : ℂ) : Harm (fun _ => c) := by
  refine ⟨contDiff_const, fun p => ?_⟩
  simp [dx, dy]

lemma exact_zero : ExactForm (fun _ => (0 : ℂ)) := by
  refine ⟨fun _ => 0, contDiff_const, ?_⟩
  funext p
  simp [db, dx, dy]

lemma exact_neg_one : ExactForm (fun _ => (-1 : ℂ)) := by
  refine ⟨fun p => -(((p.1 : ℝ) : ℂ) - Complex.I * ((p.2 : ℝ) : ℂ)), ?_, ?_⟩
  · have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (h1.sub (contDiff_const.mul h2)).neg
  · funext p
    have hx : HasDerivAt (fun t : ℝ => -(((t : ℝ) : ℂ) - Complex.I * ((p.2 : ℝ) : ℂ))) (-1) p.1 := by
      have := ((hasDerivAt_id p.1).ofReal_comp.sub_const (Complex.I * ((p.2 : ℝ) : ℂ))).neg
      exact this
    have hy : HasDerivAt (fun t : ℝ => -(((p.1 : ℝ) : ℂ) - Complex.I * ((t : ℝ) : ℂ))) Complex.I p.2 := by
      have := (((hasDerivAt_id p.2).ofReal_comp.const_mul Complex.I).const_sub ((p.1 : ℝ) : ℂ)).neg
      convert this using 1 <;> first | rfl | simp
    simp only [db, dx, dy]
    rw [hx.deriv, hy.deriv]
    ring_nf
    rw [Complex.I_sq]
    ring

end OMA.P_mo_359939

open OMA.P_mo_359939 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359939.main) := by
  intro H
  rcases H with H | H
  · obtain ⟨eh, _, huniq⟩ := H (fun _ => 0) contDiff_const
    have e1 := huniq ((fun _ => 0), (fun _ => 0)) ⟨exact_zero, harm_const 0, by funext p; simp⟩
    have e2 := huniq ((fun _ => -1), (fun _ => 1)) ⟨exact_neg_one, harm_const 1, by funext p; simp⟩
    have := congrFun (congrArg Prod.snd (e1.trans e2.symm)) (0, 0)
    norm_num at this
  · obtain ⟨h, _, huniq⟩ := H (fun _ => 0) contDiff_const
    have e1 := huniq (fun _ => 0) ⟨harm_const 0, by
      have : ((fun _ => (0 : ℂ)) - fun _ => (0 : ℂ) : Coeff) = fun _ => 0 := by funext p; simp
      rw [this]; exact exact_zero⟩
    have e2 := huniq (fun _ => 1) ⟨harm_const 1, by
      have : ((fun _ => (0 : ℂ)) - fun _ => (1 : ℂ) : Coeff) = fun _ => -1 := by funext p; simp
      rw [this]; exact exact_neg_one⟩
    have := congrFun (e1.trans e2.symm) (0, 0)
    norm_num at this
