import OMAStatements.S_mo_70461

open OMA.S_mo_70461

theorem OMA.solution : type_of% @OMA.S_mo_70461.main := by
  intro F₁ F₂ _ equiv₁ equiv₂ subst bind eqNum evalGraph hcong hsub htrans hgraph hcomp hfix φ
  have hf : Computable (fun c : Nat.Partrec.Code =>
      Nat.Partrec.Code.const (Encodable.encode (bind (evalGraph (Encodable.encode c)) φ))) :=
    Nat.Partrec.Code.primrec_const.to_comp.comp
      (Computable.encode.comp ((hcomp φ).comp Computable.encode))
  obtain ⟨c, hc⟩ := hfix _ hf
  refine ⟨bind (evalGraph (Encodable.encode c)) φ, ?_⟩
  have hmem : Encodable.encode (bind (evalGraph (Encodable.encode c)) φ) ∈ c.eval 0 := by
    rw [← hc, Nat.Partrec.Code.eval_const]
    exact Part.mem_some _
  exact htrans _ _ _ (hcong _ _ φ (hgraph c _ hmem)) (hsub φ _)
