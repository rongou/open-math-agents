import OMAStatements.S_mo_427873
import Mathlib
open Topology Set
private def S : Set (ℝ × ℝ) := {p | ∃ q : ℚ, p.2 = (q : ℝ) * p.1}
private theorem hstar : StarConvex ℝ 0 S := by
  intro y hy a b ha hb hab
  obtain ⟨q, hq⟩ := hy
  refine ⟨q, ?_⟩
  simp [smul_eq_mul, hq]
  ring
 theorem OMA.solution : type_of% @OMA.S_mo_427873.main := by
  intro P hp hinv
  letI : ContractibleSpace S := hstar.contractibleSpace ⟨0, 0, by simp⟩
  refine ⟨TopCat.of S, inferInstance, inferInstance, inferInstance, hinv _ _ ?_ hp, ?_⟩
  · exact (ContractibleSpace.hequiv_unit (X := S)).some.symm
  · let x : S := ⟨(1,0), 0, by simp⟩
    let U : Set S := {p | 0 < p.val.1}
    refine ⟨x,U, isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val), by norm_num [x,U], ?_⟩
    intro V hV
    let f : ℚ → S := fun q => ⟨(1,(q : ℝ)), q, by simp⟩
    have hf : Continuous f := by fun_prop (disch := assumption)
    have hv : f ⁻¹' V ∈ 𝓝 (0:ℚ) := hf.continuousAt (by simpa [f,x] using hV)
    obtain ⟨q,hq,hne⟩ := (nhdsWithin_neBot.mp (inferInstance : (𝓝[≠] (0:ℚ)).NeBot)) hv
    refine ⟨f q,hq,?_⟩
    rintro ⟨p,hp'⟩
    change Path x (f q) at p
    change ∀ t, p t ∈ U at hp'
    let g : unitInterval → ℝ := fun t => (p t).val.2 / (p t).val.1
    have hg : Continuous g := (continuous_snd.comp (continuous_subtype_val.comp p.continuous)).div (continuous_fst.comp (continuous_subtype_val.comp p.continuous)) (fun t => ne_of_gt (hp' t))
    have hr (t) : ∃ r : ℚ, g t = r := by
      obtain ⟨r,hr⟩ := (p t).property
      exact ⟨r,(div_eq_iff (ne_of_gt (hp' t))).2 hr⟩
    choose k hk using hr
    have hc : Continuous k := Rat.isEmbedding_coe_real.continuous_iff.mpr (by simpa [Function.comp_def, ← hk] using hg)
    have hpre : IsPreconnected (range k) := by simpa using isPreconnected_univ.image k hc.continuousOn
    have he := hpre.subsingleton (mem_range_self (0:unitInterval)) (mem_range_self (1:unitInterval))
    have hreal := congrArg (fun r : ℚ => (r:ℝ)) he
    change (k 0 : ℝ) = (k 1 : ℝ) at hreal
    rw [← hk, ← hk] at hreal
    simpa [g,x,f,eq_comm] using hne (by exact_mod_cast (show (q:ℝ) = 0 by simpa [g,x,f] using hreal.symm))
