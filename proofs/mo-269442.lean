import OMAStatements.S_mo_269442
import Mathlib
open Set Filter Topology UniformSpace OMA.S_mo_269442
variable {G : Type*} [Group G] [UniformSpace G] [T2Space G] [IsTopologicalGroup G]
private lemma shifts (H : (uniformity G).HasBasis (fun V : Set G => V ∈ 𝓝 (1 : G)) ent) (g : G) : UniformContinuous (fun x : G => g*x) ∧ UniformContinuous (fun x : G => x*g) := by
  have aux (a : G) (V : Set G) (hV : V ∈ 𝓝 (1 : G)) : {x : G | a*x*a⁻¹ ∈ V} ∈ 𝓝 (1 : G) := by
    have h : Continuous (fun x : G => a*x*a⁻¹) := by fun_prop
    exact (h.continuousAt.preimage_mem_nhds (by simpa using hV))
  constructor <;> apply (H.uniformContinuous_iff H).mpr <;> intro V hV
  · refine ⟨_,inter_mem (aux g V hV) hV,?_⟩
    rintro x y ⟨u,hu,v,hv,e⟩
    exact ⟨g*u*g⁻¹,hu.1,v,hv.2,by dsimp at e ⊢; rw [e]; group⟩
  · refine ⟨_,inter_mem hV (aux g⁻¹ V hV),?_⟩
    rintro x y ⟨u,hu,v,hv,e⟩
    exact ⟨u,hu.1,g⁻¹*v*g,by simpa using hv.2,by dsimp at e ⊢; rw [e]; group⟩
private lemma inversion (H : (uniformity G).HasBasis (fun V : Set G => V ∈ 𝓝 (1 : G)) ent) : UniformContinuous (fun x : G => x⁻¹) := by
  apply (H.uniformContinuous_iff H).mpr
  intro V hV
  refine ⟨(fun x : G => x⁻¹) ⁻¹' V,continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hV),?_⟩
  rintro x y ⟨u,hu,v,hv,e⟩
  exact ⟨v⁻¹,hv,u⁻¹,hu,by dsimp at e ⊢; rw [e]; group⟩
private noncomputable def liftHomeo (e : G ≃ G) (h : UniformContinuous e) (k : UniformContinuous e.symm) : Completion G ≃ₜ Completion G where
  toFun := Completion.map e
  invFun := Completion.map e.symm
  left_inv x := by
    refine Completion.induction_on x (isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id) ?_
    intro a; change Completion.map e.symm (Completion.map e (a : Completion G)) = _
    rw [Completion.map_coe h,Completion.map_coe k,e.symm_apply_apply]
  right_inv x := by
    refine Completion.induction_on x (isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id) ?_
    intro a; change Completion.map e (Completion.map e.symm (a : Completion G)) = _
    rw [Completion.map_coe k,Completion.map_coe h,e.apply_symm_apply]
  continuous_toFun := Completion.continuous_map
  continuous_invFun := Completion.continuous_map

theorem OMA.solution : type_of% @OMA.S_mo_269442.main := by
  intro G _ _ _ _ H
  let l (g : G) := liftHomeo (Equiv.mulLeft g) (shifts H g).1 (shifts H g⁻¹).1
  let r (g : G) := liftHomeo (Equiv.mulRight g) (shifts H g).2 (shifts H g⁻¹).2
  let i := liftHomeo (Equiv.inv G) (inversion H) (inversion H)
  have lj (g a : G) : l g (a : Completion G) = ((g*a : G) : Completion G) := Completion.map_coe (shifts H g).1 a
  have rj (g a : G) : r g (a : Completion G) = ((a*g : G) : Completion G) := Completion.map_coe (shifts H g).2 a
  have ij (a : G) : i (a : Completion G) = (↑a⁻¹ : Completion G) := Completion.map_coe (inversion H) a
  refine ⟨l,r,i,fun g h => ⟨lj g h,rj h g⟩,ij,?_,?_,?_,?_⟩
  · intro x; refine Completion.induction_on x ?_ ?_
    · apply isClosed_eq (i.continuous.comp i.continuous) continuous_id
    · intro a; simp only [ij,inv_inv]
  · intro x; constructor <;> refine Completion.induction_on x ?_ ?_
    all_goals first | apply isClosed_eq <;> fun_prop | intro a; simp [lj,rj]
  · intro g h x; refine ⟨?_,?_,?_⟩ <;> refine Completion.induction_on x ?_ ?_
    all_goals first | apply isClosed_eq <;> fun_prop | intro a; simp [lj,rj,mul_assoc]
  · intro g x; refine Completion.induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a; simp [ij,lj,rj]
