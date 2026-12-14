import OMAStatements.S_mo_251385

namespace OMA.S_mo_251385

variable {A B : Type*} [DistribLattice A] [Order.Coframe B]

lemma extend_coe' (f : SupHom A B) (a : A) : extend f (a : WithBot A) = f a := rfl
lemma extend_bot' (f : SupHom A B) : extend f (⊥ : WithBot A) = ⊥ := rfl

lemma extend_mono' (f : SupHom A B) : Monotone (extend f) := OrderHomClass.mono (extend f)

lemma extend_sup' (h f : SupHom A B) (x : WithBot A) :
    extend (h ⊔ f) x = extend h x ⊔ extend f x := by
  induction x using WithBot.recBotCoe
  · simp [extend_bot']
  · simp [extend_coe', SupHom.sup_apply]

lemma meetValue_mono (f g : SupHom A B) {a b : A} (hab : a ≤ b) :
    meetValue f g a ≤ meetValue f g b := by
  refine le_iInf fun p => iInf_le_of_le ⟨(p.val.1 ⊓ a, p.val.2 ⊓ a), ?_⟩ ?_
  · show p.val.1 ⊓ (a : WithBot A) ⊔ p.val.2 ⊓ a = a
    rw [← inf_sup_right, p.2]
    exact inf_eq_right.mpr (WithBot.coe_le_coe.mpr hab)
  · exact sup_le_sup (extend_mono' f inf_le_left) (extend_mono' g inf_le_left)

lemma meetValue_sup (f g : SupHom A B) (a b : A) :
    meetValue f g (a ⊔ b) = meetValue f g a ⊔ meetValue f g b := by
  refine le_antisymm ?_ (sup_le (meetValue_mono f g le_sup_left) (meetValue_mono f g le_sup_right))
  unfold meetValue
  rw [iInf_sup_eq]
  refine le_iInf fun p => ?_
  rw [sup_iInf_eq]
  refine le_iInf fun q => ?_
  refine iInf_le_of_le ⟨(p.val.1 ⊔ q.val.1, p.val.2 ⊔ q.val.2), ?_⟩ ?_
  · show p.val.1 ⊔ q.val.1 ⊔ (p.val.2 ⊔ q.val.2) = ((a ⊔ b : A) : WithBot A)
    rw [sup_sup_sup_comm, p.2, q.2, WithBot.coe_sup]
  · show extend f (p.val.1 ⊔ q.val.1) ⊔ extend g (p.val.2 ⊔ q.val.2) ≤ _
    rw [map_sup, map_sup, sup_sup_sup_comm]

def meetHom (f g : SupHom A B) : SupHom A B where
  toFun := meetValue f g
  map_sup' := meetValue_sup f g

lemma extend_split (h : SupHom A B) {a : A} (p : Decomposition a) :
    extend h p.val.1 ⊔ extend h p.val.2 = h a := by
  rw [← map_sup, p.2]; rfl

end OMA.S_mo_251385

open OMA.S_mo_251385 in
theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  refine ⟨meetHom, fun f g a => rfl, fun f g => ⟨⟨?_, ?_⟩, ?_⟩, fun f g h => ?_⟩
  · intro a
    exact iInf_le_of_le ⟨((a : WithBot A), ⊥), by simp⟩ (by simp [extend_bot']; rfl)
  · intro a
    exact iInf_le_of_le ⟨(⊥, (a : WithBot A)), by simp⟩ (by simp [extend_bot']; rfl)
  · rintro h ⟨hf, hg⟩ a
    refine le_iInf fun p => ?_
    rw [← extend_split h p]
    have hf' : ∀ x, extend h x ≤ extend f x := by
      intro x; induction x using WithBot.recBotCoe
      · exact le_rfl
      · exact hf _
    have hg' : ∀ x, extend h x ≤ extend g x := by
      intro x; induction x using WithBot.recBotCoe
      · exact le_rfl
      · exact hg _
    exact sup_le_sup (hf' _) (hg' _)
  · ext a
    show h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
    unfold meetValue
    rw [sup_iInf_eq]
    refine iInf_congr fun p => ?_
    rw [extend_sup', extend_sup', sup_sup_sup_comm, extend_split h p]
