import OMAStatements.S_mo_315649
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_315649

def mkCoeq {C D : StrictMonCat} (E : LeftAdjEquiv C D) {X Y : C.Obj} (d₀ d₁ : C.Hom X Y)
    (Q : Coequalizer C d₀ d₁) : Coequalizer D (E.F.map d₀) (E.F.map d₁) where
  obj := E.F.obj Q.obj
  proj := E.F.map Q.proj
  coeq_cond := by rw [← E.F.map_comp, ← E.F.map_comp, Q.coeq_cond]
  univEquiv Z :=
    have key : ∀ (w : C.Hom Y (E.G.obj Z)), C.comp d₀ w = C.comp d₁ w →
        D.comp (E.F.map d₀) ((E.homEquiv Y Z).symm w) = D.comp (E.F.map d₁) ((E.homEquiv Y Z).symm w) := by
      intro w hw
      apply (E.homEquiv X Z).injective
      have h0 := E.homEquiv_nat_left d₀ ((E.homEquiv Y Z).symm w)
      have h1 := E.homEquiv_nat_left d₁ ((E.homEquiv Y Z).symm w)
      simp only [Equiv.toFun_as_coe, Equiv.apply_symm_apply] at h0 h1
      rw [h0, h1, hw]
    have key2 : ∀ s : { h : D.Hom (E.F.obj Y) Z // D.comp (E.F.map d₀) h = D.comp (E.F.map d₁) h },
        C.comp d₀ (E.homEquiv Y Z s.val) = C.comp d₁ (E.homEquiv Y Z s.val) := by
      intro s
      have h0 := E.homEquiv_nat_left d₀ s.val
      have h1 := E.homEquiv_nat_left d₁ s.val
      simp only [Equiv.toFun_as_coe] at h0 h1
      rw [← h0, ← h1, s.property]
    { toFun := fun u => ⟨(E.homEquiv Y Z).symm
          (Q.univEquiv (E.G.obj Z) (E.homEquiv Q.obj Z u)).val,
          key _ (Q.univEquiv (E.G.obj Z) (E.homEquiv Q.obj Z u)).property⟩
      invFun := fun s => (E.homEquiv Q.obj Z).symm
          ((Q.univEquiv (E.G.obj Z)).symm ⟨E.homEquiv Y Z s.val, key2 s⟩)
      left_inv := fun u => by simp
      right_inv := fun s => by apply Subtype.ext; simp }
  univEquiv_toFun Z u := by
    have h := Q.univEquiv_toFun (E.G.obj Z) (E.homEquiv Q.obj Z u)
    have n := E.homEquiv_nat_left Q.proj u
    simp only [Equiv.toFun_as_coe] at h n
    show (E.homEquiv Y Z).symm _ = _
    rw [Equiv.symm_apply_eq]
    rw [h, n]

theorem uniq {D : StrictMonCat} {X Y : D.Obj} {d₀ d₁ : D.Hom X Y}
    (Q₁ Q₂ : Coequalizer D d₀ d₁) : IsoUnder D Q₁.proj Q₂.proj := by
  have a : ∀ (P R : Coequalizer D d₀ d₁), D.comp P.proj ((P.univEquiv R.obj).symm ⟨R.proj, R.coeq_cond⟩) = R.proj := by
    intro P R
    have := P.univEquiv_toFun R.obj ((P.univEquiv R.obj).symm ⟨R.proj, R.coeq_cond⟩)
    simp only [Equiv.toFun_as_coe, Equiv.apply_symm_apply] at this
    exact this.symm
  have c : ∀ (P R : Coequalizer D d₀ d₁),
      D.comp ((P.univEquiv R.obj).symm ⟨R.proj, R.coeq_cond⟩) ((R.univEquiv P.obj).symm ⟨P.proj, P.coeq_cond⟩) = D.id P.obj := by
    intro P R
    apply (P.univEquiv P.obj).injective
    apply Subtype.ext
    have h1 := P.univEquiv_toFun P.obj (D.comp ((P.univEquiv R.obj).symm ⟨R.proj, R.coeq_cond⟩) ((R.univEquiv P.obj).symm ⟨P.proj, P.coeq_cond⟩))
    have h2 := P.univEquiv_toFun P.obj (D.id P.obj)
    simp only [Equiv.toFun_as_coe] at h1 h2
    rw [h1, h2, ← D.comp_assoc, a P R, a R P, D.comp_id]
  exact ⟨(Q₁.univEquiv Q₂.obj).symm ⟨Q₂.proj, Q₂.coeq_cond⟩,
    (Q₂.univEquiv Q₁.obj).symm ⟨Q₁.proj, Q₁.coeq_cond⟩, c Q₁ Q₂, c Q₂ Q₁, a Q₁ Q₂, a Q₂ Q₁⟩

def f3 : Bool × Bool → Nat
  | (false, true) => 1
  | (true, false) => 2
  | _ => 0

theorem ne3 : Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (false, true) ∧
    Quot.mk DiagPairRel (false, true) ≠ Quot.mk DiagPairRel (true, false) ∧
    Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (true, false) := by
  have hf : ∀ a b, DiagPairRel a b → f3 a = f3 b := by
    intro a b h; cases h; rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (Quot.lift f3 hf) h; simp [f3] at this
  · have := congrArg (Quot.lift f3 hf) h; simp [f3] at this
  · have := congrArg (Quot.lift f3 hf) h; simp [f3] at this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_315649.main := by
  refine ⟨fun E _ _ d₀ d₁ Q => ⟨OMA_Helpers.mkCoeq E d₀ d₁ Q⟩, fun Q₁ Q₂ => OMA_Helpers.uniq Q₁ Q₂,
    fun E diag Q Q' => OMA_Helpers.uniq (OMA_Helpers.mkCoeq E.toLeftAdjEquiv _ _ Q) Q',
    ⟨true, false, fun h => Bool.noConfusion h⟩, ⟨true, false, fun h => Bool.noConfusion h⟩,
    fun X Y => ⟨{ toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
                  invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }⟩,
    OMA_Helpers.ne3, ?_⟩
  rintro ⟨e⟩
  have h := OMA_Helpers.ne3
  apply h.1
  exact e.symm.injective (Subsingleton.elim _ _)
