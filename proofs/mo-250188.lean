import OMAStatements.S_mo_250188
import Mathlib

namespace H250188
open OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]

lemma cocycle_one (φ : G →* MulAut A) (f : Cocycles φ) : f.val 1 = 1 := by
  have h := f.2.2 1 1
  simp at h
  exact h

def toSec (φ : G →* MulAut A) (f : Cocycles φ) : Sections φ :=
  ⟨{ toFun := fun g => ⟨f.val g, g⟩
     map_one' := by
       ext
       · simp [cocycle_one]
       · simp
     map_mul' := by
       intro g h
       ext
       · simp [f.2.2 g h]
       · simp }, fun _ => rfl, f.2.1⟩

def toCoc (φ : G →* MulAut A) (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.2.2, by
    intro g h
    show (s.val (g*h)).left = (s.val g).left * φ g (s.val h).left
    rw [map_mul, SemidirectProduct.mul_left, s.2.1 g]⟩

lemma toSec_apply (φ : G →* MulAut A) (f : Cocycles φ) (g : G) :
    (toSec φ f).val g = ⟨f.val g, g⟩ := rfl

def eqv (φ : G →* MulAut A) : Cocycles φ ≃ Sections φ where
  toFun := toSec φ
  invFun := toCoc φ
  left_inv f := rfl
  right_inv s := by
    apply Subtype.ext
    ext g
    · rfl
    · exact (s.2.1 g).symm

lemma rel_iff (φ : G →* MulAut A) (f h : Cocycles φ) :
    CocycleRelated φ f h ↔ SectionRelated φ (eqv φ f) (eqv φ h) := by
  unfold CocycleRelated SectionRelated
  apply exists_congr
  intro a
  apply forall_congr'
  intro g
  rw [SemidirectProduct.ext_iff]
  have e1 : ∀ c : Cocycles φ, eqv φ c = toSec φ c := fun _ => rfl
  simp [e1, toSec_apply]

end H250188

theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  refine ⟨Quot.congr (H250188.eqv φ) (H250188.rel_iff φ), ?_, ?_⟩
  · simp only [Quot.congr_mk]
    congr 1
  · intro f s hs
    simp only [Quot.congr_mk]
    congr 1
    apply Subtype.ext
    ext g
    · exact (hs g).symm
    · exact (s.2.1 g).symm
