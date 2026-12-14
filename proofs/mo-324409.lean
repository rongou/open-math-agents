import OMAStatements.S_mo_324409
import Mathlib
-- Credit: @pankajarm

namespace OMA.X324409

open Equiv Equiv.Perm MulAction

theorem nc6 : ∃ g h : alternatingGroup (Fin 6), g * h ≠ h * g :=
  ⟨⟨c[0, 1, 2], by rw [mem_alternatingGroup]; decide⟩, ⟨c[0, 1, 3], by rw [mem_alternatingGroup]; decide⟩, by decide⟩

theorem nc5 : ∃ g h : alternatingGroup (Fin 5), g * h ≠ h * g :=
  ⟨⟨c[0, 1, 2], by rw [mem_alternatingGroup]; decide⟩, ⟨c[0, 1, 3], by rw [mem_alternatingGroup]; decide⟩, by decide⟩

abbrev F : Fin 5 ≃ { x : Fin 6 // x ≠ 0 } := finSuccAboveEquiv 0


def phi : alternatingGroup (Fin 5) →* stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) where
  toFun σ := ⟨⟨extendDomainHom F σ.1, by
      rw [mem_alternatingGroup, extendDomainHom_apply, sign_extendDomain]
      exact σ.2⟩, by
      rw [mem_stabilizer_iff]
      show extendDomain σ.1 F 0 = 0
      exact extendDomain_apply_not_subtype _ _ (by simp)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

theorem phi_inj : Function.Injective phi := by
  intro a b h
  have : extendDomainHom F a.1 = extendDomainHom F b.1 := by
    have := congrArg (fun x : stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) =>
      ((x : alternatingGroup (Fin 6)) : Perm (Fin 6))) h
    exact this
  exact Subtype.ext (extendDomainHom_injective F this)

theorem card_stab : Nat.card (stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6)) = 60 := by
  have ht := alternatingGroup.isPretransitive_of_three_le_card (Fin 6) (by simp)
  have h1 := index_stabilizer_of_transitive (alternatingGroup (Fin 6)) (0 : Fin 6)
  have h2 := (stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6)).card_mul_index
  rw [h1, nat_card_alternatingGroup] at h2
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  have : (Nat.factorial 6) / 2 = 360 := by decide
  rw [this] at h2
  rw [Nat.card_eq_fintype_card]
  omega

theorem card5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup]; simp [Nat.factorial]

theorem iso : Nonempty (stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) ≃* alternatingGroup (Fin 5)) := by
  have hb : Function.Bijective phi :=
    phi_inj.bijective_of_nat_card_le (by rw [card_stab, card5])
  exact ⟨(MulEquiv.ofBijective phi hb).symm⟩

theorem solve : type_of% @OMA.S_mo_324409.main :=
  ⟨alternatingGroup.isSimpleGroup (by simp), nc6, alternatingGroup.isSimpleGroup (by simp), nc5, iso⟩

end OMA.X324409

theorem OMA.solution : type_of% @OMA.S_mo_324409.main := OMA.X324409.solve
