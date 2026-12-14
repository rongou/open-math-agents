import OMAStatements.S_mo_446097
import Mathlib

open OMA.S_mo_446097

private def rel {r s : ℕ} (b : Fin s → Fin r → Bool) : Fin r ⊕ Fin s → Fin r → Prop :=
  Sum.elim (fun a j => a = j) (fun i j => b i j = true)

private def probe {r s : ℕ} (i : Fin s) (j : Fin r) : Set (Fin r ⊕ Fin s) :=
  {x | Sum.elim (fun a => a ≠ j) (fun t => t = i) x}

private theorem recover {r s : ℕ} (b : Fin s → Fin r → Bool) (i : Fin s) (j : Fin r) :
    probe i j ∈ system (rel b) ↔ b i j = true := by
  constructor
  · rintro ⟨f, hinj, h⟩
    have he : f (.inr i) = j := by
      by_contra hn
      let a := f (.inr i)
      have ha : Sum.inl a ∈ probe i j := hn
      have hb : Sum.inr i ∈ probe i j := rfl
      have hh : a = f (.inl a) := h _ ha
      have := hinj ha hb hh.symm
      cases this
    have hh : b i (f (.inr i)) = true := by
      simpa [rel] using h (Sum.inr i) rfl
    rwa [he] at hh
  · intro h
    refine ⟨Sum.elim id (fun _ => j), ?_, ?_⟩
    · intro x hx y hy he
      cases x <;> cases y <;> simp_all [probe]
    · intro x hx
      cases x <;> simp_all [probe, rel]

theorem OMA.solution : type_of% @OMA.S_mo_446097.main := by
  classical
  intro r s hr _
  let F (b : Fin s → Fin r → Bool) : {S : Set (Set (Fin r ⊕ Fin s)) // Transversal S} :=
    ⟨system (rel b), r, hr, rel b, rfl⟩
  have hi : Function.Injective F := by
    intro a b hab
    have he : system (rel a) = system (rel b) := congrArg Subtype.val hab
    funext i j
    have hh := (recover a i j).symm.trans ((Set.ext_iff.mp he (probe i j)).trans (recover b i j))
    cases ha : a i j <;> cases hb : b i j <;> simp_all
  simpa [Nat.card_eq_fintype_card, Nat.pow_mul] using Nat.card_le_card_of_injective F hi
