import OMAStatements.S_mo_323014
import Mathlib

open OMA.S_mo_323014

abbrev G := Sn 2
abbrev s : G := Equiv.swap 0 1

theorem two_cases : ∀ g : G, g = 1 ∨ g = s := by decide

theorem fixes {X : Type} [MulAction G X] (x : X)
    (h : MulAction.stabilizer G x ≠ alternatingGroup (Fin 2)) : s • x = x := by
  by_contra hn
  apply h
  ext g
  rcases two_cases g with rfl | rfl
  · simp
  · rw [MulAction.mem_stabilizer_iff, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]
    simp [hn, s] at *

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323014.main) := by
  intro h
  let ρ := permRep G G
  have hs : SplitRegular G (G → ℤ) ρ := by
    refine ⟨1, LinearMap.pi (fun _ => LinearMap.id), LinearMap.proj 0, ?_, ?_, ?_⟩ <;> intros <;> rfl
  obtain ⟨E,F,_,_,_,_,hE,hF,L,hL⟩ := h 2 (G → ℤ) ρ hs
  let v : G → ℤ := fun g => if g = 1 then 1 else 0
  have invs : s⁻¹ = s := by decide
  have hf (w : F → ℤ) : permRep G F s w = w := by
    funext x
    change w (s⁻¹ • x) = w x
    rw [invs, fixes x (hF x)]
  have eqn := hL s v 0
  rw [hf, map_zero] at eqn
  have hh := congrArg (fun p => p.1 1) (L.injective eqn)
  change v (s⁻¹ * 1) = v 1 at hh
  have ne : s ≠ 1 := by decide
  simp [invs, v, ne] at hh
