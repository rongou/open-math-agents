import OMAStatements.S_mo_149409
import Mathlib
open OMA.S_mo_149409
private theorem pt (t y w : ℂ) : (![t*y,y,w,0] : V) ∈ line t := by simp [line]
private theorem cp (x w : ℂ) : (![x,0,w,0] : V) ∈ fixedLine := by simp [fixedLine]
theorem OMA.solution : type_of% @OMA.S_mo_149409.main := by
  constructor
  · intro t
    refine ⟨fun p hp => hp.1, ?_, by norm_num, ![0,1,-t,0,0,0,0,0,1,0], ?_, ?_⟩
    · simp [line, fixedLine]
    · intro x y w z hx hy hw hz
      simp at hx hy hw hz
      exact ⟨by linear_combination hy + 2*t*hx, hx, hz, hw⟩
    · rintro p (⟨hz,hx⟩|⟨hz,hy⟩)
      · simp [quad, hz, hx]; ring
      · simp [quad, hz, hy]
  · intro U hU
    have hi : U.Infinite := by simpa using hU.infinite_compl
    haveI : Infinite U := hi.to_subtype
    obtain ⟨s, t, hn'⟩ := exists_pair_ne U
    have hn : (t:ℂ) ≠ (s:ℂ) := fun h => hn' (Subtype.ext h.symm)
    constructor
    · intro l hl
      have A := hl s s.2 _ (pt s 1 0)
      have B := hl t t.2 _ (pt t 1 0)
      have C := hl t t.2 _ (pt t 0 1)
      simp [lin] at A B C
      have D : l 0 = 0 := mul_right_cancel₀ (sub_ne_zero.2 hn) (by linear_combination B-A)
      exact ⟨D, by simpa [D] using A, C⟩
    · rintro ⟨q,hq,h⟩
      have A := h s s.2 _ (Or.inr (cp 1 0))
      have G := h s s.2 _ (Or.inr (cp 0 1))
      have E := h s s.2 _ (Or.inr (cp 1 1))
      simp [quad] at A G
      simp [quad,A,G] at E
      have B := h s s.2 _ (Or.inl (pt s 1 0))
      have D := h t t.2 _ (Or.inl (pt t 1 0))
      simp [quad,A,G,E] at B D
      have H : q 1 = 0 := mul_right_cancel₀ (sub_ne_zero.2 hn) (by linear_combination D-B)
      have J : q 2 = 0 := by simpa [H] using B
      have F := h s s.2 _ (Or.inl (pt s 1 1))
      simp [quad,A,G,E,H,J] at F
      have M := hq (q 7) (-q 6) 0 0 (by simp [A,H,E]) (by simp [H,J,F]) (by simp [E,F,G]) (by ring)
      have N : q 6 = 0 := by simpa using M.2.1
      have Z := hq 1 0 0 0 (by simp [A]) (by simp [H]) (by simp [E]) (by simp [N])
      exact one_ne_zero Z.1
