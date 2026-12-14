import OMAStatements.S_mo_177983
import Mathlib
open OMA.S_mo_177983 MvPolynomial
private theorem dens {K : Type} [Field K] [CharZero K] (h : K → K → K × K) (H : ∀ x y, x ≠ 0 → y ≠ 0 → ∃ a b, h a b = (x,y)) : dominant h := by
  intro p hp
  apply funext_set (fun _ => ({0}ᶜ : Set K)) (fun _ => (Set.finite_singleton _).infinite_compl)
  intro z hz
  obtain ⟨a,b,hab⟩ := H (z true) (z false) (hz true trivial) (hz false trivial)
  have he := hp a b
  rw [hab] at he
  have hh : (fun i : Bool => if i then z true else z false) = z := by funext i; cases i <;> rfl
  simpa [ev,hh] using he

theorem OMA.solution : type_of% @OMA.S_mo_177983.main := by
  intro K _ _ _
  refine ⟨dens f ?_, dens g ?_, by simp [f,g], ?_, ?_⟩
  · intro x y hx hy
    exact ⟨x,y/x, by simp [f, mul_div_cancel₀, hx]⟩
  · intro x y hx hy
    exact ⟨x/y,y, by simp [g,hy]⟩
  · intro s t
    exact ⟨s,0,0,t, by simp [f,g]⟩
  · dsimp only [f,g]
    intro P prime h1 h2 h0
    let R := MvPolynomial (Fin 4) K
    let a : R := X 0
    let b : R := X 1
    let c : R := X 2
    let d : R := X 3
    have hm : a*(1-b*c) ∈ P := by
      rw [show a*(1-b*c) = (a-c*d) - c*(a*b-d) by ring]
      exact P.sub_mem h1 (P.mul_mem_left _ h2)
    have hn : 1-b*c ∉ P := by
      intro h
      have hh := h0 h
      change eval (fun _ => (0:K)) (1-b*c) = 0 at hh
      simp [b,c] at hh
    have ha := (prime.mem_or_mem hm).resolve_right hn
    exact ⟨ha,P.mul_mem_right _ ha⟩
