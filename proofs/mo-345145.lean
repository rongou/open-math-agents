import OMAStatements.S_mo_345145
import Mathlib
open OMA.S_mo_345145 MvPolynomial

private theorem evalGeneric {n : ℕ} (x : Vars n → ℂ) :
    aeval x (generic n).det = Matrix.det (fun i j => x (some (i,j))) := by
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [generic]

private theorem genericAt {n : ℕ} (x : Vars n → ℂ) (g : Matrix (Fin n) (Fin n) ℂ)
    (hg : ∀ i j, x (some (i,j)) = g i j) :
    aeval x (generic n).det = g.det := by
  rw [evalGeneric]
  congr 1
  funext i j
  exact hg i j

theorem OMA.solution : type_of% @OMA.S_mo_345145.main := by
  classical
  intro n d hn hd A B
  let I := Ideal.span (equations A B)
  have h : sameOrbit A B ↔ (zeroLocus ℂ I).Nonempty := by
    change _ ↔ (zeroLocus ℂ (Ideal.span (equations A B))).Nonempty
    rw [zeroLocus_span]
    constructor
    · rintro ⟨g,hg,he⟩
      let x : Vars n → ℂ := fun v => match v with | none => g.det⁻¹ | some (i,j) => g i j
      have heval : aeval x (generic n).det = g.det := by
        apply genericAt x g
        intro i j
        rfl
      refine ⟨x, ?_⟩
      intro p hp
      rcases hp with hp | ⟨i,rfl⟩
      · subst p
        simp only [map_sub, map_mul, aeval_X, map_one]
        rw [heval]
        simp [x, hg]
      · have hi := congrFun he i
        simpa [generic, x, sub_eq_zero, act] using hi
    · rintro ⟨x,hx⟩
      let g : Matrix (Fin n) (Fin n) ℂ := fun i j => x (some (i,j))
      have heval : aeval x (generic n).det = g.det := by
        apply genericAt x g
        intro i j
        rfl
      have h0 := hx _ (Set.mem_insert _ _)
      simp only [map_sub, map_mul, aeval_X, map_one] at h0
      rw [heval] at h0
      refine ⟨g, ?_, ?_⟩
      · intro hz
        simp [hz] at h0
      · funext i
        have hi := hx _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))
        simpa [act, generic, g, sub_eq_zero] using hi
  rw [h]
  constructor
  · rintro ⟨x,hx⟩ hone
    have he := (mem_zeroLocus_iff.mp hx) 1 hone
    simp at he
  · intro hnot
    by_contra hem
    have he := Set.not_nonempty_iff_eq_empty.mp hem
    have hr := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
    rw [he, vanishingIdeal_empty] at hr
    exact hnot (by change (1 : Poly n) ∈ I; rw [Ideal.radical_eq_top.mp hr.symm]; trivial)
