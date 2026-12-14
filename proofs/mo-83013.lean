import OMAStatements.S_mo_83013
import Mathlib
open OMA.S_mo_83013 Set

theorem OMA.solution : type_of% @OMA.S_mo_83013.main := by
  refine ⟨fun b => ⟨(b,0), Subtype.ext (by simp [π,g])⟩, ?_, ?_, ?_⟩
  · unfold g
    fun_prop
  · intro p y
    refine ⟨(y,0), ?_⟩
    unfold g
    rw [fderiv_fun_add (by fun_prop) (by fun_prop), fderiv_fun_pow 2 (by fun_prop)]
    simp [fderiv_fst, fderiv_snd]
  · intro h
    let b : B := ⟨0, by exact le_refl (0 : ℝ)⟩
    obtain ⟨U,ho,hu,he⟩ := h b
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho b hu
    let c : B := ⟨r/2, by change 0 ≤ r/2; linarith⟩
    have hc : c ∈ U := by
      apply hball
      change |r/2 - 0| < r
      rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    have uniq (p : Fib b) : p.val = (b,0) := by
      have hp := congrArg Subtype.val p.property
      change p.val.1.val + p.val.2 ^ 2 = 0 at hp
      have hn : 0 ≤ p.val.1.val := p.val.1.property
      apply Prod.ext
      · apply Subtype.ext
        change p.val.1.val = 0
        nlinarith [sq_nonneg p.val.2]
      · change p.val.2 = 0
        nlinarith [sq_nonneg p.val.2]
    let e := (he c hc).some
    let x : Fib c := ⟨(c,0), Subtype.ext (by simp [π,g])⟩
    let y : Fib c := ⟨(b,Real.sqrt (r/2)), Subtype.ext (by change 0 + (Real.sqrt (r/2))^2 = r/2; rw [zero_add, Real.sq_sqrt (by linarith)])⟩
    have hxy : x = y := e.injective (Subtype.ext ((uniq _).trans (uniq _).symm))
    have := congrArg (fun z : Fib c => z.val.1.val) hxy
    change r/2 = 0 at this
    linarith
