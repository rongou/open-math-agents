import OMAStatements.S_mo_482185
import Mathlib
open MvPolynomial OMA.S_mo_482185

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482185.main) := by
  intro h
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  have k := h ℝ ℂ Complex.finrank_real_complex Complex.conjAe (fun e => absurd (congrArg (· Complex.I) e) (by norm_num [Complex.ext_iff])) Complex.I
    (fun ⟨r, hr⟩ => by simpa using congrArg Complex.im hr) 1 1 fun _ => X 0
  have m : X (.inl 0) ∈ weilRestriction (K := ℝ) Complex.I (Ideal.span (Set.range fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 1) ℂ))) :=
    Ideal.subset_span ⟨X 0, Ideal.subset_span ⟨0, rfl⟩, X (.inl 0), X (.inr 0), by simp [subst], .inl rfl⟩
  rw [k] at m
  have := (Ideal.span_le (I := RingHom.ker ((eval (Sum.elim (fun _ => (1 : ℂ)) fun _ => .I)).comp (map (algebraMap ℝ ℂ))))).2 ?_ m
  · simp at this
  rintro g ⟨i, hg⟩; simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply]; rw [hg]; simp [subst]
