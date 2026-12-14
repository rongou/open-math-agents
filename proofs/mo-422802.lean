import OMAStatements.S_mo_422802

open OMA.S_mo_422802

namespace OMA.P_mo_422802

private lemma partialD_partialD_eq {d : ℕ} {χ : (Fin d → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (μ ν : Fin d) (x : Fin d → ℝ) :
    partialD μ (partialD ν χ) x = fderiv ℝ (fderiv ℝ χ) x (Pi.single μ 1) (Pi.single ν 1) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  let eν : Fin d → ℝ := Pi.single ν 1
  have hcomp : HasFDerivAt (fun y => fderiv ℝ χ y eν)
      ((ContinuousLinearMap.apply ℝ ℝ eν).comp (fderiv ℝ (fderiv ℝ χ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ eν).hasFDerivAt.comp x hdiff.hasFDerivAt
  change fderiv ℝ (fun y => fderiv ℝ χ y eν) x (Pi.single μ 1) = _
  rw [hcomp.fderiv]
  rfl

private lemma partialD_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin d) :
    partialD μ (fun y => f y + g y) x = partialD μ f x + partialD μ g x := by
  simp only [partialD]
  rw [fderiv_fun_add hf hg]
  rfl

end OMA.P_mo_422802

open OMA.S_mo_422802 OMA.P_mo_422802 in
theorem OMA.solution : type_of% @OMA.S_mo_422802.main := by
  intro d A χ hA hχ μ ν x
  refine ⟨?_, ?_⟩
  · have hAν : DifferentiableAt ℝ (A ν) x := (hA ν).differentiable one_ne_zero x
    have hAμ : DifferentiableAt ℝ (A μ) x := (hA μ).differentiable one_ne_zero x
    have hdχ : DifferentiableAt ℝ (fderiv ℝ χ) x :=
      (hχ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    let eν : Fin d → ℝ := Pi.single ν 1
    let eμ : Fin d → ℝ := Pi.single μ 1
    have hχν : DifferentiableAt ℝ (partialD ν χ) x :=
      ((ContinuousLinearMap.apply ℝ ℝ eν).hasFDerivAt.comp x
        hdχ.hasFDerivAt).differentiableAt
    have hχμ : DifferentiableAt ℝ (partialD μ χ) x :=
      ((ContinuousLinearMap.apply ℝ ℝ eμ).hasFDerivAt.comp x
        hdχ.hasFDerivAt).differentiableAt
    have hsymm : fderiv ℝ (fderiv ℝ χ) x eμ eν = fderiv ℝ (fderiv ℝ χ) x eν eμ :=
      (hχ.contDiffAt.isSymmSndFDerivAt (by simp)) eμ eν
    have hgt : ∀ α : Fin d, gaugeTransform A χ α = fun y => A α y + partialD α χ y := fun _ => rfl
    simp only [fieldStrength, hgt]
    rw [partialD_add hAν hχν μ, partialD_add hAμ hχμ ν,
      partialD_partialD_eq hχ μ ν x, partialD_partialD_eq hχ ν μ x]
    change partialD μ (A ν) x + fderiv ℝ (fderiv ℝ χ) x eμ eν -
      (partialD ν (A μ) x + fderiv ℝ (fderiv ℝ χ) x eν eμ) =
      partialD μ (A ν) x - partialD ν (A μ) x
    rw [hsymm]
    ring
  · simp only [fieldStrength]
    ring
