import OMAStatements.S_mo_371845
import Mathlib
open MeasureTheory OMA.S_mo_371845

theorem dirac_memLp {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] (a : α) (f : α → E) (p : ENNReal) :
    MemLp f p (Measure.dirac a) := by
  have h : f =ᵐ[Measure.dirac a] fun _ => f a := ae_eq_dirac f
  exact (memLp_const (f a)).ae_eq h.symm

noncomputable def mk (x : Weights 1) : P2 1 :=
  ⟨Measure.dirac x, ⟨inferInstance, dirac_memLp _ _ _⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371845.main) := by
  intro H
  have hs : ∀ ρ : P2 1, response ρ ((0:ℝ), (0 : Weights 1)) = 1/2 := by
    intro ρ
    haveI := ρ.2.1
    simp [response, sigmoid]
    norm_num
  have key := @H 1 one_pos (Measure.dirac ((0:ℝ), (0 : Weights 1))) inferInstance
    (fun ρ => dirac_memLp _ _ _)
  have e : mk 0 = mk (EuclideanSpace.single 0 1) := by
    apply key
    rw [MemLp.toLp_eq_toLp_iff]
    refine (ae_eq_dirac _).trans (Filter.EventuallyEq.trans ?_ (ae_eq_dirac _).symm)
    rw [hs, hs]
  have e2 := congrArg (fun ρ : P2 1 => ρ.val {0}) e
  simp [mk] at e2
