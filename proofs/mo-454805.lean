import OMAStatements.S_mo_454805
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Units.Equiv

open OMA.S_mo_454805
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_454805.main := by
  intro G V _ _ _ _ ρ
  unfold averagedForm
  refine ⟨?_, ?_, ?_⟩
  · intro h u v
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
    intro g
    change inner ℂ (ρ g (ρ h u)) (ρ g (ρ h v)) =
      inner ℂ (ρ (g * h) u) (ρ (g * h) v)
    rw [map_mul]
    rfl
  · intro u v
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro g _
    exact inner_conj_symm (ρ g v) (ρ g u)
  · intro u
    rw [Complex.re_sum, Complex.im_sum]
    have nonneg : ∀ g : G, 0 ≤ (inner ℂ (ρ g u) (ρ g u)).re :=
      fun g => inner_self_nonneg (𝕜 := ℂ) (x := ρ g u)
    refine ⟨Finset.sum_nonneg (fun g _ => nonneg g), ?_, ?_⟩
    · calc
        _ = ∑ _g : G, (0 : ℝ) :=
          Finset.sum_congr rfl (fun g _ => inner_self_im (𝕜 := ℂ) (ρ g u))
        _ = 0 := Finset.sum_const_zero
    · constructor
      · intro h
        have bound : (inner ℂ (ρ 1 u) (ρ 1 u)).re ≤
            ∑ g : G, (inner ℂ (ρ g u) (ρ g u)).re :=
          Finset.single_le_sum (fun g _ => nonneg g) (Finset.mem_univ (1 : G))
        rw [h, map_one, Module.End.one_apply] at bound
        exact (re_inner_self_nonpos (𝕜 := ℂ)).mp bound
      · rintro rfl
        simp
