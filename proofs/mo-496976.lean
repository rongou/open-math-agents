import OMAStatements.S_mo_496976
import Mathlib
open OMA.S_mo_496976

private theorem t {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {x : R} {i : A} (j : A) (h : algebraMap R A x * i = 1) (v : IsUnit x) : pole R i ≤ pole R j := by
  obtain ⟨u,rfl⟩ := v
  apply Algebra.adjoin_le
  rw [Set.singleton_subset_iff]
  have e : i = algebraMap R A (↑u⁻¹ : R) := calc
    i = algebraMap R A (↑u⁻¹ * ↑u : R) * i := by simp
    _ = algebraMap R A (↑u⁻¹ : R) := by rw [map_mul, mul_assoc,h,mul_one]
  rw [e]; exact (pole R j).algebraMap_mem _

theorem OMA.solution : type_of% @OMA.S_mo_496976.main := by
  constructor
  · intro R A _ _ _ x y i j p q g
    have k (f : A) : mixed (R := R) i j f = 0 ↔ ∃ u ∈ pole R i, ∃ v ∈ pole R j, u + v = f := by
      simp only [mixed, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
      rfl
    refine ⟨k, ?_⟩
    intro h f
    apply (k f).mpr
    rcases h with h|h
    · rw [sup_eq_right.mpr (t j p h)] at g
      exact ⟨0,zero_mem _,f,by rw [g]; trivial,zero_add _⟩
    · rw [sup_eq_left.mpr (t i q h)] at g
      exact ⟨f,by rw [g]; trivial,0,zero_mem _,add_zero _⟩
  constructor
  · intro h
    change Submodule.Quotient.mk _ = 0 at h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at h
    obtain ⟨u,d,v,w,c⟩ := h
    have e := congrArg (fun f : L => f (-1,-1)) c
    have a := d (-1,-1) (by decide)
    have b := w (-1,-1) (by decide)
    simp [a,b] at e
  · apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply Submodule.add_mem_sup <;> intro i hi <;> apply Finsupp.single_eq_of_ne <;> rintro rfl <;> exact hi (by decide)
