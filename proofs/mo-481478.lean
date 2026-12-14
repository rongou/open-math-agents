import OMAStatements.S_mo_481478
import Mathlib

open OMA.S_mo_481478 Filter

theorem OMA.solution : type_of% @OMA.S_mo_481478.main := by
  let I : Ideal entire :=
    { carrier := {g | ∀ᶠ j in atTop, g.1 (2 ^ j) = 0}
      add_mem' := fun {a b} ha hb => (ha.and hb).mono fun j h => by simp [h.1, h.2]
      zero_mem' := Eventually.of_forall fun _ => rfl
      smul_mem' := fun c _ hx => hx.mono fun _ h => mul_eq_zero_of_right (c.1 _) h }
  refine ⟨I, fun ⟨S, u⟩ => ?_⟩
  have a : ∀ᶠ j in atTop, ∀ g ∈ S, g.1 (2 ^ j) = 0 :=
    (eventually_all_finset S).mpr fun g hg => show g ∈ I by
      rw [← u]; exact Submodule.subset_span hg
  obtain ⟨K, e⟩ := a.exists
  have c : I ≤ RingHom.ker ((Pi.evalRingHom (fun _ => ℂ) (2 ^ K)).comp entire.subtype) := by
    rw [← u, Submodule.span_le]
    exact fun g hg => e g hg
  let f : entire := ⟨fun z => Complex.sin (Real.pi * z / 2 ^ (K + 1)), by
    show Differentiable ℂ fun z : ℂ => Complex.sin (Real.pi * z / 2 ^ (K + 1))
    fun_prop⟩
  have v : f ∈ I := eventually_atTop.mpr ⟨K + 1, fun j hj => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    change Complex.sin (Real.pi * 2 ^ (K + 1 + d) / 2 ^ (K + 1)) = 0
    have k : (2 : ℂ) ^ (K + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [show (Real.pi : ℂ) * 2 ^ (K + 1 + d) / 2 ^ (K + 1) = ((2 ^ d : ℕ) : ℂ) * Real.pi by
      rw [pow_add]; push_cast; field_simp]
    exact Complex.sin_nat_mul_pi _⟩
  have j : f.1 (2 ^ K) = 0 := c v
  have i : f.1 (2 ^ K) = 1 := by
    change Complex.sin (Real.pi * 2 ^ K / 2 ^ (K + 1)) = 1
    have k : (2 : ℂ) ^ K ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [show (Real.pi : ℂ) * 2 ^ K / 2 ^ (K + 1) = Real.pi / 2 by rw [pow_succ]; field_simp]
    exact Complex.sin_pi_div_two
  exact one_ne_zero (i.symm.trans j)

