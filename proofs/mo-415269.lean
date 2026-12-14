import OMAStatements.S_mo_415269
import Mathlib

-- Problem: mo-415269
-- Upstream: https://mathoverflow.net/questions/415269
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_415269

theorem OMA.solution : type_of% @OMA.S_mo_415269.main := by
  classical
  intro G inst H fin k fld χ hquad
  let Q := Quotient (rightCosetSetoid G H)
  let π : G → Q := Quotient.mk (rightCosetSetoid G H)
  let V := IndRep G H k χ
  have rel (x y : G) (h : π x = π y) : ∃ a : H, (a : G) * x = y :=
    Quotient.exact h
  have same (a : H) (x : G) : π ((a : G) * x) = π x :=
    Eq.symm (Quotient.sound (s := rightCosetSetoid G H) ⟨a, rfl⟩)
  let E : V →ₗ[k] (Q → k) :=
    { toFun := fun f q => f.val q.out
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective E := by
    intro f g h
    apply Subtype.ext
    funext x
    obtain ⟨a, ha⟩ := rel (π x).out x (Quotient.out_eq _)
    have he : f.val (π x).out = g.val (π x).out := congrFun h (π x)
    rw [← ha, f.property, g.property, he]
  let : FiniteDimensional k V := FiniteDimensional.of_injective E inj
  let B : V →ₗ[k] (V →ₗ[k] k) :=
    { toFun := fun f =>
        { toFun := fun g => ∑ q : Q, E f q * E g q
          map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro u
        change (∑ q : Q, E (f + g) q * E u q) =
          (∑ q : Q, E f q * E u q) + ∑ q : Q, E g q * E u q
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        apply LinearMap.ext
        intro u
        change (∑ q : Q, E (c • f) q * E u q) = c * ∑ q : Q, E f q * E u q
        simp [Finset.mul_sum, mul_assoc] }
  have bi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    apply inj
    rw [map_zero]
    funext q
    let u : V := ⟨fun x => if π x = q then f.val x else 0, by
      intro a x
      dsimp only
      rw [same, f.property]
      split <;> simp⟩
    have hu (r : Q) : E u r = if r = q then E f r else 0 := by
      change (if π r.out = q then E f r else 0) = _
      rw [show π r.out = r from Quotient.out_eq r]
    have hz : (∑ r : Q, E f r * E u r) = 0 := LinearMap.congr_fun hf u
    rw [Fintype.sum_eq_single q] at hz
    · rw [hu, if_pos rfl] at hz
      exact mul_self_eq_zero.mp hz
    · intro r hr
      rw [hu, if_neg hr, mul_zero]
  have bs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := k) (V := V)).symm).mp bi
  refine ⟨LinearEquiv.ofBijective B ⟨bi, bs⟩, ?_⟩
  intro g f u
  let T (a : G) (q : Q) := π (q.out * a)
  have step (a x : G) : T a (π x) = π (x * a) := by
    obtain ⟨b, hb⟩ := rel (π x).out x (Quotient.out_eq _)
    change π ((π x).out * a) = _
    conv => rhs; rw [← hb, mul_assoc, same]
  have cancel (a : G) (q : Q) : T a⁻¹ (T a q) = q := by
    change T a⁻¹ (π (q.out * a)) = q
    rw [step, mul_inv_cancel_right]
    exact Quotient.out_eq q
  let e : Q ≃ Q := ⟨T g, T g⁻¹, cancel g, by intro q; simpa using cancel g⁻¹ q⟩
  change (∑ q : Q, f.val (q.out * g) * u.val q.out) =
    ∑ q : Q, f.val q.out * u.val (q.out * g⁻¹)
  rw [← Equiv.sum_comp e (fun q => f.val q.out * u.val (q.out * g⁻¹))]
  apply Finset.sum_congr rfl
  intro q _
  obtain ⟨a, ha⟩ := rel (q.out * g) (e q).out (Quotient.out_eq (e q)).symm
  rw [← ha, f.property, mul_assoc (a : G), mul_inv_cancel_right, u.property,
    mul_mul_mul_comm (χ a), hquad, one_mul]
