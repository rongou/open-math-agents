import OMAStatements.S_mo_143542
import Mathlib

-- Problem: mo-143542
-- Upstream: https://mathoverflow.net/questions/143542
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_143542

open OMA.S_mo_143542
open Finset
open scoped BigOperators

theorem go_sum (f g : Nat → Rat) (n k : Nat) (a : Rat) :
    cauchyMul.go f g n k a =
      a + ∑ i ∈ range (k + 1), f i * g (n - i) := by
  induction k generalizing a with
  | zero => simp [cauchyMul.go]
  | succ k ih =>
    rw [cauchyMul.go, ih, sum_range_succ (fun i => f i * g (n - i)) (k + 1)]
    ring

theorem coeff_mul_eq (f g : Nat → Rat) (n : Nat) :
    PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) = cauchyMul f g n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [cauchyMul, go_sum, PowerSeries.coeff_mk]

theorem mk_mul (f g : Nat → Rat) :
    PowerSeries.mk (cauchyMul f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_mul_eq]

theorem mk_deriv (f : Nat → Rat) :
    PowerSeries.mk (seriesDeriv f) = PowerSeries.derivative Rat (PowerSeries.mk f) := by
  ext n
  simp [seriesDeriv, PowerSeries.coeff_derivative, mul_comm]

theorem mk_sub (f g : Nat → Rat) :
    PowerSeries.mk (seriesSub f g) = PowerSeries.mk f - PowerSeries.mk g := by
  ext n
  simp [seriesSub]

theorem mk_const (c : Rat) :
    PowerSeries.mk (qPolyConst c).coeff = PowerSeries.C c := by
  ext n
  cases n <;> simp [qPolyConst, PowerSeries.coeff_C]

theorem mul_const (c : Rat) (u : Nat → Rat) (n : Nat) :
    cauchyMul (qPolyConst c).coeff u n = c * u n := by
  rw [← coeff_mul_eq, mk_const, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

def constMod (c : Rat) : Rank1DMod := ⟨qPolyConst c⟩

theorem nabla_const (c : Rat) (u : Nat → Rat) (n : Nat) :
    dmodNabla (constMod c) u n = ((n + 1 : Nat) : Rat) * u (n + 1) - c * u n := by
  unfold dmodNabla seriesSub seriesDeriv
  rw [show (constMod c).conn = qPolyConst c from rfl, mul_const]

theorem nat_succ_ne (n : Nat) : ((n + 1 : Nat) : Rat) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

theorem integral_exists (q : QPoly) :
    ∃ p : QPoly, ∀ n : Nat, (polyDeriv p).coeff n = q.coeff n := by
  refine ⟨⟨fun n => match n with | 0 => 0 | k + 1 => q.coeff k / ((k + 1 : Nat) : Rat),
    q.bound + 1, ?_⟩, ?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ k =>
      change q.coeff k / ((k + 1 : Nat) : Rat) = 0
      rw [q.vanish k (by omega), zero_div]
  · intro n
    change ((n + 1 : Nat) : Rat) * (q.coeff n / ((n + 1 : Nat) : Rat)) = q.coeff n
    field_simp [nat_succ_ne n]

theorem end_const (g : QPoly) :
    IsAlgebraicEnd g ↔ ∃ c : Rat, ∀ n : Nat, g.coeff n = (qPolyConst c).coeff n := by
  constructor
  · intro hg
    refine ⟨g.coeff 0, ?_⟩
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have h := hg n
      change ((n + 1 : Nat) : Rat) * g.coeff (n + 1) = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (nat_succ_ne n)
  · rintro ⟨c, hc⟩ n
    change ((n + 1 : Nat) : Rat) * g.coeff (n + 1) = 0
    rw [hc (n + 1)]
    exact mul_zero _

def recur (c : Rat) (v : Nat → Rat) (a : Rat) : Nat → Rat
  | 0 => a
  | n + 1 => (v n + c * recur c v a n) / ((n + 1 : Nat) : Rat)

theorem recur_sol (c : Rat) (v : Nat → Rat) (a : Rat) (n : Nat) :
    dmodNabla (constMod c) (recur c v a) n = v n := by
  rw [nabla_const, recur]
  field_simp [nat_succ_ne n]
  ring

theorem horiz_recur (c : Rat) : IsHorizontal (constMod c) (recur c (fun _ => 0) 1) :=
  recur_sol c (fun _ => 0) 1

theorem horiz_scaled (c : Rat) (u : Nat → Rat) (hu : IsHorizontal (constMod c) u) :
    ∀ n, u n = u 0 * recur c (fun _ => 0) 1 n := by
  intro n
  induction n with
  | zero => simp [recur]
  | succ n ih =>
    have h := hu n
    rw [nabla_const, ih] at h
    rw [recur]
    rw [← mul_div_assoc]
    apply (eq_div_iff (nat_succ_ne n)).2
    have h' := sub_eq_zero.mp h
    rw [mul_comm (u (n + 1)), h']
    ring

end OMA.Aux_mo_143542

namespace OMA.Aux_mo_143542
open OMA.S_mo_143542

theorem has_iso (c : Rat) : HasIsoDeRhamEnd (constMod c) := by
  refine ⟨integral_exists, ?_, ?_, ?_⟩
  · intro v
    exact ⟨recur c v 0, recur_sol c v 0⟩
  · refine ⟨recur c (fun _ => 0) 1, horiz_recur c, ⟨0, by simp [recur]⟩, ?_⟩
    intro u hu
    exact ⟨u 0, horiz_scaled c u hu⟩
  · intro a
    refine ⟨qPolyConst a, (end_const _).2 ⟨a, fun _ => rfl⟩, ?_, ?_⟩
    · intro u _ n
      exact mul_const a u n
    · intro g hg hact
      obtain ⟨b, hb⟩ := (end_const g).1 hg
      have heq : g.coeff = (qPolyConst b).coeff := funext hb
      have h := hact _ (horiz_recur c) 0
      rw [heq, mul_const] at h
      change b * 1 = a * 1 at h
      have hba : b = a := by simpa using h
      intro n
      rw [hb, hba]

theorem theta_const (c : Rat) (f : QLaur) (k : Int) :
    (dmodThetaInfty (constMod c) f).coeff k = (k : Rat) * f.coeff k + c * f.coeff (k + 1) := by
  simp [dmodThetaInfty, constMod, qPolyConst, laurAdd, laurLogDeriv, laurMulPolyInv,
    laurMulPolyInv.go, laurSmul, laurShiftNeg]

theorem not_regular : ¬ IsRegularAtInfty (constMod 1) := by
  rintro ⟨f, B, ⟨k, hk⟩, h⟩
  have hprop : ∀ n : Nat, ∀ (m : Nat) (j : Int), j < B + (n : Int) →
      (iterateTheta (constMod 1) m f).coeff j = 0 := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro m j hj
      have h1 := ih (m + 1) (j - 1) (by omega)
      have h2 := ih m (j - 1) (by omega)
      rw [iterateTheta, theta_const, h2, mul_zero, zero_add, one_mul,
        show j - 1 + 1 = j by omega] at h1
      exact h1
  exact hk (hprop ((k - B + 1).toNat) 0 k (by omega))

theorem regular_zero : IsRegularAtInfty (constMod 0) := by
  let f : QLaur := ⟨fun k => if k = 0 then 1 else 0, 0, by
    intro k hk
    simp [show k ≠ 0 by omega]⟩
  refine ⟨f, 0, ⟨0, by simp [f]⟩, ?_⟩
  intro m
  induction m with
  | zero =>
    intro k hk
    exact f.vanishBelow k hk
  | succ m ih =>
    intro k hk
    rw [iterateTheta, theta_const, ih k hk]
    ring

theorem mk_nabla (M : Rank1DMod) (f : Nat → Rat) :
    PowerSeries.mk (dmodNabla M f) =
      PowerSeries.derivative Rat (PowerSeries.mk f) -
        PowerSeries.mk M.conn.coeff * PowerSeries.mk f := by
  rw [dmodNabla, mk_sub, mk_deriv, mk_mul]

theorem commutator (M : Rank1DMod) (g f : QPoly) (n : Nat) :
    seriesSub (dmodNabla M (qPolyMul g f).coeff) (cauchyMul g.coeff (dmodNabla M f.coeff)) n =
      (qPolyMul (polyDeriv g) f).coeff n := by
  have heq : PowerSeries.mk (seriesSub (dmodNabla M (qPolyMul g f).coeff)
      (cauchyMul g.coeff (dmodNabla M f.coeff))) =
      PowerSeries.mk (qPolyMul (polyDeriv g) f).coeff := by
    change PowerSeries.mk (seriesSub (dmodNabla M (cauchyMul g.coeff f.coeff))
      (cauchyMul g.coeff (dmodNabla M f.coeff))) =
      PowerSeries.mk (cauchyMul (seriesDeriv g.coeff) f.coeff)
    rw [mk_sub, mk_nabla, mk_mul, mk_mul, mk_nabla, mk_mul, mk_deriv]
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) heq

end OMA.Aux_mo_143542

theorem OMA.solution : type_of% @OMA.S_mo_143542.main := by
  open OMA.Aux_mo_143542 in
  exact ⟨⟨constMod 1, has_iso 1, not_regular⟩, ⟨constMod 0, has_iso 0, regular_zero⟩,
    commutator, end_const, integral_exists⟩
