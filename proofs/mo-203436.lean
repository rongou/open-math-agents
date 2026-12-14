import OMAStatements.S_mo_203436
import Mathlib

-- Problem: mo-203436
-- Upstream: https://mathoverflow.net/questions/203436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_203436

open OMA.S_mo_203436

theorem finSum_eq_sum {R : Type*} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
    finSum g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Finset.sum_range_succ, ih]

theorem fpsMul_coeff {R : Type*} [CommRing R] (p q : PowerSeries R) :
    fpsMul (fun n => PowerSeries.coeff n p) (fun n => PowerSeries.coeff n q) =
      fun n => PowerSeries.coeff n (p * q) := by
  funext n
  rw [fpsMul, finSum_eq_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem fpsOne_coeff {R : Type*} [CommRing R] :
    (fun n => PowerSeries.coeff n (1 : PowerSeries R)) = fpsOne := by
  funext n
  cases n <;> simp [fpsOne]

theorem part1 : Part1 := by
  intro R _ u hu
  let p : PowerSeries R := PowerSeries.mk u
  let q : PowerSeries R := PowerSeries.invOfUnit p 1
  have hp : (fun n => PowerSeries.coeff n p) = u := by
    funext n
    exact PowerSeries.coeff_mk n u
  have hpc : PowerSeries.constantCoeff p = (1 : Rˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (congrFun hp 0).trans hu
  have hpq : p * q = 1 := PowerSeries.mul_invOfUnit p 1 hpc
  have hqp : q * p = 1 := PowerSeries.invOfUnit_mul p 1 hpc
  refine ⟨fun n => PowerSeries.coeff n q, ?_, ?_, ?_, ?_⟩
  · change PowerSeries.coeff 0 q = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [q]
  · rw [← hp, fpsMul_coeff, hpq, fpsOne_coeff]
  · rw [← hp, fpsMul_coeff, hqp, fpsOne_coeff]
  · intro w hw
    let r : PowerSeries R := PowerSeries.mk w
    have hr : (fun n => PowerSeries.coeff n r) = w := by
      funext n
      exact PowerSeries.coeff_mk n w
    rw [← hp, ← hr, fpsMul_coeff, ← fpsOne_coeff] at hw
    have hpr : p * r = 1 := PowerSeries.ext (congrFun hw)
    have hrq : r = q := by
      calc
        r = (q * p) * r := by rw [hqp, one_mul]
        _ = q * (p * r) := mul_assoc _ _ _
        _ = q := by rw [hpr, mul_one]
    rw [← hr, hrq]

theorem part2 : Part2 := by
  intro AX AY _ _ D TdX tdf TdY hTd
  have heq (a : AX) (b : AY) :
      GRR1 D TdX TdY a b ↔ b * TdY = D.push (a * tdf) * TdY := by
    unfold GRR1
    rw [← hTd, ← mul_assoc, D.proj_formula]
  have forward (a : AX) (b : AY) : GRR2 D tdf a b → GRR1 D TdX TdY a b := by
    intro h
    exact (heq a b).mpr (congrArg (fun x => x * TdY) h)
  refine ⟨forward, ?_, ?_⟩
  · rintro ⟨i, hi⟩ a b
    refine ⟨?_, forward a b⟩
    intro h
    have h' := congrArg (fun x => x * i) ((heq a b).mp h)
    simpa only [GRR2, mul_assoc, hi, mul_one] using h'
  · constructor
    · intro h z hz
      let c := D.push ((0 : AX) * tdf)
      have h' : GRR1 D TdX TdY 0 (z + c) :=
        (heq 0 (z + c)).mpr (by rw [add_mul, hz, zero_add])
      have hc : z + c = c := h 0 (z + c) h'
      exact add_right_cancel (hc.trans (zero_add c).symm)
    · intro h a b hab
      have hz : (b - D.push (a * tdf)) * TdY = 0 := by
        rw [sub_mul, (heq a b).mp hab, sub_self]
      exact sub_eq_zero.mp (h _ hz)

theorem part3 : Part3 := by
  constructor
  · intro AX AY AZ _ _ _ D₁ D₂ tdf tdg a bY bZ h₁ h₂
    unfold GRR2 at h₁ h₂ ⊢
    change bZ = D₂.push (D₁.push (a * (tdf * D₁.pull tdg)))
    rw [← mul_assoc, D₁.proj_formula, ← h₁, ← h₂]
  · intro A _ a
    change a = a * 1
    exact (mul_one a).symm

theorem part4 : Part4 := by
  refine ⟨ℤ × ℤ, inferInstance, PushPullData.id (ℤ × ℤ), (1, 0), 1, 0, (0, 1),
    (1, 0), ?_, ?_, ?_, ?_⟩
  · intro h
    have hh := congrArg Prod.fst h
    norm_num at hh
  · change (1 : ℤ × ℤ) * (1, 0) = (1, 0)
    simp
  · change ((0, 1) : ℤ × ℤ) * (1, 0) = 0 * (1, 0)
    ext <;> norm_num
  · change ¬ ((0, 1) : ℤ × ℤ) = 0 * 1
    intro h
    have hh := congrArg Prod.snd h
    norm_num at hh

end OMA.Aux_mo_203436

theorem OMA.solution : type_of% @OMA.S_mo_203436.main := by
  exact ⟨OMA.Aux_mo_203436.part1, OMA.Aux_mo_203436.part2,
    OMA.Aux_mo_203436.part3, OMA.Aux_mo_203436.part4⟩
