import OMAStatements.S_mo_400980
import Mathlib

open OMA.S_mo_400980

namespace OMA.P_mo_400980

lemma gauge_iff {G K : Type} [Group G] [Field K] (w : G → G → G → Kˣ) :
    GaugeStrict w ↔ IsThreeCoboundary w := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun a c d => ?_⟩
    apply eq_mul_inv_of_mul_eq
    simpa only [← mul_assoc] using hb a c d
  · rintro ⟨b, hb⟩
    refine ⟨b, fun a c d => ?_⟩
    rw [mul_assoc]
    exact (eq_mul_inv_iff_mul_eq.mp (hb a c d))

end OMA.P_mo_400980

open OMA.P_mo_400980

theorem OMA.solution : type_of% @OMA.S_mo_400980.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ d h
    by_contra hn
    have hd : 0 < d := by omega
    have hd2 : d / 2 ≠ 0 := by omega
    let i : Fin (2 * d) := ⟨0, by omega⟩
    let j : Fin (2 * d) := ⟨d, by omega⟩
    have hh := h (fun _ _ => (1 : K)) i j
    simp [kronMat, idMat, i, j, Nat.mod_self, Ne.symm hd2] at hh
  · intro K S _ _ u F hF hy y
    by_contra h
    exact hy y (by simp [hF, h])
  · intro G K _ _ w
    refine ⟨?_, gauge_iff w⟩
    rintro ⟨b, hb⟩ a c d e
    simp only [hb, mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · intro K _
    let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have hc : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = x := by
      decide
    have hx : x * x = 1 := by decide
    have hs : negOneUnit K * negOneUnit K = 1 := by
      apply Units.ext
      simp [negOneUnit]
    constructor
    · intro a b c d
      rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
        rcases hc c with rfl | rfl <;> rcases hc d with rfl | rfl <;>
        simp [hx, omegaC2, x, hs]
    · intro h2 hb
      obtain ⟨b, hb⟩ := (gauge_iff _).mpr hb
      have he : b 1 x * b x x = b x 1 * b x x := by
        simpa [omegaC2, x] using hb x 1 x
      have he' := mul_right_cancel he
      have hw : omegaC2 K x x x = negOneUnit K := by simp [omegaC2, x]
      have hh := hb x x x
      rw [hw, hx, he'] at hh
      have hneg : negOneUnit K = 1 := by
        apply mul_right_cancel (b := b x x)
        apply mul_right_cancel (b := b x 1)
        simpa only [one_mul] using hh
      have hv := congrArg (fun u : Kˣ => (u : K)) hneg
      change -(1 : K) = 1 at hv
      apply h2
      linear_combination -hv
