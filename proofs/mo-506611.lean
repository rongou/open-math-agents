import OMAStatements.S_mo_506611

namespace OMA.P_mo_506611

open OMA.S_mo_506611

private lemma comul_central {K A : Type} [Field K] [Ring A] [Algebra K A]
    (f : A →ₗ[K] K) (a : A) :
    leftActBilin a (comul f) = rightActBilin (comul f) a := by
  ext x y
  change f ((x * a) * y) = f (x * (a * y))
  rw [mul_assoc]

private lemma general_bar_derivation {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (φ : M →+ (A →ₗ[K] A →ₗ[K] K))
    (hL : ∀ (a : A) (m : M), φ (a • m) = leftActBilin a (φ m))
    (hR : ∀ (a : A) (m : M), φ (MulOpposite.op a • m) = rightActBilin (φ m) a)
    (f : A →ₗ[K] K) (ω : M) (hω : φ ω = comul f) :
    (∀ a : A, φ (a • ω - MulOpposite.op a • ω) = 0) ∧
    (∀ a b : A,
      (a * b) • ω - MulOpposite.op (a * b) • ω =
        a • (b • ω - MulOpposite.op b • ω) +
          MulOpposite.op b • (a • ω - MulOpposite.op a • ω)) ∧
    ((∃ η : M, φ η = 0 ∧
        ∀ a : A, a • ω - MulOpposite.op a • ω = a • η - MulOpposite.op a • η) ↔
     (∃ ω' : M, φ ω' = comul f ∧ ∀ a : A, a • ω' = MulOpposite.op a • ω')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [map_sub, hL, hR, hω, comul_central, sub_self]
  · intro a b
    rw [mul_smul, MulOpposite.op_mul, mul_smul, smul_sub, smul_sub,
      smul_comm a (MulOpposite.op b) ω, sub_add_sub_cancel]
  · constructor
    · rintro ⟨η, hη0, hη⟩
      refine ⟨ω - η, ?_, ?_⟩
      · rw [map_sub, hω, hη0]
        exact sub_zero (comul f)
      · intro a
        rw [smul_sub, smul_sub]
        apply sub_eq_zero.mp
        have h1 := hη a
        calc
          (a • ω - a • η) - (MulOpposite.op a • ω - MulOpposite.op a • η)
              = (a • ω - MulOpposite.op a • ω) - (a • η - MulOpposite.op a • η) := by
                rw [sub_sub_sub_comm]
          _ = 0 := sub_eq_zero.mpr h1
    · rintro ⟨ω', hω', hcent⟩
      refine ⟨ω - ω', ?_, ?_⟩
      · rw [map_sub, hω, hω', sub_self]
      · intro a
        rw [smul_sub, smul_sub, hcent a]
        rw [sub_sub_sub_cancel_right]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma phiTermLin_zero {K : Type} [Field K] (i l : Fin 2) (x y : DualNum K) :
    phiTermLin i 0 l x y = 0 := by
  change dualBasisLin i (epsPow 0 * x) * dualBasisLin l y -
    dualBasisLin i x * dualBasisLin l (y * epsPow 0) = 0
  have he0 : (epsPow 0 : DualNum K) = 1 := rfl
  rw [he0, one_mul, mul_one, sub_self]

private lemma eps_mul {K : Type} [Field K] (x : DualNum K) :
    (⟨0, 1⟩ : DualNum K) * x = ⟨0, x.re⟩ := by
  rcases x with ⟨a, b⟩
  refine congrArg₂ DualNum.mk (zero_mul a) ?_
  change 0 * b + 1 * a = a
  rw [zero_mul, one_mul, zero_add]

private lemma mul_eps {K : Type} [Field K] (y : DualNum K) :
    y * (⟨0, 1⟩ : DualNum K) = ⟨0, y.re⟩ := by
  rcases y with ⟨a, b⟩
  refine congrArg₂ DualNum.mk (mul_zero a) ?_
  change a * 1 + b * 0 = a
  rw [mul_one, mul_zero, add_zero]

private lemma phiDualNum_apply {K : Type} [Field K] (c : BarMid K) (x y : DualNum K) :
    phiDualNum c x y =
      (c 1 1 0 - c 0 1 1) * (x.re * y.re) +
        c 1 1 1 * (x.re * y.eps - x.eps * y.re) := by
  simp only [phiDualNum, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    phiTermLin_zero, mul_zero, add_zero, zero_add]
  have he1 : (epsPow 1 : DualNum K) = ⟨0, 1⟩ := rfl
  have ht010 : phiTermLin (K := K) 0 1 0 x y = 0 := by
    change dualBasisLin 0 (epsPow 1 * x) * dualBasisLin 0 y -
      dualBasisLin 0 x * dualBasisLin 0 (y * epsPow 1) = 0
    rw [he1, eps_mul, mul_eps]
    change 0 * y.re - x.re * 0 = 0
    rw [zero_mul, mul_zero, sub_self]
  have ht011 : phiTermLin (K := K) 0 1 1 x y = -(x.re * y.re) := by
    change dualBasisLin 0 (epsPow 1 * x) * dualBasisLin 1 y -
      dualBasisLin 0 x * dualBasisLin 1 (y * epsPow 1) = -(x.re * y.re)
    rw [he1, eps_mul, mul_eps]
    change 0 * y.eps - x.re * y.re = -(x.re * y.re)
    rw [zero_mul, zero_sub]
  have ht110 : phiTermLin (K := K) 1 1 0 x y = x.re * y.re := by
    change dualBasisLin 1 (epsPow 1 * x) * dualBasisLin 0 y -
      dualBasisLin 1 x * dualBasisLin 0 (y * epsPow 1) = x.re * y.re
    rw [he1, eps_mul, mul_eps]
    change x.re * y.re - x.eps * 0 = x.re * y.re
    rw [mul_zero, sub_zero]
  have ht111 : phiTermLin (K := K) 1 1 1 x y = x.re * y.eps - x.eps * y.re := by
    change dualBasisLin 1 (epsPow 1 * x) * dualBasisLin 1 y -
      dualBasisLin 1 x * dualBasisLin 1 (y * epsPow 1) = x.re * y.eps - x.eps * y.re
    rw [he1, eps_mul, mul_eps]
    rfl
  rw [ht010, ht011, ht110, ht111, mul_zero, zero_add, mul_neg, sub_mul,
    add_comm (-(c 0 1 1 * (x.re * y.re))), ← sub_eq_add_neg]

private lemma phiDualNum_eq_zero_iff {K : Type} [Field K] (c : BarMid K) :
    phiDualNum c = 0 ↔ c 1 1 0 = c 0 1 1 ∧ c 1 1 1 = 0 := by
  constructor
  · intro h
    have h11 : phiDualNum c 1 1 = 0 := by rw [h]; rfl
    have h1e : phiDualNum c 1 ⟨0, 1⟩ = 0 := by rw [h]; rfl
    rw [phiDualNum_apply] at h11 h1e
    have h11' : (c 1 1 0 - c 0 1 1) * (1 * 1) + c 1 1 1 * (1 * 0 - 0 * 1) = 0 := h11
    have h1e' : (c 1 1 0 - c 0 1 1) * (1 * 0) + c 1 1 1 * (1 * 1 - 0 * 0) = 0 := h1e
    simp only [mul_one, mul_zero, sub_self, sub_zero, add_zero, zero_add] at h11' h1e'
    exact ⟨sub_eq_zero.mp h11', h1e'⟩
  · rintro ⟨h1, h2⟩
    ext x y
    rw [phiDualNum_apply, h1, h2, sub_self, zero_mul, zero_mul, add_zero]
    rfl

private lemma phiDualNum_bimod {K : Type} [Field K] (a : DualNum K) (c : BarMid K) :
    phiDualNum (leftActBar a c) = leftActBilin a (phiDualNum c) ∧
    phiDualNum (rightActBar c a) = rightActBilin (phiDualNum c) a := by
  constructor
  · ext x y
    change phiDualNum (leftActBar a c) x y = phiDualNum c (x * a) y
    rw [phiDualNum_apply, phiDualNum_apply]
    simp only [leftActBar, Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte]
    change (a.re * c 1 1 0 - (a.re * c 0 1 1 + a.eps * c 1 1 1)) * (x.re * y.re) +
        a.re * c 1 1 1 * (x.re * y.eps - x.eps * y.re) =
      (c 1 1 0 - c 0 1 1) * (x.re * a.re * y.re) +
        c 1 1 1 * (x.re * a.re * y.eps - (x.re * a.eps + x.eps * a.re) * y.re)
    have h1 : (a.re * c 1 1 0 - (a.re * c 0 1 1 + a.eps * c 1 1 1)) * (x.re * y.re) =
        (c 1 1 0 - c 0 1 1) * (x.re * a.re * y.re) - c 1 1 1 * (x.re * a.eps * y.re) := by
      rw [sub_add_eq_sub_sub, ← mul_sub, sub_mul]
      congr 1 <;> ac_rfl
    have h2 : a.re * c 1 1 1 * (x.re * y.eps - x.eps * y.re) =
        c 1 1 1 * (x.re * a.re * y.eps - x.eps * a.re * y.re) := by
      rw [mul_sub, mul_sub]
      congr 1 <;> ac_rfl
    have h3 : c 1 1 1 * (x.re * a.re * y.eps - (x.re * a.eps + x.eps * a.re) * y.re) =
        c 1 1 1 * (x.re * a.re * y.eps - x.eps * a.re * y.re) - c 1 1 1 * (x.re * a.eps * y.re) := by
      rw [add_mul, sub_add_eq_sub_sub, sub_right_comm, mul_sub]
    rw [h1, h2, h3, sub_add_eq_add_sub, add_sub_assoc]
  · ext x y
    change phiDualNum (rightActBar c a) x y = phiDualNum c x (a * y)
    rw [phiDualNum_apply, phiDualNum_apply]
    simp only [rightActBar, Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte]
    change (a.re * c 1 1 0 + a.eps * c 1 1 1 - a.re * c 0 1 1) * (x.re * y.re) +
        a.re * c 1 1 1 * (x.re * y.eps - x.eps * y.re) =
      (c 1 1 0 - c 0 1 1) * (x.re * (a.re * y.re)) +
        c 1 1 1 * (x.re * (a.re * y.eps + a.eps * y.re) - x.eps * (a.re * y.re))
    have h1 : (a.re * c 1 1 0 + a.eps * c 1 1 1 - a.re * c 0 1 1) * (x.re * y.re) =
        (c 1 1 0 - c 0 1 1) * (x.re * (a.re * y.re)) + c 1 1 1 * (x.re * (a.eps * y.re)) := by
      rw [add_sub_right_comm, ← mul_sub, add_mul]
      congr 1 <;> ac_rfl
    have h2 : a.re * c 1 1 1 * (x.re * y.eps - x.eps * y.re) =
        c 1 1 1 * (x.re * (a.re * y.eps) - x.eps * (a.re * y.re)) := by
      rw [mul_sub, mul_sub]
      congr 1 <;> ac_rfl
    have h3 : c 1 1 1 * (x.re * (a.re * y.eps + a.eps * y.re) - x.eps * (a.re * y.re)) =
        c 1 1 1 * (x.re * (a.re * y.eps) - x.eps * (a.re * y.re)) + c 1 1 1 * (x.re * (a.eps * y.re)) := by
      rw [mul_add, add_sub_right_comm, mul_add]
    rw [h1, h2, h3, add_right_comm, add_assoc]

private lemma ker_decomp {K : Type} [Field K] (c : BarMid K) :
    (InTauSub c → phiDualNum c = 0 ∧
      ∀ a : DualNum K, InTauSub (leftActBar a c) ∧ InTauSub (rightActBar c a)) ∧
    (InInjSub c → phiDualNum c = 0 ∧
      ∀ a : DualNum K, InInjSub (leftActBar a c) ∧ InInjSub (rightActBar c a)) ∧
    (InTauSub c → InInjSub c → c = 0) ∧
    (phiDualNum c = 0 →
      ∃ cτ cI : BarMid K, InTauSub cτ ∧ InInjSub cI ∧ c = cτ + cI) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rcases h with ⟨h000, h001, h100, h101, h111, h110⟩
    refine ⟨(phiDualNum_eq_zero_iff c).mpr ⟨h110, h111⟩, ?_⟩
    intro a
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [leftActBar, h000, h001, h100, h101, h111, h110]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [rightActBar, h000, h001, h100, h101, h111, h110]
  · intro h
    rcases h with ⟨h010, h011, h110, h111⟩
    refine ⟨(phiDualNum_eq_zero_iff c).mpr ⟨by rw [h110, h011], h111⟩, ?_⟩
    intro a
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [leftActBar, h010, h011, h110, h111]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [rightActBar, h010, h011, h110, h111]
  · rintro ⟨h000, h001, h100, h101, h111, _⟩ ⟨h010, h011, h110, _⟩
    funext i j l
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases l with rfl | rfl <;>
      assumption
  · intro hker
    rcases (phiDualNum_eq_zero_iff c).mp hker with ⟨h110, h111⟩
    refine ⟨fun i j l => if j = 1 then c i j l else 0,
      fun i j l => if j = 0 then c i j l else 0, ?_, ?_, ?_⟩
    · refine ⟨by simp, by simp, by simp, by simp, by simp [h111], by simp [h110]⟩
    · refine ⟨by simp, by simp, by simp, by simp⟩
    · funext i j l
      rcases fin2_cases j with rfl | rfl <;> simp

private lemma tauMap_iso {K : Type} [Field K] :
    Function.Injective (tauMap (K := K)) ∧
    (∀ x : DualNum K, InTauSub (tauMap x)) ∧
    (∀ c : BarMid K, InTauSub c → ∃ x : DualNum K, tauMap x = c) ∧
    (∀ a x : DualNum K,
      tauMap (a * x) = leftActBar a (tauMap x) ∧
      tauMap (x * a) = rightActBar (tauMap x) a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have hre : tauMap x 1 1 0 = tauMap y 1 1 0 := congrFun (congrFun (congrFun h 1) 1) 0
    have heps : tauMap x 0 1 0 = tauMap y 0 1 0 := congrFun (congrFun (congrFun h 0) 1) 0
    simp [tauMap] at hre heps
    cases x; cases y
    exact congrArg₂ DualNum.mk hre heps
  · intro x
    refine ⟨by simp [tauMap], by simp [tauMap], by simp [tauMap], by simp [tauMap],
      by simp [tauMap], by simp [tauMap]⟩
  · rintro c ⟨h000, h001, h100, h101, h111, h110⟩
    refine ⟨⟨c 0 1 1, c 0 1 0⟩, ?_⟩
    funext i j l
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases l with rfl | rfl <;>
      simp [tauMap, h000, h001, h100, h101, h111, h110]
  · intro a x
    refine ⟨?_, ?_⟩
    · funext i j l
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        rcases fin2_cases l with rfl | rfl <;>
        simp [tauMap, leftActBar]
      · rfl
      · rfl
      · rfl
    · funext i j l
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        rcases fin2_cases l with rfl | rfl <;>
        simp [tauMap, rightActBar]
      · change x.re * a.eps + x.eps * a.re = a.re * x.eps + a.eps * x.re
        rw [mul_comm x.re a.eps, mul_comm x.eps a.re, add_comm]
      · exact mul_comm x.re a.re
      · exact mul_comm x.re a.re

private lemma omegaDualNum_witness {K : Type} [Field K] :
    f0DualNum (K := K) 1 ≠ 0 ∧
    f0DualNum (K := K) ⟨0, 1⟩ = 0 ∧
    phiDualNum (omegaDualNum (K := K)) = comul (f0DualNum (K := K)) ∧
    (∀ a : DualNum K,
      InTauSub (leftActBar a (omegaDualNum (K := K)) - rightActBar (omegaDualNum (K := K)) a)) ∧
    leftActBar (⟨0, 1⟩ : DualNum K) (omegaDualNum (K := K)) -
      rightActBar (omegaDualNum (K := K)) ⟨0, 1⟩ ≠ 0 ∧
    ¬ ∃ η : BarMid K, phiDualNum η = 0 ∧
      ∀ a : DualNum K,
        leftActBar a (omegaDualNum (K := K)) - rightActBar (omegaDualNum (K := K)) a =
          leftActBar a η - rightActBar η a := by
  refine ⟨one_ne_zero, rfl, ?_, ?_, ?_, ?_⟩
  · ext x y
    rw [phiDualNum_apply]
    simp [omegaDualNum, comul, f0DualNum]
    rfl
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [leftActBar, rightActBar, omegaDualNum]
  · intro h
    have h0 : (leftActBar (⟨0, 1⟩ : DualNum K) (omegaDualNum (K := K)) -
        rightActBar (omegaDualNum (K := K)) ⟨0, 1⟩) 0 1 0 = 0 :=
      congrFun (congrFun (congrFun h 0) 1) 0
    simp [leftActBar, rightActBar, omegaDualNum] at h0
  · rintro ⟨η, hη0, hη⟩
    rcases (phiDualNum_eq_zero_iff η).mp hη0 with ⟨h110, _⟩
    have heq := hη ⟨0, 1⟩
    have h0 := congrFun (congrFun (congrFun heq 0) 1) 0
    simp [leftActBar, rightActBar, omegaDualNum] at h0
    rw [h110, sub_self] at h0
    exact one_ne_zero h0

end OMA.P_mo_506611

theorem OMA.solution : type_of% @OMA.S_mo_506611.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A _ _ _ f a
    exact OMA.P_mo_506611.comul_central f a
  · intro K A M _ _ _ _ _ _ _ φ hL hR f ω hω
    exact OMA.P_mo_506611.general_bar_derivation φ hL hR f ω hω
  · intro K _
    exact ⟨OMA.P_mo_506611.phiDualNum_bimod, OMA.P_mo_506611.ker_decomp,
      OMA.P_mo_506611.tauMap_iso, OMA.P_mo_506611.omegaDualNum_witness⟩
