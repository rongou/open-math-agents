import OMAStatements.S_mo_501818
import Mathlib

namespace OMA.W2652
open OMA.S_mo_501818

theorem twist_iff {A : Type*} [Ring A] (σ τ : A ≃+* A) :
    twistedBimoduleIso σ τ ↔ isInnerAut (σ.symm.trans τ) := by
  constructor
  · rintro ⟨f, hleft, hright⟩
    have hval : ∀ x : A, f x = x * f 1 := by
      intro x
      simpa using hleft x 1
    have hvu : f.symm 1 * f 1 = 1 := by
      rw [← hval (f.symm 1), f.apply_symm_apply]
    have huv : f 1 * f.symm 1 = 1 := by
      apply f.injective
      rw [hleft (f 1) (f.symm 1), f.apply_symm_apply, mul_one]
    refine ⟨⟨f 1, f.symm 1, huv, hvu⟩, ?_⟩
    intro a
    have h1 := hright 1 (σ.symm a)
    rw [one_mul, hval (σ (σ.symm a)), σ.apply_symm_apply] at h1
    change τ (σ.symm a) = f.symm 1 * a * f 1
    rw [mul_assoc, h1, ← mul_assoc, hvu, one_mul]
  · rintro ⟨u, hu⟩
    let f : A ≃+ A :=
      { toFun := fun x => x * (u : A)
        invFun := fun x => x * ((u⁻¹ : Aˣ) : A)
        left_inv := fun x => by simp [mul_assoc]
        right_inv := fun x => by simp [mul_assoc]
        map_add' := fun x y => add_mul x y (u : A) }
    refine ⟨f, ?_, ?_⟩
    · intro a x
      change (a * x) * (u : A) = a * (x * (u : A))
      rw [mul_assoc]
    · intro x a
      change (x * σ a) * (u : A) = (x * (u : A)) * τ a
      have h := hu (σ a)
      change τ (σ.symm (σ a)) = _ at h
      rw [σ.symm_apply_apply] at h
      rw [h]
      simp [mul_assoc]

theorem partA {A : Type*} [Ring A] :
      (∀ α β : A ≃+* A,
        twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β)) ∧
      (∀ α : A ≃+* A,
        twistedBimoduleIso (RingEquiv.refl A) α ↔ isInnerAut α) ∧
      (isInnerAut (RingEquiv.refl A) ∧
       (∀ α β : A ≃+* A, isInnerAut α → isInnerAut β → isInnerAut (α.trans β)) ∧
       (∀ α : A ≃+* A, isInnerAut α → isInnerAut α.symm) ∧
       (∀ α γ : A ≃+* A, isInnerAut γ → isInnerAut ((α.symm.trans γ).trans α))) ∧
      (∀ (α : A ≃+* A) (z : A),
        (∀ a : A, z * a = a * z) → ∀ a : A, α z * a = a * α z) ∧
      (∀ (γ : A ≃+* A), isInnerAut γ →
        ∀ z : A, (∀ a : A, z * a = a * z) → γ z = z) := by
  refine ⟨twist_iff, fun α => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [twist_iff]
    exact Iff.rfl
  · exact ⟨1, fun a => by simp⟩
  · rintro α β ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u * v, fun a => ?_⟩
    change β (α a) = _
    rw [hv, hu]
    simp [mul_assoc]
  · rintro α ⟨u, hu⟩
    refine ⟨u⁻¹, fun a => ?_⟩
    apply α.injective
    rw [α.apply_symm_apply, hu]
    simp [mul_assoc]
  · rintro α γ ⟨u, hu⟩
    refine ⟨Units.map α.toMonoidHom u, fun a => ?_⟩
    change α (γ (α.symm a)) = _
    rw [hu]
    have e1 : ((Units.map α.toMonoidHom u : Aˣ) : A) = α u := rfl
    have e2 : (((Units.map α.toMonoidHom u)⁻¹ : Aˣ) : A) = α ((u⁻¹ : Aˣ) : A) := by
      rw [← map_inv]; rfl
    rw [e1, e2]
    simp
  · intro α z hz a
    have := congrArg α (hz (α.symm a))
    simpa using this
  · rintro γ ⟨u, hu⟩ z hz
    rw [hu, mul_assoc, hz, ← mul_assoc]
    simp

theorem partB {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n)
      (A : Matrix (Fin n) (Fin n) R) :
        (∀ B : Matrix (Fin n) (Fin n) R, A * B = B * A) ↔
          ∃! c : R, A = c • (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro h
    have hm : A ∈ Set.range (Matrix.scalar (Fin n)) :=
      Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j => (h _).symm)
    obtain ⟨c, hc⟩ := hm
    have hA : A = c • (1 : Matrix (Fin n) (Fin n) R) := by
      rw [← hc]; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    refine ⟨c, hA, fun d hd => ?_⟩
    have := congrFun (congrFun (hA.symm.trans hd) ⟨0, hn⟩) ⟨0, hn⟩
    simpa using this.symm
  · rintro ⟨c, hc, _⟩ B
    rw [hc]; simp

end OMA.W2652

namespace OMA.W2652
open OMA.S_mo_501818

section C
variable {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}

theorem mulE (a b c d : Fin n) :
    Matrix.single a b (1 : R) * Matrix.single c d (1 : R)
      = if b = c then Matrix.single a d (1 : R) else 0 := by
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem sumE : ∑ i : Fin n, Matrix.single i i (1 : R) = (1 : Matrix (Fin n) (Fin n) R) := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [Matrix.single_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl

theorem sumEop : ∑ i : Fin n, MulOpposite.op (Matrix.single i i (1 : R))
    = MulOpposite.op (1 : Matrix (Fin n) (Fin n) R) := by
  rw [← sumE]
  exact (map_sum (MulOpposite.opAddEquiv) _ _).symm

theorem mul_E (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    A * Matrix.single a b (1 : R)
      = ∑ i : Fin n, Matrix.single i b (1 : R) * (A i a • (1 : Matrix (Fin n) (Fin n) R)) := by
  ext p q
  by_cases h : b = q <;> by_cases h2 : a = p <;>
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, h, h2]

theorem E_mul (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    Matrix.single a b (1 : R) * A
      = ∑ j : Fin n, Matrix.single a j (1 : R) * (A b j • (1 : Matrix (Fin n) (Fin n) R)) := by
  ext p q
  by_cases h : b = q <;> by_cases h2 : a = p <;>
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, h, h2]

variable [Module (Matrix (Fin n) (Fin n) R) M]
      [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]
      [SMulCommClass (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]

theorem central_of_basis
    (hsc : ∀ (c : R) (m : M),
        (c • (1 : Matrix (Fin n) (Fin n) R)) • m =
          MulOpposite.op (c • (1 : Matrix (Fin n) (Fin n) R)) • m)
    (m : M)
    (h : ∀ a b : Fin n, Matrix.single a b (1 : R) • m = MulOpposite.op (Matrix.single a b (1 : R)) • m)
    (A : Matrix (Fin n) (Fin n) R) : A • m = MulOpposite.op A • m := by
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [add_smul, MulOpposite.op_add, add_smul, hp, hq]
  | h_std_basis i j c =>
    have e1 : Matrix.single i j c
        = Matrix.single i j (1 : R) * (c • (1 : Matrix (Fin n) (Fin n) R)) := by simp
    rw [e1, MulOpposite.op_mul, mul_smul, mul_smul, hsc, smul_comm, h]

theorem partC1
    (hsc : ∀ (c : R) (m : M),
        (c • (1 : Matrix (Fin n) (Fin n) R)) • m =
          MulOpposite.op (c • (1 : Matrix (Fin n) (Fin n) R)) • m)
    (x : M) (i j : Fin n) (A : Matrix (Fin n) (Fin n) R) :
        A • moritaExtract (R := R) x i j =
          MulOpposite.op A • moritaExtract (R := R) x i j := by
  apply central_of_basis hsc
  intro a b
  unfold moritaExtract
  have hL : Matrix.single a b (1 : R) • ∑ k : Fin n,
      Matrix.single k i (1 : R) • (MulOpposite.op (Matrix.single j k (1 : R)) • x)
      = Matrix.single a i (1 : R) • (MulOpposite.op (Matrix.single j b (1 : R)) • x) := by
    simp_rw [Finset.smul_sum, ← mul_smul, mulE, ite_smul, zero_smul]
    simp
  have hR : MulOpposite.op (Matrix.single a b (1 : R)) • ∑ k : Fin n,
      Matrix.single k i (1 : R) • (MulOpposite.op (Matrix.single j k (1 : R)) • x)
      = Matrix.single a i (1 : R) • (MulOpposite.op (Matrix.single j b (1 : R)) • x) := by
    simp_rw [Finset.smul_sum]
    have : ∀ k : Fin n, MulOpposite.op (Matrix.single a b (1 : R)) •
        Matrix.single k i (1 : R) • (MulOpposite.op (Matrix.single j k (1 : R)) • x)
        = if k = a then Matrix.single a i (1 : R) • (MulOpposite.op (Matrix.single j b (1 : R)) • x)
          else 0 := by
      intro k
      rw [← smul_comm, ← mul_smul, ← MulOpposite.op_mul, mulE]
      split_ifs with hk
      · subst hk; rfl
      · simp
    simp_rw [this]
    simp
  rw [hL, hR]

theorem partC2 (x : M) : moritaBuild (R := R) (moritaExtract (R := R) (n := n) x) = x := by
  unfold moritaBuild moritaExtract
  simp_rw [Finset.smul_sum, ← mul_smul (Matrix.single _ _ (1 : R)), mulE, ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [← Finset.smul_sum, ← Finset.sum_smul]
  rw [sumE, one_smul, sumEop, MulOpposite.op_one, one_smul]

theorem partC3 (Y : Fin n → Fin n → M)
    (hY : ∀ (i j : Fin n) (A : Matrix (Fin n) (Fin n) R),
          A • Y i j = MulOpposite.op A • Y i j) :
        moritaExtract (R := R) (moritaBuild (R := R) Y) = Y ∧
        (∀ A : Matrix (Fin n) (Fin n) R,
          A • moritaBuild (R := R) Y =
            moritaBuild (R := R) (fun i j =>
              ∑ k : Fin n, (A i k • (1 : Matrix (Fin n) (Fin n) R)) • Y k j)) ∧
        (∀ A : Matrix (Fin n) (Fin n) R,
          MulOpposite.op A • moritaBuild (R := R) Y =
            moritaBuild (R := R) (fun i j =>
              ∑ k : Fin n, (A k j • (1 : Matrix (Fin n) (Fin n) R)) • Y i k)) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    unfold moritaBuild moritaExtract
    have : ∀ k a b : Fin n, Matrix.single k i (1 : R) • (MulOpposite.op (Matrix.single j k (1 : R)) •
        (Matrix.single a b (1 : R) • Y a b))
        = if i = a then (if b = j then Matrix.single k k (1 : R) • Y a b else 0) else 0 := by
      intro k a b
      rw [← smul_comm (Matrix.single a b (1 : R)), ← hY, ← mul_smul, ← mul_smul, mulE]
      by_cases h1 : i = a
      · rw [if_pos h1, if_pos h1, mulE]
        by_cases h2 : b = j
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2, zero_smul]
      · rw [if_neg h1, if_neg h1, zero_mul, zero_smul]
    simp_rw [Finset.smul_sum, this]
    have h2 : ∀ k : Fin n, (∑ a : Fin n, ∑ b : Fin n,
        if i = a then (if b = j then Matrix.single k k (1 : R) • Y a b else 0) else 0)
        = Matrix.single k k (1 : R) • Y i j := by
      intro k
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    simp_rw [h2]
    rw [← Finset.sum_smul, sumE, one_smul]
  · intro A
    unfold moritaBuild
    simp_rw [Finset.smul_sum, ← mul_smul, mul_E, Finset.sum_smul]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, b]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · intro A
    unfold moritaBuild
    have key : ∀ a b : Fin n, MulOpposite.op A • Matrix.single a b (1 : R) • Y a b
        = ∑ j : Fin n, Matrix.single a j (1 : R) • (A b j • (1 : Matrix (Fin n) (Fin n) R)) • Y a b := by
      intro a b
      rw [← smul_comm, ← hY, ← mul_smul, E_mul, Finset.sum_smul]
      simp_rw [mul_smul]
    simp_rw [Finset.smul_sum, key]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]

end C
end OMA.W2652

theorem OMA.solution : type_of% @OMA.S_mo_501818.main :=
  ⟨OMA.W2652.partA, fun n hn A => OMA.W2652.partB n hn A,
    fun n _ _ _ hsc => ⟨OMA.W2652.partC1 hsc, OMA.W2652.partC2, OMA.W2652.partC3⟩⟩
