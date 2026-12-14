import OMAStatements.S_mo_366810

open OMA.S_mo_366810
open Representation Module
open scoped BigOperators TensorProduct

namespace OMA.P_mo_366810

variable {G I W : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
  {V : I → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, FiniteDimensional ℂ (V k)]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem weighted (U : ∀ k, Representation ℂ G (V k))
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0)
    (X : Representation ℂ G W) :
    (∑ k, finrank ℂ (IntertwiningMap X (U k)) * finrank ℂ (V k)) = finrank ℂ W := by
  classical
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  letI := invertibleOfNonzero hc
  apply Nat.cast_injective (R := ℂ)
  push_cast
  calc
    _ = ∑ k, (Nat.card G : ℂ)⁻¹ * (∑ g : G,
        ((finrank ℂ (V k) : ℂ) * (U k).character g) * X.character g⁻¹) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← card_inv_mul_sum_char_mul_char_eq_finrank X (U k)]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G,
        (∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g) * X.character g⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      simp only [table, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        inv_one, char_one]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem retract {X : Representation ℂ G W} (K : Subrepresentation X) :
    ∃ p : IntertwiningMap X K.toRepresentation,
      ∀ y : K.toSubmodule, p y = y := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  letI : NeZero (Nat.card G : ℂ) := ⟨hc⟩
  let inc : IntertwiningMap K.toRepresentation X :=
    ⟨K.toSubmodule.subtype, fun g => by ext y; rfl⟩
  let f := IntertwiningMap.equivLinearMapAsModule K.toRepresentation X inc
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  obtain ⟨q, hq⟩ := MonoidAlgebra.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule X K.toRepresentation).symm q, fun y => ?_⟩
  exact DFunLike.congr_fun hq y

end OMA.P_mo_366810

open OMA.P_mo_366810

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_366810.main := by
  classical
  intro G I _ _ _ _ V _ _ _ U _ table i j X n C
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  letI := invertibleOfNonzero hc
  refine ⟨fun k => ?_, ⟨fun k => Module.finBasis ℂ (IntertwiningMap X (U k))⟩, ?_⟩
  · change (finrank ℂ (IntertwiningMap (tprod (U i) (U j)) (U k)) : ℂ) = _
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank, char_tensor]
    rfl
  intro b
  let F : (V i ⊗[ℂ] V j) →ₗ[ℂ] (∀ k, Fin (n k) → V k) :=
    LinearMap.pi fun k => LinearMap.pi fun a => (b k a).toLinearMap
  let K : Subrepresentation X :=
    ⟨LinearMap.ker F, fun g x hx => by
      change F (X g x) = 0
      funext k a
      have h : b k a x = 0 := congrFun (congrFun (LinearMap.mem_ker.mp hx) k) a
      change b k a (X g x) = 0
      rw [(b k a).isIntertwining, h, map_zero]⟩
  obtain ⟨p, hp⟩ := retract K
  have hvanish (k : I) (f : IntertwiningMap X (U k)) (y : K.toSubmodule) :
      f y = 0 := by
    have h (a : Fin (n k)) : b k a y = 0 :=
      congrFun (congrFun (LinearMap.mem_ker.mp y.property) k) a
    rw [← (b k).sum_repr f, IntertwiningMap.sum_apply]
    simp [IntertwiningMap.smul_apply, h]
  have hzero (k : I) (f : IntertwiningMap K.toRepresentation (U k)) : f = 0 := by
    apply IntertwiningMap.toFun_injective
    funext y
    change f y = 0
    simpa only [IntertwiningMap.comp_apply, hp y]
      using hvanish k (f.comp p) y
  have hdK : finrank ℂ K.toSubmodule = 0 := by
    rw [← weighted U table K.toRepresentation]
    have hz (k : I) : finrank ℂ (IntertwiningMap K.toRepresentation (U k)) = 0 :=
      finrank_zero_iff_forall_zero.mpr (hzero k)
    simp [hz]
  have hinj : Function.Injective F := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hdK)
  have hd : finrank ℂ (V i ⊗[ℂ] V j) = finrank ℂ (∀ k, Fin (n k) → V k) := by
    rw [Module.finrank_pi_fintype]
    simp_rw [Module.finrank_pi_fintype ℂ (M := fun _ : Fin (n _) => _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (weighted U table X).symm
  let e := LinearEquiv.ofBijective F
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩
  refine ⟨e.trans C.symm, ?_, ?_⟩
  · intro x k a
    change C (C.symm (e x)) k a = b k a x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · intro g x k a
    change C (C.symm (e (X g x))) k a = U k g (C (C.symm (e x)) k a)
    simp only [LinearEquiv.apply_symm_apply]
    exact IntertwiningMap.isIntertwining X (U k) (b k a) g x
