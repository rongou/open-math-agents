import OMAStatements.S_mo_416873
import Mathlib

/-!
The scalar-extended minimal polynomial is `(X - C x) ^ (p ^ n)` with `n > 0` (purely inseparable,
and `x` is not in the image of `K`). Hence `x` is its only root in `L`, while in the dual numbers
every `inl x + inr c` is a root since `(inr c) ^ (p ^ n) = 0`. Algebra maps out of `AdjoinRoot f`
are determined by the image of the root (`AdjoinRoot.algHom_ext`) and exist by `liftAlgHom`.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_416873.main := by
  intro K L _ _ _ _ p _ _ x hx f
  obtain ⟨n, hn⟩ := IsPurelyInseparable.minpoly_eq_X_sub_C_pow K p x
  have hf : f = (X - C x) ^ (p ^ n) := hn
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h0
    apply hx
    rw [← minpoly.natDegree_eq_one_iff]
    have h := congrArg natDegree hn
    rw [natDegree_map, h0, pow_zero, pow_one, natDegree_X_sub_C] at h
    exact h
  have h2 : 2 ≤ p ^ n := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hnpos
  have hpn : p ^ n ≠ 0 := by omega
  have haeL : ∀ a : L, aeval a f = (a - x) ^ (p ^ n) := by
    intro a
    rw [hf]
    simp
  have haeT : ∀ a : TrivSqZeroExt L L,
      aeval a f = (a - TrivSqZeroExt.inl x) ^ (p ^ n) := by
    intro a
    rw [hf]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  have h0 : aeval x f = 0 := by
    rw [haeL, sub_self, zero_pow hpn]
  have huniqL : ∀ φ : AdjoinRoot f →ₐ[L] L, φ (AdjoinRoot.root f) = x := by
    intro φ
    have h := AdjoinRoot.aeval_algHom_eq_zero f φ
    rw [haeL] at h
    exact sub_eq_zero.mp (pow_eq_zero_iff hpn |>.mp h)
  refine ⟨⟨n, hnpos, hf⟩, ?_, huniqL, ?_⟩
  · refine ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId L L) x
      (by rw [Algebra.toRingHom_ofId, ← aeval_def]; exact h0),
      AdjoinRoot.liftAlgHom_root _ _ _ _, fun ψ hψ => AdjoinRoot.algHom_ext ?_⟩
    rw [hψ, AdjoinRoot.liftAlgHom_root]
  · intro c
    have hc : aeval ((TrivSqZeroExt.inl x : TrivSqZeroExt L L) + TrivSqZeroExt.inr c) f = 0 := by
      rw [haeT, add_sub_cancel_left]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
      rw [hm, pow_add, pow_two, TrivSqZeroExt.inr_mul_inr, zero_mul]
    refine ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId L (TrivSqZeroExt L L))
      ((TrivSqZeroExt.inl x : TrivSqZeroExt L L) + TrivSqZeroExt.inr c)
      (by rw [Algebra.toRingHom_ofId, ← aeval_def]; exact hc),
      AdjoinRoot.liftAlgHom_root _ _ _ _, fun ψ hψ => AdjoinRoot.algHom_ext ?_⟩
    rw [hψ, AdjoinRoot.liftAlgHom_root]
