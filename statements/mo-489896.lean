import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Problem mo-489896: Calculation of Connes' Homologies

We compute Connes' cyclic homology `H^λ_n(A; ℤ)` for the base ring `ℤ`, the weight-1
summand of `ℤ[t]` and `ℤ[t]/(t^r)` (`r ≥ 2`), and the full low-degree Connes complex of
the dual numbers `ℤ[t]/(t^2)` (`r = 2`):

1. **Base / weight-0 Connes homology `H^λ_n(ℤ; ℤ)` (all `n ∈ ℕ`)**:
   With cyclic coinvariants `C^λ_n(ℤ) = ℤ / (1 - (-1)^n)ℤ` and induced Hochschild
   differential `b^λ_n(x) = (if Even n then 1 else 0) * x`,
   we have `H^λ_{2k}(ℤ) ≃+ ℤ` and `H^λ_{2k+1}(ℤ) ≃+ PUnit` for every `k : ℕ`.
2. **Weight-1 Connes homology `H^λ_n(ℤ[t])_(1) = H^λ_n(ℤ[t]/(t^r))_(1)` (all `n ∈ ℕ`)**:
   With `C_n = Fin (n + 1) → ℤ`, signed cyclic shift `(t_n x)_j = (-1)^n * x_{(j + n) mod (n + 1)}`,
   coinvariants `C^λ_n = C_n / range (1 - t_n)`, and Hochschild boundary `b_n`,
   the boundary descends to `b^λ_n : C^λ_n →ₗ[ℤ] C^λ_{n-1}` with `b^λ_n ∘ b^λ_{n+1} = 0`,
   `H^λ_0 ≃+ ℤ`, and `Subsingleton (H^λ_n)` for all `n ≥ 1`.
3. **Full degree-0 and degree-1 Connes homology of `ℤ[t]/(t^2)` (`r = 2`)**:
   On the full chain groups `C_0 = Fin 2 → ℤ`, `C_1 = (Fin 2 × Fin 2) → ℤ`,
   `C_2 = (Fin 2 × Fin 2 × Fin 2) → ℤ` with the exact signed cyclic operators `t_0, t_1, t_2`
   and Hochschild differentials `b_1, b_2` for `ℤ[t]/(t^2)`, we have `b_1 = 0`,
   `H^λ_0(ℤ[t]/(t^2)) ≃+ (Fin 2 → ℤ)`, and `H^λ_1(ℤ[t]/(t^2)) ≃+ ZMod 2`.
-/

namespace OMA.S_mo_489896

theorem main :
    (∀ k : ℕ,
      let C : ℕ → Type := fun n => ℤ ⧸ LinearMap.range
        ((1 - (-1 : ℤ) ^ n) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      let b : ∀ n : ℕ, C (n + 1) →ₗ[ℤ] C n := fun n =>
        Submodule.liftQ _
          ((Submodule.mkQ _).comp ((if Even (n + 1) then (1 : ℤ) else 0) • LinearMap.id))
          (by
            intro x hx
            rcases hx with ⟨y, rfl⟩
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.smul_apply,
              LinearMap.id_apply, Submodule.mkQ_apply]
            rw [Submodule.Quotient.mk_eq_zero]
            by_cases h : Even (n + 1)
            · rcases h with ⟨m, hm⟩
              refine ⟨0, ?_⟩
              have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
                rw [hm, ← two_mul, pow_mul]
                norm_num
              simp [hpow]
            · refine ⟨0, ?_⟩
              simp [h])
      Nonempty ((LinearMap.ker (b (2 * k)) ⧸
        (LinearMap.range (b (2 * k + 1))).comap (LinearMap.ker (b (2 * k))).subtype) ≃+
        PUnit) ∧
      Nonempty ((LinearMap.ker (b (2 * k + 1)) ⧸
        (LinearMap.range (b (2 * k + 2))).comap (LinearMap.ker (b (2 * k + 1))).subtype) ≃+ ℤ) ∧
      Nonempty ((C 0 ⧸ LinearMap.range (b 0)) ≃+ ℤ)) ∧
    (let tW1 : ∀ n : ℕ, (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) := fun n =>
        { toFun := fun x j => (-1 : ℤ) ^ n * x ⟨(j.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
          map_add' := fun x y => by funext j; simp [mul_add]
          map_smul' := fun r x => by funext j; simp [mul_left_comm] }
      let CW1 : ℕ → Type := fun n => (Fin (n + 1) → ℤ) ⧸ LinearMap.range (LinearMap.id - tW1 n)
      let bW1Raw : ∀ n : ℕ, (Fin (n + 2) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) := fun n =>
        { toFun := fun x j =>
            (∑ i : Fin (n + 2),
              ((-1 : ℤ) ^ i.1 *
                (if i.1 < j.1 + 1 then
                  (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
                 else 0) +
               (-1 : ℤ) ^ i.1 *
                (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
            (-1 : ℤ) ^ (n + 1) *
              (if j.1 = 0 then x ⟨0, Nat.succ_pos _⟩ + x ⟨n + 1, Nat.lt_succ_self _⟩
               else x ⟨j.1, by omega⟩)
          map_add' := fun x y => by
            funext j
            simp only [Pi.add_apply]
            have hsum :
                (∑ i : Fin (n + 2),
                  ((-1 : ℤ) ^ i.1 *
                    (if i.1 < j.1 + 1 then
                      (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ + y ⟨j.1 + 1, h⟩ else 0)
                     else 0) +
                   (-1 : ℤ) ^ i.1 *
                    (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ + y ⟨j.1, by omega⟩ else 0))) =
                (∑ i : Fin (n + 2),
                  ((-1 : ℤ) ^ i.1 *
                    (if i.1 < j.1 + 1 then
                      (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
                     else 0) +
                   (-1 : ℤ) ^ i.1 *
                    (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
                (∑ i : Fin (n + 2),
                  ((-1 : ℤ) ^ i.1 *
                    (if i.1 < j.1 + 1 then
                      (if h : j.1 + 1 < n + 2 then y ⟨j.1 + 1, h⟩ else 0)
                     else 0) +
                   (-1 : ℤ) ^ i.1 *
                    (if j.1 ≤ i.1 ∧ i.1 < n + 1 then y ⟨j.1, by omega⟩ else 0))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            rw [hsum]
            split_ifs <;> ring
          map_smul' := fun r x => by
            funext j
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            · split_ifs <;> ring }
      ∃ bW1 : ∀ n : ℕ, CW1 (n + 1) →ₗ[ℤ] CW1 n,
        (∀ n x, bW1 n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (bW1Raw n x)) ∧
        (∀ n x, bW1 n (bW1 (n + 1) x) = 0) ∧
        Nonempty ((CW1 0 ⧸ LinearMap.range (bW1 0)) ≃+ ℤ) ∧
        (∀ n : ℕ, Subsingleton (LinearMap.ker (bW1 n) ⧸
          (LinearMap.range (bW1 (n + 1))).comap (LinearMap.ker (bW1 n)).subtype))) ∧
    (let t1 : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
        { toFun := fun x p => -x (p.2, p.1)
          map_add' := fun x y => by funext p; simp only [Pi.add_apply]; ring
          map_smul' := fun r x => by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      let C1 : Type := (Fin 2 × Fin 2 → ℤ) ⧸ LinearMap.range (LinearMap.id - t1)
      let b1 : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
        { toFun := fun x a =>
            (if a = 0 then x (0, 0) - x (0, 0)
             else (x (0, 1) + x (1, 0)) - (x (1, 0) + x (0, 1)))
          map_add' := fun x y => by funext a; simp only [Pi.add_apply]; split_ifs <;> ring
          map_smul' := fun r x => by funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
      let b2 : (Fin 2 × Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
        { toFun := fun x p =>
            match p with
            | (0, 0) => x (0, 0, 0) - x (0, 0, 0) + x (0, 0, 0)
            | (0, 1) => x (0, 0, 1) - (x (0, 0, 1) + x (0, 1, 0)) + x (0, 1, 0)
            | (1, 0) => (x (0, 1, 0) + x (1, 0, 0)) - x (1, 0, 0) + (x (0, 0, 1) + x (1, 0, 0))
            | (1, 1) => (x (0, 1, 1) + x (1, 0, 1)) - (x (1, 0, 1) + x (1, 1, 0)) +
                (x (0, 1, 1) + x (1, 1, 0))
          map_add' := fun x y => by
            funext ⟨a, b⟩
            fin_cases a <;> fin_cases b <;> simp only [Pi.add_apply] <;> ring
          map_smul' := fun r x => by
            funext ⟨a, b⟩
            fin_cases a <;> fin_cases b <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
      (∀ x, b1 x = 0) ∧
      Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.range b1) ≃+ (Fin 2 → ℤ)) ∧
      Nonempty ((C1 ⧸ LinearMap.range ((Submodule.mkQ _).comp b2)) ≃+ ZMod 2)) := by
  sorry

end OMA.S_mo_489896
