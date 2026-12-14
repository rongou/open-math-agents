import OMAStatements.S_mo_215178
import Mathlib

-- Credit: @Oceanswave

/-!
Proof that the coequalizer of `id` and `x ↦ x / 2` on `[0, 1]` is not `T1` (`mo-215178`).

In `Coequalizer`, every point `1 / 2^n` is identified with `1`, while `0` is not identified with
`1` since the predicate `x = 0` is invariant under `x ↦ x / 2`. If `Coequalizer` were `T1`, the
preimage of `{[1]}` in `[0, 1]` would be closed and contain `1 / 2^n` for all `n`, hence also its
limit `0`, forcing `[0] = [1]`.
-/

open OMA.S_mo_215178 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT1
  let x₀ : Simplex := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : Simplex := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let seq : ℕ → Simplex := fun n =>
    ⟨(1 / 2 : ℝ) ^ n,
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩
  have hseq_eq : ∀ n : ℕ, Quot.mk RelationOnSimplex (seq n) = Quot.mk RelationOnSimplex x₁ := by
    intro n
    induction n with
    | zero =>
      congr 1
    | succ n ih =>
      have hrel : RelationOnSimplex (seq n) (seq (n + 1)) := by
        apply Subtype.ext
        change (1 / 2 : ℝ) ^ n / 2 = (1 / 2 : ℝ) ^ (n + 1)
        ring
      exact (Quot.sound hrel).symm.trans ih
  have hclosed : IsClosed ((Quot.mk RelationOnSimplex) ⁻¹' {Quot.mk RelationOnSimplex x₁}) :=
    IsClosed.preimage continuous_quot_mk (hT1.t1 (Quot.mk RelationOnSimplex x₁))
  have htend : Tendsto seq atTop (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h0_mem : x₀ ∈ (Quot.mk RelationOnSimplex) ⁻¹' {Quot.mk RelationOnSimplex x₁} :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall hseq_eq)
  have hq_eq : Quot.mk RelationOnSimplex x₀ = Quot.mk RelationOnSimplex x₁ := h0_mem
  let isZero : Coequalizer → Prop :=
    Quot.lift (fun x : Simplex => x.1 = 0) fun x y hxy => by
      have hval : x.1 / 2 = y.1 := congrArg Subtype.val hxy
      exact propext ⟨fun hx => by linarith, fun hy => by linarith⟩
  have htrue : isZero (Quot.mk RelationOnSimplex x₀) := rfl
  rw [hq_eq] at htrue
  change (1 : ℝ) = 0 at htrue
  exact one_ne_zero htrue
