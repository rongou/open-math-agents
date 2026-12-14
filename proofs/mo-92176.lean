import OMAStatements.S_mo_92176
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm

open OMA.S_mo_92176

private def leaves {m : ℕ} : {R : ℕ} → ParallelTree m R → Finset (Equiv.Perm (Fin (2 * m)))
  | 0, .leaf out => {out}
  | _ + 1, .node _ next => Finset.univ.biUnion (fun b : Fin m → Bool => leaves (next b))

private lemma evalTree_mem_leaves {m : ℕ} :
    ∀ {R : ℕ} (T : ParallelTree m R) (σ : Equiv.Perm (Fin (2 * m))),
      evalTree T σ ∈ leaves T
  | 0, .leaf out, _ => Finset.mem_singleton_self out
  | _ + 1, .node pairs next, σ => by
      simp only [evalTree, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨_, evalTree_mem_leaves _ σ⟩

private lemma card_leaves_le {m : ℕ} :
    ∀ {R : ℕ} (T : ParallelTree m R), (leaves T).card ≤ 2 ^ (m * R)
  | 0, .leaf out => by simp [leaves]
  | R + 1, .node _ next => by
      calc
        (leaves (.node _ next)).card
          ≤ ∑ b : Fin m → Bool, (leaves (next b)).card := by
            simp only [leaves]
            exact Finset.card_biUnion_le
        _ ≤ ∑ _b : Fin m → Bool, 2 ^ (m * R) :=
            Finset.sum_le_sum (fun b _ => card_leaves_le (next b))
        _ = (Fintype.card (Fin m → Bool)) * 2 ^ (m * R) := by simp
        _ = 2 ^ m * 2 ^ (m * R) := by simp
        _ = 2 ^ (m * (R + 1)) := by rw [← pow_add, Nat.mul_succ, Nat.add_comm]

private lemma factorial_le_two_pow (m R : ℕ) (T : ParallelTree m R)
    (hsort : ∀ σ : Equiv.Perm (Fin (2 * m)), evalTree T σ = σ) :
    (2 * m).factorial ≤ 2 ^ (m * R) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (2 * m)))) ⊆ leaves T := by
    intro σ _
    rw [← hsort σ]
    exact evalTree_mem_leaves T σ
  calc
    (2 * m).factorial = Fintype.card (Equiv.Perm (Fin (2 * m))) := by
        rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Finset.univ : Finset (Equiv.Perm (Fin (2 * m)))).card := rfl
    _ ≤ (leaves T).card := Finset.card_le_card huniv
    _ ≤ 2 ^ (m * R) := card_leaves_le T

private lemma stirling_lower (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp_pos : (0 : ℝ) < Real.exp (n : ℝ) := Real.exp_pos _
  have hpow : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, hpow, div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_92176.main := by
  refine ⟨factorial_le_two_pow, stirling_lower, ?_⟩
  intro m R T hm hsort
  have hfac_le : ((2 * m).factorial : ℝ) ≤ ((2 ^ (m * R) : ℕ) : ℝ) := by
    exact_mod_cast factorial_le_two_pow m R T hsort
  have hstirl : ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) ≤ ((2 * m).factorial : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using stirling_lower (2 * m)
  have hle : ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) ≤ (2 : ℝ) ^ (m * R) := by
    have h1 := le_trans hstirl hfac_le
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbase_pos : (0 : ℝ) < (2 * (m : ℝ)) / Real.exp 1 := div_pos (by linarith) (Real.exp_pos 1)
  have hlog := Real.log_le_log (pow_pos hbase_pos (2 * m)) hle
  rw [Real.log_pow, Real.log_pow, Real.log_div (by linarith) (ne_of_gt (Real.exp_pos 1)),
    Real.log_exp] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_log2_pos : 0 < (m : ℝ) * Real.log 2 := mul_pos hm_pos hlog2_pos
  have hlog' : (2 * (m : ℝ)) * (Real.log (2 * (m : ℝ)) - 1) ≤ ((m : ℝ) * (R : ℝ)) * Real.log 2 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hlog
  have hdiv : (2 * (m : ℝ) * (Real.log (2 * (m : ℝ)) - 1)) / ((m : ℝ) * Real.log 2) ≤ (R : ℝ) := by
    rw [div_le_iff₀ hm_log2_pos]
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hsimp : (2 * (m : ℝ) * (Real.log (2 * (m : ℝ)) - 1)) / ((m : ℝ) * Real.log 2) =
      2 * (Real.log (2 * (m : ℝ)) / Real.log 2) - 2 / Real.log 2 := by
    field_simp [hm_ne, hlog2_ne]
  linarith
