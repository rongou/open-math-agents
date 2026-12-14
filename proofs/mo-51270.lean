import OMAStatements.S_mo_51270

-- Problem: finite and cofinite supports in ℓ² (MathOverflow 51270)
-- Credit: @yhay81
-- Disproof: every singleton is a support, so every `lp.single 2 n 1` lies in `V`; `V` is closed
-- and `lp.hasSum_single` puts every vector of `ℓ²` in `V`, including one supported on the evens.

namespace OMA.P51270

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

noncomputable def g : ℕ → ℝ := fun n => if Even n then (1 / 2 : ℝ) ^ n else 0

lemma g_mem : Memℓp g 2 := by
  apply memℓp_gen
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
  unfold g
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) = (1 / 4 : ℝ) ^ n := by
      rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
  · simp

lemma supp_g : Function.support g = {n | Even n} := by
  ext n
  simp [g]

lemma not_fin : ¬ (({n : ℕ | Even n} : Set ℕ).Finite ∨ ({n : ℕ | Even n} : Set ℕ)ᶜ.Finite) := by
  rintro (h | h)
  · refine Set.infinite_of_forall_exists_gt (fun a => ⟨2 * a + 2, ?_, by omega⟩) h
    exact ⟨a + 1, by ring⟩
  · have : ({n : ℕ | Even n} : Set ℕ)ᶜ = {n | Odd n} := by
      ext n; simp
    rw [this] at h
    refine Set.infinite_of_forall_exists_gt (fun a => ⟨2 * a + 1, ?_, by omega⟩) h
    exact ⟨a, rfl⟩

theorem disp : ¬ ∃ V : Submodule ℝ L2, IsClosed (V : Set L2) ∧
    {A : Set ℕ | ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A} =
      {A : Set ℕ | A.Finite ∨ Aᶜ.Finite} := by
  rintro ⟨V, hV, hS⟩
  have hsingle : ∀ n : ℕ, lp.single 2 n (1 : ℝ) ∈ V := by
    intro n
    have : ({n} : Set ℕ) ∈ {A : Set ℕ | A.Finite ∨ Aᶜ.Finite} := Or.inl (Set.finite_singleton n)
    rw [← hS] at this
    obtain ⟨v, hv, hsupp⟩ := this
    have hvn : (v : ℕ → ℝ) n ≠ 0 := by
      have : n ∈ Function.support (v : ℕ → ℝ) := by rw [hsupp]; rfl
      exact this
    have hv' : v = lp.single 2 n ((v : ℕ → ℝ) n) := by
      ext m
      rw [lp.single_apply]
      by_cases hm : m = n
      · subst hm; simp
      · rw [Pi.single_eq_of_ne hm]
        by_contra hne
        have : m ∈ Function.support (v : ℕ → ℝ) := hne
        rw [hsupp] at this
        exact hm this
    have key : (lp.single 2 n (1 : ℝ) : L2) =
        ((v : ℕ → ℝ) n)⁻¹ • (lp.single 2 n ((v : ℕ → ℝ) n) : L2) := by
      rw [← lp.single_smul, smul_eq_mul, inv_mul_cancel₀ hvn]
    rw [key, ← hv']
    exact V.smul_mem _ hv
  have hall : ∀ f : L2, f ∈ V := by
    intro f
    have hs := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) f
    refine hV.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
    refine V.sum_mem fun i _ => ?_
    have : (lp.single 2 i ((f : ℕ → ℝ) i) : L2) = ((f : ℕ → ℝ) i) • (lp.single 2 i (1 : ℝ) : L2) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact V.smul_mem _ (hsingle i)
  have hmem : ({n : ℕ | Even n} : Set ℕ) ∈
      {A : Set ℕ | ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A} :=
    ⟨⟨g, g_mem⟩, hall _, supp_g⟩
  rw [hS] at hmem
  exact not_fin hmem

end OMA.P51270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51270.main) := OMA.P51270.disp
