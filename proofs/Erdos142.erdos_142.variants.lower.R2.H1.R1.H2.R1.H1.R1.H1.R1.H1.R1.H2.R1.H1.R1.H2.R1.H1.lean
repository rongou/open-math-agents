import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Copied from the accepted proof of step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.

open Real MvPolynomial Set
open scoped NNReal BigOperators
theorem R1Mean.kernel_range : ∀ d : ℕ, ∀ (P : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ),
 (∀ x, φ x ∈ Icc 0 1) → (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) →
 (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le)))) ∈ Icc 0 1 := by
  classical
  intro d P φ hφ hsupport
  let res := fun (z : Fin d → ℤ) i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le))
  change (∑' z, φ (res z)) ∈ Icc 0 1
  by_cases hit : ∃ b, φ (res b) ≠ 0
  · obtain ⟨b,hb⟩ := hit
    have unique (c : Fin d → ℤ) (hc : φ (res c) ≠ 0) : c = b := by
      have hall (n : ℕ) : ∀ i : Fin d, i.val = n → c i = b i := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro i hi
          have hprefix : (fun j : Fin i.val => c (j.castLE i.isLt.le)) =
              (fun j => b (j.castLE i.isLt.le)) := by
            funext j
            exact ih j.val (hi ▸ j.isLt) _ rfl
          have heq : ((c i-b i : ℤ):ℝ) = res c i-res b i := by
            dsimp only [res]; rw [hprefix,Int.cast_sub]; ring
          have hgap : |((c i-b i:ℤ):ℝ)| < 1 := by
            rw [heq]
            exact (abs_sub _ _).trans_lt ((add_le_add (hsupport _ hc i) (hsupport _ hb i)).trans_lt (by norm_num))
          have hl : (-1:ℤ) < c i-b i := by exact_mod_cast (abs_lt.mp hgap).1
          have hr : c i-b i < (1:ℤ) := by exact_mod_cast (abs_lt.mp hgap).2
          omega
      exact funext fun i => hall i.val i rfl
    rw [tsum_eq_single b (fun c hc => by by_contra hz; exact hc (unique c hz))]
    exact hφ _
  · have zero : ∀ z, φ (res z) = 0 := by simpa using hit
    simp only [zero,tsum_zero]
    exact ⟨le_rfl,zero_le_one⟩


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro k hk patch r U g hg N f x a score
  obtain ⟨w,P,φ,L,hmo,hw,hP,hφ,hz,hL,hcost,hval⟩ := hg
  have bounds (i : ℕ) : g i ∈ Icc (0:ℝ) 1 := by
    rw [hval]
    exact R1Mean.kernel_range r (fun j z => aeval (Sum.elim (fun _ => (i:ℝ)) (fun t : Fin j.val => (z t:ℝ))) (P j)) φ hφ hz
  let μ := 𝔼 i : Fin N, f i.val
  let γ := 𝔼 i : Fin N, g i.val
  have hγ : 0 ≤ γ := Finset.expect_nonneg (fun i _ => (bounds i.val).1)
  have hγ1 : γ ≤ 1 := by
    by_cases hn : N=0
    · subst N; simp [γ]
    have : Nonempty (Fin N) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
    calc γ ≤ 𝔼 _i : Fin N, (1:ℝ) := Finset.expect_le_expect fun i _ => (bounds i.val).2
         _ = 1 := Fintype.expect_const _
  have he : exp (-(x+1)) ≤ exp (-x)/2 := by
    rw [show -(x+1) = -x-1 by ring, exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  by_cases m : a+exp (-(x+1)) ≤ μ
  · exact Or.inl m
  right
  have prod : (μ-a)*γ ≤ exp (-x)/2 := by
    by_cases h : 0 ≤ μ-a
    · exact (mul_le_of_le_one_right h hγ1).trans (by linarith [lt_of_not_ge m])
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hγ).trans (by positivity)
  have eqn : (𝔼 i : Fin N, (f i.val-a)*g i.val) =
      (𝔼 i : Fin N, (f i.val-μ)*g i.val)+(μ-a)*γ := by
    dsimp only [γ]
    rw [Finset.mul_expect, ← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro i hi; ring
  change exp (-x)/2 ≤ 𝔼 i : Fin N, (f i.val-μ)*g i.val
  linarith
