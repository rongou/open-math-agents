import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1

/-! A density increment reduction for long corners. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1

open Filter Real

/-- A sparse set missing the pattern has an increment on a smaller homothetic
grid. Doubling the density pays for a loss of half the sixth power of the log. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
    S ⊆ (Finset.Icc 1 (2*N)).product (Finset.Icc 1 (2*N)) →
    (S.card : ℝ) < (N : ℝ)^2 →
    (N : ℝ)^2 < S.card * log (N : ℝ)^6 →
    (¬ ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m,
      (x+i*d,y) ∈ S ∧ (x,y+i*d) ∈ S) →
    ∃ M a b q : ℕ, 0 < M ∧ M < N ∧ 0 < q ∧
      log (N : ℝ)^6 ≤ 2 * log (M : ℝ)^6 ∧
      ∃ T : Finset (ℕ × ℕ),
        T ⊆ (Finset.Icc 1 (2*M)).product (Finset.Icc 1 (2*M)) ∧
        (∀ p ∈ T, (a+q*p.1,b+q*p.2) ∈ S) ∧
        2 * S.card * (M : ℝ)^2 ≤ T.card * (N : ℝ)^2

/-- Fixed positive density, with no quantitative dependence on arm length. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
    S ⊆ (Finset.Icc 1 (2*N)).product (Finset.Icc 1 (2*N)) →
    (N : ℝ)^2 ≤ S.card →
    ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m, (x+i*d,y) ∈ S ∧ (x,y+i*d) ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1.H1 := by
  intro inc dense m hm
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((inc m hm).and (dense m hm))
  let B : ℝ := 1 + 4 * (K : ℝ)^6
  have hB : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ (K : ℝ)^6 by positivity]
  have bound (N : ℕ) (S : Finset (ℕ × ℕ))
      (hs : S ⊆ (Finset.Icc 1 (2*N)).product (Finset.Icc 1 (2*N)))
      (hf : ¬ ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m,
        (x+i*d,y) ∈ S ∧ (x,y+i*d) ∈ S) :
      (S.card : ℝ) * log (N : ℝ)^6 ≤ B * (N : ℝ)^2 := by
    induction N using Nat.strong_induction_on generalizing S with
    | h N ih =>
      have hc := Finset.card_le_card hs
      simp [Finset.card_product, Nat.card_Icc] at hc
      by_cases small : N < K
      · have hcard : (S.card : ℝ) ≤ (2 * N : ℝ) * (2 * N : ℝ) := by exact_mod_cast hc
        have hl : |log (N : ℝ)| ≤ K := by
          cases N with
          | zero => simp
          | succ n =>
            rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n))]
            exact (Real.log_le_self (by positivity)).trans (by exact_mod_cast small.le)
        have hp := pow_le_pow_left₀ (abs_nonneg _) hl 6
        rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ log (N : ℝ)^6)] at hp
        have hh := mul_le_mul hcard hp (by positivity) (by positivity)
        dsimp [B]
        nlinarith [hh, sq_nonneg (N : ℝ)]
      have ⟨hi, hd⟩ := hK N (by omega)
      have hlow := lt_of_not_ge (fun h => hf (hd S hs h))
      by_contra! bad
      have big := (show (N : ℝ)^2 ≤ B * (N : ℝ)^2 by
        simpa using mul_le_mul_of_nonneg_right hB (sq_nonneg (N : ℝ))).trans_lt bad
      obtain ⟨M,a,b,q,hM,hmn,hq,hlog,T,ht,hemb,hgain⟩ := hi S hs hlow big hf
      have htfree : ¬ ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m,
          (x+i*d,y) ∈ T ∧ (x,y+i*d) ∈ T := by
        rintro ⟨x,y,d,hd',h⟩
        apply hf
        refine ⟨a+q*x,b+q*y,q*d,Nat.mul_pos hq hd',?_⟩
        intro i hix
        simpa [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc] using
          And.intro (hemb _ (h i hix).1) (hemb _ (h i hix).2)
      have upper := ih M hmn T ht htfree
      have hprod := mul_le_mul hgain hlog (by positivity) (by positivity)
      have hu := mul_le_mul_of_nonneg_right upper (sq_nonneg (N : ℝ))
      have hb := mul_lt_mul_of_pos_right bad (by positivity : 0 < (M : ℝ)^2)
      nlinarith only [hprod, hu, hb]
  have hev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop B)
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with N hlog hn
  change B ≤ log (N : ℝ) at hlog
  intro S hs big
  by_contra hf
  have h := bound N S hs hf
  have hh := mul_lt_mul_of_pos_right big (by linarith : 0 < log (N : ℝ))
  have hh' := mul_le_mul_of_nonneg_right hlog (sq_nonneg (N : ℝ))
  nlinarith only [h, hh, hh']

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1
