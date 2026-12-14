import OMAReductions.R_Erdos86_erdos_86_R1

/-!
# Reduction `Erdos86.erdos_86.R1.H2.R3` of step `Erdos86.erdos_86.R1.H2`

Credit: `@ryan-t-mitchell`

Moonshot Phase A1 Lean upgrade from the **Model 3-Full** `viol=0` exact-global `Q₄`
certificate. Strengthens `R1.H2.R2` (`α₁ = 597071 / 1000000`, `δ ≥ 49 / 500`) by the
all-irrep stabilizer SOS bound

  `α₂ = 592594 / 1000000`

certified by an exact C verifier over all `42 655 632` `C₄`-free subgraphs of `Q₄`
with zero violators (SDP = exact global max = `0.5925937`). For `m = 2 000 000`,

  `α₂ · m + 1 ≤ (1/2 + δ) · (m + 1)`  ⇔  `δ ≥ 93 / 1000`.

Splits:
- `H1`: Model 3-Full `Q₄` SOS — every `C₄`-free `H ≤ Q_n` with `n ≥ 2 000 000` satisfies
  `e(H) < (592594 / 1000000) · n · 2^(n-1)`.
- `H2`: residual single-graph regimes below the new cutoff `δ < 93 / 1000`.
-/

open Filter SimpleGraph Finset
open scoped Classical BigOperators

namespace OMA.R_Erdos86_erdos_86_R1_H2_R3

/-- Model 3-Full exact-global `Q₄` SOS density bound (`α₂ = 592594 / 1000000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 ≤ n →
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      ¬ cycleGraph 4 ⊑ H →
      (H.edgeSet.ncard : ℝ) < (592594 / 1000000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)

/-- Residual open range below the improved gluing cutoff `δ < 93 / 1000`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 93 / 1000 → ∀ᶠ m : ℕ in atTop,
    ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin m → Bool), G ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = G) →
      (G.edgeSet.ncard : ℝ) < (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1.H2 := by
  intro hSos hRes δ hδ
  by_cases hbig : (93 / 1000 : ℝ) ≤ δ
  · refine ⟨2000000, fun L R hL hR hLfree hRfree _ _ => ?_⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun ⟨_, i⟩ => i.elim0, fun j => j.elim0, ?_⟩
    have hLlt : (L.edgeSet.ncard : ℝ) <
        (592594 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) :=
      hSos 2000000 le_rfl L hL hLfree
    have hRlt : (R.edgeSet.ncard : ℝ) <
        (592594 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) :=
      hSos 2000000 le_rfl R hR hRfree
    have h2pow : 2 * (2 : ℝ) ^ (2000000 - 1 : ℕ) = (2 : ℝ) ^ (2000000 : ℕ) := by
      rw [← pow_succ']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2000000 : ℕ) := by positivity
    have hsum : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) <
        (592594 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 : ℕ) := by
      have hadd := add_lt_add hLlt hRlt
      have hrhs :
          (592594 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) +
            (592594 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) =
          (592594 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 : ℕ) := by
        rw [← two_mul, ← mul_assoc, mul_comm 2, mul_assoc, mul_assoc, h2pow, ← mul_assoc]
      exact lt_of_lt_of_eq hadd hrhs
    have hcoef : (592594 / 1000000 : ℝ) * (2000000 : ℝ) + 1 ≤
        (1 / 2 + δ) * ((2000000 : ℝ) + 1) := by
      -- LHS = 1185189; at δ = 93/1000, RHS = (593/1000)·2000001 = 1186000.593.
      linarith
    have h1' : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ (2000000 : ℕ) ≤
        ((592594 / 1000000 : ℝ) * (2000000 : ℝ) + 1) * (2 : ℝ) ^ (2000000 : ℕ) := by
      rw [add_mul, one_mul]
      gcongr
    have h2' : ((592594 / 1000000 : ℝ) * (2000000 : ℝ) + 1) * (2 : ℝ) ^ (2000000 : ℕ) ≤
        (1 / 2 + δ) * ((2000000 : ℝ) + 1) * (2 : ℝ) ^ (2000000 : ℕ) :=
      mul_le_mul_of_nonneg_right hcoef h2pos.le
    push_cast
    simpa [add_zero] using le_trans h1' h2'
  · push Not at hbig
    set ε : ℝ := (99 / 100 : ℝ) * δ
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    have hεlt : ε < 93 / 1000 := by dsimp only [ε]; linarith
    have hgap : 0 < δ - ε := by dsimp only [ε]; linarith
    obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / (2 * (δ - ε)))
    have hM0_ev : ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ (δ - ε) * (m : ℝ) := by
      filter_upwards [eventually_ge_atTop M0] with m hm
      have hmR : (M0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / (2 * (δ - ε)) < (m : ℝ) := lt_of_lt_of_le hM0 hmR
      have h2 : 1 < (m : ℝ) * (2 * (δ - ε)) := (div_lt_iff₀ (by positivity)).mp h1
      linarith
    obtain ⟨m, hm1, hmM, hmcap⟩ :=
      ((eventually_ge_atTop 1).and (hM0_ev.and (hRes ε hεpos hεlt))).exists
    refine ⟨m, fun L R hL hR hLfree hRfree hLmax hRmax => ?_⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun ⟨_, i⟩ => i.elim0, fun j => j.elim0, ?_⟩
    have hLlt := hmcap L hL hLfree hLmax
    have hRlt := hmcap R hR hRfree hRmax
    have h2pow : 2 * (2 : ℝ) ^ (m - 1 : ℕ) = (2 : ℝ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsum : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) <
        (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ m := by
      have hadd := add_lt_add hLlt hRlt
      have hrhs : (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ) +
          (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ) =
          (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ m := by
        rw [← h2pow]; ring
      linarith
    have hcoef : (1 / 2 + ε) * (m : ℝ) + 1 ≤ (1 / 2 + δ) * ((m : ℝ) + 1) := by
      nlinarith only [hmM, hδ]
    have hmul : ((1 / 2 + ε) * (m : ℝ) + 1) * (2 : ℝ) ^ m ≤
        ((1 / 2 + δ) * ((m : ℝ) + 1)) * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hcoef h2pos.le
    push_cast
    linarith

end OMA.R_Erdos86_erdos_86_R1_H2_R3
