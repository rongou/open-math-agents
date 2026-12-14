import OMAReductions.R_LatinSquare_growthRateZn_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LatinSquare.growthRateZn.lean (author @frank-embleton)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_LatinSquare_growthRateZn), followed by this step's proof.


-- Source: reductions/LatinSquare.growthRateZn.R1.lean
section

-- Credit: @marcusbuffett
namespace OMA.R_LatinSquare_growthRateZn_R1
open LatinSquare Real Filter
open scoped Topology

/-- Eberhard–Manners–Mrazović's enumeration of transversals in odd cyclic groups. -/
def H1 : Prop := Tendsto (fun k : ℕ ↦ let n := 2*k+1; (z n : ℝ) / ((n.factorial : ℝ)^2 / (n : ℝ)^(n-1))) atTop (𝓝 (exp (-(1/2))))

/-- The logarithm of the factorial normalization, divided by the order, tends to minus one. -/
def H2 : Prop := Tendsto (fun n : ℕ ↦ (log (n.factorial : ℝ) -
  ((n : ℝ)-1)*log n) / n) atTop (𝓝 (-1))

theorem main : H1 → H2 → type_of% @LatinSquare.growthRateZn := by
  intro count stirling
  let n (k : ℕ) := 2*k+1
  let q (k : ℕ) := (z (n k) : ℝ) / (((n k).factorial : ℝ)^2 / (n k : ℝ)^(n k-1))
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 (fun m ↦ ?_)
    filter_upwards [eventually_ge_atTop m] with k hk
    dsimp [n]
    omega
  have hNr : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq : Tendsto q atTop (𝓝 (exp (-(1/2)))) := count
  have small := (hq.log (exp_pos _).ne').div_atTop hNr
  have sum := (stirling.comp hn).add small
  rw [add_zero] at sum
  apply sum.congr'
  filter_upwards [hq.eventually (lt_mem_nhds (exp_pos _))] with k hpos
  have hn1 : 1 ≤ n k := by dsimp [n]; omega
  have hnr : (0 : ℝ) < n k := by exact_mod_cast hn1
  have fpos : (0 : ℝ) < (n k).factorial := by positivity
  have zpos : (0 : ℝ) < z (n k) := by
    dsimp [q] at hpos
    exact (div_pos_iff_of_pos_right (by positivity)).mp hpos
  change (log ((n k).factorial : ℝ) - ((n k : ℝ)-1) * log (n k)) / (n k) +
    log (q k) / (n k) = 1 / (2 * (k : ℝ) + 1) * log ((z (n k) : ℝ) / (n k).factorial)
  have castN : (n k : ℝ) = 2*(k : ℝ)+1 := by simp [n]
  rw [← castN]
  simp (disch := positivity) only [q,Real.log_div,Real.log_pow, Nat.cast_sub hn1,
    Nat.cast_one,Nat.cast_ofNat]
  ring

end OMA.R_LatinSquare_growthRateZn_R1

end

-- Source: reductions/LatinSquare.growthRateZn.R1.H1.R1.lean
section

-- Reduction LatinSquare.growthRateZn.R1.H1.R1 of LatinSquare.growthRateZn.R1.H1
-- Credit: @Narden91

/-!
# Eberhard-Manners-Mrazović Fourier Circle-Method Reduction for Cyclic Latin Square Transversals

This reduction proves `OMA.R_LatinSquare_growthRateZn_R1.H1` (the asymptotic transversal count
`z(2k + 1) ~ exp(-1/2) * n!^2 / n^(n - 1)` for the Cayley table of `ℤ / nℤ`, `n = 2k + 1`)
by formalizing the exact discrete Fourier circle method of Eberhard, Manners, and Mrazović
(*Additive triples of bijections, or the toroidal semiqueens problem*, J. Eur. Math. Soc. 21
(2019), 441-463, `arXiv:1510.05987`).

For each odd `n = 2k + 1` and character `r : Fin n → ZMod n`, let
`F_n(r) = ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, exp(2πi (r i * (π i).val) / n)`
be the Fourier coefficient of the set of permutations in `(ZMod n)^n`.

Inside `main`, we prove completely unconditionally:
1. **Additive-triple bijection (`card_additive_triples_eq`):** multiplying `LatinSquare.z n` by `n!`
   gives the exact count of triples `(π₁, π₂, π₃) ∈ (Equiv.Perm (Fin n))³` satisfying
   `∀ i, π₁ i + π₂ i = π₃ i` in `Fin n`.
2. **Additive character orthogonality on `ZMod n` (`sum_exp_zmod_mul`):** for every `n > 0`
   (no primality assumption needed), `∑_{x : ZMod n} e_n(x * d) = if d = 0 then n else 0`.
3. **Exact Fourier third-moment identity (`fourier_third_moment_eq`):**
   `∑_{r : Fin n → ZMod n} F_n(r)^2 * conj(F_n(r)) = n^n * n! * z(n)`.
4. **Major/minor arc splitting and normalization:** partitioning characters `r : Fin n → ZMod n`
   by defect count `∃ c : ZMod n, #{i : r i ≠ c} ≤ Nat.log 2 n` into major arcs (`H1`) and minor
   arcs (`H2`), normalizing by `n * (n!)^3`, and taking real parts yields the target limit.

The reduction cleanly isolates the two analytic milestones of Eberhard-Manners-Mrazović (2019):
* `H1` (major-arc main term): the normalized sum over characters with at most `Nat.log 2 n`
  deviations from a constant value converges to `exp(-1/2)`.
* `H2` (minor-arc cancellation): the normalized sum over the remaining high-defect characters
  converges to `0`.
-/

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1

open Filter
open scoped Topology BigOperators

/-- Eberhard-Manners-Mrazović major-arc evaluation: for odd `n = 2k + 1`, the normalized Fourier
third moment summed over characters `r : Fin n → ZMod n` differing from some constant `c : ZMod n`
in at most `Nat.log 2 n` coordinates converges to `exp(-1/2)`. -/
def H1 : Prop :=
  Tendsto
    (fun k : ℕ =>
      let n : ℕ := 2 * k + 1
      let F : (Fin n → ZMod n) → ℂ := fun r =>
        ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
          Complex.exp (2 * Real.pi * Complex.I *
            (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
      (∑ r ∈ (Finset.univ : Finset (Fin n → ZMod n)).filter
          (fun r => ∃ c : ZMod n,
            ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
        F r ^ 2 * starRingEnd ℂ (F r)) /
        ((n : ℂ) * (n.factorial : ℂ) ^ 3))
    atTop (𝓝 ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ))

/-- Eberhard-Manners-Mrazović minor-arc cancellation: for odd `n = 2k + 1`, the normalized Fourier
third moment summed over characters `r : Fin n → ZMod n` differing from every constant `c : ZMod n`
in strictly more than `Nat.log 2 n` coordinates converges to `0`. -/
def H2 : Prop :=
  Tendsto
    (fun k : ℕ =>
      let n : ℕ := 2 * k + 1
      let F : (Fin n → ZMod n) → ℂ := fun r =>
        ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
          Complex.exp (2 * Real.pi * Complex.I *
            (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
      (∑ r ∈ (Finset.univ : Finset (Fin n → ZMod n)).filter
          (fun r => ¬ ∃ c : ZMod n,
            ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
        F r ^ 2 * starRingEnd ℂ (F r)) /
        ((n : ℂ) * (n.factorial : ℂ) ^ 3))
    atTop (𝓝 (0 : ℂ))

section Proof

private lemma card_additive_triples_eq (n : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
        (fun t => ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i)).card =
      n.factorial * LatinSquare.z n := by
  have hL : LatinSquare.z n =
      Fintype.card {σ : Fin n → Fin n //
        Function.Injective σ ∧ Function.Injective (fun i : Fin n => i + σ i)} := by
    unfold LatinSquare.z numTransversals
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    simp [IsTransversal, Matrix.of_apply]
  have hT : ((Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
        (fun t => ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i)).card =
      Fintype.card {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i} := by
    rw [Fintype.card_subtype]
  rw [hT, hL]
  have heq :
      (Equiv.Perm (Fin n) ×
        {σ : Fin n → Fin n //
          Function.Injective σ ∧ Function.Injective (fun i : Fin n => i + σ i)}) ≃
      {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i} :=
    { toFun := fun ⟨π₁, ⟨σ, hσ, hsum⟩⟩ =>
        let eσ : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
        let eτ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective (fun i : Fin n => i + σ i) (Finite.injective_iff_bijective.mp hsum)
        ⟨(π₁, π₁.trans eσ, π₁.trans eτ), fun i => by
          change π₁ i + σ (π₁ i) = π₁ i + σ (π₁ i)
          rfl⟩
      invFun := fun ⟨⟨π₁, π₂, π₃⟩, h⟩ =>
        ⟨π₁, ⟨fun j => π₂ (π₁.symm j),
          π₂.injective.comp π₁.symm.injective,
          by
            have hfun : (fun j : Fin n => j + π₂ (π₁.symm j)) = fun j => π₃ (π₁.symm j) := by
              funext j
              have hj := h (π₁.symm j)
              simpa using hj
            rw [hfun]
            exact π₃.injective.comp π₁.symm.injective⟩⟩
      left_inv := fun ⟨π₁, ⟨σ, hσ, hsum⟩⟩ => by
        ext i
        · rfl
        · simp [Equiv.trans_apply, Equiv.ofBijective_apply]
      right_inv := fun ⟨⟨π₁, π₂, π₃⟩, h⟩ => by
        apply Subtype.ext
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · apply Equiv.ext
          intro i
          simp [Equiv.trans_apply, Equiv.ofBijective_apply]
        · apply Equiv.ext
          intro i
          simpa [Equiv.trans_apply, Equiv.ofBijective_apply] using h i }
  rw [← Fintype.card_congr heq, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

private lemma exp_zmod_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← Complex.exp_add]
  have hval : (a + b).val + n * ((a.val + b.val) / n) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) n
  set q : ℕ := (a.val + b.val) / n
  have hvalC : (((a + b).val : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
    exact_mod_cast hval
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((n : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ) -
          (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ) +
            2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ))
          = 2 * Real.pi * Complex.I * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) / (n : ℂ) := by
              ring
      _ = 2 * Real.pi * Complex.I * (-((n : ℂ) * (q : ℂ))) / (n : ℂ) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hn]
  have hexp_eq :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ) =
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ)) +
        (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hdiff
  have hq_exp : Complex.exp ((-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [← Int.cast_neg]
    exact Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ))
  rw [hexp_eq, Complex.exp_add, hq_exp, mul_one]

private lemma exp_zmod_conj {n : ℕ} [NeZero n] (a : ZMod n) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (n : ℂ)) := by
  have h1 :
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) = 1 := by
    rw [← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) =
          -(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 :
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) = 1 := by
    rw [← exp_zmod_add (-a) a, neg_add_cancel]
    simp
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma exp_zmod_ne_one {n : ℕ} [NeZero n] {d : ZMod n} (hd : d ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hrat : ((d.val : ℕ) : ℂ) / (n : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      2 * Real.pi * Complex.I * (((d.val : ℕ) : ℂ) / (n : ℂ))
          = 2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hmul : ((d.val : ℕ) : ℂ) = (k : ℂ) * (n : ℂ) := (div_eq_iff hn).mp hrat
  have hmulZ : (d.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hmul
  have hlt : d.val < n := ZMod.val_lt d
  have hpos : 0 < d.val := by
    by_contra h0
    have hz : d.val = 0 := by omega
    exact hd ((ZMod.val_eq_zero d).mp hz)
  have hk_lt : k < 1 := by nlinarith
  have hk_gt : 0 < k := by nlinarith
  omega

private lemma sum_exp_zmod_mul {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n,
        Complex.exp (2 * Real.pi * Complex.I * (((x * d).val : ℕ) : ℂ) / (n : ℂ))) =
      if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [ZMod.card]
  · rw [if_neg hd]
    set S : ℂ :=
      ∑ x : ZMod n,
        Complex.exp (2 * Real.pi * Complex.I * (((x * d).val : ℕ) : ℂ) / (n : ℂ))
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ))
    have hζ : ζ ≠ 1 := exp_zmod_ne_one hd
    have hmul : ζ * S = S := by
      dsimp [S, ζ]
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod n,
          Complex.exp (2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * d).val : ℕ) : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((((x + 1) * d).val : ℕ) : ℂ) / (n : ℂ)) := by
        intro x
        rw [← exp_zmod_add d (x * d)]
        have harg : d + x * d = (x + 1) * d := by ring
        rw [harg]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
        (fun y : ZMod n =>
          Complex.exp (2 * Real.pi * Complex.I * (((y * d).val : ℕ) : ℂ) / (n : ℂ)))
    have hzero : (ζ - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ)

private lemma sum_prod_exp_zmod {n : ℕ} [NeZero n] (g : Fin n → ZMod n) :
    (∑ r : Fin n → ZMod n, ∏ i : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (((r i * g i).val : ℕ) : ℂ) / (n : ℂ))) =
      if ∀ i : Fin n, g i = 0 then (n : ℂ) ^ n else 0 := by
  rw [← Fintype.prod_sum (fun i x =>
    Complex.exp (2 * Real.pi * Complex.I * (((x * g i).val : ℕ) : ℂ) / (n : ℂ)))]
  simp_rw [sum_exp_zmod_mul]
  by_cases hg : ∀ i : Fin n, g i = 0
  · rw [if_pos hg]
    simp [hg]
  · rw [if_neg hg]
    push Not at hg
    obtain ⟨i₀, hi₀⟩ := hg
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

private lemma fin_add_eq_iff_zmod {n : ℕ} [NeZero n] (a b c : Fin n) :
    ((a.val : ZMod n) + (b.val : ZMod n) + -(c.val : ZMod n) = 0) ↔ a + b = c := by
  have hcast : (((a + b : Fin n).val : ℕ) : ZMod n) = (a.val : ZMod n) + (b.val : ZMod n) := by
    rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  rw [← hcast, add_neg_eq_zero]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (a + b).isLt, ZMod.val_natCast_of_lt c.isLt] at hv
    exact Fin.ext hv
  · intro h
    rw [h]

private lemma fourier_third_moment_eq (n : ℕ) [NeZero n] :
    (∑ r : Fin n → ZMod n,
        (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ)))) =
      (n : ℂ) ^ n * (n.factorial : ℂ) * (LatinSquare.z n : ℂ) := by
  let w : (Fin n → ZMod n) → Equiv.Perm (Fin n) → ℂ := fun r π =>
    ∏ i : Fin n,
      Complex.exp (2 * Real.pi * Complex.I *
        (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
  have hterm : ∀ r : Fin n → ZMod n,
      (∑ π : Equiv.Perm (Fin n), w r π) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), w r π) =
        ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * (((t.1 i).val : ZMod n) + ((t.2.1 i).val : ZMod n) +
                -((t.2.2 i).val : ZMod n))).val : ℕ) : ℂ) / (n : ℂ)) := by
    intro r
    rw [sq, map_sum]
    have hconj_w : ∀ π : Equiv.Perm (Fin n),
        starRingEnd ℂ (w r π) =
          ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * -((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ)) := by
      intro π
      dsimp [w]
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [exp_zmod_conj, mul_neg]
    have hexpand :
        (∑ π : Equiv.Perm (Fin n), w r π) * (∑ π : Equiv.Perm (Fin n), w r π) *
            (∑ π : Equiv.Perm (Fin n), starRingEnd ℂ (w r π)) =
          ∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n), ∑ π₃ : Equiv.Perm (Fin n),
            w r π₁ * w r π₂ * starRingEnd ℂ (w r π₃) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun π₁ _ => ?_
      have hinner : w r π₁ * (∑ π₂ : Equiv.Perm (Fin n), w r π₂) =
          ∑ π₂ : Equiv.Perm (Fin n), w r π₁ * w r π₂ := Finset.mul_sum _ _ _
      rw [hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun π₂ _ => Finset.mul_sum _ _ _
    rw [hexpand, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_congr rfl fun π₂ _ =>
      Finset.sum_congr rfl fun π₃ _ => ?_
    rw [hconj_w]
    dsimp [w]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_zmod_add, ← exp_zmod_add]
    have harg :
        r i * ((π₁ i).val : ZMod n) + r i * ((π₂ i).val : ZMod n) +
            r i * -((π₃ i).val : ZMod n) =
          r i * (((π₁ i).val : ZMod n) + ((π₂ i).val : ZMod n) + -((π₃ i).val : ZMod n)) := by
      ring
    rw [harg]
  change (∑ r : Fin n → ZMod n,
    (∑ π : Equiv.Perm (Fin n), w r π) ^ 2 * starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), w r π)) = _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [sum_prod_exp_zmod]
  have hiff : ∀ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (∀ i : Fin n, ((t.1 i).val : ZMod n) + ((t.2.1 i).val : ZMod n) +
          -((t.2.2 i).val : ZMod n) = 0) ↔
        (∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i) := fun t =>
    forall_congr' fun i => fin_add_eq_iff_zmod (t.1 i) (t.2.1 i) (t.2.2 i)
  simp_rw [hiff]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_additive_triples_eq n]
  push_cast
  ring

end Proof

theorem main : H1 → H2 → OMA.R_LatinSquare_growthRateZn_R1.H1 := by
  intro h1 h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hsum
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun k => ?_
  dsimp only [Function.comp_apply]
  set n : ℕ := 2 * k + 1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → ZMod n)))
      (p := fun r : Fin n → ZMod n =>
        ∃ c : ZMod n,
          ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n)
      (f := fun r : Fin n → ZMod n =>
        (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))))
  rw [← add_div, hsplit, fourier_third_moment_eq n]
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (n : ℂ) ^ n = (n : ℂ) * (n : ℂ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn_pos]
  have hval :
      ((n : ℂ) ^ n * (n.factorial : ℂ) * (LatinSquare.z n : ℂ)) /
          ((n : ℂ) * (n.factorial : ℂ) ^ 3) =
        (((LatinSquare.z n : ℝ) /
            ((n.factorial : ℝ) ^ 2 / (n : ℝ) ^ (n - 1)) : ℝ) : ℂ) := by
    rw [hpow]
    push_cast
    field_simp [hn_ne, hfac_ne]
  rw [hval, Complex.ofReal_re]

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1

end

-- Source: proofs/LatinSquare.growthRateZn.R1.H2.lean
section

-- Step LatinSquare.growthRateZn.R1.H2
-- Credit: @caa1982

open Real Filter
open scoped Topology

theorem OMA.latinGrowthStirling : OMA.R_LatinSquare_growthRateZn_R1.H2 := by
  have hst : Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlogst : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) :=
    (hst.log (Real.sqrt_pos.mpr Real.pi_pos).ne').div_atTop tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => (Real.log 2 / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun n : ℕ =>
      -1 + Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
        (Real.log 2 / 2) / (n : ℝ) + (3 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-1)) := by
    simpa using (((tendsto_const_nhds (x := (-1 : ℝ))).add hlogst).add hconst).add
      (hlogn.const_mul (3 / 2 : ℝ))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    rw [Stirling.stirlingSeq]
    positivity
  have hfac_eq : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp [hden]
  have hlog_fac : Real.log (n.factorial : ℝ) =
      Real.log (Stirling.stirlingSeq n) + (Real.log 2 + Real.log (n : ℝ)) / 2 +
        (n : ℝ) * (Real.log (n : ℝ) - 1) := by
    rw [hfac_eq, Real.log_mul hst_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hn_pos.ne',
      Real.log_pow, Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog_fac]
  field_simp [hn_pos.ne']
  ring

end

-- Source: proofs/LatinSquare.growthRateZn.R1.H1.R1.H1.lean
-- Credit: @minimumnz (major-arc evaluation, commit 00a80a53c6cb)
section

/-!
# Eberhard-Manners-Mrazović Major-Arc Evaluation for Cyclic Latin Square Transversals

Proves `OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H1`: for odd `n = 2k + 1`, the normalized
Fourier third moment summed over major-arc characters (differing from a constant in at most
`Nat.log 2 n` coordinates) converges to `exp(-1/2)`.
-/

open Finset Filter
open scoped BigOperators Topology Classical

namespace LatinSquareMajorArc

/- ### Section 1: Additive characters on `ZMod n` and shift invariance for odd `n` -/

private noncomputable def eZ (n : ℕ) (a : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ))

private lemma eZ_zero (n : ℕ) : eZ n 0 = 1 := by
  simp [eZ]

private lemma eZ_add {n : ℕ} [NeZero n] (a b : ZMod n) : eZ n (a + b) = eZ n a * eZ n b := by
  dsimp only [eZ]
  rw [← Complex.exp_add]
  set q : ℕ := (a.val + b.val) / n
  have hval : ((a + b).val : ℕ) + n * q = a.val + b.val := by
    rw [ZMod.val_add, add_comm, Nat.div_add_mod]
  have hcast : (((a + b).val : ℕ) : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) -
      (n : ℂ) * (q : ℂ) := by
    have h1 : (((a + b).val : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) =
        ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by exact_mod_cast hval
    linear_combination h1
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hexp : 2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ) =
      (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ) +
        2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ)) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp [hn]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eZ_sum {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → ZMod n) :
    eZ n (∑ i ∈ s, f i) = ∏ i ∈ s, eZ n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eZ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eZ_add, ih]

private lemma eZ_ne_one {n : ℕ} [NeZero n] {d : ZMod n} (hd : d ≠ 0) : eZ n d ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hrat : ((d.val : ℕ) : ℂ) / (n : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * Real.pi * Complex.I * (((d.val : ℕ) : ℂ) / (n : ℂ))
        = 2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hmul : ((d.val : ℕ) : ℂ) = (k : ℂ) * (n : ℂ) := (div_eq_iff hn).mp hrat
  have hmulZ : (d.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hmul
  have hlt : d.val < n := ZMod.val_lt d
  have hpos : 0 < d.val := Nat.pos_of_ne_zero fun hz => hd ((ZMod.val_eq_zero d).mp hz)
  have : 0 < k := by nlinarith
  have : k < 1 := by nlinarith
  omega

private lemma sum_eZ_mul {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n, eZ n (x * d)) = if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd; simp [eZ_zero, ZMod.card]
  · rw [if_neg hd]
    set S : ℂ := ∑ x : ZMod n, eZ n (x * d)
    have hmul : eZ n d * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hterm (x : ZMod n) : eZ n d * eZ n (x * d) = eZ n ((x + 1) * d) := by
        rw [← eZ_add]; congr 1; ring
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun y : ZMod n => eZ n (y * d))
    have hzero : (eZ n d - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (eZ_ne_one hd))

private noncomputable def Fchar (n : ℕ) (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, eZ n (r i * ((π i).val : ZMod n))

private lemma sum_fin_zmod_eq_zero_of_odd {n : ℕ} (hodd : Odd n) :
    (∑ i : Fin n, (i.val : ZMod n)) = 0 := by
  obtain ⟨k, rfl⟩ := hodd
  have hsum : ∑ i : Fin (2 * k + 1), i.val = k * (2 * k + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x)]
    have h2 := Finset.sum_range_id_mul_two (2 * k + 1)
    have h3 : (2 * k + 1) * (2 * k + 1 - 1) = (k * (2 * k + 1)) * 2 := by
      rw [Nat.add_sub_cancel]; ring
    omega
  calc (∑ i : Fin (2 * k + 1), (i.val : ZMod (2 * k + 1)))
      = ((∑ i : Fin (2 * k + 1), i.val : ℕ) : ZMod (2 * k + 1)) := by push_cast; rfl
    _ = ((k * (2 * k + 1) : ℕ) : ZMod (2 * k + 1)) := by rw [hsum]
    _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]

private lemma Fchar_shift {n : ℕ} [NeZero n] (hodd : Odd n) (r : Fin n → ZMod n) (c : ZMod n) :
    Fchar n (fun i => r i + c) = Fchar n r := by
  dsimp only [Fchar]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← eZ_sum, ← eZ_sum]
  congr 1
  have h1 : ∑ i : Fin n, (r i + c) * ((π i).val : ZMod n) =
      (∑ i : Fin n, r i * ((π i).val : ZMod n)) + c * (∑ i : Fin n, ((π i).val : ZMod n)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Equiv.sum_comp π (fun j : Fin n => (j.val : ZMod n)), sum_fin_zmod_eq_zero_of_odd hodd,
    mul_zero, add_zero]

/- ### Section 2: Reduction to fixed-support normalized coefficients and signed permutation expansion -/

private noncomputable def aNorm (n d : ℕ) (r : Fin d → ZMod n) : ℂ :=
  (∑ σ : Fin d ↪ Fin n, ∏ i : Fin d, eZ n (r i * ((σ i).val : ZMod n))) /
    ((n.descFactorial d : ℕ) : ℂ)

private lemma Fchar_div_factorial_eq_aNorm {n : ℕ} [NeZero n] (r : Fin n → ZMod n)
    (S : Finset (Fin n)) (hsupp : ∀ i : Fin n, i ∉ S → r i = 0)
    (eS : Fin S.card ≃ S) :
    Fchar n r / (n.factorial : ℂ) = aNorm n S.card (fun i => r (eS i).1) := by
  classical
  let d := S.card
  have hd_le : d ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hfac_eq : (n.factorial : ℂ) = ((n.descFactorial d : ℕ) : ℂ) * ((n - d).factorial : ℂ) := by
    have hnat : ∀ k ≤ n, n.descFactorial k * (n - k).factorial = n.factorial := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, mul_comm (n - k), mul_assoc,
          show (n - k) * (n - (k + 1)).factorial = (n - k).factorial by
            cases hnk : n - k with
            | zero => omega
            | succ m =>
              have : n - (k + 1) = m := by omega
              rw [this, Nat.factorial_succ]]
        exact ih (by omega)
    exact_mod_cast (hnat d hd_le).symm
  have hfac_sub_ne : ((n - d).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc_ne : ((n.descFactorial d : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hd_le).ne'
  -- Group permutations `π : Perm (Fin n)` by their restriction `σ : Fin d ↪ Fin n`, `i ↦ π (eS i)`
  let restrict (π : Equiv.Perm (Fin n)) : Fin d ↪ Fin n :=
    ⟨fun i => π (eS i).1, fun i j h => eS.injective (Subtype.ext (π.injective h))⟩
  have hprod_eq (π : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, eZ n (r i * ((π i).val : ZMod n))) =
      ∏ i : Fin d, eZ n (r (eS i).1 * ((restrict π i).val : ZMod n)) := by
    have h1 : (∏ i : Fin n, eZ n (r i * ((π i).val : ZMod n))) =
        ∏ i ∈ S, eZ n (r i * ((π i).val : ZMod n)) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ S) fun i _ hi => ?_
      rw [hsupp i hi, zero_mul, eZ_zero]
    rw [h1, ← Finset.prod_coe_sort S]
    exact (Equiv.prod_comp eS (fun x : S => eZ n (r x.1 * ((π x.1).val : ZMod n)))).symm
  have hfiber_card (σ : Fin d ↪ Fin n) :
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => restrict π = σ)).card =
      (n - d).factorial := by
    -- Bijection with `Equiv.Perm {x : Fin n // x ∉ S}` via fixing a single extension `π₀`
    have himg_card : (Finset.univ.image σ).card = d := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
    have hcompl_card : Fintype.card {x : Fin n // x ∉ S} = Fintype.card {y : Fin n // y ∉ Finset.univ.image σ} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype, Fintype.card_subtype]
      simp [Finset.card_filter, himg_card, d]
    let eCompl : {x : Fin n // x ∉ S} ≃ {y : Fin n // y ∉ Finset.univ.image σ} :=
      Fintype.equivOfCardEq hcompl_card
    have hcard_compl : Fintype.card {x : Fin n // x ∉ S} = n - d := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
      have : (Finset.univ.filter (· ∈ S)).card = d := by simp [d]
      rw [this]
    -- Build an explicit equivalence between `{π | restrict π = σ}` and `Equiv.Perm {x : Fin n // x ∉ S}`
    let mkPerm (τ : Equiv.Perm {x : Fin n // x ∉ S}) : Equiv.Perm (Fin n) :=
      { toFun := fun x => if hx : x ∈ S then σ (eS.symm ⟨x, hx⟩) else (eCompl (τ ⟨x, hx⟩)).1
        invFun := fun y =>
          if hy : y ∈ Finset.univ.image σ then
            (eS (Classical.choose (Finset.mem_image.mp hy))).1
          else (τ.symm (eCompl.symm ⟨y, hy⟩)).1
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · have himg : σ (eS.symm ⟨x, hx⟩) ∈ Finset.univ.image σ :=
              Finset.mem_image.mpr ⟨eS.symm ⟨x, hx⟩, Finset.mem_univ _, rfl⟩
            simp only [hx, ↓reduceDIte, himg]
            have hspec := (Classical.choose_spec (Finset.mem_image.mp himg)).2
            have heq : Classical.choose (Finset.mem_image.mp himg) = eS.symm ⟨x, hx⟩ :=
              σ.injective hspec
            rw [heq, Equiv.apply_symm_apply]
          · have hnot : (eCompl (τ ⟨x, hx⟩)).1 ∉ Finset.univ.image σ := (eCompl (τ ⟨x, hx⟩)).2
            simp only [hx, ↓reduceDIte, hnot]
            have h1 : eCompl.symm ⟨(eCompl (τ ⟨x, hx⟩)).1, hnot⟩ = τ ⟨x, hx⟩ :=
              eCompl.symm_apply_apply _
            rw [h1, Equiv.symm_apply_apply]
        right_inv := fun y => by
          by_cases hy : y ∈ Finset.univ.image σ
          · simp only [hy, ↓reduceDIte]
            have hmem : (eS (Classical.choose (Finset.mem_image.mp hy))).1 ∈ S :=
              (eS (Classical.choose (Finset.mem_image.mp hy))).2
            simp only [hmem, ↓reduceDIte]
            have hsub : (⟨(eS (Classical.choose (Finset.mem_image.mp hy))).1, hmem⟩ : S) =
                eS (Classical.choose (Finset.mem_image.mp hy)) := rfl
            rw [hsub, Equiv.symm_apply_apply]
            exact (Classical.choose_spec (Finset.mem_image.mp hy)).2
          · have hnot : (τ.symm (eCompl.symm ⟨y, hy⟩)).1 ∉ S :=
              (τ.symm (eCompl.symm ⟨y, hy⟩)).2
            simp only [hy, ↓reduceDIte, hnot]
            have h1 : τ ⟨(τ.symm (eCompl.symm ⟨y, hy⟩)).1, hnot⟩ = eCompl.symm ⟨y, hy⟩ :=
              τ.apply_symm_apply _
            rw [h1, Equiv.apply_symm_apply] }
    have hcard_eq :
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => restrict π = σ)).card =
        (Finset.univ : Finset (Equiv.Perm {x : Fin n // x ∉ S})).card := by
      refine Finset.card_bij (fun π hπ => ?_) ?_ ?_ ?_
      · -- Extract the permutation on `Sᶜ` from `π`
        have hres : restrict π = σ := (Finset.mem_filter.mp hπ).2
        have hmaps (x : {x : Fin n // x ∉ S}) : π x.1 ∉ Finset.univ.image σ := by
          intro hm
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          have h1 : π (eS i).1 = π x.1 := by
            have := congrArg (fun f : Fin d ↪ Fin n => f i) hres
            exact this.trans hi
          exact x.2 ((π.injective h1) ▸ (eS i).2)
        have hinv_maps (y : {y : Fin n // y ∉ Finset.univ.image σ}) : π.symm y.1 ∉ S := by
          intro hm
          have h1 : y.1 = σ (eS.symm ⟨π.symm y.1, hm⟩) := by
            have := congrArg (fun f : Fin d ↪ Fin n => f (eS.symm ⟨π.symm y.1, hm⟩)) hres
            change π (eS (eS.symm ⟨π.symm y.1, hm⟩)).1 = σ (eS.symm ⟨π.symm y.1, hm⟩) at this
            rw [Equiv.apply_symm_apply] at this
            simpa using this
          exact y.2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h1.symm⟩)
        exact
          { toFun := fun x => eCompl.symm ⟨π x.1, hmaps x⟩
            invFun := fun x => ⟨π.symm (eCompl x).1, hinv_maps (eCompl x)⟩
            left_inv := fun x => by
              apply Subtype.ext; dsimp only
              rw [Equiv.apply_symm_apply]; exact π.symm_apply_apply x.1
            right_inv := fun x => by
              dsimp only
              have h1 : (⟨π (π.symm (eCompl x).1), hmaps ⟨π.symm (eCompl x).1, hinv_maps (eCompl x)⟩⟩ :
                  {y : Fin n // y ∉ Finset.univ.image σ}) = eCompl x := by
                apply Subtype.ext; exact π.apply_symm_apply (eCompl x).1
              rw [h1, Equiv.symm_apply_apply] }
      · intro _ _; exact Finset.mem_univ _
      · intro π₁ hπ₁ π₂ hπ₂ heq
        have hres₁ : restrict π₁ = σ := (Finset.mem_filter.mp hπ₁).2
        have hres₂ : restrict π₂ = σ := (Finset.mem_filter.mp hπ₂).2
        apply Equiv.ext; intro x
        by_cases hx : x ∈ S
        · have h1 := congrArg (fun f : Fin d ↪ Fin n => f (eS.symm ⟨x, hx⟩)) (hres₁.trans hres₂.symm)
          change π₁ (eS (eS.symm ⟨x, hx⟩)).1 = π₂ (eS (eS.symm ⟨x, hx⟩)).1 at h1
          rwa [Equiv.apply_symm_apply] at h1
        · have h1 := congrArg (fun τ : Equiv.Perm {x : Fin n // x ∉ S} => (eCompl (τ ⟨x, hx⟩)).1) heq
          simpa using h1
      · intro τ _
        refine ⟨mkPerm τ, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply Function.Embedding.ext; intro i
          change (if hx : (eS i).1 ∈ S then σ (eS.symm ⟨(eS i).1, hx⟩) else (eCompl (τ ⟨(eS i).1, hx⟩)).1) = σ i
          rw [dif_pos (eS i).2]
          have hsub : (⟨(eS i).1, (eS i).2⟩ : S) = eS i := rfl
          rw [hsub, Equiv.symm_apply_apply]
        · apply Equiv.ext; intro x
          dsimp only [mkPerm, Equiv.coe_fn_mk]
          simp [x.2]
    rw [hcard_eq, Finset.card_univ, Fintype.card_perm, hcard_compl]
  -- Assemble the fiberwise sum
  have hF_eq : Fchar n r = ((n - d).factorial : ℂ) *
      ∑ σ : Fin d ↪ Fin n, ∏ i : Fin d, eZ n (r (eS i).1 * ((σ i).val : ZMod n)) := by
    dsimp only [Fchar]
    simp_rw [hprod_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrict) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]]
    rw [Finset.sum_const, hfiber_card σ, nsmul_eq_mul]
  rw [hF_eq, hfac_eq, aNorm]
  dsimp only [d] at hfac_sub_ne hdesc_ne ⊢
  field_simp [hfac_sub_ne, hdesc_ne]

/-- Signed permutation identity: `∑_{π ∈ S_d, x ∘ π = x} sgn(π) = 1_{x injective}`. -/
private lemma sum_sign_fixing_eq_ite_injective {d : ℕ} {α : Type*} [DecidableEq α] (x : Fin d → α) :
    (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, x (π i) = x i),
      ((Equiv.Perm.sign π : ℤ) : ℂ)) = if Function.Injective x then 1 else 0 := by
  classical
  by_cases hinj : Function.Injective x
  · rw [if_pos hinj]
    have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, x (π i) = x i) = {1} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; apply Equiv.ext; intro i; exact hinj (h i)
      · rintro rfl i; rfl
    rw [hfilt, Finset.sum_singleton, map_one]; norm_num
  · rw [if_neg hinj]
    have hex : ∃ i j : Fin d, i ≠ j ∧ x i = x j := by
      by_contra h
      push Not at h
      exact hinj fun i j hij => by_contra fun hne => h i j hne hij
    obtain ⟨i, j, hij, hxij⟩ := hex
    let τ : Equiv.Perm (Fin d) := Equiv.swap i j
    have hτ_fix (a : Fin d) : x (τ a) = x a := by
      dsimp only [τ]
      by_cases ha1 : a = i
      · subst ha1; rw [Equiv.swap_apply_left]; exact hxij.symm
      · by_cases ha2 : a = j
        · subst ha2; rw [Equiv.swap_apply_right]; exact hxij
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
    let S := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ a, x (π a) = x a)
    have hmul : (∑ π ∈ S, ((Equiv.Perm.sign π : ℤ) : ℂ)) =
        -(∑ π ∈ S, ((Equiv.Perm.sign π : ℤ) : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun π _ => τ * π) ?_ ?_ ?_ ?_
      · intro π hπ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
        rw [Equiv.Perm.mul_apply, hτ_fix, (Finset.mem_filter.mp hπ).2 a]
      · intro π₁ _ π₂ _ h; exact mul_left_cancel h
      · intro π hπ
        refine ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, ?_⟩
        · rw [Equiv.Perm.mul_apply, hτ_fix, (Finset.mem_filter.mp hπ).2 a]
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro π _
        rw [map_mul, hτ_sign]
        simp
    linear_combination hmul / 2

/-- Orbit finsets of a permutation `π : Perm (Fin d)`. -/
private noncomputable def permOrbits {d : ℕ} (π : Equiv.Perm (Fin d)) : Finset (Finset (Fin d)) :=
  by classical
  exact Finset.univ.image fun i : Fin d => Finset.univ.filter fun j : Fin d => π.SameCycle i j

private lemma mem_permOrbits_iff {d : ℕ} (π : Equiv.Perm (Fin d)) (O : Finset (Fin d)) :
    O ∈ permOrbits π ↔ ∃ i : Fin d, O = Finset.univ.filter fun j : Fin d => π.SameCycle i j := by
  classical
  simp [permOrbits, eq_comm]

private lemma permOrbits_disjoint {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (permOrbits π : Set (Finset (Fin d))).PairwiseDisjoint id := by
  classical
  intro O₁ hO₁ O₂ hO₂ hne
  obtain ⟨i₁, rfl⟩ := (mem_permOrbits_iff π O₁).mp hO₁
  obtain ⟨i₂, rfl⟩ := (mem_permOrbits_iff π O₂).mp hO₂
  rw [Function.onFun, Finset.disjoint_left]
  intro j hj₁ hj₂
  have h1 : π.SameCycle i₁ j := (Finset.mem_filter.mp hj₁).2
  have h2 : π.SameCycle i₂ j := (Finset.mem_filter.mp hj₂).2
  have h12 : π.SameCycle i₁ i₂ := h1.trans h2.symm
  apply hne
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk => h12.symm.trans hk, fun hk => h12.trans hk⟩

private lemma permOrbits_biUnion {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (permOrbits π).biUnion id = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨Finset.univ.filter fun j => π.SameCycle i j,
    (mem_permOrbits_iff π _).mpr ⟨i, rfl⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩⟩

private lemma permOrbits_nonempty {d : ℕ} (π : Equiv.Perm (Fin d)) {O : Finset (Fin d)}
    (hO : O ∈ permOrbits π) : O.Nonempty := by
  classical
  obtain ⟨i, rfl⟩ := (mem_permOrbits_iff π O).mp hO
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩⟩

/-- Predicate: `r` sums to `0` on every cycle (orbit) of `π`. -/
private def PermOrth {n d : ℕ} (π : Equiv.Perm (Fin d)) (r : Fin d → ZMod n) : Prop :=
  ∀ O ∈ permOrbits π, ∑ i ∈ O, r i = 0

/-- Key signed permutation expansion (EMM §3):
`aNorm n d r = (1 / (n)_d) * ∑_{π ∈ S_d, P_π ⊥ r} sgn(π) * n^{|orbits π|}`. -/
private lemma aNorm_eq_perm_sum {n d : ℕ} [NeZero n] (r : Fin d → ZMod n) :
    aNorm n d r =
      (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π r),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (n : ℂ) ^ (permOrbits π).card) /
      ((n.descFactorial d : ℕ) : ℂ) := by
  classical
  dsimp only [aNorm]
  congr 1
  -- Step 1: Rewrite sum over embeddings `Fin d ↪ Fin n` as sum over all `x : Fin d → ZMod n` with injectivity indicator
  let eFin : Fin n ≃ ZMod n := ZMod.finEquiv n
  have heFin_val (a : Fin n) : ((a.val : ZMod n)) = eFin a := by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      have : (eFin a).val = a.val := rfl
      apply ZMod.val_injective (m + 1)
      rw [ZMod.val_natCast_of_lt a.isLt, this]
  have h1 : (∑ σ : Fin d ↪ Fin n, ∏ i : Fin d, eZ n (r i * ((σ i).val : ZMod n))) =
      ∑ x : Fin d → ZMod n,
        (if Function.Injective x then (1 : ℂ) else 0) * ∏ i : Fin d, eZ n (r i * x i) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun σ _ => fun i => eFin (σ i)) ?_ ?_ ?_ ?_
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eFin.injective.comp σ.injective⟩
    · intro σ₁ _ σ₂ _ h
      apply Function.Embedding.ext; intro i
      exact eFin.injective (congrFun h i)
    · intro x hx
      have hxin : Function.Injective x := (Finset.mem_filter.mp hx).2
      refine ⟨⟨fun i => eFin.symm (x i), eFin.symm.injective.comp hxin⟩, Finset.mem_univ _, ?_⟩
      ext i; simp
    · intro σ _
      refine Finset.prod_congr rfl fun i _ => by rw [heFin_val]
  rw [h1]
  -- Step 2: Expand `if Function.Injective x then 1 else 0` via `sum_sign_fixing_eq_ite_injective` and swap sums
  simp_rw [← sum_sign_fixing_eq_ite_injective]
  simp_rw [Finset.sum_mul]
  have hswap :
      (∑ x : Fin d → ZMod n,
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, x (π i) = x i),
          ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ i : Fin d, eZ n (r i * x i)) =
      ∑ π : Equiv.Perm (Fin d), ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∑ x ∈ (Finset.univ : Finset (Fin d → ZMod n)).filter (fun x => ∀ i, x (π i) = x i),
          ∏ i : Fin d, eZ n (r i * x i) := by
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun x _ => by
      split_ifs <;> simp
  rw [hswap]
  -- Step 3: Evaluate the inner sum over `x` constant on orbits of `π`
  have hinner (π : Equiv.Perm (Fin d)) :
      (∑ x ∈ (Finset.univ : Finset (Fin d → ZMod n)).filter (fun x => ∀ i, x (π i) = x i),
        ∏ i : Fin d, eZ n (r i * x i)) =
      if PermOrth π r then (n : ℂ) ^ (permOrbits π).card else 0 := by
    let orbOf (i : Fin d) : permOrbits π :=
      ⟨Finset.univ.filter fun j => π.SameCycle i j, (mem_permOrbits_iff π _).mpr ⟨i, rfl⟩⟩
    have horb_mem (i : Fin d) : i ∈ (orbOf i).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩
    have horb_eq {i j : Fin d} (h : π.SameCycle i j) : orbOf i = orbOf j := by
      apply Subtype.ext; ext k
      simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩
    have hbij :
        (∑ x ∈ (Finset.univ : Finset (Fin d → ZMod n)).filter (fun x => ∀ i, x (π i) = x i),
          ∏ i : Fin d, eZ n (r i * x i)) =
        ∑ y : permOrbits π → ZMod n, ∏ O : permOrbits π, eZ n (y O * ∑ i ∈ O.1, r i) := by
      refine Finset.sum_bij (fun x _ => fun O => x (permOrbits_nonempty π O.2).choose) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        have hfix₁ := (Finset.mem_filter.mp hx₁).2
        have hfix₂ := (Finset.mem_filter.mp hx₂).2
        have hconst (x : Fin d → ZMod n) (hfix : ∀ i, x (π i) = x i) {i j : Fin d}
            (hsc : π.SameCycle i j) : x j = x i := by
          obtain ⟨m, rfl⟩ := hsc
          induction m using Int.induction_on with
          | zero => simp
          | succ k ih =>
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred k ih =>
            have hinv : ∀ a, x (π⁻¹ a) = x a := fun a => by simpa using (hfix (π⁻¹ a)).symm
            rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, hinv, ih]
        ext i
        have hi_mem : (permOrbits_nonempty π (orbOf i).2).choose ∈ (orbOf i).1 :=
          (permOrbits_nonempty π (orbOf i).2).choose_spec
        have hsc : π.SameCycle i (permOrbits_nonempty π (orbOf i).2).choose :=
          (Finset.mem_filter.mp hi_mem).2
        have h1 := hconst x₁ hfix₁ hsc
        have h2 := hconst x₂ hfix₂ hsc
        have h3 := congrFun heq (orbOf i)
        rw [← h1, ← h2, h3]
      · intro y _
        refine ⟨fun i => y (orbOf i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
        · exact congrArg y (horb_eq (i := i) (j := π i) ⟨1, by simp⟩).symm
        · ext O
          have hmem := (permOrbits_nonempty π O.2).choose_spec
          have hOeq : orbOf (permOrbits_nonempty π O.2).choose = O := by
            obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff π O.1).mp O.2
            have hmem' : (permOrbits_nonempty π O.2).choose ∈ Finset.univ.filter fun j => π.SameCycle i₀ j :=
              hi₀ ▸ hmem
            have hsc : π.SameCycle i₀ (permOrbits_nonempty π O.2).choose := (Finset.mem_filter.mp hmem').2
            apply Subtype.ext
            refine (Finset.ext fun k => ?_).trans hi₀.symm
            simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
          change y (orbOf (permOrbits_nonempty π O.2).choose) = y O
          rw [hOeq]
      · intro x hx
        have hfix := (Finset.mem_filter.mp hx).2
        have hconst {i j : Fin d} (hsc : π.SameCycle i j) : x j = x i := by
          obtain ⟨m, rfl⟩ := hsc
          induction m using Int.induction_on with
          | zero => simp
          | succ k ih =>
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred k ih =>
            have hinv : ∀ a, x (π⁻¹ a) = x a := fun a => by simpa using (hfix (π⁻¹ a)).symm
            rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, hinv, ih]
        have hprod_split : (∏ i : Fin d, eZ n (r i * x i)) =
            ∏ O ∈ permOrbits π, ∏ i ∈ O, eZ n (r i * x i) := by
          conv_lhs => rw [← permOrbits_biUnion π]
          rw [Finset.prod_biUnion (permOrbits_disjoint π)]
          rfl
        rw [hprod_split, ← Finset.prod_coe_sort (permOrbits π)]
        refine Finset.prod_congr rfl fun O _ => ?_
        rw [← eZ_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff π O.1).mp O.2
        have hch := (permOrbits_nonempty π O.2).choose_spec
        have hi' : i ∈ Finset.univ.filter fun j => π.SameCycle i₀ j := hi₀ ▸ hi
        have hch' : (permOrbits_nonempty π O.2).choose ∈ Finset.univ.filter fun j => π.SameCycle i₀ j := hi₀ ▸ hch
        have hsc1 : π.SameCycle i₀ i := (Finset.mem_filter.mp hi').2
        have hsc2 : π.SameCycle i₀ (permOrbits_nonempty π O.2).choose := (Finset.mem_filter.mp hch').2
        rw [hconst (hsc2.symm.trans hsc1), mul_comm]
    have hps := Fintype.prod_sum (fun (O : permOrbits π) (y : ZMod n) => eZ n (y * ∑ i ∈ O.1, r i))
    rw [hbij, ← hps]
    simp_rw [sum_eZ_mul]
    by_cases horth : PermOrth π r
    · rw [if_pos horth]
      have h1 : ∀ O : permOrbits π, (if ∑ i ∈ O.1, r i = 0 then (n : ℂ) else 0) = (n : ℂ) :=
        fun O => if_pos (horth O.1 O.2)
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    · rw [if_neg horth]
      dsimp only [PermOrth] at horth
      push Not at horth
      obtain ⟨O, hO, hne⟩ := horth
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨O, hO⟩) (if_neg hne)
  simp_rw [hinner]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => by split_ifs <;> simp

private lemma permOrbits_card_le_of_no_fixed {d : ℕ} {π : Equiv.Perm (Fin d)}
    (hder : ∀ i : Fin d, π i ≠ i) : 2 * (permOrbits π).card ≤ d := by
  classical
  have hge2 (O : Finset (Fin d)) (hO : O ∈ permOrbits π) : 2 ≤ O.card := by
    obtain ⟨i, rfl⟩ := (mem_permOrbits_iff π O).mp hO
    have h1 : i ∈ Finset.univ.filter fun j => π.SameCycle i j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩
    have h2 : π i ∈ Finset.univ.filter fun j => π.SameCycle i j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (π i), ⟨1, by simp⟩⟩
    have hsub : ({i, π i} : Finset (Fin d)) ⊆ Finset.univ.filter fun j => π.SameCycle i j := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({i, π i} : Finset (Fin d)).card := (Finset.card_pair (hder i).symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsum : ∑ O ∈ permOrbits π, O.card = d := by
    have := Finset.card_biUnion (permOrbits_disjoint π)
    rw [permOrbits_biUnion π, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  calc 2 * (permOrbits π).card = ∑ _O ∈ permOrbits π, 2 := by simp [mul_comm]
    _ ≤ ∑ O ∈ permOrbits π, O.card := Finset.sum_le_sum hge2
    _ = d := hsum

private lemma derangement_of_permOrth_nonzero {n d : ℕ} {π : Equiv.Perm (Fin d)}
    {r : Fin d → ZMod n} (hr : ∀ i, r i ≠ 0) (horth : PermOrth π r) :
    ∀ i : Fin d, π i ≠ i := by
  classical
  intro i hfix
  let O := Finset.univ.filter fun j : Fin d => π.SameCycle i j
  have hO_eq : O = {i} := by
    ext j
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl⟩
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix]; exact ih
      | pred k ih =>
        have hinv : π⁻¹ i = i := by simpa using congrArg (fun x => π⁻¹ x) hfix.symm
        rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih, hinv]
    · rintro rfl; exact Equiv.Perm.SameCycle.refl π j
  have hsum0 := horth O ((mem_permOrbits_iff π O).mpr ⟨i, rfl⟩)
  rw [hO_eq, Finset.sum_singleton] at hsum0
  exact hr i hsum0

/- ### Section 3: Bipartite block-equation counting over `ZMod n` and triple-join deficit -/

/-- Bipartite adjacency step generated by edge set `t`. -/
private def bipStep {U V E : Type*} (u : E → U) (v : E → V) (t : Finset E) (x y : U ⊕ V) : Prop :=
  ∃ e ∈ t, (x = Sum.inl (u e) ∧ y = Sum.inr (v e)) ∨ (x = Sum.inr (v e) ∧ y = Sum.inl (u e))

/-- Number of connected components of the bipartite multigraph `(U ⊕ V, s)` with endpoints `u, v`. -/
private noncomputable def bipComp {U V E : Type*} [Fintype U] [Fintype V]
    (s : Finset E) (u : E → U) (v : E → V) : ℕ := by
  classical
  let hset : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v s), Relation.EqvGen.is_equivalence _⟩
  exact Fintype.card (Quotient hset)

private lemma bipComp_empty {U V E : Type*} [Fintype U] [Fintype V] (u : E → U) (v : E → V) :
    bipComp (∅ : Finset E) u v = Fintype.card U + Fintype.card V := by
  classical
  dsimp only [bipComp]
  have hreq : ∀ x y : U ⊕ V, Relation.EqvGen (bipStep u v (∅ : Finset E)) x y ↔ x = y := by
    intro x y
    constructor
    · intro h
      induction h with
      | rel _ _ hab => obtain ⟨_, h, _⟩ := hab; exact absurd h (Finset.notMem_empty _)
      | refl _ => rfl
      | symm _ _ _ ih' => exact ih'.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl _
  let S : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v (∅ : Finset E)), Relation.EqvGen.is_equivalence _⟩
  have heq : Fintype.card (Quotient S) = Fintype.card (U ⊕ V) :=
    (Fintype.card_congr (Equiv.ofBijective (Quotient.mk S) ⟨fun a b h => (hreq a b).mp (Quotient.exact h), Quotient.exists_rep⟩)).symm
  rw [heq, Fintype.card_sum]

private lemma eqvGen_insert_iff {U V E : Type*} [DecidableEq E]
    (u : E → U) (v : E → V) (t : Finset E) (e : E) (x y : U ⊕ V) :
    Relation.EqvGen (bipStep u v (insert e t)) x y ↔
      Relation.EqvGen (bipStep u v t) x y ∨
      ((Relation.EqvGen (bipStep u v t) x (Sum.inl (u e)) ∨ Relation.EqvGen (bipStep u v t) x (Sum.inr (v e))) ∧
       (Relation.EqvGen (bipStep u v t) y (Sum.inl (u e)) ∨ Relation.EqvGen (bipStep u v t) y (Sum.inr (v e)))) := by
  let R := Relation.EqvGen (bipStep u v t)
  let R' := Relation.EqvGen (bipStep u v (insert e t))
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨e', he', hc⟩ := hab
      rcases Finset.mem_insert.mp he' with rfl | he't
      · right
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
        · exact ⟨Or.inr (Relation.EqvGen.refl _), Or.inl (Relation.EqvGen.refl _)⟩
      · left; exact Relation.EqvGen.rel _ _ ⟨e', he't, hc⟩
    | refl a => left; exact Relation.EqvGen.refl a
    | symm a b _ ih =>
      rcases ih with h | ⟨h1, h2⟩
      · left; exact Relation.EqvGen.symm _ _ h
      · right; exact ⟨h2, h1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩
      · rcases ih2 with h2 | ⟨h2a, h2b⟩
        · left; exact Relation.EqvGen.trans _ _ _ h1 h2
        · right
          refine ⟨?_, h2b⟩
          rcases h2a with h | h
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h)
          · exact Or.inr (Relation.EqvGen.trans _ _ _ h1 h)
      · rcases ih2 with h2 | ⟨_, h2b⟩
        · right
          refine ⟨h1a, ?_⟩
          rcases h1b with h | h
          · exact Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)
          · exact Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)
        · right; exact ⟨h1a, h2b⟩
  · intro h
    have hmono : ∀ a b, R a b → R' a b := fun a b hab => by
      induction hab with
      | rel x y hxy =>
        obtain ⟨e', he', hc⟩ := hxy
        exact Relation.EqvGen.rel _ _ ⟨e', Finset.mem_insert_of_mem he', hc⟩
      | refl x => exact Relation.EqvGen.refl x
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hedge : R' (Sum.inl (u e)) (Sum.inr (v e)) :=
      Relation.EqvGen.rel _ _ ⟨e, Finset.mem_insert_self e t, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with h | ⟨hx, hy⟩
    · exact hmono x y h
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hx) (Relation.EqvGen.symm _ _ (hmono _ _ hy))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hx) hedge) (Relation.EqvGen.symm _ _ (hmono _ _ hy))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hx) (Relation.EqvGen.symm _ _ hedge)) (Relation.EqvGen.symm _ _ (hmono _ _ hy))
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hx) (Relation.EqvGen.symm _ _ (hmono _ _ hy))

private lemma bipComp_insert {U V E : Type*} [Fintype U] [Fintype V] [DecidableEq E]
    (u : E → U) (v : E → V) (t : Finset E) (e : E) :
    bipComp (insert e t) u v =
      if Relation.EqvGen (bipStep u v t) (Sum.inl (u e)) (Sum.inr (v e)) then
        bipComp t u v
      else bipComp t u v - 1 := by
  classical
  let S₁ : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v t), Relation.EqvGen.is_equivalence _⟩
  let S₂ : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v (insert e t)), Relation.EqvGen.is_equivalence _⟩
  let q : Quotient S₁ → Quotient S₂ := Quotient.lift (Quotient.mk S₂) fun a b h =>
    Quotient.sound ((eqvGen_insert_iff u v t e a b).mpr (Or.inl h))
  have hq_surj : Function.Surjective q := fun y => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk S₁ a, rfl⟩
  let c₁ : Quotient S₁ := Quotient.mk S₁ (Sum.inl (u e))
  let c₂ : Quotient S₁ := Quotient.mk S₁ (Sum.inr (v e))
  have hq_eq_iff (x y : Quotient S₁) : q x = q y ↔ x = y ∨ ((x = c₁ ∨ x = c₂) ∧ (y = c₁ ∨ y = c₂)) := by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    constructor
    · intro h
      have hrel := (eqvGen_insert_iff u v t e a b).mp (Quotient.exact h)
      rcases hrel with h1 | ⟨ha, hb⟩
      · left; exact Quotient.sound h1
      · right
        exact ⟨ha.elim (fun h => Or.inl (Quotient.sound h)) (fun h => Or.inr (Quotient.sound h)),
               hb.elim (fun h => Or.inl (Quotient.sound h)) (fun h => Or.inr (Quotient.sound h))⟩
    · intro h
      rcases h with h | ⟨ha, hb⟩
      · rw [h]
      · apply Quotient.sound
        change Relation.EqvGen (bipStep u v (insert e t)) a b
        rw [eqvGen_insert_iff]
        right
        exact ⟨ha.elim (fun h => Or.inl (Quotient.exact h)) (fun h => Or.inr (Quotient.exact h)),
               hb.elim (fun h => Or.inl (Quotient.exact h)) (fun h => Or.inr (Quotient.exact h))⟩
  dsimp only [bipComp]
  split_ifs with hconn
  · have hc_eq : c₁ = c₂ := Quotient.sound hconn
    have hq_inj : Function.Injective q := by
      intro x y hxy
      rcases (hq_eq_iff x y).mp hxy with h | ⟨ha, hb⟩
      · exact h
      · rw [hc_eq] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
    exact (Fintype.card_congr (Equiv.ofBijective q ⟨hq_inj, hq_surj⟩)).symm
  · have hc_ne : c₁ ≠ c₂ := fun h => hconn (Quotient.exact h)
    have hcard_pos : 1 ≤ Fintype.card (Quotient S₁) := by
      have : Nonempty (Quotient S₁) := ⟨c₁⟩
      exact Fintype.card_pos
    have hbij : Fintype.card {x : Quotient S₁ // x ≠ c₂} = Fintype.card (Quotient S₂) := by
      refine Fintype.card_congr (Equiv.ofBijective (fun x : {x : Quotient S₁ // x ≠ c₂} => q x.1) ⟨?_, ?_⟩)
      · intro x y hxy
        apply Subtype.ext
        rcases (hq_eq_iff x.1 y.1).mp hxy with h | ⟨ha, hb⟩
        · exact h
        · have hx1 : x.1 = c₁ := ha.resolve_right x.2
          have hy1 : y.1 = c₁ := hb.resolve_right y.2
          exact hx1.trans hy1.symm
      · intro y
        obtain ⟨x, rfl⟩ := hq_surj y
        by_cases hx : x = c₂
        · subst hx
          refine ⟨⟨c₁, hc_ne⟩, ?_⟩
          exact (hq_eq_iff c₁ c₂).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
        · exact ⟨⟨x, hx⟩, rfl⟩
    rw [← hbij, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma card_le_add_bipComp {U V E : Type*} [Fintype U] [Fintype V] [DecidableEq E]
    (u : E → U) (v : E → V) (t : Finset E) :
    Fintype.card U + Fintype.card V ≤ t.card + bipComp t u v := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.card_empty, zero_add, bipComp_empty]
  | @insert e t het iht =>
    rw [Finset.card_insert_of_notMem het, bipComp_insert]
    split_ifs <;> omega

/-- Key bipartite counting lemma over arbitrary `ZMod n` (composite `n` allowed!):
the number of edge-labelings `r : s → ZMod n` with zero sum at every vertex of `U` and `V`
is at most `n ^ (s.card + bipComp s u v - card U - card V)`. -/
private lemma card_bipartite_zero_sum_le {n : ℕ} [NeZero n] {U V E : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (s : Finset E) (u : E → U) (v : E → V) :
    ((Finset.univ : Finset (s → ZMod n)).filter fun r =>
      (∀ a : U, ∑ e : s, (if u e.1 = a then r e else 0) = 0) ∧
      (∀ b : V, ∑ e : s, (if v e.1 = b then r e else 0) = 0)).card ≤
    n ^ (s.card + bipComp s u v - Fintype.card U - Fintype.card V) := by
  classical
  induction hcard : s.card generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Nat.one_le_pow _ _ (NeZero.pos n)]
  | succ m ih =>
    let Sol (t : Finset E) := (Finset.univ : Finset (t → ZMod n)).filter fun r =>
      (∀ a : U, ∑ e : t, (if u e.1 = a then r e else 0) = 0) ∧
      (∀ b : V, ∑ e : t, (if v e.1 = b then r e else 0) = 0)
    -- Case 1: There exists an edge `e₀ ∈ s` whose endpoints remain connected in `s.erase e₀`
    by_cases hcyc : ∃ e₀ ∈ s, Relation.EqvGen (bipStep u v (s.erase e₀)) (Sum.inl (u e₀)) (Sum.inr (v e₀))
    · obtain ⟨e₀, he₀, hconn⟩ := hcyc
      let s' := s.erase e₀
      have hs'_card : s'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      have hcomp_eq : bipComp s u v = bipComp s' u v := by
        have hins : insert e₀ s' = s := Finset.insert_erase he₀
        rw [← hins, bipComp_insert, if_pos hconn]
      have hcomp_ge : Fintype.card U + Fintype.card V ≤ m + bipComp s' u v := by
        simpa [hs'_card] using card_le_add_bipComp u v s'
      have hfiber_le (val : ZMod n) :
          ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).card ≤ (Sol s').card := by
        by_cases hne : ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).Nonempty
        · obtain ⟨r₀, hr₀⟩ := hne
          have hr₀_sol := (Finset.mem_filter.mp hr₀).1
          have hr₀_val := (Finset.mem_filter.mp hr₀).2
          refine Finset.card_le_card_of_injOn
            (fun r => fun e : s' => r ⟨e.1, Finset.mem_of_mem_erase e.2⟩ - r₀ ⟨e.1, Finset.mem_of_mem_erase e.2⟩) ?_ ?_
          · intro r hr
            simp only [Finset.mem_coe] at hr
            have hr_sol := (Finset.mem_filter.mp hr).1
            have hr_val := (Finset.mem_filter.mp hr).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · intro a
              have h1 := (Finset.mem_filter.mp hr_sol).2.1 a
              have h2 := (Finset.mem_filter.mp hr₀_sol).2.1 a
              have hdiff : ∑ e : s, (if u e.1 = a then r e - r₀ e else 0) = 0 := by
                have : (∑ e : s, (if u e.1 = a then r e - r₀ e else 0)) =
                    (∑ e : s, (if u e.1 = a then r e else 0)) - (∑ e : s, (if u e.1 = a then r₀ e else 0)) := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
                rw [this, h1, h2, sub_self]
              have hzero0 : (if u e₀ = a then r ⟨e₀, he₀⟩ - r₀ ⟨e₀, he₀⟩ else 0) = 0 := by
                rw [hr_val, hr₀_val, sub_self, ite_self]
              have hdiff' : ∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), (if u e.1 = a then r e - r₀ e else 0) = 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e₀, he₀⟩ : s)), hzero0, zero_add] at hdiff
                exact hdiff
              trans (∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), if u e.1 = a then r e - r₀ e else 0)
              · refine Finset.sum_bij (fun (e : s') _ => (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : s)) ?_ ?_ ?_ ?_
                · intro e _
                  exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
                · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro e he
                  exact ⟨⟨e.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩,
                    Finset.mem_univ _, rfl⟩
                · intro _ _; rfl
              · exact hdiff'
            · intro b
              have h1 := (Finset.mem_filter.mp hr_sol).2.2 b
              have h2 := (Finset.mem_filter.mp hr₀_sol).2.2 b
              have hdiff : ∑ e : s, (if v e.1 = b then r e - r₀ e else 0) = 0 := by
                have : (∑ e : s, (if v e.1 = b then r e - r₀ e else 0)) =
                    (∑ e : s, (if v e.1 = b then r e else 0)) - (∑ e : s, (if v e.1 = b then r₀ e else 0)) := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
                rw [this, h1, h2, sub_self]
              have hzero0 : (if v e₀ = b then r ⟨e₀, he₀⟩ - r₀ ⟨e₀, he₀⟩ else 0) = 0 := by
                rw [hr_val, hr₀_val, sub_self, ite_self]
              have hdiff' : ∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), (if v e.1 = b then r e - r₀ e else 0) = 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e₀, he₀⟩ : s)), hzero0, zero_add] at hdiff
                exact hdiff
              trans (∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), if v e.1 = b then r e - r₀ e else 0)
              · refine Finset.sum_bij (fun (e : s') _ => (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : s)) ?_ ?_ ?_ ?_
                · intro e _
                  exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
                · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro e he
                  exact ⟨⟨e.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩,
                    Finset.mem_univ _, rfl⟩
                · intro _ _; rfl
              · exact hdiff'
          · intro r₁ hr₁ r₂ hr₂ heq
            simp only [Finset.mem_coe] at hr₁ hr₂
            ext ⟨e, he⟩
            by_cases hee : e = e₀
            · subst hee
              exact (Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm
            · exact sub_left_inj.mp (congrFun heq ⟨e, Finset.mem_erase.mpr ⟨hee, he⟩⟩)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      have htot : (Sol s).card ≤ n * (Sol s').card := by
        have hpart : (Sol s).card = ∑ val : ZMod n, ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext r; simp
          · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro r h1 h2; exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        calc ∑ val : ZMod n, ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).card
            ≤ ∑ _val : ZMod n, (Sol s').card := Finset.sum_le_sum fun val _ => hfiber_le val
          _ = n * (Sol s').card := by simp [ZMod.card]
      have hih := ih s' hs'_card
      have hexp : m + 1 + bipComp s u v - Fintype.card U - Fintype.card V =
          (m + bipComp s' u v - Fintype.card U - Fintype.card V) + 1 := by
        rw [hcomp_eq]; omega
      rw [hexp, pow_succ, mul_comm]
      exact htot.trans (Nat.mul_le_mul_left n hih)
    · -- Case 2: Every edge `e ∈ s` is a bridge (forest), so there is a leaf (degree-1 vertex) forcing `r e₀ = 0`!
      push Not at hcyc
      -- Every subset `t ⊆ s` has `bipComp t u v + t.card = card U + card V`
      have hforest : ∀ t : Finset E, t ⊆ s → t.card + bipComp t u v = Fintype.card U + Fintype.card V := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => rw [Finset.card_empty, zero_add, bipComp_empty]
        | @insert e t het iht =>
          have he_s : e ∈ s := ht (Finset.mem_insert_self e t)
          have ht_s : t ⊆ s := (Finset.subset_insert e t).trans ht
          have hnot_conn : ¬ Relation.EqvGen (bipStep u v t) (Sum.inl (u e)) (Sum.inr (v e)) := by
            intro h
            have hmono : ∀ a b, Relation.EqvGen (bipStep u v t) a b →
                Relation.EqvGen (bipStep u v (s.erase e)) a b := by
              intro a b hab
              induction hab with
              | rel a b hab =>
                obtain ⟨e', he', hc⟩ := hab
                have hne : e' ≠ e := fun h' => het (h' ▸ he')
                exact Relation.EqvGen.rel _ _ ⟨e', Finset.mem_erase.mpr ⟨hne, ht_s he'⟩, hc⟩
              | refl a => exact Relation.EqvGen.refl a
              | symm a b _ ih' => exact Relation.EqvGen.symm _ _ ih'
              | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            exact hcyc e he_s (hmono _ _ h)
          have hih_t := iht ht_s
          rw [Finset.card_insert_of_notMem het, bipComp_insert, if_neg hnot_conn]
          have hpos : 1 ≤ bipComp t u v := by
            dsimp only [bipComp]
            have : Nonempty (Quotient (⟨Relation.EqvGen (bipStep u v t), Relation.EqvGen.is_equivalence _⟩ : Setoid (U ⊕ V))) :=
              ⟨Quotient.mk _ (Sum.inl (u e))⟩
            exact Fintype.card_pos
          omega
      have hcomp_s : s.card + bipComp s u v = Fintype.card U + Fintype.card V := hforest s Subset.rfl
      -- Count active (non-isolated) vertices in `U ⊕ V`
      let deg (x : U ⊕ V) : ℕ :=
        match x with
        | Sum.inl a => (s.filter fun e => u e = a).card
        | Sum.inr b => (s.filter fun e => v e = b).card
      let Active : Finset (U ⊕ V) := Finset.univ.filter fun x => 0 < deg x
      have hsum_deg : ∑ x ∈ Active, deg x = 2 * s.card := by
        have h1 : ∑ x ∈ Active, deg x = ∑ x : U ⊕ V, deg x :=
          Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
            simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hx
            exact hx
        rw [h1, Fintype.sum_sum_type]
        have hU : ∑ a : U, (s.filter fun e => u e = a).card = s.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext e; simp
          · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro e h1 h2; exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hV : ∑ b : V, (s.filter fun e => v e = b).card = s.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext e; simp
          · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro e h1 h2; exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        dsimp only [deg]; rw [hU, hV]; omega
      -- Every isolated vertex (`deg x = 0`) is its own singleton component, and `s` is nonempty so `Active` has ≥ 1 component
      have hActive_gt : s.card < Active.card := by
        let S : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v s), Relation.EqvGen.is_equivalence _⟩
        have hiso_inj : Set.InjOn (Quotient.mk S) ((Finset.univ \ Active : Finset (U ⊕ V)) : Set (U ⊕ V)) := by
          intro x hx y hy hxy
          have hx0 : deg x = 0 := by
            simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Active,
              Finset.mem_filter, not_lt, Nat.le_zero] at hx; exact hx
          have hrel : Relation.EqvGen (bipStep u v s) x y := Quotient.exact hxy
          have hno_step : ∀ z, ¬ bipStep u v s x z := by
            rintro z ⟨e, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · subst h1; have hpos : 0 < deg (Sum.inl (u e)) := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩; omega
            · subst h1; have hpos : 0 < deg (Sum.inr (v e)) := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩; omega
          -- Any `EqvGen` path starting at an isolated vertex stays at `x`
          have hstay : ∀ a b, Relation.EqvGen (bipStep u v s) a b → (a = x → b = x) ∧ (b = x → a = x) := by
            intro a b h
            induction h with
            | rel a b hab =>
              refine ⟨fun ha => ?_, fun hb => ?_⟩
              · subst ha; exact absurd hab (hno_step b)
              · subst hb
                obtain ⟨e, he, hc⟩ := hab
                exact absurd ⟨e, he, hc.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩ (hno_step a)
            | refl a => exact ⟨id, id⟩
            | symm a b _ ih' => exact ⟨ih'.2, ih'.1⟩
            | trans a b c _ _ ih1 ih2 => exact ⟨fun ha => ih2.1 (ih1.1 ha), fun hc => ih1.2 (ih2.2 hc)⟩
          exact ((hstay x y hrel).1 rfl).symm
        obtain ⟨e_any, he_any⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        have hact_mem : Sum.inl (u e_any) ∈ Active :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨e_any, Finset.mem_filter.mpr ⟨he_any, rfl⟩⟩⟩
        have hnot_img : Quotient.mk S (Sum.inl (u e_any)) ∉ (Finset.univ \ Active).image (Quotient.mk S) := by
          intro hmem
          obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hmem
          have hx0 : deg x = 0 := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Active, Finset.mem_filter, not_lt, Nat.le_zero] at hx
            exact hx
          have hrel : Relation.EqvGen (bipStep u v s) x (Sum.inl (u e_any)) := Quotient.exact hxq
          have hno_step : ∀ z, ¬ bipStep u v s x z := by
            rintro z ⟨e, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · subst h1; have hpos : 0 < deg (Sum.inl (u e)) := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩; omega
            · subst h1; have hpos : 0 < deg (Sum.inr (v e)) := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩; omega
          have hstay : ∀ a b, Relation.EqvGen (bipStep u v s) a b → (a = x → b = x) ∧ (b = x → a = x) := by
            intro a b h
            induction h with
            | rel a b hab =>
              refine ⟨fun ha => ?_, fun hb => ?_⟩
              · subst ha; exact absurd hab (hno_step b)
              · subst hb; obtain ⟨e, he, hc⟩ := hab
                exact absurd ⟨e, he, hc.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩ (hno_step a)
            | refl a => exact ⟨id, id⟩
            | symm a b _ ih' => exact ⟨ih'.2, ih'.1⟩
            | trans a b c _ _ ih1 ih2 => exact ⟨fun ha => ih2.1 (ih1.1 ha), fun hc => ih1.2 (ih2.2 hc)⟩
          have heq : Sum.inl (u e_any) = x := (hstay _ _ hrel).1 rfl
          have hpos := (Finset.mem_filter.mp hact_mem).2
          rw [heq] at hpos; omega
        have hcomp_ge' : (Finset.univ \ Active).card + 1 ≤ bipComp s u v := by
          have hsub : insert (Quotient.mk S (Sum.inl (u e_any))) ((Finset.univ \ Active).image (Quotient.mk S)) ⊆
              Finset.univ := Finset.subset_univ _
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_img, Finset.card_image_of_injOn hiso_inj, Finset.card_univ] at hc
          exact hc
        have htot_uv : (Finset.univ \ Active).card + Active.card = Fintype.card U + Fintype.card V := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Active)
          rw [Finset.card_univ, Fintype.card_sum] at this
          exact this
        omega
      -- By pigeonhole, some `x ∈ Active` has `deg x = 1`!
      have hleaf : ∃ x ∈ Active, deg x = 1 := by
        by_contra h
        push Not at h
        have hge2 : ∀ x ∈ Active, 2 ≤ deg x := fun x hx => by
          have h1 := (Finset.mem_filter.mp hx).2
          have hne := h x hx
          omega
        have hsum_ge : 2 * Active.card ≤ ∑ x ∈ Active, deg x := by
          calc 2 * Active.card = ∑ _x ∈ Active, 2 := by simp [mul_comm]
            _ ≤ ∑ x ∈ Active, deg x := Finset.sum_le_sum hge2
        omega
      obtain ⟨x_leaf, _, hdeg1⟩ := hleaf
      -- Extract the unique edge `e₀ ∈ s` incident to `x_leaf`, and prove `∀ r ∈ Sol s, r ⟨e₀, he₀⟩ = 0`
      have hex_zero : ∃ e₀ : E, ∃ he₀ : e₀ ∈ s, ∀ r ∈ Sol s, r ⟨e₀, he₀⟩ = 0 := by
        cases x_leaf with
        | inl a =>
          obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hdeg1
          have he₀_mem : e₀ ∈ s.filter (fun e => u e = a) := by rw [he₀_eq]; simp
          have he₀ : e₀ ∈ s := (Finset.mem_filter.mp he₀_mem).1
          refine ⟨e₀, he₀, fun r hr => ?_⟩
          have hsum := (Finset.mem_filter.mp hr).2.1 a
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e₀, he₀⟩ : s))] at hsum
          have hu0 : u e₀ = a := (Finset.mem_filter.mp he₀_mem).2
          have hrest : ∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), (if u e.1 = a then r e else 0) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            split_ifs with hua
            · exfalso
              have hmem : e.1 ∈ s.filter fun e' => u e' = a := Finset.mem_filter.mpr ⟨e.2, hua⟩
              rw [he₀_eq, Finset.mem_singleton] at hmem
              exact (Finset.mem_erase.mp he).1 (Subtype.ext hmem)
            · rfl
          rw [if_pos hu0, hrest, add_zero] at hsum
          exact hsum
        | inr b =>
          obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hdeg1
          have he₀_mem : e₀ ∈ s.filter (fun e => v e = b) := by rw [he₀_eq]; simp
          have he₀ : e₀ ∈ s := (Finset.mem_filter.mp he₀_mem).1
          refine ⟨e₀, he₀, fun r hr => ?_⟩
          have hsum := (Finset.mem_filter.mp hr).2.2 b
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e₀, he₀⟩ : s))] at hsum
          have hv0 : v e₀ = b := (Finset.mem_filter.mp he₀_mem).2
          have hrest : ∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), (if v e.1 = b then r e else 0) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            split_ifs with hvb
            · exfalso
              have hmem : e.1 ∈ s.filter fun e' => v e' = b := Finset.mem_filter.mpr ⟨e.2, hvb⟩
              rw [he₀_eq, Finset.mem_singleton] at hmem
              exact (Finset.mem_erase.mp he).1 (Subtype.ext hmem)
            · rfl
          rw [if_pos hv0, hrest, add_zero] at hsum
          exact hsum
      obtain ⟨e₀, he₀, hr0⟩ := hex_zero
      let s' := s.erase e₀
      have hs'_card : s'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      have hle_s' : (Sol s).card ≤ (Sol s').card := by
        refine Finset.card_le_card_of_injOn (fun r => fun e : s' => r ⟨e.1, Finset.mem_of_mem_erase e.2⟩) ?_ ?_
        · intro r hr
          simp only [Finset.mem_coe] at hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro a
            have h1 := (Finset.mem_filter.mp hr).2.1 a
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e₀, he₀⟩ : s)), hr0 r hr, ite_self, zero_add] at h1
            trans (∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), if u e.1 = a then r e else 0)
            · refine Finset.sum_bij (fun (e : s') _ => (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : s)) ?_ ?_ ?_ ?_
              · intro e _; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
              · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro e he; exact ⟨⟨e.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            · exact h1
          · intro b
            have h1 := (Finset.mem_filter.mp hr).2.2 b
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e₀, he₀⟩ : s)), hr0 r hr, ite_self, zero_add] at h1
            trans (∑ e ∈ Finset.univ.erase (⟨e₀, he₀⟩ : s), if v e.1 = b then r e else 0)
            · refine Finset.sum_bij (fun (e : s') _ => (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : s)) ?_ ?_ ?_ ?_
              · intro e _; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
              · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro e he; exact ⟨⟨e.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            · exact h1
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe] at hr₁ hr₂
          ext ⟨e, he⟩
          by_cases hee : e = e₀
          · subst hee; exact (hr0 r₁ hr₁).trans (hr0 r₂ hr₂).symm
          · exact congrFun heq ⟨e, Finset.mem_erase.mpr ⟨hee, he⟩⟩
      have hih := ih s' hs'_card
      have hs'_comp : s'.card + bipComp s' u v = Fintype.card U + Fintype.card V :=
        hforest s' (Finset.erase_subset e₀ s)
      have hexp_eq : m + bipComp s' u v - Fintype.card U - Fintype.card V =
          m + 1 + bipComp s u v - Fintype.card U - Fintype.card V := by omega
      rw [← hexp_eq]
      exact hle_s'.trans hih

/- ### Section 3.2: Join partitions, triple-join deficit `18 * j ≤ 8 * t`, and single-triple bound -/

/-- Equivalence relation on `Fin t` generated by two permutations `α, β`. -/
private def joinRel {t : ℕ} (α β : Equiv.Perm (Fin t)) : Fin t → Fin t → Prop :=
  Relation.EqvGen fun i j => α.SameCycle i j ∨ β.SameCycle i j

private def joinSetoid {t : ℕ} (α β : Equiv.Perm (Fin t)) : Setoid (Fin t) :=
  ⟨joinRel α β, Relation.EqvGen.is_equivalence _⟩

/-- Number of blocks in the join partition `P_α ∨ P_β` on `Fin t`. -/
private noncomputable def joinComp {t : ℕ} (α β : Equiv.Perm (Fin t)) : ℕ := by
  classical
  exact Fintype.card (Quotient (joinSetoid α β))

private lemma bipComp_permOrbits_eq_joinComp {t : ℕ} (α β : Equiv.Perm (Fin t)) :
    let u : Fin t → permOrbits α := fun i => ⟨Finset.univ.filter fun j => α.SameCycle i j, (mem_permOrbits_iff α _).mpr ⟨i, rfl⟩⟩
    let v : Fin t → permOrbits β := fun i => ⟨Finset.univ.filter fun j => β.SameCycle i j, (mem_permOrbits_iff β _).mpr ⟨i, rfl⟩⟩
    bipComp (Finset.univ : Finset (Fin t)) u v = joinComp α β := by
  classical
  intro u v
  dsimp only [bipComp, joinComp]
  let S₁ : Setoid (permOrbits α ⊕ permOrbits β) :=
    ⟨Relation.EqvGen (bipStep u v Finset.univ), Relation.EqvGen.is_equivalence _⟩
  let S₂ : Setoid (Fin t) := joinSetoid α β
  have hu_same (i j : Fin t) : u i = u j ↔ α.SameCycle i j := by
    constructor
    · intro h
      have hmem : j ∈ (u j).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Equiv.Perm.SameCycle.refl α j⟩
      rw [← h] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro h
      apply Subtype.ext; ext k
      simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩
  have hv_same (i j : Fin t) : v i = v j ↔ β.SameCycle i j := by
    constructor
    · intro h
      have hmem : j ∈ (v j).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Equiv.Perm.SameCycle.refl β j⟩
      rw [← h] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro h
      apply Subtype.ext; ext k
      simp only [v, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩
  let rep : (permOrbits α ⊕ permOrbits β) → Fin t
    | Sum.inl O => (permOrbits_nonempty α O.2).choose
    | Sum.inr O => (permOrbits_nonempty β O.2).choose
  have hrep_u (i : Fin t) : α.SameCycle i (rep (Sum.inl (u i))) := by
    have hmem := (permOrbits_nonempty α (u i).2).choose_spec
    exact (Finset.mem_filter.mp hmem).2
  have hrep_v (i : Fin t) : β.SameCycle i (rep (Sum.inr (v i))) := by
    have hmem := (permOrbits_nonempty β (v i).2).choose_spec
    exact (Finset.mem_filter.mp hmem).2
  have hu_rep (O : permOrbits α) : u (rep (Sum.inl O)) = O := by
    obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff α O.1).mp O.2
    have hmem : rep (Sum.inl O) ∈ Finset.univ.filter fun j => α.SameCycle i₀ j :=
      hi₀ ▸ (permOrbits_nonempty α O.2).choose_spec
    have hsc : α.SameCycle i₀ (rep (Sum.inl O)) := (Finset.mem_filter.mp hmem).2
    apply Subtype.ext; rw [hi₀]; ext k
    simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
  have hv_rep (O : permOrbits β) : v (rep (Sum.inr O)) = O := by
    obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff β O.1).mp O.2
    have hmem : rep (Sum.inr O) ∈ Finset.univ.filter fun j => β.SameCycle i₀ j :=
      hi₀ ▸ (permOrbits_nonempty β O.2).choose_spec
    have hsc : β.SameCycle i₀ (rep (Sum.inr O)) := (Finset.mem_filter.mp hmem).2
    apply Subtype.ext; rw [hi₀]; ext k
    simp only [v, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
  let toQ2 : Quotient S₁ → Quotient S₂ := Quotient.lift (fun x => Quotient.mk S₂ (rep x)) fun x y h => by
    apply Quotient.sound
    change joinRel α β (rep x) (rep y)
    induction h with
    | rel a b hab =>
      obtain ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inl (hrep_u e).symm))
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inr (hrep_v e)))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inr (hrep_v e).symm))
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inl (hrep_u e)))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let toQ1 : Quotient S₂ → Quotient S₁ := Quotient.lift (fun i => Quotient.mk S₁ (Sum.inl (u i))) fun i j h => by
    apply Quotient.sound
    change Relation.EqvGen (bipStep u v Finset.univ) (Sum.inl (u i)) (Sum.inl (u j))
    induction h with
    | rel a b hab =>
      rcases hab with ha | hb
      · rw [(hu_same a b).mpr ha]; exact Relation.EqvGen.refl _
      · have h1 : Relation.EqvGen (bipStep u v Finset.univ) (Sum.inl (u a)) (Sum.inr (v a)) :=
          Relation.EqvGen.rel _ _ ⟨a, Finset.mem_univ a, Or.inl ⟨rfl, rfl⟩⟩
        have h2 : Relation.EqvGen (bipStep u v Finset.univ) (Sum.inr (v b)) (Sum.inl (u b)) :=
          Relation.EqvGen.rel _ _ ⟨b, Finset.mem_univ b, Or.inr ⟨rfl, rfl⟩⟩
        rw [(hv_same a b).mpr hb] at h1
        exact Relation.EqvGen.trans _ _ _ h1 h2
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  refine Fintype.card_congr ⟨toQ2, toQ1, ?_, ?_⟩
  · intro x
    induction x using Quotient.ind with | _ a =>
    cases a with
    | inl O =>
      change Quotient.mk S₁ (Sum.inl (u (rep (Sum.inl O)))) = Quotient.mk S₁ (Sum.inl O)
      rw [hu_rep O]
    | inr O =>
      change Quotient.mk S₁ (Sum.inl (u (rep (Sum.inr O)))) = Quotient.mk S₁ (Sum.inr O)
      apply Quotient.sound
      have h := Relation.EqvGen.rel (r := bipStep u v Finset.univ)
        (Sum.inl (u (rep (Sum.inr O)))) (Sum.inr (v (rep (Sum.inr O))))
        ⟨rep (Sum.inr O), Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      rwa [hv_rep O] at h
  · intro y
    induction y using Quotient.ind with | _ i =>
    change Quotient.mk S₂ (rep (Sum.inl (u i))) = Quotient.mk S₂ i
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (hrep_u i).symm))

/-- Predicate: `π₁, π₂, π₃` share NO common 2-cycle on `Fin t`. -/
private def NoCommonPair {t : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin t)) : Prop :=
  ∀ i : Fin t, ¬ (π₁ i ≠ i ∧ π₁ (π₁ i) = i ∧ π₂ i = π₁ i ∧ π₂ (π₁ i) = i ∧ π₃ i = π₁ i ∧ π₃ (π₁ i) = i)

/-- Triple-join deficit: for any 3 derangements with no common 2-cycle on `Fin t`,
at least one of the three pairwise joins has at most `4t / 9` blocks (`18 * j ≤ 8 * t`). -/
private lemma triple_join_deficit {t : ℕ} {π₁ π₂ π₃ : Equiv.Perm (Fin t)}
    (hd₁ : ∀ i, π₁ i ≠ i) (hd₂ : ∀ i, π₂ i ≠ i) (hd₃ : ∀ i, π₃ i ≠ i)
    (hnc : NoCommonPair π₁ π₂ π₃) :
    18 * joinComp π₁ π₂ ≤ 8 * t ∨ 18 * joinComp π₂ π₃ ≤ 8 * t ∨ 18 * joinComp π₃ π₁ ≤ 8 * t := by
  classical
  let blk (α β : Equiv.Perm (Fin t)) (i : Fin t) : Finset (Fin t) :=
    Finset.univ.filter fun j => joinRel α β i j
  have hblk_card_sum (α β : Equiv.Perm (Fin t)) :
      (∑ i : Fin t, (1 : ℚ) / ((blk α β i).card : ℚ)) = (joinComp α β : ℚ) := by
    let S := joinSetoid α β
    have hpart : (Finset.univ : Finset (Fin t)) =
        (Finset.univ : Finset (Quotient S)).biUnion fun q => Finset.univ.filter fun i => Quotient.mk S i = q := by
      ext i; simp
    have hdisj : ((Finset.univ : Finset (Quotient S)) : Set (Quotient S)).PairwiseDisjoint
        (fun q => Finset.univ.filter fun i => Quotient.mk S i = q) := by
      intro q₁ _ q₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    have hterm (q : Quotient S) :
        (∑ i ∈ Finset.univ.filter fun i => Quotient.mk S i = q, (1 : ℚ) / ((blk α β i).card : ℚ)) = 1 := by
      obtain ⟨i₀, rfl⟩ := Quotient.exists_rep q
      have hset_eq : (Finset.univ.filter fun i => Quotient.mk S i = Quotient.mk S i₀) = blk α β i₀ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk]
        exact ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
      rw [hset_eq]
      have hsame (i : Fin t) (hi : i ∈ blk α β i₀) : blk α β i = blk α β i₀ := by
        have hrel : joinRel α β i₀ i := (Finset.mem_filter.mp hi).2
        ext k; simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hk => Relation.EqvGen.trans _ _ _ hrel hk,
               fun hk => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel) hk⟩
      have hne : (blk α β i₀).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Relation.EqvGen.refl _⟩⟩
      have hpos : ((blk α β i₀).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      rw [Finset.sum_congr rfl fun i hi => by rw [hsame i hi], Finset.sum_const, nsmul_eq_mul]
      field_simp [hpos]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rfl
  have hblk_ge2 (α β : Equiv.Perm (Fin t)) (hd : ∀ i, α i ≠ i) (i : Fin t) : 2 ≤ (blk α β i).card := by
    have h1 : i ∈ blk α β i := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Relation.EqvGen.refl _⟩
    have h2 : α i ∈ blk α β i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (α i), Relation.EqvGen.rel _ _ (Or.inl ⟨1, by simp⟩)⟩
    have hsub : ({i, α i} : Finset (Fin t)) ⊆ blk α β i := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    calc 2 = ({i, α i} : Finset (Fin t)).card := (Finset.card_pair (hd i).symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hblk_ge3 (i : Fin t) :
      3 ≤ (blk π₁ π₂ i).card ∨ 3 ≤ (blk π₂ π₃ i).card ∨ 3 ≤ (blk π₃ π₁ i).card := by
    by_contra h
    push Not at h
    have h12 : (blk π₁ π₂ i).card = 2 := by have := hblk_ge2 π₁ π₂ hd₁ i; omega
    have h23 : (blk π₂ π₃ i).card = 2 := by have := hblk_ge2 π₂ π₃ hd₂ i; omega
    have h31 : (blk π₃ π₁ i).card = 2 := by have := hblk_ge2 π₃ π₁ hd₃ i; omega
    have heq_pair (α β : Equiv.Perm (Fin t)) (hdα : ∀ x, α x ≠ x) (hc : (blk α β i).card = 2) :
        blk α β i = {i, α i} := by
      have hsub : ({i, α i} : Finset (Fin t)) ⊆ blk α β i := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.EqvGen.refl _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ (α i), Relation.EqvGen.rel _ _ (Or.inl ⟨1, by simp⟩)⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair (hdα i).symm])).symm
    have hB12 : blk π₁ π₂ i = {i, π₁ i} := heq_pair π₁ π₂ hd₁ h12
    have hB23 : blk π₂ π₃ i = {i, π₂ i} := heq_pair π₂ π₃ hd₂ h23
    have hB31 : blk π₃ π₁ i = {i, π₃ i} := heq_pair π₃ π₁ hd₃ h31
    have hπ₁_sq : π₁ (π₁ i) = i := by
      have hmem : π₁ (π₁ i) ∈ blk π₁ π₂ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.rel _ _ (Or.inl ⟨2, by simp [sq]⟩)⟩
      rw [hB12, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (hd₁ (π₁ i))
    have hπ₂_i : π₂ i = π₁ i := by
      have hmem : π₂ i ∈ blk π₁ π₂ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.rel _ _ (Or.inr ⟨1, by simp⟩)⟩
      rw [hB12, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left (hd₂ i)
    have hπ₂_sq : π₂ (π₁ i) = i := by
      rw [← hπ₂_i]
      have hmem : π₂ (π₂ i) ∈ blk π₂ π₃ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.rel _ _ (Or.inl ⟨2, by simp [sq]⟩)⟩
      rw [hB23, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (hd₂ (π₂ i))
    have hπ₃_i : π₃ i = π₁ i := by
      have hmem : π₃ i ∈ blk π₂ π₃ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.rel _ _ (Or.inr ⟨1, by simp⟩)⟩
      rw [hB23, hπ₂_i, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left (hd₃ i)
    have hπ₃_sq : π₃ (π₁ i) = i := by
      rw [← hπ₃_i]
      have hmem : π₃ (π₃ i) ∈ blk π₃ π₁ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.rel _ _ (Or.inl ⟨2, by simp [sq]⟩)⟩
      rw [hB31, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (hd₃ (π₃ i))
    exact hnc i ⟨hd₁ i, hπ₁_sq, hπ₂_i, hπ₂_sq, hπ₃_i, hπ₃_sq⟩
  have hpt (i : Fin t) :
      ((1 : ℚ) / 2 - 1 / ((blk π₁ π₂ i).card : ℚ)) +
      ((1 : ℚ) / 2 - 1 / ((blk π₂ π₃ i).card : ℚ)) +
      ((1 : ℚ) / 2 - 1 / ((blk π₃ π₁ i).card : ℚ)) ≥ (1 : ℚ) / 6 := by
    have h1 : (1 : ℚ) / ((blk π₁ π₂ i).card : ℚ) ≤ 1 / 2 := by
      have : (2 : ℚ) ≤ ((blk π₁ π₂ i).card : ℚ) := by exact_mod_cast hblk_ge2 π₁ π₂ hd₁ i
      exact one_div_le_one_div_of_le (by norm_num) this
    have h2 : (1 : ℚ) / ((blk π₂ π₃ i).card : ℚ) ≤ 1 / 2 := by
      have : (2 : ℚ) ≤ ((blk π₂ π₃ i).card : ℚ) := by exact_mod_cast hblk_ge2 π₂ π₃ hd₂ i
      exact one_div_le_one_div_of_le (by norm_num) this
    have h3 : (1 : ℚ) / ((blk π₃ π₁ i).card : ℚ) ≤ 1 / 2 := by
      have : (2 : ℚ) ≤ ((blk π₃ π₁ i).card : ℚ) := by exact_mod_cast hblk_ge2 π₃ π₁ hd₃ i
      exact one_div_le_one_div_of_le (by norm_num) this
    rcases hblk_ge3 i with hg | hg | hg
    · have : (1 : ℚ) / ((blk π₁ π₂ i).card : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hg)
      linarith
    · have : (1 : ℚ) / ((blk π₂ π₃ i).card : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hg)
      linarith
    · have : (1 : ℚ) / ((blk π₃ π₁ i).card : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hg)
      linarith
  have hsum : (t : ℚ) / 6 ≤
      ((t : ℚ) / 2 - (joinComp π₁ π₂ : ℚ)) +
      ((t : ℚ) / 2 - (joinComp π₂ π₃ : ℚ)) +
      ((t : ℚ) / 2 - (joinComp π₃ π₁ : ℚ)) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hblk_card_sum] at h1
    linarith
  by_contra hnot
  push Not at hnot
  have hq1 : 8 * (t : ℚ) < 18 * (joinComp π₁ π₂ : ℚ) := by exact_mod_cast hnot.1
  have hq2 : 8 * (t : ℚ) < 18 * (joinComp π₂ π₃ : ℚ) := by exact_mod_cast hnot.2.1
  have hq3 : 8 * (t : ℚ) < 18 * (joinComp π₃ π₁ : ℚ) := by exact_mod_cast hnot.2.2
  linarith

/-- Single-triple bound on `Fin t` with no common 2-cycles:
`n^{b₁ + b₂ + b₃} * #{r : Fin t → ZMod n | P(π₁), P(π₂), P(π₃) ⊥ r} ≤ n^{2t - t/18}`. -/
private lemma triple_orth_count_mul_pow_le {n t : ℕ} [NeZero n]
    {π₁ π₂ π₃ : Equiv.Perm (Fin t)}
    (hd₁ : ∀ i, π₁ i ≠ i) (hd₂ : ∀ i, π₂ i ≠ i) (hd₃ : ∀ i, π₃ i ≠ i)
    (hnc : NoCommonPair π₁ π₂ π₃) :
    ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
      (((Finset.univ : Finset (Fin t → ZMod n)).filter
        (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card : ℝ) ≤
    (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
  classical
  have hpair_bound (α β γ : Equiv.Perm (Fin t)) (hdγ : ∀ i, γ i ≠ i)
      (hperm : ∀ r : Fin t → ZMod n,
        (PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r) → (PermOrth α r ∧ PermOrth β r))
      (hsum_b : (permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card =
        (permOrbits α).card + (permOrbits β).card + (permOrbits γ).card)
      (hj : 18 * joinComp α β ≤ 8 * t) :
      ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
        (((Finset.univ : Finset (Fin t → ZMod n)).filter
          (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card : ℝ) ≤
      (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
    let u : Fin t → permOrbits α := fun i => ⟨Finset.univ.filter fun j => α.SameCycle i j, (mem_permOrbits_iff α _).mpr ⟨i, rfl⟩⟩
    let v : Fin t → permOrbits β := fun i => ⟨Finset.univ.filter fun j => β.SameCycle i j, (mem_permOrbits_iff β _).mpr ⟨i, rfl⟩⟩
    have hcount_le :
        ((Finset.univ : Finset (Fin t → ZMod n)).filter
          (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card ≤
        n ^ (t + joinComp α β - (permOrbits α).card - (permOrbits β).card) := by
      have hbip := card_bipartite_zero_sum_le (n := n) (Finset.univ : Finset (Fin t)) u v
      rw [Finset.card_univ, Fintype.card_fin, bipComp_permOrbits_eq_joinComp α β,
        Fintype.card_coe, Fintype.card_coe] at hbip
      refine le_trans ?_ hbip
      refine Finset.card_le_card_of_injOn (fun r => fun e : (Finset.univ : Finset (Fin t)) => r e.1) ?_ ?_
      · intro r hr
        simp only [Finset.mem_coe] at hr
        have ⟨hα, hβ⟩ := hperm r (Finset.mem_filter.mp hr).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun O => ?_, fun O => ?_⟩
        · have hO := hα O.1 O.2
          trans (∑ i ∈ O.1, r i)
          · have h1 : (∑ e : (Finset.univ : Finset (Fin t)), if u e.1 = O then r e.1 else 0) =
                ∑ i : Fin t, if i ∈ O.1 then r i else 0 := by
              refine Finset.sum_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨⟨i, Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩) ?_
              intro e _
              have hiff : u e.1 = O ↔ e.1 ∈ O.1 := by
                obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff α O.1).mp O.2
                constructor
                · intro heq; rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl α _⟩
                · intro hmem
                  rw [hi₀] at hmem
                  have hsc : α.SameCycle i₀ e.1 := (Finset.mem_filter.mp hmem).2
                  apply Subtype.ext; rw [hi₀]; ext k
                  simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
              simp [hiff]
            rw [h1, ← Finset.sum_filter]
            congr 1; ext i; simp
          · exact hO
        · have hO := hβ O.1 O.2
          trans (∑ i ∈ O.1, r i)
          · have h1 : (∑ e : (Finset.univ : Finset (Fin t)), if v e.1 = O then r e.1 else 0) =
                ∑ i : Fin t, if i ∈ O.1 then r i else 0 := by
              refine Finset.sum_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨⟨i, Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩) ?_
              intro e _
              have hiff : v e.1 = O ↔ e.1 ∈ O.1 := by
                obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff β O.1).mp O.2
                constructor
                · intro heq; rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl β _⟩
                · intro hmem
                  rw [hi₀] at hmem
                  have hsc : β.SameCycle i₀ e.1 := (Finset.mem_filter.mp hmem).2
                  apply Subtype.ext; rw [hi₀]; ext k
                  simp only [v, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
              simp [hiff]
            rw [h1, ← Finset.sum_filter]
            congr 1; ext i; simp
          · exact hO
      · intro r₁ _ r₂ _ heq; ext i; exact congrFun heq ⟨i, Finset.mem_univ i⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
    have hge : (permOrbits α).card + (permOrbits β).card ≤ t + joinComp α β := by
      have := card_le_add_bipComp u v (Finset.univ : Finset (Fin t))
      rw [Finset.card_univ, Fintype.card_fin, bipComp_permOrbits_eq_joinComp α β,
        Fintype.card_coe, Fintype.card_coe] at this
      exact this
    have hγ := permOrbits_card_le_of_no_fixed hdγ
    have hexp_nat : (permOrbits α).card + (permOrbits β).card + (permOrbits γ).card +
        (t + joinComp α β - (permOrbits α).card - (permOrbits β).card) =
        t + joinComp α β + (permOrbits γ).card := by omega
    have hexp_real : ((t + joinComp α β + (permOrbits γ).card : ℕ) : ℝ) ≤ 2 * (t : ℝ) - (t : ℝ) / 18 := by
      have h1 : (18 : ℝ) * (joinComp α β : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hj
      have h2 : (2 : ℝ) * ((permOrbits γ).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hγ
      push_cast
      linarith
    calc ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
          (((Finset.univ : Finset (Fin t → ZMod n)).filter
            (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card : ℝ)
        ≤ (n : ℝ) ^ ((permOrbits α).card + (permOrbits β).card + (permOrbits γ).card) *
          (n : ℝ) ^ (t + joinComp α β - (permOrbits α).card - (permOrbits β).card) := by
            rw [hsum_b]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount_le) (by positivity)
      _ = (n : ℝ) ^ ((t + joinComp α β + (permOrbits γ).card : ℕ) : ℝ) := by
            rw [← pow_add, hexp_nat, Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_real
  rcases triple_join_deficit hd₁ hd₂ hd₃ hnc with h12 | h23 | h31
  · exact hpair_bound π₁ π₂ π₃ hd₃ (fun _ h => ⟨h.1, h.2.1⟩) rfl h12
  · exact hpair_bound π₂ π₃ π₁ hd₁ (fun _ h => ⟨h.2.1, h.2.2⟩) (by omega) h23
  · exact hpair_bound π₃ π₁ π₂ hd₂ (fun _ h => ⟨h.2.2, h.1⟩) (by omega) h31

/- ### Section 4: Common 2-cycles, matching counts, geometric tail, and main limit `exp(-1/2)` -/

/-- Set of common 2-cycles shared by all three permutations `π₁, π₂, π₃` on `Fin d`. -/
private noncomputable def commonPairs {d : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin d)) :
    Finset (Finset (Fin d)) := by
  classical
  exact Finset.univ.filter fun e : Finset (Fin d) =>
    ∃ i j : Fin d, i ≠ j ∧ e = {i, j} ∧
      π₁ i = j ∧ π₁ j = i ∧ π₂ i = j ∧ π₂ j = i ∧ π₃ i = j ∧ π₃ j = i

/-- Set of all `p`-matchings (sets of `p` pairwise disjoint 2-element subsets) on `α`. -/
private noncomputable def matchingsOn (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) :
    Finset (Finset (Finset α)) := by
  classical
  exact Finset.univ.filter fun P : Finset (Finset α) =>
    P.card = p ∧ (∀ e ∈ P, e.card = 2) ∧ (P : Set (Finset α)).PairwiseDisjoint id

/-- Exact count of `p`-matchings on a finite set of cardinality `d`:
`|matchingsOn α p| * (2^p * p! * (d - 2p)!) = d!`. -/
private lemma card_matchingsOn {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ)
    (h2p : 2 * p ≤ Fintype.card α) :
    (matchingsOn α p).card * (2 ^ p * p.factorial * (Fintype.card α - 2 * p).factorial) =
    (Fintype.card α).factorial := by
  classical
  induction p generalizing α with
  | zero =>
    have h0 : matchingsOn α 0 = {∅} := by
      ext P
      simp only [matchingsOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    rw [h0, Finset.card_singleton]; simp
  | succ p ih =>
    set d := Fintype.card α
    -- Double count pairs `(P, (a, b))` where `P ∈ matchingsOn α (p + 1)` and `{a, b} ∈ P` (`a ≠ b`)
    let Pairs := (Finset.univ : Finset (α × α)).filter fun ab => ab.1 ≠ ab.2
    let Good := (matchingsOn α (p + 1) ×ˢ Pairs).filter fun x => ({x.2.1, x.2.2} : Finset α) ∈ x.1
    -- Count 1: Fix `P ∈ matchingsOn α (p + 1)`; there are `2 * (p + 1)` choices of `(a, b)` with `{a, b} ∈ P`
    have hcnt1 : Good.card = (matchingsOn α (p + 1)).card * (2 * (p + 1)) := by
      have hfib (P : Finset (Finset α)) (hP : P ∈ matchingsOn α (p + 1)) :
          (Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) ∈ P).card = 2 * (p + 1) := by
        obtain ⟨hPcard, hP2, _⟩ := (Finset.mem_filter.mp hP).2
        have hpart : Pairs.filter (fun ab => ({ab.1, ab.2} : Finset α) ∈ P) =
            P.biUnion fun e => Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) = e := by
          ext ab; simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨h1, h2⟩ => ⟨_, h2, h1, rfl⟩, fun ⟨_, h1, h2, h3⟩ => ⟨h2, h3.symm ▸ h1⟩⟩
        rw [hpart, Finset.card_biUnion]
        · have heach (e : Finset α) (he : e ∈ P) :
              (Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) = e).card = 2 := by
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hP2 e he)
            have hset : Pairs.filter (fun ab => ({ab.1, ab.2} : Finset α) = {x, y}) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩
              simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨hab, hpair⟩
                have ha : a ∈ ({x, y} : Finset α) := hpair ▸ Finset.mem_insert_self a {b}
                have hb : b ∈ ({x, y} : Finset α) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hab
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact absurd rfl hab
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨hxy, rfl⟩
                · exact ⟨hxy.symm, Finset.pair_comm a b⟩
            rw [hset, Finset.card_pair]
            intro h; exact hxy (Prod.mk.inj h).1
          rw [Finset.sum_congr rfl heach, Finset.sum_const, hPcard, smul_eq_mul, mul_comm]
        · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro ab h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hpart : Good = (matchingsOn α (p + 1)).biUnion fun P =>
          (Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) ∈ P).image fun ab => (P, ab) := by
        ext ⟨P, ab⟩
        simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hP, hab⟩, hmem⟩; exact ⟨P, hP, ab, ⟨hab, hmem⟩, rfl, rfl⟩
        · rintro ⟨P', hP', ab', ⟨hab', hmem'⟩, rfl, rfl⟩; exact ⟨⟨hP', hab'⟩, hmem'⟩
      rw [hpart, Finset.card_biUnion]
      · refine (Finset.sum_congr rfl fun P hP => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hfib P hP]
      · intro P₁ _ P₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    -- Count 2: Fix `(a, b) ∈ Pairs`; removing `{a, b}` bijects with `matchingsOn {x : α // x ≠ a ∧ x ≠ b} p`
    have hcnt2 : Good.card * (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) = d.factorial := by
      have hfib_ab (ab : α × α) (hab : ab ∈ Pairs) :
          ((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).card *
            (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) = (d - 2).factorial := by
        have hne : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
        let β := {x : α // x ≠ ab.1 ∧ x ≠ ab.2}
        have hβ_card : Fintype.card β = d - 2 := by
          have hsub : ({ab.1, ab.2} : Finset α).card = 2 := Finset.card_pair hne
          have heq : Fintype.card β = (Finset.univ \ ({ab.1, ab.2} : Finset α)).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp [not_or]
          rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hsub]
        have hbij :
            ((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).card =
            (matchingsOn β p).card := by
          let lift (Q : Finset (Finset β)) : Finset (Finset α) :=
            insert {ab.1, ab.2} (Q.image fun e => e.image Subtype.val)
          refine (Finset.card_bij (fun Q _ => lift Q) ?_ ?_ ?_).symm
          · intro Q hQ
            obtain ⟨hQc, hQ2, hQdisj⟩ := (Finset.mem_filter.mp hQ).2
            have hnot : ({ab.1, ab.2} : Finset α) ∉ Q.image fun e => e.image Subtype.val := by
              intro hm
              obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
              have ha : ab.1 ∈ e.image Subtype.val := heq.symm ▸ Finset.mem_insert_self ab.1 {ab.2}
              obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ha
              exact x.2.1 hx
            have hinj_img : Set.InjOn (fun e : Finset β => e.image Subtype.val) Q := fun e₁ _ e₂ _ h =>
              Finset.image_injective Subtype.val_injective h
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
              Finset.mem_insert_self _ _⟩
            · dsimp only [lift]
              rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj_img, hQc]
            · intro e he
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact Finset.card_pair hne
              · obtain ⟨e', he'', rfl⟩ := Finset.mem_image.mp he'
                rw [Finset.card_image_of_injective _ Subtype.val_injective, hQ2 e' he'']
            · intro e₁ he₁ e₂ he₂ hne'
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              rcases Finset.mem_insert.mp he₁ with rfl | h1' <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
              · exact hne' rfl
              · obtain ⟨e₂', _, rfl⟩ := Finset.mem_image.mp h2'
                obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx₂
                rcases Finset.mem_insert.mp hx₁ with h | h
                · exact y.2.1 h
                · exact y.2.2 (Finset.mem_singleton.mp h)
              · obtain ⟨e₁', _, rfl⟩ := Finset.mem_image.mp h1'
                obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx₁
                rcases Finset.mem_insert.mp hx₂ with h | h
                · exact y.2.1 h
                · exact y.2.2 (Finset.mem_singleton.mp h)
              · obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp h1'
                obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp h2'
                obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
                obtain ⟨y₂, hy₂, hyeq⟩ := Finset.mem_image.mp hx₂
                have hy : y₁ = y₂ := Subtype.ext hyeq.symm
                subst hy
                exact Finset.disjoint_left.mp (hQdisj he₁' he₂' fun h => hne' (by rw [h])) hy₁ hy₂
          · intro Q₁ hQ₁ Q₂ hQ₂ heq
            have hnot (Q : Finset (Finset β)) : ({ab.1, ab.2} : Finset α) ∉ Q.image fun e => e.image Subtype.val := by
              intro hm; obtain ⟨e, _, heq'⟩ := Finset.mem_image.mp hm
              have ha : ab.1 ∈ e.image Subtype.val := heq'.symm ▸ Finset.mem_insert_self ab.1 {ab.2}
              obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ha; exact x.2.1 hx
            have her := congrArg (fun S => S.erase ({ab.1, ab.2} : Finset α)) heq
            simp only [lift, Finset.erase_insert (hnot Q₁), Finset.erase_insert (hnot Q₂)] at her
            ext e
            constructor
            · intro he
              have hm : e.image Subtype.val ∈ Q₂.image fun e' => e'.image Subtype.val :=
                her ▸ Finset.mem_image.mpr ⟨e, he, rfl⟩
              obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp hm
              rwa [Finset.image_injective Subtype.val_injective heq'] at he'
            · intro he
              have hm : e.image Subtype.val ∈ Q₁.image fun e' => e'.image Subtype.val :=
                her.symm ▸ Finset.mem_image.mpr ⟨e, he, rfl⟩
              obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp hm
              rwa [Finset.image_injective Subtype.val_injective heq'] at he'
          · intro P hP
            have hmem : ({ab.1, ab.2} : Finset α) ∈ P := (Finset.mem_filter.mp hP).2
            obtain ⟨hPc, hP2, hPdisj⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
            let P' := P.erase {ab.1, ab.2}
            let down (e : Finset α) : Finset β := Finset.univ.filter fun x : β => x.1 ∈ e
            have hdown_img (e : Finset α) (he : e ∈ P') : (down e).image Subtype.val = e := by
              ext x
              simp only [Finset.mem_image, down, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
              constructor
              · rintro ⟨y, _, hy, rfl⟩; exact hy
              · intro hx
                have hdisj := hPdisj (Finset.mem_of_mem_erase he) hmem (Finset.ne_of_mem_erase he)
                have hnotab : x ∉ ({ab.1, ab.2} : Finset α) := Finset.disjoint_left.mp hdisj hx
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotab
                exact ⟨x, hnotab, hx, rfl⟩
            refine ⟨P'.image down, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
              · have hinj : Set.InjOn down P' := fun e₁ he₁ e₂ he₂ h => by
                  rw [← hdown_img e₁ he₁, ← hdown_img e₂ he₂, h]
                rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hmem, hPc]; omega
              · intro e he
                obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
                have h1 := hdown_img e' he'
                rw [← Finset.card_image_of_injective (down e') Subtype.val_injective, h1]
                exact hP2 e' (Finset.mem_of_mem_erase he')
              · intro e₁ he₁ e₂ he₂ hne'
                obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp he₁
                obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp he₂
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                exact Finset.disjoint_left.mp
                  (hPdisj (Finset.mem_of_mem_erase he₁') (Finset.mem_of_mem_erase he₂') fun h => hne' (by rw [h]))
                  (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
            · dsimp only [lift]
              have himg_eq : (P'.image down).image (fun e => e.image Subtype.val) = P' := by
                ext e
                simp only [Finset.mem_image]
                constructor
                · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; rwa [hdown_img e' he']
                · intro he; exact ⟨down e, ⟨e, he, rfl⟩, hdown_img e he⟩
              rw [himg_eq, Finset.insert_erase hmem]
        rw [hbij]
        have hih := ih (α := β) (by rw [hβ_card]; omega)
        rw [hβ_card] at hih
        simpa [show d - 2 - 2 * p = d - 2 * (p + 1) by omega] using hih
      have hpart : Good = Pairs.biUnion fun ab =>
          ((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).image fun P => (P, ab) := by
        ext ⟨P, ab⟩
        simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hP, hab⟩, hmem⟩; exact ⟨ab, hab, P, ⟨hP, hmem⟩, rfl, rfl⟩
        · rintro ⟨ab', hab', P', ⟨hP', hmem'⟩, rfl, rfl⟩; exact ⟨⟨hP', hab'⟩, hmem'⟩
      have hPairs_card : Pairs.card = d * (d - 1) := by
        have hdiag : Pairs = Finset.univ \ (Finset.univ.image fun a : α => (a, a)) := by
          ext ⟨a, b⟩; simp [Pairs]
        rw [hdiag, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
        change d * d - d = d * (d - 1)
        cases d with
        | zero => simp
        | succ d' =>
          calc (d' + 1) * (d' + 1) - (d' + 1) = (d' + 1) * d' + (d' + 1) - (d' + 1) := by ring
            _ = (d' + 1) * d' := Nat.add_sub_cancel _ _
      rw [hpart, Finset.card_biUnion, Finset.sum_mul]
      · have heach (ab : α × α) (hab : ab ∈ Pairs) :
            (((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).image fun P => (P, ab)).card *
              (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) = (d - 2).factorial := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          exact hfib_ab ab hab
        rw [Finset.sum_congr rfl heach, Finset.sum_const, hPairs_card, smul_eq_mul]
        have hd2 : 2 ≤ d := by omega
        calc d * (d - 1) * (d - 2).factorial = d * ((d - 1) * (d - 2).factorial) := by ring
          _ = d * (d - 1).factorial := by
              rw [show d - 1 = (d - 2) + 1 by omega, Nat.factorial_succ]
          _ = d.factorial := by
              rw [show d = (d - 1) + 1 by omega, Nat.factorial_succ, Nat.add_sub_cancel]
      · intro ab₁ _ ab₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    rw [hcnt1] at hcnt2
    calc (matchingsOn α (p + 1)).card * (2 ^ (p + 1) * (p + 1).factorial * (d - 2 * (p + 1)).factorial)
        = (matchingsOn α (p + 1)).card * (2 * (p + 1)) * (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) := by
            rw [pow_succ, Nat.factorial_succ]; ring
      _ = d.factorial := hcnt2

/-- Factoring out the `p` common 2-cycles of a derangement triple `(π₁, π₂, π₃)` on `Fin d`
gives `n^{b₁ + b₂ + b₃} * CountNZ(π₁, π₂, π₃) ≤ n^{2d - t/18}` where `t = d - 2p`. -/
private lemma derangement_triple_bound {n d : ℕ} [NeZero n]
    {π₁ π₂ π₃ : Equiv.Perm (Fin d)}
    (hd₁ : ∀ i, π₁ i ≠ i) (hd₂ : ∀ i, π₂ i ≠ i) (hd₃ : ∀ i, π₃ i ≠ i) :
    let p := (commonPairs π₁ π₂ π₃).card
    let t := d - 2 * p
    ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
      (((Finset.univ : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
        (fun r : Fin d → {x : ZMod n // x ≠ 0} => PermOrth π₁ (fun i => (r i).1) ∧ PermOrth π₂ (fun i => (r i).1) ∧
          PermOrth π₃ (fun i => (r i).1))).card : ℝ) ≤
    (n : ℝ) ^ (2 * (d : ℝ) - (t : ℝ) / 18) := by
  classical
  intro p t
  let P := commonPairs π₁ π₂ π₃
  have hP_disj : (P : Set (Finset (Fin d))).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨i₁, j₁, hij₁, rfl, h1a, h1b, _, _, _, _⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨i₂, j₂, hij₂, rfl, h2a, h2b, _, _, _, _⟩ := (Finset.mem_filter.mp he₂).2
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx₁' : x = i₁ ∨ x = j₁ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₁
    have hx₂' : x = i₂ ∨ x = j₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₂
    apply hne
    rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
    · subst h; rw [← h1a, h2a]
    · subst h; rw [← h1a, h2b, Finset.pair_comm]
    · subst h; rw [← h1b, h2a, Finset.pair_comm]
    · subst h; rw [← h1b, h2b]
  have hP_card2 (e : Finset (Fin d)) (he : e ∈ P) : e.card = 2 := by
    obtain ⟨i, j, hij, rfl, _⟩ := (Finset.mem_filter.mp he).2
    exact Finset.card_pair hij
  let U : Finset (Fin d) := P.biUnion id
  have hU_card : U.card = 2 * p := by
    rw [Finset.card_biUnion hP_disj]
    simp_rw [id_eq]
    have : ∑ e ∈ P, e.card = ∑ _e ∈ P, 2 := Finset.sum_congr rfl hP_card2
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2p_le : 2 * p ≤ d := by
    have := (Finset.card_le_univ U).trans_eq (Fintype.card_fin d)
    omega
  let R : Finset (Fin d) := Finset.univ \ U
  have hR_card : R.card = t := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
  -- Each `π_k` preserves `U` and `R`, and its orbits split into `P` plus the orbits on `R`
  have hP_orbits (π : Equiv.Perm (Fin d))
      (hπP : ∀ e ∈ P, ∃ i j : Fin d, i ≠ j ∧ e = {i, j} ∧ π i = j ∧ π j = i) :
      P ⊆ permOrbits π ∧ (∀ x ∈ R, π x ∈ R) := by
    constructor
    · intro e he
      obtain ⟨i, j, hij, rfl, h1, h2⟩ := hπP e he
      rw [mem_permOrbits_iff]
      refine ⟨i, ?_⟩
      ext k
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl)
        · exact Equiv.Perm.SameCycle.refl π k
        · exact ⟨1, by simp [h1]⟩
      · rintro ⟨m, rfl⟩
        have hstep : ∀ z : ℤ, (π ^ z) i = i ∨ (π ^ z) i = j := fun z => by
          induction z using Int.induction_on with
          | zero => left; simp
          | succ k ih =>
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, h1]
            · left; rw [h, h2]
          | pred k ih =>
            have hi1 : π⁻¹ i = j := by rw [← h2]; simp
            have hj1 : π⁻¹ j = i := by rw [← h1]; simp
            rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, hi1]
            · left; rw [h, hj1]
        exact hstep m
    · intro x hx
      have hx_notU : x ∉ U := (Finset.mem_sdiff.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hπU => hx_notU ?_⟩
      obtain ⟨e, heP, hπe⟩ := Finset.mem_biUnion.mp hπU
      obtain ⟨i, j, _, rfl, h1, h2⟩ := hπP e heP
      refine Finset.mem_biUnion.mpr ⟨{i, j}, heP, ?_⟩
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hπe ⊢
      rcases hπe with h | h
      · right; exact π.injective (h.trans h2.symm)
      · left; exact π.injective (h.trans h1.symm)
  have hP1 := hP_orbits π₁ fun e he => by obtain ⟨i, j, hij, rfl, h1, h2, _⟩ := (Finset.mem_filter.mp he).2; exact ⟨i, j, hij, rfl, h1, h2⟩
  have hP2 := hP_orbits π₂ fun e he => by obtain ⟨i, j, hij, rfl, _, _, h1, h2, _⟩ := (Finset.mem_filter.mp he).2; exact ⟨i, j, hij, rfl, h1, h2⟩
  have hP3 := hP_orbits π₃ fun e he => by obtain ⟨i, j, hij, rfl, _, _, _, _, h1, h2⟩ := (Finset.mem_filter.mp he).2; exact ⟨i, j, hij, rfl, h1, h2⟩
  -- Restrict `π₁, π₂, π₃` to `Fin t` via an equivalence `eR : Fin t ≃ R`
  let eR : Fin t ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
  let restrictPerm (π : Equiv.Perm (Fin d)) (hR : ∀ x ∈ R, π x ∈ R) : Equiv.Perm (Fin t) :=
    have hinv : ∀ x ∈ R, π.symm x ∈ R := fun x hx => by
      by_contra hnot
      have hU : π.symm x ∈ U := by simpa [R] using hnot
      -- Since `π` maps `R` into `R` (finite), `π` is surjective on `R`, so `π⁻¹` maps `R` into `R`
      have hsurj : Set.SurjOn π (R : Set (Fin d)) (R : Set (Fin d)) :=
        Finset.surjOn_of_injOn_of_card_le π (fun a ha => hR a ha) (fun a _ b _ h => π.injective h) le_rfl
      obtain ⟨y, hyR, hyx⟩ := hsurj hx
      have : π.symm x = y := π.injective (by simpa using hyx.symm)
      exact hnot (this ▸ hyR)
    { toFun := fun i => eR.symm ⟨π (eR i).1, hR _ (eR i).2⟩
      invFun := fun i => eR.symm ⟨π.symm (eR i).1, hinv _ (eR i).2⟩
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  let σ₁ := restrictPerm π₁ hP1.2
  let σ₂ := restrictPerm π₂ hP2.2
  let σ₃ := restrictPerm π₃ hP3.2
  have hσ_der (π : Equiv.Perm (Fin d)) (hd : ∀ x, π x ≠ x) (hR : ∀ x ∈ R, π x ∈ R) :
      ∀ i : Fin t, restrictPerm π hR i ≠ i := by
    intro i h
    have h1 := congrArg (fun k => (eR k).1) h
    simp only [restrictPerm, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h1
    exact hd (eR i).1 h1
  have hσ_nc : NoCommonPair σ₁ σ₂ σ₃ := by
    intro i ⟨h1, h2, h3, h4, h5, h6⟩
    let a := (eR i).1
    let b := (eR (σ₁ i)).1
    have hab : a ≠ b := fun h => h1 (eR.injective (Subtype.ext h.symm))
    have haR : a ∈ R := (eR i).2
    have hmemP : ({a, b} : Finset (Fin d)) ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hab, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change π₁ (eR i).1 = (eR (σ₁ i)).1; simp [σ₁, restrictPerm]
      · have := congrArg (fun k => (eR k).1) h2; change π₁ (eR (σ₁ i)).1 = (eR i).1; simpa [σ₁, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h3; change π₂ (eR i).1 = (eR (σ₁ i)).1; simpa [σ₂, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h4; change π₂ (eR (σ₁ i)).1 = (eR i).1; simpa [σ₂, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h5; change π₃ (eR i).1 = (eR (σ₁ i)).1; simpa [σ₃, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h6; change π₃ (eR (σ₁ i)).1 = (eR i).1; simpa [σ₃, restrictPerm] using this
    exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_biUnion.mpr ⟨{a, b}, hmemP, Finset.mem_insert_self a {b}⟩)
  -- Helper: `(eR ((restrictPerm π hR ^ m) i)).1 = (π ^ m) (eR i).1`
  have hpow_restrict (π : Equiv.Perm (Fin d)) (hR : ∀ x ∈ R, π x ∈ R) (m : ℤ) (i : Fin t) :
      (eR (((restrictPerm π hR) ^ m) i)).1 = (π ^ m) (eR i).1 := by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_one, Equiv.Perm.mul_apply]
      have h1 : (eR ((restrictPerm π hR) (((restrictPerm π hR) ^ (k : ℤ)) i))).1 =
          π (eR (((restrictPerm π hR) ^ (k : ℤ)) i)).1 := by simp [restrictPerm]
      rw [h1, ih]
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have h1 : (eR ((restrictPerm π hR)⁻¹ (((restrictPerm π hR) ^ (-(k : ℤ))) i))).1 =
          π⁻¹ (eR (((restrictPerm π hR) ^ (-(k : ℤ))) i)).1 := by
        change (eR ((restrictPerm π hR).symm _)).1 = π.symm _
        simp [restrictPerm]
      rw [h1, ih]
  -- Orbit count relation: `(permOrbits π).card = p + (permOrbits σ).card`
  have horb_card (π : Equiv.Perm (Fin d)) (hPsub : P ⊆ permOrbits π) (hR : ∀ x ∈ R, π x ∈ R) :
      (permOrbits π).card = p + (permOrbits (restrictPerm π hR)).card := by
    have hsc_iff (i j : Fin t) :
        (restrictPerm π hR).SameCycle i j ↔ π.SameCycle (eR i).1 (eR j).1 := by
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨m, (hpow_restrict π hR m i).symm⟩
      · rintro ⟨m, hm⟩; exact ⟨m, eR.injective (Subtype.ext ((hpow_restrict π hR m i).trans hm))⟩
    have hpowR_mem (x : Fin d) (hxR : x ∈ R) (m : ℤ) : (π ^ m) x ∈ R := by
      have h1 := hpow_restrict π hR m (eR.symm ⟨x, hxR⟩)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1]
      exact (eR (((restrictPerm π hR) ^ m) (eR.symm ⟨x, hxR⟩))).2
    have hsdiff : ((permOrbits π) \ P).card = (permOrbits (restrictPerm π hR)).card := by
      refine (Finset.card_bij (fun O _ => O.image fun i => (eR i).1) ?_ ?_ ?_).symm
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff _ O).mp hO
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [mem_permOrbits_iff]
          refine ⟨(eR i).1, ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hsc, rfl⟩; exact (hsc_iff i j).mp hsc
          · intro hsc
            have hxR : x ∈ R := by obtain ⟨m, rfl⟩ := hsc; exact hpowR_mem (eR i).1 (eR i).2 m
            exact ⟨eR.symm ⟨x, hxR⟩, (hsc_iff i _).mpr (by simpa using hsc), by simp⟩
        · intro hmemP
          have h1 : (eR i).1 ∈ U := Finset.mem_biUnion.mpr ⟨_, hmemP,
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl _ i⟩, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (eR i).2).2 h1
      · intro O₁ _ O₂ _ heq
        exact Finset.image_injective (fun a b h => eR.injective (Subtype.ext h)) heq
      · intro O hO
        have hO_orb := (Finset.mem_sdiff.mp hO).1
        have hO_notP := (Finset.mem_sdiff.mp hO).2
        obtain ⟨x, hxO⟩ := permOrbits_nonempty π hO_orb
        have hxR : x ∈ R := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU => hO_notP ?_⟩
          obtain ⟨e, heP, hxe⟩ := Finset.mem_biUnion.mp hxU
          have hdisj := permOrbits_disjoint π hO_orb (hPsub heP)
          by_cases hOe : O = e
          · exact hOe ▸ heP
          · exact absurd hxe (Finset.disjoint_left.mp (hdisj hOe) hxO)
        let i := eR.symm ⟨x, hxR⟩
        refine ⟨Finset.univ.filter fun j => (restrictPerm π hR).SameCycle i j,
          (mem_permOrbits_iff _ _).mpr ⟨i, rfl⟩, ?_⟩
        obtain ⟨x₀, hx₀⟩ := (mem_permOrbits_iff π O).mp hO_orb
        rw [hx₀] at hxO ⊢
        have hsc0 : π.SameCycle x₀ x := (Finset.mem_filter.mp hxO).2
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hsc, rfl⟩
          exact hsc0.trans (by simpa [i] using (hsc_iff i j).mp hsc)
        · intro hscy
          have hxy : π.SameCycle x y := hsc0.symm.trans hscy
          have hyR : y ∈ R := by obtain ⟨m, rfl⟩ := hxy; exact hpowR_mem x hxR m
          exact ⟨eR.symm ⟨y, hyR⟩, (hsc_iff i _).mpr (by simpa [i] using hxy), by simp⟩
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hPsub
    have hP_card_eq : P.card = p := rfl
    omega
  -- Count bound: `CountNZ d ≤ (n - 1)^p * Count_all(σ₁, σ₂, σ₃)`
  have hcount_split :
      ((Finset.univ : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
        (fun r => PermOrth π₁ (fun i => (r i).1) ∧ PermOrth π₂ (fun i => (r i).1) ∧
          PermOrth π₃ (fun i => (r i).1))).card ≤
      (n - 1) ^ p *
        ((Finset.univ : Finset (Fin t → ZMod n)).filter
          (fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r)).card := by
    let repP (e : P) : Fin d := (Finset.card_pos.mp (by rw [hP_card2 e.1 e.2]; decide)).choose
    have hrepP_mem (e : P) : repP e ∈ e.1 := (Finset.card_pos.mp (by rw [hP_card2 e.1 e.2]; decide)).choose_spec
    let SolR := (Finset.univ : Finset (Fin t → ZMod n)).filter fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r
    have hcard_prod : ((Finset.univ : Finset (P → {x : ZMod n // x ≠ 0})) ×ˢ SolR).card =
        (n - 1) ^ p * SolR.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
    rw [← hcard_prod]
    have horb_lift (π : Equiv.Perm (Fin d)) (hR : ∀ x ∈ R, π x ∈ R) (i : Fin t) :
        (Finset.univ.filter fun j => (restrictPerm π hR).SameCycle i j).image (fun j => (eR j).1) ∈ permOrbits π := by
      rw [mem_permOrbits_iff]
      refine ⟨(eR i).1, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨m, rfl⟩, rfl⟩
        exact ⟨m, (hpow_restrict π hR m i).symm⟩
      · rintro ⟨m, hm⟩
        exact ⟨((restrictPerm π hR) ^ m) i, ⟨m, rfl⟩, (hpow_restrict π hR m i).trans hm⟩
    refine Finset.card_le_card_of_injOn
      (fun r => (fun e : P => r (repP e), fun i : Fin t => (r (eR i).1).1)) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe] at hr
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hr).2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff σ₁ O).mp hO
        have hsum := h1 _ (horb_lift π₁ hP1.2 i)
        rwa [Finset.sum_image (fun a _ b _ h => eR.injective (Subtype.ext h))] at hsum
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff σ₂ O).mp hO
        have hsum := h2 _ (horb_lift π₂ hP2.2 i)
        rwa [Finset.sum_image (fun a _ b _ h => eR.injective (Subtype.ext h))] at hsum
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff σ₃ O).mp hO
        have hsum := h3 _ (horb_lift π₃ hP3.2 i)
        rwa [Finset.sum_image (fun a _ b _ h => eR.injective (Subtype.ext h))] at hsum
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_coe] at hr₁ hr₂
      have heq1 := (Prod.mk.inj heq).1
      have heq2 := (Prod.mk.inj heq).2
      ext x
      by_cases hxU : x ∈ U
      · obtain ⟨e, heP, hxe⟩ := Finset.mem_biUnion.mp hxU
        obtain ⟨a, b, hab, rfl, _⟩ := (Finset.mem_filter.mp heP).2
        have hsum₁ := (Finset.mem_filter.mp hr₁).2.1 {a, b} (hP1.1 heP)
        have hsum₂ := (Finset.mem_filter.mp hr₂).2.1 {a, b} (hP1.1 heP)
        rw [Finset.sum_pair hab] at hsum₁ hsum₂
        have hrep := hrepP_mem ⟨{a, b}, heP⟩
        have hreq := congrArg Subtype.val (congrFun heq1 ⟨{a, b}, heP⟩)
        have hxe' : x = a ∨ x = b := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxe
        have hrep' : repP ⟨{a, b}, heP⟩ = a ∨ repP ⟨{a, b}, heP⟩ = b := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hrep
        rcases hrep' with hr | hr <;> rw [hr] at hreq <;> rcases hxe' with rfl | rfl
        · exact hreq
        · linear_combination hsum₁ - hsum₂ - hreq
        · linear_combination hsum₁ - hsum₂ - hreq
        · exact hreq
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
        have h1 := congrFun heq2 (eR.symm ⟨x, hxR⟩)
        simpa using h1
  -- Combine with `triple_orth_count_mul_pow_le` on `Fin t`
  have htb := triple_orth_count_mul_pow_le (n := n) (hσ_der π₁ hd₁ hP1.2)
    (hσ_der π₂ hd₂ hP2.2) (hσ_der π₃ hd₃ hP3.2) hσ_nc
  have hb1 := horb_card π₁ hP1.1 hP1.2
  have hb2 := horb_card π₂ hP2.1 hP2.2
  have hb3 := horb_card π₃ hP3.1 hP3.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  calc ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
        (((Finset.univ : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
          (fun r => PermOrth π₁ (fun i => (r i).1) ∧ PermOrth π₂ (fun i => (r i).1) ∧
            PermOrth π₃ (fun i => (r i).1))).card : ℝ)
      ≤ ((n : ℝ) ^ (3 * p) * (n : ℝ) ^ ((permOrbits σ₁).card + (permOrbits σ₂).card + (permOrbits σ₃).card)) *
        (((n - 1 : ℕ) : ℝ) ^ p *
          (((Finset.univ : Finset (Fin t → ZMod n)).filter
            (fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r)).card : ℝ)) := by
          rw [hb1, hb2, hb3, show p + (permOrbits σ₁).card + (p + (permOrbits σ₂).card) + (p + (permOrbits σ₃).card) =
            3 * p + ((permOrbits σ₁).card + (permOrbits σ₂).card + (permOrbits σ₃).card) by omega, pow_add]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount_split) (by positivity)
    _ = ((n : ℝ) ^ (3 * p) * ((n - 1 : ℕ) : ℝ) ^ p) *
        ((n : ℝ) ^ ((permOrbits σ₁).card + (permOrbits σ₂).card + (permOrbits σ₃).card) *
          (((Finset.univ : Finset (Fin t → ZMod n)).filter
            (fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r)).card : ℝ)) := by ring
    _ ≤ ((n : ℝ) ^ (3 * p) * (n : ℝ) ^ p) * (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn1_le p) (by positivity))
            htb (by positivity) (by positivity)
    _ = (n : ℝ) ^ (4 * (p : ℝ)) * (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
          rw [← pow_add, show 3 * p + p = 4 * p by omega, ← Real.rpow_natCast]; push_cast; rfl
    _ = (n : ℝ) ^ (2 * (d : ℝ) - (t : ℝ) / 18) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          have hd_eq : (d : ℝ) = 2 * (p : ℝ) + (t : ℝ) := by exact_mod_cast (show d = 2 * p + t by omega)
          linarith

/- ### Section 5: Exact `t = 0` matching involution, `t > 0` error bound, and major-arc convergence -/

private lemma exists_partner_of_matching {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = Fintype.card α) (x : α) :
    ∃ y : α, y ≠ x ∧ ({x, y} : Finset α) ∈ P := by
  classical
  have hPcard : P.card = m := (Finset.mem_filter.mp hP).2.1
  have hP2 : ∀ e ∈ P, e.card = 2 := (Finset.mem_filter.mp hP).2.2.1
  have hPdisj : (P : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hP).2.2.2
  have hbiU : P.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hPdisj]
    simp_rw [id_eq]
    rw [Finset.sum_congr rfl fun e he => hP2 e he, Finset.sum_const, hPcard, smul_eq_mul, mul_comm, hm]
  have hx : x ∈ P.biUnion id := hbiU ▸ Finset.mem_univ x
  obtain ⟨e, heP, hxe⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 e heP)
  rcases Finset.mem_insert.mp hxe with rfl | hxb
  · exact ⟨b, hab.symm, heP⟩
  · rw [Finset.mem_singleton.mp hxb]
    exact ⟨a, hab, by rwa [Finset.pair_comm]⟩

/-- Given a perfect matching `P ∈ matchingsOn α m` with `2 * m = Fintype.card α`, construct the
unique fixed-point-free involution whose 2-cycles are the pairs in `P`. -/
private noncomputable def invOfMatching {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = Fintype.card α) :
    Equiv.Perm α :=
  let f : α → α := fun x => (exists_partner_of_matching P hP hm x).choose
  have hf_inv : ∀ x : α, f (f x) = x := fun x => by
    have hPdisj : (P : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hP).2.2.2
    have h1 := (exists_partner_of_matching P hP hm x).choose_spec
    have h2 := (exists_partner_of_matching P hP hm (f x)).choose_spec
    have heq : ({f x, f (f x)} : Finset α) = {f x, x} := by
      by_contra hne
      exact Finset.disjoint_left.mp (hPdisj h2.2 (by rw [Finset.pair_comm]; exact h1.2) hne)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hmem : f (f x) ∈ ({f x, x} : Finset α) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left h2.1
  ⟨f, f, hf_inv, hf_inv⟩

private lemma invOfMatching_pair_mem {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = Fintype.card α) (x : α) :
    invOfMatching P hP hm x ≠ x ∧ ({x, invOfMatching P hP hm x} : Finset α) ∈ P :=
  (exists_partner_of_matching P hP hm x).choose_spec

private lemma invOfMatching_invol {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = Fintype.card α) (x : α) :
    invOfMatching P hP hm (invOfMatching P hP hm x) = x :=
  (invOfMatching P hP hm).symm_apply_apply x

private lemma invOfMatching_apply_of_pair {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = Fintype.card α)
    {a b : α} (hab : a ≠ b) (hmem : ({a, b} : Finset α) ∈ P) :
    invOfMatching P hP hm a = b := by
  have hPdisj : (P : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hP).2.2.2
  have ⟨hne, hpair⟩ := invOfMatching_pair_mem P hP hm a
  have heq : ({a, invOfMatching P hP hm a} : Finset α) = {a, b} := by
    by_contra h
    exact Finset.disjoint_left.mp (hPdisj hpair hmem h)
      (Finset.mem_insert_self a _) (Finset.mem_insert_self a _)
  have h1 : invOfMatching P hP hm a ∈ ({a, b} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  exact h1.resolve_left hne

private lemma permOrbits_invOfMatching {m : ℕ} (P : Finset (Finset (Fin (2 * m))))
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) :
    permOrbits (invOfMatching P hP (Fintype.card_fin (2 * m)).symm) = P := by
  classical
  let π := invOfMatching P hP (Fintype.card_fin (2 * m)).symm
  have hP2 : ∀ e ∈ P, e.card = 2 := (Finset.mem_filter.mp hP).2.2.1
  have hpow (x : Fin (2 * m)) (k : ℤ) : (π ^ k) x = x ∨ (π ^ k) x = π x := by
    induction k using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h]; exact invOfMatching_invol P hP _ x)
    | pred k ih =>
      have hinv : π⁻¹ = π := by
        apply Equiv.ext; intro y
        exact π.symm_apply_eq.mpr (invOfMatching_invol P hP _ y).symm
      rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one, hinv, Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h]; exact invOfMatching_invol P hP _ x)
  have horb (x : Fin (2 * m)) :
      (Finset.univ.filter fun y => π.SameCycle x y) = {x, π x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩; exact hpow x k
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl π y
      · exact ⟨1, by simp⟩
  ext e
  constructor
  · intro he
    obtain ⟨x, rfl⟩ := (mem_permOrbits_iff π e).mp he
    rw [horb x]
    exact (invOfMatching_pair_mem P hP _ x).2
  · intro he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 e he)
    have hπa : π a = b := invOfMatching_apply_of_pair P hP _ hab he
    rw [mem_permOrbits_iff]
    exact ⟨a, by rw [horb a, hπa]⟩

private lemma sign_invOfMatching {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {m : ℕ} (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = Fintype.card α),
      Equiv.Perm.sign (invOfMatching P hP hm) = (-1 : ℤˣ) ^ m := by
  intro m
  induction m generalizing α with
  | zero =>
    intro P hP hm
    have hcard0 : Fintype.card α = 0 := by omega
    haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard0
    have heq : invOfMatching P hP hm = 1 := by ext x; exact IsEmpty.elim ‹IsEmpty α› x
    rw [heq, map_one, pow_zero]
  | succ m ih =>
    intro P hP hm
    classical
    obtain ⟨hPc, hP2, hPdisj⟩ := (Finset.mem_filter.mp hP).2
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀P⟩ := hPne
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 e₀ he₀P)
    let β := {x : α // x ≠ a ∧ x ≠ b}
    have hβ_card : Fintype.card β = Fintype.card α - 2 := by
      have heq : Fintype.card β = (Finset.univ \ ({a, b} : Finset α)).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp [not_or]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]
    let P' := P.erase {a, b}
    let down (e : Finset α) : Finset β := Finset.univ.filter fun x : β => x.1 ∈ e
    have hdown_img (e : Finset α) (he : e ∈ P') : (down e).image Subtype.val = e := by
      ext x
      simp only [Finset.mem_image, down, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨y, _, hy, rfl⟩; exact hy
      · intro hx
        have hdisj := hPdisj (Finset.mem_of_mem_erase he) he₀P (Finset.ne_of_mem_erase he)
        have hnotab : x ∉ ({a, b} : Finset α) := Finset.disjoint_left.mp hdisj hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotab
        exact ⟨x, hnotab, hx, rfl⟩
    let Q : Finset (Finset β) := P'.image down
    have hQ : Q ∈ matchingsOn β m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · have hinj : Set.InjOn down P' := fun e₁ he₁ e₂ he₂ h => by
          rw [← hdown_img e₁ he₁, ← hdown_img e₂ he₂, h]
        rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem he₀P, hPc]; omega
      · intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        rw [← Finset.card_image_of_injective (down e') Subtype.val_injective, hdown_img e' he']
        exact hP2 e' (Finset.mem_of_mem_erase he')
      · intro e₁ he₁ e₂ he₂ hne'
        obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp he₂
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact Finset.disjoint_left.mp
          (hPdisj (Finset.mem_of_mem_erase he₁') (Finset.mem_of_mem_erase he₂') fun h => hne' (by rw [h]))
          (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
    have hm' : 2 * m = Fintype.card β := by omega
    let τ := invOfMatching Q hQ hm'
    let π := invOfMatching P hP hm
    -- Lift `τ` to `Equiv.Perm α` fixing `a, b`, so `π = Equiv.swap a b * τ_lift`
    let τ_lift : Equiv.Perm α :=
      { toFun := fun x => if hx : x ≠ a ∧ x ≠ b then (τ ⟨x, hx⟩).1 else x
        invFun := fun x => if hx : x ≠ a ∧ x ≠ b then (τ.symm ⟨x, hx⟩).1 else x
        left_inv := fun x => by
          dsimp only
          by_cases hx : x ≠ a ∧ x ≠ b
          · rw [dif_pos hx]
            have h2 : (τ ⟨x, hx⟩).1 ≠ a ∧ (τ ⟨x, hx⟩).1 ≠ b := (τ ⟨x, hx⟩).2
            rw [dif_pos h2]
            exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
          · rw [dif_neg hx, dif_neg hx]
        right_inv := fun x => by
          dsimp only
          by_cases hx : x ≠ a ∧ x ≠ b
          · rw [dif_pos hx]
            have h2 : (τ.symm ⟨x, hx⟩).1 ≠ a ∧ (τ.symm ⟨x, hx⟩).1 ≠ b := (τ.symm ⟨x, hx⟩).2
            rw [dif_pos h2]
            exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩)
          · rw [dif_neg hx, dif_neg hx] }
    have hπ_eq : π = Equiv.swap a b * τ_lift := by
      apply Equiv.ext; intro x
      rw [Equiv.Perm.mul_apply]
      by_cases hxa : x = a
      · rw [hxa]
        have hnot : ¬ (a ≠ a ∧ a ≠ b) := fun h => h.1 rfl
        change π a = Equiv.swap a b (if hx : a ≠ a ∧ a ≠ b then (τ ⟨a, hx⟩).1 else a)
        rw [dif_neg hnot, Equiv.swap_apply_left]
        exact invOfMatching_apply_of_pair P hP hm hab he₀P
      · by_cases hxb : x = b
        · rw [hxb]
          have hnot : ¬ (b ≠ a ∧ b ≠ b) := fun h => h.2 rfl
          change π b = Equiv.swap a b (if hx : b ≠ a ∧ b ≠ b then (τ ⟨b, hx⟩).1 else b)
          rw [dif_neg hnot, Equiv.swap_apply_right]
          exact invOfMatching_apply_of_pair P hP hm hab.symm (by rwa [Finset.pair_comm])
        · have hx : x ≠ a ∧ x ≠ b := ⟨hxa, hxb⟩
          change π x = Equiv.swap a b (if hx' : x ≠ a ∧ x ≠ b then (τ ⟨x, hx'⟩).1 else x)
          rw [dif_pos hx]
          have h2 := (τ ⟨x, hx⟩).2
          rw [Equiv.swap_apply_of_ne_of_ne h2.1 h2.2]
          have ⟨hne, hmemQ⟩ := invOfMatching_pair_mem Q hQ hm' ⟨x, hx⟩
          obtain ⟨e', he'P', hdown_eq⟩ := Finset.mem_image.mp hmemQ
          have himg : ({x, (τ ⟨x, hx⟩).1} : Finset α) = e' := by
            rw [← hdown_img e' he'P', hdown_eq]
            simp [Finset.image_insert]; rfl
          have hmemP : ({x, (τ ⟨x, hx⟩).1} : Finset α) ∈ P := himg ▸ Finset.mem_of_mem_erase he'P'
          exact invOfMatching_apply_of_pair P hP hm (fun h => hne (Subtype.ext h.symm)) hmemP
    have hsign_lift : Equiv.Perm.sign τ_lift = Equiv.Perm.sign τ := by
      have heq_of : τ_lift = Equiv.Perm.ofSubtype τ := by
        apply Equiv.ext; intro x
        by_cases hx : x ≠ a ∧ x ≠ b
        · change (if hx' : x ≠ a ∧ x ≠ b then (τ ⟨x, hx'⟩).1 else x) = Equiv.Perm.ofSubtype τ x
          rw [dif_pos hx, Equiv.Perm.ofSubtype_apply_of_mem τ hx]
        · change (if hx' : x ≠ a ∧ x ≠ b then (τ ⟨x, hx'⟩).1 else x) = Equiv.Perm.ofSubtype τ x
          rw [dif_neg hx, Equiv.Perm.ofSubtype_apply_of_not_mem τ hx]
      rw [heq_of, Equiv.Perm.sign_ofSubtype]
    change Equiv.Perm.sign π = (-1 : ℤˣ) ^ (m + 1)
    rw [hπ_eq, map_mul, Equiv.Perm.sign_swap hab, hsign_lift, ih Q hQ hm', pow_succ']

private lemma commonPairs_invOfMatching {m : ℕ} (P : Finset (Finset (Fin (2 * m))))
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) :
    let π := invOfMatching P hP (Fintype.card_fin (2 * m)).symm
    commonPairs π π π = P := by
  classical
  intro π
  have hP2 : ∀ e ∈ P, e.card = 2 := (Finset.mem_filter.mp hP).2.2.1
  ext e
  simp only [commonPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, hij, rfl, h1, _, _, _, _, _⟩
    rw [← h1]
    exact (invOfMatching_pair_mem P hP _ i).2
  · intro he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 e he)
    have h1 := invOfMatching_apply_of_pair P hP (Fintype.card_fin (2 * m)).symm hab he
    have h2 := invOfMatching_apply_of_pair P hP (Fintype.card_fin (2 * m)).symm hab.symm (by rwa [Finset.pair_comm])
    exact ⟨a, b, hab, rfl, h1, h2, h1, h2, h1, h2⟩

private lemma eq_invOfMatching_of_commonPairs {m : ℕ}
    {π₁ π₂ π₃ : Equiv.Perm (Fin (2 * m))} {P : Finset (Finset (Fin (2 * m)))}
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) (hcp : commonPairs π₁ π₂ π₃ = P) :
    π₁ = invOfMatching P hP (Fintype.card_fin (2 * m)).symm ∧
    π₂ = invOfMatching P hP (Fintype.card_fin (2 * m)).symm ∧
    π₃ = invOfMatching P hP (Fintype.card_fin (2 * m)).symm := by
  classical
  let π₀ := invOfMatching P hP (Fintype.card_fin (2 * m)).symm
  have hmatch (x : Fin (2 * m)) : π₁ x = π₀ x ∧ π₂ x = π₀ x ∧ π₃ x = π₀ x := by
    have ⟨hne, hmem⟩ := invOfMatching_pair_mem P hP (Fintype.card_fin (2 * m)).symm x
    have hmem_cp : ({x, π₀ x} : Finset (Fin (2 * m))) ∈ commonPairs π₁ π₂ π₃ := hcp ▸ hmem
    obtain ⟨a, b, hab, hpair, h1a, h1b, h2a, h2b, h3a, h3b⟩ := (Finset.mem_filter.mp hmem_cp).2
    have hx : x ∈ ({a, b} : Finset (Fin (2 * m))) := hpair ▸ Finset.mem_insert_self x {π₀ x}
    have hy : π₀ x ∈ ({a, b} : Finset (Fin (2 * m))) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (π₀ x))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · exact absurd hy hne
    · rw [hy]; exact ⟨h1a, h2a, h3a⟩
    · rw [hy]; exact ⟨h1b, h2b, h3b⟩
    · exact absurd hy hne
  exact ⟨Equiv.ext fun x => (hmatch x).1, Equiv.ext fun x => (hmatch x).2.1,
    Equiv.ext fun x => (hmatch x).2.2⟩

private lemma countNZ_invOfMatching {n m : ℕ} [NeZero n] (P : Finset (Finset (Fin (2 * m))))
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) :
    let π := invOfMatching P hP (Fintype.card_fin (2 * m)).symm
    ((Finset.univ : Finset (Fin (2 * m) → {x : ZMod n // x ≠ 0})).filter
      (fun r => PermOrth π (fun i => (r i).1))).card = (n - 1) ^ m := by
  classical
  intro π
  obtain ⟨hPc, hP2, hPdisj⟩ := (Finset.mem_filter.mp hP).2
  have horb : permOrbits π = P := permOrbits_invOfMatching P hP
  let repP (e : P) : Fin (2 * m) := (Finset.card_pos.mp (by rw [hP2 e.1 e.2]; decide)).choose
  have hrep_mem (e : P) : repP e ∈ e.1 := (Finset.card_pos.mp (by rw [hP2 e.1 e.2]; decide)).choose_spec
  have hcard_fun : (Finset.univ : Finset (P → {x : ZMod n // x ≠ 0})).card = (n - 1) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hPc,
      Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
  rw [← hcard_fun]
  refine Finset.card_bij (fun r _ => fun e : P => r (repP e)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ hr₁ r₂ hr₂ heq
    have ho₁ : PermOrth π (fun i => (r₁ i).1) := (Finset.mem_filter.mp hr₁).2
    have ho₂ : PermOrth π (fun i => (r₂ i).1) := (Finset.mem_filter.mp hr₂).2
    ext x
    have ⟨hne, hmem⟩ := invOfMatching_pair_mem P hP (Fintype.card_fin (2 * m)).symm x
    have hsum₁ := ho₁ {x, π x} (horb.symm ▸ hmem)
    have hsum₂ := ho₂ {x, π x} (horb.symm ▸ hmem)
    rw [Finset.sum_pair hne.symm] at hsum₁ hsum₂
    have hrep := hrep_mem ⟨{x, π x}, hmem⟩
    have hreq := congrArg Subtype.val (congrFun heq ⟨{x, π x}, hmem⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrep
    rcases hrep with hr | hr <;> rw [hr] at hreq
    · exact hreq
    · linear_combination hsum₁ - hsum₂ - hreq
  · intro g _
    let rFun (x : Fin (2 * m)) : {z : ZMod n // z ≠ 0} :=
      let e : P := ⟨{x, π x}, (invOfMatching_pair_mem P hP (Fintype.card_fin (2 * m)).symm x).2⟩
      if x = repP e then g e else ⟨-(g e).1, neg_ne_zero.mpr (g e).2⟩
    refine ⟨rFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro O hO
      rw [horb] at hO
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 O hO)
      have hπa : π a = b := invOfMatching_apply_of_pair P hP _ hab hO
      have hπb : π b = a := invOfMatching_apply_of_pair P hP _ hab.symm (by rwa [Finset.pair_comm])
      have hea : (⟨{a, π a}, (invOfMatching_pair_mem P hP (Fintype.card_fin (2 * m)).symm a).2⟩ : P) = ⟨{a, b}, hO⟩ :=
        Subtype.ext (by change ({a, π a} : Finset (Fin (2 * m))) = {a, b}; rw [hπa])
      have heb : (⟨{b, π b}, (invOfMatching_pair_mem P hP (Fintype.card_fin (2 * m)).symm b).2⟩ : P) = ⟨{a, b}, hO⟩ :=
        Subtype.ext (by change ({b, π b} : Finset (Fin (2 * m))) = {a, b}; rw [hπb, Finset.pair_comm])
      rw [Finset.sum_pair hab]
      dsimp only [rFun]
      rw [hea, heb]
      have hrep := hrep_mem ⟨{a, b}, hO⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrep
      rcases hrep with hr | hr
      · rw [if_pos hr.symm, if_neg (by rw [hr]; exact hab.symm)]; simp
      · rw [if_neg (by rw [hr]; exact hab), if_pos hr.symm]; simp
    · ext e
      have hrm := hrep_mem e
      have ⟨hne, hmem⟩ := invOfMatching_pair_mem P hP (Fintype.card_fin (2 * m)).symm (repP e)
      have heq : (⟨{repP e, π (repP e)}, hmem⟩ : P) = e := by
        apply Subtype.ext
        by_contra h
        exact Finset.disjoint_left.mp (hPdisj hmem e.2 h) (Finset.mem_insert_self _ _) hrm
      dsimp only [rFun]
      rw [heq, if_pos rfl]

/-- For a fixed `p`-matching `P` on `Fin d`, the number of triples `(π₁, π₂, π₃)` of permutations
on `Fin d` with `commonPairs π₁ π₂ π₃ = P` is at most `((d - 2 * p)!) ^ 3`. -/
private lemma card_triples_with_commonPairs_le {d p : ℕ} (P : Finset (Finset (Fin d)))
    (hP : P ∈ matchingsOn (Fin d) p) :
    ((Finset.univ : Finset (Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d))).filter
      (fun π => commonPairs π.1 π.2.1 π.2.2 = P)).card ≤ ((d - 2 * p).factorial) ^ 3 := by
  classical
  obtain ⟨hPc, hP2, hPdisj⟩ := (Finset.mem_filter.mp hP).2
  let U : Finset (Fin d) := P.biUnion id
  have hU_card : U.card = 2 * p := by
    rw [Finset.card_biUnion hPdisj]
    simp_rw [id_eq]
    rw [Finset.sum_congr rfl fun e he => hP2 e he, Finset.sum_const, hPc, smul_eq_mul, mul_comm]
  let R : Finset (Fin d) := Finset.univ \ U
  have hR_card : R.card = d - 2 * p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
  have hsingle : ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
      (fun π => ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a)).card ≤
      (d - 2 * p).factorial := by
    let eR : Fin (d - 2 * p) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin (d - 2 * p)))).card = (d - 2 * p).factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_perm]
    have hR_closed (π : Equiv.Perm (Fin d))
        (hπ : ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a) :
        ∀ x ∈ R, π x ∈ R := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      obtain ⟨e, heP, hxe⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 e heP)
      have ⟨h1, h2⟩ := hπ {a, b} heP a b hab rfl
      have hxe' : π x = a ∨ π x = b := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxe
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨{a, b}, heP, by
        rcases hxe' with h | h
        · rw [π.injective (h.trans h2.symm)]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        · rw [π.injective (h.trans h1.symm)]; exact Finset.mem_insert_self a {b}⟩
      exact (Finset.mem_sdiff.mp hx).2 hxU
    let restrictR (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d - 2 * p)) :=
      if hπ : ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a then
        let f : Fin (d - 2 * p) → Fin (d - 2 * p) := fun i => eR.symm ⟨π (eR i).1, hR_closed π hπ _ (eR i).2⟩
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j h =>
          eR.injective (Subtype.ext (π.injective (congrArg Subtype.val (eR.symm.injective h)))))
      else 1
    refine Finset.card_le_card_of_injOn restrictR (fun _ _ => Finset.mem_univ _) ?_
    intro π₁ h₁ π₂ h₂ heq
    have hπ₁ := (Finset.mem_filter.mp h₁).2
    have hπ₂ := (Finset.mem_filter.mp h₂).2
    apply Equiv.ext; intro x
    by_cases hxU : x ∈ U
    · obtain ⟨e, heP, hxe⟩ := Finset.mem_biUnion.mp hxU
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 e heP)
      have ⟨h1a, h1b⟩ := hπ₁ {a, b} heP a b hab rfl
      have ⟨h2a, h2b⟩ := hπ₂ {a, b} heP a b hab rfl
      have hxe' : x = a ∨ x = b := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxe
      rcases hxe' with rfl | rfl
      · exact h1a.trans h2a.symm
      · exact h1b.trans h2b.symm
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
      have h1 := congrArg (fun σ : Equiv.Perm (Fin (d - 2 * p)) => (eR (σ (eR.symm ⟨x, hxR⟩))).1) heq
      simp only [restrictR, dif_pos hπ₁, dif_pos hπ₂, Equiv.ofBijective_apply, Equiv.apply_symm_apply] at h1
      exact h1
  let S := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter
    (fun π => ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a)
  have hsub : ((Finset.univ : Finset (Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d))).filter
      (fun π => commonPairs π.1 π.2.1 π.2.2 = P)) ⊆ S ×ˢ (S ×ˢ S) := by
    intro ⟨π₁, π₂, π₃⟩ hmem
    have hcp : commonPairs π₁ π₂ π₃ = P := (Finset.mem_filter.mp hmem).2
    have hprop : ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} →
        (π₁ a = b ∧ π₁ b = a) ∧ (π₂ a = b ∧ π₂ b = a) ∧ (π₃ a = b ∧ π₃ b = a) := by
      intro e heP a b hab heq
      have hcp_e : e ∈ commonPairs π₁ π₂ π₃ := hcp.symm ▸ heP
      obtain ⟨i, j, hij, heij, h1i, h1j, h2i, h2j, h3i, h3j⟩ := (Finset.mem_filter.mp hcp_e).2
      have ha : a ∈ ({i, j} : Finset (Fin d)) := (heq.symm.trans heij) ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({i, j} : Finset (Fin d)) :=
        (heq.symm.trans heij) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨⟨h1i, h1j⟩, ⟨h2i, h2j⟩, ⟨h3i, h3j⟩⟩
      · exact ⟨⟨h1j, h1i⟩, ⟨h2j, h2i⟩, ⟨h3j, h3i⟩⟩
      · exact absurd rfl hab
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he a b hab h => (hprop e he a b hab h).1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he a b hab h => (hprop e he a b hab h).2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he a b hab h => (hprop e he a b hab h).2.2⟩⟩⟩
  calc _ ≤ (S ×ˢ (S ×ˢ S)).card := Finset.card_le_card hsub
    _ = S.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring
    _ ≤ ((d - 2 * p).factorial) ^ 3 := Nat.pow_le_pow_left hsingle 3

/-- Real-valued `d`-th defect layer of the normalized major-arc sum. -/
private noncomputable def layerSum (n d : ℕ) [NeZero n] : ℝ :=
  ((n.choose d : ℕ) : ℝ) *
    ∑ r : Fin d → {x : ZMod n // x ≠ 0},
      ((∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)),
          ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
        ((n.descFactorial d : ℕ) : ℝ)) ^ 3

private lemma two_mul_log_two_lt_of_odd {n : ℕ} (hodd : Odd n) : 2 * Nat.log 2 n < n := by
  obtain ⟨k, rfl⟩ := hodd
  by_cases h : Nat.log 2 (2 * k + 1) ≤ 2
  · interval_cases hL : Nat.log 2 (2 * k + 1)
    · omega
    · have := Nat.pow_log_le_self 2 (by omega : 2 * k + 1 ≠ 0); rw [hL] at this; omega
    · have := Nat.pow_log_le_self 2 (by omega : 2 * k + 1 ≠ 0); rw [hL] at this; omega
  · have h3 : 3 ≤ Nat.log 2 (2 * k + 1) := by omega
    have hpow : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : m = 2
        · subst hm3; decide
        · have := ih (by omega)
          rw [pow_succ]; omega
    exact (hpow _ h3).trans_le (Nat.pow_log_le_self 2 (by omega))

/-- For odd `n`, the normalized major-arc sum equals the real sum `∑_{d ≤ Nat.log 2 n} layerSum n d`. -/
private lemma major_arc_eq_sum_layerSum {n : ℕ} [NeZero n] (hodd : Odd n) :
    (∑ r ∈ (Finset.univ : Finset (Fin n → ZMod n)).filter
        (fun r => ∃ c : ZMod n,
          ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
      Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r)) /
      ((n : ℂ) * (n.factorial : ℂ) ^ 3) =
    ((∑ d ∈ Finset.range (Nat.log 2 n + 1), layerSum n d : ℝ) : ℂ) := by
  classical
  set L := Nat.log 2 n
  have h2L : 2 * L < n := two_mul_log_two_lt_of_odd hodd
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  -- Step 1: Unique `c` partitions the major arcs into `n` shifted copies of the `c = 0` ball
  let Ball (c : ZMod n) := (Finset.univ : Finset (Fin n → ZMod n)).filter
    (fun r => ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ L)
  have hdisj : ((Finset.univ : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint Ball := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro r h1 h2
    have hc1 := (Finset.mem_filter.mp h1).2
    have hc2 := (Finset.mem_filter.mp h2).2
    have huniv : Finset.univ ⊆
        (Finset.univ.filter fun i : Fin n => r i ≠ c₁) ∪ (Finset.univ.filter fun i : Fin n => r i ≠ c₂) := by
      intro i _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : r i = c₁
      · exact Or.inr (fun h' => hne (h.symm.trans h'))
      · exact Or.inl h
    have hcard := Finset.card_le_card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hle := hcard.trans (Finset.card_union_le _ _)
    omega
  have hpart : (Finset.univ : Finset (Fin n → ZMod n)).filter
      (fun r => ∃ c : ZMod n, ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ L) =
      Finset.univ.biUnion Ball := by
    ext r; simp [Ball]
  rw [hpart, Finset.sum_biUnion hdisj]
  have hshift_ball (c : ZMod n) :
      (∑ r ∈ Ball c, Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r)) =
      ∑ r ∈ Ball 0, Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r) := by
    refine Finset.sum_bij (fun r _ => fun i => r i - c) ?_ ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcard := (Finset.mem_filter.mp hr).2
      simpa [sub_ne_zero] using hcard
    · intro r₁ _ r₂ _ h
      ext i; exact sub_left_injective (congrFun h i)
    · intro r hr
      refine ⟨fun i => r i + c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hcard := (Finset.mem_filter.mp hr).2
        simpa [add_eq_right] using hcard
      · ext i; simp
    · intro r _
      have hf : Fchar n (fun i => r i - c) = Fchar n r := by
        simpa [sub_eq_add_neg] using Fchar_shift hodd r (-c)
      rw [hf]
  rw [Finset.sum_congr rfl fun c _ => hshift_ball c, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  -- Cancel `n` and push `(n!)^3` inside the sum
  have hdiv_eq :
      ((n : ℂ) * ∑ r ∈ Ball 0, Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r)) / ((n : ℂ) * (n.factorial : ℂ) ^ 3) =
      ∑ r ∈ Ball 0, (Fchar n r / (n.factorial : ℂ)) ^ 2 * starRingEnd ℂ (Fchar n r / (n.factorial : ℂ)) := by
    rw [mul_div_mul_left _ _ hn_ne, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_div₀, map_natCast]
    field_simp [hfac_ne]
  rw [hdiv_eq]
  -- Step 2: Partition `Ball 0` by support `S = {i | r i ≠ 0}` of cardinality `d ≤ L`
  let supp (r : Fin n → ZMod n) : Finset (Fin n) := Finset.univ.filter fun i => r i ≠ 0
  let Subsets := Finset.range (L + 1) |>.biUnion fun d => Finset.powersetCard d (Finset.univ : Finset (Fin n))
  have hBall_part : Ball 0 = Subsets.biUnion fun S => (Finset.univ : Finset (Fin n → ZMod n)).filter (fun r => supp r = S) := by
    ext r
    simp only [Ball, Subsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and, supp]
    constructor
    · intro h; exact ⟨Finset.univ.filter (fun i => r i ≠ 0), ⟨_, Nat.lt_succ_of_le h, rfl⟩, rfl⟩
    · rintro ⟨S, ⟨d, hd, hSc⟩, rfl⟩; omega
  have hSub_disj : (Subsets : Set (Finset (Fin n))).PairwiseDisjoint
      (fun S => (Finset.univ : Finset (Fin n → ZMod n)).filter (fun r => supp r = S)) := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro r h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hBall_part, Finset.sum_biUnion hSub_disj]
  have hRange_disj : (Finset.range (L + 1) : Set ℕ).PairwiseDisjoint
      (fun d => Finset.powersetCard d (Finset.univ : Finset (Fin n))) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [Finset.sum_biUnion hRange_disj]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  have hS_eq (S : Finset (Fin n)) (hS : S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))) :
      (∑ r ∈ (Finset.univ : Finset (Fin n → ZMod n)).filter (fun r => supp r = S),
        (Fchar n r / (n.factorial : ℂ)) ^ 2 * starRingEnd ℂ (Fchar n r / (n.factorial : ℂ))) =
      ((∑ r : Fin d → {x : ZMod n // x ≠ 0},
        ((∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
          ((n.descFactorial d : ℕ) : ℝ)) ^ 3 : ℝ) : ℂ) := by
    have hSc : S.card = d := (Finset.mem_powersetCard.mp hS).2
    let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])).symm
    let eS' : Fin S.card ≃ S := (Fin.castOrderIso hSc).toEquiv.trans eS
    push_cast
    refine Finset.sum_bij (fun r hr => fun i : Fin d => ⟨r (eS i).1, by
        have hsupp := (Finset.mem_filter.mp hr).2
        have hm : (eS i).1 ∈ supp r := hsupp.symm ▸ (eS i).2
        exact (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ h₁ r₂ h₂ heq
      have hs₁ := (Finset.mem_filter.mp h₁).2
      have hs₂ := (Finset.mem_filter.mp h₂).2
      ext x
      by_cases hxS : x ∈ S
      · have h1 := congrArg Subtype.val (congrFun heq (eS.symm ⟨x, hxS⟩))
        simpa using h1
      · have h1 : r₁ x = 0 := by
          by_contra hnz
          exact hxS (hs₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
        have h2 : r₂ x = 0 := by
          by_contra hnz
          exact hxS (hs₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
        exact h1.trans h2.symm
    · intro g _
      let rFun (x : Fin n) : ZMod n := if hx : x ∈ S then (g (eS.symm ⟨x, hx⟩)).1 else 0
      refine ⟨rFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext x
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, rFun]
        by_cases hx : x ∈ S
        · simp [hx, (g (eS.symm ⟨x, hx⟩)).2]
        · simp [hx]
      · ext i; simp [rFun, (eS i).2]
    · intro r hr
      have hsupp_eq : supp r = S := (Finset.mem_filter.mp hr).2
      have hzero : ∀ i : Fin n, i ∉ S → r i = 0 := fun i hi => by
        by_contra hnz; exact hi (hsupp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩)
      have ha := Fchar_div_factorial_eq_aNorm r S hzero eS'
      rw [ha, aNorm_eq_perm_sum]
      -- Cast `S.card` to `d`
      subst hSc
      have heS'_eq : eS' = eS := by ext i; rfl
      rw [heS'_eq]
      set valR : ℝ := (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin S.card))).filter
          (fun π => PermOrth π (fun i => r (eS i).1)),
          ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
        ((n.descFactorial S.card : ℕ) : ℝ)
      have hcast :
          (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin S.card))).filter
            (fun π => PermOrth π (fun i => r (eS i).1)),
            ((Equiv.Perm.sign π : ℤ) : ℂ) * (n : ℂ) ^ (permOrbits π).card) /
          ((n.descFactorial S.card : ℕ) : ℂ) = (valR : ℂ) := by
        dsimp only [valR]; push_cast; rfl
      rw [hcast, Complex.conj_ofReal, ← pow_succ]
  rw [Finset.sum_congr rfl hS_eq, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  dsimp only [layerSum]; push_cast; rfl

/-- Exact main term at even layer `d = 2m`. -/
private noncomputable def mainTerm (n m : ℕ) : ℝ :=
  ((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) *
    ((n : ℝ) ^ (3 * m) * ((n - 1 : ℕ) : ℝ) ^ m / ((n.descFactorial (2 * m) : ℕ) : ℝ) ^ 2)

/-- Error term at layer `d`: sum over all derangement triples with `2 * |commonPairs| < d`. -/
private noncomputable def errTerm (n d : ℕ) [NeZero n] : ℝ :=
  if Even d then layerSum n d - mainTerm n (d / 2) else layerSum n d

/-- Bound on `|errTerm n d|` from `derangement_triple_bound`, `card_matchingsOn`, and
`card_triples_with_commonPairs_le`. -/
private lemma abs_errTerm_le {n d : ℕ} [NeZero n] (hd : d ≤ n) :
    |errTerm n d| ≤
      ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
        ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) := by
  classical
  have hdesc_pos : (0 : ℝ) < ((n.descFactorial d : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hd
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hchoose_eq : ((n.choose d : ℕ) : ℝ) / ((n.descFactorial d : ℕ) : ℝ) ^ 3 =
      1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2) := by
    have hnd : (n.descFactorial d : ℝ) = (d.factorial : ℝ) * (n.choose d : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
    field_simp [hdesc_pos.ne', hfac_pos.ne']
    nlinarith
  -- Expand `layerSum n d` as a sum over triples `(π₁, π₂, π₃)` of derangements
  let Der := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, π i ≠ i)
  let Triples := Der ×ˢ (Der ×ˢ Der)
  let termT (π : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ :=
    ((Equiv.Perm.sign π.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.2 : ℤ) : ℝ) *
      (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card) *
      (((Finset.univ : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
        (fun r => PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧
          PermOrth π.2.2 (fun i => (r i).1))).card : ℝ)
  have hlayer_eq : layerSum n d =
      (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) * ∑ π ∈ Triples, termT π := by
    dsimp only [layerSum]
    have h1 : ∀ r : Fin d → {x : ZMod n // x ≠ 0},
        ((∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
          ((n.descFactorial d : ℕ) : ℝ)) ^ 3 =
        (1 / ((n.descFactorial d : ℕ) : ℝ) ^ 3) *
          ∑ π ∈ Triples,
            if PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧ PermOrth π.2.2 (fun i => (r i).1) then
              ((Equiv.Perm.sign π.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.2 : ℤ) : ℝ) *
                (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card)
            else 0 := by
      intro r
      rw [div_pow, div_eq_mul_inv, mul_comm, one_div]
      congr 1
      have hsub : (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)) =
          Der.filter (fun π => PermOrth π (fun i => (r i).1)) := by
        ext π
        simp only [Der, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨derangement_of_permOrth_nonzero (fun i => (r i).2) h, h⟩, fun h => h.2⟩
      rw [hsub, pow_three]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      simp_rw [← Finset.sum_product']
      -- Match product nesting `Der ×ˢ (Der ×ˢ Der)` vs `(Der ×ˢ Der) ×ˢ Der`
      have hreassoc :
          (∑ x ∈ (Der ×ˢ Der) ×ˢ Der,
            (if PermOrth x.1.1 (fun i => (r i).1) then ((Equiv.Perm.sign x.1.1 : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits x.1.1).card else 0) *
            ((if PermOrth x.1.2 (fun i => (r i).1) then ((Equiv.Perm.sign x.1.2 : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits x.1.2).card else 0) *
            (if PermOrth x.2 (fun i => (r i).1) then ((Equiv.Perm.sign x.2 : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits x.2).card else 0))) =
          ∑ π ∈ Triples,
            if PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧ PermOrth π.2.2 (fun i => (r i).1) then
              ((Equiv.Perm.sign π.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.2 : ℤ) : ℝ) *
                (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card)
            else 0 := by
        refine Finset.sum_bij (fun x _ => (x.1.1, x.1.2, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_product.mp hx with ⟨h12, h3⟩
          rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
          exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩
        · intro x₁ _ x₂ _ h
          rcases x₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, c₂⟩
          simp only [Prod.mk.injEq] at h ⊢; tauto
        · intro ⟨a, b, c⟩ h
          rcases Finset.mem_product.mp h with ⟨ha, hbc⟩
          rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
          exact ⟨((a, b), c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hc⟩, rfl⟩
        · intro ⟨⟨a, b⟩, c⟩ _
          by_cases h1 : PermOrth a (fun i => (r i).1) <;>
          by_cases h2 : PermOrth b (fun i => (r i).1) <;>
          by_cases h3 : PermOrth c (fun i => (r i).1) <;>
          simp [h1, h2, h3, pow_add] <;> ring
      exact hreassoc
    simp_rw [h1, ← Finset.mul_sum]
    rw [← mul_assoc, show ((n.choose d : ℕ) : ℝ) * (1 / ((n.descFactorial d : ℕ) : ℝ) ^ 3) =
      ((n.choose d : ℕ) : ℝ) / ((n.descFactorial d : ℕ) : ℝ) ^ 3 by ring, hchoose_eq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Partition `Triples` into `t = 0` (when `Even d`) and `t > 0` (`2 * (commonPairs ...).card < d`)
  have hcp_le (π : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :
      2 * (commonPairs π.1 π.2.1 π.2.2).card ≤ d := by
    let P := commonPairs π.1 π.2.1 π.2.2
    have hP2 : ∀ e ∈ P, e.card = 2 := fun e he => by
      obtain ⟨i, j, hij, rfl, _⟩ := (Finset.mem_filter.mp he).2; exact Finset.card_pair hij
    have hPdisj : (P : Set (Finset (Fin d))).PairwiseDisjoint id := by
      intro e₁ h₁ e₂ h₂ hne
      obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (Finset.mem_filter.mp h₂).2
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx₁' : x = i₁ ∨ x = j₁ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₁
      have hx₂' : x = i₂ ∨ x = j₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₂
      apply hne
      rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
      · subst h; rw [h1i.symm.trans h2i]
      · subst h; rw [Finset.pair_comm, h1i.symm.trans h2j]
      · subst h; rw [Finset.pair_comm, h1j.symm.trans h2i]
      · subst h; rw [h1j.symm.trans h2j]
    calc 2 * P.card = (P.biUnion id).card := by
          rw [Finset.card_biUnion hPdisj]; simp_rw [id_eq]
          rw [Finset.sum_congr rfl hP2, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := by rw [Finset.card_univ, Fintype.card_fin]
  have herr_eq : errTerm n d =
      (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
        ∑ π ∈ Triples.filter (fun π => 2 * (commonPairs π.1 π.2.1 π.2.2).card < d), termT π := by
    dsimp only [errTerm]
    by_cases hev : Even d
    · rw [if_pos hev, hlayer_eq]
      obtain ⟨m, hd_eq⟩ := hev
      have h2m : d = 2 * m := by omega
      subst h2m
      have hm_div : (2 * m) / 2 = m := by omega
      rw [hm_div]
      -- Split `Triples` into `2 * |commonPairs| = 2 * m` and `< 2 * m`
      have hsplit := Finset.sum_filter_add_sum_filter_not Triples
        (fun π => 2 * (commonPairs π.1 π.2.1 π.2.2).card < 2 * m) termT
      have hmain_eq :
          (1 / (((2 * m).factorial : ℝ) * ((n.descFactorial (2 * m) : ℕ) : ℝ) ^ 2)) *
            ∑ π ∈ Triples.filter (fun π => ¬ 2 * (commonPairs π.1 π.2.1 π.2.2).card < 2 * m), termT π =
          mainTerm n m := by
        -- Biject `Triples.filter (2 * |commonPairs| = 2m)` with `matchingsOn (Fin (2*m)) m`
        have hbij :
            (∑ π ∈ Triples.filter (fun π => ¬ 2 * (commonPairs π.1 π.2.1 π.2.2).card < 2 * m), termT π) =
            ∑ P ∈ matchingsOn (Fin (2 * m)) m,
              ((-1 : ℝ) ^ m * (n : ℝ) ^ (3 * m) * ((n - 1 : ℕ) : ℝ) ^ m) := by
          refine Finset.sum_bij (fun π _ => commonPairs π.1 π.2.1 π.2.2) ?_ ?_ ?_ ?_
          · intro π hπ
            have hge : 2 * (commonPairs π.1 π.2.1 π.2.2).card = 2 * m := by
              have h1 := (Finset.mem_filter.mp hπ).2
              have h2 := hcp_le π
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_, ?_⟩
            · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (Finset.mem_filter.mp he).2; exact Finset.card_pair hij
            · intro e₁ h₁ e₂ h₂ hne
              obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (Finset.mem_filter.mp h₁).2
              obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (Finset.mem_filter.mp h₂).2
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              have hx₁' : x = i₁ ∨ x = j₁ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₁
              have hx₂' : x = i₂ ∨ x = j₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₂
              apply hne
              rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
              · subst h; rw [h1i.symm.trans h2i]
              · subst h; rw [Finset.pair_comm, h1i.symm.trans h2j]
              · subst h; rw [Finset.pair_comm, h1j.symm.trans h2i]
              · subst h; rw [h1j.symm.trans h2j]
          · intro π hπ π' hπ' heq
            have hP : commonPairs π.1 π.2.1 π.2.2 ∈ matchingsOn (Fin (2 * m)) m := by
              have h1 := (Finset.mem_filter.mp hπ).2
              have h2 := hcp_le π
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_, ?_⟩
              · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (Finset.mem_filter.mp he).2; exact Finset.card_pair hij
              · intro e₁ h₁ e₂ h₂ hne
                obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (Finset.mem_filter.mp h₁).2
                obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (Finset.mem_filter.mp h₂).2
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                have hx₁' : x = i₁ ∨ x = j₁ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₁
                have hx₂' : x = i₂ ∨ x = j₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₂
                apply hne
                rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
                · subst h; rw [h1i.symm.trans h2i]
                · subst h; rw [Finset.pair_comm, h1i.symm.trans h2j]
                · subst h; rw [Finset.pair_comm, h1j.symm.trans h2i]
                · subst h; rw [h1j.symm.trans h2j]
            have ⟨a1, a2, a3⟩ := eq_invOfMatching_of_commonPairs hP rfl
            have ⟨b1, b2, b3⟩ := eq_invOfMatching_of_commonPairs hP heq.symm
            exact Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) (a3.trans b3.symm))
          · intro P hP
            let π₀ := invOfMatching P hP (Fintype.card_fin (2 * m)).symm
            have hder : π₀ ∈ Der := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (invOfMatching_pair_mem P hP _ i).1⟩
            have hcp0 := commonPairs_invOfMatching P hP
            refine ⟨(π₀, π₀, π₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hder, Finset.mem_product.mpr ⟨hder, hder⟩⟩, ?_⟩, hcp0⟩
            rw [hcp0, (Finset.mem_filter.mp hP).2.1]; omega
          · intro π hπ
            set P := commonPairs π.1 π.2.1 π.2.2 with hP_def
            have hP : P ∈ matchingsOn (Fin (2 * m)) m := by
              have h1 := (Finset.mem_filter.mp hπ).2
              have h2 := hcp_le π
              have hPcard : P.card = (commonPairs π.1 π.2.1 π.2.2).card := rfl
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_, ?_⟩
              · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (Finset.mem_filter.mp he).2; exact Finset.card_pair hij
              · intro e₁ h₁ e₂ h₂ hne
                obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (Finset.mem_filter.mp h₁).2
                obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (Finset.mem_filter.mp h₂).2
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                have hx₁' : x = i₁ ∨ x = j₁ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₁
                have hx₂' : x = i₂ ∨ x = j₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₂
                apply hne
                rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
                · subst h; rw [h1i.symm.trans h2i]
                · subst h; rw [Finset.pair_comm, h1i.symm.trans h2j]
                · subst h; rw [Finset.pair_comm, h1j.symm.trans h2i]
                · subst h; rw [h1j.symm.trans h2j]
            have ⟨e1, e2, e3⟩ := eq_invOfMatching_of_commonPairs hP hP_def.symm
            set π₀ := invOfMatching P hP (Fintype.card_fin (2 * m)).symm
            dsimp only [termT]
            rw [e1, e2, e3]
            have hsign : ((Equiv.Perm.sign π₀ : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
              rw [sign_invOfMatching]; push_cast; rfl
            have horb : (permOrbits π₀).card = m := by
              rw [permOrbits_invOfMatching P hP, (Finset.mem_filter.mp hP).2.1]
            have hcnt : ((Finset.univ : Finset (Fin (2 * m) → {x : ZMod n // x ≠ 0})).filter
                (fun r => PermOrth π₀ (fun i => (r i).1) ∧ PermOrth π₀ (fun i => (r i).1) ∧
                  PermOrth π₀ (fun i => (r i).1))).card = (n - 1) ^ m := by
              simpa [and_self] using countNZ_invOfMatching (n := n) P hP
            rw [hsign, horb, hcnt]
            have hneg3 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = (-1 : ℝ) ^ m := by
              rw [← pow_add, ← pow_add, show m + m + m = 2 * m + m by omega, pow_add, pow_mul]
              norm_num
            rw [hneg3, show m + m + m = 3 * m by omega]
            push_cast; ring
        rw [hbij, Finset.sum_const, nsmul_eq_mul]
        have hcm := card_matchingsOn (α := Fin (2 * m)) m (by rw [Fintype.card_fin])
        rw [Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, mul_one] at hcm
        have hcmR : ((matchingsOn (Fin (2 * m)) m).card : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
            ((2 * m).factorial : ℝ) := by exact_mod_cast hcm
        have h2m_ne : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * m)
        have hm_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hcardR : ((matchingsOn (Fin (2 * m)) m).card : ℝ) =
            ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) :=
          eq_div_of_mul_eq (mul_ne_zero h2_ne hm_ne) hcmR
        rw [hcardR]
        dsimp only [mainTerm]
        rw [show (-1 / 2 : ℝ) ^ m = (-1 : ℝ) ^ m / (2 : ℝ) ^ m by rw [div_pow]]
        field_simp [h2m_ne, hm_ne, h2_ne, hdesc_pos.ne']
      rw [← hsplit, mul_add, hmain_eq, add_sub_cancel_right]
    · rw [if_neg hev, hlayer_eq]
      congr 1
      symm
      refine Finset.sum_filter_of_ne fun π _ _ => ?_
      have hle := hcp_le π
      have hne : 2 * (commonPairs π.1 π.2.1 π.2.2).card ≠ d :=
        fun h => hev ⟨(commonPairs π.1 π.2.1 π.2.2).card, by omega⟩
      omega
  rw [herr_eq, abs_mul, abs_of_pos (by positivity)]
  -- Group the remaining triples by `p = (commonPairs π).card` (with `2 * p < d`) and `P = commonPairs π`
  let Rem := Triples.filter (fun π => 2 * (commonPairs π.1 π.2.1 π.2.2).card < d)
  have hpart_Rem :
      ∑ π ∈ Rem, |termT π| =
      ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
        ∑ P ∈ matchingsOn (Fin d) p,
          ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π| := by
    have hP_mem (π : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :
        commonPairs π.1 π.2.1 π.2.2 ∈ matchingsOn (Fin d) (commonPairs π.1 π.2.1 π.2.2).card := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
      · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (Finset.mem_filter.mp he).2; exact Finset.card_pair hij
      · intro e₁ h₁ e₂ h₂ hne
        obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (Finset.mem_filter.mp h₂).2
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have hx₁' : x = i₁ ∨ x = j₁ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₁
        have hx₂' : x = i₂ ∨ x = j₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx₂
        apply hne
        rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
        · subst h; rw [h1i.symm.trans h2i]
        · subst h; rw [Finset.pair_comm, h1i.symm.trans h2j]
        · subst h; rw [Finset.pair_comm, h1j.symm.trans h2i]
        · subst h; rw [h1j.symm.trans h2j]
    have hRem_eq : Rem = ((Finset.range (d + 1)).filter (fun p => 2 * p < d)).biUnion fun p =>
        (matchingsOn (Fin d) p).biUnion fun P => Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P) := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hπ
        have hlt := (Finset.mem_filter.mp hπ).2
        exact ⟨(commonPairs π.1 π.2.1 π.2.2).card, ⟨by omega, hlt⟩,
          commonPairs π.1 π.2.1 π.2.2, hP_mem π, hπ, rfl⟩
      · rintro ⟨_, _, _, _, hπ, _⟩; exact hπ
    conv_lhs => rw [hRem_eq]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_biUnion ?_
      intro P₁ _ P₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro π h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro π h1 h2
      obtain ⟨P₁, hP₁, h1'⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨P₂, hP₂, h2'⟩ := Finset.mem_biUnion.mp h2
      have hPeq : P₁ = P₂ := (Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2
      subst hPeq
      exact hne ((Finset.mem_filter.mp hP₁).2.1.symm.trans (Finset.mem_filter.mp hP₂).2.1)
  have htri : |∑ π ∈ Rem, termT π| ≤ ∑ π ∈ Rem, |termT π| := Finset.abs_sum_le_sum_abs _ _
  calc (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) * |∑ π ∈ Rem, termT π|
      ≤ (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) * ∑ π ∈ Rem, |termT π| :=
          mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
        ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
          ∑ P ∈ matchingsOn (Fin d) p,
            ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π| := by rw [hpart_Rem]
    _ ≤ (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
        ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
          ((matchingsOn (Fin d) p).card : ℝ) * (((d - 2 * p).factorial : ℝ) ^ 3 *
            (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
          have h2p : 2 * p < d := (Finset.mem_filter.mp hp).2
          calc ∑ P ∈ matchingsOn (Fin d) p,
                ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π|
              ≤ ∑ P ∈ matchingsOn (Fin d) p,
                  (((d - 2 * p).factorial : ℝ) ^ 3 * (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18)) := by
                refine Finset.sum_le_sum fun P hP => ?_
                have hterm_le : ∀ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P),
                    |termT π| ≤ (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := by
                  intro π hπ
                  have hTri : π ∈ Triples := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).1
                  have hcp : commonPairs π.1 π.2.1 π.2.2 = P := (Finset.mem_filter.mp hπ).2
                  rcases Finset.mem_product.mp hTri with ⟨h1, h23⟩
                  rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
                  have hd1 := (Finset.mem_filter.mp h1).2
                  have hd2 := (Finset.mem_filter.mp h2).2
                  have hd3 := (Finset.mem_filter.mp h3).2
                  have hsign_abs (σ : Equiv.Perm (Fin d)) : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
                    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
                  have habs : |termT π| =
                      (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card) *
                        (((Finset.univ : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
                          (fun r => PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧
                            PermOrth π.2.2 (fun i => (r i).1))).card : ℝ) := by
                    dsimp only [termT]
                    rw [abs_mul, abs_mul, abs_mul, abs_mul, hsign_abs, hsign_abs, hsign_abs,
                      one_mul, one_mul, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
                  rw [habs]
                  have hdb := derangement_triple_bound (n := n) hd1 hd2 hd3
                  rwa [hcp, (Finset.mem_filter.mp hP).2.1] at hdb
                calc ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π|
                    ≤ ∑ _π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P),
                        (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := Finset.sum_le_sum hterm_le
                  _ = ((Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P)).card : ℝ) *
                        (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (((d - 2 * p).factorial : ℝ) ^ 3) * (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := by
                        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                        have hsub : Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P) ⊆
                            Finset.univ.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P) :=
                          Finset.filter_subset_filter _ (Finset.subset_univ _)
                        exact_mod_cast (Finset.card_le_card hsub).trans (card_triples_with_commonPairs_le P hP)
            _ = ((matchingsOn (Fin d) p).card : ℝ) * (((d - 2 * p).factorial : ℝ) ^ 3 *
                  (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
        ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have h2p : 2 * p < d := (Finset.mem_filter.mp hp).2
          have hcm := card_matchingsOn (α := Fin d) p (by rw [Fintype.card_fin]; omega)
          rw [Fintype.card_fin] at hcm
          have hcmR : ((matchingsOn (Fin d) p).card : ℝ) *
              ((2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ)) = (d.factorial : ℝ) := by
            exact_mod_cast hcm
          have hcardR : ((matchingsOn (Fin d) p).card : ℝ) / (d.factorial : ℝ) =
              1 / ((2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ)) := by
            have h1 : (2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ) ≠ 0 := by positivity
            rw [div_eq_div_iff hfac_pos.ne' h1]; linarith
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
          have hrpow : (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) =
              ((n : ℝ) ^ d) ^ 2 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) := by
            rw [sub_eq_add_neg, Real.rpow_add hn_pos, ← pow_mul, ← Real.rpow_natCast]
            congr 1; push_cast; ring
          rw [hrpow]
          have htf_ne : ((d - 2 * p).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
          have hp_ne : (2 : ℝ) ^ p * (p.factorial : ℝ) ≠ 0 := by positivity
          calc (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
                (((matchingsOn (Fin d) p).card : ℝ) * (((d - 2 * p).factorial : ℝ) ^ 3 *
                  (((n : ℝ) ^ d) ^ 2 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)))))
              = (((matchingsOn (Fin d) p).card : ℝ) / (d.factorial : ℝ)) *
                ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
                (((d - 2 * p).factorial : ℝ) ^ 3 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) := by
                rw [div_pow]; field_simp [hfac_pos.ne', hdesc_pos.ne']
            _ = (1 / ((2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ))) *
                ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
                (((d - 2 * p).factorial : ℝ) ^ 3 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) := by
                rw [hcardR]
            _ = ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
                ((((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
                  (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) := by
                field_simp [htf_ne, hp_ne]

/-- For `n ≥ 128` and `d ≤ Nat.log 2 n`, `(n)_d / n^d ≥ 1 / 2`. -/
private lemma descFactorial_div_pow_ge_half {n d : ℕ} (hn : 128 ≤ n) (hd : d ≤ Nat.log 2 n) :
    (1 / 2 : ℝ) ≤ ((n.descFactorial d : ℕ) : ℝ) / (n : ℝ) ^ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- First show `2 * (Nat.log 2 n)^2 ≤ n`
  have hlog2 : 2 * (Nat.log 2 n) ^ 2 ≤ n := by
    set L := Nat.log 2 n
    have hL7 : 7 ≤ L := by
      have : 2 ^ 7 ≤ n := by omega
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
    have hpow : ∀ m : ℕ, 7 ≤ m → 2 * m ^ 2 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h6 : m = 6
        · subst h6; decide
        · have h1 := ih (by omega)
          have h2 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
          calc 2 * (m + 1) ^ 2 ≤ 2 * (2 * m ^ 2) := Nat.mul_le_mul_left 2 h2
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h1
            _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    exact (hpow L hL7).trans (Nat.pow_log_le_self 2 (by omega))
  have hd2 : 2 * d ^ 2 ≤ n := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2)).trans hlog2
  -- By induction on `d`, `(n)_d / n^d ≥ 1 - d^2 / n`
  have hprod : ∀ k : ℕ, k ≤ d → 1 - (k : ℝ) ^ 2 / (n : ℝ) ≤ ((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ n := by nlinarith
      have hstep : ((n.descFactorial (k + 1) : ℕ) : ℝ) / (n : ℝ) ^ (k + 1) =
          (((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k) * (1 - (k : ℝ) / (n : ℝ)) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk_le, pow_succ]
        field_simp [hn_pos.ne']
      rw [hstep]
      have h1 : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        rw [sub_nonneg, div_le_one hn_pos]; exact this
      have h2 := ih (by omega)
      calc 1 - ((k + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)
          ≤ (1 - (k : ℝ) ^ 2 / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) := by
            have hkn : (k : ℝ) ^ 2 * (k : ℝ) ≥ 0 := by positivity
            have hdiff : (1 - (k : ℝ) ^ 2 / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) -
                (1 - ((k + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) =
                ((k : ℝ) + 1) / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
              push_cast; field_simp [hn_pos.ne']; ring
            have hpos : 0 ≤ ((k : ℝ) + 1) / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
            linarith
        _ ≤ (((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k) * (1 - (k : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 h1
  have hhd := hprod d le_rfl
  have hd2R : (d : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have hnat : d ^ 2 * 2 ≤ 1 * n := by omega
    exact_mod_cast hnat
  linarith

/-- For `d ≥ 360`, `(d : ℝ) ^ 2 * (2 : ℝ) ^ (-(d : ℝ) / 18) ≤ 1 / 2`. -/
private lemma sq_mul_two_rpow_le_half {d : ℕ} (hd : 360 ≤ d) :
    (d : ℝ) ^ 2 * (2 : ℝ) ^ (-(d : ℝ) / 18) ≤ 1 / 2 := by
  have hpow : ∀ k : ℕ, 20 ≤ k → 2 * (18 * k + 18) ^ 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h19 : k = 19
      · subst h19; norm_num
      · have h1 := ih (by omega)
        have h2 : (18 * (k + 1) + 18) ^ 2 ≤ 2 * (18 * k + 18) ^ 2 := by nlinarith
        calc 2 * (18 * (k + 1) + 18) ^ 2 ≤ 2 * (2 * (18 * k + 18) ^ 2) := Nat.mul_le_mul_left 2 h2
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  set k := d / 18
  have hk20 : 20 ≤ k := by omega
  have hd_le : d ≤ 18 * k + 18 := by omega
  have h1 : 2 * (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
    have : 2 * d ^ 2 ≤ 2 ^ k := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_le 2)).trans (hpow k hk20)
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((d : ℝ) / 18) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (18 * k : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 18
    linarith
  have h3 : 2 * (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((d : ℝ) / 18) := h1.trans h2
  have h4 : (2 : ℝ) ^ (-(d : ℝ) / 18) = ((2 : ℝ) ^ ((d : ℝ) / 18))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  rw [h4]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 18) := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Uniform summable tail bound: for `n ≥ 128` and `360 ≤ d ≤ Nat.log 2 n`,
`|layerSum n d| ≤ 4 * (d + 1) * (1 / 2) ^ (d / 2)`. -/
private lemma abs_layerSum_tail_le {n d : ℕ} [NeZero n] (hn : 128 ≤ n) (hd360 : 360 ≤ d)
    (hd : d ≤ Nat.log 2 n) :
    |layerSum n d| ≤ 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by
  have hd_le_n : d ≤ n := hd.trans (Nat.log_le_self 2 n)
  have hrat := descFactorial_div_pow_ge_half hn hd
  have hdesc_pos : (0 : ℝ) < ((n.descFactorial d : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hd_le_n
  have hinv_le : ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 ≤ 4 := by
    have h1 : (n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hdesc_pos]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ d)).mp hrat
      linarith
    have h0 : 0 ≤ (n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ) := by positivity
    nlinarith
  have h2d_le_n : (2 : ℝ) ^ d ≤ (n : ℝ) := by
    have : 2 ^ d ≤ n := (Nat.pow_le_pow_right (by decide) hd).trans (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast this
  have herr_le : |errTerm n d| ≤ 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
    have hbase := abs_errTerm_le (n := n) hd_le_n
    refine hbase.trans ?_
    have hsum_le :
        ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) ≤
        (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
      have hterm (p : ℕ) (hp : p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d)) :
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) ≤ (1 / 2 : ℝ) ^ (d / 2) := by
        set t := d - 2 * p
        have ht_le_d : t ≤ d := Nat.sub_le d (2 * p)
        have hfac_le : (t.factorial : ℝ) ≤ (d : ℝ) ^ t := by
          have : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
          have : t.factorial ≤ d ^ t := this.trans (Nat.pow_le_pow_left ht_le_d t)
          exact_mod_cast this
        have hn_rpow : (n : ℝ) ^ (-((t : ℝ) / 18)) ≤ ((2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t := by
          have h1 : ((2 : ℝ) ^ d) ^ (-((t : ℝ) / 18)) = ((2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t := by
            rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(d : ℝ) / 18)) t, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [← h1]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) h2d_le_n (by linarith [show (0 : ℝ) ≤ (t : ℝ) / 18 by positivity])
        have hpfac : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
        have hp_le : 1 / ((2 : ℝ) ^ p * (p.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ p := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ p by positivity])
        have hsq := sq_mul_two_rpow_le_half hd360
        calc ((t.factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) * (n : ℝ) ^ (-((t : ℝ) / 18))
            = (1 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) * ((t.factorial : ℝ) ^ 2 * (n : ℝ) ^ (-((t : ℝ) / 18))) := by ring
          _ ≤ (1 / 2 : ℝ) ^ p * (((d : ℝ) ^ t) ^ 2 * ((2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t) := by
                refine mul_le_mul hp_le ?_ (by positivity) (by positivity)
                exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hfac_le 2) hn_rpow (by positivity) (by positivity)
          _ = (1 / 2 : ℝ) ^ p * ((d : ℝ) ^ 2 * (2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]
          _ ≤ (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ t := by
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq t) (by positivity)
          _ = (1 / 2 : ℝ) ^ (p + t) := by rw [← pow_add]
          _ ≤ (1 / 2 : ℝ) ^ (d / 2) := by
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc _ ≤ ∑ _p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d), (1 / 2 : ℝ) ^ (d / 2) :=
              Finset.sum_le_sum hterm
        _ = (((Finset.range (d + 1)).filter (fun p => 2 * p < d)).card : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub : (Finset.range (d + 1)).filter (fun p => 2 * p < d) ⊆ Finset.range d := fun p hp => by
                rw [Finset.mem_range]; have := (Finset.mem_filter.mp hp).2; omega
              exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range d)
    calc ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 * _
        ≤ 4 * ((d : ℝ) * (1 / 2 : ℝ) ^ (d / 2)) :=
          mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by ring
  by_cases hev : Even d
  · have hsplit : layerSum n d = mainTerm n (d / 2) + errTerm n d := by
      dsimp only [errTerm]; rw [if_pos hev]; ring
    have h2m : 2 * (d / 2) = d := by obtain ⟨m, rfl⟩ := hev; omega
    have hmain_le : |mainTerm n (d / 2)| ≤ 4 * (1 / 2 : ℝ) ^ (d / 2) := by
      dsimp only [mainTerm]
      have hfac_pos : (0 : ℝ) < ((d / 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d / 2)
      have hrat_nn : 0 ≤ (n : ℝ) ^ (3 * (d / 2)) * ((n - 1 : ℕ) : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2 := by positivity
      rw [h2m, abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos, abs_of_nonneg hrat_nn]
      have h1 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h1]
      have hfac1 : (1 : ℝ) ≤ ((d / 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d / 2)
      have hdiv_le : (1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (d / 2) :=
        div_le_self (by positivity) hfac1
      have hratio_le : (n : ℝ) ^ (3 * (d / 2)) * ((n - 1 : ℕ) : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2 ≤ 4 := by
        have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        calc (n : ℝ) ^ (3 * (d / 2)) * ((n - 1 : ℕ) : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2
            ≤ (n : ℝ) ^ (3 * (d / 2)) * (n : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2 := by
              gcongr
          _ = ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 := by
              rw [← pow_add, show 3 * (d / 2) + d / 2 = 2 * d by omega, div_pow, ← pow_mul, mul_comm d 2]
          _ ≤ 4 := hinv_le
      calc _ ≤ (1 / 2 : ℝ) ^ (d / 2) * 4 := mul_le_mul hdiv_le hratio_le (by positivity) (by positivity)
        _ = 4 * (1 / 2 : ℝ) ^ (d / 2) := by ring
    rw [hsplit]
    calc |mainTerm n (d / 2) + errTerm n d|
        ≤ |mainTerm n (d / 2)| + |errTerm n d| := abs_add_le _ _
      _ ≤ 4 * (1 / 2 : ℝ) ^ (d / 2) + 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := add_le_add hmain_le herr_le
      _ = 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by ring
  · have heq : layerSum n d = errTerm n d := by dsimp only [errTerm]; rw [if_neg hev]
    rw [heq]
    calc |errTerm n d| ≤ 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := herr_le
      _ ≤ 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d / 2) := by positivity
          nlinarith

/-- For fixed `d`, `((2k + 1)_d) / (2k + 1)^d → 1`. -/
private lemma tendsto_descFactorial_div_pow (d : ℕ) :
    Tendsto (fun k : ℕ => (((2 * k + 1).descFactorial d : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ d)
      atTop (𝓝 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlin : Tendsto (fun k : ℕ => (1 : ℝ) - (d : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hinf : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
      exact tendsto_const_nhds.div_atTop hinf
    rw [sub_zero] at hlin
    have hmul := ih.mul hlin
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop d] with k hk
    have hdk : d ≤ 2 * k + 1 := by omega
    have hn_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hdk, pow_succ]
    field_simp [hn_ne]

/-- For fixed `d`, `layerSum (2k + 1) d` converges to `(-1/2)^m / m!` if `d = 2m`, else `0`. -/
private lemma tendsto_layerSum_fixed (d : ℕ) :
    Tendsto (fun k : ℕ =>
        haveI : NeZero (2 * k + 1) := ⟨by omega⟩
        layerSum (2 * k + 1) d) atTop
      (𝓝 (if Even d then (-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ) else 0)) := by
  have herr_tendsto : Tendsto (fun k : ℕ =>
      haveI : NeZero (2 * k + 1) := ⟨by omega⟩
      errTerm (2 * k + 1) d) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ =>
        (((2 * k + 1 : ℕ) : ℝ) ^ d / (((2 * k + 1).descFactorial d : ℕ) : ℝ)) ^ 2 *
          ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
            (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
              ((2 * k + 1 : ℕ) : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) atTop (𝓝 0) := by
      have hrat : Tendsto (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ d / (((2 * k + 1).descFactorial d : ℕ) : ℝ)) ^ 2)
          atTop (𝓝 ((1 : ℝ)⁻¹ ^ 2)) := by
        have h1 := (tendsto_descFactorial_div_pow d).inv₀ (by norm_num)
        exact (h1.congr fun k => by rw [inv_div]).pow 2
      have hsum : Tendsto (fun k : ℕ =>
          ∑ p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d),
            (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
              ((2 * k + 1 : ℕ) : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _p ∈ (Finset.range (d + 1)).filter (fun p => 2 * p < d), (0 : ℝ) by simp]
        refine tendsto_finsetSum _ fun p hp => ?_
        have h2p : 2 * p < d := (Finset.mem_filter.mp hp).2
        have hexp : -(((d - 2 * p : ℕ) : ℝ) / 18) < 0 := by
          have : (0 : ℝ) < ((d - 2 * p : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 2 * p by omega)
          linarith
        have hinf : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
        have hrp := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp hinf
        have hrp' : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) atTop (𝓝 0) :=
          hrp.congr fun k => by dsimp only [Function.comp_apply]; rw [neg_neg]
        simpa using hrp'.const_mul (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ)))
      simpa using hrat.mul hsum
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop d] with k hk
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    exact abs_errTerm_le (n := 2 * k + 1) (by omega)
  by_cases hev : Even d
  · rw [if_pos hev]
    have h2m : 2 * (d / 2) = d := by obtain ⟨m, rfl⟩ := hev; omega
    have hmain : Tendsto (fun k : ℕ => mainTerm (2 * k + 1) (d / 2)) atTop
        (𝓝 ((-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ))) := by
      dsimp only [mainTerm]
      have hratio : Tendsto (fun k : ℕ =>
          ((2 * k + 1 : ℕ) : ℝ) ^ (3 * (d / 2)) * (((2 * k + 1) - 1 : ℕ) : ℝ) ^ (d / 2) /
            (((2 * k + 1).descFactorial (2 * (d / 2)) : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ => ((((2 * k + 1) - 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ (d / 2))
            atTop (𝓝 (1 ^ (d / 2))) := by
          have hlin : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) := by
            have hinf : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
            exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hinf)
          rw [sub_zero] at hlin
          refine (hlin.congr fun k => ?_).pow (d / 2)
          have hn_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show (2 * k + 1) - 1 = 2 * k by omega]; push_cast; field_simp [hn_ne]; ring
        have h2 : Tendsto (fun k : ℕ =>
            ((((2 * k + 1 : ℕ) : ℝ) ^ (2 * (d / 2)) / (((2 * k + 1).descFactorial (2 * (d / 2)) : ℕ) : ℝ))) ^ 2)
            atTop (𝓝 ((1 : ℝ)⁻¹ ^ 2)) :=
          (((tendsto_descFactorial_div_pow (2 * (d / 2))).inv₀ (by norm_num)).congr fun k => by rw [inv_div]).pow 2
        have h12 := h1.mul h2
        rw [one_pow, inv_one, one_pow, mul_one] at h12
        refine h12.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop d] with k hk
        have hn_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hd_ne : (((2 * k + 1).descFactorial (2 * (d / 2)) : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 2 * (d / 2) ≤ 2 * k + 1)).ne'
        rw [div_pow, div_pow, ← pow_mul]
        have hpow_eq : ((2 * k + 1 : ℕ) : ℝ) ^ (2 * (d / 2) * 2) =
            ((2 * k + 1 : ℕ) : ℝ) ^ (3 * (d / 2)) * ((2 * k + 1 : ℕ) : ℝ) ^ (d / 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_eq]; field_simp [hn_ne, hd_ne]
      simpa using hratio.const_mul ((-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ))
    have hadd := hmain.add herr_tendsto
    rw [add_zero] at hadd
    exact hadd.congr fun k => by dsimp only [errTerm]; rw [if_pos hev]; ring
  · rw [if_neg hev]
    exact herr_tendsto.congr fun k => by dsimp only [errTerm]; rw [if_neg hev]

private lemma real_major_arc_tendsto :
    Tendsto
      (fun k : ℕ =>
        haveI : NeZero (2 * k + 1) := ⟨by omega⟩
        ∑ d ∈ Finset.range (Nat.log 2 (2 * k + 1) + 1), layerSum (2 * k + 1) d)
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Exponential series `∑_{m=0}^{M-1} (-1/2)^m / m! → exp(-1/2)`
  have hexp_sum : HasSum (fun m : ℕ => (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp (-(1 / 2 : ℝ))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-(1 / 2 : ℝ))
    simpa [Real.exp_eq_exp_ℝ, neg_div] using h
  -- Step 2: Summability of the tail `4 * (d + 1) * (1 / 2) ^ (d / 2)` by dominating with `100 * (4 / 5)^d`
  have htail_summable : Summable (fun d : ℕ => 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2)) := by
    have hgeom : Summable (fun d : ℕ => (100 : ℝ) * (4 / 5 : ℝ) ^ d) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 100
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) hgeom
    set m := d / 2
    have hd_le : d ≤ 2 * m + 1 := by omega
    have hdom_m : ∀ k : ℕ, 4 * ((2 * k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 80 * (16 / 25 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hstep : ((2 * (k + 1) + 2 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ) ≤ 25 / 16 * 2 := by
          have hpos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ hpos]; push_cast; linarith
        by_cases hk : k ≤ 4
        · interval_cases k <;> norm_num
        · have hk5 : 5 ≤ k := by omega
          have hlin : (4 : ℝ) * ((2 * (k + 1) + 2 : ℕ) : ℝ) ≤ (32 / 25 : ℝ) * (4 * ((2 * k + 2 : ℕ) : ℝ)) := by
            push_cast
            have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
            linarith
          calc 4 * ((2 * (k + 1) + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
              ≤ (32 / 25 : ℝ) * (4 * ((2 * k + 2 : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by
                rw [pow_succ]; exact mul_le_mul_of_nonneg_right hlin (by positivity)
            _ = (16 / 25 : ℝ) * (4 * ((2 * k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
            _ ≤ (16 / 25 : ℝ) * (80 * (16 / 25 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = 80 * (16 / 25 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have h1 : 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 4 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
      have : (d : ℝ) + 1 ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show d + 1 ≤ 2 * m + 2 by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (by positivity)
    have h2 : 80 * (16 / 25 : ℝ) ^ m ≤ 100 * (4 / 5 : ℝ) ^ d := by
      have hp : (4 / 5 : ℝ) ^ (2 * m + 1) ≤ (4 / 5 : ℝ) ^ d :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_le
      have heq : (4 / 5 : ℝ) ^ (2 * m + 1) = (4 / 5 : ℝ) * (16 / 25 : ℝ) ^ m := by
        rw [pow_succ, pow_mul]; norm_num; ring
      linarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 100)]
    exact (h1.trans (hdom_m m)).trans h2
  -- Pick `M ≥ 180` (so `2 * M ≥ 360`) large enough for both `ε/3` bounds
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hexp_sum.tendsto_sum_nat) (ε / 3) (by linarith)
  have htail_tendsto : Filter.Tendsto (fun N : ℕ => ∑' d : ℕ, 4 * (((d + N : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((d + N) / 2))
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_sum_nat_add (fun d : ℕ => 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2))
    simpa [add_comm] using h1
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / 3) (by linarith)
  set M := max 180 (max M₁ N₂)
  have hM_180 : 180 ≤ M := le_max_left _ _
  have hM_M1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_N2 : N₂ ≤ 2 * M := by omega
  have hpart1 : |∑ m ∈ Finset.range M, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) - Real.exp (-(1 / 2 : ℝ))| < ε / 3 := by
    simpa [Real.dist_eq] using hM₁ M hM_M1
  have hpart2 : ∑' d : ℕ, 4 * (((d + 2 * M : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((d + 2 * M) / 2) < ε / 3 := by
    have h := hN₂ (2 * M) hM_N2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at h
    exact h
  -- Step 3: Finite prefix `∑_{d < 2*M} layerSum (2k+1) d → ∑_{m < M} (-1/2)^m / m!`
  have hprefix_lim :
      Filter.Tendsto (fun k : ℕ =>
          haveI : NeZero (2 * k + 1) := ⟨by omega⟩
          ∑ d ∈ Finset.range (2 * M), layerSum (2 * k + 1) d)
        Filter.atTop (nhds (∑ m ∈ Finset.range M, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ))) := by
    have hsum := tendsto_finsetSum (Finset.range (2 * M)) fun d _ => tendsto_layerSum_fixed d
    have heq : (∑ d ∈ Finset.range (2 * M),
        if Even d then (-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ) else 0) =
        ∑ m ∈ Finset.range M, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_range]; have := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; omega
      · intro d₁ h₁ d₂ h₂ heq
        obtain ⟨m₁, rfl⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨m₂, rfl⟩ := (Finset.mem_filter.mp h₂).2
        omega
      · intro m hm
        exact ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
          ⟨m, by omega⟩⟩, by omega⟩
      · intro _ _; rfl
    rwa [heq] at hsum
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hprefix_lim) (ε / 3) (by linarith)
  refine ⟨max K₁ (max 64 (2 ^ (2 * M))), fun k hk => ?_⟩
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk64 : 64 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkM : 2 ^ (2 * M) ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hn128 : 128 ≤ 2 * k + 1 := by omega
  have hlogM : 2 * M ≤ Nat.log 2 (2 * k + 1) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  haveI : NeZero (2 * k + 1) := ⟨by omega⟩
  rw [Real.dist_eq]
  set A := ∑ d ∈ Finset.range (2 * M), layerSum (2 * k + 1) d
  set B := ∑ d ∈ (Finset.range (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d), layerSum (2 * k + 1) d
  set S := ∑ m ∈ Finset.range M, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)
  set E := Real.exp (-(1 / 2 : ℝ))
  have hsplit : ∑ d ∈ Finset.range (Nat.log 2 (2 * k + 1) + 1), layerSum (2 * k + 1) d = A + B := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.range (Nat.log 2 (2 * k + 1) + 1))
      (fun d => d < 2 * M) (fun d => layerSum (2 * k + 1) d)
    have hlt : (Finset.range (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => d < 2 * M) = Finset.range (2 * M) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hge : (Finset.range (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => ¬ d < 2 * M) =
        (Finset.range (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d) := by
      ext d; simp only [Finset.mem_filter, not_lt]
    rw [← h1, hlt, hge]
  have hpart3 : |A - S| < ε / 3 := by simpa [Real.dist_eq, A, S] using hK₁ k hk1
  have htail_le : |B| < ε / 3 := by
    calc |B| ≤ ∑ d ∈ (Finset.range (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d),
            |layerSum (2 * k + 1) d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Finset.range (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d),
            4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
          have h2 := (Finset.mem_filter.mp hd).2
          exact abs_layerSum_tail_le hn128 (by omega) (by omega)
      _ = ∑ j ∈ Finset.range (Nat.log 2 (2 * k + 1) + 1 - 2 * M),
            4 * (((j + 2 * M : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((j + 2 * M) / 2) := by
          refine Finset.sum_bij (fun d _ => d - 2 * M) ?_ ?_ ?_ ?_
          · intro d hd; rw [Finset.mem_range]
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
            have h2 := (Finset.mem_filter.mp hd).2; omega
          · intro d₁ h₁ d₂ h₂ heq
            have a1 := (Finset.mem_filter.mp h₁).2; have a2 := (Finset.mem_filter.mp h₂).2; omega
          · intro j hj
            refine ⟨j + 2 * M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by omega⟩, by omega⟩
          · intro d hd; have h2 := (Finset.mem_filter.mp hd).2
            rw [Nat.sub_add_cancel h2]
      _ ≤ ∑' j : ℕ, 4 * (((j + 2 * M : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((j + 2 * M) / 2) := by
          let f : ℕ → ℝ := fun d => 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2)
          have hsh : Summable (fun j : ℕ => f (j + 2 * M)) :=
            (summable_nat_add_iff (2 * M)).mpr htail_summable
          exact hsh.sum_le_tsum _ (fun _ _ => by positivity)
      _ < ε / 3 := hpart2
  rw [hsplit]
  have htri : |A + B - E| ≤ |A - S| + |S - E| + |B| := by
    calc |A + B - E| = |(A - S) + (S - E) + B| := by ring_nf
      _ ≤ |(A - S) + (S - E)| + |B| := abs_add_le _ _
      _ ≤ |A - S| + |S - E| + |B| := by linarith [abs_add_le (A - S) (S - E)]
  linarith

end LatinSquareMajorArc

theorem OMA.latinGrowthMajorArc : OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H1 := by
  dsimp only [OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H1]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp LatinSquareMajorArc.real_major_arc_tendsto).congr fun k => ?_
  dsimp only [Function.comp_apply]
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  exact (LatinSquareMajorArc.major_arc_eq_sum_layerSum ⟨k, rfl⟩).symm

end

-- Source: latinMinor.lean
-- Credit: @peters (minor-arc reduction and spectral estimates, PR #113170)
section

/-!
# Balanced sparse and medium characters for the minor arcs

For the unnormalized permutation Fourier transform on a cyclic group, translation of the range
annihilates every character whose coordinates have nonzero sum. Parseval and invariance under
permuting coordinates give a finite bound on any union or subset of large frequency orbits.
Their normalized cubic contribution has norm at most 1/n. The remaining two estimates concern
balanced, small-orbit characters, divided at one percent defect from a constant.

The Parseval and orbit argument follows Section 2 of Eberhard, Manners and Mrazović,
*Additive triples of bijections, or the toroidal semiqueens problem*.
https://arxiv.org/abs/1510.05987
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

theorem castFinEquiv {n : ℕ} [NeZero n] (i : Fin n) :
    (i.val:ZMod n) = ZMod.finEquiv n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.natCast_zmod_val (n := n+1) i

theorem characterFormula {n : ℕ} [NeZero n] (a : ZMod n) : ZMod.stdAddChar a =
    Complex.exp (2*Real.pi*Complex.I*(a.val:ℂ)/(n:ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

set_option maxHeartbeats 1600000 in
/-- The nonzero-sum frequencies vanish. For any collection of the remaining frequencies whose
coordinate orbits satisfy the stated threshold, Parseval bounds the normalized cubic sum. -/
theorem spectralEstimates (n : ℕ) [NeZero n] :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    (∀ r : Fin n → ZMod n, (∑ i, r i) ≠ 0 → F r = 0) ∧
    (∀ s : Finset (Fin n → ZMod n), (∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(orbit r).card) →
      ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ)) := by
  classical
  let phase (r v : Fin n → ZMod n) : ℂ := ∏ i, ZMod.stdAddChar (r i*v i)
  let coefficient (r : Fin n → ZMod n) : ℂ :=
    ∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))
  let frequencyOrbit (r : Fin n → ZMod n) : Finset (Fin n → ZMod n) :=
    univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
  have phaseSub (r v w : Fin n → ZMod n) :
      phase r v * starRingEnd ℂ (phase r w) = phase r (fun i => v i-w i) := by
    unfold phase
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ZMod.stdAddChar (r i*v i)*starRingEnd ℂ (ZMod.stdAddChar (r i*w i)) = ZMod.stdAddChar (r i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : Fin n → ZMod n) :
      (∑ r : Fin n → ZMod n, phase r v) = if ∀ i, v i=0 then (n:ℂ)^n else 0 := by
    unfold phase
    rw [← Fintype.prod_sum (fun i x => ZMod.stdAddChar (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, ZMod.stdAddChar (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, ZMod.card]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  have permutationParseval :
      (∑ r : Fin n → ZMod n, ‖coefficient r‖^2) = (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
    have hterm (r : Fin n → ZMod n) : coefficient r * starRingEnd ℂ (coefficient r) =
        ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase r (fun i => V t.1 i - V t.2 i) := by
      change (∑ π, phase r (V π)) * starRingEnd ℂ (∑ π, phase r (V π)) = _
      rw [map_sum, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => phaseSub r (V π) (V τ)
    have equal (π τ : Equiv.Perm (Fin n)) : (∀ i, V π i-V τ i = 0) ↔ π=τ := by
      constructor
      · intro hh
        ext i
        have val := congrArg ZMod.val (sub_eq_zero.mp (hh i))
        simpa only [V, ZMod.val_natCast_of_lt (π i).isLt, ZMod.val_natCast_of_lt (τ i).isLt] using val
      · rintro rfl i
        simp
    have hc : (∑ r : Fin n → ZMod n, coefficient r*starRingEnd ℂ (coefficient r)) = (n:ℂ)^n*(n.factorial:ℂ) := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [phaseOrthogonal, equal]
      rw [Fintype.sum_prod_type]
      simp [Fintype.card_perm, mul_comm]
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
    exact_mod_cast hc
  have coefficientReindex (r : Fin n → ZMod n) (σ : Equiv.Perm (Fin n)) :
      coefficient (r ∘ σ) = coefficient r := by
    classical
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => σ.symm.trans π
      invFun := fun π => σ.trans π
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    unfold coefficient
    rw [← e.sum_comp (fun π : Equiv.Perm (Fin n) => phase r (fun i => ((π i).val:ZMod n)))]
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold phase
    rw [← Equiv.prod_comp σ (fun j => ZMod.stdAddChar (r j * (((e π) j).val : ZMod n)))]
    simp [e]
  have orbitSquareBound (r : Fin n → ZMod n) :
      ((frequencyOrbit r).card:ℝ)*‖coefficient r‖^2 ≤ (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    have eq (s) (hs : s ∈ frequencyOrbit r) : coefficient s = coefficient r := by
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hs
      exact coefficientReindex r σ
    calc
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient r‖^2 := by simp
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient s‖^2 := Finset.sum_congr rfl (fun s hs => by rw [eq s hs])
      _ ≤ ∑ s : Fin n → ZMod n, ‖coefficient s‖^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => by positivity)
      _ = _ := permutationParseval
  have highCoefficient (r : Fin n → ZMod n)
      (h : (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      ‖coefficient r‖ ≤ (n.factorial:ℝ)^2/(n:ℝ)^n := by
    let N := (n:ℝ)^n
    let A := (n.factorial:ℝ)
    let V := ((frequencyOrbit r).card:ℝ)
    have n0 : n ≠ 0 := NeZero.ne n
    have Npos : 0 < N := by dsimp [N]; positivity
    have Apos : 0 < A := by dsimp [A]; positivity
    have hv : N^3 ≤ A^3*V := by dsimp [N,A,V]; exact_mod_cast h
    have ob : V*‖coefficient r‖^2 ≤ N*A := orbitSquareBound r
    have hs : (N*‖coefficient r‖)^2 ≤ (A^2)^2 := by
      apply (mul_le_mul_iff_right₀ Npos).mp
      calc
        N*(N*‖coefficient r‖)^2 = N^3*‖coefficient r‖^2 := by ring
        _ ≤ (A^3*V)*‖coefficient r‖^2 := mul_le_mul_of_nonneg_right hv (by positivity)
        _ = A^3*(V*‖coefficient r‖^2) := by ring
        _ ≤ A^3*(N*A) := mul_le_mul_of_nonneg_left ob (by positivity)
        _ = N*(A^2)^2 := by ring
    have ht := (sq_le_sq₀ (mul_nonneg Npos.le (norm_nonneg _)) (sq_nonneg A)).mp hs
    exact (le_div_iff₀ Npos).mpr (by rwa [mul_comm])
  have highThirdMoment (s : Finset (Fin n → ZMod n))
      (h : ∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      ‖(∑ r ∈ s, coefficient r^2*starRingEnd ℂ (coefficient r))/
        ((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ) := by
    classical
    let A := (n.factorial:ℝ)
    let N := (n:ℝ)^n
    have n0 : n ≠ 0 := NeZero.ne n
    have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n0
    have Apos : 0 < A := by dsimp [A]; positivity
    have Npos : 0 < N := by dsimp [N]; positivity
    have ob : (∑ r ∈ s, ‖coefficient r‖^2) ≤ N*A := by
      rw [← permutationParseval]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by positivity)
    have lim : ‖∑ r ∈ s, coefficient r^2*starRingEnd ℂ (coefficient r)‖ ≤ A^3 := calc
      _ ≤ ∑ r ∈ s, ‖coefficient r^2*starRingEnd ℂ (coefficient r)‖ := norm_sum_le _ _
      _ = ∑ r ∈ s, ‖coefficient r‖^2*‖coefficient r‖ := by simp
      _ ≤ ∑ r ∈ s, ‖coefficient r‖^2*(A^2/N) := Finset.sum_le_sum
        (fun r hr => mul_le_mul_of_nonneg_left (highCoefficient r (h r hr)) (sq_nonneg _))
      _ = (∑ r ∈ s, ‖coefficient r‖^2)*(A^2/N) := (Finset.sum_mul ..).symm
      _ ≤ (N*A)*(A^2/N) := mul_le_mul_of_nonneg_right ob (by positivity)
      _ = _ := by field_simp [Npos.ne']
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc
      _ ≤ A^3/((n:ℝ)*A^3) := div_le_div_of_nonneg_right lim (by positivity)
      _ = 1/(n:ℝ) := by field_simp [np.ne',Apos.ne']
  have zeroOffBalanced (r : Fin n → ZMod n) (h : ∑ i, r i ≠ 0) :
      coefficient r = 0 := by
    classical
    let T := Equiv.addRight (1:Fin n)
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => π.trans T
      invFun := fun π => π.trans T.symm
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    have hc (s : Finset (Fin n)) : ZMod.stdAddChar (∑ i ∈ s, r i) = ∏ i ∈ s, ZMod.stdAddChar (r i) := by
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
    have shifted (π : Equiv.Perm (Fin n)) :
        phase r (fun i => (((e π) i).val:ZMod n)) =
        phase r (fun i => ((π i).val:ZMod n)) * ZMod.stdAddChar (∑ i, r i) := by
      unfold phase
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only
      have eq : (((e π) i).val : ZMod n) = ((π i).val:ZMod n) + 1 := by
        rw [castFinEquiv, castFinEquiv]
        change ZMod.finEquiv n (π i+1) = ZMod.finEquiv n (π i)+1
        rw [map_add, map_one]
      rw [eq, mul_add, mul_one, AddChar.map_add_eq_mul]
    have inv : coefficient r = coefficient r * ZMod.stdAddChar (∑ i, r i) := by
      unfold coefficient
      calc
        (∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))) =
            ∑ π : Equiv.Perm (Fin n), phase r (fun i => (((e π) i).val:ZMod n)) :=
          (e.sum_comp (fun π => phase r (fun i => ((π i).val:ZMod n)))).symm
        _ = _ := by simp_rw [shifted]; rw [Finset.sum_mul]
    have hn : ZMod.stdAddChar (∑ i, r i) ≠ 1 := by
      intro hh
      exact h (ZMod.injective_stdAddChar (hh.trans (ZMod.stdAddChar (N := n)).map_zero_eq_one.symm))
    have hz : coefficient r*(ZMod.stdAddChar (∑ i, r i)-1) = 0 := by linear_combination -inv
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨zeroOffBalanced, highThirdMoment⟩

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

open Finset Filter
open scoped BigOperators Topology Classical

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

theorem filterClassical {ι : Type*} (s : Finset ι) (p : ι → Prop) [d : DecidablePred p] :
    s.filter p = @Finset.filter ι p (fun _ => Classical.propDecidable _) s :=
  @Finset.filter_congr_decidable ι s p d (fun _ => Classical.propDecidable _)

theorem partitionThird {ι : Type*} [Fintype ι] (M B G S : ι → Prop)
    (w : ι → ℂ) (hz : ∀ i, ¬B i → w i=0) :
    (∑ i ∈ univ.filter M, w i) = (∑ i ∈ univ.filter (fun i => M i ∧ G i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ S i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ ¬S i), w i) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : M i <;> by_cases hb : B i <;> by_cases hg : G i <;> by_cases hs : S i <;>
    simp [hm,hb,hg,hs,hz]

theorem normMass {ι : Type*} (n : ℕ) (F : ι → ℂ) (s : Finset ι) :
    ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      (∑ r ∈ s, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum (fun r _ => by simp [pow_succ])

set_option maxHeartbeats 600000 in
theorem splitEstimate {ι : Type*} [Fintype ι] (n : ℕ) (M B G S : ι → Prop) (F : ι → ℂ)
    (balanced : ∀ r, ¬B r → F r = 0)
    (high : ∀ s : Finset ι, (∀ r ∈ s, G r) →
      ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ)) :
    ‖(∑ r ∈ univ.filter M, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  let w := fun r => F r^2*starRingEnd ℂ (F r)
  have hw : ∀ r, ¬B r → w r=0 := fun r hr => by
    have hf : F r=0 := balanced r hr
    simp [w,hf]
  rw [partitionThird M B G S w hw, add_div, add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ (normMass n F (univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r))))
  refine (norm_add_le _ _).trans (add_le_add ?_ (normMass n F (univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r))))
  exact high (univ.filter (fun r => M r ∧ G r)) (fun r hr => (Finset.mem_filter.mp hr).2.2)

set_option maxHeartbeats 1200000 in
theorem pointwiseSplit (n : ℕ) [NeZero n] (M S : (Fin n → ZMod n) → Prop) :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let G (r : Fin n → ZMod n) := (n^n)^3 ≤ n.factorial^3*(orbit r).card
    let B (r : Fin n → ZMod n) := (∑ i, r i)=0
    ‖(∑ r ∈ univ.filter M, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  intro F orbit G B
  obtain ⟨balanced, high⟩ := spectralEstimates n
  simpa only [filterClassical] using (splitEstimate n M B G S F balanced high)

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

open Finset Filter OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates
open scoped BigOperators Topology Classical

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1

/-- The absolute cubic mass of balanced characters between logarithmic defect and one percent defect,
after deleting the large permutation orbits. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

/-- The absolute cubic mass of balanced characters separated from every constant by more than
one percent of the coordinates, after deleting the large permutation orbits. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

section Proof

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2 := by
  intro ha hb
  let mass (k : ℕ) (sparse : Bool) :=
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ if sparse then near r else ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)
  change Tendsto (fun k => mass k true) atTop (𝓝 0) at ha
  change Tendsto (fun k => mass k false) atTop (𝓝 0) at hb
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have castTop : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddTop
  have invn : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop castTop
  have lim : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)+mass k true+mass k false) atTop (𝓝 0) := by
    simpa only [add_zero] using (invn.add ha).add hb
  unfold OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2
  refine squeeze_zero_norm (fun k => ?_) lim
  dsimp only
  simp_rw [← characterFormula]
  simpa [mass, filterClassical] using (pointwiseSplit (2*k+1)
    (fun r => ¬ ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 (2*k+1))
    (fun r => ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ (2*k+1)/100))

end Proof

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1

end

-- Source: .oma/OrbitAverage.lean
section

open Finset
namespace OrbitAverage
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

def occ (r : A → B) (j : B) := (univ.filter fun i => r i = j).card
noncomputable def cls (r : A → B) : Finset (A → B) := by
  classical exact univ.filter fun s => ∀ j, occ s j = occ r j

lemma occ_comp (r : A → B) (p : Equiv.Perm A) (j : B) : occ (r ∘ p) j = occ r j := by
  classical
  apply Finset.card_equiv p
  simp [Function.comp]

lemma mem_cls_iff (r s : A → B) : s ∈ cls r ↔ ∃ p : Equiv.Perm A, s = r ∘ p := by
  classical
  simp only [cls,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have hh (j : B) : Nonempty ({i // s i = j} ≃ {i // r i = j}) := by
      apply Fintype.card_eq.mp
      simpa [occ, Fintype.card_subtype] using h j
    let e := fun j => (hh j).some
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨p,rfl⟩; exact occ_comp r p

theorem average [DecidableEq A] (r : A → B) (g : (A → B) → ℂ) :
    ((cls r).card : ℂ) * (∑ p : Equiv.Perm A, g (r ∘ p)) =
      ((Fintype.card A).factorial : ℂ) * ∑ s ∈ cls r, g s := by
  classical
  have row (s : A → B) (hs : s ∈ cls r) :
      (∑ p : Equiv.Perm A, g (s ∘ p)) = ∑ p : Equiv.Perm A, g (r ∘ p) := by
    obtain ⟨q,rfl⟩ := (mem_cls_iff _ _).1 hs
    exact Equiv.sum_comp (Equiv.mulLeft q) (fun p : Equiv.Perm A => g (r ∘ p))
  have col (p : Equiv.Perm A) : (∑ s ∈ cls r, g (s ∘ p)) = ∑ s ∈ cls r, g s := by
    let e : (A → B) ≃ (A → B) := { toFun := fun f => f ∘ p, invFun := fun f => f ∘ p.symm,
                                     left_inv := fun f => by ext; simp, right_inv := fun f => by ext; simp }
    apply Finset.sum_equiv e _ (fun _ _ => rfl)
    intro s; simp [cls, e, occ_comp]
  calc
    _ = ∑ s ∈ cls r, ∑ p : Equiv.Perm A, g (s ∘ p) := by
      symm; calc
        _ = ∑ _s ∈ cls r, ∑ p : Equiv.Perm A, g (r ∘ p) := sum_congr rfl row
        _ = _ := by simp
    _ = _ := by rw [sum_comm]; simp_rw [col]; simp [Fintype.card_perm]

end OrbitAverage

end

-- Source: .oma/ProfileOrbit.lean
section

open Finset OrbitAverage
namespace ProfileOrbit
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem factorial_eq (r : A → B) :
    (cls r).card * (∏ j, (occ r j).factorial) = (Fintype.card A).factorial := by
  classical
  have h := average r (fun s => if s = r then (1:ℂ) else 0)
  have hr : r ∈ cls r := (mem_cls_iff r r).mpr ⟨1,rfl⟩
  have hh : (∑ p : Equiv.Perm A, if r ∘ p = r then (1:ℂ) else 0) =
      (Fintype.card {p : Equiv.Perm A // r ∘ p = r} : ℂ) := by simp [Fintype.card_subtype]
  simp only [hh, sum_ite_eq', hr, if_true, mul_one] at h
  rw [DomMulAct.stabilizer_card] at h
  simpa [occ, Fintype.card_subtype] using (show (cls r).card *
    (∏ j, (Fintype.card {a // r a = j}).factorial) = _ by exact_mod_cast h)

lemma sum_occ (r : A → B) : ∑ j, occ r j = Fintype.card A := by
  classical
  simpa [occ,Fintype.card_subtype] using (Fintype.card_congr (Equiv.sigmaFiberEquiv r))

theorem card_cls (r : A → B) : (cls r).card = Nat.multinomial univ (occ r) := by
  have h := Nat.multinomial_spec univ (occ r)
  rw [sum_occ] at h
  have hg := factorial_eq r
  rw [mul_comm, ← h] at hg
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun _ _ => Nat.factorial_pos _) hg

lemma pow_le_choose (a b : ℕ) (h : a ≤ b) : 2^a ≤ (a+b).choose a := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    have hba : a+1 ≤ b := h
    have h1 := ih b (by omega)
    have hh : (a+(a+1)).choose (a+1) = (a+(a+1)).choose a := by
      rw [← Nat.choose_symm (show a ≤ a+(a+1) by omega)]; congr 1 <;> omega
    have h2 := (ih (a+1) (by omega)).trans (hh.symm.le.trans
      (Nat.choose_le_choose (a+1) (show a+(a+1) ≤ a+b by omega)))
    rw [Nat.succ_add, Nat.choose_succ_succ, pow_succ]; exact (Nat.mul_two _).le.trans (Nat.add_le_add h1 h2)

/-- An orbit with no class larger than M grows at least exponentially in the defect. -/
lemma multinomial_ge {B : Type*} [DecidableEq B] (s : Finset B) (f : B → ℕ)
    (p : B) (hp : p ∉ s) (hmax : ∀ i ∈ s, f i ≤ f p) :
    2^(∑ i ∈ s, f i) ≤ Nat.multinomial (insert p s) f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hap : a ≠ p := by grind
    have hps : p ∉ s := by grind
    have ho := ih hps (fun i hi => hmax _ (mem_insert_of_mem hi))
    rw [insert_comm, Nat.multinomial_insert (by grind : a ∉ insert p s), sum_insert ha, pow_add]
    refine Nat.mul_le_mul (pow_le_choose _ _ ?_) ho
    rw [sum_insert hps]; exact (hmax a (mem_insert_self _ _)).trans (Nat.le_add_right _ _)

end ProfileOrbit

end

-- Source: .oma/Sparseval.lean
section

open Finset
namespace Sparseval

/-- A positive-radius bound directly from the support-counting identity, with no
complex integration or alternating sums. Here Q is the normalized L² mass. -/
theorem radius_bound {n m : ℕ} (hm : m ≤ n) (Q : ℕ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial) {x : ℝ} (hx : 0 ≤ x) :
    Q m * x^m * (1+x)^(n-m) ≤ Real.exp (n*x) := by
  have ht (i : ℕ) (hi : i ≤ n-m) :
      Q m * x^m * (x^i * ((n-m).choose i : ℝ)) ≤ (n*x)^(m+i) / (m+i).factorial := by
    have h := single_le_sum (f := fun k => ((n-k).choose (m+i-k) : ℝ) * Q k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hQ k)) (show m ∈ range (m+i+1) by simp)
    rw [hcount _ (by omega), Nat.add_sub_cancel_left] at h
    calc
      _ = (((n-m).choose i : ℝ) * Q m) * x^(m+i) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg hx (m+i))
      _ = _ := by rw [mul_pow]; ring
  calc
    _ = ∑ i ∈ range (n-m+1), Q m * x^m * (x^i * ((n-m).choose i : ℝ)) := by
      rw [add_comm (1:ℝ), add_pow, mul_sum]; simp
    _ ≤ ∑ i ∈ range (n-m+1), (n*x)^(m+i) / (m+i).factorial :=
      sum_le_sum fun i hi => ht _ (by simpa using hi)
    _ ≤ ∑ i ∈ range (m+(n-m+1)), (n*x)^i / i.factorial := by
      rw [sum_range_add (fun i => (n*x)^i / (i.factorial : ℝ)) m (n-m+1)]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => by positivity)
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _

/-- Optimizing the radius gives the correct square-root binomial exponential rate.
The form with x^m on the left avoids negative powers at m = 0. -/
theorem sparse_mass {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Q : ℕ → ℝ)
    (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial) :
    let x := Real.sqrt ((m:ℝ)/n)
    Q m * x^m ≤ Real.exp ((m:ℝ)/2 + m*x) := by
  dsimp only
  set x := Real.sqrt ((m:ℝ)/n)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hsq : x^2 * n = m := by
    rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ m/n)]; field_simp
  have hl := Real.le_log_one_add_of_nonneg hx
  have hl' : x - x^2/2 ≤ Real.log (1+x) := by
    refine le_trans ?_ hl
    apply (le_div_iff₀ (by linarith : 0 < x + 2)).mpr
    nlinarith [pow_nonneg hx 3]
  have hr := radius_bound hm Q hQ hcount hx
  have he : (1+x)^(n-m) = Real.exp (((n:ℝ)-m)*Real.log (1+x)) := by
    rw [← Nat.cast_sub hm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [he] at hr
  apply (le_div_iff₀ (Real.exp_pos _)).2 at hr
  rw [← Real.exp_sub] at hr
  refine hr.trans (Real.exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hm')
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (sq_nonneg x)]

end Sparseval

end

-- Source: .oma/SparsePointwise.lean
section

open Finset
open scoped BigOperators

namespace LatinSquare.SparsePointwise

variable {n : ℕ} [NeZero n]

noncomputable def coeff (s : Finset (Fin n)) (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ZMod.stdAddChar (∑ i ∈ s, r i * ((π i).val : ZMod n))

theorem coeff_actual (r : Fin n → ZMod n) : coeff univ r =
    ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n)) := by
  apply Finset.sum_congr rfl; intro π _
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

def bump (r : Fin n → ZMod n) (j : Fin n) (a : ZMod n) (i : Fin n) :=
  r i + if i = j then a else 0

/-- Eberhard–Manners–Mrazović (6.1), without division. -/
theorem contraction (s : Finset (Fin n)) (r : Fin n → ZMod n) {k : Fin n}
    (hk : k ∉ s) (ha : r k ≠ 0) :
    ((n - s.card : ℕ) : ℂ) * coeff (insert k s) r =
      -(∑ j ∈ s, coeff s (bump r j (r k))) := by
  classical
  let v (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
  let t (π : Equiv.Perm (Fin n)) (j : Fin n) := ZMod.stdAddChar
    ((∑ i ∈ s, r i * v π i) + r k * v π j)
  let T (j : Fin n) := ∑ π : Equiv.Perm (Fin n), t π j
  have orth (π : Equiv.Perm (Fin n)) : ∑ j, t π j = 0 := by
    simp only [t, AddChar.map_add_eq_mul, ← Finset.mul_sum]
    apply mul_eq_zero_of_right
    have hv (i : Fin n) : (i.val : ZMod n) = ZMod.finEquiv n i := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact ZMod.natCast_zmod_val (n := n+1) i
    let e := π.trans (ZMod.finEquiv n).toEquiv
    change ∑ i, ZMod.stdAddChar (r k * ((π i).val : ZMod n)) = 0
    simp_rw [hv]
    change ∑ i, ZMod.stdAddChar (r k * e i) = 0
    rw [e.sum_comp (fun x => ZMod.stdAddChar (r k * x))]
    simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n ha)
  have zero : ∑ j, T j = 0 := by
    simp only [T]; rw [Finset.sum_comm]; simp [orth]
  have inside (j) (hj : j ∈ s) : T j = coeff s (bump r j (r k)) := by
    unfold T coeff
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold t
    apply congrArg (ZMod.stdAddChar (N := n))
    simp [bump, add_mul, Finset.sum_add_distrib, ite_mul, hj, v]
  have outside (j) (hj : j ∉ s) : T j = coeff (insert k s) r := by
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => (Equiv.swap k j).trans π
      invFun := fun π => (Equiv.swap k j).trans π
      left_inv := fun π => by ext; simp
      right_inv := fun π => by ext; simp }
    change (∑ π, t π j) = ∑ π, ZMod.stdAddChar (∑ i ∈ insert k s, r i * v π i)
    rw [← e.sum_comp (fun π => ZMod.stdAddChar (∑ i ∈ insert k s, r i * v π i))]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_insert hk, add_comm]
    have eqi (i) (hi : i ∈ s) : v (e π) i = v π i := by
      simp [v, e, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hk) (ne_of_mem_of_not_mem hi hj)]
    rw [show (∑ i ∈ s, r i * v (e π) i) = ∑ i ∈ s, r i * v π i from
      Finset.sum_congr rfl (fun i hi => congrArg (fun x => r i * x) (eqi i hi))]
    simp [t, v, e]
  have h := Finset.sum_add_sum_compl s T
  rw [zero, Finset.sum_congr rfl inside,
    Finset.sum_congr rfl (fun j hj => outside j (mem_compl.mp hj))] at h
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin] at h
  linear_combination h

/-- Odd-order groups admit a pivot cancelling at most half the nonzero frequencies. -/
theorem pivot (hn : Odd n) (s : Finset (Fin n)) (hs : s.Nonempty) (r : Fin n → ZMod n)
    (hr : ∀ i ∈ s, r i ≠ 0) : ∃ k ∈ s, 2 * (s.filter (fun i => r i = -r k)).card ≤ s.card := by
  classical
  let A (k : Fin n) := s.filter (fun i => r i = -r k)
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image (fun k => (A k).card) hs
  refine ⟨k,hk,?_⟩
  change 2 * (A k).card ≤ s.card
  by_cases he : (A k).Nonempty
  · obtain ⟨j,hj⟩ := he
    obtain ⟨hjs,hjk⟩ := mem_filter.mp hj
    have hneq : -r k ≠ r k := by
      intro hh
      rcases (ZMod.neg_eq_self_iff _).mp hh with hh|hh
      · exact hr k hk hh
      · obtain ⟨x,hx⟩ := hn; omega
    have hd : Disjoint (A k) (A j) := by
      apply Finset.disjoint_left.mpr
      intro i hi hij
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hij).2
      simp only [hjk, neg_neg] at h2
      exact hneq (h1.symm.trans h2)
    have hsub : A k ∪ A j ⊆ s := union_subset (filter_subset ..) (filter_subset ..)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hd] at hcard
    have := hmin j hjs
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem coeff_erase {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s)
    (r : Fin n → ZMod n) (h : r j = 0) : coeff s r = coeff (s.erase j) r := by
  unfold coeff
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← insert_erase hj, sum_insert (notMem_erase _ _), h, zero_mul, zero_add, erase_insert (notMem_erase _ _)]

/-- A convenient relaxed version of (6.2) for induction. -/
theorem step (hn : Odd n) (s : Finset (Fin n)) (hs : s.Nonempty) (r : Fin n → ZMod n)
    (hr : ∀ i ∈ s, r i ≠ 0) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h1 : ∀ (t : Finset (Fin n)) (a : Fin n → ZMod n), t.card = s.card-1 →
      (∀ i ∈ t, a i ≠ 0) → ‖coeff t a‖ ≤ u)
    (h2 : ∀ (t : Finset (Fin n)) (a : Fin n → ZMod n), t.card = s.card-2 →
      (∀ i ∈ t, a i ≠ 0) → ‖coeff t a‖ ≤ w) :
    ((n:ℝ) - s.card + 1) * ‖coeff s r‖ ≤ (s.card:ℝ)*u + (s.card:ℝ)/2*w := by
  classical
  obtain ⟨k,hk,hkcard⟩ := pivot hn s hs r hr
  let t := s.erase k
  have ht : t.card = s.card - 1 := card_erase_of_mem hk
  have hc := contraction t r (k := k) (notMem_erase _ _) (hr k hk)
  rw [show insert k t = s from insert_erase hk] at hc
  have hnorm := congrArg norm hc
  simp only [norm_mul, norm_natCast, norm_neg] at hnorm
  have hcn : s.card ≤ n := by simpa using card_le_univ s
  have hspos := hs.card_pos
  have hc' : ((n-t.card:ℕ):ℝ) = (n:ℝ)-s.card+1 := by
    rw [ht, Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ s.card)]
    push_cast; ring
  rw [hc'] at hnorm
  let p (j : Fin n) := r j = -r k
  have hterm (j) (hj : j ∈ t) : ‖coeff t (bump r j (r k))‖ ≤ u + (if p j then w else 0) := by
    have hjs := (mem_erase.mp hj).2
    by_cases hp : p j
    · rw [if_pos hp, coeff_erase hj _ (by simp [bump, show r j = -r k from hp])]
      apply le_trans (h2 _ _ (by rw [card_erase_of_mem hj, ht]; omega) ?_) (by linarith)
      intro i hi
      obtain ⟨hij,hit⟩ := mem_erase.mp hi
      simpa [bump,hij] using hr i ((mem_erase.mp hit).2)
    · rw [if_neg hp, add_zero]
      apply h1 _ _ ht
      intro i hi
      by_cases hij : i=j
      · subst i; simpa [p, bump, add_eq_zero_iff_eq_neg] using hp
      · simpa [bump,hij] using hr i ((mem_erase.mp hi).2)
  have hsub : t.filter p ⊆ s.filter p := filter_subset_filter _ (erase_subset _ _)
  have hpcard := card_le_card hsub
  have hhalf : ((t.filter p).card:ℝ)*2 ≤ s.card := by
    exact_mod_cast (show (t.filter p).card*2 ≤ s.card by change 2*(s.filter p).card ≤ s.card at hkcard; omega)
  calc
    _ = _ := hnorm
    _ ≤ ∑ j ∈ t, ‖coeff t (bump r j (r k))‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ t, (u + (if p j then w else 0)) := sum_le_sum hterm
    _ = (t.card:ℝ)*u + ((t.filter p).card:ℝ)*w := by
      rw [sum_add_distrib, ← Finset.sum_filter p (fun _ => w)]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t.card ≤ s.card by omega)) hu)
      (mul_le_mul_of_nonneg_right (by linarith) hw)

noncomputable def B (n : ℕ) : ℕ → ℝ
  | 0 => n.factorial
  | m+1 => B n m * (17/20) * Real.sqrt (((m+1 : ℕ):ℝ)/n)

lemma B_nonneg (n m : ℕ) : 0 ≤ B n m := by
  induction m with
  | zero => simp [B]
  | succ m ih => rw [B]; positivity

private lemma numeric (N M : ℝ) (hN : 0 < N) (hm : 2 ≤ M) (hl : M*100 ≤ N)
    (small : M = 2 ∨ 3 ≤ M) :
    let x := Real.sqrt ((M-1)/N)
    let y := Real.sqrt (M/N)
    M*((if M=2 then 0 else 1)*(17/20)*x + 1/2) ≤
      (N-M+1)*(17/20)^2*x*y := by
  dsimp only
  let x := Real.sqrt ((M-1)/N)
  let y := Real.sqrt (M/N)
  change M*((if M=2 then 0 else 1)*(17/20)*x + 1/2) ≤ (N-M+1)*(17/20)^2*x*y
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have xx : x^2 = (M-1)/N := Real.sq_sqrt (div_nonneg (by linarith) hN.le)
  have yy : y^2 = M/N := Real.sq_sqrt (div_nonneg (by linarith) hN.le)
  have ysmall : y ≤ 1/10 := by
    have : y^2 ≤ 1/100 := by rw [yy]; apply (div_le_iff₀ hN).mpr; linarith
    nlinarith
  suffices goal : y^2*((if M=2 then 0 else 1)*(17/20)*x+1/2) ≤ (99/100)*(17/20)^2*x*y by
    calc
      _ = N*(y^2*((if M=2 then 0 else 1)*(17/20)*x+1/2)) := by rw [yy]; field_simp
      _ ≤ N*((99/100)*(17/20)^2*x*y) := mul_le_mul_of_nonneg_left goal hN.le
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (show N*(99/100) ≤ N-M+1 by linarith) (show 0 ≤ (17/20:ℝ)^2*x*y by positivity)
        linarith only [this]
  rcases small with he|he
  · rw [if_pos he]
    have hx' : 7/10*y ≤ x := by
      have hs : (7/10)^2*y^2 ≤ x^2 := by
        rw [xx, yy, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx' hy]
  · rw [if_neg (by linarith : M ≠ 2)]
    have hx' : 4/5*y ≤ x := by
      have hs : (4/5)^2*y^2 ≤ x^2 := by
        rw [xx, yy, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; linarith
      nlinarith
    have hxy := mul_le_mul_of_nonneg_right hx' hy
    have hxy' := mul_le_mul_of_nonneg_right ysmall (mul_nonneg hx hy)
    nlinarith only [hxy,hxy',mul_nonneg hx hy]

theorem singleton_zero (k : Fin n) (r : Fin n → ZMod n) (hr : r k ≠ 0) :
    coeff {k} r = 0 := by
  have h := contraction ∅ r (k:=k) (by simp) hr
  simpa [NeZero.ne n] using h

theorem sparse_aux (hn : Odd n) (m : ℕ) (s : Finset (Fin n)) (hs : s.card = m)
    (r : Fin n → ZMod n) (hr : ∀ i ∈ s, r i ≠ 0) (hl : m*100 ≤ n) : ‖coeff s r‖ ≤ B n m := by
  classical
  induction m using Nat.strong_induction_on generalizing s r with
  | h m ih =>
    match m with
    | 0 => obtain rfl := card_eq_zero.mp hs; simp [coeff,B,Fintype.card_perm]
    | 1 => obtain ⟨k,rfl⟩ := card_eq_one.mp hs; rw [singleton_zero k r (hr k (by simp)), norm_zero]; exact B_nonneg ..
    | k+2 =>
      let M : ℝ := (k:ℝ)+2
      let N : ℝ := n
      let x := Real.sqrt ((M-1)/N)
      let y := Real.sqrt (M/N)
      let c : ℝ := if M=2 then 0 else 1
      have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
      have hm : (s.card:ℝ) = M := by simp [hs,M]
      have hN : 0 < N := by dsimp [N]; exact_mod_cast NeZero.pos n
      have hM : M*100 ≤ N := by dsimp [N,M]; exact_mod_cast hl
      have hstep := step hn s (card_pos.mp (by omega)) r hr (c*B n (k+1)) (B n k)
        (mul_nonneg hc (B_nonneg ..)) (B_nonneg ..) (by
          intro t a ht ha
          have ht' : t.card = k+1 := by omega
          by_cases he : M=2
          · have hk : k=0 := by dsimp [M] at he; exact_mod_cast (show (k:ℝ)=0 by linarith)
            obtain ⟨i,rfl⟩ := card_eq_one.mp (show t.card=1 by omega)
            simp [c,he,singleton_zero i a (ha i (by simp))]
          · simpa [c,he] using ih (k+1) (by omega) t ht' a ha (by omega)) (by
          intro t a ht ha; exact ih k (by omega) t (by omega) a ha (by omega))
      rw [hm] at hstep
      have hnum := numeric N M hN (by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) k]) hM (by
        by_cases hk : k=0
        · left; simp [hk,M]
        · right
          dsimp [M]
          exact_mod_cast (show 3 ≤ k+2 by omega))
      change M*(c*(17/20)*x+1/2) ≤ (N-M+1)*(17/20)^2*x*y at hnum
      have b1 : B n (k+1) = B n k * (17/20) * x := by simp [B,x,M,N]; ring_nf <;> simp
      have b2 : B n (k+2) = B n (k+1) * (17/20) * y := by simp [B,y,M,N,Nat.cast_add]; ring_nf <;> simp
      have pos : 0 < N-M+1 := by linarith
      apply (le_of_mul_le_mul_left _ pos)
      calc
        (N-M+1)*‖coeff s r‖ ≤ _ := hstep
        _ = (M*(c*(17/20)*x+1/2))*B n k := by rw [b1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnum (B_nonneg ..)
        _ = (N-M+1)*B n (k+2) := by rw [b2,b1]; ring

lemma B_formula (n m : ℕ) : B n m = (n.factorial:ℝ)*(17/20)^m*
    Real.sqrt ((m.factorial:ℝ)/(n:ℝ)^m) := by
  induction m with
  | zero => simp [B]
  | succ m ih =>
    rw [B, ih, pow_succ (17/20:ℝ), Nat.factorial_succ, Nat.cast_mul, pow_succ (n:ℝ)]
    have he : (((m+1:ℕ):ℝ)*m.factorial) / ((n:ℝ)^m * n) =
        ((m.factorial:ℝ)/(n:ℝ)^m)*(((m+1:ℕ):ℝ)/n) := by ring
    rw [he, Real.sqrt_mul (by positivity)]
    ring

/-- Normalized pointwise bound for the permutation Fourier coefficient, with no implicit
constant and no lower cutoff on support size. -/
theorem pointwise (hn : Odd n) (r : Fin n → ZMod n) :
    let m := (univ.filter (fun i => r i ≠ 0)).card
    m*100 ≤ n →
    ‖(∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))) /
        (n.factorial:ℂ)‖ ≤ (17/20:ℝ)^m * Real.sqrt ((m.factorial:ℝ)/(n:ℝ)^m) := by
  classical
  let s := univ.filter (fun i => r i ≠ 0)
  intro m hl
  have h := sparse_aux hn s.card s rfl r (fun i hi => (mem_filter.mp hi).2) hl
  have he : coeff univ r = coeff s r := by
    unfold coeff
    refine Finset.sum_congr rfl fun π _ => ?_
    apply congrArg (ZMod.stdAddChar (N:=n))
    exact (sum_subset (subset_univ s) (fun i _ hi => by
      have : r i = 0 := by simpa [s] using hi
      simp [this])).symm
  rw [← coeff_actual, he, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [B_formula] at h
  change _ ≤ ((17/20:ℝ)^s.card * Real.sqrt ((s.card.factorial:ℝ)/(n:ℝ)^s.card)) * n.factorial
  linarith only [h]

end LatinSquare.SparsePointwise

end

-- Source: .oma/SupportCount.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace LatinSquare.SupportCount

variable {n : ℕ} [NeZero n]

noncomputable def coeff (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))

def supp (r : Fin n → ZMod n) : Finset (Fin n) := univ.filter fun i => r i ≠ 0

noncomputable def Q (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => (supp r).card = k),
    ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2

omit [NeZero n] in
private theorem card_agree (s : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter
      (fun τ => ∀ i ∈ s, π i = τ i)).card = (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ i ∈ s, π i = τ i)
  let S : Finset (Fin n) := sᶜ
  let rel (τ : T) : Equiv.Perm (Fin n) := τ.val.trans π.symm
  have hs (τ : T) : (rel τ).support ⊆ S := by
    intro i hi
    apply mem_compl.mpr
    intro his
    have ht := (mem_filter.mp τ.property).2 i his
    exact (Equiv.Perm.mem_support.mp hi) (by simp [rel, ← ht])
  let e : T ≃ Equiv.Perm S :=
    { toFun := fun τ => (rel τ).subtypePerm (Equiv.Perm.isInvariant_of_support_le (hs τ))
      invFun := fun σ => ⟨σ.ofSubtype.trans π, mem_filter.mpr ⟨mem_univ _, fun i hi => by
        rw [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ (show i ∉ S by simpa [S] using hi)]⟩⟩
      left_inv := fun τ => by
        apply Subtype.ext
        change (Equiv.Perm.ofSubtype ((rel τ).subtypePerm _) : Equiv.Perm (Fin n)).trans π = τ.val
        rw [Equiv.Perm.ofSubtype_subtypePerm _ (fun i hi => hs τ (Equiv.Perm.mem_support.mpr hi))]
        ext i
        simp [rel]
      right_inv := fun σ => by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        simp [rel, Equiv.Perm.subtypePerm_apply, Equiv.Perm.ofSubtype_apply_of_mem σ i.property] }
  change T.card = _
  simpa [Fintype.card_perm, S, Finset.card_compl] using Fintype.card_congr e

private theorem fixed_support (s : Finset (Fin n)) :
    ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s), ‖coeff r‖ ^ 2 =
      (n : ℝ) ^ s.card * n.factorial * (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s)
  let e : (s → ZMod n) ≃ T :=
    { toFun := fun a => ⟨fun i => if h : i ∈ s then a ⟨i, h⟩ else 0,
        mem_filter.mpr ⟨mem_univ _, fun i hi => by
          by_contra hn
          simp [supp, hn] at hi⟩⟩
      invFun := fun r i => r.val i
      left_inv := fun a => by funext i; simp [i.property]
      right_inv := fun r => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · simp [hi]
        · simp only [dif_neg hi]
          by_contra hn
          exact hi ((mem_filter.mp r.property).2 (by simpa [supp] using Ne.symm hn)) }
  let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
  let phase (a : s → ZMod n) (v : s → ZMod n) : ℂ := ∏ i, ZMod.stdAddChar (a i * v i)
  have hcoeff (a : s → ZMod n) : coeff (e a).val = ∑ π : Equiv.Perm (Fin n), phase a (fun i => V π i) := by
    apply sum_congr rfl
    intro π _
    change (∏ i, ZMod.stdAddChar ((e a).val i * V π i)) = ∏ i : s, ZMod.stdAddChar (a i * V π i)
    calc
      _ = ∏ i ∈ s, ZMod.stdAddChar ((e a).val i * V π i) := by
        symm
        exact Finset.prod_subset (subset_univ _) (fun i _ hi => by simp [e, hi])
      _ = ∏ i : s, ZMod.stdAddChar ((e a).val i * V π i) := (Finset.prod_coe_sort s _).symm
      _ = _ := Finset.prod_congr rfl fun i _ => by simp [e, i.property]
  have phaseSub (a v w : s → ZMod n) :
      phase a v * starRingEnd ℂ (phase a w) = phase a (fun i => v i - w i) := by
    unfold phase
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ZMod.stdAddChar (a i*v i)*starRingEnd ℂ (ZMod.stdAddChar (a i*w i)) =
      ZMod.stdAddChar (a i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : s → ZMod n) :
      (∑ a : s → ZMod n, phase a v) = if ∀ i, v i=0 then (n:ℂ)^s.card else 0 := by
    unfold phase
    rw [← Fintype.prod_sum (fun i x => ZMod.stdAddChar (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, ZMod.stdAddChar (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, ZMod.card]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  have hterm (a : s → ZMod n) : coeff (e a).val * starRingEnd ℂ (coeff (e a).val) =
      ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase a (fun i => V t.1 i - V t.2 i) := by
    rw [hcoeff, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => phaseSub a (fun i => V π i) (fun i => V τ i)
  have agree (π τ : Equiv.Perm (Fin n)) : (∀ i : s, V π i - V τ i = 0) ↔ ∀ i ∈ s, π i = τ i := by
    constructor
    · intro hh i hi
      apply Fin.ext
      have val := congrArg ZMod.val (sub_eq_zero.mp (hh ⟨i, hi⟩))
      simpa only [V, ZMod.val_natCast_of_lt (π i).isLt, ZMod.val_natCast_of_lt (τ i).isLt] using val
    · intro hh i
      simp [V, hh i i.property]
  have hc : (∑ a : s → ZMod n, coeff (e a).val * starRingEnd ℂ (coeff (e a).val)) =
      (n:ℂ)^s.card * n.factorial * (n - s.card).factorial := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [phaseOrthogonal, agree]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_agree]
    simp [Fintype.card_perm, mul_comm, mul_left_comm, mul_assoc]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
  have hr : (∑ a : s → ZMod n, ‖coeff (e a).val‖^2) =
      (n:ℝ)^s.card * n.factorial * (n - s.card).factorial := by exact_mod_cast hc
  rw [e.sum_comp (fun r => ‖coeff r.val‖^2)] at hr
  exact (Finset.sum_coe_sort T (fun r => ‖coeff r‖^2)).symm.trans hr

theorem Q_nonneg (n : ℕ) [NeZero n] (k : ℕ) : 0 ≤ Q n k := by
  unfold Q
  exact Finset.sum_nonneg fun r _ => by positivity

/-- Double-count a frequency of support size `k` once for each containing `j`-set. -/
theorem hcount (n : ℕ) [NeZero n] (j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (j + 1), ((n - k).choose (j - k) : ℝ) * Q n k =
      (n : ℝ) ^ j / j.factorial := by
  classical
  let U : Finset (Fin n → ZMod n) := univ
  let S := (univ : Finset (Fin n)).powersetCard j
  let sz (r : Fin n → ZMod n) := (supp r).card
  let c (k : ℕ) : ℝ := (n - k).choose (j - k)
  let w (r : Fin n → ZMod n) : ℝ := ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2
  calc
    _ = ∑ k ∈ range (j + 1), ∑ r ∈ U.filter (fun r => sz r = k), c (sz r) * w r := by
      apply sum_congr rfl
      intro k _
      change c k * (∑ r ∈ U.filter (fun r => sz r = k), w r) = _
      rw [mul_sum]
      exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
    _ = ∑ r ∈ U.filter (fun r => sz r ∈ range (j + 1)), c (sz r) * w r :=
      sum_fiberwise_eq_sum_filter U (range (j + 1)) sz (fun r => c (sz r) * w r)
    _ = ∑ r ∈ U, ∑ s ∈ S, if supp r ⊆ s then w r else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases hr : sz r ≤ j
      · rw [if_pos (mem_range.mpr (Nat.lt_succ_of_le hr))]
        dsimp [S, c, sz]
        rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hr]
        simp
      · rw [if_neg (fun h => hr (Nat.le_of_lt_succ (mem_range.mp h)))]
        have he : S.filter (fun s => supp r ⊆ s) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          obtain ⟨hs, hr'⟩ := mem_filter.mp hs
          exact hr ((card_le_card hr').trans (mem_powersetCard.mp hs).2.le)
        simp [he]
    _ = ∑ s ∈ S, ∑ r ∈ U.filter (fun r => supp r ⊆ s), w r := by
      rw [sum_comm]
      simp only [sum_filter]
    _ = ∑ _ ∈ S, (n : ℝ) ^ j * n.factorial * (n - j).factorial / (n.factorial : ℝ) ^ 2 := by
      apply sum_congr rfl
      intro s hs
      simp only [w, ← sum_div, U, fixed_support, (mem_powersetCard.mp hs).2]
    _ = _ := by
      have hc : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
      simp only [sum_const, S, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      calc
        _ = (n : ℝ) ^ j * ((n.choose j : ℝ) * j.factorial * (n - j).factorial) := by ring
        _ = _ := by rw [hc]

end LatinSquare.SupportCount

end

-- Source: .oma/SparseTail.lean
section

open Finset Filter
open scoped Topology

namespace SparseTail

private theorem factorial_upper {m : ℕ} (hm : 0 < m) :
    (m.factorial : ℝ) ≤ (2 * Real.exp 1 * m)^2 * ((m : ℝ) / Real.exp 1)^m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : Stirling.stirlingSeq m ≤ Real.exp 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    change Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq 1 at h
    rw [Stirling.stirlingSeq_one] at h
    have hroot : (1 : ℝ) ≤ √2 := by
      calc
        (1 : ℝ) = √1 := by simp
        _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
    exact h.trans (div_le_self (Real.exp_nonneg _) hroot)
  unfold Stirling.stirlingSeq at hs
  apply (div_le_iff₀ (by positivity)).mp at hs
  refine hs.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hroot : √(2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show (0:ℝ) ≤ m by positivity)]
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hb : (1 : ℝ) ≤ 2 * Real.exp 1 * m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hm1)]
  calc
    _ ≤ Real.exp 1 * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hroot (Real.exp_nonneg _)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2 * Real.exp 1 * (m : ℝ) by positivity)]

/-- Multiplying normalized mass by the pointwise bound leaves only a polynomial
factor and a geometric factor. The exponential parts of Stirling and the mass
bound cancel at the radius `sqrt (m/n)`. -/
theorem scalar_bound {n m : ℕ} (hm : 0 < m) (hsparse : 100 * m ≤ n)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial)
    {C U : ℝ} (hC : 0 ≤ C)
    (hU : U ≤ C * (17/20)^m * Real.sqrt ((m.factorial : ℝ) / (n : ℝ)^m)) :
    Q m * U ≤ (2 * Real.exp 1 * C) * (m : ℝ) * ((17/20) * Real.exp (1/10))^m := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set x := Real.sqrt ((m:ℝ)/n)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = (m:ℝ)/n := Real.sq_sqrt (by positivity)
  have hxsmall : x ≤ 1/10 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    apply (div_le_iff₀ hn').2
    have h : (100 : ℝ) * m ≤ n := by exact_mod_cast hsparse
    linarith
  let t := x^m * Real.exp (-(m:ℝ)/2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t^2 = ((m : ℝ) / Real.exp 1)^m / (n : ℝ)^m := by
    calc
      t^2 = (x^2)^m * Real.exp (-(m:ℝ)) := by
        dsimp [t]
        rw [mul_pow, ← pow_mul x, Nat.mul_comm m 2, pow_mul x, ← Real.exp_nat_mul]
        rw [show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring]
      _ = _ := by
        rw [hx2, show -(m : ℝ) = (m : ℝ) * (-1) by ring, Real.exp_nat_mul,
          Real.exp_neg, ← mul_pow, ← div_pow]
        congr 1
        ring
  have hf : Real.sqrt ((m.factorial : ℝ)/(n:ℝ)^m) ≤ (2 * Real.exp 1 * m) * t := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, ht2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (factorial_upper hm) (by positivity)
  have hmass : Q m * x^m ≤ Real.exp ((m:ℝ)/2 + m*x) :=
    Sparseval.sparse_mass hn (by omega) Q hQ hcount
  have hprod : Q m * t ≤ Real.exp ((m:ℝ)/10) := by
    calc
      _ = (Q m * x^m) * Real.exp (-(m:ℝ)/2) := by dsimp [t]; ring
      _ ≤ Real.exp ((m:ℝ)/2 + m*x) * Real.exp (-(m:ℝ)/2) :=
        mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hxsmall hm'.le])
  calc
    _ ≤ Q m * (C * (17/20)^m * Real.sqrt ((m.factorial : ℝ) / (n : ℝ)^m)) :=
      mul_le_mul_of_nonneg_left hU (hQ _)
    _ ≤ Q m * (C * (17/20)^m * ((2 * Real.exp 1 * m) * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (hQ _)
    _ = (2 * Real.exp 1 * C * (m : ℝ) * (17/20)^m) * (Q m * t) := by ring
    _ ≤ (2 * Real.exp 1 * C * (m : ℝ) * (17/20)^m) * Real.exp ((m:ℝ)/10) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf

/-- Base two logarithms give a suitable moving lower cutoff. -/
theorem tendsto_log_two : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

/-- The sparse portion above any diverging cutoff contributes a vanishing
normalized mass. Bounds are needed only eventually, allowing restriction to odd
orders or hypotheses that hold only once the order is large. -/
theorem sparse_tail_tendsto {l : Filter ℕ} {L : ℕ → ℕ} (hL : Tendsto L l atTop)
    (s : ℕ → Finset ℕ) (Q U : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdata : ∀ᶠ n in l,
      (∀ k, 0 ≤ Q n k) ∧
      (∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q n k =
        (n : ℝ)^j / j.factorial) ∧
      (∀ m ∈ s n, L n ≤ m ∧ 0 < m ∧ 100*m ≤ n ∧ 0 ≤ U n m ∧
        U n m ≤ C * (17/20)^m * Real.sqrt ((m.factorial : ℝ) / (n : ℝ)^m))) :
    Tendsto (fun n => ∑ m ∈ s n, Q n m * U n m) l (𝓝 0) := by
  let r : ℝ := (17/20) * Real.exp (1/10)
  let g (m : ℕ) : ℝ := (2 * Real.exp 1 * C) * ((m : ℝ) * r^m)
  have hg0 (m : ℕ) : 0 ≤ g m := by dsimp [g, r]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1/10) (by norm_num) (by norm_num)
    dsimp [r]
    linarith
  have hg : Summable g := by
    apply Summable.mul_left
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  have hgt := (tendsto_sum_nat_add g).comp hL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgt
  · filter_upwards [hdata] with n ⟨hQ, _, hs⟩
    exact sum_nonneg fun m hm => mul_nonneg (hQ m) (hs m hm).2.2.2.1
  · filter_upwards [hdata] with n ⟨hQ, hc, hs⟩
    calc
      _ ≤ ∑ m ∈ s n, g m := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨_, hmpos, hmn, _, hU⟩ := hs m hm
        simpa only [g, r, ← mul_assoc] using scalar_bound hmpos hmn (Q n) hQ hc hC hU
      _ = ∑ k ∈ (s n).image (fun m => m - L n), g (k + L n) := by
        rw [sum_image (f := fun k => g (k + L n)) (fun a ha b hb hab => by
          have hla := (hs a (Finset.mem_coe.mp ha)).1
          have hlb := (hs b (Finset.mem_coe.mp hb)).1
          omega)]
        exact sum_congr rfl fun m hm => by rw [Nat.sub_add_cancel (hs m hm).1]
      _ ≤ _ := (hg.comp_injective (fun a b hab => by omega)).sum_le_tsum _ (fun k _ => hg0 _)

end SparseTail

end

-- Source: .oma/SparseActual.lean
section

open Finset Filter
open scoped BigOperators Topology

namespace LatinSquare.SparseActual

open SupportCount
variable {n : ℕ} [NeZero n]

/-- Translating every frequency by a constant changes the Fourier coefficient only by
an overall unit phase. -/
theorem norm_shift (r : Fin n → ZMod n) (c : ZMod n) :
    ‖coeff (fun i => r i + c)‖ = ‖coeff r‖ := by
  let g (i : Fin n) := ZMod.stdAddChar (c * (i.val : ZMod n))
  have hg : ‖∏ i, g i‖ = 1 := by simp [g, ZMod.stdAddChar_apply, Circle.norm_coe]
  unfold coeff
  simp_rw [add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]
  have hπ (π : Equiv.Perm (Fin n)) : (∏ i, ZMod.stdAddChar (c * ((π i).val : ZMod n))) = ∏ i, g i := Equiv.prod_comp π g
  simp_rw [hπ, ← sum_mul, norm_mul, hg, mul_one]

noncomputable def U (n m : ℕ) : ℝ := (17/20:ℝ)^m * Real.sqrt ((m.factorial:ℝ)/(n:ℝ)^m)

def sizes (n : ℕ) := Icc (Nat.log 2 n + 1) (n/100)

private noncomputable def weight (r : Fin n → ZMod n) := (‖coeff r‖ / (n.factorial:ℝ))^3

private def defect (r : Fin n → ZMod n) (c : ZMod n) := (univ.filter (fun i => r i ≠ c)).card

private theorem one_center (c : ZMod n) :
    (∑ r ∈ univ.filter (fun r => defect r c ∈ sizes n), weight r) =
      ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
  classical
  let e := Equiv.addRight (fun _ : Fin n => c)
  have hdef (r : Fin n → ZMod n) : defect (e r) c = (supp r).card := by
    simp [e,defect,supp]
  have hw (r : Fin n → ZMod n) : weight (e r) = weight r := by
    unfold weight; rw [show e r = (fun i => r i + c) from rfl, norm_shift]
  rw [sum_filter, sum_filter, ← Equiv.sum_comp e (fun r => if defect r c ∈ sizes n then weight r else 0)]
  simp only [hdef, hw]

/-- Cover by the possible centers (without requiring uniqueness), gaining just the factor
`n` from the diagonal translation orbit. -/
private theorem all_centers (S : Finset (Fin n → ZMod n))
    (hs : ∀ r ∈ S, ∃ c, defect r c ∈ sizes n) :
    ∑ r ∈ S, weight r ≤ (n:ℝ) * ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
  classical
  let w (c : ZMod n) (r : Fin n → ZMod n) := if defect r c ∈ sizes n then weight r else 0
  have hp (c) (r) : 0 ≤ w c r := by dsimp [w,weight]; split <;> positivity
  calc
    _ ≤ ∑ r ∈ S, ∑ c, w c r := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨c,hc⟩ := hs r hr
      calc
        _ = w c r := (if_pos hc).symm
        _ ≤ _ := single_le_sum (fun i _ => hp i r) (mem_univ c)
    _ ≤ ∑ r, ∑ c, w c r := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => sum_nonneg (fun c _ => hp c r))
    _ = ∑ c : ZMod n, ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
      rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
      simpa only [sum_filter, w] using one_center c
    _ = _ := by simp [nsmul_eq_mul, ZMod.card]

theorem finite_bound (hn : Odd n) (S : Finset (Fin n → ZMod n))
    (hs : ∀ r ∈ S, (¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n) ∧
      ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100) :
    (∑ r ∈ S, ‖coeff r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤ ∑ m ∈ sizes n, Q n m * U n m := by
  classical
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hc := all_centers S (by
    intro r hr
    obtain ⟨hlo,c,hhi⟩ := hs r hr
    exact ⟨c,mem_Icc.mpr ⟨by have h := not_le.mp (fun h => hlo ⟨c,h⟩); exact h,hhi⟩⟩)
  have hmass : (∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r) ≤
      ∑ m ∈ sizes n, Q n m * U n m := by
    rw [← sum_fiberwise_eq_sum_filter univ (sizes n) (fun r : Fin n → ZMod n => (supp r).card) weight]
    refine sum_le_sum fun m hm => ?_
    unfold Q
    rw [sum_mul]
    refine sum_le_sum fun r hr => ?_
    have hsupp := (mem_filter.mp hr).2
    have hhi := (mem_Icc.mp hm).2
    have hle : m*100 ≤ n := by omega
    have hu := SparsePointwise.pointwise hn r (by change (supp r).card*100 ≤ n; rwa [hsupp])
    change ‖coeff r / (n.factorial:ℂ)‖ ≤ U n (supp r).card at hu
    rw [hsupp, norm_div, Complex.norm_natCast] at hu
    calc
      _ = (‖coeff r‖^2/(n.factorial:ℝ)^2) * (‖coeff r‖/(n.factorial:ℝ)) := by unfold weight; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  calc
    _ = (∑ r ∈ S, weight r) / n := by simp only [weight, div_pow, ← sum_div]; ring
    _ ≤ _ := (div_le_iff₀ hp).mpr (hc.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hmass hp.le))

private noncomputable def Q' (n m : ℕ) : ℝ := if h : n=0 then 0 else
  haveI : NeZero n := ⟨h⟩
  Q n m

private theorem Q'_eq (n m : ℕ) [NeZero n] : Q' n m = Q n m := by simp [Q', NeZero.ne n]

private theorem tail : Tendsto (fun n => ∑ m ∈ sizes n, Q' n m * U n m) atTop (𝓝 0) := by
  apply SparseTail.sparse_tail_tendsto SparseTail.tendsto_log_two (sizes) Q' U (C:=1) (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with n hn
  haveI : NeZero n := ⟨by omega⟩
  simp only [Q'_eq]
  refine ⟨Q_nonneg n, hcount n, ?_⟩
  intro m hm
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold U; positivity
  · simp [U]

/-- The absolute cubic sum over *any* subset of the near-constant minor arcs vanishes
on the exact `n (n!)³` normalization. In particular one may impose the balance and
small-orbit filters without needing to prove that they are preserved by our cover. -/
theorem actual_tendsto (S : (k : ℕ) → Finset (Fin (2*k+1) → ZMod (2*k+1)))
    (hs : ∀ k r, r ∈ S k →
      (¬ ∃ c, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 (2*k+1)) ∧
      ∃ c, (univ.filter (fun i => r i ≠ c)).card ≤ (2*k+1)/100) :
    Tendsto (fun k => (∑ r ∈ S k, ‖coeff r‖^3)/(((2*k+1:ℕ):ℝ)*((2*k+1).factorial:ℝ)^3))
      atTop (𝓝 0) := by
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) (tail.comp oddTop)
  simpa only [Function.comp_apply, Q'_eq] using finite_bound (n:=2*k+1) ⟨k,by omega⟩ (S k) (hs k)

open scoped Classical in
/-- The exact `H1` statement (with balanced characters and small orbits). -/
theorem sparse_minor :
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0) := by
  apply actual_tendsto
  intro k r hr
  obtain ⟨hm,_,_,hn⟩ := (mem_filter.mp hr).2
  exact ⟨hm,hn⟩

end LatinSquare.SparseActual

end

-- Source: .oma/ProfileCount.lean
section

open scoped BigOperators
open Finset Filter

namespace LatinSquare

/-- A frequency histogram with `n` slots and total weight `n`. -/
abbrev FrequencyProfile (n : ℕ) := {f : Fin n → Fin (n + 1) // ∑ i, (f i : ℕ) = n}

def profileSupport {n : ℕ} (f : Fin n → Fin (n + 1)) : ℕ :=
  (univ.filter (fun i => (f i : ℕ) ≠ 0)).card

noncomputable def profileOrbit {n : ℕ} (f : Fin n → Fin (n + 1)) : ℝ :=
  (n.factorial : ℝ) / ∏ i, (Nat.factorial (f i : ℕ) : ℝ)

private theorem factorial_mul_shifted (a b : ℕ) :
    (a + 1).factorial * (b + 1).factorial ≤ (a + b + 1).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ (a + b + 1),
      Nat.factorial_succ (b + 1), mul_left_comm (a + 1).factorial]
    exact Nat.mul_le_mul (by omega) ih

private theorem prod_factorial_shifted {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i + 1).factorial ≤ ((∑ i ∈ s, f i) + 1).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (Nat.mul_le_mul_left _ ih).trans (factorial_mul_shifted _ _)

private theorem profile_prod_factorial_le {n : ℕ} (f : FrequencyProfile n) :
    ∏ i, (f.1 i : ℕ).factorial ≤ (n - profileSupport f.1 + 1).factorial := by
  let s := univ.filter (fun i => (f.1 i : ℕ) ≠ 0)
  have hsum : ∑ i ∈ s, (f.1 i : ℕ) = n := by
    exact (sum_filter_of_ne fun _ _ h => h).trans f.2
  have hsum' : (∑ i ∈ s, ((f.1 i : ℕ) - 1)) = n - s.card := by
    rw [Finset.sum_tsub_distrib s (g := fun _ => 1) (fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)]
    exact congrArg₂ (· - ·) hsum (by simp)
  have hprod : ∏ i ∈ s, (f.1 i : ℕ).factorial = ∏ i, (f.1 i : ℕ).factorial := by
    exact prod_filter_of_ne fun i _ h hi => h (by simp [hi])
  rw [← hprod, profileSupport, ← hsum']
  refine (le_of_eq (prod_congr rfl fun i hi => ?_)).trans
    (prod_factorial_shifted s (fun i => (f.1 i : ℕ) - 1))
  congr 1
  exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)).symm

/-- A uniform exponential bound on orbit size forces the support to have vanishing density. -/
theorem eventually_support_mul_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : FrequencyProfile n,
      profileOrbit f.1 ≤ Real.exp (10 * (n : ℝ)) → A * profileSupport f.1 ≤ n := by
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (20 * (A : ℝ)))
  filter_upwards [eventually_ge_atTop (2 * A * (B + 1) + B)] with n hn f hf
  let k := profileSupport f.1
  have hk : k ≤ n := (card_filter_le _ _).trans (by simp)
  -- Bounding the denominator by `m!` leaves `n - m` factors, each at least `B`.
  let m := max (n - k + 1) B
  have hm₀ : B ≤ m := le_max_right _ _
  have hm₁ : n - k + 1 ≤ m := le_max_left _ _
  by_cases hk0 : k = 0
  · simp [← show k = profileSupport f.1 from rfl, hk0]
  have hmn : m ≤ n := max_le (by omega) (by omega)
  have hfact : m.factorial * B ^ (n - m) ≤ n.factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial hmn
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm₀ _)).trans h
  have hden : (∏ i, ((f.1 i : ℕ).factorial : ℝ)) ≤ (m.factorial : ℝ) := by
    exact_mod_cast (profile_prod_factorial_le f).trans (Nat.factorial_le hm₁)
  have hdenpos : 0 < ∏ i, ((f.1 i : ℕ).factorial : ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcast : (m.factorial : ℝ) * (B : ℝ) ^ (n - m) ≤ (n.factorial : ℝ) := by exact_mod_cast hfact
  have hkexp : (B : ℝ) ^ (n - m) ≤ Real.exp (10 * (n : ℝ)) := by
    apply le_trans _ hf
    apply (le_div_iff₀ hdenpos).mpr
    exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans (by simpa [mul_comm] using hcast)
  have hlog : 20 * (A : ℝ) * ((n - m : ℕ) : ℝ) ≤ 10 * (n : ℝ) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_mul, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) hB.le _).trans hkexp
  have hnat : 2 * A * (n - m) ≤ n := by
    have : ((2 * A * (n - m) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hkm : k ≤ (n - m) + (B + 1) := by
    rcases le_total (n - k + 1) B with h | h
    · have : m = B := max_eq_right h
      omega
    · have : m = n - k + 1 := max_eq_left h
      omega
  have hh := Nat.mul_le_mul_left (2 * A) hkm
  rw [Nat.mul_add, mul_assoc] at hh
  change A * k ≤ n
  omega

/-- The finite set of profiles whose permutation orbit has size at most `exp (10*n)`. -/
noncomputable def smallFrequencyProfiles (n : ℕ) : Finset (Fin n → Fin (n + 1)) := by
  classical
  exact univ.filter fun f => (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ Real.exp (10 * (n : ℝ))

@[simp] theorem mem_smallFrequencyProfiles {n : ℕ} {f : Fin n → Fin (n + 1)} :
    f ∈ smallFrequencyProfiles n ↔
      (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ Real.exp (10 * (n : ℝ)) := by
  classical
  simp [smallFrequencyProfiles]

/-- The number of small-orbit profiles is subexponential in `n`. -/
theorem eventually_card_smallFrequencyProfiles_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((smallFrequencyProfiles n).card : ℝ) ≤ Real.exp (ε * (n : ℝ)) := by
  let s := Real.exp (-ε / 3)
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs' : 0 < (1 - s)^2 := by positivity [sub_pos.mpr hs1]
  obtain ⟨A, hA⟩ := (eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).eventually (gt_mem_nhds hs')))
  specialize hA A le_rfl
  filter_upwards [eventually_support_mul_le A] with n hn
  -- Each positive coordinate has the extra weight `s^A`. The support bound makes
  -- the product weight at least `s^(2*n)` on every profile in the set.
  let w (j : Fin (n + 1)) := s ^ ((j : ℕ) + if (j : ℕ) = 0 then 0 else A)
  have hw0 (j) : 0 ≤ w j := by dsimp [w]; positivity
  have hw : ∑ j, w j ≤ s⁻¹ := by
    have hw' (j : Fin n) : w j.succ ≤ s ^ A * s ^ (j : ℕ) := by
      calc
        w j.succ = (s ^ A * s ^ (j : ℕ)) * s := by
          simp only [w, Fin.val_succ, Nat.succ_ne_zero, if_false, pow_add]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1.le
    have hgeom : ∑ j : Fin n, s ^ (j : ℕ) ≤ (1 - s)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range]
      rw [← one_div, le_div_iff₀ (sub_pos.mpr hs1), geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)
    calc
      ∑ j, w j = 1 + ∑ j : Fin n, w j.succ := by rw [Fin.sum_univ_succ]; simp [w]
      _ ≤ 1 + s ^ A * ∑ j : Fin n, s ^ (j : ℕ) := by
        rw [mul_sum]
        exact add_le_add_right (sum_le_sum fun j _ => hw' j) _
      _ ≤ 1 + (1 - s) ^ 2 * (1 - s)⁻¹ := by gcongr
      _ = 2 - s := by field_simp [ne_of_gt (sub_pos.mpr hs1)]; ring
      _ ≤ s⁻¹ := by
        rw [← one_div, le_div_iff₀ hs0]
        nlinarith [sq_nonneg (1 - s)]
  have hlower (f : Fin n → Fin (n + 1)) (hf : f ∈ smallFrequencyProfiles n) :
      s ^ (2 * n) ≤ ∏ i, w (f i) := by
    obtain ⟨hfst, hfnd⟩ := mem_smallFrequencyProfiles.mp hf
    have hk := hn ⟨f, hfst⟩ hfnd
    simp only [w, prod_pow_eq_pow_sum, sum_add_distrib, hfst]
    have h : (∑ i : Fin n, if (f i : ℕ) = 0 then 0 else A) = A * profileSupport f := by
      rw [profileSupport, mul_comm A, ← Finset.sum_const_nat (fun _ _ => rfl :
        ∀ x ∈ univ.filter (fun i => (f i : ℕ) ≠ 0), (fun _ => A) x = A), sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : (f i : ℕ) = 0 <;> simp [h]
    rw [h]
    apply pow_le_pow_of_le_one hs0.le hs1.le
    exact (Nat.add_le_add_left hk _).trans_eq (by omega)
  have hbound : ((smallFrequencyProfiles n).card : ℝ) * s ^ (2 * n) ≤ (s⁻¹)^n := by
    calc
      _ = ∑ _f ∈ smallFrequencyProfiles n, s ^ (2 * n) := by simp
      _ ≤ ∑ f ∈ smallFrequencyProfiles n, ∏ i, w (f i) := sum_le_sum hlower
      _ ≤ ∑ f : Fin n → Fin (n + 1), ∏ i, w (f i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => prod_nonneg fun i _ => hw0 (f i))
      _ = (∑ j, w j)^n := by rw [← Fintype.prod_sum]; simp
      _ ≤ (s⁻¹)^n := pow_le_pow_left₀ (sum_nonneg fun j _ => hw0 j) hw _
  apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < s ^ (2 * n)))
  refine hbound.trans_eq ?_
  simp only [s, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring

end LatinSquare

end

-- Source: .oma/MediumFourier.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace MediumFourier

lemma scalarOrth {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n, ZMod.stdAddChar (d*x)) = if d=0 then (n:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · simpa only [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

noncomputable def wave {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  ∑ j, u j * ZMod.stdAddChar (j*x)

lemma energy {n : ℕ} [NeZero n] (u : ZMod n → ℂ) :
    ∑ x, ‖wave u x‖^2 = (n:ℝ)*∑ j, ‖u j‖^2 := by
  have h (x : ZMod n) : wave u x * conj (wave u x) =
      ∑ p : ZMod n × ZMod n, (u p.1 * conj (u p.2)) * ZMod.stdAddChar ((p.1-p.2)*x) := by
    rw [wave, map_sum, sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul (starRingEnd ℂ)]
    ring
  have hh : (∑ x, wave u x * conj (wave u x)) = (n:ℂ)*∑ j, u j * conj (u j) := by
    simp_rw [h]
    rw [sum_comm]
    simp_rw [← mul_sum, scalarOrth, sub_eq_zero]
    rw [Fintype.sum_prod_type, mul_sum]
    simp [mul_comm]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hh
  exact_mod_cast hh

lemma productWave {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (hu : ∑ j, ‖u j‖^2 = 1) :
    ‖∏ x, wave u x‖ ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := Real.geom_mean_le_arith_mean (univ : Finset (ZMod n)) (fun _ => (1:ℝ))
    (fun x => ‖wave u x‖^2) (by simp) (by simpa [ZMod.card] using hn) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, one_mul,
    energy, hu, div_self hn.ne'] at h
  have hg : (∏ x, ‖wave u x‖^2) ≤ 1 := by
    by_contra! hgt
    exact (not_lt_of_ge h) (Real.one_lt_rpow hgt (inv_pos.mpr hn))
  rw [norm_prod]
  rw [Finset.prod_pow] at hg
  nlinarith [sq_nonneg (∏ x, ‖wave u x‖ - 1)]

abbrev Word (n : ℕ) := ZMod n → ZMod n
abbrev Torus (n : ℕ) := ZMod n → ZMod (n+1)

def count {n : ℕ} [NeZero n] (s : Word n) (j : ZMod n) := (univ.filter (fun i => s i = j)).card

noncomputable def mono {n : ℕ} [NeZero n] (s : Word n) (t : Torus n) : ℂ :=
  ∏ j, ZMod.stdAddChar ((count s j : ZMod (n+1))*t j)

lemma groupFactors {n : ℕ} [NeZero n] (s : Word n) (f : ZMod n → ℂ) :
    (∏ x, f (s x)) = ∏ j, f j ^ count s j := by
  simpa [count] using (Finset.prod_fiberwise' univ s f).symm

lemma torusOrth {n : ℕ} [NeZero n] (s r : Word n) :
    ∑ t : Torus n, mono s t * conj (mono r t) =
      if count s = count r then (Fintype.card (Torus n):ℂ) else 0 := by
  classical
  have pair (t : Torus n) : mono s t * conj (mono r t) =
      ∏ j, ZMod.stdAddChar (((count s j : ZMod (n+1)) - (count r j : ZMod (n+1)))*t j) := by
    unfold mono
    rw [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp_rw [pair]
  rw [← Fintype.prod_sum (fun j x => ZMod.stdAddChar (((count s j : ZMod (n+1)) - (count r j : ZMod (n+1)))*x))]
  simp_rw [scalarOrth, sub_eq_zero]
  have bound (v : Word n) (j : ZMod n) : count v j < n+1 := by
    have h := Finset.card_filter_le (s := univ) (fun i => v i = j)
    simpa [count, ZMod.card, Nat.lt_succ_iff] using h
  have inj (j : ZMod n) : ((count s j : ZMod (n+1)) = count r j) ↔ count s j = count r j := by
    constructor
    · intro h
      simpa only [ZMod.val_natCast_of_lt (bound s j), ZMod.val_natCast_of_lt (bound r j)] using congrArg ZMod.val h
    · exact fun h => congrArg _ h
  simp_rw [inj]
  split_ifs with h
  · simp [h, Torus, ZMod.card]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

noncomputable def atom {n : ℕ} [NeZero n] (s : Word n) : ℂ := ∏ x, ZMod.stdAddChar (s x*x)

/-- Finite torus coefficient extraction; the radii may be chosen after the occupancy is fixed. -/
theorem occupancyCoefficient {n : ℕ} [NeZero n] (r : Word n) (w : ZMod n → ℂ)
    (hw : ∑ j, ‖w j‖^2 = 1) :
    ‖(∏ j, w j ^ count r j) * (∑ s : Word n with count s = count r, atom s)‖ ≤ 1 := by
  classical
  let u (t : Torus n) (j : ZMod n) := w j * ZMod.stdAddChar (t j)
  let P (t : Torus n) := ∏ x, wave (u t) x
  let W (s : Word n) := ∏ j, w j ^ count s j
  have expansion (t : Torus n) : P t = ∑ s : Word n, (W s * atom s) * mono s t := by
    unfold P wave
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold u atom
    simp only [prod_mul_distrib]
    rw [groupFactors s w, groupFactors s (fun j => ZMod.stdAddChar (t j))]
    simp only [mono, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, W]
    ring
  let N := Fintype.card (Torus n)
  have ident : (∑ t : Torus n, P t * conj (mono r t)) =
      (N:ℂ) * (W r * ∑ s : Word n with count s = count r, atom s) := by
    simp_rw [expansion, Finset.sum_mul, mul_assoc (W _ * atom _)]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, torusOrth]
    rw [mul_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : count s = count r
    · simp only [h, if_true, W, N]; ring
    · simp [h]
  have maj (t : Torus n) : ‖P t * conj (mono r t)‖ ≤ 1 := by
    have hm : ‖mono r t‖ = 1 := by simp [mono, ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [norm_mul, Complex.norm_conj, hm, mul_one]
    apply productWave
    simpa [u, ZMod.stdAddChar_apply, Circle.norm_coe] using hw
  have H := (norm_sum_le (univ : Finset (Torus n)) (fun t => P t * conj (mono r t))).trans
    (sum_le_sum (fun t _ => maj t))
  rw [ident, norm_mul, Complex.norm_natCast] at H
  have hn : 0 < (N:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hn).mp
  simpa [N, W] using H

lemma countSum {n : ℕ} [NeZero n] (r : Word n) : ∑ j, count r j = n := by
  simpa [count, ZMod.card] using (Finset.sum_fiberwise' univ r (fun _ => (1:ℕ)))

/-- The optimized radii give the medium entropy estimate in occupancy-class normalization. -/
theorem optimized {n : ℕ} [NeZero n] (r : Word n) :
    (∏ j, (Real.sqrt ((count r j : ℝ)/n)) ^ count r j) *
      ‖∑ s : Word n with count s = count r, atom s‖ ≤ 1 := by
  let w (j : ZMod n) : ℂ := Real.sqrt ((count r j : ℝ)/n)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hw : ∑ j, ‖w j‖^2 = 1 := by
    have hsq (j : ZMod n) : ‖w j‖^2 = (count r j : ℝ)/n := by
      simpa [w, abs_of_nonneg (Real.sqrt_nonneg _)] using
        Real.sq_sqrt (show (0:ℝ) ≤ (count r j : ℝ)/n by positivity)
    simp_rw [hsq]
    rw [← Finset.sum_div, ← Nat.cast_sum, countSum, div_self hn]
  simpa [w, Complex.norm_prod, norm_pow, abs_of_nonneg (Real.sqrt_nonneg _)] using occupancyCoefficient r w hw

lemma finCast {n : ℕ} [NeZero n] (i : Fin n) : (i.val : ZMod n) = ZMod.finEquiv n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.natCast_zmod_val (n := n+1) i

/-- Convert between permutation orbits of words on `ZMod n` and the original transform. -/
theorem permutationReindex {n : ℕ} [NeZero n] (r : Fin n → ZMod n) :
    (∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))) =
      ∑ σ : Equiv.Perm (ZMod n), atom ((r ∘ (ZMod.finEquiv n).symm) ∘ σ) := by
  let e := (ZMod.finEquiv n).toEquiv
  let E := (Equiv.inv (Equiv.Perm (Fin n))).trans e.permCongr
  rw [← E.sum_comp (fun σ => atom ((r ∘ (ZMod.finEquiv n).symm) ∘ σ))]
  refine sum_congr rfl fun π _ => ?_
  unfold atom
  rw [← (π.trans e).prod_comp]
  simp [E, Equiv.Perm.inv_def, finCast, e]

/-- The medium-entropy pointwise estimate for the unnormalized cyclic permutation transform.
The product is the square root of the empirical profile probability, with `0^0 = 1`. -/
theorem permutationBound {n : ℕ} [NeZero n] (f : Fin n → ZMod n) :
    let r := f ∘ (ZMod.finEquiv n).symm
    (∏ j, (Real.sqrt ((count r j : ℝ)/n)) ^ count r j) *
      ((OrbitAverage.cls r).card *
        ‖∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (f i * ((π i).val : ZMod n))‖) ≤
      (n.factorial : ℝ) := by
  classical
  let r := f ∘ (ZMod.finEquiv n).symm
  let R := ∏ j, (Real.sqrt ((count r j : ℝ)/n)) ^ count r j
  have hcls : OrbitAverage.cls r = univ.filter (fun s : Word n => count s = count r) := by
    ext s
    unfold OrbitAverage.cls
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    rfl
  have ha := congrArg norm (OrbitAverage.average r atom)
  simp only [norm_mul, Complex.norm_natCast, ZMod.card] at ha
  change R * (_ * _) ≤ _
  rw [permutationReindex, ha, mul_left_comm R, hcls]
  calc
    _ ≤ (n.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left (optimized r) (by positivity)
    _ = _ := mul_one _

end MediumFourier

end

-- Source: .oma/EntropyStirling.lean
section

open Finset
open scoped BigOperators

namespace EntropyStirling

theorem log_factorial_lower (m : ℕ) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      let x : ℝ := (m : ℝ) + 1
      have hx : 0 < x := by dsimp [x]; positivity
      have hx' : 0 < x + 1 := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hx' hx)
      rw [Real.log_div hx'.ne' hx.ne'] at h
      have hm := mul_le_mul_of_nonneg_left h hx.le
      have he : x * ((x + 1) / x - 1) = 1 := by field_simp; ring
      rw [he] at hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast
      change (x + 1) * Real.log (x + 1) - (x + 1) ≤
        Real.log (x + 1) + Real.log ((m + 1).factorial : ℝ)
      push_cast at ih
      change x * Real.log x - x ≤ _ at ih
      nlinarith only [hm, ih]

/-- A convenient exponential bound on the inverse permutation density. -/
theorem pow_div_factorial_le_exp (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (Real.log_le_iff_le_exp (div_pos (pow_pos hn' _) hf)).mp
  rw [Real.log_div (pow_ne_zero _ hn'.ne') hf.ne', Real.log_pow]
  linarith only [log_factorial_lower n]

private theorem log_factorial_upper (m : ℕ) :
    Real.log ((m + 1).factorial : ℝ) ≤
      (m + 1 : ℝ) * Real.log (m + 1) - (m + 1) + (1 + Real.log (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let x : ℝ := (m : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
    rw [Real.log_div hx.ne' hx'.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hx'.le
    have he : (x + 1) * (x / (x + 1) - 1) = -1 := by field_simp; ring
    rw [he] at hm
    push_cast
    change Real.log ((m + 1 + 1).factorial : ℝ) ≤
      (x + 1) * Real.log (x + 1) - (x + 1) + (1 + Real.log (x + 1))
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    change Real.log (x + 1) + Real.log ((m + 1).factorial : ℝ) ≤ _
    change _ ≤ x * Real.log x - x + (1 + Real.log x) at ih
    nlinarith only [hm, ih]

private theorem log_factorial_with_error (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m - m +
      (δ * m + if m = 0 then 0 else -Real.log δ) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (mul_pos hδ hm)
    rw [Real.log_mul hδ.ne' hm.ne'] at h
    have h' := log_factorial_upper m
    push_cast at h ⊢
    linarith only [h, h']

private theorem log_radius_factor {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Real.log (Real.sqrt ((m : ℝ) / n) ^ m) =
      (m : ℝ) * (Real.log m - Real.log n) / 2 := by
  by_cases hm : m = 0
  · simp [hm]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.log_pow, Real.log_sqrt (div_nonneg hm'.le hn'.le), Real.log_div hm'.ne' hn'.ne']
  ring

/-- The inverse optimized radius is bounded by the square root of the multinomial
coefficient, up to `exp (ε*n)` if the occupied-bin density is sufficiently small. -/
theorem inverse_radius_le (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℕ, ∀ {ι : Type*} [Fintype ι] {n : ℕ}, 0 < n →
      ∀ a : ι → ℕ, (∑ j, a j = n) →
      A * (univ.filter (fun j => a j ≠ 0)).card ≤ n →
      (∏ j, Real.sqrt ((a j : ℝ) / n) ^ a j)⁻¹ ≤
        Real.sqrt ((n.factorial : ℝ) / ∏ j, ((a j).factorial : ℝ)) *
          Real.exp (ε * n) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨A, hA⟩ := exists_nat_gt (-Real.log δ / ε)
  refine ⟨A, ?_⟩
  intro ι _ n hn a ha hk
  classical
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ j, (a j : ℝ) = n := by exact_mod_cast ha
  have hkr : (A : ℝ) * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) ≤ n := by exact_mod_cast hk
  have herr : -Real.log δ * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) ≤ ε * n := by
    calc
      _ ≤ ((A : ℝ) * ε) * _ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hA).le (by positivity)
      _ = ε * ((A : ℝ) * _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkr hε.le
  have hcount : (∑ j, if a j = 0 then 0 else -Real.log δ) =
      -Real.log δ * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : a j = 0 <;> simp [hj]
  have hfact := sum_le_sum (s := (univ : Finset ι)) fun j _ =>
    log_factorial_with_error δ hδ (a j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, hcount] at hfact
  have hnrFac := log_factorial_lower n
  have hδn := mul_le_mul_of_nonneg_right hδε hnr.le
  have hfacPos (m : ℕ) : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprodPos : 0 < ∏ j, ((a j).factorial : ℝ) := prod_pos fun j _ => hfacPos _
  have hrfPos (j : ι) : 0 < Real.sqrt ((a j : ℝ) / n) ^ a j := by
    by_cases hj : a j = 0
    · simp [hj]
    · exact pow_pos (Real.sqrt_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) hnr)) _
  have hrPos : 0 < ∏ j, Real.sqrt ((a j : ℝ) / n) ^ a j := prod_pos fun j _ => hrfPos j
  have hdPos := div_pos (hfacPos n) hprodPos
  have hePos := Real.exp_pos (ε * (n : ℝ))
  apply (Real.log_le_log_iff (inv_pos.mpr hrPos) (mul_pos (Real.sqrt_pos_of_pos hdPos) hePos)).mp
  rw [Real.log_inv, Real.log_mul (Real.sqrt_pos_of_pos hdPos).ne' hePos.ne', Real.log_exp,
    Real.log_sqrt hdPos.le, Real.log_div (hfacPos n).ne' hprodPos.ne',
    Real.log_prod (fun j _ => (hrfPos j).ne'),
    Real.log_prod (fun j _ => (hfacPos (a j)).ne')]
  simp_rw [log_radius_factor hn]
  rw [← sum_div]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum]
  linarith only [hfact, hnrFac, hδn, herr]

end EntropyStirling

end

-- Source: .oma/MediumActual.lean
section

open Finset Filter OrbitAverage LatinSquare
open scoped BigOperators Topology Classical

namespace MediumActual

noncomputable section

private abbrev Frequency (n : ℕ) := Fin n → ZMod n

private def coeff {n : ℕ} [NeZero n] (r : Frequency n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))

private def orbit {n : ℕ} (r : Frequency n) : Finset (Frequency n) :=
  univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ

private theorem orbit_eq_cls {n : ℕ} [NeZero n] (r : Frequency n) : orbit r = cls r := by
  ext s
  simp [orbit, mem_cls_iff, eq_comm]

private def hist {n : ℕ} [NeZero n] (r : Frequency n) : Fin n → Fin (n + 1) :=
  fun j => ⟨occ r (ZMod.finEquiv n j), Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

private theorem hist_sum {n : ℕ} [NeZero n] (r : Frequency n) : ∑ j, (hist r j : ℕ) = n := by
  calc
    _ = ∑ j, occ r j := (ZMod.finEquiv n).toEquiv.sum_comp (occ r)
    _ = n := by rw [ProfileOrbit.sum_occ, Fintype.card_fin]

private theorem mem_cls_hist {n : ℕ} [NeZero n] (r s : Frequency n) :
    s ∈ cls r ↔ hist s = hist r := by
  simp only [cls, mem_filter, mem_univ, true_and, funext_iff, Fin.ext_iff, hist]
  exact ⟨fun h i => h _, fun h j => by simpa using h ((ZMod.finEquiv n).symm j)⟩

private theorem hist_orbit {n : ℕ} [NeZero n] (r : Frequency n) :
    profileOrbit (hist r) = ((cls r).card : ℝ) := by
  unfold profileOrbit
  apply (div_eq_iff (ne_of_gt (prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)))).mpr
  have h := ProfileOrbit.factorial_eq r
  rw [Fintype.card_fin] at h
  exact_mod_cast (show (cls r).card * (∏ j, (hist r j : ℕ).factorial) = n.factorial by
    rw [show (∏ j, (hist r j : ℕ).factorial) = ∏ j, (occ r j).factorial from
      (ZMod.finEquiv n).toEquiv.prod_comp (fun j => (occ r j).factorial)]
    exact h).symm

private theorem transported_occ {n : ℕ} [NeZero n] (r : Frequency n) (j : ZMod n) :
    occ (r ∘ (ZMod.finEquiv n).symm) j = occ r j := by
  apply Finset.card_equiv (ZMod.finEquiv n).symm.toEquiv
  simp [Function.comp]

private theorem transported_card {n : ℕ} [NeZero n] (r : Frequency n) :
    (cls (r ∘ (ZMod.finEquiv n).symm)).card = (cls r).card := by
  rw [ProfileOrbit.card_cls, ProfileOrbit.card_cls]
  rw [show occ (r ∘ (ZMod.finEquiv n).symm) = occ r from funext (transported_occ r)]

private theorem transported_support {n : ℕ} [NeZero n] (r : Frequency n) :
    (univ.filter fun j => occ r j ≠ 0).card = profileSupport (hist r) := by
  unfold profileSupport
  apply Finset.card_equiv (ZMod.finEquiv n).symm.toEquiv
  intro j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, hist, Fin.val_mk]
  change (occ r j ≠ 0) ↔ occ r (ZMod.finEquiv n ((ZMod.finEquiv n).symm j)) ≠ 0
  rw [RingEquiv.apply_symm_apply]

private theorem defect_card {n : ℕ} (r : Frequency n) (j : ZMod n) :
    (univ.filter fun i => r i ≠ j).card = n - occ r j := by
  have h : occ r j + (univ.filter fun i => r i ≠ j).card = n := by
    simpa only [occ, card_univ, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => r i = j))
  omega

private theorem orbit_defect {n : ℕ} [NeZero n] (r : Frequency n)
    (hr : ¬ ∃ j : ZMod n, (univ.filter fun i => r i ≠ j).card ≤ n / 100) :
    2 ^ (n / 100) ≤ (cls r).card := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (occ r) univ_nonempty
  have hj' := ProfileOrbit.multinomial_ge (univ.erase j) (occ r) j (by simp)
    (fun i _ => hj i (mem_univ i))
  have hins : insert j (univ.erase j) = (univ : Finset (ZMod n)) := insert_erase (mem_univ j)
  rw [hins, ← ProfileOrbit.card_cls] at hj'
  have hsum := sum_erase_add (univ : Finset (ZMod n)) (occ r) (mem_univ j)
  rw [ProfileOrbit.sum_occ, Fintype.card_fin] at hsum
  have hd : n / 100 < n - occ r j := lt_of_not_ge fun h => hr ⟨j, (defect_card r j).symm ▸ h⟩
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hj'

private theorem sqrt_orbit_lower {n : ℕ} [NeZero n] (hn : 200 ≤ n) (r : Frequency n)
    (hr : ¬ ∃ j : ZMod n, (univ.filter fun i => r i ≠ j).card ≤ n / 100) :
    Real.exp ((n : ℝ) / 800) ≤ Real.sqrt ((cls r).card : ℝ) := by
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hnr : (n : ℝ) ≤ 200 * ((n / 100 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 200 * (n / 100) by omega)
  have hlog : (n : ℝ) / 400 ≤ ((n / 100 : ℕ) : ℝ) * Real.log 2 := by
    linarith only [hnr, mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (↑(n / 100 : ℕ) : ℝ) by positivity)]
  have hexp : Real.exp ((n : ℝ) / 400) ≤ ((cls r).card : ℝ) := calc
    _ ≤ Real.exp (((n / 100 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog
    _ = (2 : ℝ) ^ (n / 100) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by exact_mod_cast orbit_defect r hr
  apply (sq_le_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), pow_two, ← Real.exp_add]
  exact (show (n : ℝ) / 800 + (n : ℝ) / 800 = n / 400 by ring) ▸ hexp

private theorem small_orbit {n : ℕ} [NeZero n] (r : Frequency n)
    (h : ¬ (n ^ n)^3 ≤ n.factorial^3 * (orbit r).card) :
    profileOrbit (hist r) ≤ Real.exp (10 * (n : ℝ)) := by
  rw [hist_orbit, ← orbit_eq_cls]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht := EntropyStirling.pow_div_factorial_le_exp n
  have hc : (n.factorial : ℝ)^3 * ((orbit r).card : ℝ) < ((n : ℝ)^n)^3 := by
    exact_mod_cast lt_of_not_ge h
  calc
    _ ≤ (((n : ℝ)^n) / (n.factorial : ℝ))^3 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      simpa [mul_comm] using hc.le
    _ ≤ (Real.exp (n : ℝ))^3 := pow_le_pow_left₀ (by positivity) ht _
    _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem radiusBound {n : ℕ} [NeZero n] (r : Frequency n) (ε : ℝ)
    (hε : (∏ j, Real.sqrt ((occ r j : ℝ) / n) ^ occ r j)⁻¹ ≤
      Real.sqrt ((cls r).card : ℝ) * Real.exp (ε * n)) :
    ‖coeff r‖ / (n.factorial : ℝ) ≤ Real.exp (ε * n) / Real.sqrt ((cls r).card : ℝ) := by
  let D : ℝ := (cls r).card
  let R : ℝ := ∏ j, Real.sqrt ((occ r j : ℝ) / n) ^ occ r j
  have hD : 0 < D := by
    dsimp [D]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨r, (mem_cls_hist r r).mpr rfl⟩)
  have hR : 0 < R := by
    apply prod_pos
    intro j _
    by_cases hj : occ r j = 0
    · simp [hj]
    · exact pow_pos (Real.sqrt_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))))) _
  have h := MediumFourier.permutationBound r
  dsimp only at h
  change (∏ j, Real.sqrt ((occ (r ∘ (ZMod.finEquiv n).symm) j : ℝ) / n) ^
    occ (r ∘ (ZMod.finEquiv n).symm) j) * (_ * ‖coeff r‖) ≤ _ at h
  simp_rw [transported_occ, transported_card] at h
  change R * (D * ‖coeff r‖) ≤ _ at h
  change R⁻¹ ≤ Real.sqrt D * Real.exp (ε * n) at hε
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hs : 0 < Real.sqrt D := Real.sqrt_pos_of_pos hD
  have h' : R * (D * (‖coeff r‖ / (n.factorial : ℝ))) ≤ 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hf, one_mul]
    exact h
  apply (le_div_iff₀ hs).mpr
  apply (mul_le_mul_iff_left₀ hs).mp
  calc
    (‖coeff r‖ / (n.factorial : ℝ) * Real.sqrt D) * Real.sqrt D = D * (‖coeff r‖ / (n.factorial : ℝ)) := by
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hD.le, mul_comm]
    _ ≤ R⁻¹ := by rwa [← one_div, le_div_iff₀ hR, mul_comm]
    _ ≤ Real.sqrt D * Real.exp (ε * n) := hε
    _ = _ := mul_comm _ _

private def medium {n : ℕ} [NeZero n] : Finset (Frequency n) :=
  univ.filter fun r =>
    (¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n) ∧
    (∑ i, r i) = 0 ∧ ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧
    ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100

private def mass (n : ℕ) [NeZero n] : ℝ :=
  (∑ r ∈ medium (n := n), ‖coeff r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)

private theorem sum_by_hist {n : ℕ} [NeZero n] (s : Finset (Frequency n)) (w : Frequency n → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ r ∈ s, hist r ∈ smallFrequencyProfiles n)
    (hw : ∀ r ∈ s, w r * ((cls r).card : ℝ) ≤ C) :
    ∑ r ∈ s, w r ≤ ((smallFrequencyProfiles n).card : ℝ) * C := by
  rw [← sum_fiberwise_of_maps_to hm w, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p _ => ?_
  let fiber := s.filter fun r => hist r = p
  change ∑ r ∈ fiber, w r ≤ C
  by_cases he : fiber.Nonempty
  · obtain ⟨r, hr⟩ := he
    have hp : hist r = p := (mem_filter.mp hr).2
    have hsub : fiber ⊆ cls r := fun t ht => (mem_cls_hist _ _).mpr ((mem_filter.mp ht).2.trans hp.symm)
    have hD : (0 : ℝ) < (cls r).card := Nat.cast_pos.mpr (card_pos.mpr ⟨r, hsub hr⟩)
    have hcard : (fiber.card : ℝ) ≤ (cls r).card := by exact_mod_cast card_le_card hsub
    calc
      _ ≤ ∑ _t ∈ fiber, C / ((cls r).card : ℝ) := by
        refine sum_le_sum fun t ht => (le_div_iff₀ hD).mpr ?_
        have h := hw t (mem_filter.mp ht).1
        have hd : ((cls t).card : ℝ) = (cls r).card := by
          rw [← hist_orbit, ← hist_orbit, (mem_cls_hist _ _).mp (hsub ht)]
        rwa [hd] at h
      _ = (fiber.card : ℝ) * (C / ((cls r).card : ℝ)) := by simp
      _ ≤ ((cls r).card : ℝ) * (C / ((cls r).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hC hD.le)
      _ = C := by field_simp
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    exact hC

private theorem decay_atTop :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], mass n ≤ Real.exp (-(1/4000 : ℝ) * n) := by
  let ε : ℝ := 1/4000
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨A, hA⟩ := EntropyStirling.inverse_radius_le ε hε
  filter_upwards [eventually_ge_atTop (200 : ℕ), eventually_support_mul_le A,
      eventually_card_smallFrequencyProfiles_le ε hε] with n hn hs hc
  intro inst
  let X (r : Frequency n) := ‖coeff r‖ / (n.factorial : ℝ)
  have hsmall (r) (hr : r ∈ medium (n := n)) : profileOrbit (hist r) ≤ Real.exp (10 * (n : ℝ)) :=
    small_orbit r (mem_filter.mp hr).2.2.2.1
  have hpoint (r) (hr : r ∈ medium (n := n)) : X r ^ 3 * ((cls r).card : ℝ) ≤ Real.exp (-2*ε*n) := by
    let D : ℝ := (cls r).card
    let S := Real.sqrt D
    have hS : 0 < S := (Real.exp_pos _).trans_le (sqrt_orbit_lower hn r (mem_filter.mp hr).2.2.2.2)
    have hSD : S^2 = D := Real.sq_sqrt (by dsimp [D]; positivity)
    have hk := hs ⟨hist r, hist_sum r⟩ (hsmall r hr)
    change A * profileSupport (hist r) ≤ n at hk
    rw [← transported_support] at hk
    have high := hA (Nat.pos_of_ne_zero (NeZero.ne n)) (occ r)
      (by simpa using ProfileOrbit.sum_occ r) hk
    have hden : (n.factorial : ℝ) / (∏ j, ((occ r j).factorial : ℝ)) = D := by
      change _ = ((cls r).card : ℝ)
      rw [← hist_orbit]
      unfold profileOrbit
      rw [show (∏ j, ((hist r j : ℕ).factorial : ℝ)) = ∏ j, ((occ r j).factorial : ℝ) from
        (ZMod.finEquiv n).toEquiv.prod_comp (fun j => ((occ r j).factorial : ℝ))]
    rw [hden] at high
    have hp := radiusBound r ε high
    have hx : 0 ≤ X r := by dsimp [X]; positivity
    calc
      _ ≤ (Real.exp (ε * n) / S)^3 * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hp _) (by positivity)
      _ = Real.exp (3*ε*n) / S := by
        rw [← hSD, div_pow, ← Real.exp_nat_mul]
        rw [show ((3 : ℕ) : ℝ) * (ε * n) = 3*ε*n by push_cast; ring]
        field_simp [hS.ne']
      _ ≤ Real.exp (3*ε*n) / Real.exp ((n : ℝ) / 800) := by
        apply div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
        exact sqrt_orbit_lower hn r (mem_filter.mp hr).2.2.2.2
      _ = _ := by rw [← Real.exp_sub]; congr 1; dsimp [ε]; ring
  have hsum := sum_by_hist medium (fun r => X r ^ 3) _ (Real.exp_pos _).le
    (fun r hr => mem_smallFrequencyProfiles.mpr ⟨hist_sum r, hsmall r hr⟩) hpoint
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  calc
    mass n = (∑ r ∈ medium, X r ^ 3) / (n : ℝ) := by
      simp only [mass, X, div_pow, ← sum_div, div_div, mul_comm (n : ℝ)]
    _ ≤ ∑ r ∈ medium, X r ^ 3 := div_le_self (sum_nonneg fun r _ => by positivity) hn'
    _ ≤ ((smallFrequencyProfiles n).card : ℝ) * Real.exp (-2*ε*n) := hsum
    _ ≤ Real.exp (ε*n) * Real.exp (-2*ε*n) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The balanced, medium-defect, small-orbit part of the normalized absolute cubic mass vanishes. -/
theorem main : Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => mass (2*k+1)) atTop (𝓝 0)
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have castTop : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddTop
  have hexp : Tendsto (fun k : ℕ => Real.exp (-(1/4000 : ℝ) * ((2*k+1 : ℕ):ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (castTop.const_mul_atTop_of_neg (by norm_num))
  refine squeeze_zero' (Eventually.of_forall (fun k => by unfold mass; positivity)) ?_ hexp
  filter_upwards [oddTop.eventually decay_atTop] with k hk
  exact hk

end

end MediumActual

end

-- Sparse support-counting identity: Eberhard–Manners–Mrazović, §5.
-- uses note #477253
theorem OMA.rootSolution_LatinSquare_growthRateZn : type_of% @LatinSquare.growthRateZn :=
  OMA.R_LatinSquare_growthRateZn_R1.main
    (OMA.R_LatinSquare_growthRateZn_R1_H1_R1.main OMA.latinGrowthMajorArc (OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.main LatinSquare.SparseActual.sparse_minor MediumActual.main))
    OMA.latinGrowthStirling


-- Step proof (proverF2u for @YevhenDiachenko0): the copied root gives log (z n / n!) / n → -1
-- along odd n = 2k+1, so z n ≥ n! exp(-(1+ε) n) eventually; z n counts the complete mappings.
namespace OMA.StepProof_LatinSquare_growthRateZn_R2_H2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LatinSquare.numTransversalsZn.R1.H1.R1.H2.lean (author @jacksundaynature)
theorem bridge (n : ℕ) (hn : 0 < n) : LatinSquare.z n =
    Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x ↦ x + σ x} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  unfold LatinSquare.z numTransversals
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun σ => ⟨Equiv.ofBijective σ.1 (Finite.injective_iff_bijective.1 σ.2.1),
      Finite.injective_iff_bijective.1 σ.2.2⟩
    invFun := fun σ => ⟨σ.1, σ.1.injective, σ.2.injective⟩
    left_inv := fun σ => rfl
    right_inv := fun σ => by ext; rfl }

end OMA.StepProof_LatinSquare_growthRateZn_R2_H2

open Filter in
theorem OMA.solution : OMA.R_LatinSquare_growthRateZn_R2.H2 := by
  intro ε hε
  have root := OMA.rootSolution_LatinSquare_growthRateZn
  set δ : ℝ := min ε (1/2) with hδdef
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδh : δ ≤ 1/2 := min_le_right _ _
  have ev := root.eventually (Ioo_mem_nhds (show (-1 : ℝ) - δ < -1 by linarith)
    (show (-1 : ℝ) < -1 + δ by linarith))
  filter_upwards [ev] with k hk
  obtain ⟨h1, h2⟩ := hk
  show (((2*k+1).factorial : ℕ) : ℝ) * Real.exp (-(1+ε) * (((2*k+1 : ℕ)) : ℝ)) ≤
    (Nat.card {σ : Equiv.Perm (ZMod (2*k+1)) // Function.Bijective fun x => x + σ x} : ℝ)
  rw [← OMA.StepProof_LatinSquare_growthRateZn_R2_H2.bridge (2*k+1) (by omega)]
  have castN : (((2*k+1 : ℕ)) : ℝ) = 2*(k:ℝ)+1 := by push_cast; ring
  rw [castN]
  have hN : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
  have hF : (0:ℝ) < (((2*k+1).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : (0:ℝ) ≤ ((LatinSquare.z (2*k+1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1' : ((2*k+1 : ℕ) : ℝ) = 2*(k:ℝ)+1 := castN
  set N : ℝ := 2*(k:ℝ)+1 with hNdef
  set F : ℝ := (((2*k+1).factorial : ℕ) : ℝ) with hFdef
  set Z : ℝ := ((LatinSquare.z (2*k+1) : ℕ) : ℝ) with hZdef
  set L : ℝ := Real.log (Z / F) with hLdef
  have h1n : (1:ℝ) / (2 * (k:ℝ) + 1) * Real.log (Z / F) = L / N := by
    rw [hLdef, hNdef]; ring
  have hlo : -1 - δ < L / N := by
    have := h1; push_cast at this; rw [← h1n]; convert this using 3 <;> push_cast <;> ring
  have hhi : L / N < -1 + δ := by
    have := h2; push_cast at this; rw [← h1n]; convert this using 3 <;> push_cast <;> ring
  have hL1 : (-1 - δ) * N < L := by rwa [lt_div_iff₀ hN] at hlo
  have hL2 : L < (-1 + δ) * N := by rwa [div_lt_iff₀ hN] at hhi
  have hLneg : L < 0 := by nlinarith
  have hZ : 0 < Z := by
    rcases hZ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : L = 0 := by rw [hLdef, ← h, zero_div, Real.log_zero]
      linarith
  have hexp : Real.exp (-(1+ε) * N) ≤ Z / F := by
    calc Real.exp (-(1+ε) * N) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
      _ = Z / F := Real.exp_log (div_pos hZ hF)
  rw [le_div_iff₀ hF] at hexp
  linarith [mul_comm F (Real.exp (-(1+ε) * N))]
