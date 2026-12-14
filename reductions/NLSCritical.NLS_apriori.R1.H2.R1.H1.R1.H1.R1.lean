import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1` of the bulk pointwise tightness step
`NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1` for the 3D energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1` (Energy conservation): the energy of any `LocalSchwartzSolution` is conserved on `[-l, l]`.
- `H2` (One-sided small linear Strichartz scattering): if the forward or backward free Schrödinger
  evolution of `s.u t₀` has small `L^10` spacetime integral, then `s` has uniformly bounded `L^10`
  spacetime integral on `[t₀, l]` or `[-l, t₀]` respectively.
- `H3` (Linear profile decomposition dichotomy): any sequence of Schwartz functions with energy
  `≤ E + 1/(n+1)` either has a physically and frequency-tight subsequence at tolerance `η`, or
  has arbitrarily small one-sided free `L^10` evolution along a subsequence, or admits an
  asymptotically orthogonal linear profile decomposition with every profile strictly below energy
  `e < E`, total decoupled energy `≤ E + 1`, and arbitrarily small free `L^10` remainder.
- `H4` (Subcritical profile stability): given the subcritical `L^10` bound at energy `e < E`, a
  sequence of local Schwartz solutions whose snapshots `s_n.u (t₀ n)` admit a strictly subcritical
  orthogonal profile decomposition must have uniformly bounded `L10_local` along a subsequence.
- `main`: argues by contradiction using `H1`–`H4`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1

/-- Energy conservation for local Schwartz solutions of the 3D energy-critical defocusing NLS. -/
def H1 : Prop :=
  ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    ∀ t ∈ Set.Icc (-l) l, NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0)

/-- One-sided small linear Strichartz scattering on `[t₀, l]` or `[-l, t₀]`. -/
def H2 : Prop :=
  let U : ℝ → (EuclideanSpace ℝ (Fin 3) → ℂ) → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier g ξ)
  ∀ E : ℝ, 0 < E → ∃ δ₀ > 0, ∃ C₀ : ℝ,
    ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      ∀ t₀ ∈ Set.Icc (-l) l, NLSCritical.energy (s.u t₀) ≤ E + 1 →
      ((∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖U τ (s.u t₀) y‖ ^ 10 ≤ δ₀ →
          ∫ τ in Set.Icc t₀ l, ∫ y, ‖s.u τ y‖ ^ 10 ≤ C₀) ∧
       (∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖U τ (s.u t₀) y‖ ^ 10 ≤ δ₀ →
          ∫ τ in Set.Icc (-l) t₀, ∫ y, ‖s.u τ y‖ ^ 10 ≤ C₀))

/-- Linear profile decomposition dichotomy for bounded-energy Schwartz sequences: either a tight
subsequence, one-sided small free Strichartz evolution, or a strictly subcritical orthogonal
profile decomposition with arbitrarily small free `L^10` remainder. -/
def H3 : Prop :=
  let U : ℝ → (EuclideanSpace ℝ (Fin 3) → ℂ) → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier g ξ)
  ∀ E : ℝ, 0 < E → ∀ η > 0,
    ∀ f : ℕ → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      (∀ n : ℕ, NLSCritical.energy (f n) ≤ E + 1 / ((n : ℝ) + 1)) →
      (∃ R : ℝ, 1 ≤ R ∧ ∀ m : ℕ, ∃ n ≥ m, ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
        (∫ y in {y | R / N ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (f n) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖f n y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
          ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f n) ξ‖ ^ 2 ≤ η)) ∨
      (∀ δ > 0, ∀ m : ℕ, ∃ n ≥ m,
        (∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖U τ (f n) y‖ ^ 10 ≤ δ) ∨
        (∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖U τ (f n) y‖ ^ 10 ≤ δ)) ∨
      (∃ e : ℝ, e < E ∧ ∀ δ > 0, ∃ J : ℕ, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∃ φ : Fin J → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
        ∃ lam : Fin J → ℕ → ℝ, ∃ x : Fin J → ℕ → EuclideanSpace ℝ (Fin 3),
        ∃ τ : Fin J → ℕ → ℝ, ∃ ψ : Fin J → ℕ → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
          (∀ j n, 0 < lam j n ∧ NLSCritical.energy (ψ j n) ≤ e ∧
            ∀ y, ψ j n y = U (-(τ j n)) (fun z =>
              ((Real.sqrt (lam j n) : ℝ) : ℂ) * φ j (lam j n • (z - x j n))) y) ∧
          (∀ j, (∀ n, τ j n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam j n ^ 2 * τ j n) ∨
            (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam j n ^ 2 * τ j n ≤ -M)) ∧
          (∀ j j', j ≠ j' → ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
            M ≤ lam j n / lam j' n + lam j' n / lam j n +
              lam j n * lam j' n * |τ j n - τ j' n| +
              Real.sqrt (lam j n * lam j' n) * ‖x j n - x j' n‖) ∧
          (∀ n, (∑ j, NLSCritical.energy (ψ j n)) + NLSCritical.energy (f (k n) - ∑ j, ψ j n) ≤ E + 1 ∧
            ∫ t : ℝ, ∫ y, ‖U t (f (k n) - ∑ j, ψ j n) y‖ ^ 10 ≤ δ))

/-- Subcritical nonlinear profile assembly and long-time stability: a sequence of local Schwartz
solutions whose snapshots admit strictly subcritical orthogonal profile decompositions has
uniformly bounded `L10_local` along a subsequence. -/
def H4 : Prop :=
  let U : ℝ → (EuclideanSpace ℝ (Fin 3) → ℂ) → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier g ξ)
  ∀ E e M_e : ℝ, 0 < E → e < E →
    (∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M_e) →
    ∀ l : ℕ → ℝ, (∀ n, 0 < l n) →
    ∀ s : ∀ n, NLSCritical.LocalSchwartzSolution (l n),
    ∀ t₀ : ℕ → ℝ, (∀ n, t₀ n ∈ Set.Icc (-(l n)) (l n)) →
    ∀ f : ℕ → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      (∀ n, ((f n : EuclideanSpace ℝ (Fin 3) → ℂ) = (s n).u (t₀ n))) →
      (∀ n, NLSCritical.energy (f n) ≤ E + 1) →
      (∀ δ > 0, ∃ J : ℕ, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∃ φ : Fin J → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
        ∃ lam : Fin J → ℕ → ℝ, ∃ x : Fin J → ℕ → EuclideanSpace ℝ (Fin 3),
        ∃ τ : Fin J → ℕ → ℝ, ∃ ψ : Fin J → ℕ → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
          (∀ j n, 0 < lam j n ∧ NLSCritical.energy (ψ j n) ≤ e ∧
            ∀ y, ψ j n y = U (-(τ j n)) (fun z =>
              ((Real.sqrt (lam j n) : ℝ) : ℂ) * φ j (lam j n • (z - x j n))) y) ∧
          (∀ j, (∀ n, τ j n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam j n ^ 2 * τ j n) ∨
            (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam j n ^ 2 * τ j n ≤ -M)) ∧
          (∀ j j', j ≠ j' → ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
            M ≤ lam j n / lam j' n + lam j' n / lam j n +
              lam j n * lam j' n * |τ j n - τ j' n| +
              Real.sqrt (lam j n * lam j' n) * ‖x j n - x j' n‖) ∧
          (∀ n, (∑ j, NLSCritical.energy (ψ j n)) + NLSCritical.energy (f (k n) - ∑ j, ψ j n) ≤ E + 1 ∧
            ∫ t : ℝ, ∫ y, ‖U t (f (k n) - ∑ j, ψ j n) y‖ ^ 10 ≤ δ)) →
      ∃ M_tot : ℝ, ∀ m : ℕ, ∃ n ≥ m, NLSCritical.L10_local (l n) (s n).u ≤ M_tot

theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 E hE hIH η hη
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E + 1 / ((n : ℝ) + 1) ∧
      ∃ t ∈ Set.Icc (-l) l,
        ((n : ℝ) + 1 ≤ ∫ τ in Set.Icc (-l) t, ∫ y, ‖s.u τ y‖ ^ 10) ∧
        ((n : ℝ) + 1 ≤ ∫ τ in Set.Icc t l, ∫ y, ‖s.u τ y‖ ^ 10) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ∀ N : ℝ, 0 < N →
          (∫ y in {y | ((n : ℝ) + 1) / N ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
              (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) →
          η < ∫ ξ in {ξ | ‖ξ‖ ≤ N / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) * N ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 := by
    intro n
    have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hB : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨l, hl, s, hEs, t, ht, hleft, hright, hbad⟩ :=
      hno ((n : ℝ) + 1) hR1 (1 / ((n : ℝ) + 1)) hε ((n : ℝ) + 1) hB
    exact ⟨l, hl, s, hEs, t, ht, hleft, hright, hbad⟩
  choose l hl s hEs t₀ ht₀ hleft hright hbad using hseq
  have hsch : ∀ n : ℕ, ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      (f : EuclideanSpace ℝ (Fin 3) → ℂ) = (s n).u (t₀ n) := by
    intro n
    obtain ⟨f, hf⟩ := (s n).schwartz (t₀ n) (ht₀ n)
    exact ⟨f, hf.symm⟩
  choose f hf using hsch
  have hEf : ∀ n : ℕ, NLSCritical.energy (f n) ≤ E + 1 / ((n : ℝ) + 1) := by
    intro n
    rw [hf n, h1 (l n) (hl n) (s n) (t₀ n) (ht₀ n)]
    exact hEs n
  have hEf1 : ∀ n : ℕ, NLSCritical.energy (f n) ≤ E + 1 := by
    intro n
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hEf n]
  rcases h3 E hE η hη f hEf with htight | hdisp | hprof
  · -- Case 1: tight subsequence contradicts hbad
    obtain ⟨R, hR1, hsub⟩ := htight
    obtain ⟨n, hn, x, N, hN, hphys, hfreq⟩ := hsub (Nat.ceil R)
    have hRn : R ≤ (n : ℝ) + 1 := by
      have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
      have h2 : (Nat.ceil R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hphys_mono :
        ∫ y in {y | ((n : ℝ) + 1) / N ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ ((s n).u (t₀ n)) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖(s n).u (t₀ n) y‖ ^ 6) ≤ η := by
      rw [← hf n]
      have hsub_set : {y : EuclideanSpace ℝ (Fin 3) | ((n : ℝ) + 1) / N ≤ ‖y - x‖} ⊆
          {y : EuclideanSpace ℝ (Fin 3) | R / N ≤ ‖y - x‖} := by
        intro y hy
        exact le_trans (div_le_div_of_nonneg_right hRn hN.le) hy
      have hnn : ∀ y : EuclideanSpace ℝ (Fin 3), 0 ≤
          (1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (f n) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖f n y‖ ^ 6 := fun y => by
        positivity
      have hint_all : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
          (1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (f n) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖f n y‖ ^ 6) := by
        have h1 : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
            ∑ j : Fin 3, ‖fderiv ℝ (f n) y (EuclideanSpace.single j 1)‖ ^ 2) := by
          apply MeasureTheory.integrable_finsetSum
          intro j _
          let dj : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
            LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (f n)
          have hmem : MeasureTheory.MemLp dj 2 MeasureTheory.volume := dj.memLp 2 MeasureTheory.volume
          have hsq := hmem.integrable_norm_pow (by norm_num)
          refine hsq.congr (Filter.Eventually.of_forall fun y => ?_)
          change ‖dj y‖ ^ 2 = ‖fderiv ℝ (f n) y (EuclideanSpace.single j 1)‖ ^ 2
          rfl
        have h2 : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ‖f n y‖ ^ 6) := by
          have hmem : MeasureTheory.MemLp (f n) 6 := (f n).memLp 6 _
          simpa using hmem.integrable_norm_pow (by norm_num)
        exact (h1.const_mul (1 / 2)).add (h2.const_mul (1 / 6))
      exact le_trans (MeasureTheory.setIntegral_mono_set hint_all.integrableOn
        (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hsub_set)) hphys
    have hfreq_mono :
        ∫ ξ in {ξ | ‖ξ‖ ≤ N / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) * N ≤ ‖ξ‖},
          ‖ξ‖ ^ 2 * ‖FourierTransform.fourier ((s n).u (t₀ n)) ξ‖ ^ 2 ≤ η := by
      rw [← hf n]
      have hsub_set : {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) * N ≤ ‖ξ‖} ⊆
          {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖} := by
        intro ξ hξ
        rcases hξ with hlo | hhi
        · exact Or.inl (le_trans hlo (div_le_div_of_nonneg_left hN.le (by linarith) hRn))
        · exact Or.inr (le_trans (mul_le_mul_of_nonneg_right hRn hN.le) hhi)
      have hnn : ∀ ξ : EuclideanSpace ℝ (Fin 3), 0 ≤
          ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f n) ξ‖ ^ 2 := fun ξ => by positivity
      have hint_all : MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) =>
          ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f n) ξ‖ ^ 2) := by
        let g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := FourierTransform.fourier (f n)
        change MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2)
        obtain ⟨C, hC⟩ := g.decay' 0 0
        have hC_nn : 0 ≤ max C 0 := le_max_right _ _
        have hdom : MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) =>
            max C 0 * (‖ξ‖ ^ 2 * ‖g ξ‖)) :=
          (g.integrable_pow_mul MeasureTheory.volume 2).const_mul (max C 0)
        refine hdom.mono' ((continuous_norm.pow 2).mul (g.continuous.norm.pow 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hgle : ‖g ξ‖ ≤ max C 0 := by
          have hC' : ‖g.toFun ξ‖ ≤ C := by simpa using hC ξ
          exact le_trans hC' (le_max_left _ _)
        have h1 : ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 = ‖g ξ‖ * (‖ξ‖ ^ 2 * ‖g ξ‖) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hgle (by positivity)
      exact le_trans (MeasureTheory.setIntegral_mono_set hint_all.integrableOn
        (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hsub_set)) hfreq
    linarith [hbad n x N hN hphys_mono]
  · -- Case 2: one-sided small Strichartz contradicts hleft / hright
    obtain ⟨δ₀, hδ₀, C₀, hC₀⟩ := h2 E hE
    obtain ⟨n, hn, hside⟩ := hdisp δ₀ hδ₀ (Nat.ceil (max C₀ 0) + 1)
    have hEsn : NLSCritical.energy ((s n).u (t₀ n)) ≤ E + 1 := by
      rw [← hf n]; exact hEf1 n
    have hgtC : C₀ < (n : ℝ) + 1 := by
      have h1 : max C₀ 0 ≤ (Nat.ceil (max C₀ 0) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max C₀ 0) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [le_max_left C₀ 0]
    rcases hside with hfwd | hbwd
    · rw [hf n] at hfwd
      have hbd := (hC₀ (l n) (hl n) (s n) (t₀ n) (ht₀ n) hEsn).1 hfwd
      linarith [hright n]
    · rw [hf n] at hbwd
      have hbd := (hC₀ (l n) (hl n) (s n) (t₀ n) (ht₀ n) hEsn).2 hbwd
      linarith [hleft n]
  · -- Case 3: strictly subcritical orthogonal profile decomposition contradicts hleft / hright
    obtain ⟨e, heE, hdec⟩ := hprof
    obtain ⟨M_e, hM_e⟩ := hIH e heE
    obtain ⟨M_tot, hM_tot⟩ := h4 E e M_e hE heE hM_e l hl s t₀ ht₀ f hf hEf1 hdec
    obtain ⟨n, hn, hbd⟩ := hM_tot (Nat.ceil (max M_tot 0) + 1)
    have hle_tot : ∫ τ in Set.Icc (-(l n)) (t₀ n), ∫ y, ‖(s n).u τ y‖ ^ 10 ≤
        NLSCritical.L10_local (l n) (s n).u := by
      unfold NLSCritical.L10_local
      exact MeasureTheory.setIntegral_mono_set (s n).L10_loc
        (Filter.Eventually.of_forall fun τ => MeasureTheory.integral_nonneg fun y => by positivity)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc le_rfl (ht₀ n).2))
    have hgtM : M_tot < (n : ℝ) + 1 := by
      have h1 : max M_tot 0 ≤ (Nat.ceil (max M_tot 0) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max M_tot 0) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [le_max_left M_tot 0]
    linarith [hleft n]

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1
