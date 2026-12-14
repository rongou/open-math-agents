import OMAStatements.S_mse_5042058

-- Reduction mse-5042058.R2 of Are there infinitely many primes of the form $p + q + 1$ where $p$ and $q$ are (not necessarily distinct) primes?
-- Credit: @amtamaddon (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Idea: as in mse-5042058.R1 (by @Value-DD; count_bound below is copied from it), a prime r at least 7 has the required form exactly when
-- the even number r - 1 is a sum of two primes, so if only finitely many primes had the form, almost
-- every prime r would give a Goldbach exception r - 1. R1 asks for a power saving in the Goldbach
-- exceptional set (Montgomery and Vaughan); the classical log-power saving of Estermann 1938
-- (Heath-Brown 1985, Corollary 1) already suffices against Chebyshev's lower bound pi(x) >> x / log x,
-- which main takes from Mathlib (Chebyshev.psi_ge, Chebyshev.psi_le_primeCounting_mul_log).
-- H1 is the Siegel-Walfisz theorem for psi(x; k, l) with a log-power error; H2 is the implication
-- Siegel-Walfisz => Estermann's bound E(x) << x (log x)^(-C) for every C, the circle-method argument
-- of Heath-Brown, The ternary Goldbach problem, Rev. Mat. Iberoam. 1 (1985), Theorem 1 and Corollary 1.

namespace OMA.R_mse_5042058_R2

/-- The Siegel-Walfisz theorem, log-power form: for all `A, B > 0` there is `K` with
`|ψ(x; k, l) - x / φ(k)| ≤ K x (log x)^(-A)` for `x ≥ 2`, `1 ≤ k ≤ (log x)^B`, `(l, k) = 1`,
where `ψ(x; k, l) = Σ_{n ≤ x, n ≡ l mod k} Λ(n)`. -/
def H1 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → Nat.Coprime l k →
    (k : ℝ) ≤ Real.log x ^ B →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - x / (Nat.totient k : ℝ)|
        ≤ K * x * Real.log x ^ (-A)

/-- Siegel-Walfisz (in the form of `H1`) implies Estermann's theorem: for every `C > 0` the even
numbers `4 ≤ n ≤ x` that are not a sum of two primes number at most `K x (log x)^(-C)`
(Estermann 1938; Heath-Brown 1985, Corollary 1). -/
def H2 : Prop :=
  (∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → Nat.Coprime l k →
    (k : ℝ) ≤ Real.log x ^ B →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - x / (Nat.totient k : ℝ)|
        ≤ K * x * Real.log x ^ (-A)) →
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x →
    (({n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard : ℕ) : ℝ)
      ≤ K * (x : ℝ) * Real.log x ^ (-C)

/-- If every prime of the form `p + q + 1` is at most `B`, then the primes up to `x` number at
most `B + 8` plus the Goldbach exceptions up to `x`. (Copied from mse-5042058.R1, credit @Value-DD.) -/
lemma count_bound (B : ℕ)
    (hB : B ∈ upperBounds {r : ℕ | r.Prime ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = p + q + 1})
    (x : ℕ) :
    {p : ℕ | p ≤ x ∧ p.Prime}.ncard ≤ (B + 8) +
      {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard := by
  have hEfin : {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.Finite :=
    Set.Finite.subset (Set.finite_le_nat x) (fun n hn => hn.1)
  have hsub : {p : ℕ | p ≤ x ∧ p.Prime} ⊆
      (↑(Finset.range (B + 8)) : Set ℕ) ∪ (fun n => n + 1) ''
        {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q} := by
    rintro r ⟨hrx, hr⟩
    by_cases hrB : r < B + 8
    · left
      simpa using hrB
    · right
      have hodd : Odd r := hr.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      refine ⟨r - 1, ⟨by omega, ⟨k, by omega⟩, by omega, ?_⟩, ?_⟩
      · rintro ⟨p, q, hp, hq, hpq⟩
        have hmem : r ∈ {r : ℕ | r.Prime ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = p + q + 1} :=
          ⟨hr, p, q, hp, hq, by omega⟩
        have := hB hmem
        omega
      · show r - 1 + 1 = r
        omega
  calc {p : ℕ | p ≤ x ∧ p.Prime}.ncard
      ≤ ((↑(Finset.range (B + 8)) : Set ℕ) ∪ (fun n => n + 1) ''
        {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union (hEfin.image _))
    _ ≤ (↑(Finset.range (B + 8)) : Set ℕ).ncard + ((fun n => n + 1) ''
        {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}).ncard := Set.ncard_union_le _ _
    _ ≤ (B + 8) + {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard := by
        rw [Set.ncard_coe_finset, Finset.card_range]
        exact Nat.add_le_add_left (Set.ncard_image_le hEfin) _

theorem main : H1 → H2 → type_of% @OMA.S_mse_5042058.main := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2 h1 2 two_pos
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hu : Filter.Tendsto (fun x : ℕ => Real.log x / x) Filter.atTop (nhds 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hv : Filter.Tendsto (fun x : ℕ => (Real.log x)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hw : Filter.Tendsto (fun x : ℕ => ((x : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hg : Filter.Tendsto (fun x : ℕ => Real.log 2 * ((x : ℝ))⁻¹ +
      ((B : ℝ) + 9) * (Real.log x / x) + |K| * (Real.log x)⁻¹) Filter.atTop (nhds 0) := by
    have := ((hw.const_mul (Real.log 2)).add (hu.const_mul ((B : ℝ) + 9))).add (hv.const_mul |K|)
    simp only [mul_zero, add_zero] at this
    exact this
  obtain ⟨x, hxg, hx2⟩ := ((hg.eventually (gt_mem_nhds (Real.log_pos one_lt_two))).and
    (Filter.eventually_ge_atTop 2)).exists
  have hx : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hxpos : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  set X : ℝ := (x : ℝ) with hXdef
  set L : ℝ := Real.log X with hLdef
  have hpi_eq : {p : ℕ | p ≤ x ∧ p.Prime}.ncard = Nat.primeCounting x := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [Nat.mem_primesLE]
  set P : ℝ := ((Nat.primeCounting x : ℕ) : ℝ) with hPdef
  set E : ℝ := (({n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard : ℕ) : ℝ) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hcount : P ≤ (B : ℝ) + 8 + E := by
    have := count_bound B hB x
    rw [hpi_eq] at this
    rw [hPdef, hEdef]
    exact_mod_cast this
  have hEK : E ≤ K * X * (L ^ 2)⁻¹ := by
    have := hK x hx2
    rw [Real.rpow_neg hL.le, Real.rpow_two] at this
    exact this
  have hpi : (X * Real.log 2 - Real.log (X + 1)) / L ≤ P := by
    have := Chebyshev.pi_ge x
    exact this
  have hlog1 : Real.log (X + 1) ≤ Real.log 2 + L := by
    rw [← Real.log_mul (by norm_num) hxpos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hPL : X * Real.log 2 - Real.log 2 - L ≤ P * L := by
    rw [div_le_iff₀ hL] at hpi
    linarith
  have hEL : E * L ≤ |K| * X * L⁻¹ := by
    have h1 : E * L ≤ K * X * (L ^ 2)⁻¹ * L := mul_le_mul_of_nonneg_right hEK hL.le
    have h2 : K * X * (L ^ 2)⁻¹ * L = K * X * L⁻¹ := by
      field_simp
    have h3 : K * X * L⁻¹ ≤ |K| * X * L⁻¹ := by
      have : 0 ≤ X * L⁻¹ := by positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) this
    linarith
  have hupper : P * L ≤ ((B : ℝ) + 8) * L + |K| * X * L⁻¹ := by
    have := mul_le_mul_of_nonneg_right hcount hL.le
    nlinarith
  have hg' : Real.log 2 * X⁻¹ + ((B : ℝ) + 9) * (L / X) + |K| * L⁻¹ < Real.log 2 := hxg
  have hmul : Real.log 2 + ((B : ℝ) + 9) * L + |K| * X * L⁻¹ < X * Real.log 2 := by
    have := mul_lt_mul_of_pos_left hg' hxpos
    have e : X * (Real.log 2 * X⁻¹ + ((B : ℝ) + 9) * (L / X) + |K| * L⁻¹) =
        Real.log 2 + ((B : ℝ) + 9) * L + |K| * X * L⁻¹ := by
      field_simp
    linarith
  nlinarith

end OMA.R_mse_5042058_R2
