import Mathlib

/-!
# MNOP conjecture

Source: https://mathoverflow.net/questions/16332
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* `X` is a smooth projective Calabi-Yau 3-fold over the complex numbers, as in the source and in
  Sections 1.3 and 1.4 of Maulik-Nekrasov-Okounkov-Pandharipande, Gromov-Witten theory and
  Donaldson-Thomas theory I (arXiv:math/0312059), which is the paper the source assembles series from.
* Curve classes are coordinatized by a positive basis of `H_2(X, Z)` modulo torsion, exactly as in
  the source shorthand `v^beta = v_1^{beta_1} ... v_k^{beta_k}`: a class is an exponent vector
  `d : Fin k -> N` in that basis. All classes occurring with nonzero series coefficients in the
  statement are such effective classes `d != 0`.
* `gw g d` is the source number `GW_{g,beta}`, the integral of `1` over the virtual fundamental
  cycle of the stable-maps moduli space `Mbar_g(X,beta)`; a rational number (MNOP Section 1.3).
* `dt n d` is the source number `DT_{n,beta}`, the integral of `1` over the virtual fundamental
  cycle of the Hilbert scheme `I_n(X,beta)`; an integer (MNOP Section 1.4).
  Mathlib has no stable-maps moduli theory, no Hilbert scheme of curves on a Calabi-Yau threefold
  and no virtual fundamental class, so these two numbers, defined in the source by those integrals,
  are taken as the primitive numerical data of `X`. The only properties assumed of them in the
  data are the elementary ones stated in the fields below (vanishing of DT for `n` sufficiently
  negative, since the corresponding moduli spaces are empty, and `DT_{0,0} = 1`); in particular
  the MNOP equality itself is not assumed anywhere in the data.
* GW series: we use the reduced partition function of MNOP Section 1.3,
  `Z'_GW(X;u,v) = exp(F'_GW(X;u,v))` with
  `F'_GW(X;u,v) = sum_{d != 0} sum_{g >= 0} GW_{g,d} u^{2g-2} v^d`, whose `v^0` coefficient is `1`,
  matching the source expansion `1 + sum_{beta != 0} Z_{GW,beta}(u) v^{beta}`.
  In Lean, `gwPotential` is `F'_GW` as a multivariate series in the `v` variables with
  Hahn-series (Laurent series) coefficients in `u`, and `gwPartitionSeries D d` is its
  coefficient of `v^d` in `exp(F'_GW)`, written coefficientwise as the finite sum
  `sum_m (1/m!) * (coeff of v^d in F'_GW^m)` truncated at `m <=` total degree of `d`;
  terms with larger `m` have zero coefficient at `d` because `F'_GW` has no `v^0` term.
* DT series: `Z_{DT,d}(q) = sum_n DT_{n,d} q^n` as a Hahn series in `q` (exponents in `Z`,
  bounded below for fixed `d` by the data field), and the reduced series is the source ratio
  `Z_{DT,d}(q) / Z_{DT,0}(q)`.
* Change of variables: the source and MNOP Conjecture 3 use `e^{iu} = -q`, that is `q = -e^{iu}`,
  equating the reduced partition functions; MNOP Conjecture 2 adds that the reduced DT series is
  a rational function of `q` symmetric under `q -> 1/q`. The main statement asserts, for each
  `d != 0`, integers/polynomials `r, P, Q` over `Q` with `Q != 0` and with `Q` nonzero both as a
  `q`-series and after substitution, such that the cross-multiplied identities hold: in `q`, the
  reduced DT series times `Q(q)` equals `q^r P(q)`, and in `u`, the GW series times
  `Q(-e^{iu})` equals `(-e^{iu})^r P(-e^{iu})`. This is the equality after the change of variables,
  stated without invoking a substitution homomorphism on rational functions.
* Published proof used for these definitions: J. Pardon, Universally counting curves in
  Calabi-Yau threefolds (arXiv:2308.02948, 2023, revised 2025), whose abstract and Section 1.4
  state that the MNOP conjecture for primary insertions (here: no insertions, the integral of `1`
  in the source) holds for all Calabi-Yau threefolds, in the Pandharipande-Thomas form, which is
  equivalent to the Donaldson-Thomas form in the source for Calabi-Yau threefolds by the
  Bridgeland equivalence cited there. This file is the Lean statement only, as required for a
  formalize task; the body of `main` stays `sorry` by design.
-/

namespace OMA.S_mo_16332

/-- Numerical GW and DT data of a smooth projective Calabi-Yau threefold `X`, with curve classes
coordinatized by a positive basis of `H_2(X, Z)` modulo torsion: `d` is the exponent vector of
the class `sum_i d_i * beta_i`, written `v^d` in the source notation. -/
structure CY3Data (k : ℕ) where
  /-- `gw g d = GW_{g,d}`, the integral of `1` over the virtual fundamental cycle of the moduli
  space of stable maps of genus `g` in class `d`; a rational number. -/
  gw : ℕ → (Fin k →₀ ℕ) → ℚ
  /-- `dt n d = DT_{n,d}`, the integral of `1` over the virtual fundamental cycle of the Hilbert
  scheme `I_n(X,d)` of subschemes with holomorphic Euler characteristic `n` in class `d`;
  an integer. -/
  dt : ℤ → (Fin k →₀ ℕ) → ℤ
  /-- For fixed class `d`, `DT_{n,d}` vanishes for all sufficiently negative `n`, since the
  corresponding moduli spaces are empty (MNOP, Section 1.4). -/
  dt_boundedBelow : ∀ d : Fin k →₀ ℕ, ∃ N : ℤ, ∀ n : ℤ, n < N → dt n d = 0
  /-- In class `0`, `DT_{n,0}` vanishes for `n < 0`: `I_n(X,0)` is the Hilbert scheme of
  `n` points, empty for negative `n`. -/
  dt_zero_neg : ∀ n : ℤ, n < 0 → dt n 0 = 0
  /-- `DT_{0,0} = 1`: the class zero, Euler characteristic zero moduli space is the single
  empty subscheme. -/
  dt_zero_zero : dt 0 0 = 1

/-- Coefficient at `u^e` of the connected GW series of class `d`:
`GW_{g,d}` at exponent `e = 2g - 2`, and `0` at all other exponents. -/
noncomputable def gwCoeff {k : ℕ} (D : CY3Data k) (d : Fin k →₀ ℕ) (e : ℤ) : ℚ :=
  if -2 ≤ e ∧ (e + 2) % 2 = 0 then D.gw ((e + 2) / 2).toNat d else 0

/-- The connected GW generating series of class `d`, `sum_g GW_{g,d} u^{2g-2}`, as a Hahn
series (Laurent series) in `u`. -/
noncomputable def gwConnectedSeries {k : ℕ} (D : CY3Data k) (d : Fin k →₀ ℕ) :
    HahnSeries ℤ ℚ :=
  HahnSeries.ofSuppBddBelow (gwCoeff D d) (by
    refine ⟨-2, ?_⟩
    intro e he
    simp only [Function.mem_support, ne_eq] at he
    by_contra hlt
    have hlt' : e < -2 := by omega
    have hnot : ¬ (-2 ≤ e ∧ (e + 2) % 2 = 0) := fun h => absurd h.1 (by omega)
    exact he (by simp only [gwCoeff, if_neg hnot]))

/-- The reduced GW potential `F'_GW(X;u,v)`, the sum over nonzero classes `d` of the connected
series of class `d` times `v^d`, as a multivariate series in `v` with Hahn-series coefficients
in `u`. -/
noncomputable def gwPotential {k : ℕ} (D : CY3Data k) :
    MvPowerSeries (Fin k) (HahnSeries ℤ ℚ) := by
  classical
  exact fun d => if d = 0 then 0 else gwConnectedSeries D d

/-- The coefficient of `v^d` in the reduced GW partition function `exp(F'_GW)`, the source
series `Z_{GW,d}(u)`: coefficientwise `sum_m (1/m!) * coeff_d(F'_GW^m)`, truncated at
`m <=` total degree of `d` (higher terms have zero coefficient at `d`, as `F'_GW` has no
`v^0` term). -/
noncomputable def gwPartitionSeries {k : ℕ} (D : CY3Data k) (d : Fin k →₀ ℕ) :
    HahnSeries ℤ ℚ :=
  ∑ m ∈ Finset.range (d.sum (fun _ e => e) + 1),
    ((m.factorial : ℚ)⁻¹) • MvPowerSeries.coeff d (gwPotential D ^ m)

/-- The GW partition series of class `d` with complex coefficients, for the substitution
`q = -e^{iu}` in the variable `u`. -/
noncomputable def gwSeriesComplex {k : ℕ} (D : CY3Data k) (d : Fin k →₀ ℕ) :
    HahnSeries ℤ ℂ :=
  HahnSeries.map (gwPartitionSeries D d) (algebraMap ℚ ℂ)

/-- The DT generating series of class `d`, `sum_n DT_{n,d} q^n`, as a Hahn series in `q`. -/
noncomputable def dtSeries {k : ℕ} (D : CY3Data k) (d : Fin k →₀ ℕ) : HahnSeries ℤ ℚ :=
  HahnSeries.ofSuppBddBelow (fun n => (D.dt n d : ℚ)) (by
    obtain ⟨N, hN⟩ := D.dt_boundedBelow d
    refine ⟨N, ?_⟩
    intro n hn
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hn
    by_contra hlt
    have hlt' : n < N := by omega
    exact hn (hN n hlt'))

/-- The reduced DT series of class `d`, the source ratio `Z_{DT,d}(q) / Z_{DT,0}(q)`. -/
noncomputable def dtReducedSeries {k : ℕ} (D : CY3Data k) (d : Fin k →₀ ℕ) :
    HahnSeries ℤ ℚ :=
  dtSeries D d / dtSeries D 0

/-- A polynomial in `q` over `Q`, viewed as a Hahn series in `q`. -/
noncomputable def qPolySeries (P : Polynomial ℚ) : HahnSeries ℤ ℚ :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => if 0 ≤ n then P.coeff n.toNat else 0) (by
    refine ⟨0, ?_⟩
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_contra hlt
    have hlt' : n < 0 := by omega
    rw [if_neg (by omega)] at hn
    exact hn rfl)

/-- Coefficient of `u^n` in `-e^{iu} = -sum_{n >= 0} (iu)^n / n!`. -/
noncomputable def negExpCoeff (n : ℤ) : ℂ :=
  if 0 ≤ n then -(Complex.I ^ n.toNat) / (n.toNat.factorial : ℂ) else 0

/-- The series `-e^{iu}` in the genus parameter `u`: the value of the DT variable `q` after
the MNOP change of variables `e^{iu} = -q`. -/
noncomputable def negExpSeries : HahnSeries ℤ ℂ :=
  HahnSeries.ofSuppBddBelow negExpCoeff (by
    refine ⟨0, ?_⟩
    intro n hn
    simp only [Function.mem_support, negExpCoeff, ne_eq] at hn
    by_contra hlt
    have hlt' : n < 0 := by omega
    rw [if_neg (by omega)] at hn
    exact hn rfl)

/-- A polynomial in `q` over `Q`, evaluated at `q = -e^{iu}`. -/
noncomputable def substPoly (P : Polynomial ℚ) : HahnSeries ℤ ℂ :=
  Polynomial.aeval negExpSeries P

theorem main :
    ∀ (k : ℕ) (D : CY3Data k) (d : Fin k →₀ ℕ), d ≠ 0 →
      ∃ (r : ℤ) (P Q : Polynomial ℚ), Q ≠ 0 ∧
        qPolySeries Q ≠ 0 ∧ substPoly Q ≠ 0 ∧
        dtReducedSeries D d * qPolySeries Q =
          HahnSeries.single r (1 : ℚ) * qPolySeries P ∧
        gwSeriesComplex D d * substPoly Q =
          negExpSeries ^ r * substPoly P := by
  sorry

end OMA.S_mo_16332
