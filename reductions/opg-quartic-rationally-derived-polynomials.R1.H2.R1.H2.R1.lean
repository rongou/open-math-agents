import OMAReductions.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1

/-!
# Sphere–ellipse Diophantine and 2-adic reduction for negative-constant-term rationally derived quartics

This reduction eliminates polynomials, iterated derivatives, and splitting conditions from
`OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1.H2` (normalized depressed quartics
`p(X) = X ^ 4 - 6 * X ^ 2 + b * X + c` with `b ≠ 0`, `c < 0`, four distinct rational roots,
and `RationallyDerived p`):

1. From the four distinct rational roots `r₁, r₂, r₃, r₄` of `p`, the three half-sums
   `|(r₁ + r₂) / 2|, |(r₁ + r₃) / 2|, |(r₁ + r₄) / 2|` sort to `0 < A₁ < A₂ < A₃` on the
   rational sphere `A₁² + A₂² + A₃² = 3`.
2. From `p'(X) = 4 (X³ - 3 X + b / 4)` splitting over `ℚ`, its rational roots `s₁, s₂, -(s₁ + s₂)`
   lie on the ellipse `s₁² + s₁ s₂ + s₂² = 3` with `2 A₁ A₂ A₃ = |s₁ s₂ (s₁ + s₂)| > 0`.
3. By the symmetric Heron factorization `c = -(A₁ + A₂ + A₃)(A₁ + A₂ - A₃)(A₁ - A₂ + A₃)(-A₁ + A₂ + A₃)`,
   the negativity condition `c < 0` is equivalent to the strict triangle inequality `A₃ < A₁ + A₂`.
4. Clearing denominators to primitive natural integers `x₁² + x₂² + x₃² = 3 d²` and
   `y₁² + y₁ y₂ + y₂² = 3 e²`, mod-4 sum-of-squares parity proves 2-adic rigidity:
   `d, x₁, x₂, x₃, e` are all odd, and the small denominators `d ∈ {1, 3, 5, 7, 9, 11}` are unconditionally
   discharged (`13 ≤ d`).
5. Splitting the remaining primitive coupled sphere–ellipse Diophantine system on whether `3 ∣ d`
   yields `H1` (`3 ∣ d`) and `H2` (`¬ 3 ∣ d`).
-/

namespace OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H2_R1

open OMA.S_opg_quartic_rationally_derived_polynomials Polynomial

/-- Coupled primitive odd-integer sphere–ellipse Diophantine witness for the negative constant
term regime (`x₁ + x₂ < x₃`). -/
private def NegSphereEllipseWitness (d : ℕ) : Prop :=
  13 ≤ d ∧ Odd d ∧
  ∃ (x₁ x₂ x₃ : ℕ),
    0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₁ + x₂ ∧
    Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧
    x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2 ∧
    Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) = 1 ∧
    ∃ (e : ℕ) (y₁ y₂ : ℤ),
      0 < e ∧ Odd e ∧
      y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 = 3 * (e : ℤ) ^ 2 ∧
      y₁ * y₂ * (y₁ + y₂) ≠ 0 ∧
      2 * (x₁ : ℤ) * x₂ * x₃ * (e : ℤ) ^ 3 = |y₁ * y₂ * (y₁ + y₂)| * (d : ℤ) ^ 3

/-- Extract four pairwise distinct rational roots and Vieta equations from a monic quartic
with four distinct roots. -/
private lemma quartic_four_roots {p : ℚ[X]} (hm : p.Monic) (hdeg : p.natDegree = 4)
    (h3 : p.coeff 3 = 0) (h2 : p.coeff 2 = -6) (hcard : p.roots.toFinset.card = 4) :
    ∃ r₁ r₂ r₃ r₄ : ℚ,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      r₁ + r₂ + r₃ + r₄ = 0 ∧
      r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄ = -6 ∧
      -(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) = p.coeff 1 ∧
      r₁ * r₂ * r₃ * r₄ = p.coeff 0 := by
  have hle : p.roots.card ≤ 4 := by
    have := Polynomial.card_roots' p
    omega
  have hge : 4 ≤ p.roots.card := by
    rw [← hcard]
    exact Multiset.toFinset_card_le p.roots
  have hrcard : p.roots.card = 4 := by omega
  have hnodup : p.roots.Nodup :=
    Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le (Multiset.dedup_le p.roots)
      (by simp [← Multiset.card_toFinset, hcard, hrcard]))
  have hfin : ∃ a b c d : ℚ,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      p.roots.toFinset = {a, b, c, d} := by
    have h4 : p.roots.toFinset.card = 4 := hcard
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < p.roots.toFinset.card)
    have h3c : (p.roots.toFinset.erase a).card = 3 := by
      rw [Finset.card_erase_of_mem ha, h4]
    obtain ⟨b, c, d, hbc, hbd, hcd, her⟩ := Finset.card_eq_three.mp h3c
    have hab : a ≠ b := fun h => by
      subst h; have : a ∈ p.roots.toFinset.erase a := by rw [her]; simp
      exact Finset.notMem_erase a _ this
    have hac : a ≠ c := fun h => by
      subst h; have : a ∈ p.roots.toFinset.erase a := by rw [her]; simp
      exact Finset.notMem_erase a _ this
    have had : a ≠ d := fun h => by
      subst h; have : a ∈ p.roots.toFinset.erase a := by rw [her]; simp
      exact Finset.notMem_erase a _ this
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
    rw [← Finset.insert_erase ha, her]
  obtain ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34, hfs⟩ := hfin
  have hms : p.roots = {r₁, r₂, r₃, r₄} := by
    have h1 : p.roots.toFinset.val = p.roots := by
      simp [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    rw [← h1, hfs]
    simp [h12, h13, h14, h23, h24, h34]
  have hfac : p = (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by omega)
    rw [hms] at hprod
    simpa [mul_assoc] using hprod.symm
  have hexp : p = X ^ 4 + C (-(r₁ + r₂ + r₃ + r₄)) * X ^ 3 +
      C (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) * X ^ 2 +
      C (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄)) * X +
      C (r₁ * r₂ * r₃ * r₄) := by
    rw [hfac]
    simp only [map_add, map_neg, map_mul]
    ring
  have hc3 : p.coeff 3 = -(r₁ + r₂ + r₃ + r₄) := by
    conv_lhs => rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc2 : p.coeff 2 = r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄ := by
    conv_lhs => rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc1 : p.coeff 1 = -(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) := by
    conv_lhs => rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc0 : p.coeff 0 = r₁ * r₂ * r₃ * r₄ := by
    conv_lhs => rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  exact ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34,
    by linarith, by linarith, hc1.symm, hc0.symm⟩

/-- Extract rational critical points `s₁, s₂` on `s₁² + s₁ s₂ + s₂² = 3` from the splitting
of `p'`. -/
private lemma deriv_cubic_roots {p : ℚ[X]} (hm : p.Monic) (hdeg : p.natDegree = 4)
    (h3 : p.coeff 3 = 0) (h2 : p.coeff 2 = -6) (hrd : RationallyDerived p) :
    ∃ s₁ s₂ : ℚ, s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 = 3 ∧ 4 * s₁ * s₂ * (s₁ + s₂) = p.coeff 1 := by
  have hp_eq : p = X ^ 4 + C (-6 : ℚ) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | _ | _ | n
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow, h2]
    · simp [coeff_X_pow, h3]
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      have h4 : p.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hm.leadingCoeff]
      norm_num [h4]
    · have hp0 : p.coeff (n + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0]; simp [coeff_X_pow]
  let q : ℚ[X] := X ^ 3 + C (-3 : ℚ) * X + C (p.coeff 1 / 4)
  have hder : derivative p = C (4 : ℚ) * q := by
    rw [hp_eq]
    ext n
    simp only [q, derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases n with _ | _ | _ | _ | n <;> simp <;> ring
  have hq_deg : q.natDegree = 3 := by dsimp only [q]; compute_degree!
  have hq_mon : q.Monic := by
    rw [Monic, leadingCoeff, hq_deg]
    simp [q, coeff_X_pow]
  have hder_ne : derivative p ≠ 0 := by
    rw [hder]
    intro h0
    have h4ne : (C (4 : ℚ) : ℚ[X]) ≠ 0 := by simp
    have hq0 : q = 0 := (mul_eq_zero.mp h0).resolve_left h4ne
    rw [hq0, natDegree_zero] at hq_deg
    omega
  have hsp_der : (derivative p).Splits := by
    have h1 := hrd 1
    simpa [Function.iterate_one] using h1 hder_ne
  have hsp_q : q.Splits := by
    rw [hder] at hsp_der hder_ne
    exact Splits.of_dvd hsp_der hder_ne ⟨C 4, by ring⟩
  have hrcard : q.roots.card = 3 := by
    rw [← hq_deg]
    exact Polynomial.Splits.natDegree_eq_card_roots hsp_q |>.symm
  obtain ⟨s₁, s₂, s₃, hms⟩ : ∃ s₁ s₂ s₃ : ℚ, q.roots = {s₁, s₂, s₃} := by
    rcases Multiset.card_eq_three.mp hrcard with ⟨s₁, s₂, s₃, h⟩
    exact ⟨s₁, s₂, s₃, h⟩
  have hfac : q = (X - C s₁) * (X - C s₂) * (X - C s₃) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_mon (by omega)
    rw [hms] at hprod
    simpa [mul_assoc] using hprod.symm
  have hexp : q = X ^ 3 + C (-(s₁ + s₂ + s₃)) * X ^ 2 +
      C (s₁ * s₂ + s₁ * s₃ + s₂ * s₃) * X + C (-(s₁ * s₂ * s₃)) := by
    rw [hfac]
    simp only [map_add, map_neg, map_mul]
    ring
  have hc2 : q.coeff 2 = -(s₁ + s₂ + s₃) := by
    conv_lhs => rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc1 : q.coeff 1 = s₁ * s₂ + s₁ * s₃ + s₂ * s₃ := by
    conv_lhs => rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc0 : q.coeff 0 = -(s₁ * s₂ * s₃) := by
    conv_lhs => rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hq2 : q.coeff 2 = 0 := by simp [q, coeff_X_pow]
  have hq1 : q.coeff 1 = -3 := by simp [q, coeff_X_pow]
  have hq0 : q.coeff 0 = p.coeff 1 / 4 := by simp [q, coeff_X_pow]
  have hs3 : s₃ = -(s₁ + s₂) := by linarith
  refine ⟨s₁, s₂, ?_, ?_⟩
  · have : s₁ * s₂ + s₁ * (-(s₁ + s₂)) + s₂ * (-(s₁ + s₂)) = -3 := by rw [← hs3]; linarith
    linarith
  · have : -(s₁ * s₂ * (-(s₁ + s₂))) = p.coeff 1 / 4 := by rw [← hs3]; linarith
    linarith

/-- Parity obstruction mod 4 for a primitive solution of `x₁² + x₂² + x₃² = 3 d²`:
all four of `d, x₁, x₂, x₃` must be odd. -/
private lemma sphere_two_adic_odd {x₁ x₂ x₃ d : ℕ}
    (hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2)
    (hgcd : Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) = 1) :
    Odd d ∧ Odd x₁ ∧ Odd x₂ ∧ Odd x₃ := by
  have hsq_mod4 : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    intro n
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · left
      have : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rcases this with ⟨k, rfl⟩
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    · right
      have : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rcases this with ⟨k, rfl⟩
      have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
  have heven_iff : ∀ n : ℕ, n ^ 2 % 4 = 0 ↔ n % 2 = 0 := by
    intro n
    constructor
    · intro h
      by_contra hodd
      have : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rcases this with ⟨k, rfl⟩
      have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
    · intro h
      have : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rcases this with ⟨k, rfl⟩
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
  have hd_odd : d % 2 = 1 := by
    by_contra hne
    have hd0 : d % 2 = 0 := by omega
    have hd4 : d ^ 2 % 4 = 0 := (heven_iff d).mpr hd0
    rcases hsq_mod4 x₁ with h1 | h1 <;> rcases hsq_mod4 x₂ with h2 | h2 <;>
      rcases hsq_mod4 x₃ with h3 | h3
    · have hx1 : 2 ∣ x₁ := Nat.dvd_of_mod_eq_zero ((heven_iff x₁).mp h1)
      have hx2 : 2 ∣ x₂ := Nat.dvd_of_mod_eq_zero ((heven_iff x₂).mp h2)
      have hx3 : 2 ∣ x₃ := Nat.dvd_of_mod_eq_zero ((heven_iff x₃).mp h3)
      have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd0
      have hg : 2 ∣ Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) :=
        Nat.dvd_gcd (Nat.dvd_gcd hx1 hx2) (Nat.dvd_gcd hx3 hd2)
      rw [hgcd] at hg
      omega
    all_goals omega
  have hd4 : d ^ 2 % 4 = 1 := by
    rcases hsq_mod4 d with h0 | h1
    · exfalso; have := (heven_iff d).mp h0; omega
    · exact h1
  have hodd_of_mod : ∀ n : ℕ, n ^ 2 % 4 = 1 → Odd n := by
    intro n h
    have : n % 2 ≠ 0 := fun h0 => by have := (heven_iff n).mpr h0; omega
    exact ⟨n / 2, by omega⟩
  rcases hsq_mod4 x₁ with h1 | h1 <;> rcases hsq_mod4 x₂ with h2 | h2 <;>
    rcases hsq_mod4 x₃ with h3 | h3
  all_goals try omega
  exact ⟨⟨d / 2, by omega⟩, hodd_of_mod x₁ h1, hodd_of_mod x₂ h2, hodd_of_mod x₃ h3⟩

/-- Parity obstruction mod 2 for a primitive solution of `y₁² + y₁ y₂ + y₂² = 3 e²`:
`e` must be odd. -/
private lemma ellipse_two_adic_odd {y₁ y₂ : ℤ} {e : ℕ}
    (heq : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 = 3 * (e : ℤ) ^ 2)
    (hgcd : Nat.gcd (Nat.gcd y₁.natAbs y₂.natAbs) e = 1) :
    Odd e := by
  by_contra hnot
  have he2 : 2 ∣ e := by
    have heven : Even e := Nat.not_odd_iff_even.mp hnot
    rcases heven with ⟨k, rfl⟩
    exact ⟨k, by ring⟩
  have he2z : (2 : ℤ) ∣ (e : ℤ) := Int.ofNat_dvd.mpr he2
  rcases he2z with ⟨k, hk⟩
  have hmod2 : (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) % 2 = 0 := by
    rw [heq, hk]
    have : 3 * (2 * k) ^ 2 = 2 * (6 * k ^ 2) := by ring
    rw [this]; omega
  have hy1_even : y₁ % 2 = 0 := by
    by_contra h1
    have h1' : y₁ % 2 = 1 := by omega
    have h2' : y₂ % 2 = 0 ∨ y₂ % 2 = 1 := by omega
    rcases h2' with h20 | h21
    · have hy1 : y₁ = 2 * (y₁ / 2) + 1 := by omega
      have hy2 : y₂ = 2 * (y₂ / 2) := by omega
      have hex : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 =
          2 * (2 * (y₁ / 2) ^ 2 + 2 * (y₁ / 2) + (2 * (y₁ / 2) + 1) * (y₂ / 2) + 2 * (y₂ / 2) ^ 2) + 1 := by
        conv_lhs => rw [hy1, hy2]
        ring
      omega
    · have hy1 : y₁ = 2 * (y₁ / 2) + 1 := by omega
      have hy2 : y₂ = 2 * (y₂ / 2) + 1 := by omega
      have hex : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 =
          2 * (2 * (y₁ / 2) ^ 2 + 3 * (y₁ / 2) + 2 * (y₁ / 2) * (y₂ / 2) + 3 * (y₂ / 2) + 2 * (y₂ / 2) ^ 2 + 1) + 1 := by
        conv_lhs => rw [hy1, hy2]
        ring
      omega
  have hy2_even : y₂ % 2 = 0 := by
    by_contra h2
    have hy1 : y₁ = 2 * (y₁ / 2) := by omega
    have hy2 : y₂ = 2 * (y₂ / 2) + 1 := by omega
    have hex : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 =
        2 * (2 * (y₁ / 2) ^ 2 + (y₁ / 2) * (2 * (y₂ / 2) + 1) + 2 * (y₂ / 2) ^ 2 + 2 * (y₂ / 2)) + 1 := by
      conv_lhs => rw [hy1, hy2]
      ring
    omega
  have hd1 : 2 ∣ y₁.natAbs := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hy1_even)
  have hd2 : 2 ∣ y₂.natAbs := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hy2_even)
  have hg : 2 ∣ Nat.gcd (Nat.gcd y₁.natAbs y₂.natAbs) e :=
    Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) he2
  rw [hgcd] at hg
  omega

/-- Small odd denominators `d ∈ {1, 3, 5, 7, 9, 11}` admit no primitive strictly ordered odd
triangle solutions `0 < x₁ < x₂ < x₃ < x₁ + x₂` to `x₁² + x₂² + x₃² = 3 d²`. -/
private lemma sphere_tri_den_ge_thirteen {x₁ x₂ x₃ d : ℕ} (hd : Odd d)
    (hx1 : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (htri : x₃ < x₁ + x₂)
    (hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2) :
    13 ≤ d := by
  have hdec : ∀ d₀ : ℕ, d₀ ∈ ({1, 3, 5, 7, 9, 11} : Finset ℕ) →
      ∀ a ∈ Finset.range 20, ∀ b ∈ Finset.range 20, ∀ c ∈ Finset.range 20,
        ¬ (0 < a ∧ a < b ∧ b < c ∧ c < a + b ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * d₀ ^ 2) := by
    decide
  by_contra hlt
  have hd_mem : d ∈ ({1, 3, 5, 7, 9, 11} : Finset ℕ) := by
    rcases hd with ⟨k, rfl⟩
    have hk : k ≤ 5 := by omega
    interval_cases k <;> decide
  have hx3_lt : x₃ < 20 := by
    have hdle : d ≤ 11 := by
      rcases hd with ⟨k, rfl⟩; omega
    nlinarith
  exact hdec d hd_mem x₁ (Finset.mem_range.mpr (by omega))
    x₂ (Finset.mem_range.mpr (by omega)) x₃ (Finset.mem_range.mpr hx3_lt)
    ⟨hx1, h12, h23, htri, hsq⟩

/-- Sort three pairwise distinct positive rationals into strictly increasing order while
preserving sum of squares, product, and Heron sign. -/
private lemma sort_three_pos {a b c : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : ℚ,
      0 < x ∧ x < y ∧ y < z ∧
      x ^ 2 + y ^ 2 + z ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      x * y * z = a * b * c ∧
      (x + y + z) * (x + y - z) * (x - y + z) * (-x + y + z) =
        (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, ha, h1, h3, by ring, by ring, by ring⟩
  · exact ⟨a, c, b, ha, h2, h3, by ring, by ring, by ring⟩
  · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
  · exact ⟨c, a, b, hc, h2, h1, by ring, by ring, by ring⟩
  · exact ⟨b, a, c, hb, h1, h2, by ring, by ring, by ring⟩
  · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
  · exact ⟨b, c, a, hb, h3, h2, by ring, by ring, by ring⟩
  · exact ⟨c, b, a, hc, h3, h1, by ring, by ring, by ring⟩

/-- Clear denominators of three positive rationals `(A₁, A₂, A₃)` into primitive naturals. -/
private lemma clear_sphere_den {A₁ A₂ A₃ : ℚ}
    (h1 : 0 < A₁) (h2 : 0 < A₂) (h3 : 0 < A₃) :
    ∃ (x₁ x₂ x₃ d : ℕ), 0 < d ∧
      A₁ = (x₁ : ℚ) / (d : ℚ) ∧ A₂ = (x₂ : ℚ) / (d : ℚ) ∧ A₃ = (x₃ : ℚ) / (d : ℚ) ∧
      Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) = 1 := by
  let D₀ : ℕ := A₁.den * A₂.den * A₃.den
  have hD₀_pos : 0 < D₀ := Nat.mul_pos (Nat.mul_pos A₁.pos A₂.pos) A₃.pos
  let X₁ : ℕ := A₁.num.toNat * A₂.den * A₃.den
  let X₂ : ℕ := A₂.num.toNat * A₁.den * A₃.den
  let X₃ : ℕ := A₃.num.toNat * A₁.den * A₂.den
  have hA1_eq : A₁ = (X₁ : ℚ) / (D₀ : ℚ) := by
    have hn : (A₁.num.toNat : ℤ) = A₁.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr h1))
    have hne1 : (A₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₁.den_nz
    have hne2 : (A₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₂.den_nz
    have hne3 : (A₃.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₃.den_nz
    dsimp only [X₁, D₀]
    conv_lhs => rw [← Rat.num_div_den A₁]
    have hcast : ((A₁.num.toNat : ℕ) : ℚ) = (A₁.num : ℚ) := by exact_mod_cast hn
    push_cast
    rw [hcast]
    field_simp [hne1, hne2, hne3]
  have hA2_eq : A₂ = (X₂ : ℚ) / (D₀ : ℚ) := by
    have hn : (A₂.num.toNat : ℤ) = A₂.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr h2))
    have hne1 : (A₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₁.den_nz
    have hne2 : (A₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₂.den_nz
    have hne3 : (A₃.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₃.den_nz
    dsimp only [X₂, D₀]
    conv_lhs => rw [← Rat.num_div_den A₂]
    have hcast : ((A₂.num.toNat : ℕ) : ℚ) = (A₂.num : ℚ) := by exact_mod_cast hn
    push_cast
    rw [hcast]
    field_simp [hne1, hne2, hne3]
  have hA3_eq : A₃ = (X₃ : ℚ) / (D₀ : ℚ) := by
    have hn : (A₃.num.toNat : ℤ) = A₃.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr h3))
    have hne1 : (A₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₁.den_nz
    have hne2 : (A₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₂.den_nz
    have hne3 : (A₃.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A₃.den_nz
    dsimp only [X₃, D₀]
    conv_lhs => rw [← Rat.num_div_den A₃]
    have hcast : ((A₃.num.toNat : ℕ) : ℚ) = (A₃.num : ℚ) := by exact_mod_cast hn
    push_cast
    rw [hcast]
    field_simp [hne1, hne2, hne3]
  let gA : ℕ := Nat.gcd (Nat.gcd X₁ X₂) (Nat.gcd X₃ D₀)
  have hgA_pos : 0 < gA := Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hD₀_pos)
  have hgA_X1 : gA ∣ X₁ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgA_X2 : gA ∣ X₂ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgA_X3 : gA ∣ X₃ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgA_D0 : gA ∣ D₀ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  let x₁ : ℕ := X₁ / gA
  let x₂ : ℕ := X₂ / gA
  let x₃ : ℕ := X₃ / gA
  let d : ℕ := D₀ / gA
  have hX1_eq : X₁ = gA * x₁ := (Nat.mul_div_cancel' hgA_X1).symm
  have hX2_eq : X₂ = gA * x₂ := (Nat.mul_div_cancel' hgA_X2).symm
  have hX3_eq : X₃ = gA * x₃ := (Nat.mul_div_cancel' hgA_X3).symm
  have hD0_eq : D₀ = gA * d := (Nat.mul_div_cancel' hgA_D0).symm
  have hd_pos : 0 < d := by nlinarith
  have hgne : (gA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hgA_pos)
  refine ⟨x₁, x₂, x₃, d, hd_pos, ?_, ?_, ?_, ?_⟩
  · rw [hA1_eq, hX1_eq, hD0_eq]; push_cast; field_simp [hgne]
  · rw [hA2_eq, hX2_eq, hD0_eq]; push_cast; field_simp [hgne]
  · rw [hA3_eq, hX3_eq, hD0_eq]; push_cast; field_simp [hgne]
  · have hmul : gA * Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) = gA := by
      calc gA * Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d)
          = Nat.gcd (gA * Nat.gcd x₁ x₂) (gA * Nat.gcd x₃ d) := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (Nat.gcd (gA * x₁) (gA * x₂)) (Nat.gcd (gA * x₃) (gA * d)) := by
            rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
        _ = gA := by rw [← hX1_eq, ← hX2_eq, ← hX3_eq, ← hD0_eq]
    exact Nat.eq_of_mul_eq_mul_left hgA_pos (by simpa using hmul)

/-- Clear denominators of two rationals `(s₁, s₂)` into primitive integers `(y₁, y₂)` and `e > 0`. -/
private lemma clear_ellipse_den (s₁ s₂ : ℚ) :
    ∃ (y₁ y₂ : ℤ) (e : ℕ), 0 < e ∧
      s₁ = (y₁ : ℚ) / (e : ℚ) ∧ s₂ = (y₂ : ℚ) / (e : ℚ) ∧
      Nat.gcd (Nat.gcd y₁.natAbs y₂.natAbs) e = 1 := by
  let E₀ : ℕ := s₁.den * s₂.den
  have hE₀_pos : 0 < E₀ := Nat.mul_pos s₁.pos s₂.pos
  let Y₁ : ℤ := s₁.num * (s₂.den : ℤ)
  let Y₂ : ℤ := s₂.num * (s₁.den : ℤ)
  have hs1_eq : s₁ = (Y₁ : ℚ) / (E₀ : ℚ) := by
    have hne1 : (s₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s₁.den_nz
    have hne2 : (s₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s₂.den_nz
    dsimp only [Y₁, E₀]
    conv_lhs => rw [← Rat.num_div_den s₁]
    push_cast
    field_simp [hne1, hne2]
  have hs2_eq : s₂ = (Y₂ : ℚ) / (E₀ : ℚ) := by
    have hne1 : (s₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s₁.den_nz
    have hne2 : (s₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s₂.den_nz
    dsimp only [Y₂, E₀]
    conv_lhs => rw [← Rat.num_div_den s₂]
    push_cast
    field_simp [hne1, hne2]
  let gS : ℕ := Nat.gcd (Nat.gcd Y₁.natAbs Y₂.natAbs) E₀
  have hgS_pos : 0 < gS := Nat.gcd_pos_of_pos_right _ hE₀_pos
  have hgS_Y1 : (gS : ℤ) ∣ Y₁ :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hgS_Y2 : (gS : ℤ) ∣ Y₂ :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hgS_E0 : gS ∣ E₀ := Nat.gcd_dvd_right _ _
  rcases hgS_Y1 with ⟨y₁, hy₁_eq⟩
  rcases hgS_Y2 with ⟨y₂, hy₂_eq⟩
  let e : ℕ := E₀ / gS
  have hE0_eq : E₀ = gS * e := (Nat.mul_div_cancel' hgS_E0).symm
  have he_pos : 0 < e := by nlinarith
  have hgne : (gS : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hgS_pos)
  refine ⟨y₁, y₂, e, he_pos, ?_, ?_, ?_⟩
  · rw [hs1_eq, hy₁_eq, hE0_eq]; push_cast; field_simp [hgne]
  · rw [hs2_eq, hy₂_eq, hE0_eq]; push_cast; field_simp [hgne]
  · have ha1 : Y₁.natAbs = gS * y₁.natAbs := by
      rw [hy₁_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have ha2 : Y₂.natAbs = gS * y₂.natAbs := by
      rw [hy₂_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have hmul : gS * Nat.gcd (Nat.gcd y₁.natAbs y₂.natAbs) e = gS := by
      calc gS * Nat.gcd (Nat.gcd y₁.natAbs y₂.natAbs) e
          = Nat.gcd (gS * Nat.gcd y₁.natAbs y₂.natAbs) (gS * e) := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (Nat.gcd (gS * y₁.natAbs) (gS * y₂.natAbs)) (gS * e) := by
            rw [← Nat.gcd_mul_left]
        _ = gS := by rw [← ha1, ← ha2, ← hE0_eq]
    exact Nat.eq_of_mul_eq_mul_left hgS_pos (by simpa using hmul)

/-- Every witness of `H2` produces a coupled primitive odd-integer sphere–ellipse witness. -/
private theorem witness_of_neg_quartic {p : ℚ[X]}
    (hm : p.Monic) (hdeg : p.natDegree = 4) (h3 : p.coeff 3 = 0) (h2 : p.coeff 2 = -6)
    (h1_ne : p.coeff 1 ≠ 0) (h0_neg : p.coeff 0 < 0)
    (hcard : p.roots.toFinset.card = 4) (hrd : RationallyDerived p) :
    ∃ d : ℕ, NegSphereEllipseWitness d := by
  obtain ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34, hv1, hv2, hv3, hv4⟩ :=
    quartic_four_roots hm hdeg h3 h2 hcard
  obtain ⟨s₁, s₂, hse, hsb⟩ := deriv_cubic_roots hm hdeg h3 h2 hrd
  let u₁ : ℚ := (r₁ + r₂) / 2
  let u₂ : ℚ := (r₁ + r₃) / 2
  let u₃ : ℚ := (r₁ + r₄) / 2
  have hu_sq : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 3 := by
    dsimp only [u₁, u₂, u₃]
    have hr4 : r₄ = -(r₁ + r₂ + r₃) := by linarith
    rw [hr4] at hv2 ⊢
    nlinarith
  have hu_prod : 8 * u₁ * u₂ * u₃ = -p.coeff 1 := by
    dsimp only [u₁, u₂, u₃]
    have hr4 : r₄ = -(r₁ + r₂ + r₃) := by linarith
    rw [hr4] at hv3 ⊢
    linarith
  have hu_heron :
      -(u₁ + u₂ + u₃) * (u₁ + u₂ - u₃) * (u₁ - u₂ + u₃) * (-u₁ + u₂ + u₃) = p.coeff 0 := by
    dsimp only [u₁, u₂, u₃]
    have hr4 : r₄ = -(r₁ + r₂ + r₃) := by linarith
    rw [hr4] at hv4 ⊢
    linarith
  have hu1_ne : u₁ ≠ 0 := by
    intro h0; rw [h0] at hu_prod; simp at hu_prod; exact h1_ne hu_prod
  have hu2_ne : u₂ ≠ 0 := by
    intro h0; rw [h0] at hu_prod; simp at hu_prod; exact h1_ne hu_prod
  have hu3_ne : u₃ ≠ 0 := by
    intro h0; rw [h0] at hu_prod; simp at hu_prod; exact h1_ne hu_prod
  have habs_ne12 : |u₁| ≠ |u₂| := by
    intro h
    have hsq : u₁ ^ 2 = u₂ ^ 2 := by rw [← sq_abs u₁, ← sq_abs u₂, h]
    dsimp only [u₁, u₂] at hsq
    have hfac : (r₂ - r₃) * (r₁ - r₄) = 0 := by
      have hr4 : r₄ = -(r₁ + r₂ + r₃) := by linarith
      rw [hr4]; linarith
    rcases mul_eq_zero.mp hfac with h23' | h14'
    · exact h23 (sub_eq_zero.mp h23')
    · exact h14 (sub_eq_zero.mp h14')
  have habs_ne13 : |u₁| ≠ |u₃| := by
    intro h
    have hsq : u₁ ^ 2 = u₃ ^ 2 := by rw [← sq_abs u₁, ← sq_abs u₃, h]
    dsimp only [u₁, u₃] at hsq
    have hfac : (r₂ - r₄) * (r₁ - r₃) = 0 := by
      have hr4 : r₄ = -(r₁ + r₂ + r₃) := by linarith
      rw [hr4] at hsq ⊢; linarith
    rcases mul_eq_zero.mp hfac with h24' | h13'
    · exact h24 (sub_eq_zero.mp h24')
    · exact h13 (sub_eq_zero.mp h13')
  have habs_ne23 : |u₂| ≠ |u₃| := by
    intro h
    have hsq : u₂ ^ 2 = u₃ ^ 2 := by rw [← sq_abs u₂, ← sq_abs u₃, h]
    dsimp only [u₂, u₃] at hsq
    have hfac : (r₃ - r₄) * (r₁ - r₂) = 0 := by
      have hr4 : r₄ = -(r₁ + r₂ + r₃) := by linarith
      rw [hr4] at hsq ⊢; linarith
    rcases mul_eq_zero.mp hfac with h34' | h12'
    · exact h34 (sub_eq_zero.mp h34')
    · exact h12 (sub_eq_zero.mp h12')
  have hheron_abs :
      (|u₁| + |u₂| + |u₃|) * (|u₁| + |u₂| - |u₃|) * (|u₁| - |u₂| + |u₃|) * (-|u₁| + |u₂| + |u₃|) =
      (u₁ + u₂ + u₃) * (u₁ + u₂ - u₃) * (u₁ - u₂ + u₃) * (-u₁ + u₂ + u₃) := by
    have hsym : ∀ a b c : ℚ,
        (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) =
        2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by
      intro a b c; ring
    rw [hsym, hsym]
    have h1 : |u₁| ^ 2 = u₁ ^ 2 := sq_abs u₁
    have h2' : |u₂| ^ 2 = u₂ ^ 2 := sq_abs u₂
    have h3' : |u₃| ^ 2 = u₃ ^ 2 := sq_abs u₃
    have h41 : |u₁| ^ 4 = (|u₁| ^ 2) ^ 2 := by ring
    have h42 : |u₂| ^ 4 = (|u₂| ^ 2) ^ 2 := by ring
    have h43 : |u₃| ^ 4 = (|u₃| ^ 2) ^ 2 := by ring
    rw [h41, h42, h43, h1, h2', h3']
    ring
  obtain ⟨A₁, A₂, A₃, hA1pos, hA12, hA23, hAsq, hAprod, hAheron⟩ :=
    sort_three_pos (abs_pos.mpr hu1_ne) (abs_pos.mpr hu2_ne) (abs_pos.mpr hu3_ne)
      habs_ne12 habs_ne13 habs_ne23
  rw [sq_abs, sq_abs, sq_abs, hu_sq] at hAsq
  have hA_tri : A₃ < A₁ + A₂ := by
    have hpos : 0 < (A₁ + A₂ + A₃) * (A₁ + A₂ - A₃) * (A₁ - A₂ + A₃) * (-A₁ + A₂ + A₃) := by
      rw [hAheron, hheron_abs]
      linarith
    have hp1 : 0 < A₁ + A₂ + A₃ := by linarith
    have hp3 : 0 < A₁ - A₂ + A₃ := by linarith
    have hp4 : 0 < -A₁ + A₂ + A₃ := by linarith
    by_contra hge
    push Not at hge
    have hnp : (A₁ + A₂ + A₃) * (A₁ + A₂ - A₃) * (A₁ - A₂ + A₃) * (-A₁ + A₂ + A₃) ≤ 0 := by
      have h2np : A₁ + A₂ - A₃ ≤ 0 := by linarith
      have h134 : 0 ≤ (A₁ + A₂ + A₃) * (A₁ - A₂ + A₃) * (-A₁ + A₂ + A₃) := by positivity
      nlinarith
    linarith
  have hA_b : 2 * A₁ * A₂ * A₃ = |s₁ * s₂ * (s₁ + s₂)| := by
    have h1 : 8 * (|u₁| * |u₂| * |u₃|) = |p.coeff 1| := by
      have : |8 * u₁ * u₂ * u₃| = |-p.coeff 1| := congrArg abs hu_prod
      rw [abs_neg] at this
      have habs8 : |8 * u₁ * u₂ * u₃| = 8 * (|u₁| * |u₂| * |u₃|) := by
        rw [abs_mul, abs_mul, abs_mul, show |(8 : ℚ)| = 8 by norm_num]; ring
      linarith
    have h2' : 4 * |s₁ * s₂ * (s₁ + s₂)| = |p.coeff 1| := by
      have : |4 * s₁ * s₂ * (s₁ + s₂)| = |p.coeff 1| := congrArg abs hsb
      have habs4 : |4 * s₁ * s₂ * (s₁ + s₂)| = 4 * |s₁ * s₂ * (s₁ + s₂)| := by
        rw [show 4 * s₁ * s₂ * (s₁ + s₂) = 4 * (s₁ * s₂ * (s₁ + s₂)) by ring, abs_mul,
          show |(4 : ℚ)| = 4 by norm_num]
      linarith
    have h3' : 8 * (A₁ * A₂ * A₃) = 4 * |s₁ * s₂ * (s₁ + s₂)| := by
      rw [hAprod]; linarith
    linarith
  obtain ⟨x₁, x₂, x₃, d, hd_pos, hA1_d, hA2_d, hA3_d, hgcd_x⟩ :=
    clear_sphere_den hA1pos (lt_trans hA1pos hA12) (lt_trans (lt_trans hA1pos hA12) hA23)
  have hdq_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hx1_pos : 0 < x₁ := by
    rw [hA1_d, div_pos_iff_of_pos_right hdq_pos] at hA1pos
    exact_mod_cast hA1pos
  have hx12 : x₁ < x₂ := by
    rw [hA1_d, hA2_d, div_lt_div_iff_of_pos_right hdq_pos] at hA12
    exact_mod_cast hA12
  have hx23 : x₂ < x₃ := by
    rw [hA2_d, hA3_d, div_lt_div_iff_of_pos_right hdq_pos] at hA23
    exact_mod_cast hA23
  have hx_tri : x₃ < x₁ + x₂ := by
    rw [hA1_d, hA2_d, hA3_d, ← add_div, div_lt_div_iff_of_pos_right hdq_pos] at hA_tri
    exact_mod_cast hA_tri
  have hx_sq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2 := by
    rw [hA1_d, hA2_d, hA3_d] at hAsq
    have hdne : (d : ℚ) ≠ 0 := ne_of_gt hdq_pos
    have hq : ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 : ℕ) : ℚ) = ((3 * d ^ 2 : ℕ) : ℚ) := by
      push_cast
      field_simp [hdne] at hAsq
      linarith
    exact_mod_cast hq
  obtain ⟨hd_odd, hx1_odd, hx2_odd, hx3_odd⟩ := sphere_two_adic_odd hx_sq hgcd_x
  have hd_ge13 : 13 ≤ d := sphere_tri_den_ge_thirteen hd_odd hx1_pos hx12 hx23 hx_tri hx_sq
  obtain ⟨y₁, y₂, e, he_pos, hs1_e, hs2_e, hgcd_y⟩ := clear_ellipse_den s₁ s₂
  have heq_pos : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr he_pos
  have hy_ell : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 = 3 * (e : ℤ) ^ 2 := by
    rw [hs1_e, hs2_e] at hse
    have hene : (e : ℚ) ≠ 0 := ne_of_gt heq_pos
    have hq : ((y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 : ℤ) : ℚ) = ((3 * (e : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      field_simp [hene] at hse
      linarith
    exact_mod_cast hq
  have he_odd : Odd e := ellipse_two_adic_odd hy_ell hgcd_y
  have hy_ne : y₁ * y₂ * (y₁ + y₂) ≠ 0 := by
    intro h0
    have hq0 : s₁ * s₂ * (s₁ + s₂) = 0 := by
      rw [hs1_e, hs2_e]
      have hcast : ((y₁ * y₂ * (y₁ + y₂) : ℤ) : ℚ) = 0 := by exact_mod_cast h0
      have hene : (e : ℚ) ≠ 0 := ne_of_gt heq_pos
      field_simp [hene]
      push_cast at hcast
      linarith
    rw [show 4 * s₁ * s₂ * (s₁ + s₂) = 4 * (s₁ * s₂ * (s₁ + s₂)) by ring, hq0, mul_zero] at hsb
    exact h1_ne hsb.symm
  have hcouple :
      2 * (x₁ : ℤ) * x₂ * x₃ * (e : ℤ) ^ 3 = |y₁ * y₂ * (y₁ + y₂)| * (d : ℤ) ^ 3 := by
    rw [hA1_d, hA2_d, hA3_d, hs1_e, hs2_e] at hA_b
    have hdne : (d : ℚ) ≠ 0 := ne_of_gt hdq_pos
    have hene : (e : ℚ) ≠ 0 := ne_of_gt heq_pos
    have hrat_abs : |(y₁ : ℚ) / (e : ℚ) * ((y₂ : ℚ) / (e : ℚ)) * ((y₁ : ℚ) / (e : ℚ) + (y₂ : ℚ) / (e : ℚ))| =
        ((|y₁ * y₂ * (y₁ + y₂)| : ℤ) : ℚ) / (e : ℚ) ^ 3 := by
      have hrew : (y₁ : ℚ) / (e : ℚ) * ((y₂ : ℚ) / (e : ℚ)) * ((y₁ : ℚ) / (e : ℚ) + (y₂ : ℚ) / (e : ℚ)) =
          ((y₁ * y₂ * (y₁ + y₂) : ℤ) : ℚ) / (e : ℚ) ^ 3 := by
        push_cast; field_simp [hene]
      rw [hrew, abs_div, abs_of_pos (pow_pos heq_pos 3), ← Int.cast_abs]
    rw [hrat_abs] at hA_b
    have hq : ((2 * (x₁ : ℤ) * x₂ * x₃ * (e : ℤ) ^ 3 : ℤ) : ℚ) =
        ((|y₁ * y₂ * (y₁ + y₂)| * (d : ℤ) ^ 3 : ℤ) : ℚ) := by
      field_simp [hdne, hene] at hA_b
      push_cast at hA_b ⊢
      linarith
    exact_mod_cast hq
  exact ⟨d, hd_ge13, hd_odd, x₁, x₂, x₃, hx1_pos, hx12, hx23, hx_tri,
    hx1_odd, hx2_odd, hx3_odd, hx_sq, hgcd_x, e, y₁, y₂, he_pos, he_odd, hy_ell, hy_ne, hcouple⟩

/-- Nonexistence of coupled primitive odd sphere–ellipse witnesses with `3 ∣ d` (`13 ≤ d`,
strict triangle inequality `x₃ < x₁ + x₂`). -/
def H1 : Prop :=
  ¬ ∃ d : ℕ, 3 ∣ d ∧ NegSphereEllipseWitness d

/-- Nonexistence of coupled primitive odd sphere–ellipse witnesses with `¬ 3 ∣ d` (`13 ≤ d`,
strict triangle inequality `x₃ < x₁ + x₂`). -/
def H2 : Prop :=
  ¬ ∃ d : ℕ, ¬ 3 ∣ d ∧ NegSphereEllipseWitness d

theorem main : H1 → H2 → OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1.H2 := by
  intro h1 h2 ⟨p, hm, hdeg, h3, h2', h1_ne, h0_neg, hcard, hrd⟩
  obtain ⟨d, hw⟩ := witness_of_neg_quartic hm hdeg h3 h2' h1_ne h0_neg hcard hrd
  by_cases h3d : 3 ∣ d
  · exact h1 ⟨d, h3d, hw⟩
  · exact h2 ⟨d, h3d, hw⟩

end OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H2_R1
