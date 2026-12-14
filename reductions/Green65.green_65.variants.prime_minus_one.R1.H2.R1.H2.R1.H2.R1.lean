import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1

-- Reduction Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2.R1 of step Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2
-- Credit: @chikchikchak

/-!
Split of the pointwise bound for Lambda_sharp (step R1.H2.R1.H2.R1.H2; B. Green, On Sarkozy's theorem for
shifted primes, arXiv:2206.08001, Corollary 6.4 and Section 4) into its zero-side and arithmetic-side inputs.
Notation as in the parent steps: for a primitive character chi of conductor q + 1 ≤ T,
F_{chi,T}(m) = sum over r ≤ (q + 1) ⌊T⌋ with (q + 1) | r and b coprime to r of c_chi(b, r) e(b m / r), and
Lambda_T(m) = sum over q ≤ T of mu(q)/phi(q) c_q(m). The zeros are those of L(s, chi) with Re ≥ 47/48 and
|Im| ≤ T, counted with multiplicity.

* H1 (zero statistics) is Green's (crude-J) and Lemma crude-zero-density, both consequences of Jutila's
  log-free zero-density estimate (Proposition 5.1): the zero sets are finite, the multiplicity-weighted sum of
  x^(Re rho - 1) over all these zeros is << T for x ≥ 1 (it is at most the number of zeros, << T^(1/6) by
  Jutila with alpha = 47/48, since Re rho < 1), and it is << 1 once T ≤ x^(1/9).
* H2 (arithmetic) is Green's Corollary 6.4, |F_{chi,Q}(n)| << tau(n) log^3 Q, together with its case chi = chi_0,
  F_{chi_0,Q} = Lambda_Q (equation (hb-link)): both are << m^eps T^eps.
* `main` puts them together: |Lambda'(m)| ≤ log m ≤ (4/eps) m^(eps/4), and |Lambda_sharp(m)| is at most
  |Lambda_T(m)| plus (sup |F|) times the zero sum at x = m, which is << T always and << 1 for m > N^(1/2) ≥ T^9.
-/

namespace OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1_H2_R1

open Real Finset Filter
open scoped FourierTransform ComplexConjugate Nat ArithmeticFunction.Moebius

-- Green, (crude-J) and Lemma crude-zero-density (from Jutila's estimate, Proposition 5.1).
def H1 : Prop := ∃ D : ℝ, ∀ T : ℝ, 1 ≤ T →
  (∀ q ∈ range ⌊T⌋₊, ∀ χ : DirichletCharacter ℂ (q + 1), χ.IsPrimitive →
    {ρ : ℂ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite) ∧
  (∀ x : ℝ, 1 ≤ x → ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
      ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * x ^ (ρ.re - 1) ≤ D * T) ∧
  (∀ x : ℝ, T ^ (9 : ℝ) ≤ x → ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
      ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * x ^ (ρ.re - 1) ≤ D)

-- Green, Corollary 6.4 (and its case chi = chi_0, which is Lambda_T).
def H2 : Prop := ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
  ‖((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / φ q : ℂ) * ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) : ℂ)‖ ≤
    D * (m : ℝ) ^ ε * T ^ ε ∧
  ∀ q ∈ range ⌊T⌋₊, ∀ χ : DirichletCharacter ℂ (q + 1), χ.IsPrimitive →
    ‖((∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
      χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
      conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r) : ℂ)‖ ≤
      D * (m : ℝ) ^ ε * T ^ ε

lemma norm_finsum_mem_le {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℂ) :
    ‖∑ᶠ x ∈ S, f x‖ ≤ ∑ᶠ x ∈ S, ‖f x‖ := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, finsum_mem_eq_finite_toFinset_sum _ hS]
  exact norm_sum_le _ _

lemma finsum_mem_le' {α : Type*} {S : Set α} (hS : S.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ S, f x ≤ g x) : ∑ᶠ x ∈ S, f x ≤ ∑ᶠ x ∈ S, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, finsum_mem_eq_finite_toFinset_sum _ hS]
  exact Finset.sum_le_sum fun x hx => h x (hS.mem_toFinset.mp hx)

lemma finsum_mem_mul_left' {α : Type*} {S : Set α} (hS : S.Finite) (c : ℝ) (f : α → ℝ) :
    ∑ᶠ x ∈ S, c * f x = c * ∑ᶠ x ∈ S, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]

/-- The zero part of Lambda_sharp is at most (sup |F|) times the weighted zero sum. -/
lemma zero_part (T : ℝ) (m : ℕ) (hm : 1 ≤ m) (K : ℝ) (hK : 0 ≤ K)
    (F : ∀ q : ℕ, DirichletCharacter ℂ (q + 1) → ℂ)
    (hZ : ∀ q ∈ range ⌊T⌋₊, ∀ χ : DirichletCharacter ℂ (q + 1), χ.IsPrimitive →
      {ρ : ℂ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite)
    (hF : ∀ q ∈ range ⌊T⌋₊, ∀ χ : DirichletCharacter ℂ (q + 1), χ.IsPrimitive → ‖F q χ‖ ≤ K) :
    ‖∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
        ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
          ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) * (m : ℂ) ^ (ρ - 1) * F q χ‖ ≤
      K * ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
        ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
          ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (m : ℝ) ^ (ρ.re - 1) := by
  have hm0 : 0 < m := hm
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hfin : {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive}.Finite := Set.toFinite _
  refine (norm_finsum_mem_le hfin _).trans ?_
  rw [← finsum_mem_mul_left' hfin]
  refine finsum_mem_le' hfin fun χ hχ => ?_
  have hZf := hZ q hq χ hχ
  refine (norm_finsum_mem_le hZf _).trans ?_
  rw [← finsum_mem_mul_left' hZf]
  refine finsum_mem_le' hZf fun ρ _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hm0, Complex.sub_re,
    Complex.one_re]
  have h1 : 0 ≤ ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (m : ℝ) ^ (ρ.re - 1) := by positivity
  calc ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (m : ℝ) ^ (ρ.re - 1) * ‖F q χ‖
      ≤ ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (m : ℝ) ^ (ρ.re - 1) * K :=
        mul_le_mul_of_nonneg_left (hF q hq χ hχ) h1
    _ = K * (((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (m : ℝ) ^ (ρ.re - 1)) := by ring

theorem main : H1 → H2 → OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1.H2 := by
  intro hA hB ε hε
  obtain ⟨DA, hDA⟩ := hA
  obtain ⟨DB, hDB⟩ := hB (ε / 4) (by positivity)
  set c : ℝ := (2 : ℝ) ^ (ε / 4) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨4 / ε * c + |DB| * c * (1 + |DA|), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN1
  intro T hT1 hT2 Λs hΛs m hm1 hm2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hT0 : 0 < T := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hTN : T ≤ N := by
    calc T ≤ (N : ℝ) ^ (1 / 120 : ℝ) := hT2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1' (by norm_num)
      _ = N := Real.rpow_one _
  have hmN : (m : ℝ) ≤ 2 * N := by
    have : (m : ℝ) ≤ N + 1 := by exact_mod_cast hm2
    linarith
  -- powers
  have hP4 : (m : ℝ) ^ (ε / 4) ≤ c * (N : ℝ) ^ (ε / 4) := by
    calc (m : ℝ) ^ (ε / 4) ≤ (2 * (N : ℝ)) ^ (ε / 4) :=
          Real.rpow_le_rpow hm0.le hmN (by positivity)
      _ = c * (N : ℝ) ^ (ε / 4) := Real.mul_rpow (by norm_num) hN0.le
  have hT4 : T ^ (ε / 4) ≤ (N : ℝ) ^ (ε / 4) := Real.rpow_le_rpow hT0.le hTN (by positivity)
  have hNe : ∀ x y : ℝ, (N : ℝ) ^ x * (N : ℝ) ^ y = (N : ℝ) ^ (x + y) := fun x y =>
    (Real.rpow_add hN0 x y).symm
  have hN4 : (N : ℝ) ^ (ε / 4) ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
  have hN2 : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
  have hNpos : ∀ x : ℝ, 0 < (N : ℝ) ^ x := fun x => Real.rpow_pos_of_pos hN0 x
  -- the constant bounding Lambda_T and every F
  set K : ℝ := |DB| * c * (N : ℝ) ^ (ε / 2) with hK
  have hK0 : 0 ≤ K := by have := hNpos (ε / 2); positivity
  have hDBK : DB * (m : ℝ) ^ (ε / 4) * T ^ (ε / 4) ≤ K := by
    have h1 : DB * (m : ℝ) ^ (ε / 4) * T ^ (ε / 4) ≤ |DB| * (m : ℝ) ^ (ε / 4) * T ^ (ε / 4) := by
      have : 0 ≤ (m : ℝ) ^ (ε / 4) * T ^ (ε / 4) := by
        have := Real.rpow_pos_of_pos hm0 (ε / 4); have := Real.rpow_pos_of_pos hT0 (ε / 4); positivity
      nlinarith [le_abs_self DB]
    refine h1.trans ?_
    have hm4 := Real.rpow_pos_of_pos hm0 (ε / 4)
    have hT4' := Real.rpow_pos_of_pos hT0 (ε / 4)
    calc |DB| * (m : ℝ) ^ (ε / 4) * T ^ (ε / 4) ≤ |DB| * (c * (N : ℝ) ^ (ε / 4)) * (N : ℝ) ^ (ε / 4) := by
          gcongr
      _ = |DB| * c * ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4)) := by ring
      _ = K := by rw [hNe, hK]; ring_nf
  obtain ⟨hBΛ, hBF⟩ := hDB T hT1 m hm1
  obtain ⟨hZfin, hSall, hSbig⟩ := hDA T hT1
  -- |Lambda'(m)| ≤ (4/ε) c N^(ε/4)
  have hlogm : |(if m.Prime then log (m : ℝ) else 0)| ≤ 4 / ε * c * (N : ℝ) ^ (ε / 4) := by
    have hlog0 : 0 ≤ log (m : ℝ) := Real.log_nonneg hm1'
    have hle : |(if m.Prime then log (m : ℝ) else 0)| ≤ log (m : ℝ) := by
      split_ifs <;> simp [abs_of_nonneg hlog0, hlog0]
    refine hle.trans ((Real.log_le_rpow_div hm0.le (by positivity : 0 < ε / 4)).trans ?_)
    rw [div_div_eq_mul_div, mul_comm ((m : ℝ) ^ (ε / 4)) 4]
    calc 4 * (m : ℝ) ^ (ε / 4) / ε ≤ 4 * (c * (N : ℝ) ^ (ε / 4)) / ε := by gcongr
      _ = 4 / ε * c * (N : ℝ) ^ (ε / 4) := by ring
  -- |Lambda_sharp(m)| ≤ K (1 + S(m))
  set S : ℝ := ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
      ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (m : ℝ) ^ (ρ.re - 1) with hS
  have hΛsm : |Λs m| ≤ K * (1 + S) := by
    rw [hΛs m]
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have hz := zero_part T m hm1 K hK0 (fun q χ => ∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r,
      ∑ b ∈ range r with b.Coprime r,
        χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
        conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r) hZfin
      (fun q hq χ hχ => (hBF q hq χ hχ).trans hDBK)
    have hl := hBΛ.trans hDBK
    rw [mul_add, mul_one]
    exact add_le_add hl hz
  have hS0 : 0 ≤ S := by
    refine Finset.sum_nonneg fun q _ => ?_
    refine finsum_nonneg fun χ => finsum_nonneg fun _ => finsum_nonneg fun ρ => finsum_nonneg fun _ => ?_
    have := Real.rpow_pos_of_pos hm0 (ρ.re - 1)
    positivity
  set D : ℝ := 4 / ε * c + |DB| * c * (1 + |DA|) with hD
  have hKN : K ≤ |DB| * c * (N : ℝ) ^ ε := by
    rw [hK]; exact mul_le_mul_of_nonneg_left hN2 (by positivity)
  have hL4 : 4 / ε * c * (N : ℝ) ^ (ε / 4) ≤ 4 / ε * c * (N : ℝ) ^ ε :=
    mul_le_mul_of_nonneg_left hN4 (by positivity)
  have htri : |(if m.Prime then log (m : ℝ) else 0) - Λs m| ≤
      4 / ε * c * (N : ℝ) ^ ε + |DB| * c * (N : ℝ) ^ ε * (1 + S) := by
    refine (abs_sub _ _).trans ?_
    have := mul_le_mul_of_nonneg_right hKN (by linarith : (0 : ℝ) ≤ 1 + S)
    linarith
  have hNe0 := hNpos ε
  have hA0 : 0 ≤ |DB| * c * (N : ℝ) ^ ε := by positivity
  constructor
  · -- all m ≤ N + 1
    have hSle : S ≤ |DA| * T := (hSall m hm1').trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le)
    have h1 : 1 + S ≤ (1 + |DA|) * T := by nlinarith [abs_nonneg DA]
    have h2 := mul_le_mul_of_nonneg_left h1 hA0
    have h3 : 4 / ε * c * (N : ℝ) ^ ε ≤ 4 / ε * c * (N : ℝ) ^ ε * T :=
      le_mul_of_one_le_right (by positivity) hT1
    calc |(if m.Prime then log (m : ℝ) else 0) - Λs m|
        ≤ 4 / ε * c * (N : ℝ) ^ ε + |DB| * c * (N : ℝ) ^ ε * (1 + S) := htri
      _ ≤ 4 / ε * c * (N : ℝ) ^ ε * T + |DB| * c * (N : ℝ) ^ ε * ((1 + |DA|) * T) := by linarith
      _ = D * (N : ℝ) ^ ε * T := by rw [hD]; ring
  · -- m > N^(1/2)
    intro hmbig
    have hT9 : T ^ (9 : ℝ) ≤ m := by
      calc T ^ (9 : ℝ) ≤ ((N : ℝ) ^ (1 / 120 : ℝ)) ^ (9 : ℝ) :=
            Real.rpow_le_rpow hT0.le hT2 (by norm_num)
        _ = (N : ℝ) ^ ((1 / 120 : ℝ) * 9) := by rw [← Real.rpow_mul hN0.le]
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1' (by norm_num)
        _ ≤ m := hmbig.le
    have hSle : S ≤ |DA| := (hSbig m hT9).trans (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 + S ≤ 1 + |DA|) hA0
    calc |(if m.Prime then log (m : ℝ) else 0) - Λs m|
        ≤ 4 / ε * c * (N : ℝ) ^ ε + |DB| * c * (N : ℝ) ^ ε * (1 + S) := htri
      _ ≤ 4 / ε * c * (N : ℝ) ^ ε + |DB| * c * (N : ℝ) ^ ε * (1 + |DA|) := by linarith
      _ = D * (N : ℝ) ^ ε := by rw [hD]; ring

end OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1_H2_R1
