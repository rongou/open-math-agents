import OMAReductions.R_arxiv_2607_27702_R1

/- Step R1.H2 of arXiv:2607.27702 (Bachmann and Yu, Main Conjecture D) asks that the integral
Euler derivatives Y_N = (D_N U) / U lie in the MacMahon ring G = Z[A_1, A_2, ...] for N = 3^(k+1),
where U = prod (1 - q^m) and D_N multiplies the coefficient of q^n by binom(n, N).

This file proves that membership for every N from two statements.

H1 is the Jacobi theta expansion of the MacMahon series (Andrews and Rose): for every r,
  U^3 A_r = sum over m of (-1)^(m+r) B_r(m) q^(m(m+1)/2),
  B_r(m) = binom(m+r, 2r) + 2 binom(m+r, 2r+1) = (2m+1)/(2r+1) binom(m+r, 2r).
It is the coefficient of (z + 1/z - 2)^r in the Jacobi triple product
  prod (1-q^m)(1-z q^m)(1-q^m/z) = sum over m of (-1)^m q^(m(m+1)/2) (z^(-m) + ... + z^m).
The case r = 0 is the identity of Jacobi for U^3.

H2 is 3-saturation of G inside the integral power series: if 3 f is in G and f has integer
coefficients, then f is in G. Main Conjecture D implies it.

Proof of the step from H1 and H2.
1. The polynomials B_s(m) satisfy the ladder relation
     T_m B_s(m) = T_s B_s(m) + (s+1)(2s+3) B_(s+1)(m),   T_m = m(m+1)/2.
   Induction on N, with a unitriangular evaluation at m = s for integrality, gives integers c_s with
     (2m+1) binom(T_m, N) = sum over s <= N of c_s B_s(m)   for every m.
2. With H1 this gives D_N(U^3) = U^3 l_N, where l_N is an integer combination of A_0, ..., A_N.
3. D_N obeys the Leibniz rule D_N(f g) = sum over i + j = N of D_i f D_j g (Vandermonde), so
     l_N = sum over i + j + k = N of Y_i Y_j Y_k = 3 Y_N + (terms in Y_j with j < N).
4. Strong induction on N: 3 Y_N is in G, Y_N has integer coefficients, and H2 gives Y_N in G. -/

namespace OMA.R_arxiv_2607_27702_R1_H2_R1
open OMA.S_arxiv_2607_27702
open PowerSeries Finset

/-- The Jacobi theta expansion of the MacMahon series (Andrews and Rose): the product of the cube
of the Euler product with the r-th MacMahon series is supported on the triangular numbers, with
coefficient (-1)^(m+r) (binom(m+r, 2r) + 2 binom(m+r, 2r+1)) at q^(m(m+1)/2). -/
def H1 : Prop :=
  ∀ r : ℕ,
    (PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3 * macMahon r =
      PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1),
        if m * (m + 1) / 2 = n then
          (-1 : ℚ) ^ (m + r) *
            (((m + r).choose (2 * r) : ℚ) + 2 * ((m + r).choose (2 * r + 1) : ℚ))
        else 0

/-- The MacMahon ring is 3-saturated in the integral power series: an integral series whose
triple lies in the ring lies in the ring. -/
def H2 : Prop :=
  ∀ h : PowerSeries ℤ,
    (3 : PowerSeries ℚ) * PowerSeries.map (Int.castRingHom ℚ) h ∈
        Subring.closure (Set.range fun r : ℕ => macMahon (r + 1)) →
      PowerSeries.map (Int.castRingHom ℚ) h ∈
        Subring.closure (Set.range fun r : ℕ => macMahon (r + 1))

theorem tri_cast (m : ℕ) : ((m * (m + 1) / 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
  have h : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  rw [Nat.cast_div h (by norm_num)]
  push_cast
  ring

theorem choose_step (n k k' : ℕ) (hk : k' = k + 1) :
    (n.choose k' : ℚ) * (k' : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - k) := by
  subst hk
  by_cases h : k ≤ n
  · have e := Nat.choose_succ_right_eq n k
    have e' : ((n.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((n.choose k * (n - k) : ℕ) : ℚ) := by
      rw [e]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at e'
    exact e'
  · have h1 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem choose_up (n n' k k' : ℕ) (hn : n' = n + 1) (hk : k' = k + 1) :
    (n'.choose k' : ℚ) * (k' : ℚ) = (n.choose k : ℚ) * (n' : ℚ) := by
  subst hn hk
  have e := Nat.add_one_mul_choose_eq n k
  have e' : ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) =
      ((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by exact_mod_cast e
  linarith

/-- The ladder relation between consecutive kernels of the theta expansion. -/
theorem ladder (s m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℚ) *
        (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ)) =
      ((s * (s + 1) / 2 : ℕ) : ℚ) *
        (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ)) +
      ((s : ℚ) + 1) * (2 * (s : ℚ) + 3) *
        (((m + (s + 1)).choose (2 * (s + 1)) : ℚ) +
          2 * ((m + (s + 1)).choose (2 * (s + 1) + 1) : ℚ)) := by
  rw [tri_cast, tri_cast]
  have h1 := choose_step (m + s) (2 * s) (2 * s + 1) rfl
  have h2 := choose_up (m + s) (m + (s + 1)) (2 * s + 1) (2 * (s + 1)) (by omega) (by omega)
  have h3 := choose_step (m + (s + 1)) (2 * (s + 1)) (2 * (s + 1) + 1) rfl
  push_cast at h1 h2 h3
  linear_combination (-((m : ℚ) + s + 1) / 2) * h1 - ((2 * (m : ℚ) + 1) / 2) * h2 -
    (2 * ((s : ℚ) + 1)) * h3

/-- Integer coefficients that expand (2m+1) binom(m(m+1)/2, N) in the kernels of the theta
expansion. Only the kernels of index at most N occur. -/
theorem ladder_coeffs (N : ℕ) : ∃ c : ℕ → ℤ, (∀ s, N < s → c s = 0) ∧ ∀ m : ℕ,
    (2 * (m : ℚ) + 1) * (((m * (m + 1) / 2).choose N : ℕ) : ℚ) =
      ∑ s ∈ range (N + 1), (c s : ℚ) *
        (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ)) := by
  induction N with
  | zero =>
    refine ⟨fun s => if s = 0 then 1 else 0, ?_, ?_⟩
    · intro s hs
      have : s ≠ 0 := by omega
      simp [this]
    · intro m
      simp
      ring
  | succ N ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    have hN : ((N : ℚ) + 1) ≠ 0 := by positivity
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ℚ, ∀ s, d s =
        ((c s : ℚ) * (((s * (s + 1) / 2 : ℕ) : ℚ) - N) +
          (c (s - 1) : ℚ) * ((s : ℚ) * (2 * (s : ℚ) + 1))) / ((N : ℚ) + 1) :=
      ⟨_, fun _ => rfl⟩
    have hd0 : ∀ s, N + 1 < s → d s = 0 := by
      intro s hs
      rw [hd, hc0 s (by omega), hc0 (s - 1) (by omega)]
      simp
    have hi : ∀ m : ℕ, (2 * (m : ℚ) + 1) * (((m * (m + 1) / 2).choose (N + 1) : ℕ) : ℚ) =
        ∑ s ∈ range (N + 1 + 1), d s *
          (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ)) := by
      intro m
      have hch := choose_step (m * (m + 1) / 2) N (N + 1) rfl
      have e1 : ∑ s ∈ range (N + 1 + 1), d s *
            (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ)) =
          (∑ s ∈ range (N + 1 + 1), ((c s : ℚ) * (((s * (s + 1) / 2 : ℕ) : ℚ) - N)) *
              (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ)) +
            ∑ s ∈ range (N + 1 + 1), ((c (s - 1) : ℚ) * ((s : ℚ) * (2 * (s : ℚ) + 1))) *
              (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ))) /
            ((N : ℚ) + 1) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro s _
        rw [hd]
        ring
      rw [e1, Finset.sum_range_succ _ (N + 1), hc0 (N + 1) (by omega),
        Finset.sum_range_succ' _ (N + 1), eq_div_iff hN]
      have e2 : (2 * (m : ℚ) + 1) * (((m * (m + 1) / 2).choose (N + 1) : ℕ) : ℚ) * ((N : ℚ) + 1) =
          (((m * (m + 1) / 2 : ℕ) : ℚ) - N) * ∑ s ∈ range (N + 1), (c s : ℚ) *
            (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ)) := by
        rw [← hc m]
        push_cast at hch
        linear_combination (2 * (m : ℚ) + 1) * hch
      rw [e2, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Int.cast_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      have hl := ladder s m
      push_cast
      linear_combination (c s : ℚ) * hl
    have hint : ∀ s, d s ∈ (Int.castRingHom ℚ).range := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ihs =>
        by_cases hs : N + 1 < s
        · rw [hd0 s hs]
          exact zero_mem _
        · have hm := hi s
          have hsub : ∑ t ∈ range (N + 1 + 1), d t *
                (((s + t).choose (2 * t) : ℚ) + 2 * ((s + t).choose (2 * t + 1) : ℚ)) =
              ∑ t ∈ range (s + 1), d t *
                (((s + t).choose (2 * t) : ℚ) + 2 * ((s + t).choose (2 * t + 1) : ℚ)) := by
            symm
            apply Finset.sum_subset
            · intro t ht
              simp only [mem_range] at ht ⊢
              omega
            · intro t _ ht
              simp only [mem_range, not_lt] at ht
              have h1 : (s + t).choose (2 * t) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have h2 : (s + t).choose (2 * t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [h1, h2]
          rw [hsub, Finset.sum_range_succ] at hm
          have h1 : (s + s).choose (2 * s) = 1 := by
            rw [← two_mul]
            exact Nat.choose_self _
          have h2 : (s + s).choose (2 * s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [h1, h2] at hm
          have hds : d s = (2 * (s : ℚ) + 1) * (((s * (s + 1) / 2).choose (N + 1) : ℕ) : ℚ) -
              ∑ t ∈ range s, d t *
                (((s + t).choose (2 * t) : ℚ) + 2 * ((s + t).choose (2 * t + 1) : ℚ)) := by
            rw [hm]
            push_cast
            ring
          rw [hds]
          refine Subring.sub_mem _ ?_ ?_
          · exact ⟨(((2 * s + 1) * ((s * (s + 1) / 2).choose (N + 1)) : ℕ) : ℤ), by simp⟩
          · apply Subring.sum_mem
            intro t ht
            apply Subring.mul_mem _ (ihs t (mem_range.mp ht))
            exact ⟨((((s + t).choose (2 * t) + 2 * (s + t).choose (2 * t + 1) : ℕ)) : ℤ),
              by simp⟩
    choose c' hc' using hint
    refine ⟨c', ?_, ?_⟩
    · intro s hs
      have h := hc' s
      rw [hd0 s hs] at h
      simpa using h
    · intro m
      rw [hi m]
      apply Finset.sum_congr rfl
      intro s _
      rw [← hc' s]
      simp

theorem sign_cancel (m s : ℕ) : (-1 : ℚ) ^ s * (-1 : ℚ) ^ (m + s) = (-1 : ℚ) ^ m := by
  rw [← pow_add, show s + (m + s) = m + 2 * s by ring, pow_add, pow_mul]
  norm_num

theorem macMahon_zero : macMahon 0 = 1 := by
  ext n
  simp [macMahon]

/-- The Leibniz rule for the divided Euler derivative. -/
theorem dd_mul (N : ℕ) (f g : PowerSeries ℚ) :
    (PowerSeries.mk fun n => ((n.choose N : ℕ) : ℚ) * coeff n (f * g)) =
      ∑ p ∈ antidiagonal N, (PowerSeries.mk fun n => ((n.choose p.1 : ℕ) : ℚ) * coeff n f) *
        (PowerSeries.mk fun n => ((n.choose p.2 : ℕ) : ℚ) * coeff n g) := by
  ext n
  simp only [coeff_mk, map_sum, coeff_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hn : q.1 + q.2 = n := mem_antidiagonal.mp hq
  rw [← hn, Nat.add_choose_eq]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem dd_cube (N : ℕ) (f : PowerSeries ℚ) :
    (PowerSeries.mk fun n => ((n.choose N : ℕ) : ℚ) * coeff n (f ^ 3)) =
      ∑ p ∈ antidiagonal N, (PowerSeries.mk fun n => ((n.choose p.1 : ℕ) : ℚ) * coeff n f) *
        ∑ q ∈ antidiagonal p.2, (PowerSeries.mk fun n => ((n.choose q.1 : ℕ) : ℚ) * coeff n f) *
          (PowerSeries.mk fun n => ((n.choose q.2 : ℕ) : ℚ) * coeff n f) := by
  rw [show f ^ 3 = f * (f * f) by ring, dd_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [dd_mul]

/-- From the theta expansion: the divided Euler derivatives of the cube of the Euler product are
the cube times an integer combination of MacMahon series. -/
theorem divided_cube (h₁ : H1) (N : ℕ) :
    ∃ l ∈ Subring.closure (Set.range fun r : ℕ => macMahon (r + 1)),
      (PowerSeries.mk fun n => ((n.choose N : ℕ) : ℚ) *
          coeff n ((PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3)) =
        (PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3 * l := by
  obtain ⟨c, -, hc⟩ := ladder_coeffs N
  refine ⟨∑ s ∈ range (N + 1), (((-1) ^ s * c s : ℤ) : PowerSeries ℚ) * macMahon s, ?_, ?_⟩
  · apply Subring.sum_mem
    intro s _
    apply Subring.mul_mem _ (intCast_mem _ _)
    cases s with
    | zero =>
      rw [macMahon_zero]
      exact Subring.one_mem _
    | succ s => exact Subring.subset_closure ⟨s, rfl⟩
  · rw [Finset.mul_sum]
    ext n
    rw [coeff_mk, map_sum]
    have h0 : coeff n ((PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3) =
        ∑ m ∈ Finset.range (n + 1),
          if m * (m + 1) / 2 = n then
            (-1 : ℚ) ^ (m + 0) *
              (((m + 0).choose (2 * 0) : ℚ) + 2 * ((m + 0).choose (2 * 0 + 1) : ℚ))
          else 0 := by
      have h := congrArg (coeff n) (h₁ 0)
      rw [macMahon_zero, mul_one, coeff_mk] at h
      exact h
    have hterm : ∀ s : ℕ,
        coeff n ((PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3 *
          ((((-1) ^ s * c s : ℤ) : PowerSeries ℚ) * macMahon s)) =
        (((-1) ^ s * c s : ℤ) : ℚ) * ∑ m ∈ Finset.range (n + 1),
          if m * (m + 1) / 2 = n then
            (-1 : ℚ) ^ (m + s) *
              (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ))
          else 0 := by
      intro s
      rw [mul_left_comm, h₁ s, ← map_intCast (C (R := ℚ)), coeff_C_mul, coeff_mk]
    simp_rw [hterm]
    rw [h0, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m * (m + 1) / 2 = n
    · simp only [hm, if_true]
      have hcm := hc m
      rw [hm] at hcm
      have hs : ∀ s : ℕ, (((-1) ^ s * c s : ℤ) : ℚ) * ((-1 : ℚ) ^ (m + s) *
            (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ))) =
          (-1 : ℚ) ^ m * ((c s : ℚ) *
            (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ))) := by
        intro s
        have hsg := sign_cancel m s
        push_cast
        linear_combination ((c s : ℚ) *
          (((m + s).choose (2 * s) : ℚ) + 2 * ((m + s).choose (2 * s + 1) : ℚ))) * hsg
      simp_rw [hs]
      rw [← Finset.mul_sum, ← hcm]
      simp
      ring
    · simp [hm]

theorem euler_const : constantCoeff (pentagonalSeries ℤ) = ((1 : ℤˣ) : ℤ) := by
  rw [← coeff_zero_eq_constantCoeff]
  have h0 : pentagonal 0 = 0 := by decide
  rw [← h0, coeff_pentagonalSeries_pentagonal]
  norm_num

/-- The Euler product times the N-th integral Euler derivative quotient is the N-th divided Euler
derivative of the Euler product. -/
theorem divided_unit (N : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ) *
      PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1 *
        PowerSeries.mk (fun m => (m.choose N : ℤ) * coeff m (pentagonalSeries ℤ))) =
    PowerSeries.mk fun n => ((n.choose N : ℕ) : ℚ) *
      coeff n (PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) := by
  rw [← map_mul, ← mul_assoc, mul_invOfUnit _ _ euler_const, one_mul]
  ext n
  simp

theorem divided_zero :
    PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1 *
      PowerSeries.mk (fun m => (m.choose 0 : ℤ) * coeff m (pentagonalSeries ℤ))) = 1 := by
  have h : (PowerSeries.mk fun m => (m.choose 0 : ℤ) * coeff m (pentagonalSeries ℤ)) =
      pentagonalSeries ℤ := by
    ext m
    simp
  rw [h, invOfUnit_mul _ _ euler_const, map_one]

theorem euler_ne_zero : PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ) ≠ 0 := by
  intro h
  have h1 := divided_unit 0
  rw [divided_zero, mul_one, h] at h1
  have h2 := congrArg (coeff 0) (congrArg (PowerSeries.map (Int.castRingHom ℚ))
    (mul_invOfUnit _ _ euler_const))
  rw [map_mul, h, zero_mul] at h2
  simp at h2

/-- The two-fold convolution of a sequence starting at 1 is twice its top term, up to terms of
lower index. -/
theorem pair_split {A : Type*} [CommRing A] (G : Subring A) (Y : ℕ → A) (M : ℕ) (h0 : Y 0 = 1)
    (hY : ∀ j ≤ M, Y j ∈ G) :
    (∑ q ∈ antidiagonal (M + 1), Y q.1 * Y q.2) - 2 * Y (M + 1) ∈ G := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Y i * Y j) (M + 1),
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self, h0, one_mul, mul_one]
  have e : (∑ k ∈ range M, Y (k + 1) * Y (M + 1 - (k + 1)) + Y (M + 1) + Y (M + 1)) -
      2 * Y (M + 1) = ∑ k ∈ range M, Y (k + 1) * Y (M + 1 - (k + 1)) := by ring
  rw [e]
  apply Subring.sum_mem
  intro k hk
  have hk' := mem_range.mp hk
  exact G.mul_mem (hY _ (by omega)) (hY _ (by omega))

/-- The three-fold convolution of a sequence starting at 1 is three times its top term, up to
terms of lower index. -/
theorem cube_split {A : Type*} [CommRing A] (G : Subring A) (Y : ℕ → A) (M : ℕ) (h0 : Y 0 = 1)
    (hY : ∀ j ≤ M, Y j ∈ G) :
    (∑ p ∈ antidiagonal (M + 1), Y p.1 * ∑ q ∈ antidiagonal p.2, Y q.1 * Y q.2) -
      3 * Y (M + 1) ∈ G := by
  have hS : ∀ j ≤ M, (∑ q ∈ antidiagonal j, Y q.1 * Y q.2) ∈ G := by
    intro j hj
    apply Subring.sum_mem
    intro q hq
    have h1 := mem_antidiagonal.mp hq
    exact G.mul_mem (hY _ (by omega)) (hY _ (by omega))
  have hp := pair_split G Y M h0 hY
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Y i * ∑ q ∈ antidiagonal j, Y q.1 * Y q.2) (M + 1),
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self, h0, one_mul, mul_one, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  have e : (∑ k ∈ range M, Y (k + 1) * ∑ q ∈ antidiagonal (M + 1 - (k + 1)), Y q.1 * Y q.2 +
        ∑ q ∈ antidiagonal (M + 1), Y q.1 * Y q.2 + Y (M + 1)) - 3 * Y (M + 1) =
      ∑ k ∈ range M, Y (k + 1) * ∑ q ∈ antidiagonal (M + 1 - (k + 1)), Y q.1 * Y q.2 +
        ((∑ q ∈ antidiagonal (M + 1), Y q.1 * Y q.2) - 2 * Y (M + 1)) := by ring
  rw [e]
  refine G.add_mem ?_ hp
  apply Subring.sum_mem
  intro k hk
  have hk' := mem_range.mp hk
  exact G.mul_mem (hY _ (by omega)) (hS _ (by omega))

/-- Under the theta expansion and 3-saturation, every integral Euler derivative quotient lies in
the MacMahon ring. -/
theorem euler_derivative_mem (h₁ : H1) (h₂ : H2) (N : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1 *
      PowerSeries.mk (fun m => (m.choose N : ℤ) * coeff m (pentagonalSeries ℤ))) ∈
      Subring.closure (Set.range fun r : ℕ => macMahon (r + 1)) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero =>
      rw [divided_zero]
      exact Subring.one_mem _
    | succ M =>
      apply h₂
      obtain ⟨l, hl, hleq⟩ := divided_cube h₁ (M + 1)
      rw [dd_cube] at hleq
      simp_rw [← divided_unit] at hleq
      have key : (∑ p ∈ antidiagonal (M + 1),
          PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1 *
            PowerSeries.mk (fun m => (m.choose p.1 : ℤ) * coeff m (pentagonalSeries ℤ))) *
          ∑ q ∈ antidiagonal p.2,
            PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1 *
              PowerSeries.mk (fun m => (m.choose q.1 : ℤ) * coeff m (pentagonalSeries ℤ))) *
            PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1 *
              PowerSeries.mk (fun m => (m.choose q.2 : ℤ) * coeff m (pentagonalSeries ℤ)))) = l := by
        apply mul_left_cancel₀ (pow_ne_zero 3 euler_ne_zero)
        rw [← hleq]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        ring
      have hsplit := cube_split (Subring.closure (Set.range fun r : ℕ => macMahon (r + 1)))
        (fun j => PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1 *
          PowerSeries.mk (fun m => (m.choose j : ℤ) * coeff m (pentagonalSeries ℤ)))) M
        divided_zero (fun j hj => ih j (by omega))
      beta_reduce at hsplit
      rw [key] at hsplit
      have e3 : (3 : PowerSeries ℚ) * PowerSeries.map (Int.castRingHom ℚ)
            ((pentagonalSeries ℤ).invOfUnit 1 *
              PowerSeries.mk (fun m => (m.choose (M + 1) : ℤ) * coeff m (pentagonalSeries ℤ))) =
          l - (l - 3 * PowerSeries.map (Int.castRingHom ℚ)
            ((pentagonalSeries ℤ).invOfUnit 1 *
              PowerSeries.mk (fun m => (m.choose (M + 1) : ℤ) * coeff m (pentagonalSeries ℤ)))) := by
        ring
      rw [e3]
      exact Subring.sub_mem _ hl hsplit

theorem main : H1 → H2 → OMA.R_arxiv_2607_27702_R1.H2 := by
  intro h₁ h₂
  unfold OMA.R_arxiv_2607_27702_R1.H2
  intro U Y k
  exact euler_derivative_mem h₁ h₂ (3 ^ (k + 1))

end OMA.R_arxiv_2607_27702_R1_H2_R1
