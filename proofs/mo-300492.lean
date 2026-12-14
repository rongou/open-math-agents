import OMAStatements.S_mo_300492

open Polynomial

private lemma exists_not_fixed_pow_sq (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] :
    ∃ c : k, c ^ (p ^ 2) ≠ c := by
  classical
  have hp2 : 1 < p ^ 2 := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  let P : k[X] := X ^ (p ^ 2) - X
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : k[X] => q.coeff (p ^ 2)) h0
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, show 1 ≠ p ^ 2 by omega] at hcoeff
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  refine ⟨c, ?_⟩
  intro heq
  apply hc
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  simp [P, heq]

private lemma exists_pow_eq (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (hn : 0 < n) (y : k) :
    ∃ e : k, e ^ n = y := by
  let P : k[X] := X ^ n - C y
  have hdeg : P.degree ≠ 0 := by
    have hlt : (C y : k[X]).degree < (X ^ n : k[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr hn)
    rw [show P = X ^ n - C y from rfl, Polynomial.degree_sub_eq_left_of_degree_lt hlt,
      Polynomial.degree_X_pow]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  obtain ⟨e, he⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨e, ?_⟩
  rw [Polynomial.IsRoot.def] at he
  simp [P] at he
  exact sub_eq_zero.mp he

theorem OMA.solution : type_of% @OMA.S_mo_300492.main := by
  intro k _ _ p _ _ hp
  obtain ⟨c, hc⟩ := exists_not_fixed_pow_sq k p
  obtain ⟨e, he⟩ := exists_pow_eq k (p + 1) (Nat.succ_pos p) (-(1 + c ^ (p + 1) + 1))
  refine ⟨1, c, e, ?_, hc, ?_⟩
  · rw [one_pow, he]
    ring
  · intro d f b denom hdenom u m
    have hm4 : m * 4 = p + 1 := by
      dsimp [m]
      omega
    have hpow : ∀ x : k, (x ^ m) ^ 4 = x ^ (p + 1) := by
      intro x
      rw [← pow_mul, hm4]
    rw [hpow, hpow, hpow, one_pow]
    have hexp : ∀ x y : k, (x + y * u) ^ (p + 1) =
        x ^ (p + 1) + x * y ^ p * u ^ p + x ^ p * y * u + y ^ (p + 1) * u ^ (p + 1) := by
      intro x y
      rw [pow_succ', add_pow_char, mul_pow, pow_succ', pow_succ', pow_succ']
      ring
    rw [hexp 1 b, hexp c d, hexp e f]
    have hsum0 : (1 : k) ^ (p + 1) + c ^ (p + 1) + e ^ (p + 1) + 1 = 0 := by
      rw [one_pow, he]
      ring
    have hlin0 : (1 : k) ^ p * b + c ^ p * d + e ^ p * f = 0 := by
      simp [b]
    have hu : denom * u = -(1 * b ^ p + c * d ^ p + e * f ^ p) := by
      dsimp [u]
      rw [mul_div_cancel₀ _ hdenom]
    have hup : u ^ (p + 1) = u * u ^ p := by rw [pow_succ']
    calc
      1 ^ (p + 1) + 1 * b ^ p * u ^ p + 1 ^ p * b * u + b ^ (p + 1) * u ^ (p + 1) +
          (c ^ (p + 1) + c * d ^ p * u ^ p + c ^ p * d * u + d ^ (p + 1) * u ^ (p + 1)) +
          (e ^ (p + 1) + e * f ^ p * u ^ p + e ^ p * f * u + f ^ (p + 1) * u ^ (p + 1)) + 1
        = (1 ^ (p + 1) + c ^ (p + 1) + e ^ (p + 1) + 1) +
          (1 ^ p * b + c ^ p * d + e ^ p * f) * u +
          ((1 * b ^ p + c * d ^ p + e * f ^ p) + denom * u) * u ^ p := by
            dsimp [denom]
            rw [hup]
            ring
      _ = 0 := by
            rw [hsum0, hlin0, hu]
            ring
