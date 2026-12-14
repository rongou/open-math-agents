import OMAStatements.S_oeis_a117547

/-! Assembly proof of oeis-a117547 combining reduction R1 and proved hypotheses H1, H2. -/


-- Reduction oeis-a117547.R1 of A117547: numbers k such that 2*k^2+1 is a perfect power.
-- Credit: @shunendo181-boop
-- Proved here: (1) 2k^2+1 = x^2 forces k = 2*y_j for the Pell sequence x^2 - 8y^2 = 1
-- (Mathlib's Pell.eq_pell with a = 3), so once the odd prime exponents are settled the terms are
-- 0, 2, 11, 12, 70, 408, ... and the recurrence and the generating function follow.
-- (2) For odd k and a prime p = 3 (mod 4), 2k^2+1 = y^p is impossible: (y+1) m = y^p + 1 =
-- 2(k^2+1) with m = sum_{i<p} (-y)^i = 3 (mod 4), and -1 is not a square mod m.
-- What remains is Nagell's equation 2k^2+1 = y^p for odd primes p, split into H1 (k even:
-- only k = 0) and H2 (k odd, p = 1 (mod 4): only k = 11, where 2*11^2+1 = 3^5).

namespace OMA.R_oeis_a117547_R1
open OMA.S_oeis_a117547 PowerSeries

/-- If `b ≡ 3 (mod 4)` then `-1` is not a square mod `b`, so `b ∤ x² + 1`. -/
lemma not_dvd_sq_add_one (b : ℕ) (hb : b % 4 = 3) (x : ℤ) :
    ¬ (b : ℤ) ∣ x ^ 2 + 1 := by
  intro hd
  have hodd : Odd b := by grind
  have hJ : jacobiSym (-1) b = -1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
    omega
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨(x : ZMod b), ?_⟩
  have h0 : ((x ^ 2 + 1 : ℤ) : ZMod b) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at h0 ⊢
  linear_combination -h0

lemma pow_odd_zmod8 (x : ZMod 8) (i : ℕ) :
    x ^ (3 + 2 * i) = if x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 then x else 0 := by
  induction i with
  | zero => revert x; decide
  | succ i ih =>
    have key : ∀ y : ZMod 8, (if y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7 then y else 0) * y ^ 2 =
        if y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7 then y else 0 := by decide
    rw [show 3 + 2 * (i + 1) = (3 + 2 * i) + 2 by ring, pow_add, ih]
    exact key x

lemma geom_zmod8 (x : ZMod 8) (hx : x ^ 2 = 1) (j : ℕ) :
    ∑ i ∈ Finset.range (2 * j + 1), x ^ i = (j + 1) + j * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : x ^ (2 * j + 1) = x := by rw [pow_succ, pow_mul, hx, one_pow, one_mul]
    have h2 : x ^ (2 * j + 1 + 1) = 1 := by grind
    rw [h1, h2]; push_cast; ring

/-- The open case for even `k`: only `k = 0`. -/
def H1 : Prop := ∀ k y p : ℕ, p.Prime → p ≠ 2 → k % 2 = 0 → y ^ p = 2 * k ^ 2 + 1 → k = 0

/-- The open case for odd `k`, `p ≡ 1 (mod 4)`: only `k = 11` (`2·11² + 1 = 3⁵`). -/
def H2 : Prop := ∀ k y p : ℕ, p.Prime → p % 4 = 1 → k % 2 = 1 → y ^ p = 2 * k ^ 2 + 1 → k = 11

/-- Odd `k` with `p ≡ 3 (mod 4)`: `(y + 1) m = y^p + 1 = 2 (k² + 1)` with `m ≡ 3 (mod 4)`. -/
theorem closed (k y p : ℕ) (hp : 3 ≤ p) (hp4 : p % 4 = 3) (hk : k % 2 = 1) :
    y ^ p ≠ 2 * k ^ 2 + 1 := by
  intro he
  obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by omega⟩
  set m : ℤ := ∑ i ∈ Finset.range (2 * j + 1), (-(y : ℤ)) ^ i with hm
  have hprod : m * ((y : ℤ) + 1) = 2 * ((k : ℤ) ^ 2 + 1) := by
    have g := geom_sum_mul (-(y : ℤ)) (2 * j + 1)
    have hy : ((y : ℤ)) ^ (2 * j + 1) = 2 * (k : ℤ) ^ 2 + 1 := by exact_mod_cast he
    rw [Odd.neg_pow ⟨j, rfl⟩, hy] at g
    grind
  have hy8 : (y : ZMod 8) = 2 * (k : ZMod 8) ^ 2 + 1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod 8)) he
    push_cast at h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (i + 1) + 1 = 3 + 2 * i by ring, pow_odd_zmod8] at h
    generalize (y : ZMod 8) = u at h ⊢
    generalize (k : ZMod 8) = z at h ⊢
    revert u z
    decide
  have hy3 : (y : ZMod 8) = 3 := by
    have hn : (k : ZMod 8) = ((k % 8 : ℕ) : ZMod 8) := by simp
    rw [hy8, hn]
    have : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8 : (k % 8) <;> first | omega | decide
  have hsq : (-(y : ZMod 8)) ^ 2 = 1 := by rw [hy3]; decide
  have hm8 : (m : ZMod 8) = (j + 1) + j * (-(y : ZMod 8)) := by
    rw [hm]; push_cast; exact geom_zmod8 _ hsq j
  have hj : (j : ZMod 8) = ((j % 8 : ℕ) : ZMod 8) := by simp
  have hres : (m : ZMod 8) = 3 ∨ (m : ZMod 8) = 7 := by
    rw [hm8, hj, hy3]
    have : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8 : (j % 8) <;> first | omega | decide
  have hmpos : 0 < m := by nlinarith
  have hmod : m % 8 = 3 ∨ m % 8 = 7 := by
    rcases hres with h | h
    · left
      have := (ZMod.intCast_eq_intCast_iff' m 3 8).mp (by simpa using h)
      simpa using this
    · right
      have := (ZMod.intCast_eq_intCast_iff' m 7 8).mp (by simpa using h)
      simpa using this
  have hcop : IsCoprime m 2 := ⟨1, -(m / 2), by omega⟩
  have hdvd : m ∣ (k : ℤ) ^ 2 + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨y + 1, by linear_combination -hprod⟩
  have hb : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmpos.le
  refine not_dvd_sq_add_one m.toNat ?_ k (hb ▸ hdvd)
  omega

theorem odd_pow (h1 : H1) (h2 : H2) (k y p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : y ^ p = 2 * k ^ 2 + 1) : k = 0 ∨ k = 11 := by
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · aesop
  · by_cases hp4 : p % 4 = 1
    · tauto
    · exact absurd he (closed k y p h3 (by omega) hk)

lemma a1 : 1 < 3 := by norm_num

lemma pell8 {x y : ℕ} (h : x * x - 8 * y * y = 1) : ∃ n, x = Pell.xn a1 n ∧ y = Pell.yn a1 n := by
  have key : ∀ D : ℕ, (D : ℤ) = 3 * 3 - 1 → x * x - D * y * y = 1 := by grind
  exact Pell.eq_pell a1 (key _ (by simpa [Pell.az] using Pell.dz_val a1))

lemma pell_eq8 (j : ℕ) : Pell.xn a1 j * Pell.xn a1 j - 8 * Pell.yn a1 j * Pell.yn a1 j = 1 := by
  have key : ∀ D : ℕ, (D : ℤ) = 3 * 3 - 1 →
      Pell.xn a1 j * Pell.xn a1 j - D * Pell.yn a1 j * Pell.yn a1 j = 1 →
      Pell.xn a1 j * Pell.xn a1 j - 8 * Pell.yn a1 j * Pell.yn a1 j = 1 := by
    intro D hD h; have : D = 8 := by omega
    subst this; exact h
  exact key _ (by simpa [Pell.az] using Pell.dz_val a1) (Pell.pell_eq a1 j)

lemma xn_succ8 (n : ℕ) : Pell.xn a1 (n + 1) = Pell.xn a1 n * 3 + 8 * Pell.yn a1 n := by tauto

/-- Squares: `x² = 2k² + 1` forces `k = 2 yₙ` for the Pell sequence `x² - 8 y² = 1`. -/
lemma sq_case (x k : ℕ) (h : x ^ 2 = 2 * k ^ 2 + 1) : ∃ j, k = 2 * Pell.yn a1 j := by
  have hk : k % 2 = 0 := by
    by_contra hk
    have h8 := congrArg (fun t : ℕ => (t : ZMod 8)) h
    push_cast at h8
    have hn : (k : ZMod 8) = ((k % 8 : ℕ) : ZMod 8) := by simp
    have hx : (x : ZMod 8) = ((x % 8 : ℕ) : ZMod 8) := by simp
    rw [hn, hx] at h8
    have : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8k : (k % 8) <;> interval_cases h8x : (x % 8) <;> first | omega | revert h8; decide
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have hxx : x * x = 8 * t * t + 1 := by rw [← sq, h]; ring
  have hp : x * x - 8 * t * t = 1 := by omega
  obtain ⟨n, -, hn⟩ := pell8 hp
  grind

lemma isTerm_iff (h1 : H1) (h2 : H2) (k : ℕ) :
    isTerm k ↔ (∃ j, k = 2 * Pell.yn a1 j) ∨ k = 11 := by
  constructor
  · rintro ⟨m, e, he2, hme⟩
    by_cases h2e : 2 ∣ e
    · obtain ⟨f, rfl⟩ := h2e
      left
      exact sq_case (m ^ f) k (by rw [← pow_mul, mul_comm]; exact hme)
    · have hp := Nat.minFac_prime (show e ≠ 1 by omega)
      obtain ⟨t, ht⟩ := Nat.minFac_dvd e
      have hp2 : e.minFac ≠ 2 := by grind
      have hpow : (m ^ t) ^ e.minFac = 2 * k ^ 2 + 1 := by
        rw [← pow_mul, mul_comm, ← ht]; exact hme
      rcases odd_pow h1 h2 k (m ^ t) e.minFac hp hp2 hpow with h | h
      · left; exact ⟨0, by simp [h]⟩
      · right; exact h
  · rintro (⟨j, rfl⟩ | rfl)
    · refine ⟨Pell.xn a1 j, 2, le_rfl, ?_⟩
      have := pell_eq8 j
      have h8 : Pell.xn a1 j * Pell.xn a1 j = 8 * Pell.yn a1 j * Pell.yn a1 j + 1 := by omega
      rw [sq, h8]; ring
    · exact ⟨3, 5, by norm_num, by norm_num⟩

lemma yn2 : Pell.yn a1 2 = 6 := by simp

variable (g : ℕ → ℕ)
  (hg : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 11 ∧ ∀ j, g (j + 3) = 2 * Pell.yn a1 (j + 2))

include hg in
lemma g_strictMono : StrictMono g := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 => rw [hg0, hg1]; norm_num
  | 1 => rw [hg1, hg2]; norm_num
  | 2 => rw [hg2, hg3, yn2]; norm_num
  | j + 3 =>
    rw [hg3, hg3]
    have := Pell.strictMono_y a1 (show j + 2 < j + 1 + 2 by omega)
    omega

include hg in
lemma g_term (h1 : H1) (h2 : H2) (n : ℕ) : isTerm (g n) := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  rw [isTerm_iff h1 h2]
  match n with
  | 0 => exact Or.inl ⟨0, by simp [hg0]⟩
  | 1 => exact Or.inl ⟨1, by simp [hg1]⟩
  | 2 => exact Or.inr hg2
  | j + 3 => exact Or.inl ⟨j + 2, hg3 j⟩

include hg in
lemma term_g (h1 : H1) (h2 : H2) (k : ℕ) (hk : isTerm k) : ∃ n, g n = k := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  rw [isTerm_iff h1 h2] at hk
  rcases hk with ⟨j, rfl⟩ | rfl
  · match j with
    | 0 => exact ⟨0, by simp [hg0]⟩
    | 1 => exact ⟨1, by simp [hg1]⟩
    | i + 2 => exact ⟨i + 3, hg3 i⟩
  · exact ⟨2, hg2⟩

include hg in
lemma nth_eq (h1 : H1) (h2 : H2) (n : ℕ) : Nat.nth isTerm n = g n := by
  have hinf : (Set.ofPred isTerm).Infinite :=
    Set.infinite_of_injective_forall_mem (g_strictMono g hg).injective (g_term g hg h1 h2)
  have hall : n ∈ {n : ℕ | ∀ hf : (Set.ofPred isTerm).Finite, n < hf.toFinset.card} :=
    fun hf => absurd hf hinf
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g ?_ ?_ ?_ hall).symm
  · intro k hk
    obtain ⟨m, hm⟩ := term_g g hg h1 h2 k hk
    exact ⟨m, fun hf => absurd hf hinf, hm⟩
  · intro m _
    exact g_term g hg h1 h2 m
  · exact (g_strictMono g hg).strictMonoOn _

include hg in
lemma rec_g (j : ℕ) : (g (j + 5) : ℤ) = 6 * (g (j + 4) : ℤ) - (g (j + 3) : ℤ) := by
  obtain ⟨-, -, -, hg3⟩ := hg
  rw [show j + 5 = (j + 2) + 3 by ring, show j + 4 = (j + 1) + 3 by ring, hg3, hg3, hg3]
  have := Pell.yn_succ_succ a1 (j + 2)
  grind

include hg in
lemma g_vals : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 11 ∧ g 3 = 12 ∧ g 4 = 70 := by tauto

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117547.main := by
  intro h1 h2
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ,
      g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 11 ∧ ∀ j, g (j + 3) = 2 * Pell.yn a1 (j + 2) :=
    ⟨fun n => match n with
      | 0 => 0
      | 1 => 2
      | 2 => 11
      | j + 3 => 2 * Pell.yn a1 (j + 2), rfl, rfl, rfl, fun _ => rfl⟩
  have ha : ∀ n, a n = g (n - 1) := fun n => nth_eq g hg h1 h2 (n - 1)
  have hrec : ∀ n : ℕ, 5 < n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - (a (n - 2) : ℤ) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
    rw [ha, ha, ha]
    show (g (j + 5) : ℤ) = 6 * (g (j + 4) : ℤ) - (g (j + 3) : ℤ)
    exact rec_g g hg j
  refine ⟨hrec, ?_⟩
  obtain ⟨v0, v1, v2, v3, v4⟩ := g_vals g hg
  have hc : ∀ n, (if n = 0 then (0 : ℤ) else (a n : ℤ)) = (a n : ℤ) := by aesop
  have hA : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.mk (fun n => (g (n - 1) : ℤ)) := by
    congr 1; funext n; rw [hc, ha]
  rw [hA]
  set A := PowerSeries.mk (fun n => (g (n - 1) : ℤ)) with hAdef
  have hC : ∀ c : ℕ, (C (R := ℤ) (c : ℤ) : ℤ⟦X⟧) = (c : ℤ⟦X⟧) := fun c => map_natCast _ c
  have hL : (1 - 6 * X + X ^ 2) * A = A - C (R := ℤ) ((6 : ℕ) : ℤ) * (X * A) + X * (X * A) := by grind
  have hR : (X ^ 2 * (2 - X - 52 * X ^ 2 + 9 * X ^ 3) : ℤ⟦X⟧) =
      C (R := ℤ) ((2 : ℕ) : ℤ) * X ^ 2 - X ^ 3 - C (R := ℤ) ((52 : ℕ) : ℤ) * X ^ 4 +
        C (R := ℤ) ((9 : ℕ) : ℤ) * X ^ 5 := by
    rw [hC, hC, hC]; push_cast; ring
  rw [hL, hR]
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | n <;>
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_succ_X_mul, coeff_zero_X_mul,
      hAdef, coeff_mk] <;> norm_num [v0, v1, v2, v3, v4]
  have := rec_g g hg n
  grind

end OMA.R_oeis_a117547_R1



/-
Nagell's equation `2 k^2 + 1 = y^p` with `k` even and `p` an odd prime: only `k = 0`. In `ℤ√-2`, which is a principal
ideal domain, `1 + k √-2` is coprime to its conjugate, so it is a `p`-th power `(a + b √-2)^p`. Then `a ∣ 1`, and with
`c = a b` (which is even) the real part of `(1 + c √-2)^p` is `±1`. Put `p = 2 t + 1` and
`(1 + c √-2)^(2 t) - 1 = 2 c E (c r + i √-2)` with `E ≠ 0` and `r`, `i` odd (a 2-adic induction: odd `t`, then doubling);
the real part gives `r = 2 i`, a contradiction, unless `c = 0`.
-/

namespace OMA.P_a117547_even

abbrev R := ℤ√(-2)

theorem norm' (x : R) : x.norm = x.re ^ 2 + 2 * x.im ^ 2 := by grind [Zsqrtd.norm_def]

theorem norm_pos {x : R} (h : x ≠ 0) : 0 < x.norm := by
  refine lt_of_le_of_ne (Zsqrtd.norm_nonneg (by norm_num) x) fun e => h ?_
  exact (Zsqrtd.norm_eq_zero_iff (by norm_num) x).mp e.symm

theorem dom : IsDomain R := by
  have : NoZeroDivisors R := ⟨by
    intro a b h
    have h' : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, h]; simp [Zsqrtd.norm_def]
    rcases mul_eq_zero.mp h' with h | h
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp h)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h)⟩
  exact NoZeroDivisors.to_isDomain R

theorem round_exists (u N : ℤ) (hN : 0 < N) : ∃ q : ℤ, 4 * (u - N * q) ^ 2 ≤ N ^ 2 := by
  refine ⟨(2 * u + N) / (2 * N), ?_⟩
  have h1 := Int.emod_add_mul_ediv (2 * u + N) (2 * N)
  have h2 := Int.emod_nonneg (2 * u + N) (by omega : 2 * N ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * u + N) (by omega : 0 < 2 * N)
  nlinarith

theorem div_exists (a b : R) (hb : b ≠ 0) : ∃ q : R, (a - b * q).norm < b.norm := by
  have hN := norm_pos hb
  obtain ⟨q1, h1⟩ := round_exists (a * star b).re b.norm hN
  obtain ⟨q2, h2⟩ := round_exists (a * star b).im b.norm hN
  refine ⟨⟨q1, q2⟩, ?_⟩
  have e : (a - b * ⟨q1, q2⟩) * star b = a * star b - (b.norm : R) * ⟨q1, q2⟩ := by grind [Zsqrtd.norm_eq_mul_conj]
  have hs : (star b).norm = b.norm := by simp [norm']
  have h : (a - b * ⟨q1, q2⟩).norm * b.norm =
      ((a * star b).re - b.norm * q1) ^ 2 + 2 * ((a * star b).im - b.norm * q2) ^ 2 := by
    rw [← hs, ← Zsqrtd.norm_mul, hs, e, norm']
    simp
  nlinarith

theorem pid : IsPrincipalIdealRing R := by
  refine ⟨fun I => ?_⟩
  by_cases h0 : ∃ x ∈ I, x ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ x.norm.natAbs = n := by
      obtain ⟨x, hx, hx0⟩ := h0
      exact ⟨_, x, hx, hx0, rfl⟩
    classical
    obtain ⟨b, hb, hb0, hbn⟩ := Nat.find_spec hex
    refine ⟨b, le_antisymm (fun a ha => ?_) ?_⟩
    · obtain ⟨q, hq⟩ := div_exists a b hb0
      have hmem : a - b * q ∈ I := I.sub_mem ha (I.mul_mem_right q hb)
      have hz : a - b * q = 0 := by
        by_contra hne
        have hmin := Nat.find_min' hex ⟨_, hmem, hne, rfl⟩
        have := norm_pos hne
        have := norm_pos hb0
        omega
      exact Submodule.mem_span_singleton.mpr ⟨q, by rw [smul_eq_mul, mul_comm]; exact (sub_eq_zero.mp hz).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem b I).mpr hb
  · push Not at h0
    refine ⟨0, le_antisymm (fun a ha => ?_) (by simp)⟩
    rw [h0 a ha]
    exact Submodule.zero_mem _

theorem root {k y : ℤ} {p : ℕ} (hp : p % 2 = 1) (h : y ^ p = 2 * k ^ 2 + 1) :
    ∃ w : R, w ^ p = ⟨1, k⟩ := by
  have := dom
  have := pid
  have hprod : (⟨1, k⟩ : R) * ⟨1, -k⟩ = (y : R) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
  have hcop : IsCoprime (⟨1, k⟩ : R) ⟨1, -k⟩ := by
    refine ⟨⟨1 - k ^ 2, -k⟩, ⟨-k ^ 2, 0⟩, ?_⟩
    ext <;> simp <;> ring
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hu : ((u : Rˣ) : R).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
  rw [norm'] at hu
  have him : (u : R).im = 0 := by nlinarith
  have hre : (u : R).re = 1 ∨ (u : R).re = -1 := by aesop
  have hodd : Odd p := Nat.odd_iff.mpr hp
  rcases hre with hre | hre
  · refine ⟨d, ?_⟩
    rw [← hd, show (u : R) = 1 from Zsqrtd.ext hre him, mul_one]
  · refine ⟨-d, ?_⟩
    rw [hodd.neg_pow, ← hd, show (u : R) = -1 from Zsqrtd.ext (by simpa using hre) (by simpa using him)]
    ring

/-- `a` divides the real part of an odd power of `a + b √-2`. -/
theorem dvd_re (w : R) (t : ℕ) : w.re ∣ ((w ^ 2) ^ t).im := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    refine dvd_add (Dvd.dvd.mul_left ⟨2 * w.im, ?_⟩ _) (Dvd.dvd.mul_right ih _)
    rw [pow_two, Zsqrtd.im_mul]
    ring

theorem base (c : ℤ) (t : ℕ) : ∃ r i : ℤ, ((⟨1, c⟩ : R) ^ 2) ^ t = ⟨1 + 2 * c ^ 2 * r, 2 * c * i⟩ ∧
    r % 2 = t % 2 ∧ i % 2 = t % 2 := by
  induction t with
  | zero => exact ⟨0, 0, by ext <;> simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨r, i, h, hr, hi⟩ := ih
    refine ⟨r - 1 - 2 * (c ^ 2 * r) - 4 * i, i + 1 + 2 * (c ^ 2 * r) - 2 * (c ^ 2 * i), ?_, ?_, ?_⟩
    · rw [pow_succ, h]
      ext <;> simp [pow_two] <;> ring
    · push_cast; omega
    · push_cast; omega

theorem lift (c : ℤ) (hc : c % 2 = 0) (e m : ℕ) (hm : m % 2 = 1) : ∃ E r i : ℤ, E ≠ 0 ∧ r % 2 = 1 ∧ i % 2 = 1 ∧
    ((⟨1, c⟩ : R) ^ 2) ^ (2 ^ e * m) = ⟨1 + 2 * c ^ 2 * E * r, 2 * c * E * i⟩ := by
  induction e with
  | zero =>
    obtain ⟨r, i, h, hr, hi⟩ := base c m
    refine ⟨1, r, i, one_ne_zero, by omega, by omega, ?_⟩
    simp [h]
  | succ e ih =>
    obtain ⟨E, r, i, hE, hr, hi, h⟩ := ih
    obtain ⟨f, rfl⟩ : ∃ f, c = 2 * f := ⟨c / 2, by omega⟩
    refine ⟨2 * E, r + 2 * (2 * (E * f ^ 2 * r ^ 2)) - 2 * (E * i ^ 2), i * (1 + 2 * ((2 * f) ^ 2 * E * r)), by omega, by omega, ?_, ?_⟩
    · grind
    · rw [show 2 ^ (e + 1) * m = (2 ^ e * m) * 2 by ring, pow_mul, h]
      ext <;> simp [pow_two] <;> ring

theorem final {c k : ℤ} {t : ℕ} (ht : 0 < t) (hk : k % 2 = 0) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : (⟨1, c⟩ : R) * ((⟨1, c⟩ : R) ^ 2) ^ t = ⟨s, s * k⟩) : c = 0 := by
  obtain ⟨r0, i0, h0, -, -⟩ := base c t
  have hc : c % 2 = 0 := by
    have hi := congrArg Zsqrtd.im h
    rw [h0] at hi
    simp at hi
    grind
  obtain ⟨e, m, hm, rfl⟩ : ∃ e m : ℕ, m % 2 = 1 ∧ t = 2 ^ e * m := by
    obtain ⟨e, m, hm, ht'⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t ≠ 0)
    grind
  obtain ⟨E, r, i, hE, hr, hi, hw⟩ := lift c hc e m hm
  have hre := congrArg Zsqrtd.re h
  rw [hw] at hre
  simp at hre
  by_contra hc0
  rcases hs with rfl | rfl
  · have h1 : (2 * c ^ 2 * E) * (r - 2 * i) = 0 := by linarith
    have h2 : 2 * c ^ 2 * E ≠ 0 := by positivity
    have := (mul_eq_zero.mp h1).resolve_left h2
    omega
  · obtain ⟨f, rfl⟩ : ∃ f, c = 2 * f := ⟨c / 2, by omega⟩
    have : 2 * (2 * (2 * (f ^ 2 * E * (r - 2 * i)))) = -2 := by linarith
    omega

end OMA.P_a117547_even

open OMA.P_a117547_even in
theorem sol_h1 : OMA.R_oeis_a117547_R1.H1 := by
  intro k y p hp hp2 hk h
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨w, hw⟩ := root (k := k) (y := y) hodd (by exact_mod_cast h)
  obtain ⟨t, rfl⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
  have hsplit : w * (w ^ 2) ^ t = ⟨1, (k : ℤ)⟩ := by rw [← hw, ← pow_mul, pow_succ, mul_comm]
  have ha : w.re ∣ 1 := by
    have hre := congrArg Zsqrtd.re hsplit
    rw [Zsqrtd.re_mul] at hre
    simp only at hre
    rw [← hre]
    exact dvd_add (Dvd.intro _ rfl) (Dvd.dvd.mul_left (dvd_re w t) _)
  have hs : w.re = 1 ∨ w.re = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one ha)
  have hsq : w.re * w.re = 1 := by grind
  have hfac : w = (w.re : R) * ⟨1, w.re * w.im⟩ := by aesop
  have hc : w.re * w.im = 0 := by
    refine final (t := t) (k := k) (by omega) (by omega) hs ?_
    have hsqR : (w.re : R) * (w.re : R) = 1 := by rw [← Int.cast_mul, hsq]; simp
    have h1 : w ^ 2 = (⟨1, w.re * w.im⟩ : R) ^ 2 := by grind
    have h2 : (w.re : R) * (w * (w ^ 2) ^ t) = (⟨1, w.re * w.im⟩ : R) * ((⟨1, w.re * w.im⟩ : R) ^ 2) ^ t := by grind
    rw [← h2, hsplit]
    simp
  have him : w.im = 0 := by grind
  have hw' : w = (w.re : R) := by ext <;> simp [him]
  have e : ((w.re : ℤ) : R) ^ (2 * t + 1) = ⟨1, (k : ℤ)⟩ := by grind
  rw [← Int.cast_pow] at e
  have e' := congrArg Zsqrtd.im e
  rw [Zsqrtd.im_intCast] at e'
  grind



/-
Nagell's equation `2 k^2 + 1 = y^p` for `k` odd and `p` a prime with `p % 4 = 1`: only `k = 11`.

The result is classical (T. Nagell; it is also covered by Ljunggren's theorem on
`(x^n - 1)/(x - 1) = q^2`). The proof below is elementary:
* with `Q n = 1 + y + ... + y^(n-1)`, `(y - 1)/2 * Q p = k^2`; a Jacobi symbol computation
  (`J(Q n | Q m) = 1` for odd coprime `m, n` when `y % 4 = 3`) gives `Q p = q^2`;
* then `(X, q)` with `X = y^((p-1)/2)` solves `y X^2 - (y-1) q^2 = 1`, whose solutions form one
  sequence; a Störmer type divisibility argument leaves only `y = 3^a`;
* for `y = 3^a`, the sequence modulo `459 = 27 * 17` finishes.
-/

namespace OMA.Nagell

def Q (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => y * Q y n + 1

lemma Q_add (y a b : ℕ) : Q y (a + b) = Q y a + y ^ a * Q y b := by
  induction a with
  | zero => simp [Q]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring]
    simp only [Q, ih]
    ring

lemma Q_mul (y n : ℕ) : (y + 1 - 1) * Q (y + 1) n + 1 = (y + 1) ^ n := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    simp only [Q, Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ← ih]; ring

lemma Q_mod4 (y : ℕ) (hy : y % 4 = 3) (j : ℕ) : Q y (2 * j + 1) % 4 = 1 := by
  induction j with
  | zero => simp [Q]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring]
    rw [Q, Q]
    simp [Nat.add_mod, Nat.mul_mod, hy, ih]

lemma J_y (y : ℕ) (hy : y % 4 = 3) (j : ℕ) : jacobiSym (y : ℤ) (Q y (2 * j + 1)) = 1 := by
  have hodd : Odd y := by grind
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (Q_mod4 y hy j) hodd]
  have h : ((Q y (2 * j + 1) : ℕ) : ℤ) % (y : ℤ) = (1 : ℤ) % (y : ℤ) := by simp [Q]
  rw [jacobiSym.mod_left' h, jacobiSym.one_left]

lemma J_core (y : ℕ) (hy : y % 4 = 3) : ∀ N m n : ℕ, m + n ≤ N → m % 2 = 1 → n % 2 = 1 →
    m.Coprime n → jacobiSym (Q y n : ℤ) (Q y m) = 1 := by
  intro N
  induction N with
  | zero => intro m n h hm hn; omega
  | succ N ih =>
    have core : ∀ m n : ℕ, m + n ≤ N + 1 → m % 2 = 1 → n % 2 = 1 → m < n →
        m.Coprime n → jacobiSym (Q y n : ℤ) (Q y m) = 1 := by
      intro m n h hm hn hlt hc
      obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      have hJy : jacobiSym (y : ℤ) (Q y m) = 1 := by rw [hj]; exact J_y y hy j
      have hm4 : Q y m % 4 = 1 := by rw [hj]; exact Q_mod4 y hy j
      have h2m : Q y (m + m) = Q y m + y ^ m * Q y m := Q_add y m m
      by_cases h2 : m + m ≤ n
      · obtain ⟨r, rfl⟩ : ∃ r, n = (m + m) + r := ⟨n - (m + m), by omega⟩
        have e : ((Q y (m + m + r) : ℕ) : ℤ) % (Q y m : ℤ)
            = ((y : ℤ) ^ (m + m) * (Q y r : ℤ)) % (Q y m : ℤ) := by
          apply Int.ModEq.symm
          apply (Int.modEq_iff_dvd).2
          refine ⟨1 + (y : ℤ) ^ m, ?_⟩
          rw [Q_add, h2m]; push_cast; ring
        rw [jacobiSym.mod_left' e, jacobiSym.mul_left, jacobiSym.pow_left, hJy, one_pow, one_mul]
        apply ih m r (by omega) hm (by omega)
        have : m.Coprime (r + 2 * m) := by grind
        simpa using this
      · obtain ⟨r, hr⟩ : ∃ r, m + m = n + r := ⟨m + m - n, by omega⟩
        have e : ((Q y n : ℕ) : ℤ) % (Q y m : ℤ)
            = (-1 * ((y : ℤ) ^ n * (Q y r : ℤ))) % (Q y m : ℤ) := by
          apply Int.ModEq.symm
          apply (Int.modEq_iff_dvd).2
          refine ⟨1 + (y : ℤ) ^ m, ?_⟩
          have h3 := Q_add y n r
          rw [← hr, h2m] at h3
          have h4 : ((Q y m + y ^ m * Q y m : ℕ) : ℤ) = ((Q y n + y ^ n * Q y r : ℕ) : ℤ) := by omega
          push_cast at h4
          linear_combination -h4
        have hneg : jacobiSym (-1) (Q y m) = 1 := by
          have ho : Odd (Q y m) := by grind
          rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four hm4]
        rw [jacobiSym.mod_left' e, jacobiSym.mul_left, hneg, one_mul,
          jacobiSym.mul_left, jacobiSym.pow_left, hJy, one_pow, one_mul]
        apply ih m r (by omega) hm (by omega)
        have hd : m.gcd r ∣ n := by
          have h5 : m.gcd r ∣ n + r := by
            rw [← hr]; exact (Nat.dvd_add (Nat.gcd_dvd_left m r) (Nat.gcd_dvd_left m r))
          exact (Nat.dvd_add_left (Nat.gcd_dvd_right m r)).1 h5
        have h6 : m.gcd r ∣ m.gcd n := Nat.dvd_gcd (Nat.gcd_dvd_left m r) hd
        rw [hc] at h6
        exact Nat.dvd_one.1 h6
    intro m n h hm hn hc
    rcases lt_trichotomy m n with hl | he | hg
    · exact core m n h hm hn hl hc
    · simp_all [Q]
    · obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      obtain ⟨i, hi⟩ : ∃ i, n = 2 * i + 1 := ⟨n / 2, by omega⟩
      have hn4 : Q y n % 4 = 1 := by rw [hi]; exact Q_mod4 y hy i
      have hm4 : Q y m % 4 = 1 := by rw [hj]; exact Q_mod4 y hy j
      have ho : Odd (Q y m) := by grind
      rw [jacobiSym.quadratic_reciprocity_one_mod_four hn4 ho]
      exact core n m (by omega) hn hm hg hc.symm

/-- Solutions of `(z+1) X^2 - z W^2 = 1`. -/
def st (z : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((2 * z + 1) * (st z n).1 + 2 * z * (st z n).2,
      (2 * z + 1) * (st z n).2 + 2 * (z + 1) * (st z n).1)

lemma descent (z : ℕ) (hz : 0 < z) : ∀ N W X : ℕ, W ≤ N →
    (z + 1) * X ^ 2 = z * W ^ 2 + 1 → ∃ n, st z n = (X, W) := by
  intro N
  induction N with
  | zero =>
    intro W X hW h
    have : W = 0 := by omega
    subst this
    have h1 : z + 1 ∣ 1 := ⟨X ^ 2, by simpa using h.symm⟩
    have := Nat.le_of_dvd one_pos h1
    omega
  | succ N ih =>
    intro W X hW h
    rcases Nat.lt_or_ge W 2 with hW2 | hW2
    · have h01 : W = 0 ∨ W = 1 := by omega
      rcases h01 with rfl | rfl
      · exact ih 0 X (by omega) h
      · refine ⟨0, ?_⟩
        have hx : X ^ 2 = 1 := by aesop
        have : X = 1 := by simpa using hx
        simp [st, this]
    · have hI : ((z : ℤ) + 1) * X ^ 2 = z * W ^ 2 + 1 := by exact_mod_cast h
      have hXW : (X : ℤ) < W := by
        by_contra hc
        push Not at hc
        have : (W : ℤ) ^ 2 ≤ X ^ 2 := by nlinarith
        nlinarith
      have hx1 : 2 * (z : ℤ) * W < (2 * z + 1) * X := by nlinarith
      have hw1 : 2 * ((z : ℤ) + 1) * X < (2 * z + 1) * W := by nlinarith
      obtain ⟨X', hX'⟩ : ∃ X' : ℕ, (X' : ℤ) = (2 * z + 1) * X - 2 * z * W :=
        ⟨((2 * (z : ℤ) + 1) * X - 2 * z * W).toNat, Int.toNat_of_nonneg (by linarith)⟩
      obtain ⟨W', hW'⟩ : ∃ W' : ℕ, (W' : ℤ) = (2 * z + 1) * W - 2 * (z + 1) * X :=
        ⟨((2 * (z : ℤ) + 1) * W - 2 * (z + 1) * X).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have hlt : (W' : ℤ) < W := by rw [hW']; linarith
      have heq : ((z : ℤ) + 1) * X' ^ 2 = z * W' ^ 2 + 1 := by grind
      obtain ⟨n, hn⟩ := ih W' X' (by omega) (by exact_mod_cast heq)
      refine ⟨n + 1, ?_⟩
      simp only [st, hn]
      ext
      · zify; rw [hX', hW']; ring
      · zify; rw [hX', hW']; ring

lemma st_real (z n : ℕ) (a b : ℝ) (ha : a ^ 2 = z + 1) (hb : b ^ 2 = z) :
    a * (st z n).1 + b * (st z n).2 = (a + b) ^ (2 * n + 1) ∧
    a * (st z n).1 - b * (st z n).2 = (a - b) ^ (2 * n + 1) := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add _ (2 * n + 1) 2, pow_add _ (2 * n + 1) 2,
      ← h1, ← h2]
    simp only [st]; push_cast
    generalize ((st z n).1 : ℝ) = x
    generalize ((st z n).2 : ℝ) = w
    have hz : (z : ℝ) = b ^ 2 := hb.symm
    have ha' : a ^ 2 = b ^ 2 + 1 := by rw [ha, hb]
    rw [hz]
    have ha3 : a ^ 3 = a * (b ^ 2 + 1) := by rw [← ha']; ring
    constructor
    · ring_nf; rw [ha3, ha']; ring
    · ring_nf; rw [ha3, ha']; ring

lemma sum_pairs (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k), f m = ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

lemma st_sum (z n : ℕ) : (st z n).1 =
    ∑ i ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * i + 1) * (z + 1) ^ i * z ^ (n - i) := by
  set a := Real.sqrt ((z : ℝ) + 1) with hadef
  set b := Real.sqrt (z : ℝ) with hbdef
  have ha : a ^ 2 = z + 1 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = z := Real.sq_sqrt (by positivity)
  obtain ⟨h1, h2⟩ := st_real z n a b ha hb
  have h3 : (a - b) ^ (2 * n + 1) = - (-a + b) ^ (2 * n + 1) := by
    rw [← Odd.neg_pow ⟨n, rfl⟩]; congr 1; ring
  have h4 : 2 * a * (st z n).1 = (a + b) ^ (2 * n + 1) - (-a + b) ^ (2 * n + 1) := by grind
  have h5 : (a + b) ^ (2 * n + 1) - (-a + b) ^ (2 * n + 1) = 2 * a *
      ∑ i ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * i + 1) : ℝ) * (z + 1) ^ i * z ^ (n - i) := by
    rw [add_pow, add_pow, ← Finset.sum_sub_distrib, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      sum_pairs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have e1 : (-a) ^ (2 * i) = a ^ (2 * i) := Even.neg_pow ⟨i, by ring⟩ a
    have e2 : (-a) ^ (2 * i + 1) = - a ^ (2 * i + 1) := Odd.neg_pow ⟨i, rfl⟩ a
    rw [e1, e2, show 2 * n + 1 - (2 * i + 1) = 2 * (n - i) by omega, ← ha]
    have e3 : (z : ℝ) ^ (n - i) = b ^ (2 * (n - i)) := by rw [pow_mul, hb]
    rw [e3]; ring
  have h6 := h4.trans h5
  have h7 := mul_left_cancel₀ (by positivity) h6
  exact_mod_cast h7

lemma key_dvd (z n e r : ℕ) (hr : r.Prime) (hr5 : 5 ≤ r) (hrz : r ∣ z + 1)
    (hX : r ^ e ∣ (st z n).1) : ∀ f ≤ e, r ^ f ∣ 2 * n + 1 := by
  intro f
  induction f with
  | zero => simp
  | succ f ih =>
    intro hf
    have hcz : r.Coprime z := by
      rw [hr.coprime_iff_not_dvd]
      intro h
      have := (Nat.dvd_add_right h).1 hrz
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    have hX' : r ^ (f + 1) ∣ (st z n).1 := (pow_dvd_pow r hf).trans hX
    rw [st_sum, Finset.sum_range_succ'] at hX'
    have hterms : r ^ (f + 1) ∣ ∑ i ∈ Finset.range n,
        (2 * n + 1).choose (2 * (i + 1) + 1) * (z + 1) ^ (i + 1) * z ^ (n - (i + 1)) := by
      apply Finset.dvd_sum
      intro i _
      apply Dvd.dvd.mul_right
      have hid : (2 * n + 1) * (2 * n).choose (2 * (i + 1)) =
          (2 * n + 1).choose (2 * (i + 1) + 1) * (2 * (i + 1) + 1) :=
        Nat.add_one_mul_choose_eq (2 * n) (2 * (i + 1))
      set C := (2 * n + 1).choose (2 * (i + 1) + 1)
      obtain ⟨s, u, hu, hsu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
        (show 2 * (i + 1) + 1 ≠ 0 by omega) r hr.ne_one
      have hs : s < i + 1 := by
        have hupos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
        have h1 : r ^ s ≤ 2 * (i + 1) + 1 := by nlinarith
        have h2 : ∀ j : ℕ, 2 * (j + 1) + 1 < 5 ^ (j + 1) := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ih => rw [pow_succ]; omega
        have h3 : 5 ^ s ≤ r ^ s := Nat.pow_le_pow_left hr5 s
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 5)).1
          (lt_of_le_of_lt (h3.trans h1) (h2 i))
      have h1 : r ^ f ∣ C * (r ^ s * u) := by grind
      have h2 : r ^ f ∣ C * r ^ s := by
        have hcu : (r ^ f).Coprime u := ((hr.coprime_iff_not_dvd).2 hu).pow_left f
        apply hcu.dvd_of_dvd_mul_right
        rw [mul_assoc]; exact h1
      have h3 : r ^ (f + 1) ∣ C * r ^ (s + 1) := by
        rw [pow_succ, pow_succ, ← mul_assoc]; exact Nat.mul_dvd_mul_right h2 r
      exact h3.trans (Nat.mul_dvd_mul_left C
        ((pow_dvd_pow r (by omega)).trans (pow_dvd_pow_of_dvd hrz _)))
    have h0 := (Nat.dvd_add_right hterms).1 hX'
    simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at h0
    exact ((hcz.pow_left _).pow_right _).dvd_of_dvd_mul_right h0

lemma st_ge (z n : ℕ) : (z + 1) ^ n ≤ (st z n).1 := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    simp only [st]
    rw [pow_succ]
    nlinarith [Nat.zero_le (2 * z * (st z n).2), Nat.zero_le (z * (st z n).1)]

/-- No prime `r ≥ 5` divides `y`. -/
lemma no_big (z n e r : ℕ) (hz : 0 < z) (he : 0 < e) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hrz : r ∣ z + 1) (hX : (st z n).1 = (z + 1) ^ e) : False := by
  have h1 : r ^ e ∣ 2 * n + 1 :=
    key_dvd z n e r hr hr5 hrz (hX ▸ pow_dvd_pow_of_dvd hrz e) e le_rfl
  have h2 := Nat.le_of_dvd (by omega) h1
  have h3 : n ≤ e := (Nat.pow_le_pow_iff_right (by omega : 1 < z + 1)).1 (hX ▸ st_ge z n)
  have h4 : ∀ j : ℕ, 2 * (j + 1) + 1 < 5 ^ (j + 1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; omega
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  have h5 := h4 j
  have h6 : 5 ^ (j + 1) ≤ r ^ (j + 1) := Nat.pow_le_pow_left hr5 _
  omega

lemma st2_period (n : ℕ) : (st 2 (n + 18)).1 % 459 = (st 2 n).1 % 459 ∧
    (st 2 (n + 18)).2 % 459 = (st 2 n).2 % 459 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 18 = (n + 18) + 1 by ring]
    obtain ⟨h1, h2⟩ := ih
    have e : ∀ m, st 2 (m + 1) = ((2 * 2 + 1) * (st 2 m).1 + 2 * 2 * (st 2 m).2,
      (2 * 2 + 1) * (st 2 m).2 + 2 * (2 + 1) * (st 2 m).1) := fun _ => rfl
    rw [e, e n]
    generalize st 2 (n + 18) = A at *
    generalize st 2 n = B at *
    dsimp only
    omega

lemma st2_17 (n : ℕ) (h : (st 2 n).1 % 27 = 0) : (st 2 n).1 % 17 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 18 with hn | hn
    · clear ih
      revert h; revert n; decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
      have := (st2_period m).1
      have := ih m (by omega) (by omega)
      omega

/-- `3^N = 2 k^2 + 1` with `N` odd, `N ≥ 5`. -/
lemma three_case (k M : ℕ) (hM : 2 ≤ M) (h : 3 ^ (2 * M + 1) = 2 * k ^ 2 + 1) : k = 11 := by
  have h1 : (2 + 1) * (3 ^ M) ^ 2 = 2 * k ^ 2 + 1 := by rw [← h]; ring
  obtain ⟨n, hn⟩ := descent 2 (by norm_num) k k (3 ^ M) le_rfl h1
  rcases Nat.lt_or_ge M 3 with hM3 | hM3
  · have : M = 2 := by omega
    subst this
    norm_num at h
    nlinarith
  · exfalso
    have h27 : (st 2 n).1 % 27 = 0 := by
      rw [hn]
      exact Nat.mod_eq_zero_of_dvd (show 3 ^ 3 ∣ 3 ^ M from pow_dvd_pow 3 hM3)
    have h17 := st2_17 n h27
    rw [hn] at h17
    have h2 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 17) (Nat.dvd_of_mod_eq_zero h17)
    norm_num at h2

lemma Q_modEq (y u : ℕ) (hu : y ≡ 1 [MOD u]) (n : ℕ) : Q y n ≡ n [MOD u] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Q]
    have := (hu.mul ih).add_right 1
    simpa using this

lemma sq_cop (a b c : ℕ) (hc : a.gcd b = 1) (h : a * b = c ^ 2) : ∃ d, a = d ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc) h

/-- `u * q = k^2` with `gcd u q ∣ p` prime. -/
lemma split (u q k p : ℕ) (hp : p.Prime) (hk : 0 < k) (h : u * q = k ^ 2) (hg : u.gcd q ∣ p) :
    (∃ c, q = c ^ 2) ∨ (p ∣ u ∧ ∃ c, q = p * c ^ 2) := by
  rcases (Nat.dvd_prime hp).1 hg with h1 | h1
  · left
    exact sq_cop _ _ _ ((Nat.gcd_comm _ _).trans h1) (by rw [mul_comm]; exact h)
  · right
    have hpu : p ∣ u := h1 ▸ Nat.gcd_dvd_left u q
    have hpq : p ∣ q := h1 ▸ Nat.gcd_dvd_right u q
    refine ⟨hpu, ?_⟩
    obtain ⟨u', rfl⟩ := hpu
    obtain ⟨q', rfl⟩ := hpq
    have hpk : p ∣ k := hp.dvd_of_dvd_pow (n := 2) (h ▸ Dvd.dvd.mul_right (Dvd.intro _ rfl) _)
    obtain ⟨k', rfl⟩ := hpk
    have hc : u'.gcd q' = 1 := by
      rw [Nat.gcd_mul_left] at h1
      nlinarith
    have h2 : u' * q' = k' ^ 2 := by nlinarith
    obtain ⟨c, hc'⟩ := sq_cop _ _ _ ((Nat.gcd_comm _ _).trans hc) (by rw [mul_comm]; exact h2)
    exact ⟨c, by rw [hc']⟩

/-- The case `Q p = p c^2` is impossible. -/
lemma no_p (y p u c : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hy : y % 4 = 3) (hu : y = 2 * u + 1)
    (hpu : p ∣ u) (hq : Q y p = p * c ^ 2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨m, hm2, hma⟩ : ∃ m : ℕ, m % 2 = 1 ∧ ((m : ℕ) : ZMod p) = a := by
    rcases Nat.mod_two_eq_zero_or_one a.val with h | h
    · exact ⟨a.val + p, by omega, by simp⟩
    · exact ⟨a.val, h, by simp⟩
  have hcop : m.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    apply ha
    rw [← hma, (ZMod.natCast_eq_zero_iff m p).2 hd]
    simp
  have hJ := J_core y hy (m + p) m p le_rfl hm2 (by omega) hcop
  obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  have hm4 : Q y m % 4 = 1 := by rw [hj]; exact Q_mod4 y hy j
  have ho : Odd (Q y m) := by grind
  rw [hq] at hJ
  push_cast at hJ
  rw [jacobiSym.mul_left, jacobiSym.quadratic_reciprocity_one_mod_four hp4 ho] at hJ
  have hmod : ((Q y m : ℕ) : ℤ) % (p : ℤ) = (m : ℤ) % (p : ℤ) := by
    have h1 : y ≡ 1 [MOD p] := by simp_all [Dvd.dvd.mul_left]
    exact_mod_cast Q_modEq y p h1 m
  rw [jacobiSym.mod_left' hmod] at hJ
  have hneg : jacobiSym (m : ℤ) p = -1 := by simp_all [ZMod.nonsquare_iff_jacobiSym_eq_neg_one.2]
  rw [hneg, jacobiSym.pow_left] at hJ
  nlinarith [sq_nonneg (jacobiSym (c : ℤ) (Q y m))]

lemma final (k y p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hk : k % 2 = 1)
    (h : y ^ p = 2 * k ^ 2 + 1) : k = 11 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨e, rfl⟩ : ∃ e, p = 2 * e + 1 := ⟨p / 2, by omega⟩
  have hyo : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h0
    · exfalso
      have : (y ^ (2 * e + 1)) % 2 = 0 := by simp [Nat.pow_mod, h0]
      omega
    · exact h0
  have hk8 : k ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h' : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
    grind
  have hy8sq : y ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h' : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    grind
  have hy8 : y % 8 = 3 := by
    have h1 : y ^ (2 * e + 1) % 8 = y % 8 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hy8sq]; simp
    omega
  obtain ⟨u, rfl⟩ : ∃ u, y = 2 * u + 1 := ⟨y / 2, by omega⟩
  have hk0 : 0 < k := by omega
  have hQ : 2 * u * Q (2 * u + 1) (2 * e + 1) + 1 = (2 * u + 1) ^ (2 * e + 1) := by
    have := Q_mul (2 * u) (2 * e + 1)
    grind
  have huQ : u * Q (2 * u + 1) (2 * e + 1) = k ^ 2 := by grind
  have hgcd : u.gcd (Q (2 * u + 1) (2 * e + 1)) ∣ 2 * e + 1 := by
    have hm : Q (2 * u + 1) (2 * e + 1) ≡ 2 * e + 1 [MOD u] := by
      apply Q_modEq
      simp
    exact (hm.dvd_iff (Nat.gcd_dvd_left _ _)).1 (Nat.gcd_dvd_right _ _)
  rcases split u _ k (2 * e + 1) hp hk0 huQ hgcd with ⟨c, hc⟩ | ⟨hpu, c, hc⟩
  swap
  · exact (no_p (2 * u + 1) (2 * e + 1) u c hp hp4 (by omega) rfl hpu hc).elim
  have hPell : (2 * u + 1) * ((2 * u + 1) ^ e) ^ 2 = 2 * u * c ^ 2 + 1 := by
    rw [← hc, hQ]; ring
  obtain ⟨n, hn⟩ := descent (2 * u) (by omega) c c _ le_rfl hPell
  have hX : (st (2 * u) n).1 = (2 * u + 1) ^ e := by rw [hn]
  have hpow : 2 * u + 1 = 3 ^ (2 * u + 1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd hdvd
    by_contra hd3
    have hd2 : d ≠ 2 := by rintro rfl; omega
    have hd4 : d ≠ 4 := by rintro rfl; revert hd; decide
    have := hd.two_le
    exact no_big (2 * u) n e d (by omega) (by omega) hd (by omega) hdvd hX
  set a := (2 * u + 1).primeFactorsList.length
  have hao : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
      rw [hb, pow_mul] at hpow
      have : (3 ^ 2) ^ b % 8 = 1 := by simp [Nat.pow_mod]
      omega
    · exact h0
  obtain ⟨b, hb⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
  rw [hpow, ← pow_mul, hb,
    show (2 * b + 1) * (2 * e + 1) = 2 * (b * (2 * e + 1) + e) + 1 by ring] at h
  exact three_case k _ (by have := Nat.zero_le (b * (2 * e + 1)); omega) h

end OMA.Nagell

theorem sol_h2 : OMA.R_oeis_a117547_R1.H2 := by
  intro k y p hp hp4 hk h
  exact OMA.Nagell.final k y p hp hp4 hk h



theorem OMA.solution : type_of% @OMA.S_oeis_a117547.main :=
  OMA.R_oeis_a117547_R1.main sol_h1 sol_h2
