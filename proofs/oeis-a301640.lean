import OMAStatements.S_oeis_a301640

/-!
Sun's counterexample `5884015571` to `n^2 = x^2 + 2 y^2 + 3 * 2^k`
(OEIS A301471 / A301640). Each remainder `n^2 - 3 * 2^k` is divisible to the
first power by a prime `≡ 5 or 7 (mod 8)`, hence is not of the form `x^2 + 2 y^2`.
-/

namespace SunSquare

def N : ℕ := 5884015571

private theorem checkLucas (p : ℕ) (a : ZMod p) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (ha : a ^ (p - 1) = 1)
    (hf : ∀ q ∈ factors, Nat.Prime q ∧ a ^ ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a ha
  intro q hq hdiv
  rw [← hprod] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hf r hr).1).mp hqr
  exact (hf q hr).2

private theorem p55966901 : Nat.Prime 55966901 := by
  apply checkLucas _ 2 [2, 2, 5, 5, 11, 83, 613] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · reduce_mod_char
      decide

private theorem p111933803 : Nat.Prime 111933803 := by
  apply checkLucas _ 2 [2, 55966901] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · constructor
    · norm_num
    · reduce_mod_char
      decide
  · constructor
    · exact p55966901
    · reduce_mod_char
      decide

private theorem p130201789 : Nat.Prime 130201789 := by
  apply checkLucas _ 2 [2, 2, 3, 71, 152819] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · reduce_mod_char
      decide

private theorem p551959 : Nat.Prime 551959 := by
  apply checkLucas _ 6 [2, 3, 11, 8363] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · reduce_mod_char
      decide

private theorem p4390281887 : Nat.Prime 4390281887 := by
  apply checkLucas _ 5 [2, 41, 97, 551959] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; exact p551959; reduce_mod_char; decide

private theorem p12238968167 : Nat.Prime 12238968167 := by
  apply checkLucas _ 5 [2, 47, 130201789] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; exact p130201789; reduce_mod_char; decide

private theorem p204391124279 : Nat.Prime 204391124279 := by
  apply checkLucas _ 11 [2, 11, 83, 111933803] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; norm_num; reduce_mod_char; decide
  · constructor; exact p111933803; reduce_mod_char; decide

private theorem p13067743052389 : Nat.Prime 13067743052389 := by
  apply checkLucas _ 2 [2, 2, 3, 1493, 10883, 67021] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · reduce_mod_char
      decide

private theorem jacobi_neg_two {p : ℕ} (_hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7) :
    jacobiSym (-2) p = -1 := by
  have hodd : Odd p := by
    rw [Nat.odd_iff]
    rcases h8 with h | h <;> omega
  rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight]
  have h2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  rcases h8 with h | h <;> simp [h, h2]

/-- At a prime where `-2` is a nonsquare, a zero of `x^2 + 2 y^2` has both coordinates zero. -/
theorem bad_norm {p m : ℕ} (hp : p.Prime) (hj : jacobiSym (-2) p = -1)
    (hp1 : p ∣ m) (hp2 : ¬ p ^ 2 ∣ m) (x y : ℕ) : x ^ 2 + 2 * y ^ 2 ≠ m := by
  rintro rfl
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).2 hp1
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hne]
      linear_combination -h
    exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj (by simpa using hs)
  have hx : (x : ZMod p) = 0 := by simpa [hy] using h
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hx
  obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hy
  apply hp2
  exact ⟨u ^ 2 + 2 * v ^ 2, by rw [hu, hv]; ring⟩

private def small : List ℕ := [5, 13, 23, 37, 47, 53, 61, 71, 109, 181, 277, 311, 373, 389, 701, 797, 853, 1061, 1093, 1117, 1213, 6053, 8293, 15287, 18661, 19853, 23869, 36781, 43319, 51239, 57269, 60029, 91583, 112621, 229309, 233183, 317591]

private theorem small_ok {q : ℕ} (hq : q ∈ small) :
    q.Prime ∧ jacobiSym (-2) q = -1 := by
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def wits : List ℕ := [277, 5, 13, 23, 91583, 5, 23869, 53, 43319, 5, 229309, 797, 47, 5, 13, 71, 13067743052389, 51239, 112621, 19853, 37, 5, 18661, 60029, 233183, 5, 13, 6053, 1117, 5, 15287, 1061, 853, 5, 1213, 47, 23, 57269, 13, 12238968167, 1093, 5, 181, 204391124279, 61, 5, 36781, 23, 109, 5, 13, 389, 311, 5, 373, 317591, 37, 701, 23, 53, 8293, 5, 13, 4390281887]

def wit (k : ℕ) : ℕ := wits.getD k 0

set_option maxHeartbeats 0 in
private theorem finite_check : ∀ k : Fin 64,
    wit k.val ∣ N * N - 3 * 2 ^ k.val ∧ ¬ wit k.val ^ 2 ∣ N * N - 3 * 2 ^ k.val := by
  unfold wit wits N
  decide +kernel

private theorem wit_obstruction (k : Fin 64) :
    (wit k.val).Prime ∧ jacobiSym (-2) (wit k.val) = -1 := by
  fin_cases k
  all_goals first
    | exact small_ok (by decide)
    | exact ⟨p13067743052389, jacobi_neg_two p13067743052389 (by decide)⟩
    | exact ⟨p12238968167, jacobi_neg_two p12238968167 (by decide)⟩
    | exact ⟨p204391124279, jacobi_neg_two p204391124279 (by decide)⟩
    | exact ⟨p4390281887, jacobi_neg_two p4390281887 (by decide)⟩

theorem no_form (k : ℕ) (hk : k < 64) (x y : ℕ)
    (he : x ^ 2 + 2 * y ^ 2 = N * N - 3 * 2 ^ k) : False := by
  have hdiv := finite_check ⟨k, hk⟩
  have hprime := wit_obstruction ⟨k, hk⟩
  exact bad_norm hprime.1 hprime.2 hdiv.1 hdiv.2 x y he

end SunSquare

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301640.main) := by
  intro h
  obtain ⟨k, hrep, _⟩ := h.1 SunSquare.N (by decide)
  rw [OMA.S_oeis_a301640.Rep] at hrep
  obtain ⟨x, y, he⟩ := hrep
  have hk : k < 64 := by
    by_contra! hk
    have hpow : (2 : ℤ) ^ 64 ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by decide) hk
    have hN : (SunSquare.N : ℤ) ^ 2 < 3 * (2 : ℤ) ^ 64 := by
      unfold SunSquare.N
      decide
    have hmul : 3 * (2 : ℤ) ^ 64 ≤ 3 * (2 : ℤ) ^ k :=
      mul_le_mul_of_nonneg_left hpow (by decide)
    have hneg : (SunSquare.N : ℤ) ^ 2 - 3 * (2 : ℤ) ^ k < 0 := by linarith
    have hnn : 0 ≤ x ^ 2 + 2 * y ^ 2 := by positivity
    linarith [he]
  have hnn : 0 ≤ x ^ 2 + 2 * y ^ 2 := by positivity
  have hleZ : 3 * (2 : ℤ) ^ k ≤ (SunSquare.N : ℤ) ^ 2 := by linarith [he]
  have hx : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
  have hy : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
  have hflip : x ^ 2 + 2 * y ^ 2 = (SunSquare.N : ℤ) ^ 2 - 3 * (2 : ℤ) ^ k := he.symm
  have heq : |x| ^ 2 + 2 * |y| ^ 2 = (SunSquare.N : ℤ) ^ 2 - 3 * (2 : ℤ) ^ k := by
    rw [← hx, ← hy] at hflip
    simpa [Int.natCast_natAbs] using hflip
  have hle : 3 * 2 ^ k ≤ SunSquare.N ^ 2 := by
    exact_mod_cast hleZ
  have heqN : x.natAbs ^ 2 + 2 * y.natAbs ^ 2 = SunSquare.N ^ 2 - 3 * 2 ^ k := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_sub hle]
    push_cast
    exact heq
  exact SunSquare.no_form k hk x.natAbs y.natAbs heqN
