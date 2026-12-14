import OMAStatements.S_oeis_a178307

-- Reduction oeis-a178307.R1 of A178307
-- Credit: @DevinWatson
-- Proves all weight-3 bases (A178307WeightThree), Mersenne bases 2^k - 1, and
-- difference-of-Mersenne bases 2^k - (2^a - 1) (Even k), reducing to odd weight >= 5.

namespace OMA.R_oeis_a178307_R1

def H1 : Prop :=
  ∀ b : ℕ, Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 1 →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

def H2 : Prop :=
  ∀ b : ℕ, Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 3 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1) →
    (¬ ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

namespace W3

/-! ## Binary Weight Mod 2 and Block Packing (`CarryBase`) -/

private def weight (x : ℕ) : ZMod 2 := ((Nat.digits 2 x).count 1 : ℕ)

theorem weight_zero : weight 0 = 0 := by simp [weight]

theorem weight_one : weight 1 = 1 := by simp [weight]

theorem weight_bit (b n : ℕ) (hb : b < 2) : weight (b + 2 * n) = weight n + (b : ZMod 2) := by
  by_cases h : b = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [weight_zero]
  · have hd : Nat.digits 2 (b + 2 * n) = b :: Nat.digits 2 n :=
      Nat.digits_add 2 (by norm_num) b n hb (by omega)
    unfold weight
    rw [hd, List.count_cons]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    all_goals simp

/-- Concatenation of non-overlapping binary blocks adds their weights mod 2. -/
theorem weight_concat (a x y : ℕ) (hx : x < 2 ^ a) :
    weight (x + 2 ^ a * y) = weight x + weight y := by
  induction a generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this
    simp [weight_zero]
  | succ a ih =>
    have hb : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hq : x / 2 < 2 ^ a := by
      rw [pow_succ] at hx
      omega
    have e1 : x + 2 ^ (a + 1) * y = x % 2 + 2 * (x / 2 + 2 ^ a * y) := by
      have : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
      omega
    have e2 : x % 2 + 2 * (x / 2) = x := Nat.mod_add_div x 2
    have h2 := weight_bit (x % 2) (x / 2) hb
    rw [e2] at h2
    rw [e1, weight_bit _ _ hb, ih _ hq, h2]
    ring

theorem weightShift (w t : ℕ) : weight (w * 2 ^ t) = weight w := by
  have h := weight_concat t 0 w (by positivity)
  rw [Nat.zero_add, weight_zero, zero_add] at h
  rw [Nat.mul_comm]
  exact h

/-- Block packing theorem: sums of shifted blocks `< 2^a` at distinct multiples of `a`
add weights mod 2 without carry interference. -/
theorem pack {ι : Type} [DecidableEq ι] (s : Finset ι) (f e : ι → ℕ) (a : ℕ)
    (hinj : Set.InjOn e s) (hf : ∀ p ∈ s, f p < 2 ^ a) :
    weight (∑ p ∈ s, f p * 2 ^ (a * e p)) = ∑ p ∈ s, weight (f p) := by
  induction s using Finset.strongInductionOn generalizing e with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp [weight_zero]
    obtain ⟨p, hpt, hmin'⟩ := t.exists_min_image e hne
    obtain ⟨s, hp, rfl⟩ : ∃ s, p ∉ s ∧ t = insert p s :=
      ⟨t.erase p, Finset.notMem_erase _ _, (Finset.insert_erase hpt).symm⟩
    have hmin : ∀ q ∈ s, e p ≤ e q := fun q hq => hmin' q (Finset.mem_insert_of_mem hq)
    have hlt : ∀ q ∈ s, e p < e q := by
      intro q hq
      refine lt_of_le_of_ne (hmin q hq) (fun h => ?_)
      have : p = q := hinj (by simp) (by simp [hq]) h
      exact hp (this ▸ hq)
    obtain ⟨e', he'⟩ : ∃ e' : ι → ℕ, ∀ q, e' q = e q - (e p + 1) := ⟨_, fun _ => rfl⟩
    have hinj' : Set.InjOn e' (s : Set ι) := by
      intro q hq r hr h
      have h1 := hlt q hq
      have h2 := hlt r hr
      rw [he', he'] at h
      exact hinj (by simp [Finset.mem_coe.1 hq]) (by simp [Finset.mem_coe.1 hr]) (by omega)
    have hf' : ∀ q ∈ s, f q < 2 ^ a := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hsum : ∑ q ∈ s, f q * 2 ^ (a * e q)
        = (2 ^ a * ∑ q ∈ s, f q * 2 ^ (a * e' q)) * 2 ^ (a * e p) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have h1 := hlt q hq
      have h2 : e q = e' q + 1 + e p := by rw [he']; omega
      have h3 : a * e q = a + a * e' q + a * e p := by rw [h2]; ring
      rw [h3, pow_add, pow_add]
      ring
    rw [Finset.sum_insert hp, Finset.sum_insert hp, hsum, ← add_mul, weightShift,
      weight_concat a _ _ (hf p (Finset.mem_insert_self _ _)),
      ih s (Finset.ssubset_insert hp) e' hinj' hf']

theorem sum_eq_count_one : ∀ n : ℕ, (Nat.digits 2 n).sum = (Nat.digits 2 n).count 1 := by
  intro n
  have : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.sum = l.count 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro h
      have ha : a < 2 := h a (by simp)
      rw [List.sum_cons, List.count_cons, ih (fun x hx => h x (by simp [hx]))]
      interval_cases a <;> simp [add_comm]
  exact this _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)

lemma weight_eq_zero_iff_even_sum (n : ℕ) :
    weight n = 0 ↔ Even (Nat.digits 2 n).sum := by
  unfold weight
  rw [← sum_eq_count_one, ZMod.natCast_eq_zero_iff_even]

lemma weight_eq_one_iff_odd_sum (n : ℕ) :
    weight n = 1 ↔ Odd (Nat.digits 2 n).sum := by
  rw [← Nat.not_even_iff_odd, ← weight_eq_zero_iff_even_sum]
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hcases (weight n) with h | h <;> simp [h]

/-! ## Fast Base-16 Structural-Recursion Kernel Evaluator for Concrete Bases -/

/-- Exact binary popcount mod 2 for a 4-bit nibble `< 16`. -/
private def popNibble (n : ℕ) : ZMod 2 :=
  match n with
  | 1 | 2 | 4 | 7 | 8 | 11 | 13 | 14 => 1
  | _ => 0

/-- Bit-by-bit fuel evaluator used only to certify the 16 nibble values. -/
private def popBitFuel : ℕ → ℕ → ZMod 2
  | 0, _ => 0
  | k + 1, n => popBitFuel k (n / 2) + ((n % 2 : ℕ) : ZMod 2)

lemma weight_eq_popBitFuel (k n : ℕ) (hn : n < 2 ^ k) : weight n = popBitFuel k n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this
    simp [weight_zero, popBitFuel]
  | succ k ih =>
    have hb : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hq : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    have hdecomp : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div n 2
    have hw := weight_bit (n % 2) (n / 2) hb
    rw [hdecomp] at hw
    rw [hw, ih (n / 2) hq]
    rfl

lemma weight_eq_popNibble (n : ℕ) (hn : n < 16) : weight n = popNibble n := by
  rw [weight_eq_popBitFuel 4 n (by omega)]
  interval_cases n <;> decide

/-- Base-16 structural-recursion binary weight mod 2 for numbers `< 16 ^ k` (depth `≤ 16`
for 64-bit integers, reducing cleanly in the Lean kernel with `decide` and zero `native_decide`). -/
private def popHex : ℕ → ℕ → ZMod 2
  | 0, _ => 0
  | k + 1, n => popHex k (n / 16) + popNibble (n % 16)

lemma weight_eq_popHex (k n : ℕ) (hn : n < 16 ^ k) : weight n = popHex k n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this
    simp [weight_zero, popHex]
  | succ k ih =>
    have hrem : n % 16 < 2 ^ 4 := by
      have := Nat.mod_lt n (by norm_num : 0 < 16)
      omega
    have hq : n / 16 < 16 ^ k := by
      rw [pow_succ] at hn
      omega
    have hdecomp : n % 16 + 2 ^ 4 * (n / 16) = n := by
      have := Nat.mod_add_div n 16
      omega
    have hw := weight_concat 4 (n % 16) (n / 16) hrem
    rw [hdecomp] at hw
    rw [hw, weight_eq_popNibble (n % 16) (by omega), ih (n / 16) hq, add_comm]
    rfl

lemma even_sum_of_popHex {n k : ℕ} (hn : n < 16 ^ k) (h0 : popHex k n = 0) :
    Even (Nat.digits 2 n).sum := by
  rw [← weight_eq_zero_iff_even_sum, weight_eq_popHex k n hn, h0]

lemma odd_sum_of_popHex {n k : ℕ} (hn : n < 16 ^ k) (h1 : popHex k n = 1) :
    Odd (Nat.digits 2 n).sum := by
  rw [← weight_eq_one_iff_odd_sum, weight_eq_popHex k n hn, h1]

/-! ## Exact Binary Weight-3 Decomposition -/

lemma digits_sum_eq_zero_iff (n : ℕ) : (Nat.digits 2 n).sum = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hne
    have hne_nil : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
    have hlast : (Nat.digits 2 n).getLast hne_nil ≠ 0 :=
      Nat.getLast_digit_ne_zero 2 hne
    have hmem : (Nat.digits 2 n).getLast hne_nil ∈ Nat.digits 2 n :=
      List.getLast_mem hne_nil
    have hle : (Nat.digits 2 n).getLast hne_nil ≤ (Nat.digits 2 n).sum :=
      List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
    omega
  · rintro rfl; simp

lemma digits_sum_eq_one_iff (n : ℕ) : (Nat.digits 2 n).sum = 1 → ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at h
    rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
    · have hq0 : q ≠ 0 := by omega
      have hd : Nat.digits 2 n = 0 :: Nat.digits 2 q := by
        rw [hq]
        simpa using Nat.digits_add 2 (by norm_num) 0 q (by norm_num) (Or.inr hq0)
      rw [hd, List.sum_cons, zero_add] at h
      obtain ⟨k, rfl⟩ := ih q (by omega) h
      exact ⟨k + 1, by rw [hq, pow_succ]; ring⟩
    · have hd : Nat.digits 2 n = 1 :: Nat.digits 2 q := by
        rw [hq, add_comm]
        exact Nat.digits_add 2 (by norm_num) 1 q (by norm_num) (Or.inl (by norm_num))
      rw [hd, List.sum_cons] at h
      have hq0 : (Nat.digits 2 q).sum = 0 := by omega
      have hqz : q = 0 := (digits_sum_eq_zero_iff q).mp hq0
      exact ⟨0, by omega⟩

lemma digits_sum_eq_two_iff (n : ℕ) :
    (Nat.digits 2 n).sum = 2 → ∃ a c : ℕ, a < c ∧ n = 2 ^ a + 2 ^ c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at h
    rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
    · have hq0 : q ≠ 0 := by omega
      have hd : Nat.digits 2 n = 0 :: Nat.digits 2 q := by
        rw [hq]
        simpa using Nat.digits_add 2 (by norm_num) 0 q (by norm_num) (Or.inr hq0)
      rw [hd, List.sum_cons, zero_add] at h
      obtain ⟨a, c, hac, rfl⟩ := ih q (by omega) h
      exact ⟨a + 1, c + 1, by omega, by rw [hq, pow_succ, pow_succ]; ring⟩
    · have hd : Nat.digits 2 n = 1 :: Nat.digits 2 q := by
        rw [hq, add_comm]
        exact Nat.digits_add 2 (by norm_num) 1 q (by norm_num) (Or.inl (by norm_num))
      rw [hd, List.sum_cons] at h
      have hq1 : (Nat.digits 2 q).sum = 1 := by omega
      obtain ⟨k, rfl⟩ := digits_sum_eq_one_iff q hq1
      exact ⟨0, k + 1, by omega, by rw [hq, pow_zero, pow_succ]; ring⟩

lemma odd_weight_three_decomp (b : ℕ) (hodd : Odd b) (h3 : (Nat.digits 2 b).sum = 3) :
    ∃ a c : ℕ, 0 < a ∧ a < c ∧ b = 1 + 2 ^ a + 2 ^ c := by
  obtain ⟨q, rfl⟩ := hodd
  have hd : Nat.digits 2 (2 * q + 1) = 1 :: Nat.digits 2 q := by
    rw [add_comm]
    exact Nat.digits_add 2 (by norm_num) 1 q (by norm_num) (Or.inl (by norm_num))
  rw [hd, List.sum_cons] at h3
  have hq2 : (Nat.digits 2 q).sum = 2 := by omega
  obtain ⟨a', c', hac, rfl⟩ := digits_sum_eq_two_iff q hq2
  refine ⟨a' + 1, c' + 1, by omega, by omega, ?_⟩
  rw [pow_succ, pow_succ]
  ring

lemma two_pow_mul_odd (b : ℕ) : b ≠ 0 → ∃ j c : ℕ, Odd c ∧ b = 2 ^ j * c := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro h0
    rcases Nat.even_or_odd' b with ⟨q, h | h⟩
    · obtain ⟨j, c, hc, hq⟩ := ih q (by omega) (by omega)
      exact ⟨j + 1, c, hc, by rw [h, hq, pow_succ]; ac_rfl⟩
    · exact ⟨0, b, ⟨q, h⟩, by simp⟩

/-! ## The Four Algebraic Regimes for `b = 1 + 2 ^ a + 2 ^ c` -/

/-- Generic regime: when `a ≠ 1`, `c ≠ a + 1`, and `c ≠ 2 * a - 1`, all six exponents
in `b ^ 2 = 1 + 2^(a+1) + 2^(2a) + 2^(c+1) + 2^(a+c+1) + 2^(2c)` are distinct,
giving `weight (b ^ 2) = 6 ≡ 0 (mod 2)`. -/
lemma generic_sq_even (a c : ℕ) (ha : 0 < a) (hac : a < c)
    (h1 : a ≠ 1) (h2 : c ≠ a + 1) (h3 : c ≠ 2 * a - 1) :
    Even (Nat.digits 2 ((1 + 2 ^ a + 2 ^ c) ^ 2)).sum := by
  rw [← weight_eq_zero_iff_even_sum]
  let e : Fin 6 → ℕ := fun i =>
    match i.val with
    | 0 => 0
    | 1 => a + 1
    | 2 => 2 * a
    | 3 => c + 1
    | 4 => a + c + 1
    | _ => 2 * c
  have hinj : Set.InjOn e (Finset.univ : Finset (Fin 6)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢ <;> omega
  have hexp : (1 + 2 ^ a + 2 ^ c) ^ 2 = ∑ p : Fin 6, 1 * 2 ^ (1 * e p) := by
    simp only [Fin.sum_univ_six, one_mul, e, Fin.val_zero, Fin.val_one, Fin.val_two]
    change (1 + 2 ^ a + 2 ^ c) ^ 2 =
      2 ^ 0 + 2 ^ (a + 1) + 2 ^ (2 * a) + 2 ^ (c + 1) + 2 ^ (a + c + 1) + 2 ^ (2 * c)
    have hpow1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    have hpow2 : 2 ^ (2 * a) = (2 ^ a) ^ 2 := by rw [mul_comm 2 a, pow_mul]
    have hpow3 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
    have hpow4 : 2 ^ (a + c + 1) = 2 * 2 ^ a * 2 ^ c := by
      rw [pow_succ, pow_add]; ring
    have hpow5 : 2 ^ (2 * c) = (2 ^ c) ^ 2 := by rw [mul_comm 2 c, pow_mul]
    rw [pow_zero, hpow1, hpow2, hpow3, hpow4, hpow5]
    ring
  rw [hexp, pack Finset.univ (fun _ => 1) e 1 hinj (fun _ _ => by norm_num)]
  simp only [Fin.sum_univ_six, weight_one]
  decide

/-- Family 1 (`a = 1`, `c ≥ 7`): `(3 + 2 ^ c) ^ 4` has non-overlapping blocks
`[81, 108, 54, 12, 1]` of total weight `3 + 4 + 4 + 2 + 1 = 14` (even). -/
lemma family1_pow4_even (c : ℕ) (hc : 7 ≤ c) :
    Even (Nat.digits 2 ((3 + 2 ^ c) ^ 4)).sum := by
  rw [← weight_eq_zero_iff_even_sum]
  let f : Fin 5 → ℕ := fun i =>
    match i.val with
    | 0 => 81
    | 1 => 108
    | 2 => 54
    | 3 => 12
    | _ => 1
  let e : Fin 5 → ℕ := fun i => i.val
  have h2c : 128 ≤ 2 ^ c := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have hf : ∀ p ∈ (Finset.univ : Finset (Fin 5)), f p < 2 ^ c := by
    intro p _
    fin_cases p <;> simp [f] <;> omega
  have hinj : Set.InjOn e (Finset.univ : Finset (Fin 5)) := by
    intro i _ j _ hij
    exact Fin.ext hij
  have hexp : (3 + 2 ^ c) ^ 4 = ∑ p : Fin 5, f p * 2 ^ (c * e p) := by
    rw [Fin.sum_univ_five]
    change (3 + 2 ^ c) ^ 4 =
      81 * 2 ^ (c * 0) + 108 * 2 ^ (c * 1) + 54 * 2 ^ (c * 2) + 12 * 2 ^ (c * 3) + 1 * 2 ^ (c * 4)
    have h0 : 2 ^ (c * 0) = 1 := by simp
    have h1 : 2 ^ (c * 1) = 2 ^ c := by simp
    have h2 : 2 ^ (c * 2) = (2 ^ c) ^ 2 := by rw [pow_mul]
    have h3 : 2 ^ (c * 3) = (2 ^ c) ^ 3 := by rw [pow_mul]
    have h4 : 2 ^ (c * 4) = (2 ^ c) ^ 4 := by rw [pow_mul]
    rw [h0, h1, h2, h3, h4]
    ring
  rw [hexp, pack Finset.univ f e c hinj hf, Fin.sum_univ_five]
  change weight 81 + weight 108 + weight 54 + weight 12 + weight 1 = 0
  rw [weight_eq_popHex 2 81 (by norm_num), weight_eq_popHex 2 108 (by norm_num),
      weight_eq_popHex 2 54 (by norm_num), weight_eq_popHex 2 12 (by norm_num),
      weight_eq_popHex 2 1 (by norm_num)]
  decide

/-- Family 2 (`c = a + 1`, `a ≥ 7`): `(1 + 3 * 2 ^ a) ^ 4` has non-overlapping blocks
`[1, 12, 54, 108, 81]` of total weight `1 + 2 + 4 + 4 + 3 = 14` (even). -/
lemma family2_pow4_even (a : ℕ) (ha : 7 ≤ a) :
    Even (Nat.digits 2 ((1 + 3 * 2 ^ a) ^ 4)).sum := by
  rw [← weight_eq_zero_iff_even_sum]
  let f : Fin 5 → ℕ := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 12
    | 2 => 54
    | 3 => 108
    | _ => 81
  let e : Fin 5 → ℕ := fun i => i.val
  have h2a : 128 ≤ 2 ^ a := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hf : ∀ p ∈ (Finset.univ : Finset (Fin 5)), f p < 2 ^ a := by
    intro p _
    fin_cases p <;> simp [f] <;> omega
  have hinj : Set.InjOn e (Finset.univ : Finset (Fin 5)) := by
    intro i _ j _ hij
    exact Fin.ext hij
  have hexp : (1 + 3 * 2 ^ a) ^ 4 = ∑ p : Fin 5, f p * 2 ^ (a * e p) := by
    rw [Fin.sum_univ_five]
    change (1 + 3 * 2 ^ a) ^ 4 =
      1 * 2 ^ (a * 0) + 12 * 2 ^ (a * 1) + 54 * 2 ^ (a * 2) + 108 * 2 ^ (a * 3) + 81 * 2 ^ (a * 4)
    have h0 : 2 ^ (a * 0) = 1 := by simp
    have h1 : 2 ^ (a * 1) = 2 ^ a := by simp
    have h2 : 2 ^ (a * 2) = (2 ^ a) ^ 2 := by rw [pow_mul]
    have h3 : 2 ^ (a * 3) = (2 ^ a) ^ 3 := by rw [pow_mul]
    have h4 : 2 ^ (a * 4) = (2 ^ a) ^ 4 := by rw [pow_mul]
    rw [h0, h1, h2, h3, h4]
    ring
  rw [hexp, pack Finset.univ f e a hinj hf, Fin.sum_univ_five]
  change weight 1 + weight 12 + weight 54 + weight 108 + weight 81 = 0
  rw [weight_eq_popHex 2 1 (by norm_num), weight_eq_popHex 2 12 (by norm_num),
      weight_eq_popHex 2 54 (by norm_num), weight_eq_popHex 2 108 (by norm_num),
      weight_eq_popHex 2 81 (by norm_num)]
  decide

/-- Family 3 (`c = 2 * a - 1`, `d = a - 1 ≥ 8`): `(1 + 2 * 2^d + 2 * 2^(2d)) ^ 4` has
non-overlapping blocks `[1, 8, 32, 80, 136, 160, 128, 64, 16]` of total weight `12` (even). -/
lemma family3_pow4_even (d : ℕ) (hd : 8 ≤ d) :
    Even (Nat.digits 2 ((1 + 2 * 2 ^ d + 2 * (2 ^ d) ^ 2) ^ 4)).sum := by
  rw [← weight_eq_zero_iff_even_sum]
  let f : Fin 9 → ℕ := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 8
    | 2 => 32
    | 3 => 80
    | 4 => 136
    | 5 => 160
    | 6 => 128
    | 7 => 64
    | _ => 16
  let e : Fin 9 → ℕ := fun i => i.val
  have h2d : 256 ≤ 2 ^ d := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hf : ∀ p ∈ (Finset.univ : Finset (Fin 9)), f p < 2 ^ d := by
    intro p _
    fin_cases p <;> simp [f] <;> omega
  have hinj : Set.InjOn e (Finset.univ : Finset (Fin 9)) := by
    intro i _ j _ hij
    exact Fin.ext hij
  have hexp : (1 + 2 * 2 ^ d + 2 * (2 ^ d) ^ 2) ^ 4 = ∑ p : Fin 9, f p * 2 ^ (d * e p) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    change (1 + 2 * 2 ^ d + 2 * (2 ^ d) ^ 2) ^ 4 =
      1 * 2 ^ (d * 0) +
      (8 * 2 ^ (d * 1) + 32 * 2 ^ (d * 2) + 80 * 2 ^ (d * 3) + 136 * 2 ^ (d * 4) +
       160 * 2 ^ (d * 5) + 128 * 2 ^ (d * 6) + 64 * 2 ^ (d * 7) + 16 * 2 ^ (d * 8))
    have h0 : 2 ^ (d * 0) = 1 := by simp
    have h1 : 2 ^ (d * 1) = 2 ^ d := by simp
    have h2 : 2 ^ (d * 2) = (2 ^ d) ^ 2 := by rw [pow_mul]
    have h3 : 2 ^ (d * 3) = (2 ^ d) ^ 3 := by rw [pow_mul]
    have h4 : 2 ^ (d * 4) = (2 ^ d) ^ 4 := by rw [pow_mul]
    have h5 : 2 ^ (d * 5) = (2 ^ d) ^ 5 := by rw [pow_mul]
    have h6 : 2 ^ (d * 6) = (2 ^ d) ^ 6 := by rw [pow_mul]
    have h7 : 2 ^ (d * 7) = (2 ^ d) ^ 7 := by rw [pow_mul]
    have h8 : 2 ^ (d * 8) = (2 ^ d) ^ 8 := by rw [pow_mul]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  rw [hexp, pack Finset.univ f e d hinj hf, Fin.sum_univ_succ, Fin.sum_univ_eight]
  change weight 1 + (weight 8 + weight 32 + weight 80 + weight 136 +
    weight 160 + weight 128 + weight 64 + weight 16) = 0
  rw [weight_eq_popHex 2 1 (by norm_num), weight_eq_popHex 2 8 (by norm_num),
      weight_eq_popHex 2 32 (by norm_num), weight_eq_popHex 2 80 (by norm_num),
      weight_eq_popHex 2 136 (by norm_num), weight_eq_popHex 2 160 (by norm_num),
      weight_eq_popHex 2 128 (by norm_num), weight_eq_popHex 2 64 (by norm_num),
      weight_eq_popHex 2 16 (by norm_num)]
  decide

/-! ## Main Theorem: All Binary Weight-3 Integers Have an Evil Power `≤ 6` -/

/-- Every odd binary weight-3 integer `1 + 2^a + 2^c` (`0 < a < c`) has an even-popcount power
at exponent `m ∈ {2, 3, 4, 6}` (hence `1 ≤ m ≤ 6`). -/
theorem odd_weight_three_even_pow_le_six (a c : ℕ) (ha : 0 < a) (hac : a < c) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 6 ∧ Even (Nat.digits 2 ((1 + 2 ^ a + 2 ^ c) ^ m)).sum := by
  by_cases h1 : a = 1
  · subst h1
    by_cases hc7 : 7 ≤ c
    · refine ⟨4, by omega, by omega, ?_⟩
      have hb : 1 + 2 ^ 1 + 2 ^ c = 3 + 2 ^ c := by omega
      rw [hb]
      exact family1_pow4_even c hc7
    · interval_cases c
      · exact ⟨3, by omega, by omega, even_sum_of_popHex (k := 3) (by norm_num) (by decide)⟩
      · exact ⟨3, by omega, by omega, even_sum_of_popHex (k := 4) (by norm_num) (by decide)⟩
      · exact ⟨3, by omega, by omega, even_sum_of_popHex (k := 4) (by norm_num) (by decide)⟩
      · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 6) (by norm_num) (by decide)⟩
      · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 7) (by norm_num) (by decide)⟩
  · have ha2 : 2 ≤ a := by omega
    by_cases h2 : c = a + 1
    · subst h2
      by_cases ha7 : 7 ≤ a
      · refine ⟨4, by omega, by omega, ?_⟩
        have hb : 1 + 2 ^ a + 2 ^ (a + 1) = 1 + 3 * 2 ^ a := by rw [pow_succ]; ring
        rw [hb]
        exact family2_pow4_even a ha7
      · interval_cases a
        · exact ⟨2, by omega, by omega, even_sum_of_popHex (k := 3) (by norm_num) (by decide)⟩
        · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 6) (by norm_num) (by decide)⟩
        · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 7) (by norm_num) (by decide)⟩
        · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 8) (by norm_num) (by decide)⟩
        · exact ⟨6, by omega, by omega, even_sum_of_popHex (k := 12) (by norm_num) (by decide)⟩
    · by_cases h3 : c = 2 * a - 1
      · subst h3
        have ha3 : 3 ≤ a := by omega
        by_cases ha9 : 9 ≤ a
        · refine ⟨4, by omega, by omega, ?_⟩
          obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
          have hd8 : 8 ≤ d := by omega
          have hb : 1 + 2 ^ (d + 1) + 2 ^ (2 * (d + 1) - 1) = 1 + 2 * 2 ^ d + 2 * (2 ^ d) ^ 2 := by
            have heq : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
            have hsq : 2 ^ (2 * d) = (2 ^ d) ^ 2 := by rw [mul_comm 2 d, pow_mul]
            rw [heq, pow_succ, pow_succ, hsq]
            ring
          rw [hb]
          exact family3_pow4_even d hd8
        · interval_cases a
          · exact ⟨3, by omega, by omega, even_sum_of_popHex (k := 5) (by norm_num) (by decide)⟩
          · exact ⟨3, by omega, by omega, even_sum_of_popHex (k := 6) (by norm_num) (by decide)⟩
          · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 10) (by norm_num) (by decide)⟩
          · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 12) (by norm_num) (by decide)⟩
          · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 14) (by norm_num) (by decide)⟩
          · exact ⟨4, by omega, by omega, even_sum_of_popHex (k := 16) (by norm_num) (by decide)⟩
      · exact ⟨2, by omega, by omega, generic_sq_even a c ha hac h1 h2 h3⟩

/-- **All-Width Binary Weight-3 Theorem**: Every natural number `b` with binary popcount `3`
(including even multiples of odd weight-3 integers) has an even-popcount power `b ^ m`
with `1 ≤ m ≤ 6`. -/
theorem weight_three_even_pow_le_six (b : ℕ) (h3 : (Nat.digits 2 b).sum = 3) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 6 ∧ Even (Nat.digits 2 (b ^ m)).sum := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at h3
  obtain ⟨j, c, hc_odd, rfl⟩ := two_pow_mul_odd b hb0
  have hc_pos : 0 < c := by
    rcases hc_odd with ⟨t, rfl⟩
    omega
  have hc3 : (Nat.digits 2 c).sum = 3 := by
    have hdig := Nat.digits_base_pow_mul (b := 2) (by norm_num) hc_pos (k := j)
    rw [hdig] at h3
    simpa using h3
  obtain ⟨a, d, ha, had, rfl⟩ := odd_weight_three_decomp c hc_odd hc3
  obtain ⟨m, hm1, hm6, heven⟩ := odd_weight_three_even_pow_le_six a d ha had
  refine ⟨m, hm1, hm6, ?_⟩
  have hpow_pos : 0 < (1 + 2 ^ a + 2 ^ d) ^ m := Nat.pow_pos (by positivity)
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (b := 2) (by norm_num) hpow_pos]
  simpa using heven

/-- **Sharpness Witness (`b = 193 = 1 + 2^6 + 2^7`)**: The universal bound `m ≤ 6` for binary
weight-3 bases is exact: `193^1, ..., 193^5` are all odious, while `193^6` is evil. -/
theorem weight_three_sharp_193 :
    (Nat.digits 2 193).sum = 3 ∧
    (∀ m : ℕ, 1 ≤ m → m < 6 → Odd (Nat.digits 2 (193 ^ m)).sum) ∧
    Even (Nat.digits 2 (193 ^ 6)).sum := by
  refine ⟨by decide, ?_, even_sum_of_popHex (k := 12) (by norm_num) (by decide)⟩
  intro m hm1 hm6
  interval_cases m
  · exact odd_sum_of_popHex (k := 2) (by norm_num) (by decide)
  · exact odd_sum_of_popHex (k := 4) (by norm_num) (by decide)
  · exact odd_sum_of_popHex (k := 6) (by norm_num) (by decide)
  · exact odd_sum_of_popHex (k := 8) (by norm_num) (by decide)
  · exact odd_sum_of_popHex (k := 10) (by norm_num) (by decide)

/-- **Reduction of `OEIS A178307` (`OMA.S_oeis_a178307.main`) to Odd Binary Weight `≥ 5`**:
The full A178307 conjecture holds if (and only if) it holds for odd bases with odd binary
popcount at least `5`. -/
theorem a178307_reduced_to_weight_ge_five
    (H : ∀ b : ℕ, Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
      ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum) :
    ∀ b : ℕ, Odd (Nat.digits 2 b).sum → (¬ ∃ j : ℕ, b = 2 ^ j) →
      ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum := by
  intro b hodd hnotpow
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hodd
  have hsum_ne_one : (Nat.digits 2 b).sum ≠ 1 := by
    intro h1
    exact hnotpow (digits_sum_eq_one_iff b h1)
  have hsum_ge_three : 3 ≤ (Nat.digits 2 b).sum := by
    rcases hodd with ⟨k, hk⟩
    omega
  by_cases h3 : (Nat.digits 2 b).sum = 3
  · obtain ⟨m, hm1, -, heven⟩ := weight_three_even_pow_le_six b h3
    exact ⟨m, hm1, heven⟩
  · have hsum_ge_five : 5 ≤ (Nat.digits 2 b).sum := by
      rcases hodd with ⟨k, hk⟩
      omega
    obtain ⟨j, c, hc_odd, rfl⟩ := two_pow_mul_odd b hb0
    have hc_pos : 0 < c := by
      rcases hc_odd with ⟨t, rfl⟩
      omega
    have hdig : (Nat.digits 2 (2 ^ j * c)).sum = (Nat.digits 2 c).sum := by
      rw [Nat.digits_base_pow_mul (b := 2) (by norm_num) hc_pos]
      simp
    rw [hdig] at hodd hsum_ge_five
    obtain ⟨m, hm1, heven⟩ := H c hc_odd hodd hsum_ge_five
    refine ⟨m, hm1, ?_⟩
    have hpow_pos : 0 < c ^ m := Nat.pow_pos hc_pos
    rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (b := 2) (by norm_num) hpow_pos]
    simpa using heven


end W3

namespace InfFam

/-- Concatenating a low `a`-bit block `x < 2^a` with `y` adds binary digit sums. -/
theorem digits_sum_concat (a x y : ℕ) (hx : x < 2 ^ a) :
    (Nat.digits 2 (x + 2 ^ a * y)).sum =
      (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  induction a generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp
  | succ a ih =>
    have hb : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hq : x / 2 < 2 ^ a := by
      rw [pow_succ] at hx
      omega
    have e1 : x + 2 ^ (a + 1) * y = x % 2 + 2 * (x / 2 + 2 ^ a * y) := by
      have : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
      omega
    have e2 : x % 2 + 2 * (x / 2) = x := Nat.mod_add_div x 2
    have hbit : ∀ b n : ℕ, b < 2 →
        (Nat.digits 2 (b + 2 * n)).sum = b + (Nat.digits 2 n).sum := by
      intro b n hb'
      by_cases hbn : b = 0 ∧ n = 0
      · obtain ⟨rfl, rfl⟩ := hbn
        simp
      · rw [Nat.digits_add 2 (by norm_num) b n hb' (by omega), List.sum_cons]
    rw [e1, hbit _ _ hb, ih _ hq]
    have hbx := hbit (x % 2) (x / 2) hb
    rw [e2] at hbx
    omega

/-- Shifting by `2^j` preserves binary digit sum. -/
theorem digits_sum_two_pow_mul (j n : ℕ) :
    (Nat.digits 2 (2 ^ j * n)).sum = (Nat.digits 2 n).sum := by
  have h := digits_sum_concat j 0 n (by positivity)
  simpa using h

/-- Binary digit sum of `2^k - 1` is `k`. -/
theorem digits_sum_mersenne (k : ℕ) :
    (Nat.digits 2 (2 ^ k - 1)).sum = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) - 1 = 1 + 2 ^ 1 * (2 ^ k - 1) := by
      rw [pow_succ]
      omega
    rw [h2, digits_sum_concat 1 1 (2 ^ k - 1) (by norm_num), ih]
    simp only [show (Nat.digits 2 1).sum = 1 by decide]
    omega

/-- Binary digit sum of `2^k - 3` is `k - 1` for `k ≥ 2`. -/
theorem digits_sum_mersenne_sub_two (k : ℕ) (hk : 2 ≤ k) :
    (Nat.digits 2 (2 ^ k - 3)).sum = k - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ (m + 2) - 3 = 1 + 2 ^ 2 * (2 ^ m - 1) := by
    rw [pow_add]
    omega
  rw [h2, digits_sum_concat 2 1 (2 ^ m - 1) (by norm_num), digits_sum_mersenne m]
  simp only [show (Nat.digits 2 1).sum = 1 by decide]
  omega

/-- Exact binary popcount of `(2^k - 1)^3` is `2 * k` for all `k ≥ 2`. -/
theorem mersenne_cube_digits_sum (k : ℕ) (hk : 2 ≤ k) :
    (Nat.digits 2 ((2 ^ k - 1) ^ 3)).sum = 2 * k := by
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h_id : (2 ^ k - 1) ^ 3 = (2 ^ k - 1) + 2 ^ k * (2 + 2 ^ k * (2 ^ k - 3)) := by
    zify [show 1 ≤ 2 ^ k by omega, show 3 ≤ 2 ^ k by omega]
    ring
  rw [h_id, digits_sum_concat k (2 ^ k - 1) _ (by omega),
    digits_sum_concat k 2 (2 ^ k - 3) (by omega),
    digits_sum_mersenne k, digits_sum_mersenne_sub_two k hk]
  have h2 : (Nat.digits 2 2).sum = 1 := by decide
  rw [h2]
  omega

/-- Every shifted Mersenne base `2^j * (2^k - 1)` (`k ≥ 2`) has an evil cube (`m = 3`). -/
theorem mersenne_shifted_cube_even (j k : ℕ) (hk : 2 ≤ k) :
    Even (Nat.digits 2 ((2 ^ j * (2 ^ k - 1)) ^ 3)).sum := by
  have hpow : (2 ^ j * (2 ^ k - 1)) ^ 3 = 2 ^ (3 * j) * (2 ^ k - 1) ^ 3 := by ring
  rw [hpow, digits_sum_two_pow_mul (3 * j), mersenne_cube_digits_sum k hk]
  exact ⟨k, by omega⟩

/-! ### Part 2: Super-lacunary bases of arbitrary weight `w ≡ 3 (mod 4)` -/

/-- Adding `2 ^ e` to a sum of smaller powers of 2 increases the binary digit sum by `1`. -/
theorem digits_sum_add_two_pow (n e : ℕ) (hn : n < 2 ^ e) :
    (Nat.digits 2 (n + 2 ^ e)).sum = (Nat.digits 2 n).sum + 1 := by
  have h : n + 2 ^ e = n + 2 ^ e * 1 := by ring
  rw [h, digits_sum_concat e n 1 hn]
  simp

/-- Binary digit sum of a sum of distinct powers of `2` equals the cardinality of the exponent set. -/
theorem digits_sum_sum_two_pow (S : Finset ℕ) :
    (Nat.digits 2 (∑ e ∈ S, 2 ^ e)).sum = S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hmS, hmax⟩ := S.exists_max_image id hne
    have hlt : ∀ e ∈ S.erase m, e < m := fun e he =>
      lt_of_le_of_ne (hmax e (Finset.mem_of_mem_erase he)) (Finset.ne_of_mem_erase he)
    have hsum_lt : (∑ e ∈ S.erase m, 2 ^ e) < 2 ^ m := by
      have hrange : ∀ n : ℕ, ∑ e ∈ Finset.range n, 2 ^ e < 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, pow_succ']
          omega
      calc ∑ e ∈ S.erase m, 2 ^ e
          ≤ ∑ e ∈ Finset.range m, 2 ^ e :=
            Finset.sum_le_sum_of_subset (fun e he => Finset.mem_range.2 (hlt e he))
        _ < 2 ^ m := hrange m
    have hdecomp : S = insert m (S.erase m) := (Finset.insert_erase hmS).symm
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_insert (Finset.notMem_erase m S), add_comm,
      digits_sum_add_two_pow _ m hsum_lt, ih (S.erase m) (Finset.erase_ssubset hmS)]
    rw [Finset.card_erase_of_mem hmS]
    have hcard : 1 ≤ S.card := Finset.card_pos.2 hne
    omega

/-- For `I : Finset ℕ` with `∀ i ∈ I, ∀ j ∈ I, i < j → 2 * i + 1 < j`,
    `(∑ i ∈ I, 2 ^ i) ^ 2` is a sum of `I.card + (I.powersetCard 2).card` distinct powers of 2. -/
theorem lacunary_square_digits_sum (I : Finset ℕ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2 * i + 1 < j) :
    (Nat.digits 2 ((∑ i ∈ I, 2 ^ i) ^ 2)).sum = I.card + I.card.choose 2 := by
  set P := I.powersetCard 2 with hP
  let expP : Finset ℕ → ℕ := fun p => (∑ x ∈ p, x) + 1
  let expS : ℕ → ℕ := fun i => 2 * i
  have hsq : (∑ i ∈ I, 2 ^ i) ^ 2 = (∑ i ∈ I, 2 ^ expS i) + ∑ p ∈ P, 2 ^ expP p := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hdiag : ∑ x ∈ I ×ˢ I, (if x.1 = x.2 then 2 ^ x.1 * 2 ^ x.2 else 0) =
        ∑ i ∈ I, 2 ^ expS i := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => x.1)
        (fun x hx => (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1)
        (fun x hx y hy hxy => ?_)
        (fun i hi => ⟨(i, i), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hi⟩, rfl⟩, rfl⟩)
        (fun x hx => by
          have heq : x.1 = x.2 := (Finset.mem_filter.1 hx).2
          simp [expS, heq, ← pow_add, two_mul])
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      ext <;> omega
    have hpair : ∑ x ∈ I ×ˢ I, (if x.1 ≠ x.2 then 2 ^ x.1 * 2 ^ x.2 else 0) =
        ∑ p ∈ P, 2 ^ expP p := by
      rw [← Finset.sum_filter]
      have hfib : ∑ p ∈ P, ∑ x ∈ ((I ×ˢ I).filter (fun x => x.1 ≠ x.2)).filter
          (fun x => ({x.1, x.2} : Finset ℕ) = p),
          2 ^ x.1 * 2 ^ x.2 = ∑ p ∈ P, 2 ^ expP p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [hP, Finset.mem_powersetCard] at hp
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hp.2
        have ha : a ∈ I := hp.1 (by simp)
        have hb : b ∈ I := hp.1 (by simp)
        have hlist : ((I ×ˢ I).filter (fun x => x.1 ≠ x.2)).filter
            (fun x => ({x.1, x.2} : Finset ℕ) = {a, b}) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨hu, hv⟩, huv⟩, heq⟩
            have hu_ab : u = a ∨ u = b := by
              have : u ∈ ({u, v} : Finset ℕ) := by simp
              rw [heq] at this; simpa using this
            have hv_ab : v = a ∨ v = b := by
              have : v ∈ ({u, v} : Finset ℕ) := by simp
              rw [heq] at this; simpa using this
            rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl
            · exact absurd rfl huv
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
            · exact absurd rfl huv
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨ha, hb⟩, hab⟩, rfl⟩
            · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Finset.pair_comm _ _⟩
        rw [hlist, Finset.sum_pair (by intro h; injection h with h1; exact hab h1)]
        have hsum_p : ∑ x ∈ ({a, b} : Finset ℕ), x = a + b := Finset.sum_pair hab
        simp only [expP, hsum_p]
        rw [← pow_add, ← pow_add, add_comm b a, pow_succ']
        ring
      rw [← hfib]
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun x hx => ?_) _
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx1
      rw [hP, Finset.mem_powersetCard]
      refine ⟨fun y hy => ?_, Finset.card_pair hx2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hsplit : ∀ x : ℕ × ℕ, 2 ^ x.1 * 2 ^ x.2 =
        (if x.1 = x.2 then 2 ^ x.1 * 2 ^ x.2 else 0) +
        (if x.1 ≠ x.2 then 2 ^ x.1 * 2 ^ x.2 else 0) := fun x => by
      by_cases h : x.1 = x.2 <;> simp [h]
    rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, hdiag, hpair]
  have hinjS : Set.InjOn expS I := fun i _ j _ h => by dsimp [expS] at h; omega
  have hinjP : Set.InjOn expP P := by
    intro p hp q hq heq
    simp only [hP, Finset.mem_coe, Finset.mem_powersetCard] at hp hq
    obtain ⟨a1, b1, hab1, rfl⟩ := Finset.card_eq_two.1 hp.2
    obtain ⟨a2, b2, hab2, rfl⟩ := Finset.card_eq_two.1 hq.2
    wlog hlt1 : a1 < b1 generalizing a1 b1 with hw1
    · have : b1 < a1 := lt_of_le_of_ne (not_lt.1 hlt1) hab1.symm
      rw [Finset.pair_comm a1 b1]
      exact hw1 b1 a1 hab1.symm (by simpa [Finset.pair_comm] using hp)
        (by simpa [Finset.pair_comm] using heq) this
    wlog hlt2 : a2 < b2 generalizing a2 b2 with hw2
    · have : b2 < a2 := lt_of_le_of_ne (not_lt.1 hlt2) hab2.symm
      rw [Finset.pair_comm a2 b2]
      exact hw2 b2 a2 hab2.symm (by simpa [Finset.pair_comm] using hq)
        (by simpa [Finset.pair_comm] using heq) this
    have ha1 : a1 ∈ I := hp.1 (by simp)
    have hb1 : b1 ∈ I := hp.1 (by simp)
    have ha2 : a2 ∈ I := hq.1 (by simp)
    have hb2 : b2 ∈ I := hq.1 (by simp)
    have h1 : (∑ x ∈ ({a1, b1} : Finset ℕ), x) = a1 + b1 := Finset.sum_pair hab1
    have h2 : (∑ x ∈ ({a2, b2} : Finset ℕ), x) = a2 + b2 := Finset.sum_pair hab2
    dsimp [expP] at heq
    rw [h1, h2] at heq
    rcases lt_trichotomy b1 b2 with hlt | rfl | hgt
    · have := hsep a1 ha1 b1 hb1 hlt1
      have := hsep b1 hb1 b2 hb2 hlt
      omega
    · have : a1 = a2 := by omega
      subst this; rfl
    · have := hsep a2 ha2 b2 hb2 hlt2
      have := hsep b2 hb2 b1 hb1 hgt
      omega
  have hdisj : Disjoint (I.image expS) (P.image expP) := by
    rw [Finset.disjoint_left]
    intro e heS heP
    rcases Finset.mem_image.1 heS with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.1 heP with ⟨p, hp, heq⟩
    simp only [hP, Finset.mem_powersetCard] at hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hp.2
    have ha : a ∈ I := hp.1 (by simp)
    have hb : b ∈ I := hp.1 (by simp)
    have hsum_p : (∑ x ∈ ({a, b} : Finset ℕ), x) = a + b := Finset.sum_pair hab
    dsimp [expS, expP] at heq
    rw [hsum_p] at heq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsep_ab := hsep a ha b hb hlt
      by_cases hib : i < b
      · have hsep_ib := hsep i hi b hb hib
        omega
      · have hbi : b ≤ i := not_lt.1 hib
        omega
    · exact absurd rfl hab
    · have hsep_ba := hsep b hb a ha hgt
      by_cases hia : i < a
      · have hsep_ia := hsep i hi a ha hia
        omega
      · have hai : a ≤ i := not_lt.1 hia
        omega
  rw [hsq, ← Finset.sum_image (f := fun e => 2 ^ e) hinjS,
    ← Finset.sum_image (f := fun e => 2 ^ e) hinjP,
    ← Finset.sum_union hdisj, digits_sum_sum_two_pow,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinjS, Finset.card_image_of_injOn hinjP,
    hP, Finset.card_powersetCard]

/-- Every super-lacunary base of weight `w ≡ 3 (mod 4)` (and any `2^r` shift) has an evil square (`m = 2`). -/
theorem lacunary_three_mod_four_square_even (r : ℕ) (I : Finset ℕ)
    (hmod : I.card % 4 = 3)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2 * i + 1 < j) :
    Even (Nat.digits 2 ((2 ^ r * ∑ i ∈ I, 2 ^ i) ^ 2)).sum := by
  have hpow : (2 ^ r * ∑ i ∈ I, 2 ^ i) ^ 2 = 2 ^ (2 * r) * (∑ i ∈ I, 2 ^ i) ^ 2 := by ring
  rw [hpow, digits_sum_two_pow_mul (2 * r), lacunary_square_digits_sum I hsep]
  have hch : I.card.choose 2 = I.card * (I.card - 1) / 2 := Nat.choose_two_right I.card
  rw [hch]
  obtain ⟨q, hq⟩ : ∃ q, I.card = 4 * q + 3 := ⟨I.card / 4, by omega⟩
  rw [hq]
  have hdiv : (4 * q + 3) * (4 * q + 3 - 1) / 2 = (4 * q + 3) * (2 * q + 1) := by
    have : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
      have : 4 * q + 3 - 1 = 2 * (2 * q + 1) := by omega
      rw [this]; ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  rw [hdiv]
  refine ⟨4 * q ^ 2 + 7 * q + 3, by ring⟩

/-! ### Part 3: Dense complement bases `2^k - (2^a - 1)` for even `a ≥ 2`, even `k ≥ 2a` -/

/-- Exact binary popcount of `(2^k - (2^a - 1))^2` is `k` for `1 ≤ a` and `2 * a ≤ k`. -/
theorem mersenne_sub_mersenne_square_digits_sum (a k : ℕ) (ha : 1 ≤ a) (hk : 2 * a ≤ k) :
    (Nat.digits 2 ((2 ^ k - (2 ^ a - 1)) ^ 2)).sum = k := by
  set c := 2 ^ a - 1 with hc
  have hca : 2 ^ a = c + 1 := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  have hc_lt : c < 2 ^ a := by omega
  have ha_le_k : a ≤ k := by omega
  have h2a_le_k : 2 * a ≤ k := hk
  have hc2_lt : c ^ 2 < 2 ^ k := by
    calc c ^ 2 < (2 ^ a) ^ 2 := Nat.pow_lt_pow_left hc_lt (by norm_num)
      _ = 2 ^ (2 * a) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2c_le : 2 * c ≤ 2 ^ k := by
    have : 2 * c < 2 ^ (a + 1) := by rw [pow_succ']; omega
    have : 2 ^ (a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h_id : (2 ^ k - c) ^ 2 = c ^ 2 + 2 ^ k * (2 * (2 ^ (k - 1) - c)) := by
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hcle : c ≤ 2 ^ k := by omega
    have hcle1 : c ≤ 2 ^ (k - 1) := by omega
    zify [hcle, hcle1]
    have hk1Z : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by exact_mod_cast hk1
    rw [hk1Z]
    ring
  have h_c2 : c ^ 2 = 1 + 2 ^ (a + 1) * (2 ^ (a - 1) - 1) := by
    have ha1 : 2 ^ a = 2 * 2 ^ (a - 1) := by
      have : a = (a - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow : 2 ^ (a + 1) = 4 * 2 ^ (a - 1) := by
      have : a + 1 = (a - 1) + 2 := by omega
      rw [this, pow_add]; ring
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
    rw [hc]
    zify [h1, h2]
    have ha1Z : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by exact_mod_cast ha1
    have hpowZ : (2 : ℤ) ^ (a + 1) = 4 * (2 : ℤ) ^ (a - 1) := by exact_mod_cast hpow
    rw [ha1Z, hpowZ]
    ring
  have h_hi : 2 ^ (k - 1) - c = 1 + 2 ^ a * (2 ^ (k - 1 - a) - 1) := by
    have hk1a : 2 ^ (k - 1) = 2 ^ a * 2 ^ (k - 1 - a) := by
      rw [← pow_add]; congr 1; omega
    have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h1ka : 1 ≤ 2 ^ (k - 1 - a) := Nat.one_le_two_pow
    have hcle : c ≤ 2 ^ (k - 1) := by
      have : 2 ^ a ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    zify [h1a, h1ka, hcle]
    have hk1aZ : (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ a * (2 : ℤ) ^ (k - 1 - a) := by
      exact_mod_cast hk1a
    have hcZ : (c : ℤ) = (2 : ℤ) ^ a - 1 := by zify [h1a] at hc; exact hc
    rw [hcZ, hk1aZ]
    ring
  have hdig_c2 : (Nat.digits 2 (c ^ 2)).sum = a := by
    rw [h_c2, digits_sum_concat (a + 1) 1 _ (by
      have : 2 ≤ 2 ^ (a + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega), digits_sum_mersenne (a - 1)]
    simp only [show (Nat.digits 2 1).sum = 1 by decide]
    omega
  have hdig_hi : (Nat.digits 2 (2 ^ (k - 1) - c)).sum = k - a := by
    rw [h_hi, digits_sum_concat a 1 _ (by
      have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      omega), digits_sum_mersenne (k - 1 - a)]
    simp only [show (Nat.digits 2 1).sum = 1 by decide]
    omega
  rw [h_id, digits_sum_concat k (c ^ 2) _ hc2_lt, hdig_c2,
    show 2 * (2 ^ (k - 1) - c) = 2 ^ 1 * (2 ^ (k - 1) - c) by ring,
    digits_sum_two_pow_mul 1, hdig_hi]
  omega

/-- Every shifted dense complement base `2^j * (2^k - (2^a - 1))` with `1 ≤ a`, `2 * a ≤ k`,
    and `Even k` has an evil square (`m = 2`). -/
theorem mersenne_sub_mersenne_square_even (j a k : ℕ) (ha : 1 ≤ a) (hk : 2 * a ≤ k)
    (heven : Even k) :
    Even (Nat.digits 2 ((2 ^ j * (2 ^ k - (2 ^ a - 1))) ^ 2)).sum := by
  have hpow : (2 ^ j * (2 ^ k - (2 ^ a - 1))) ^ 2 =
      2 ^ (2 * j) * (2 ^ k - (2 ^ a - 1)) ^ 2 := by ring
  rw [hpow, digits_sum_two_pow_mul (2 * j), mersenne_sub_mersenne_square_digits_sum a k ha hk]
  exact heven


end InfFam

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178307.main := by
  intro h1 h2
  apply W3.a178307_reduced_to_weight_ge_five
  intro b hodd hsum_odd hge5
  by_cases hmod1 : (Nat.digits 2 b).sum % 4 = 1
  · exact h1 b hodd hsum_odd hge5 hmod1
  · have hmod3 : (Nat.digits 2 b).sum % 4 = 3 := by
      rcases hsum_odd with ⟨t, ht⟩
      omega
    by_cases hm : ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1
    · obtain ⟨k, hk, rfl⟩ := hm
      refine ⟨3, by norm_num, ?_⟩
      simpa using InfFam.mersenne_shifted_cube_even 0 k hk
    · by_cases hms : ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)
      · obtain ⟨a, k, ha, hk, heven, rfl⟩ := hms
        refine ⟨2, by norm_num, ?_⟩
        simpa using InfFam.mersenne_sub_mersenne_square_even 0 a k ha hk heven
      · exact h2 b hodd hsum_odd hge5 hmod3 hm hms

end OMA.R_oeis_a178307_R1
