import OMAReductions.R_OeisA38098_conjecture2_R2
import Mathlib

/-!
Step OeisA38098.conjecture2.R2.H1: hypothesis H1 of reduction OeisA38098.conjecture2.R2.
Credit: @RGerhardt-Pressmind

Claim: the numbers `pi (m ^ 2) / m ^ 2` for the non-coprime pairs `m < n < 15648` are distinct (`pi` counts the primes up to its argument).

The proof computes `pi (m ^ 2)` for every `m ≤ 15648` inside the kernel, with a sieve up to
`15648 ^ 2 = 244859904`. For a range `lo ≤ m < hi` the numbers above `lo ^ 2` up to `hi ^ 2` are one
packed bit vector. For each `d` of a list `PL` containing all primes up to `15648`, the positions of
the multiples of `d` form a bit mask `1 + 2 ^ d + 2 ^ (2 * d) + ...`, built by doubling (`repk`) and
shifted to the first multiple (`mask`); the masks are combined with `|||` (`sieve`). A bit is set iff
the number is not prime: a composite number `n ≤ hi ^ 2` has a prime factor at most `hi`, and the
ranges are chosen with `2 * hi ≤ lo ^ 2 + 1`, so no prime is a proper multiple. The set bits of the
slice belonging to `(m ^ 2, (m + 1) ^ 2]` are counted by adding neighbouring fields of 1, 2, 4, ...
bits (`pop`, with the verified field lemma `up1_spec`) and compared with a table (`ROWS`, 11 bits
per `m`). The ranges are small enough for the kernel to keep the intermediate values of one range.
The table then gives `pi (m ^ 2)` as a sum (`pi_sq`), and the claim is a last computation on the table.
-/

namespace OMA.A38098


/-- `ones w m = 1 + 2^w + ... + 2^(w(m-1))`. -/
def ones (w m : ℕ) : ℕ := (2 ^ (w * m) - 1) / (2 ^ w - 1)

/-- Trusted: combine neighbouring fields of `h` bits into fields of `2 * h` bits, `lo + D * hi`. -/
def up1 (h m D P : ℕ) : ℕ :=
  let E := P &&& ((2 ^ h - 1) * ones (2 * h) m)
  E + D * ((P - E) >>> h)

/-- The `m` least significant base-`B` digits of `X`. -/
def chunks (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, X => (X % B) :: chunks B m (X / B)

@[simp] theorem chunks_length (B m X : ℕ) : (chunks B m X).length = m := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => simp [chunks, ih]

theorem chunks_lt {B : ℕ} (hB : 0 < B) : ∀ (m X x : ℕ), x ∈ chunks B m X → x < B := by
  intro m
  induction m with
  | zero => intro X x hx; simp [chunks] at hx
  | succ m ih =>
    intro X x hx
    simp only [chunks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hB
    · exact ih _ _ hx

theorem ofDigits_chunks (B : ℕ) : ∀ (m X : ℕ), Nat.ofDigits B (chunks B m X) = X % B ^ m := by
  intro m
  induction m with
  | zero => intro X; simp [chunks, Nat.mod_one]
  | succ m ih =>
    intro X
    rw [chunks, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

theorem ofDigits_chunks_of_lt {B m X : ℕ} (h : X < B ^ m) :
    Nat.ofDigits B (chunks B m X) = X := by
  rw [ofDigits_chunks, Nat.mod_eq_of_lt h]

theorem chunks_ofDigits {B : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < B) →
    chunks B l.length (Nat.ofDigits B l) = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha : a < B := h a (by simp)
    have hl : ∀ x ∈ l, x < B := fun x hx => h x (by simp [hx])
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) ha
    simp only [List.length_cons, chunks, Nat.ofDigits_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt ha, zero_add, ih hl]

theorem chunks_ofDigits' {B m : ℕ} (l : List ℕ) (hm : l.length = m) (h : ∀ x ∈ l, x < B) :
    chunks B m (Nat.ofDigits B l) = l := by
  subst hm; exact chunks_ofDigits l h

theorem ofDigits_map_add (B : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => f u + g u) =
      Nat.ofDigits B (l.map f) + Nat.ofDigits B (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_map_mul (B c : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => c * f u) = c * Nat.ofDigits B (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_replicate_one (B m : ℕ) :
    Nat.ofDigits B (List.replicate m 1) = ∑ k ∈ Finset.range m, B ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_comm, add_comm]

theorem ones_eq (w m : ℕ) (hw : 0 < w) : ones w m = Nat.ofDigits (2 ^ w) (List.replicate m 1) := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [ofDigits_replicate_one, Nat.geomSum_eq h2, ones, pow_mul]

theorem mul_ones_eq (w m c : ℕ) (hw : 0 < w) :
    c * ones w m = Nat.ofDigits (2 ^ w) (List.replicate m c) := by
  rw [ones_eq w m hw]
  have := ofDigits_map_mul (2 ^ w) c (fun u => u) (List.replicate m 1)
  simpa [List.map_replicate] using this.symm

theorem chunks_mul_ones (w m c : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (c * ones w m) = List.replicate m c := by
  rw [mul_ones_eq w m c hw]
  exact chunks_ofDigits' _ (by simp) (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hc)

theorem chunks_and (w : ℕ) : ∀ (m X Y : ℕ), chunks (2 ^ w) m (X &&& Y) =
    List.zipWith (· &&& ·) (chunks (2 ^ w) m X) (chunks (2 ^ w) m Y) := by
  intro m
  induction m with
  | zero => intro X Y; rfl
  | succ m ih =>
    intro X Y
    simp only [chunks, List.zipWith_cons_cons, Nat.and_mod_two_pow, Nat.and_div_two_pow, ih]

theorem zipWith_replicate (f : ℕ → ℕ → ℕ) (c : ℕ) : ∀ (l : List ℕ),
    List.zipWith f l (List.replicate l.length c) = l.map (fun x => f x c) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

theorem chunks_and_const (w m c X : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (X &&& (c * ones w m)) = (chunks (2 ^ w) m X).map (fun x => x &&& c) := by
  rw [chunks_and, chunks_mul_ones w m c hw hc]
  have := zipWith_replicate (· &&& ·) c (chunks (2 ^ w) m X)
  simpa using this

theorem chunks_sq (b : ℕ) : ∀ (m X : ℕ), chunks b (2 * m) X =
    (chunks (b * b) m X).flatMap (fun v => [v % b, v / b]) := by
  intro m
  induction m with
  | zero => intro X; rfl
  | succ m ih =>
    intro X
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
    simp only [chunks, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

theorem ofDigits_flatMap_pair (D : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits D (l.flatMap fun v => [f v, g v]) =
      Nat.ofDigits (D * D) (l.map fun v => f v + D * g v) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      Nat.ofDigits_cons, ih]
    ring

/-- The combination step as a digit list. -/
theorem up1_eq (h m D P : ℕ) (hh : 0 < h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P = Nat.ofDigits (2 ^ (2 * h))
      ((chunks (2 ^ (2 * h)) m P).map fun u => u % 2 ^ h + D * (u / 2 ^ h)) := by
  have h2 : 0 < 2 * h := by omega
  have hb : 0 < 2 ^ h := by positivity
  have hc : 2 ^ h - 1 < 2 ^ (2 * h) := by
    have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hEl : chunks (2 ^ (2 * h)) m (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      l.map (fun x => x % 2 ^ h) := by
    rw [chunks_and_const (2 * h) m (2 ^ h - 1) P h2 hc]
    simp [hl, Nat.and_two_pow_sub_one_eq_mod]
  have hElt : P &&& ((2 ^ h - 1) * ones (2 * h) m) < (2 ^ (2 * h)) ^ m :=
    lt_of_le_of_lt Nat.and_le_left hP
  have hE : P &&& ((2 ^ h - 1) * ones (2 * h) m) =
      Nat.ofDigits (2 ^ (2 * h)) (l.map (fun x => x % 2 ^ h)) := by
    rw [← hEl, ofDigits_chunks_of_lt hElt]
  have hPl : P = Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) := by
    have : (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) = l := by
      simp [Nat.mod_add_div]
    rw [this, hl, ofDigits_chunks_of_lt hP]
  have hPE : P - (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      2 ^ h * Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u / 2 ^ h) := by
    rw [hE]
    conv_lhs => rw [hPl]
    rw [ofDigits_map_add, ofDigits_map_mul]
    omega
  unfold up1
  simp only []
  rw [hPE, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hb, hE, ofDigits_map_add,
    ofDigits_map_mul]

theorem up1_spec (h m D P : ℕ) (hh : 0 < h) (hD : D < 2 ^ h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P < (2 ^ (2 * h)) ^ m ∧
    Nat.ofDigits (D * D) (chunks (2 ^ (2 * h)) m (up1 h m D P)) =
      Nat.ofDigits D (chunks (2 ^ h) (2 * m) P) := by
  have hb : 0 < 2 ^ h := by positivity
  have hBB : (2 : ℕ) ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
  have hB1 : 1 < 2 ^ (2 * h) := Nat.one_lt_two_pow (by omega)
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hlt : ∀ x ∈ l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h)), x < 2 ^ (2 * h) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hu' : u < 2 ^ h * 2 ^ h := by
      rw [← hBB]; exact chunks_lt (by positivity) m P u hu
    have h1 : u % 2 ^ h < 2 ^ h := Nat.mod_lt _ hb
    have h2 : u / 2 ^ h < 2 ^ h := Nat.div_lt_of_lt_mul hu'
    rw [hBB]
    nlinarith [Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.le_sub_one_of_lt hD)))
      (Nat.le_sub_one_of_lt h2), Nat.sub_add_cancel hb]
  have hlen : (l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h))).length = m := by simp [hl]
  rw [up1_eq h m D P hh hP]
  refine ⟨?_, ?_⟩
  · have := Nat.ofDigits_lt_base_pow_length hB1 hlt
    rwa [hlen] at this
  · rw [chunks_ofDigits' _ hlen hlt, ← ofDigits_flatMap_pair, hl, hBB, ← chunks_sq]


/-- Sum of the base `2 ^ h` digits of `x`, by combining neighbouring fields `j` times. -/
def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | j + 1, h, x => popL j (2 * h) (up1 h (2 ^ j) 1 x)

theorem popL_spec : ∀ (j h x : ℕ), 0 < h → x < (2 ^ h) ^ 2 ^ j →
    popL j h x = Nat.ofDigits 1 (chunks (2 ^ h) (2 ^ j) x) := by
  intro j
  induction j with
  | zero =>
    intro h x _ hx
    simp only [pow_zero, pow_one] at hx
    simp [popL, chunks, Nat.mod_eq_of_lt hx]
  | succ j ih =>
    intro h x hh hx
    have hx' : x < (2 ^ (2 * h)) ^ 2 ^ j := by
      rw [← pow_mul] at hx ⊢
      rw [show 2 * h * 2 ^ j = h * 2 ^ (j + 1) by ring]
      exact hx
    have hD : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
    obtain ⟨h1, h2⟩ := up1_spec h (2 ^ j) 1 x hh hD hx'
    rw [popL, ih (2 * h) _ (by omega) h1]
    rw [Nat.mul_one] at h2
    rw [h2, show 2 * 2 ^ j = 2 ^ (j + 1) by ring]

theorem chunks_two_sum : ∀ (n x : ℕ), Nat.ofDigits 1 (chunks 2 n x) =
    ((Finset.range n).filter (fun i => x.testBit i = true)).card := by
  intro n
  induction n with
  | zero => intro x; simp [chunks]
  | succ n ih =>
    intro x
    rw [chunks, Nat.ofDigits_cons, ih, Finset.card_filter, Finset.card_filter,
      Finset.sum_range_succ']
    have h0 : (if x.testBit 0 = true then 1 else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h0]
    simp only [Nat.testBit_succ, Nat.cast_one, one_mul]
    omega

/-- The number of set bits among the lowest `2 ^ k` bits. -/
def pop (k x : ℕ) : ℕ := popL k 1 x

theorem pop_spec (k x : ℕ) (hx : x < 2 ^ 2 ^ k) :
    pop k x = ((Finset.range (2 ^ k)).filter (fun i => x.testBit i = true)).card := by
  have h := popL_spec k 1 x (by norm_num) (by simpa using hx)
  rw [pop, h, pow_one]
  exact chunks_two_sum _ _

/-- `repk d k = 1 + 2 ^ d + ... + 2 ^ (d * (2 ^ k - 1))`, by doubling. -/
def repk (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => repk d k + repk d k <<< (2 ^ k * d)

theorem gsum_dbl (d h : ℕ) : (∑ j ∈ Finset.range h, 2 ^ (d * j)) +
    (∑ j ∈ Finset.range h, 2 ^ (d * j)) <<< (h * d) = ∑ j ∈ Finset.range (h + h), 2 ^ (d * j) := by
  rw [Nat.shiftLeft_eq, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← pow_add]
  congr 1
  ring

theorem repk_spec (d : ℕ) : ∀ k, repk d k = ∑ j ∈ Finset.range (2 ^ k), 2 ^ (d * j) := by
  intro k
  induction k with
  | zero => simp [repk]
  | succ k ih => rw [repk, ih, gsum_dbl, pow_succ, mul_two]

theorem gs_lt (d : ℕ) (hd : 0 < d) : ∀ c, ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ (d * c) := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    calc ∑ j ∈ Finset.range c, 2 ^ (d * j) + 2 ^ (d * c) < 2 ^ (d * c) + 2 ^ (d * c) := by omega
      _ = 2 ^ (d * c + 1) := by ring
      _ ≤ 2 ^ (d * (c + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem gs_testBit (d : ℕ) (hd : 0 < d) : ∀ (c i : ℕ),
    (∑ j ∈ Finset.range c, 2 ^ (d * j)).testBit i = decide (d ∣ i ∧ i / d < c) := by
  intro c
  induction c with
  | zero => intro i; simp
  | succ c ih =>
    intro i
    rw [Finset.sum_range_succ, add_comm]
    have hlt := gs_lt d hd c
    rcases lt_trichotomy i (d * c) with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h, ih]
      have h1 : i / d < c := Nat.div_lt_of_lt_mul h
      have h2 : i / d < c + 1 := by omega
      simp [h1, h2]
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      simp [Nat.mul_div_cancel_left c hd]
    · have h1 : 2 ^ (d * c) + ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ i := by
        calc 2 ^ (d * c) + ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ (d * c) + 2 ^ (d * c) := by omega
          _ = 2 ^ (d * c + 1) := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_lt_two_pow h1]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨t, rfl⟩, hq⟩
      rw [Nat.mul_div_cancel_left t hd] at hq
      have h2 : d * t ≤ d * c := Nat.mul_le_mul_left d (Nat.lt_succ_iff.mp hq)
      omega

/-- Bit `i` is set iff `d ∣ s + i`, for `i < W`. -/
def mask (W s d : ℕ) : ℕ := repk d ((W / d).log2 + 1) <<< ((d - s % d) % d)

theorem mask_testBit (W s d i : ℕ) (hd : 0 < d) (hi : i < W) :
    (mask W s d).testBit i = decide (d ∣ s + i) := by
  have hc : W / d < 2 ^ ((W / d).log2 + 1) := Nat.lt_log2_self
  have hsa : d ∣ s + (d - s % d) % d := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
    rcases Nat.eq_zero_or_pos (s % d) with h0 | h0
    · rw [h0]
      simp
    · have h1 : s % d < d := Nat.mod_lt _ hd
      rw [Nat.mod_eq_of_lt (show d - s % d < d by omega), show s % d + (d - s % d) = d by omega,
        Nat.mod_self]
  have ha : (d - s % d) % d < d := Nat.mod_lt _ hd
  unfold mask
  rw [Nat.testBit_shiftLeft, repk_spec, gs_testBit d hd]
  generalize (d - s % d) % d = a at hsa ha
  by_cases hai : a ≤ i
  · have hq : (i - a) / d < 2 ^ ((W / d).log2 + 1) :=
      lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hc
    have e : s + i = (s + a) + (i - a) := by omega
    have hiff : d ∣ i - a ↔ d ∣ s + i := by
      rw [e]
      exact (Nat.dvd_add_right hsa).symm
    simp [hai, hq, hiff]
  · have hnd : ¬ d ∣ s + i := by
      intro hdv
      have h1 : d ∣ (s + a) - (s + i) := Nat.dvd_sub hsa hdv
      rw [show (s + a) - (s + i) = a - i by omega] at h1
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    simp [hai, hnd]

/-- Bit `i` is set iff some `d` of the list divides `s + i`, for `i < W`. -/
def sieve (W s : ℕ) (L : List ℕ) : ℕ := L.foldl (fun acc d => acc ||| mask W s d) 0

theorem foldl_or_testBit (g : ℕ → ℕ) (i : ℕ) : ∀ (L : List ℕ) (z : ℕ),
    (L.foldl (fun acc d => acc ||| g d) z).testBit i =
      (z.testBit i || L.any (fun d => (g d).testBit i)) := by
  intro L
  induction L with
  | nil => intro z; simp
  | cons a L ih =>
    intro z
    rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem sieve_testBit (W s : ℕ) (L : List ℕ) (i : ℕ) (hi : i < W) (hL : ∀ d ∈ L, 0 < d) :
    (sieve W s L).testBit i = true ↔ ∃ d ∈ L, d ∣ s + i := by
  unfold sieve
  rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨d, hd, h⟩
    rw [mask_testBit W s d i (hL d hd) hi, decide_eq_true_eq] at h
    exact ⟨d, hd, h⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, ?_⟩
    rw [mask_testBit W s d i (hL d hd) hi, decide_eq_true_eq]
    exact h

/-- A list of numbers containing all primes up to `15648`. -/
def PL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
  2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
  2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
  3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
  3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
  3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
  3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
  3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
  4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337,
  4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
  4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
  4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909,
  4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167,
  5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
  5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
  5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573,
  5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711,
  5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
  5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133,
  6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271,
  6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379,
  6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563,
  6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
  6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
  6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
  6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
  7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253,
  7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457,
  7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
  7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691,
  7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853,
  7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009,
  8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161,
  8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291,
  8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443,
  8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609,
  8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731,
  8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861,
  8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011,
  9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161,
  9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311,
  9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433,
  9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587,
  9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733,
  9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857,
  9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009,
  10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
  10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267,
  10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391,
  10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529,
  10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663,
  10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799,
  10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939,
  10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083,
  11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213,
  11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351,
  11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489,
  11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633,
  11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789,
  11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909,
  11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037,
  12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157,
  12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281,
  12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421,
  12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539,
  12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647,
  12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791,
  12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919,
  12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037,
  13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171,
  13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313,
  13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457,
  13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613,
  13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721,
  13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859,
  13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997,
  13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149,
  14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321,
  14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437,
  14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561,
  14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713,
  14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813,
  14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939,
  14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091,
  15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227,
  15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329,
  15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451,
  15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601,
  15607, 15619, 15629, 15641, 15643, 15647]

/-- The list `PL` consists of numbers between `2` and `15648` and contains every prime up to `15648`
(a number that is not in the list has a divisor `e ≥ 2` with `e * e ≤ n`). -/
def plOK : Bool :=
  PL.all (fun d => decide (2 ≤ d) && decide (d ≤ 15648)) &&
  (List.range 15647).all (fun t =>
    (PL.foldl (fun acc p => acc ||| 1 <<< p) 0).testBit (t + 2) ||
    (PL.take 30).any (fun e => Nat.ble (e * e) (t + 2) && Nat.beq ((t + 2) % e) 0))

/-- The number of primes in `(m ^ 2, (m + 1) ^ 2]` for `m < 15648`: 11 bits each, 256 per row. -/
def ROWS : List ℕ :=
  [0x5e0a41403105a0b41582e04e0b8150290640a81602f0560c41682e0520a4180270520b4148260580b41302705c0a41582c0480ac1502405009812026054098130240460b01402c04e0a81182104e09413025044080148250500881381e0440901381f050088138240500740f0270480701081e0420841301f0420840f01d0480801002103c07c0e01b03c08c0f01b0420800d02103c0880d0200300741081904206c0b01703c07c0c81c0380700c01802e0740d81903c05c0e01d0260540e81702c0640c0190360600c0170260600a81502a0500b01702a05c0b01502a0540b8130280500901202c0540801102804c0a00d02e048070160240440880f01e0540681101e03c0800e01e044068100200340880c0160340601001e02c0500f01a0280680b0180240580c01603004809014024050090140200400901001c0400900c01c0380700c0180280700c01002805008014018040060100100300400801000,
   0x96140280560a01182c04e0a21382c8470a0160268550a01542784b0aa13c2885208e13822053094124248480b61502684c0941442585208e1342505409e13822849094124240460981482685009c1282604b0821282684608a1202504d08811c2604409611c2504409c1181f84e092138220490901241c04b0981341e84a09a0ec2384108e1282084b0860f01f84a07e0f8210430940ec210450880fc1f04607810c20840080108250410841242003d08210c2003f0740ec1d8430861041f83d0780f8250400780fc1c8430760ec1e8380861081f0360760f41e83c07e0e01f03d0800f41e03707a0e41b04206c0e01b8420660ec1c8390660f81b83c05e100190370740e41a0320780f01b03306e0ec190370680c41b83a0740c01c0390740c41a0380700e41683106c0bc198330680d4170310640d81883b0620d4170310580e01902d0620cc180330600b8168350660c8178320520b8140300660c014835,
   0xd62143b0710e81e8378720ee1c83687c0ee1cc3706d0ec1c0318810d61d4328730d81d4388720d61b4360720de1a43307d0ca1b83786f0d81a43b8710d01d43686e0ec1dc318740ca1b8350680d81d43385e0e81cc350680ec1a83406c0e01c0368550d21bc350690e01783b86f0c41c03786f0ce1843b8690b6180348650c81a8308600da1b42f05f0b61c0380680d81842e0630e01a4378680d81883085d0ce1a82f8640d21a02d8690ce164348660ca1a42b85d0c61882b0610c81902c0620ca1b8310690c015c2f0630c61802e85e0c41603006d0b418c2c05a0a01743385f0ba1743484e0b418c2b0550ce1743105d0c015c3005f0b81682e85c0b61482f8610ac1742e8560ba1702b8620a81802e8530b6160310620b217c2a05f0b41582b0560b01442c8600b41842885c0a81442805b0a4158270520b21542e8470aa1343004c0a61782b0500a613c2c05b0961302c8540a414c300530aa13c2c84f,
   0x12223c4a89b10e2404a09e0fe2504989911c2584b88d12a2584509913c2284c89811625c4a08412823c4608f1182384308412c2204d08f11a22c4a09411a2104508c11e234440811282484588711024c450891122284d090116234470870f221c4e0981202044387d11c22c4588d10423846084108240480841281f44108f11e2344088e11c20c488840fa21c450870f62304607e10821c3c88c1181f04488c116224480781141fc410891101cc4807e0f42483f08810c21c4307c1122084287f10c20c418791081fc4208310622c3e0891101ec3c08b0fc2004187c0ee1d03e0781041f04387f1001f43e8810f82084387f0e61e83c87b0fc20c4008010a2043d0780e62003d0830ec1e83f87d0f21e83c0870f21e03e0771001ec398740fe1f43a0830ea1e83b8770f81cc3d07b0f41f4390760d61c43e0790f01e83786f0dc1dc3a8720ea1b84187c0ea1d83787c0f01c03e0730ea1cc390730f21dc3986a,
   0x1502e45d8b018c2ac598b815e2ac580a91603005f0ab15c2dc4d8bf13e2cc550a91642b45c0a01762b0518b21842ac550b316c268580b11662a44d8b21402dc530a515e2b0548b914e2f8590a41502d0558ba15228c570b516827c598a01402cc568ad1462d8558a71522c0518a61562a45a0b41442cc590a214227c490b11562a44e89e14c2d05a8ad142290540a31402ac598a513c2a45609c1522a04d8b21402b04b09e142298570a413a28c5089a1482a0558a214c2784f8a513c274540a51322a44b8991402b4520a613e26c4b89915c284528a11442785889f130258558a91402684e8a51242285209f13a2644d09b144278528a512426c4889213c2744b0991422684e8a513429c5209e13424c4f09d12a2b0510981502484d0a41282584b89412c2444d09d13627c4c09910a2784c0911282a4480a21422584b09612626c5209f1122604789514024c4a09a1222684a8901402184689512025046095,
   0x1b6338680d117c344670d11b23006f8c418a330658c91b62fc668da1a6330680d018a300658ca1b6364670d419a37c6c8bb1a0334640ca19c338648db19c3185f0ca176364680d41802fc640ca1a4324618c41ae318648cc172338668d819e2f8648d2196314678c518e348610c717e344610ca194324670c916e324638cf1862f8620c11823305e8d218c344600bc17e308648c017a304678c91862ec640c21a22f8648cb1942e8678c41983005f8c81883185c0bc1623005e0c416e2fc648b018e330600c81722e4620ca18e2e85b0cb18031c650bc1722bc610b9182318628b218a2f8610ba16431c660b917a304600c01802f8628b81522ec5d0c118232c5e0ad17a2d8608bc1722d0648b717e30c548bc1762f45e8b91722e45e8bc1522a4590b2186310620b41602e45c0ba1582e05e0ab15e2e85c8a81762dc540c117e2ec598b81542f4520b317c2fc568b118e2bc5c8ac1502f45c0b71602e0558a8,
   0x1ec3ac7d0fc1e43bc7c8f51d23b8760f01fa3a46d8f51f63cc740e41d23b4788ec1ce39c7f8e41e63bc7e0cc1c43c8808e61da3a47e0f41dc35c780e61da388710f31c4380750e21e4388730db1e43a8718ee1dc3a4718df1ea3c4700e81c43b4780eb1b038c788dd1b23847b0d71d83886f8f41c0374768e81be398700e11c8390750de1b83806d8ec1c2354748df1d43746e8eb1f03a8670e41d8394730f61c03bc750d81c83786d8e01c436c6f0e01c8380770e01a237c6e8e01dc348688e31ae360660f11c0374728e51b0380718e21c03946a8dc1d2324688eb198390748d91c0388738cf1a63b0700d11c0334720e71ac3486a8d51b23786b8d61b239c730d81c6378680e11aa35c6d8d81b23386d8ce19c3a4698ed1a63206e8dc19e3646f8d81b03306c0df1a03486b0ce1a43306d0dc1ae3646b8d01be378608d919e330690d519e3786d0cd18c368640e7182330718cf1b6344668d518a3506e0d1,
   0x20c44c8f9132044088292121e4548810621e430800f92184287b90222444c8010821e40c8b0ff228454829002164248010522844488913212420891012104248590b1f043c7d8fa1fc4308510b1fc3e0800f722241c879061fa42c851072084148490f1ec3e48c10a2143f4831031e83fc829042063d0841082123f07f8fb21841c8d1001f84288010f1e43cc849042043f87e1011c83e8809161e43dc7c0fd21e43c809071f63f07c90120a4387f8fc1f43e4899031fa3fc7b90a1f438c7a0fc1e63d4828f72203e4801052243f4801081dc3f8808fc1ec3a87d10b1e83ec808f21fe3cc758fb2083d0720f61d04087d0f01fa3b87a9011de39c790e31f03dc788ec1de3cc7f8ec2023e87e0fb1f43e0790f01f440c781021ea3f4768fa1f03b0810ea1fa440738db1da3b4780f12023b0750f11ee3d0778ee1fe3d8790dc1ec39c7d8f11d63dc7b0e71f43a4808ed1d23c4798df1f63e0770f41e23a87c8ef,
   0x25a4bc931382564549412925a4b0941152704b49892c24e4909412c26245c9c9312504909212022e4a89212125c4689411e25e47c9991c2724788e92d2304648f92d2444ac9311c25447c8f13424245c9211a2444949192823e46c8c1252384689712a24c4988c12f25e4709091d25a4808d9252384a88b11d24a4289c92d25849894112240498901232224a48e11026a4a08c10724c4748e11425e47c8f90e22a48093109238460911142244688891e2664448b11f2464508892024246c8512e2524648d92123a4708310b23c4588b91322449c8c1082344a08b1082484688891b2364348f12621a4549390f21e45c8890f22a43c899072144848911321847c8f9162364388e10f23a4408b90f24c4948392322e480891262024708290b23041c8a11423446c8311420e4408810521e4548511a2124188391a2204488c903226418809102144348291221444c8e10023a3e887903218448851082164548a909,
   0x282530a313f2ac4f09e94729a504a814328c50ca2140272524a014d2925149e93d274518a5933288530a11452704ec9c1342764e8a413927c5149e937298510a8130270540ab14128255c9e941278534a114827e4f49c14128052c9592d280508a693727e4a49f9372984fc9d93e2924cca29362844d89c93d27850ca41372a04849c9462724b89b94327e4d0a110c28054c9a93a290504a19222645449813a24a4e89d1362564e09e93a2804d8a193c29c4f49c1322824d8ab9352704cc9693126a5009f13325a4fc931362644d0a41292664ec9892e24c4fc9212e24e4ec9d1352664b49912e276518939302804f0a01372504c09b92226e4ac9992825848c9d13925a4a49413f2484cc9992726c4f8891372844a89992425a4709594c250480901382344d89912f25e4ac991232604709793624a5009512426449c9893b2424d89411e260474989292665048c12a2604ac939262564a89892e25c4849611a,
   0x2bc598b016a2b855cb11632d8594b71572d0584af9732ea560a995b2e0570b61642ba510b49602ba568ad1672a057cab9522ac5a4b195e2a4598b29642b6558b31592c0570b51582aa538c31422a458cb69622ca590aa9522c050caf15b2d0598ad169292524b794d2b0574a21552ac5bcaa94c29c528b11642a458cad9572ba588a39592ac538a69572cc570ac1562b6578a314f2a4558a996029c554a89572ba548ac9562bc55ca715c2ac574aa9472b6538ac94b2bc530ae94b2b84d8b094f2aa548aa15c2905289d9492a8534ae16228658ca91572b45149c95529c56cac95d2c6544ac94f296528a59512a8520a295729a55c9d1652ae544b014a284570a115128a518ab14a2ba528a49512c8568a694929a534a71492ac51caa1572ac4fc9d148290518a11432ba538a994728e528a41522a4534a894b29c54c9c14b28c528a49412884e4a694a2765249c14d2b451ca494627e51cb114228e510ac13f,
   0x2ec5c8c017b2ee5f4c097830a5a4bd17b3105e4ca17330e5dcbe97030a5acc897d2e8600b91862d45f8c916f3005dcc318b3025f0b31862fe5f4c31772fc5c0b9170310630ba16d2ee5a8bb17b2ea610c09733085ccba95b3165dcbb16530c5b8b51542fa5f0c517b2e45c4b296f2f45b4c01703185d0be97e2bc60cba16a2e4610b116b2e25fcb61612de61cb197c2da5acb8163326598be1763125acb11752d05e0bb9772f45c4bc1742ee5d0ac17d2c25f8c29602dc5f0b296e2d85fcb71722d45b0b71892fe578b21882b85e8b99652fe5b0bc9722ce5ccb59842d85d8ab9752e8598ab1642de590af97f2ca598b396a2e65ccaf9712ae584bf9772d6574b496f2d25a4ba9652bc5c0b796d2d855cb29622ce5c4bb16b2b8598b69752d0584b197c2cc570b71692e6598b11592a2624b416a2d6564ae9582ca564aa9682da5d0b41632d2580a99742ac564b59592ca568b696d2d6548b51562b65c8af165,
   0x33e664d39a134a66ccc99332e634c699a34063cd018333a684c79ae33e628d19a831464cd799033460cc59a2332638cd9ae34a634c299e326688ca18432c660c198d316664cb98c326618d419933e654ca19733a6b4c8195320674c918e348634c898c30e670c9190300680c919134e640ca981308654ca194318688c5993340630cf182330624ce188334648c699c320674c119730c670c5972344640ca9982f8654bd98931c608cb999330644c697e31e654d097a300648c697130e608c6981316604c29a830a620c798c3305e4c6180322654bf98731264ccc18831a618cc987312600c79702fa640bc988304610bf18533c5f0c09813025e4cb184306608be18f3125dcb998430c5e0ce97c316644c198d2f4610bd17f2f85fcc6188326620be97d31c5a8bd98830c5ecc81852fe60cc89812f2634bc1822fe5d0c298934061cc596831a5e8c097f32a5b8c0975318624be9822f25dcca1752e85d4c1184,
   0x35c6d4e29b236a6c0dd1b63566ecdc9bd36e6b0e01c8352718e51a537c6b8d49d135a69cd29ba3546bce11b335e700da1b136e6f0d49a63546c4dd18d358728e01b532e670d91b5364698d79af3746acd39b035071cd89bc3326ecca1e637c6dcd299c34c68cd69ce36e6c8db99f3726acda9a1346680dd1b5352704d41a633c6f0ce1af3406a0d51bf36e668d49b536c694ca9a33466b4cf1c434e6a4d91a33246e4d519c346680dc9a93286c0db1b135c638e49ac34e68cd799b33a708cd1b636c690c719b344688d899436a694d49cf31c670cf99c36865cd999d34e684c79bc356698c899f33a698d91b42fe63cd59ba3766e0cb99f35267cce9ab332690dc1a03646b4cd18c358688d198d34c6a4d41bb3246bcc619535c670cb9a136c630cb9a3332664ce1aa31e640d79a0352660c11b333c630d01903246b0d21a0330640d299332667cd319634c690d119f3326c8cb1922fc630d59943506a4c51a5,
   0x39a73cee1cf3a675ce01c53dc744ee9c5394730e69d037c6f8e31d8392788ed9c83ac71ce91cb3b672ce51c9372720ed9cf37875ce71cf38673ce29cc382740e91de3ae710e59fc38c73cec1af3c073ce01c439c798dd9d239a738e71d237e75ce79c136a710df1c8384734e01d0382744e19e038e704e19e03aa6c0e71bd3946d8eb1d1370734e61ac38c6e0e19c0362700e19be380748e49d6392740e31d53766f8e99e035c70ce41c43926b8ee1e0366704d21e23886f4e01ba39c6f4e19b539c704e69c43aa6f0e09c63846e8e29dd37072ce01be388718df9b337e6fcdc1c9364700e51b63866dcd79c8374674ea9ba3766f0d61c83726dce61b738e714db9b839c68ce39c438872cd09c4384710d69b03826dcde1be3786d4e09c33886f0e39b036e6b8db1c238470cd21c337e698da1b13786a4d01c63606e4d19c337c6e8e29c934e69cda1b4368704d49b435c6fcd61b0340718d01a437c708d91c5,
   0x3e8798fd1dd3ec7e8f79ec3de754f91ea3d47b4f31f63e47d0e59f93e27c4fb1fa3d2788f49e13a07d4e81ec3c47a0f79fc3d67acfa9db3b278cf4a043d8774f61e73d47a4f59d33e275cf09d639e794f69f03d6758f79ee3c8774fb9df3c27c0fc1eb3ce77cee1df3ac748fb9dc3dc790ec1ea3ae760fa9fc3b4728f09d03e07acec9d13d479ced9e33de780ea1d23d47d8ef1da3ca728ef9f03bc7ad001e63ce7a4ee9db3c6768e49e739e794ef1da3cc784e71dd3cc78ceb1dd3b076cf61e43b475cf59cd3c4798e79f83ae754ee1f13c674cf59dc3c07acf51e03c473cf11dd3ca72cf01ce3927a8e99cf39676ce21c73b6784f09dc390750f59cd3b8750ec9de3ba798eb9e33ae7a8e69da3b8718e79c53947d8f21d2392774e81d73b671ced1e0390744ed1ca3b8770e71e43c0714ec1d23b4740ea1c63567b8f29cd394754e91c53ac75cde1d7396758d91f63a4754e81c23c2708ed9c83e6750eb9d5,
   0x434871042013f67f8f89fc42c8090f1fe40c860f9a013dc850f8a0d41c834ff2204327cd099f2418768fba0c41088501a0541c81902a004228110a1f841c7e5022113ee804fa9ff3fa7c0f320b3e6849061e441482d079f44087dd031dd3f87f4fba0a40c854fd20041e7c50b1fe3ee88d05a0d3fc7ed011e03fc7f8fa9ec4127e8ff9f53f2839061da3fa771079f73da7f4f81f83d6804fb20a40083d03a0b4327cd049ed3d680cfa1f03fa878f69f53d67c4fb9f03f87c50da0a3f07d0f71e53dc7e1009df3fa80d011ed3f8794ee9f0414800fb9f83c07d8ff1f441a79101a033dc7e8f41e642a804fba1140879cf52013ea7b0f5a0a41c7d4f99fd3d27a4f6a013c08210a9f13fc808fd1f43d87f0f01ed4047e4ff1de3d47d4f09e83c2798f41ea3da7b4fc9ed3ce7f0f31f53f2810ec1e93ce7f0f99fa3e27f4f11fd3dc7c9089ff3dc7c8f41e63fa7ccf19df3f27d8f01e33e2770f52023bc7e0ff1eb,
   0x4428410aa1f4548411c21b3fa89914a1047884d16a0543284d1422d4348a10922e4608691323842e85512a0f43288913a0e42e86d14a1f4668291d2134228310aa1945884908a1a45684509a2643089d16a2646e8e106a2a3f48451d2134128611a20e44e8750ea2040a8411ca1b43088901a254288890b20343a81d04a1842c8610b22b43a88d0420044489908a0544a8250ea124248a50720e3e887d0221a45289509a253f28650420343a879062224328110ca184568550920e43686d0c20045483d0aa124488810c9ed44a83105a1243a8650221c4068750c22e4068610aa1144485102a034388690fa0940a881069fc41485111a00442875049f14247e901a0841480508a0c4227ad0fa093fc8310d21c3f8881101f842e89100a124487ed0320742e83d112113f8839002114208290620a4107a50e20d41280cff21541e844fca223f87e500a194187e8fea0b410888f82143f280111a023e483104a08,
   0x4888cd1724b47e8c92d2144808f91823d494925192354768892124d4948bd26a344788e116a254369311b2594608a12123849a8d91ba5647e9091ba384569250d23e4328a128a4e46a8f91c21f4868d11421a4908b91fa364668fd1d25a4788a91923b4508d91a2324708f917a434628c91ba394aa8d514a2e46487d1523544c8e1192394748ad1aa3c49a8d915a4046084111a554568c917a4343a919182464668d51ba32464895242214668b914a2a4428c514a394488b1182224608850aa4a4628e91a21646a8cd15a284448a90fa2c41887d19a3345487918a2f4508d90aa274348450fa164928bd1da2d4688e11122744887111a404988b91d23042e8c5122384408c11521e4808950ba2745a8d51aa104668c91322b44e8d11921b47a88117a1243a8c109a4643a8b91b21945e86d15a2843687101a2543a8d5132404668c910a1445c8590f2324528b10d21746c8550b22a4388951a23a45e8d90c21c,
   0x4c691d28a534909812724f4d698d1c2634d29212925449e9a12aa4c49c941332674a290124a664c49551da5a4c691129a414da93d2ca6b4a897927a564ac991302344ae9852ea4a4d48cd11a5f4f092d2325049a9413424c4889353026649290d1ea474a09893226447a919222424ae9753023a4768f52f24a4c095d232424b893d2a24445a9152023a48096525a5c4488e12023e4d697d222594a09412f2414668e52b2654768c9342574b48e522256446929242404a8909362354848c524a4447691d3025647094514a5c48e94d1fa694ae9612823945e99120a3748c8e12a2424689692424e47694121a514ac8f11523a4729112224949892d24a3e4989252124447292525a444c891519a4e47c96525a4646292d2722a4ae9592425842c93d1fa1f47c92d20a5246c92d1e2334b093d2323e4768b11ca4248c8e12fa424a28d92623c4468ed0fa594768fd15a4c4828f92023d4608e514a3d4788c522a53,
   0x4fc9b936a744fa9cd37a794a29a93b2764b299d342814e49a931a575069c133a774d09f93ca6e4baa1134a634f49bd2ca6d4e0a7142a504d69953ea6c512939342734c49ad2f25f4bc9b13c2704fa9cd36a7c4c69e936a7c4dca05262534e29953a2754de97d27a764f69bd342404b09e540a7b4ce9792f2794cc9d12ba6d4e89e13aa644fc9d52d2444da94d35a6749e9a9312494d2a8d3e2554f295d29a5c4d697d2d27c4ae90d4a2724de99d32a6f4c29b137a6c4ac94d2fa6f4889d13b26a4c69bd30a734849b12d2744ac9693025f4da92929a674a896137a504e091930a5a4b69e92e26f4bc92534a7a4ec9793725a4909812da6c4d09552c27b4ca94931a5c4da98127a734c496935a674949653225b4dc9053b2464909711a27c4ac9153a2544c095933a674be951222624ba94d35a5c4de9512626d4d29b526a6a4c89151e2534ee9c934a5c4b6999292374c49892d2664a096d35a554768f92aa67,
   0x4f4a0949a92546a1147a7f51ca593ea8b51caa94c28f4e2a1d4827f4fa9e94427551c9e947a82504a4542a795209f955a65534a19552994fc9c145a9450aa0d48a804e49d13e297530a254527e4dca553d2664d8a1d48a875129ad3b2844f0a2941a71510a3941a99520a313e28a4f2a55492704faa093ca7c518a053ca7f50c9d54baa55269c947285528a2d422934cea4147a8d5049b54527e5069ed2fa754b2a4d4028d4de9fd41a77534a153fa874f8a413da824f89dd4128b5189e9422734d8a4d4228b4e2989422a14e6a4535a834f4a4142283504a612ca9653a9c9452624fca5545a8752ea013d2744f29c1372714ca98133a855349e5452814fe9f14027d4c2a35382814f89f13626e4e09f945a764d2a0d4026f4fa98d412594b49c13c25950a9f94d26e4e89fd3ca895289bd3fa884cc9ad27a7b51e9b1382594ee9d13326a50a9c5342864cc9c12ea7d4f69ad3b2784ee9d12ba8949c99d4ba6b,
   0x50ca0955299546aad55aaf540ac9472a756aac5512ab554aa15da8e552a5d59aac544a314fa83544a654a2a553ca9957a92544a3d512af540a494529253aa754f29a54aa914fa9f50eaa14a28a55ca7d4f29e534a21442a5550a0d4f2b6538aa550a875a4a9543a94564a9d58292554a4954299532a89522a851ea515029351ca5952aae556a4d3fa8f520a715329a546a5952299532a79562aa52ca814c29f538a655a293520acd52299520a7544aa4530a7957286558a3d57a8a528a5545aa14f0a6547295532a39532ae53eaa14ba8853cab14b284534a793c294514a7d51287502a914828b528aa54da8455ca313f28f522a914a2a1542a6141a98530a394ca93502b05442a8504a254da8354ea2d452a5514a5d4828753ea9d45a96514a5d5726d518a153f2924f8a7554a864f6b0d4d27954ca4541a905069d145aa44fca7948a925269fd46a8f4f8a114d294540a69452945509dd45a9c50aa2d42283,
   0x59ab1563ac0590a51712b9598ae1662bf5a2aa1562a6598b6157ad558cb3d672c3562a9d55ab958cb6d592bd598af95c2c156eaad64aba53cafd562b0580ad95faba554b0d64ada5b4b555a2aa57caf564aaf594ad563ad655caf5632c7532a7149ab456eb1158a8a5aab05512be584b89572b9552a956329853cb315e29e564ac55f2d8564a75622b5540b1951ac4582b115d2af582a4d5e2a053ab1d572b75c2ad550ab75b4a896bac055aaf15aaae534afd4cab7544af9512c4584b0d4f2a2546ac165aba5a6ac553aaf560ab55d2ba530a8d57296568b15512a752eb2160ab0546b3d5d2b051eab5562b054eb115eaa3562aa151aa3546ae95aac4544ad55729d53cad1592a4548ad55daca54ea8d502aa568ae95ca9d52aad1592b354eaf555aae54ca65582be542aa553ab3560a6d57a9a532aa5502a953aa7d572bb53ca2967aaa55ea75602c2578a594c2a5546af9532c9522a314a2aa55ca755aa9a,
   0x5c0b5169aca586ac9682ee59ab7d782d559ebd5702d95cab91762e55eab116cad75ceb0d6dac85beb1567ac1586b7572ab85d2b7571ad558cb3d682bf5c4b596dae657ab8d74ae85aeb9d83ab75beb09692c15beb096e2c35b8b8d6eae25a0b9164ac859ab2166ae1588b7d622c6574b11712cf5a4b21672d4590b25662cd5aeb5d70ace592af15a2d95a2b8960ad05a4ba57a2ce5b0b295fae6560b6d712c75d6b1d60ae057ab3d752c65a6ac965ad8596b6d70ae760aaf956adb5b8b75662b35a4af16c2d3592b795ead15aeb1d5f2d957cb25652c3592ab95ead15c0b4961ac95acb116e2e1580b2d5f2e158eb4d632d759ab39732cd5a6af5622d0570b2d5aad2590add5d2be56cb05712c7588b1160ad0586b715d2c0572b81592b6578b695c2da5aeb196b2cd56eb3163abe5aeb7d5eac5586b0963acc55cb8d64ade58eab16aac0572acd65ac1562b395bad3574ae1572be59cb395daa557ab01612a6,
   0x5dec558d2ef5bcbad7a3065cec1178aec5f0b6d77adb5cabd17a30d5ccb79752fc5f6c5d803125b0bf967af95a6bf578b095d6b6d7aae8600b717b2f45ecb7578ade5a8bd170ae45bab61733095f8bed7c2d9602c2172ae1614b9d7a2eb5d4bbd6f301606b9171aff5d0ba56eadc5d8b9d782e95e2b85842dd5dcb9177afc602be9672f35c6b716bafe5a6b816d2f65e0b8566ae1592b99792e05a4c39772ec5ecb4d7d2d15acbfd702db5d8c0570ae65ccbb16bad65deb716daeb5c6bb178afa5c8bb56baed5a0b417d2ec5aebc163af3612b957bad562ab556d2ff5b0bb16eafa5fab7569ae05eabc9662eb5d0b1d75ada59cb2d72ae558eb5d64af65c8b256e2e55fcba96eaea5c8ba9752dc5b6b65762e85dcb81752c55caac9732cb574ba5782d35aeb7174ace5b4ba17d2e758cb656cad659cb6d722ee5c0b1d752d25acb3d63af1586b5d782ef584bd56d2d75acbc96f2df5b4b356c2e8598b7d76ad4,
   0x610c2d7cb105fcc5d8fb025e6bfd85af7626c2985b02614c9d7db0365ac917cafb5eec457eb08628c8578b08616c4d89afc668bed812fc5d8c718eb115fcc3d8e307652c1d7b2f05dcc11812fc644c1585afd61ec057532362cc457d2fa618c1d8131462cbf98baff5ccc198bb04612bfd86b0861ccc179b0460abe583ae9658c1d8aafe5debd98ab085febf98c2f3602c5583b095c6bd97f2fb5febdd88304620c11802fe5e2bd57baf460cc158b2ea616c2188ad95debf57bb1560ec758230d5fec556fb1259eba97f31363ebb17fb045f2c1d78aff606bad8caf264ebd178b00608c057faf05eac498ab265ceb8d822ef5e6c757d311630bbd87b0d5e4c3d833175eabbd7fae65d6b8d82b035e0b9d83b2d622b8180afd5f6b897e3105eabc97e2f75ccc05872f9598bfd733025bac45852f95e6c09843115a0c0d81ad460abf9882fc608bad7cb085d6b81792f45fcc156cb145f8b95772f65d2bf9722e4,
   0x684cc5a3b12672c358fb2565ec9d99b1f660c7d8f323620c659f32f648ce98bb0e64ac3597339606cc581b24632c9d86b1b654c759fb34624cd58832d686cfd80b19644cb98bb32618cc18532c63ad018eb2b654c8591328650c799c317604c798fb0a63ecc992339640ca18e30863ec9997311626c5d86b2c668c798cb2a60ccdd7fb2c60ec119ab23620ca58a30d686c718a34a628bed95b1e630c41a0315626c598ab25608c9586b20642c9595b2e630c598cb2c62ccf191b1063ec319db1b642c8d86b2a640c797fb18616c918431c62eced9a30e644c4d8830c630cb982b10664c758031360ac5d8e31164ec3188b00656c9983af766acfd8532d614bf187b0561ac11932fa684bad7f31162acd18b2f6610bc99e31f65ec158e3185eec1984b1e63ebc99031e614c698ab1a63cc318d2e4604c997932060ac398c30a654c8581af15eec4589b03626be58eafc616c1581b0b628c6992b1a614c8984b10,
   0x676d3da6b5b696d1da6b3e68ad19a2b71662d119ab1c646d199832e686ce9a1b4b67ed158f33864acdda0b3d6c2d4d91b6a682c799a3596accd999346646ce1a8b3366ac659cb2a68ed3196b4166ed3d98b3b638c9d9ab3963ed159e341654d659f329690c7d9eb32676cf1a9b36634d25ad34e664d158e3186a6c7d9db33664cfda9b3064ecb1afb3d686c799533f642ca99fb2765ccd19832d63acad9f32d680cd182335696c959a34d676ce9aab1469ecf584b2d66cd8d9a32b62cd31a2b16686ced98320682cf596b1f654ce19b32a658d1d9532867eca195358654ccd91b41662c8d90b27678d21a5b24676c39a433164cc6d9cb26648cb5a5afd68cc959bb39684c799e33d638c319ab24640ce99032269ec3196b1767ac299e3216a2ce993b3261acc19632965ec85a1b2062ad118db17694ce5a133667cc6d9fb32640ccd8eb1b63ccbd8132e678c3da4b40630cb19a33b652cb183b1b638c919333f,
   0x6c6ce9a1b586b2da1a636f69cd05beb756b4dcda6b766a4dc59b36e672cedbdb6569edb9a436d6c2cf9be3656b2d1dadb426a8d09b2b4b6eed71a7b6766ed0db63616bcd05adb596a2cd5b0373692d29a7b5d6c6d81b5b4b684ce1aa34d6b2d69a1b536c0d89a034d690d3dae3516b4cf9a634d67ad41afb496a6d2d9b34f6b6d35ad34b6bcd81a2339676d899d3436c4d519b37769cd3dbc362694db59bb63694d15a4355688d21b9b2b6ccd85a6b3e690d31b1b38680cc5b634b69eda99eb34668d15a8b596a0d9da135068ad95b4b656b2d5da6b376f2cf19c363686d9d9c3406b8d3199342664ce9a0b42680d45a83266b4cf1a835c638d459c33f6b8d91a4b536a8d65a9b576b2d3198b4f678d6dacb3568eccda5b41680cc1a2b4e6b0d2d8a34a6bad55aeb4269ed25afb42674d69a8b44660d8d92346664ccd9cb45676d0daa34566ad6d9c34269ecbda9b44676ce191b466acd019fb49658d29a0b27,
   0x6d8db5bb36f726dc5b537a6badcdc0368706e41b7b756eee2db1b7a6dadc1ac3776ecdc5a1b636d8dc1ba36e6e4d8dbfb716fed59a5b6f72cdf9c93696e2d89b636d6c8dc5b1b5f69ee71b4b88706de5b9342718db9bfb566dcdd1beb6f6a8dd9b9b7f6c4e05b7b596aadc9b0b8c6aada9b4b7d6c6d85bb3646a6d89b5b5570ad25b3b7b6e2e09b934f6d0dd1b4b626c2d69a334c6eadf5b33666f2d9dab33d6ced6dc13426ccd85b335a6e0dd1b736170ad15b935e6d8d85a7b836e4df5ba35a6c8dd5c2b576d8d4db5b5f6dcdf9c63496f2d6dad36c6acd45b5b696eaca9c035d700d39c4b516d4dc1bb36168ed39bb3836e6d45a437f6e2d51ab3596bada5ae3596a6d95c0b4a6c8d55aab616b6d91a83586eed89b03696f2d8db2b466c2d6db43596aed19b63806ccd39a5b596e8dc1afb67686d89ae37d6aad259eb606aed9daab5b6ecd69a534c6b4d31a53686d6d39a5b426deda19fb40708d91a5b54,
   0x754e0dcab7e716e21c6b9b6f6e15c5b9a6bae65d1ba76f4de9c0383730df9c4379706e69c1bb06fce09cc3ad6f4e19c0386710e85c238170ae15c1b7f760e3dbcb9172cf09c43696f2e95c6388742e89be379716dddc6b72752eadb9b91728e3dd2b71702e89c835f71ce69bf39871add5c1b80700dc1ce38a6f0dd5c6369702dddc5b7b6e6e01bab7d760e75c339f75cd95b6b63730dfdc238e72ce31af3ac6bae2db537f6f4dfdb4b6d6fae39adba5738e19bb3956d4e3db737f74adf1b5b76710df9c1b7b6bee05ad37b700e05c638270ad4db9b756ace15b4b7f706e21b23886dadb1cbb84710db1bfb826bce11d43886ead81bdb986f4d41bd38f6e8e31bc38f6e2dfdb7b6a702dadc735c71ce11b43a1700d85ca36b728e2dc637a720df5b5362700dcdbfb696f8dadc1b6b704ea5a436f6e4e25bb3926f0db5c5381714d7daeb716fcdbdba37f6d0e2dbd38b6ead99b5b6d6c6dd1d33666b0dc1bd36f,
   0x752ec1c4ba973eed9d3b9b76aeb9d6b8a6f6f09df394772e8dd937b752eb1cb3a7746f1dd4b8e724ec5d9b93730e89d2362772e95dbb97722e9dd7b60702f35c83aa766e95bcbaf780ec1c3bbc746ee1cfb9376ee45d1baa742e89dfba2720e51d4bba724e6dc73b8732e29d2b9b750e5dc4b85748e75cfb89716e65cbbb871ae5dcd392796e3dc53ba72cec1d33a572ce09cbbba740e89ce3a171aec1d7398724f21d239f74ceb9cbba774ede5cb374746e45cbb9a6e8ebdccb8e72ee79d3b6c752ec5d4b95740e0dc238775cea5c83ac6e2e61c23b26eee51d53a06e8e85c7baa6f6e59cd3a9712dddc5ba0746e95cc38273ce79c9b7d72ae4dbeb9972ce35cc39a730e41cb397718e15d1b8171ce21d5b89710e6dc737e742e45d2b9e734dedd2b9e6fae65cc368710e95d139a70ee4dccba26bce5dc83b0710e4dc3b8d722e11d6398724e79cb38e726dc9ce3a7708eddbf3ab714df1d2b9872adf1c9b65,
   0x7c2e5de33c2766f15e4bca790e89e23ba758ec1e93bf752f09e5bbf7a8f59d53c277ef11e33b4788f05d73e67a2ed5e93b775af0de2bdd77ced5c7bbb766eedcfbc2778f71ec399752ee5dc3bb788f41d5bc477cf11d43b8770e51f33c878ae51e03b4782e45d3bc0792e9de1bac79aef9db3bb75eed9d6ba974af59df3ab760ed1d03e2748e15cd3b775ae99dab9d7aee89ddbb978ceb9e0bae768ed5db3a875ee65debc677af21da3ba724ef5e33ce76aee1dbbb4784e4dddb93730ee9e23a676aec9e1ba0778ebddabb4768e81c9bad746e89d6bbb740f01dfb9479eeb1d63b775aef5d9bae76cee1da3d5744e5dcfb9d784e9de7ba6764e2ddcb9173aee5d73d3742e89d1baa754e5ddabac754ea9cfbae74ef51da3ae73eec1ebbc576eeb9d2bba742f2dddb9c7a2e6dd9390750eadc73bb754e7dd8bbe742ef9d83986deebdd6389720ecdd2bab718ed9de3af740eadd8bcc6d8ebdd9bc078cf21cdbaa,
   0x7c0fd9fcbc27b0efde7bd3790f99f73f978ef75e9ba7762f41f43dc794f2df2bed7aef1ddd3f17bee75ebbee7beee9e03e37fcfb5d8bdf79af69d6bf6790f65e83d37dcf51f43de77ef25f23b877ef09f13c77aef4de83cd7b0efdeebef7b8f09fa3bf78cf1dfb3ba7a2f15f3bbf76cf29d83ea79af49fb3d9798ee9edbdf77cf55ddbde79ef89edbe8776edde6bd374aef5edbce7c0eb9e1bdd75cee9dc3dd784ef1f63be78af89ef3c277cf5deabd477cf19e93b37b0f9de93cd7d0ec5e13d378af15dcbed7b2ed5e4bc4774f2ddcbcc7b6edde53d576ef55dd3bf79aefde83b679cf9de33c874cf41d53d2788f2de13ea782f45df3ce79eeade33bf7bcf69e1be379aee9e13d4780ef1de3f0764f7de0bb875cf09df3b876cec1ee3b6750eddeabdc7ace61d53c2756f39e9ba77b0f69e4ba4794ec1d43d1768eb9e53b977cefde73c8764eeddd3c6748f51e03d67d4eb9d73c478cf7dd63e174af4dea3c4,
   0x7a2fb9edbe0804fcdef3e1806fb5f9bff7f0f89f7bed7eaede02bd87eef6dec3f1830fba0b3ed7d2f59fb3f27bd001fb4007aefe5f13dd7cef81f33ea7f8f49e8bd879cff9f13ee7d7079fac1b7b9015f14007e500de1bf180302df63e37dafd1d53eb7d2fd9f2bfd7acfb9fbbed7bcfb5f0bff7a8fa1ed3f978f021f43f67bcf51e53e67d8f69ec3da7d0f89e53dc7fefa1f9bd37ccfd1edbda7df001f6c027d3079e6bc27b8fa6073e77d5009e63d67e0f95f93e57f0ee9ff3cd7f2fc9e73ea7aefadf43e27d8f65e9bd27c0ea5f93cc7af015e63ce80cf39fa3f1800fb5ea3e27e6f39fbbd87a7001edbef79af45f73d27aef35fd3df790fd5e6bfa79efc5e0bd578cf8dfd3eb7c6fd1eebee792fbdecbc9788fa9fb3ce7aef61e9bed7bcfbdf9be77d2f55f34187a0fcdf03e37a8f7de3c077f2f55eb3d27bd001fc3c47c8f3ded3d57caf15ee3e779cef9e53e67c8f51fa3c47ccfb9f4bca792f45eabf4,
   0x7eafd2083de7fd05a04bfd808fd20bc097f8ff5f9c0a841015eebf6848fae0b3ff827086043f38210ce073e68490060a40e7f2f920cbf17f70ae0041182f05a00c1583b00a04bf9823041ee40d7f50960ac097f4fbdf5bf27d0ff9f03f982108200bef804fbe0141d80500a1ac1f820f7219be77d5019ffc23811085fa408832fe603c00807059f7c147f4ff6054037fafddf5c097d2ffdfac0c826fb5fdc097f10a5f1c09803021ef3d47f6fddf64087e5055fe3f780103df7c0b824ff5e5bf4816fe9fa412810ff1fe3e17f0fc2024187fefadfabf4820ff9febf97d6ff2023d0854fd1fdbe27f4fc211bf87fb01a02c107cd039f74097b0fd20041e7b2ff5edbfa802fe1ecbe37fcfde0c3f0812fedf43ee81ef99f63fd7fcfedf640d7a9071f43f780d011e93ea7fefe2013ee7d4f95f2be582d009f63e3824fee07c007def72074117ecf4a09bfc7b6fe9eabf77e5039e1c0f7e0ff5edbcb7dcf7206414,
   0x84f0b21d3fa84306a2441887305e1042183b0a60cc1885706a0f40d84d0ba183f7883019fdc318531320a45083b05a183fa85310e12c3082904e26c088130b61041780f06e0841e85f02210c137f50b612c198790660b4098290e21a43184702a0ac1483b02e13c2c86cfaa19c2d80b0d9f94077fafc610c048470ca0c3ed86309a1442a7fd0ba0fc1b86906e05c21876fea05c3082b03a0e4188350aa04c18849085fac1c81503e09c108050561b4078010aa11c1984304616bfb8270021dc3b7eb06608c10824fb604c0c80d03e04c2f85b0d20d40083509e043fb85affa0d42381903a04c0380f06e07bf782d0a215c1884b0421a42281f04e07bf383d0060e40f81cfb200c2d87704a0cc197c70960740f83b0b1f4c1d85103df9405848ff2004187db0120ac0e84d0bdfbc0b836fde0742382f0b20f3f0858fe9fac2582f09a01c118270d9fb41583b0560ac047d302a0ebfa82f07e064077e6fce04400,
   0x8510de19c9088b1322343485b0f231c448330aa1dc3b88f1960e43882d0822bc118450de1dc4d84f08a22c338bb17623c2c82d0aa1242c8750562f44786b0121242b8730aa0744f83913e1144a86113229c348530fe2444384310a22c3b8490662ac3c8431721cc3882b0c613c218651360143082d0ae1c4138d11661342083517616c508490be24c2183b0fe1bc2686b0d62345286b16a19c5787108a20c3386f0961143487709a2ec2c8250060dc3d82f0d2154148890c20f44f87f10618c3081b0be16c168810f61744b80306e1dc3886d0ee2543a85512e1a41283f0861a4148510f62741b8550b21242088b0c6113f781713219c228690b60dc1485d03e1544287506a19c388590ee1cc3d8310d612c1783d00620c198470721041e84309a23c1a8690fa12c4685b0da0c42b8010da1843081f09a1b43984b09a0543b8190a2183f385b09617c2987d0c21cc298650de25c3982d08a1cc238170da10415,
   0x8bb1c62dc5987918a16c608ab0aa224668d114620c5f89d13a2bc538ab1562245a8a715e1dc2d8eb1663d47b89713a1a47c8e70d22446b8ef11238c6a8a10ea3c4388ef11a1c42f8c714e1c4618871de244328a914a114518b10ca28c5188f1a62d4478a717a33c3c8a31a62bc2188b10624c5c8750aa2ac608b31362ac478710ee2244a8a51761dc6a8911220a4668c910a2c42e8710ee38c408931122cc4b8bf0de2cc4386117a1f45c89517632c448cf0ae2ac578db13e1643a8a912e2cc4a88f1122c4538a71b21c4638431222d42a8b31162242d88b0e22444f8890562745886b1122b44886918e1a44388d13a20c358811ee1d4488770a22644388910e27c5a8ab0ea1e45c88712a344418791521c43e8290c22fc37853166124438831021143287f10a2743a88114219c318710de17c3387110220c3588f0f62f43a87916a27c338830c622c3986b1461fc4688310a29c3687d12a0cc4c83b0c623c26,
   0x8e91562b49491f18a484778c71e234c8c8d3192344878c9156534848851ce334538f51e23cc419131723c46291712243c8a8df25e2b44d8a716e3c46490d17235c7c8db1f62e4588f31fa3145d8a11ba2fc758b5136224778db22a36c638e91323245a8c71d2294528eb1b64047f8bd1f6314708f11d2354838cd1963e4a08971aa37c6888d2222b4509131ee334438a312631c358c11823cc498e51a62e4588c51d62cc778fb1e62cc7589716a3043b8eb11e324848d913a2dc798cf15e35c429151ba37c858ab1ce2dc7b89f12e24c8589120e3d4308b316e27c608e71b61c4588c91263045e8e90e227c648e91522bc848af176314638bf13e334378bf1ee3d4398911164146d89f1222f4428bb21225c458cb12e2e43e8c3146344488b517e36c588bb1862f45288b17631c3a8d91461a4688951362fc4c8df10a36c618a71123a4348a10de324798a51563545b8b91162b45f8911323a45088b1822044f,
   0x94325a38c7e8fd2a64249c8a72163ec868cb22e4bc808e320a47c908db2923cc5690b2864ac7f9251da3e48b9291a23ac9d8fd2323bc928c520e364798e538a414828dd1de3ac6f8df14a3847c8f31a64bc8b939202504738d921651c7491d262354788d3212404529312563a4688df1f2364a58e119e32c7d8eb29625c8d8ed19a26c818fd1ea49c8c8eb19e3f4748c523242c898d319a47c5c8dd1ee48c9091b2364ac7b8d31d24fc669031623e4898b52623a46890b2a230c8f8fd1ea3c48c8f1166434858cd1d64046090310237c728fb22a384b48771a63349a9151fa4046190b2d62fc799291d63249989d136514698d925e43c7b8db1ca47c7d8fd16641c758d517626c6490b21632c3f8b11ea3e47b9052aa2d43f8ab1d23148f9031864344790117e404608fb2762ec688e7216474569111922bc6291b1da38c588f719e4b4888af11e3e4458e31c64349a8dd1ca2b4458a312e364848bb11e3e436,
   0x92522a58ca694d29e5a4c994926a504aa9352b6574aa8d51f23d49f90527a4f49b94327a53c7494f2864348c94f2be41cb490921a46c749291fa674969512a23e4978f72c656cb795f2964ec749b925e4ecab97123a5148294328e4649a8fb26a45ca19512464ac8e9751e651c8f94d29249c8f92725a584a69271da48c8693120650c719032564c49294f18a3fc9291325a3ac989531aa434919192da55c9b8dd2465148e8fb28a3ec9995d2665849c9011da324b793b20e4b46f93730e4b48b8e923e4d4a29152763749c9172c2454689192f656cb68db26a32c8391928e3d48798923a4dc878e721254c9f8af2364ec6c9072764ec8291127246c9491f1e63c49c92721e42ca394521a4848b9511b63dc849151da3ac8093b19249cb98e528a4d46594b21e4648390b23e3ec9c92f24e4fc6591523a40c828f1222424a890d2823eca791523252c7a94b2a64ec908cb22639c649532463cc9d8bf22e48488,
   0x9452de554c59772da4e4b497129666caf95b39a614b29133324e4ab9e72ae5a4a896d33256cac94f34e51cbd957306584bb96132a57caf9992a663cbc98325a56cbf98936653ce196d2de484ba94b29656c8b95d2f25d4959632d65dc9b98330e51cb69733365a4ba97b25a5549c9772ee4d4a996931a54ca597330a52c9f92930a5acb496d2d655c989ad2a652c9d8f532a4dcb09452da56cac91b2ca6b49b99b30e5bcba9752ae5649694b25247caa9cd2ea48cb19512ca6249d9632ae5b4b89512c65ccba91b27e6b4a09472da4dc8a939326524ba9712aa424ab963332554a89672b2484bd9552fe5149892d25256c9c919246584c99312ce61cb79412f2534ae9192c65d4b19a32025449490921e5449a93923a5249e9531b65749f9772d24bca78ff2425cc969472ba5bcab9432c6524a19572ee45c928f92ea4ecb996125a46c7a9392e26847c93b1ea584d392b23e4ec9394736e2d4a29052a643ccb,
   0x9ad29a694bd96b35267ce29b338a654ce98533267cdb95d2ea66cee9bb29271cd0a0d2ea60ca69e330656cc999938660cc398732e564c59812da64d0999b37a6fcbf9a335a60ca09a736a5fcc097535265cfb9a335651cd9991276714b49d330a5acce9df33e564fa9b1296674e89b930a65cb599b2ea784e4989346614cf96b3c2524a89bf32a514c59c92d270cc99772d6694b696d322634c2957356534ba9af27267caf96f31a55cb496b29a6c4b59613fa60cf690534e70c9c98d302624b59853be54cd996b37669cb19bf2ce5a4bd9ab35a664bf9bf2964c4cd9452a26ecd89633265a4b39b730e5fcd09b13326b4b49a931a63cb698f3ae60cc09c528e554be9992c6614b49732865b4a59a92a6624a395132a76cb397f2ca6f4da9b32a65ecb693134659cc19552ee6c4bd99d306434b59732ae5bcc195136e614b19c528257cbb95d28e64cac9312f2594a495731a65cbb9bb2ea624c49872fe4a4c0,
   0x9b936e6f4dd9e33ee834d79553fe784ee9af3da7bcfb9eb2da684d69c932e944e296b36e704eb9c52fa634df9ed3ce6dcd398739e7cce798f31a6dce49913f66bd189a5386794fd9e540e71cee9ef2fe6951e9a93726ccec9673ae6dcf39c33426bce29ab37e6a4f69d331663ce799d3c2754e79b132287cef9b13a6764e09bb3ca87cef9db38e7f4ef9c92de75cd99bd2c27fcfd9bf276774e999739a664de9c13765dced9933ee6c4b79e33466b4de9b132e69ccc993312674cc9d539277ce198134272cdc9af2ea714d09dd312604cfa0b3a2724d29e331a704da9d73a2774d79bb37a6ace79cb3e665cd79a337664cdb9653126d4df9bf3f268cb59cb38e6c4ef98335a864ce99539661cc09c7416684b59ad38a6f4e093134a6f4cf9cb322714b699539a5a4d299b36e67ca999f37e594d1a0931665ce4a012c2794e396323a5ccb79bb36e61cfb9db32e664f29613765acd99953c26e4c79b32fa5ccef,
   0x9b93e27fcf5a1540e83d179bb3d6864ed9d73c283d3ba193f27e5089bd42a83511a1741e7cd0fa053ce7152699f47289cf1a0b44a69d099c74867a5299f737e7a4e29f74128351aa0138281d1e9e540e844f89fd3fa805309ef3de70ceb9ed3c6894f7a413c2834e4a4932e86d2f9cf426774fe9d5422854f39ef402794fb9df36a74ce9a4136278d0da3b41e79d049bd3ca81d13a213aa7f4e6a034068351e9d73ee7d502a07452744c5a0f3c273d019f13b27ad049fd3c28a4ee98d37a7c4e49d940284d01a0f4227fd0e9953ae78cec9e73e680cd59cb4326f4d5a333aa67cd797f3a67accd9cd3b68c4e0a1d37e84ced9d935271d029b13e26a4f39cd396854ea9cb39a694eb9bb446714d799545a7d4ea9cb41a8cd1698936271cf19fd40e774f09c93de6b5089d53ea73ce49cd3827fcd6a274326a4f99eb3aa74d079953827a4bc9f338a77cea9c931a7d5009f93366dd0ba0f3a671cf89e735276cf5,
   0x9e94ca7b4f4a134fe7cd20a5748694cf8a274c278d179f94328cd19a51476a44f3a094128b518a2941e81d23a6b3ca94503a7544e86d19a333da85527a1f4a294d0aa0136690d27a59472944f7a175027ed2ca2141e7f507a2f3b68c5399e148686d21a4d41683d1aa0548670cffa3f3ea95d05a1744277531a653b68fd11a1d44685507a294ce8a500a0749695d149c1412935149d148a8650da23472785169f340697cefa6b46a75513a1d48698cf1a4d3da8e4d4a434527b4eaa3742e8cce9a2d4a693d08a294966d4f59d548a9550a9cf3f698cf3a0f3ce94ceca4542a91507a1f446985299e94d66ecfda0d4068951ca174528c4f0a114327d507a3f4567bceda1b3ba87ce89f547287d199ed4aa7650da154828c4eba394ce7e50b9ff42a7fceda3d3ca7cd0aa074b2874f7a1345a844e8a2b4127e4e0a2745a7a4f1a353d286504a49392675099fd36291d0b9a546a88cec9f94627b4ea9db43674d0c,
   0x9fd49294d33a5757e91d1da45496a3d3ba5744a97d3ba474929f541a7547a9ad25a6b4c2ab523a594be8b506a734baaa53ba2551e8552ba7f51a9bd36a3547a92d16a7351695547a514de8dd21a695469cd1da5950ea8d209cd472a352ca41512a3d28a834d696531a554aa91506a1d4caa452ba3f4928fd29a394aea7526a414d689d15a754ca8b520a6348e945209f745e9b54ea534969dd15ab341683d67a673e698d51a1f4c29b501a4f4aa9051ea4545e92d20a4146e91d08a0943aa0553a474ce9651fa3554e8ed09a854a68e525a614a691512a833fe94543a1940295d36a414567ed11a7945a98524a9150e88d10a85486775199f74c2a4530a014b295d17a6356ea1d179ff4b28cd25a4b4628c4fca3b44a94d11a354b683d0ea4f46690d01a014069bd00a6543289518a174a29ad27a1740292d11a2b4be85d0ea534868d52e9eb53687cfda274269051ea0942eaa527a47486964e3a474669150c,
   0xa7d516bbd30a814b2b1d3aad356aa7552aa552a9d549a9f57ab5d37a6155eb4d68a8b5ae94d46a8d50e9e547a6f4eea454baad522b2d52a7f4eaaad2aa7754eac519aa354ea4525a675269f54aaa153eb155ca554969dd56a7559692556a9954e9952ea9750298544a594c2a455da615228bd70a4d482a6d5ba8149aa455ca794c6a251ea3d5269852ea2f53298d3aa8d49ead535abb4baa1d29a8b55a98d44a9958eacd42a794ba9fd45a4950aaed5ba734ae98d38acb5529ad36a8d4fa9751fa735329e52cad54c2a4533a57512a653aa6758a92d14a8b5a2abd50a675a697d48a4347e9752ea5b59684d38aa74869bd2baa1502a3535a575068fd3ba45492bad29a9f50ea2d25a8b57692d41a8b49a9b54ba494869a532a2f4aa8dd0fa334de9bd60a1d4d6aa52ba3f4ea9cd1ba775569e5379c94ce99539aa94d28f55ca694a68fd34a6d52699d29a4d4c6af503a6143a9dd38a5d50a9cd59a6b44aa654c,
   0xab35faaad5cac356eb5d67a9b592b7d6eabf5e6c056eac75ce9b54fa9d5b6b5d6bad94beb6d72ac34c698577abf57eb7574aab5f2a156baeb5f6cad49ad55beb9542a85572aad5baeb596ab577ab3532b3563ac9552b0547abb55ea655dab35cebfd83a9b4caaf55baa758ea8d55aa15d6ab550ae74bab0d79a935aaabd49a8d552a1594a53532b6588a8b5e69857fab15429c55aa815e6ae53ead552abdd47abd5baad533abf4eeb4d61a895b6a8d59ae353aa3d59ae35ba99563acd54a9ad32ad35aaafd3da754e2b2d75aa3522a3563afb55eafd51add512aad44a95572c4570a815a2a4563a6f486a4d71ad1536afd39a875dea1d32abf5d6ad53da7748ea3d57a854d69658aa975de96527a97582a6d3ca914feb9d39a7359aa1d4aab7486a1d58ad94faa3d5ca6b4e2a7d57a6950e9f555aab4eeaa569aad5c69a554a6d4fac0d1faaf52ab0542a794f2a554ca9f4f693d4ea1f4e6aad65a9f58e99d84,
   0xaed622bc581b175f2cf574b135bac8d73acf54ecf5b9afd5eac1d75aa95e6c4d51b11626c1d69adb592c358caf359eacd93b0f58eb4581a9562ab6578adb652cbd6eabf5dab458db1f56ab1d7ba995eacb567abb636b5572acd60ac057bae761ebc599b2d5aacfd75ab95fab4d73ab163abe563b1d51eafda4af159aa8d86ad5616ba55eaad53ebd563abf5a6bbd80ab758ea8d89abd572cdd71ac15deacd7fabd586bd58daf55aabf54bb075b2b4d58afd566a8575b0d5b2aed76a75616bdda3ad558ebbd6eb215b6af589b01542aad77ad35d2b9557ab368eb7d7bab3592a9558b15522c0571ab95aeadd61ae358ebed43ae75bab456fae9512c4d6aad7522acda3ac1592bfd46a936a6b355eae5592ab568ab74feb4581ac55e6b958cafd53aabd5fa85556abd7caf5552b3580ad14e6bad5fac7626b9565ae95a2c5d55af3582bf568a9d5f2be540aed6569fd63a93592b755ca7d58aac560a935eaa9d50,
   0xb1d63ed05a0b396a2bd588aff65ec1587b2b5c6cadbab5161adb599b3166adad78b41646cbd83b3d63ec9d57b056d6c5588b2365acb58fb075ced45a0b075baca585b035dab656fad36eac4d7ab455dec3daaadf622a7d93b0568acad8faef61eccd9bad15d6c5587b495a6c7d81b1b59ac5d90b2b5cec4db4b45672d0d74aa75d2c5d87ae1672c6572afd5eacc583b275d2c2571b235e6c157ab5565ab1584aff5cad5d5bb27602c25aab055eac1551afb602bf58eb075d6c3589aeb5a6c959aad15cac2d7cb2b5cabcd76b2d636c4d6db7d506bdd8caf160ad1589b4f67ec3da4add5d6d6d93ae3636c2d89acb612c5da1b1d5c2b7584b0f5aebf594b2f5bed1d62b5b59eb0d7cadf632d5d90b05602c3d79aeb606cb553b1960ecbd67b0d596b7582ae95ceb753cadd5feca563b4d5f6d2d81aed5a6cfd93b0b62ac4d84aef5fecb54eb4b632bb576abf62abb55eb2563ebd570af3646b2580b13586b4d62,
   0xb8765ae35aaaf5662d8dadb475eedd5acb0d6c2ce5c4b3d6f2ccda5b0770ad5d8bb0b68ee1dafb156bad9d9ab7164ecbdabb6b686e2d9cb7b6aed1dc0b49706c65a1b2b776cf59bb536cecb571b515beccd8fb6376ec9d8eb3b6cedb577b7b672d3dc7b7d6b2d8d9fb57676d8dbeb2b692d1d97b6f606badceb69676e358eae5642cb592b47662d4daab156b2d0d91b095eec75c1b5162ed95b4b2d662e2da2b9b64abf59eb7165ed759cb61582ced91b235eab8dcdad96d2efdc2aed6c2cb5abb476aadcda7b45666ccd89b695cec4dc6aab6b6dd5afb2960abe5bcb29672e25c5b355fecc583b3b6b2d457fb67686aed83b5d6dad0da9ae763acfd9db2f592e0d95b6768ec3d95b176b2cb587b5366ebfd94b1d636cbd9cb0169ed6d91b3169eb9d68b516aad2595b7369ad958facd63ad0d73b4769addd94b0d616cfd9eb3967accdacb575ded6d9cb5763acadb2b1570ac657cb236cecddafaff642cad81,
   0xb99752dbdacb916aae5db4b2571ee05dcb696bedcdcab996dedada4b7d6fad0da9b6767ae7db1bad68edad8db9972ef0dadba76f6e4d95b91706cc5b9bb56e2da59fba56faf9da8b8f6eadedb9b756b6c25cfbb770adbdd6b6d796d25a7b7b5f6da5a4b6374ad7591b3570ad95c5be16e2e85c6b6368adadaab457a2ddd7dbbf6e6d85abbbb746db59fb7b6bae9588b5f6e6c5db0b3f73ad2dd1b7f672d0ddbb75772d55d9b81732e15ccb6169ed9dd6b8b64adc5b9b1f6c2cdda6be971ad1db7bb36e2d85a6b676f2d2db1b676fadfdb7b496eee0db6b7b686e5dc2b5769aeadb3bbf69edcdceb596e6fadb1b35646e4d92b876b6d2da6b316dad9da9b4f65adbdaeba7682d9da6b8765adddd8b516ded4de7b876dadb5a9b3968ed15b8b4b6baeddb5b6f65ecddb6b917cac9da0b7566accd99b3375ed2598b356e6ccdacb7767adbda3b076bac7dbfb056aedc58db316fac55a1b4d6cec95a1b8965ac9dbb,
   0xb97792fada6bfb78af3dbfbd37baf45abc216a2ebddeba368af9dc9bab78af5dc5bf57eedd5eebc775ae8dd5b4781ae9de5bc579ef5ddbb9177edf5c7bd96a6e75e3b8f71af2dd2ba9732ed5f2bd573ef15dbbb97b2e55d0bf372edd5beb4b746ebdcab837f6e8de0bcb76ee0db9bc96def35eab797e2f5dc9bab6b2ebdb8c076a301decb756a2e2dc9bc56b6f6dd1b8f68af3da5baf722f0dc9bc373aeddbfb87732f45a8ba96eeebdc2bc177b025c3ba5756dede0b83792dd5c0bcb7d6cfdd0b3171ae5dd4bb1772e4db2ba77aecadd2ba770af4df2b6b776e25d2b4b792dc5bcb8173eee5bfb6d7a6dfdb4b517faea5dabed6b2e25c6b4569ed35ccb6d7c6e2df1be36d6e05e3bcf742f45c3bdd79eca5c1b9b726dadb3b896cacf5d6bcd68eeddcdb2174ef95bebeb6f2ddde0bd96bedb5bab87792e0dbdba36badbdb6ba369adc5abba3702e65a4b8572adcdccbd7726df5feb7167eebdefb5d78adddba,
   0xc3985ae25e9be373305dbbc037c6fcde8bb97fb04dffbdd7b6ee5ebbe985aeee17bdb746f2de9ba977afb5ebc0b826e05ebb8f852dd5e5bfd80eed5ffbd381ee0df8bd182aff5debf1836f35f4c03802e5600be582b015e2ba971ef9dc7c2f796f75e4be57b2f35eeba576ef1604bcb756fbddebc970aef5e3bb3812ed5efbe37aeee605b8b7c2ecdcfbef732fcde4c037a2f1de8bd977ef7e0cc037fb09de2beb706fa5f7c15766e2e12c137bef0dcac0b736fbde7bb575ee15e0bbb7b2f05ebb8d7cf02deec1f6f6e8608bbf79aeadf0b857a6f15fabbf72ed1de3b8572f085debeb7a6f3decb4176af95d4bcd73ef85cdbbb7baf2ddabe180eeadd9bdb77ae95efba7852f4de9b917fee45f1c2976ee05c1bed786e35dcb8f77f075d8bab752f6ddabf37bf00dccbc57aed25d9c0f6daeddebba176efbdcdbd172f015e8bc3732f6dbcbc7782e55dcbb57a6e2dd8bef6beedde5bc772efa5beb8f79af75bc,
   0xbc98baf0e36c0d7e306ddcbf787b00e1ebd7802f7e3ec2381efbe17beb7daec5f3c1b87f0b5fabfb812ffe09beb8a70c5ddbdb7db03615c1d8370c5ffbc184b1ae04be378300e2dc1982ef0e18c6582afd5ebc0984300619be779306600bbb7eb06de0c077aafd61cc2d85af9e26c63807075e6c138230f60cbff6f6ec620bdd89affddbbeb7f2fade3be5793045fcc4388b09607bf38070adf1c17856f560ebc1802f0dfbc258130b602bd37b3055e1beb7cef3de6c0182ae4dfac058d6f6debbeb7af0ae07c237c2f560ebc384709e1bc157aef0e16c077a2eedf6bd587efcdd9c1175f075eec0b7defe5eabb97b711e02c0f7eaf6deec457caf061cc0381f04e03bb386f0ddf1c2777b0c626bcb7df135fdbef75b10de1c0f7b6f65feb91872e9df1c1178efae04c23792f3e10b9184300deec257a2ed5eaba181eef5ddba9806f55c9bd383f035cfc0f7eef45eebfd776fcdcfc0781af2de8be984b085f1,
   0xc819131b605bf387701e35c017ff1e638c3f82309de8bf78cb175dac13853225ffc5985f1de39c0d84b15e1fc2f8d31460bc8b8171ddedc3f8f715e03c0f8ef1363dc298671c60ec138cefee2bc6f82701e1fc6f81b00e2cc0787f19e34c338e705e17c3383b26e13c698c302e31c4183f095f7c058e712e00c1380b0a609c3385b12e06be387f03e09c1586f05631c039431ee14c73812fbdfebf185702dfac4b81b0f621c3d862fc609c6785319e10c2394711e18c3d80313612c5d8aef35dec29896fc5f1c457d701e07c2d8d306612c418c718e32c4d8bafb5dbcc97971ce34c1390315dffc318430ee2cc3188700611c177a704e19bf984720602c3f8f30fdf4c69823065fcbf380ef3e06c378cb0ee23c1384f19624c5977b0ee19c3d8330661cbf785b0960fbdd8eb035ffc237db035efc1d7f70c602c3b8cb1f5fdbf785ef65ffc3b93ef0e21bf587b0463cb95896f2e02bef8b6fd630bcf896f261f,
   0xc6b9032761ec2b9730de27c238771fe2dc8996b1f645c4787723e3ecc39a31be54c2987b1365ac8b90b14e3bcaf82320e54cb38c325663ca786314e58c4994f0c61bc719571d61ec5186b11e42ca58b720e2ec6b8eb16e4ec3d946fce39c1187719636be189f07658c9596b1a62ec498b313624c598a705655beb8af16e3ac2f946f7e00c6194b0be5ac818872be10ce391f04634c4f8671ee2dc1592b18e16c5589f1761ac438ab10e3bc718b30c642c1387f2fe19c99902ff628c2790f0c607cfd8af1f5fdc2f85f1ae3ec8d8c71de3ec2d8eb25e0cc3191b1960fc7587314638c957eb1a60fcbd8ff03e2fc7995713e4fc738b709e44c6f8e70162bc258db06622c558630e639c0992f1d645ca18b702e1bc4b91f1ae08c878db1b5ebcb383b0de40c098eb11628c3f863025fec458bf05e2cc198871c643c638e31b5f8c558030c624c6190b14e5fc0f8ff03e29c278f30b64bbe985726600c5588f0f646,
   0xd238d325e3ec938d32fe46c919a71ee6cc9d90716e58c898bb33e80cd791b1ce4bc939d70f643ce39172ce46cc795b19e5aca78c72c629c638a72965dcab8ff28650c359db15e30c7191727e76c4596725635cb78ef2d656c698a32de5ecbd91f0b640c6394b27657cb197319646c5d91b1c654c6995726e65c999371761ecaf90716643c83a6329e47c4997330660c598c710671cdf98f32e42c6594b34635cd793333e3cc7592b31e60c6794f1ee19ccf8b73de34c3b90b29e55c6392317662cb797725e57c3d8a721e4ac5595b12656c938df16622c6796b1ee1ec7d8df2ce4ec598f72966ec838cb20644c7396313e52c4d8ff26654c918bf2be4ec759471ce44ca797f2b641ca390332634c298cb27e13cc396b31e4acb58eb11e3fc7d94f18633c4b97f26624cf18b70fe57c7b8b736e5bc8789329648cb58bb20e08c9793f2565bc8182327e15c7f8871ce39c4f8e72466dca39530b642c8194b1464d,
   0xca3adb28665cbba0334e4ccbd9bf26664cc99531a650cbd97726662c879f720674c899231be25c679672365d]

theorem plOK_true : plOK = true := by decide +kernel

theorem pl_range {d : ℕ} (hd : d ∈ PL) : 2 ≤ d ∧ d ≤ 15648 := by
  have h := plOK_true
  unfold plOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 d hd
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  exact h1

theorem pl_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 15648) : p ∈ PL := by
  have h := plOK_true
  unfold plOK at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have hp2 := hp.two_le
  have h1 := h.2 (p - 2) (List.mem_range.mpr (by omega))
  rw [show p - 2 + 2 = p by omega, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true] at h1
    obtain ⟨q, hq, h2⟩ := h1
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h2
    rw [← h2]
    exact hq
  · exfalso
    rw [List.any_eq_true] at h1
    obtain ⟨e, he, h2⟩ := h1
    rw [Bool.and_eq_true] at h2
    have he2 := (pl_range (List.mem_of_mem_take he)).1
    have hee := Nat.le_of_ble_eq_true h2.1
    have hmod := Nat.eq_of_beq_eq_true h2.2
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h3 | h3
    · omega
    · rw [h3] at hee he2
      have h4 : 2 * p ≤ p * p := Nat.mul_le_mul he2 (le_refl p)
      omega

/-- The number of primes in `(m ^ 2, (m + 1) ^ 2]` according to the table. -/
def tbl (m : ℕ) : ℕ := (ROWS.getD (m / 256) 0 >>> (11 * (m % 256))) % 2048

/-- Compare the table with the sieve `S` of the numbers above `lo ^ 2`, for `t` values from `m` on. -/
def segLoop (S lo : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | t + 1, m =>
    Nat.beq (2 * m + 1 - pop 15 ((S >>> (m ^ 2 - lo ^ 2)) % 2 ^ (2 * m + 1))) (tbl m) &&
      segLoop S lo t (m + 1)

/-- The table is right for `lo ≤ m < hi`. -/
def segOK (lo hi : ℕ) : Bool :=
  decide (2 * hi ≤ lo ^ 2 + 1) && decide (hi ≤ 15648) && decide (lo ≤ hi) &&
  segLoop (sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))) lo
    (hi - lo) lo

theorem segLoop_spec (S lo : ℕ) : ∀ (t m : ℕ), segLoop S lo t m = true → ∀ k, m ≤ k → k < m + t →
    2 * k + 1 - pop 15 ((S >>> (k ^ 2 - lo ^ 2)) % 2 ^ (2 * k + 1)) = tbl k := by
  intro t
  induction t with
  | zero => intro m _ k h1 h2; omega
  | succ t ih =>
    intro m h k h1 h2
    rw [segLoop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      exact Nat.eq_of_beq_eq_true h.1
    · exact ih (m + 1) h.2 k h3 (by omega)

theorem sq_le_sq {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2

/-- The sieve marks exactly the numbers that are not prime. -/
theorem sieve_prime (lo hi n : ℕ) (h2 : 2 * hi ≤ lo ^ 2 + 1) (hhi : hi ≤ 15648)
    (hn1 : lo ^ 2 + 1 ≤ n) (hn2 : n ≤ hi ^ 2) :
    (sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))).testBit
      (n - (lo ^ 2 + 1)) = true ↔ ¬ n.Prime := by
  have hL : ∀ d ∈ PL.filter (fun d => decide (d ≤ hi)), 0 < d := by
    intro d hd
    have := pl_range (List.mem_filter.mp hd).1
    omega
  rw [sieve_testBit _ _ _ _ (by omega) hL, show lo ^ 2 + 1 + (n - (lo ^ 2 + 1)) = n by omega]
  constructor
  · rintro ⟨d, hd, hdv⟩ hp
    rw [List.mem_filter, decide_eq_true_eq] at hd
    have hr := pl_range hd.1
    rcases (Nat.dvd_prime hp).mp hdv with h3 | h3 <;> omega
  · intro hnp
    have hn0 : 0 < n := by omega
    have hn' : n ≠ 1 := by
      rintro rfl
      have hlo0 : lo ^ 2 = 0 := by omega
      have hhi0 : hi = 0 := by omega
      subst hhi0
      norm_num at hn2
    have hpp := Nat.minFac_prime hn'
    have hsq := Nat.minFac_sq_le_self hn0 hnp
    have hle : n.minFac ≤ hi := by
      by_contra hc
      rw [not_le] at hc
      have := Nat.pow_lt_pow_left hc (by norm_num : (2 : ℕ) ≠ 0)
      omega
    exact ⟨n.minFac, List.mem_filter.mpr ⟨pl_complete hpp (by omega), by simpa using hle⟩,
      Nat.minFac_dvd n⟩

theorem segOK_spec (lo hi : ℕ) (h : segOK lo hi = true) : ∀ m, lo ≤ m → m < hi →
    Nat.count (fun k => Nat.Prime (m ^ 2 + 1 + k)) (2 * m + 1) = tbl m := by
  intro m hm1 hm2
  unfold segOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2, hhi⟩, -⟩, hloop⟩ := h
  have hs := segLoop_spec _ lo (hi - lo) lo hloop m hm1 (by omega)
  rw [← hs]
  set S := sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi))) with hS
  have hlo : lo ^ 2 ≤ m ^ 2 := sq_le_sq hm1
  have hmh : (m + 1) ^ 2 ≤ hi ^ 2 := sq_le_sq (by omega)
  have hb1 : ∀ i, lo ^ 2 + 1 ≤ m ^ 2 + 1 + i := fun i => by omega
  have hb2 : ∀ i, i < 2 * m + 1 → m ^ 2 + 1 + i ≤ hi ^ 2 := fun i hi1 => by
    have e : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  have hb3 : ∀ i, m ^ 2 - lo ^ 2 + i = m ^ 2 + 1 + i - (lo ^ 2 + 1) := fun i => by omega
  have hlen : 2 * m + 1 ≤ 2 ^ 15 := by
    have : (2 : ℕ) ^ 15 = 32768 := by norm_num
    omega
  have hx : (S >>> (m ^ 2 - lo ^ 2)) % 2 ^ (2 * m + 1) < 2 ^ 2 ^ 15 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hlen)
  rw [pop_spec 15 _ hx]
  have hset : (Finset.range (2 ^ 15)).filter
      (fun i => ((S >>> (m ^ 2 - lo ^ 2)) % 2 ^ (2 * m + 1)).testBit i = true) =
      (Finset.range (2 * m + 1)).filter (fun k => ¬ Nat.Prime (m ^ 2 + 1 + k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
    rw [hb3 i]
    constructor
    · rintro ⟨-, hi1, hb⟩
      exact ⟨hi1, (sieve_prime lo hi (m ^ 2 + 1 + i) h2 hhi (hb1 i) (hb2 i hi1)).mp hb⟩
    · rintro ⟨hi1, hnp⟩
      exact ⟨lt_of_lt_of_le hi1 hlen, hi1,
        (sieve_prime lo hi (m ^ 2 + 1 + i) h2 hhi (hb1 i) (hb2 i hi1)).mpr hnp⟩
  rw [hset, Nat.count_eq_card_filter_range]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * m + 1))
    (fun k => Nat.Prime (m ^ 2 + 1 + k))
  rw [Finset.card_range] at hsum
  omega

/-- The table is right for `3 ≤ m < n`. -/
def Upto (n : ℕ) : Prop :=
  ∀ m, 3 ≤ m → m < n → Nat.count (fun k => Nat.Prime (m ^ 2 + 1 + k)) (2 * m + 1) = tbl m

theorem upto3 : Upto 3 := fun m h1 h2 => by omega

theorem us (lo hi : ℕ) (h : Upto lo) (hs : segOK lo hi = true) : Upto hi := by
  intro m h3 hm
  by_cases hlt : m < lo
  · exact h m h3 hlt
  · exact segOK_spec lo hi hs m (by omega) hm

/-- The number of primes up to `m ^ 2` according to the table. -/
def ps (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, tbl j

theorem ps_succ (m : ℕ) : ps (m + 1) = ps m + tbl m := Finset.sum_range_succ _ _

def p0 : PLift (Upto 5) :=
  ⟨us 3 5 upto3 (by decide +kernel)⟩

def p1 : PLift (Upto 13) :=
  ⟨us 5 13 p0.down (by decide +kernel)⟩

def p2 : PLift (Upto 85) :=
  ⟨us 13 85 p1.down (by decide +kernel)⟩

def p3 : PLift (Upto 1763) :=
  ⟨us 85 1763 p2.down (by decide +kernel)⟩

def p4 : PLift (Upto 2354) :=
  ⟨us 1763 2354 p3.down (by decide +kernel)⟩

def p5 : PLift (Upto 2766) :=
  ⟨us 2354 2766 p4.down (by decide +kernel)⟩

def p6 : PLift (Upto 3094) :=
  ⟨us 2766 3094 p5.down (by decide +kernel)⟩

def p7 : PLift (Upto 3370) :=
  ⟨us 3094 3370 p6.down (by decide +kernel)⟩

def p8 : PLift (Upto 3611) :=
  ⟨us 3370 3611 p7.down (by decide +kernel)⟩

def p9 : PLift (Upto 3826) :=
  ⟨us 3611 3826 p8.down (by decide +kernel)⟩

def p10 : PLift (Upto 4020) :=
  ⟨us 3826 4020 p9.down (by decide +kernel)⟩

def p11 : PLift (Upto 4200) :=
  ⟨us 4020 4200 p10.down (by decide +kernel)⟩

def p12 : PLift (Upto 4366) :=
  ⟨us 4200 4366 p11.down (by decide +kernel)⟩

def p13 : PLift (Upto 4521) :=
  ⟨us 4366 4521 p12.down (by decide +kernel)⟩

def p14 : PLift (Upto 4667) :=
  ⟨us 4521 4667 p13.down (by decide +kernel)⟩

def p15 : PLift (Upto 4805) :=
  ⟨us 4667 4805 p14.down (by decide +kernel)⟩

def p16 : PLift (Upto 4937) :=
  ⟨us 4805 4937 p15.down (by decide +kernel)⟩

def p17 : PLift (Upto 5062) :=
  ⟨us 4937 5062 p16.down (by decide +kernel)⟩

def p18 : PLift (Upto 5182) :=
  ⟨us 5062 5182 p17.down (by decide +kernel)⟩

def p19 : PLift (Upto 5297) :=
  ⟨us 5182 5297 p18.down (by decide +kernel)⟩

def p20 : PLift (Upto 5408) :=
  ⟨us 5297 5408 p19.down (by decide +kernel)⟩

def p21 : PLift (Upto 5514) :=
  ⟨us 5408 5514 p20.down (by decide +kernel)⟩

def p22 : PLift (Upto 5617) :=
  ⟨us 5514 5617 p21.down (by decide +kernel)⟩

def p23 : PLift (Upto 5716) :=
  ⟨us 5617 5716 p22.down (by decide +kernel)⟩

def p24 : PLift (Upto 5812) :=
  ⟨us 5716 5812 p23.down (by decide +kernel)⟩

def p25 : PLift (Upto 5905) :=
  ⟨us 5812 5905 p24.down (by decide +kernel)⟩

def p26 : PLift (Upto 5996) :=
  ⟨us 5905 5996 p25.down (by decide +kernel)⟩

def p27 : PLift (Upto 6084) :=
  ⟨us 5996 6084 p26.down (by decide +kernel)⟩

def p28 : PLift (Upto 6170) :=
  ⟨us 6084 6170 p27.down (by decide +kernel)⟩

def p29 : PLift (Upto 6254) :=
  ⟨us 6170 6254 p28.down (by decide +kernel)⟩

def p30 : PLift (Upto 6335) :=
  ⟨us 6254 6335 p29.down (by decide +kernel)⟩

def p31 : PLift (Upto 6414) :=
  ⟨us 6335 6414 p30.down (by decide +kernel)⟩

def p32 : PLift (Upto 6492) :=
  ⟨us 6414 6492 p31.down (by decide +kernel)⟩

def p33 : PLift (Upto 6568) :=
  ⟨us 6492 6568 p32.down (by decide +kernel)⟩

def p34 : PLift (Upto 6643) :=
  ⟨us 6568 6643 p33.down (by decide +kernel)⟩

def p35 : PLift (Upto 6716) :=
  ⟨us 6643 6716 p34.down (by decide +kernel)⟩

def p36 : PLift (Upto 6788) :=
  ⟨us 6716 6788 p35.down (by decide +kernel)⟩

def p37 : PLift (Upto 6858) :=
  ⟨us 6788 6858 p36.down (by decide +kernel)⟩

def p38 : PLift (Upto 6927) :=
  ⟨us 6858 6927 p37.down (by decide +kernel)⟩

def p39 : PLift (Upto 6994) :=
  ⟨us 6927 6994 p38.down (by decide +kernel)⟩

def p40 : PLift (Upto 7060) :=
  ⟨us 6994 7060 p39.down (by decide +kernel)⟩

def p41 : PLift (Upto 7125) :=
  ⟨us 7060 7125 p40.down (by decide +kernel)⟩

def p42 : PLift (Upto 7189) :=
  ⟨us 7125 7189 p41.down (by decide +kernel)⟩

def p43 : PLift (Upto 7252) :=
  ⟨us 7189 7252 p42.down (by decide +kernel)⟩

def p44 : PLift (Upto 7314) :=
  ⟨us 7252 7314 p43.down (by decide +kernel)⟩

def p45 : PLift (Upto 7375) :=
  ⟨us 7314 7375 p44.down (by decide +kernel)⟩

def p46 : PLift (Upto 7435) :=
  ⟨us 7375 7435 p45.down (by decide +kernel)⟩

def p47 : PLift (Upto 7494) :=
  ⟨us 7435 7494 p46.down (by decide +kernel)⟩

def p48 : PLift (Upto 7552) :=
  ⟨us 7494 7552 p47.down (by decide +kernel)⟩

def p49 : PLift (Upto 7609) :=
  ⟨us 7552 7609 p48.down (by decide +kernel)⟩

def p50 : PLift (Upto 7666) :=
  ⟨us 7609 7666 p49.down (by decide +kernel)⟩

def p51 : PLift (Upto 7722) :=
  ⟨us 7666 7722 p50.down (by decide +kernel)⟩

def p52 : PLift (Upto 7777) :=
  ⟨us 7722 7777 p51.down (by decide +kernel)⟩

def p53 : PLift (Upto 7832) :=
  ⟨us 7777 7832 p52.down (by decide +kernel)⟩

def p54 : PLift (Upto 7886) :=
  ⟨us 7832 7886 p53.down (by decide +kernel)⟩

def p55 : PLift (Upto 7939) :=
  ⟨us 7886 7939 p54.down (by decide +kernel)⟩

def p56 : PLift (Upto 7992) :=
  ⟨us 7939 7992 p55.down (by decide +kernel)⟩

def p57 : PLift (Upto 8044) :=
  ⟨us 7992 8044 p56.down (by decide +kernel)⟩

def p58 : PLift (Upto 8095) :=
  ⟨us 8044 8095 p57.down (by decide +kernel)⟩

def p59 : PLift (Upto 8146) :=
  ⟨us 8095 8146 p58.down (by decide +kernel)⟩

def p60 : PLift (Upto 8196) :=
  ⟨us 8146 8196 p59.down (by decide +kernel)⟩

def p61 : PLift (Upto 8245) :=
  ⟨us 8196 8245 p60.down (by decide +kernel)⟩

def p62 : PLift (Upto 8294) :=
  ⟨us 8245 8294 p61.down (by decide +kernel)⟩

def p63 : PLift (Upto 8342) :=
  ⟨us 8294 8342 p62.down (by decide +kernel)⟩

def p64 : PLift (Upto 8390) :=
  ⟨us 8342 8390 p63.down (by decide +kernel)⟩

def p65 : PLift (Upto 8437) :=
  ⟨us 8390 8437 p64.down (by decide +kernel)⟩

def p66 : PLift (Upto 8484) :=
  ⟨us 8437 8484 p65.down (by decide +kernel)⟩

def p67 : PLift (Upto 8530) :=
  ⟨us 8484 8530 p66.down (by decide +kernel)⟩

def p68 : PLift (Upto 8576) :=
  ⟨us 8530 8576 p67.down (by decide +kernel)⟩

def p69 : PLift (Upto 8622) :=
  ⟨us 8576 8622 p68.down (by decide +kernel)⟩

def p70 : PLift (Upto 8667) :=
  ⟨us 8622 8667 p69.down (by decide +kernel)⟩

def p71 : PLift (Upto 8712) :=
  ⟨us 8667 8712 p70.down (by decide +kernel)⟩

def p72 : PLift (Upto 8756) :=
  ⟨us 8712 8756 p71.down (by decide +kernel)⟩

def p73 : PLift (Upto 8800) :=
  ⟨us 8756 8800 p72.down (by decide +kernel)⟩

def p74 : PLift (Upto 8843) :=
  ⟨us 8800 8843 p73.down (by decide +kernel)⟩

def p75 : PLift (Upto 8886) :=
  ⟨us 8843 8886 p74.down (by decide +kernel)⟩

def p76 : PLift (Upto 8928) :=
  ⟨us 8886 8928 p75.down (by decide +kernel)⟩

def p77 : PLift (Upto 8970) :=
  ⟨us 8928 8970 p76.down (by decide +kernel)⟩

def p78 : PLift (Upto 9012) :=
  ⟨us 8970 9012 p77.down (by decide +kernel)⟩

def p79 : PLift (Upto 9053) :=
  ⟨us 9012 9053 p78.down (by decide +kernel)⟩

def p80 : PLift (Upto 9094) :=
  ⟨us 9053 9094 p79.down (by decide +kernel)⟩

def p81 : PLift (Upto 9135) :=
  ⟨us 9094 9135 p80.down (by decide +kernel)⟩

def p82 : PLift (Upto 9175) :=
  ⟨us 9135 9175 p81.down (by decide +kernel)⟩

def p83 : PLift (Upto 9215) :=
  ⟨us 9175 9215 p82.down (by decide +kernel)⟩

def p84 : PLift (Upto 9255) :=
  ⟨us 9215 9255 p83.down (by decide +kernel)⟩

def p85 : PLift (Upto 9294) :=
  ⟨us 9255 9294 p84.down (by decide +kernel)⟩

def p86 : PLift (Upto 9333) :=
  ⟨us 9294 9333 p85.down (by decide +kernel)⟩

def p87 : PLift (Upto 9372) :=
  ⟨us 9333 9372 p86.down (by decide +kernel)⟩

def p88 : PLift (Upto 9410) :=
  ⟨us 9372 9410 p87.down (by decide +kernel)⟩

def p89 : PLift (Upto 9448) :=
  ⟨us 9410 9448 p88.down (by decide +kernel)⟩

def p90 : PLift (Upto 9486) :=
  ⟨us 9448 9486 p89.down (by decide +kernel)⟩

def p91 : PLift (Upto 9523) :=
  ⟨us 9486 9523 p90.down (by decide +kernel)⟩

def p92 : PLift (Upto 9560) :=
  ⟨us 9523 9560 p91.down (by decide +kernel)⟩

def p93 : PLift (Upto 9597) :=
  ⟨us 9560 9597 p92.down (by decide +kernel)⟩

def p94 : PLift (Upto 9634) :=
  ⟨us 9597 9634 p93.down (by decide +kernel)⟩

def p95 : PLift (Upto 9670) :=
  ⟨us 9634 9670 p94.down (by decide +kernel)⟩

def p96 : PLift (Upto 9706) :=
  ⟨us 9670 9706 p95.down (by decide +kernel)⟩

def p97 : PLift (Upto 9742) :=
  ⟨us 9706 9742 p96.down (by decide +kernel)⟩

def p98 : PLift (Upto 9778) :=
  ⟨us 9742 9778 p97.down (by decide +kernel)⟩

def p99 : PLift (Upto 9813) :=
  ⟨us 9778 9813 p98.down (by decide +kernel)⟩

def p100 : PLift (Upto 9848) :=
  ⟨us 9813 9848 p99.down (by decide +kernel)⟩

def p101 : PLift (Upto 9883) :=
  ⟨us 9848 9883 p100.down (by decide +kernel)⟩

def p102 : PLift (Upto 9918) :=
  ⟨us 9883 9918 p101.down (by decide +kernel)⟩

def p103 : PLift (Upto 9952) :=
  ⟨us 9918 9952 p102.down (by decide +kernel)⟩

def p104 : PLift (Upto 9986) :=
  ⟨us 9952 9986 p103.down (by decide +kernel)⟩

def p105 : PLift (Upto 10020) :=
  ⟨us 9986 10020 p104.down (by decide +kernel)⟩

def p106 : PLift (Upto 10054) :=
  ⟨us 10020 10054 p105.down (by decide +kernel)⟩

def p107 : PLift (Upto 10088) :=
  ⟨us 10054 10088 p106.down (by decide +kernel)⟩

def p108 : PLift (Upto 10121) :=
  ⟨us 10088 10121 p107.down (by decide +kernel)⟩

def p109 : PLift (Upto 10154) :=
  ⟨us 10121 10154 p108.down (by decide +kernel)⟩

def p110 : PLift (Upto 10187) :=
  ⟨us 10154 10187 p109.down (by decide +kernel)⟩

def p111 : PLift (Upto 10220) :=
  ⟨us 10187 10220 p110.down (by decide +kernel)⟩

def p112 : PLift (Upto 10253) :=
  ⟨us 10220 10253 p111.down (by decide +kernel)⟩

def p113 : PLift (Upto 10285) :=
  ⟨us 10253 10285 p112.down (by decide +kernel)⟩

def p114 : PLift (Upto 10317) :=
  ⟨us 10285 10317 p113.down (by decide +kernel)⟩

def p115 : PLift (Upto 10349) :=
  ⟨us 10317 10349 p114.down (by decide +kernel)⟩

def p116 : PLift (Upto 10381) :=
  ⟨us 10349 10381 p115.down (by decide +kernel)⟩

def p117 : PLift (Upto 10413) :=
  ⟨us 10381 10413 p116.down (by decide +kernel)⟩

def p118 : PLift (Upto 10444) :=
  ⟨us 10413 10444 p117.down (by decide +kernel)⟩

def p119 : PLift (Upto 10475) :=
  ⟨us 10444 10475 p118.down (by decide +kernel)⟩

def p120 : PLift (Upto 10506) :=
  ⟨us 10475 10506 p119.down (by decide +kernel)⟩

def p121 : PLift (Upto 10537) :=
  ⟨us 10506 10537 p120.down (by decide +kernel)⟩

def p122 : PLift (Upto 10568) :=
  ⟨us 10537 10568 p121.down (by decide +kernel)⟩

def p123 : PLift (Upto 10599) :=
  ⟨us 10568 10599 p122.down (by decide +kernel)⟩

def p124 : PLift (Upto 10629) :=
  ⟨us 10599 10629 p123.down (by decide +kernel)⟩

def p125 : PLift (Upto 10659) :=
  ⟨us 10629 10659 p124.down (by decide +kernel)⟩

def p126 : PLift (Upto 10689) :=
  ⟨us 10659 10689 p125.down (by decide +kernel)⟩

def p127 : PLift (Upto 10719) :=
  ⟨us 10689 10719 p126.down (by decide +kernel)⟩

def p128 : PLift (Upto 10749) :=
  ⟨us 10719 10749 p127.down (by decide +kernel)⟩

def p129 : PLift (Upto 10779) :=
  ⟨us 10749 10779 p128.down (by decide +kernel)⟩

def p130 : PLift (Upto 10808) :=
  ⟨us 10779 10808 p129.down (by decide +kernel)⟩

def p131 : PLift (Upto 10837) :=
  ⟨us 10808 10837 p130.down (by decide +kernel)⟩

def p132 : PLift (Upto 10866) :=
  ⟨us 10837 10866 p131.down (by decide +kernel)⟩

def p133 : PLift (Upto 10895) :=
  ⟨us 10866 10895 p132.down (by decide +kernel)⟩

def p134 : PLift (Upto 10924) :=
  ⟨us 10895 10924 p133.down (by decide +kernel)⟩

def p135 : PLift (Upto 10953) :=
  ⟨us 10924 10953 p134.down (by decide +kernel)⟩

def p136 : PLift (Upto 10982) :=
  ⟨us 10953 10982 p135.down (by decide +kernel)⟩

def p137 : PLift (Upto 11010) :=
  ⟨us 10982 11010 p136.down (by decide +kernel)⟩

def p138 : PLift (Upto 11038) :=
  ⟨us 11010 11038 p137.down (by decide +kernel)⟩

def p139 : PLift (Upto 11066) :=
  ⟨us 11038 11066 p138.down (by decide +kernel)⟩

def p140 : PLift (Upto 11094) :=
  ⟨us 11066 11094 p139.down (by decide +kernel)⟩

def p141 : PLift (Upto 11122) :=
  ⟨us 11094 11122 p140.down (by decide +kernel)⟩

def p142 : PLift (Upto 11150) :=
  ⟨us 11122 11150 p141.down (by decide +kernel)⟩

def p143 : PLift (Upto 11178) :=
  ⟨us 11150 11178 p142.down (by decide +kernel)⟩

def p144 : PLift (Upto 11206) :=
  ⟨us 11178 11206 p143.down (by decide +kernel)⟩

def p145 : PLift (Upto 11233) :=
  ⟨us 11206 11233 p144.down (by decide +kernel)⟩

def p146 : PLift (Upto 11260) :=
  ⟨us 11233 11260 p145.down (by decide +kernel)⟩

def p147 : PLift (Upto 11287) :=
  ⟨us 11260 11287 p146.down (by decide +kernel)⟩

def p148 : PLift (Upto 11314) :=
  ⟨us 11287 11314 p147.down (by decide +kernel)⟩

def p149 : PLift (Upto 11341) :=
  ⟨us 11314 11341 p148.down (by decide +kernel)⟩

def p150 : PLift (Upto 11368) :=
  ⟨us 11341 11368 p149.down (by decide +kernel)⟩

def p151 : PLift (Upto 11395) :=
  ⟨us 11368 11395 p150.down (by decide +kernel)⟩

def p152 : PLift (Upto 11422) :=
  ⟨us 11395 11422 p151.down (by decide +kernel)⟩

def p153 : PLift (Upto 11448) :=
  ⟨us 11422 11448 p152.down (by decide +kernel)⟩

def p154 : PLift (Upto 11474) :=
  ⟨us 11448 11474 p153.down (by decide +kernel)⟩

def p155 : PLift (Upto 11500) :=
  ⟨us 11474 11500 p154.down (by decide +kernel)⟩

def p156 : PLift (Upto 11526) :=
  ⟨us 11500 11526 p155.down (by decide +kernel)⟩

def p157 : PLift (Upto 11552) :=
  ⟨us 11526 11552 p156.down (by decide +kernel)⟩

def p158 : PLift (Upto 11578) :=
  ⟨us 11552 11578 p157.down (by decide +kernel)⟩

def p159 : PLift (Upto 11604) :=
  ⟨us 11578 11604 p158.down (by decide +kernel)⟩

def p160 : PLift (Upto 11630) :=
  ⟨us 11604 11630 p159.down (by decide +kernel)⟩

def p161 : PLift (Upto 11656) :=
  ⟨us 11630 11656 p160.down (by decide +kernel)⟩

def p162 : PLift (Upto 11681) :=
  ⟨us 11656 11681 p161.down (by decide +kernel)⟩

def p163 : PLift (Upto 11706) :=
  ⟨us 11681 11706 p162.down (by decide +kernel)⟩

def p164 : PLift (Upto 11731) :=
  ⟨us 11706 11731 p163.down (by decide +kernel)⟩

def p165 : PLift (Upto 11756) :=
  ⟨us 11731 11756 p164.down (by decide +kernel)⟩

def p166 : PLift (Upto 11781) :=
  ⟨us 11756 11781 p165.down (by decide +kernel)⟩

def p167 : PLift (Upto 11806) :=
  ⟨us 11781 11806 p166.down (by decide +kernel)⟩

def p168 : PLift (Upto 11831) :=
  ⟨us 11806 11831 p167.down (by decide +kernel)⟩

def p169 : PLift (Upto 11856) :=
  ⟨us 11831 11856 p168.down (by decide +kernel)⟩

def p170 : PLift (Upto 11881) :=
  ⟨us 11856 11881 p169.down (by decide +kernel)⟩

def p171 : PLift (Upto 11906) :=
  ⟨us 11881 11906 p170.down (by decide +kernel)⟩

def p172 : PLift (Upto 11930) :=
  ⟨us 11906 11930 p171.down (by decide +kernel)⟩

def p173 : PLift (Upto 11954) :=
  ⟨us 11930 11954 p172.down (by decide +kernel)⟩

def p174 : PLift (Upto 11978) :=
  ⟨us 11954 11978 p173.down (by decide +kernel)⟩

def p175 : PLift (Upto 12002) :=
  ⟨us 11978 12002 p174.down (by decide +kernel)⟩

def p176 : PLift (Upto 12026) :=
  ⟨us 12002 12026 p175.down (by decide +kernel)⟩

def p177 : PLift (Upto 12050) :=
  ⟨us 12026 12050 p176.down (by decide +kernel)⟩

def p178 : PLift (Upto 12074) :=
  ⟨us 12050 12074 p177.down (by decide +kernel)⟩

def p179 : PLift (Upto 12098) :=
  ⟨us 12074 12098 p178.down (by decide +kernel)⟩

def p180 : PLift (Upto 12122) :=
  ⟨us 12098 12122 p179.down (by decide +kernel)⟩

def p181 : PLift (Upto 12146) :=
  ⟨us 12122 12146 p180.down (by decide +kernel)⟩

def p182 : PLift (Upto 12169) :=
  ⟨us 12146 12169 p181.down (by decide +kernel)⟩

def p183 : PLift (Upto 12192) :=
  ⟨us 12169 12192 p182.down (by decide +kernel)⟩

def p184 : PLift (Upto 12215) :=
  ⟨us 12192 12215 p183.down (by decide +kernel)⟩

def p185 : PLift (Upto 12238) :=
  ⟨us 12215 12238 p184.down (by decide +kernel)⟩

def p186 : PLift (Upto 12261) :=
  ⟨us 12238 12261 p185.down (by decide +kernel)⟩

def p187 : PLift (Upto 12284) :=
  ⟨us 12261 12284 p186.down (by decide +kernel)⟩

def p188 : PLift (Upto 12307) :=
  ⟨us 12284 12307 p187.down (by decide +kernel)⟩

def p189 : PLift (Upto 12330) :=
  ⟨us 12307 12330 p188.down (by decide +kernel)⟩

def p190 : PLift (Upto 12353) :=
  ⟨us 12330 12353 p189.down (by decide +kernel)⟩

def p191 : PLift (Upto 12376) :=
  ⟨us 12353 12376 p190.down (by decide +kernel)⟩

def p192 : PLift (Upto 12399) :=
  ⟨us 12376 12399 p191.down (by decide +kernel)⟩

def p193 : PLift (Upto 12422) :=
  ⟨us 12399 12422 p192.down (by decide +kernel)⟩

def p194 : PLift (Upto 12445) :=
  ⟨us 12422 12445 p193.down (by decide +kernel)⟩

def p195 : PLift (Upto 12467) :=
  ⟨us 12445 12467 p194.down (by decide +kernel)⟩

def p196 : PLift (Upto 12489) :=
  ⟨us 12467 12489 p195.down (by decide +kernel)⟩

def p197 : PLift (Upto 12511) :=
  ⟨us 12489 12511 p196.down (by decide +kernel)⟩

def p198 : PLift (Upto 12533) :=
  ⟨us 12511 12533 p197.down (by decide +kernel)⟩

def p199 : PLift (Upto 12555) :=
  ⟨us 12533 12555 p198.down (by decide +kernel)⟩

def p200 : PLift (Upto 12577) :=
  ⟨us 12555 12577 p199.down (by decide +kernel)⟩

def p201 : PLift (Upto 12599) :=
  ⟨us 12577 12599 p200.down (by decide +kernel)⟩

def p202 : PLift (Upto 12621) :=
  ⟨us 12599 12621 p201.down (by decide +kernel)⟩

def p203 : PLift (Upto 12643) :=
  ⟨us 12621 12643 p202.down (by decide +kernel)⟩

def p204 : PLift (Upto 12665) :=
  ⟨us 12643 12665 p203.down (by decide +kernel)⟩

def p205 : PLift (Upto 12687) :=
  ⟨us 12665 12687 p204.down (by decide +kernel)⟩

def p206 : PLift (Upto 12709) :=
  ⟨us 12687 12709 p205.down (by decide +kernel)⟩

def p207 : PLift (Upto 12730) :=
  ⟨us 12709 12730 p206.down (by decide +kernel)⟩

def p208 : PLift (Upto 12751) :=
  ⟨us 12730 12751 p207.down (by decide +kernel)⟩

def p209 : PLift (Upto 12772) :=
  ⟨us 12751 12772 p208.down (by decide +kernel)⟩

def p210 : PLift (Upto 12793) :=
  ⟨us 12772 12793 p209.down (by decide +kernel)⟩

def p211 : PLift (Upto 12814) :=
  ⟨us 12793 12814 p210.down (by decide +kernel)⟩

def p212 : PLift (Upto 12835) :=
  ⟨us 12814 12835 p211.down (by decide +kernel)⟩

def p213 : PLift (Upto 12856) :=
  ⟨us 12835 12856 p212.down (by decide +kernel)⟩

def p214 : PLift (Upto 12877) :=
  ⟨us 12856 12877 p213.down (by decide +kernel)⟩

def p215 : PLift (Upto 12898) :=
  ⟨us 12877 12898 p214.down (by decide +kernel)⟩

def p216 : PLift (Upto 12919) :=
  ⟨us 12898 12919 p215.down (by decide +kernel)⟩

def p217 : PLift (Upto 12940) :=
  ⟨us 12919 12940 p216.down (by decide +kernel)⟩

def p218 : PLift (Upto 12961) :=
  ⟨us 12940 12961 p217.down (by decide +kernel)⟩

def p219 : PLift (Upto 12982) :=
  ⟨us 12961 12982 p218.down (by decide +kernel)⟩

def p220 : PLift (Upto 13003) :=
  ⟨us 12982 13003 p219.down (by decide +kernel)⟩

def p221 : PLift (Upto 13024) :=
  ⟨us 13003 13024 p220.down (by decide +kernel)⟩

def p222 : PLift (Upto 13044) :=
  ⟨us 13024 13044 p221.down (by decide +kernel)⟩

def p223 : PLift (Upto 13064) :=
  ⟨us 13044 13064 p222.down (by decide +kernel)⟩

def p224 : PLift (Upto 13084) :=
  ⟨us 13064 13084 p223.down (by decide +kernel)⟩

def p225 : PLift (Upto 13104) :=
  ⟨us 13084 13104 p224.down (by decide +kernel)⟩

def p226 : PLift (Upto 13124) :=
  ⟨us 13104 13124 p225.down (by decide +kernel)⟩

def p227 : PLift (Upto 13144) :=
  ⟨us 13124 13144 p226.down (by decide +kernel)⟩

def p228 : PLift (Upto 13164) :=
  ⟨us 13144 13164 p227.down (by decide +kernel)⟩

def p229 : PLift (Upto 13184) :=
  ⟨us 13164 13184 p228.down (by decide +kernel)⟩

def p230 : PLift (Upto 13204) :=
  ⟨us 13184 13204 p229.down (by decide +kernel)⟩

def p231 : PLift (Upto 13224) :=
  ⟨us 13204 13224 p230.down (by decide +kernel)⟩

def p232 : PLift (Upto 13244) :=
  ⟨us 13224 13244 p231.down (by decide +kernel)⟩

def p233 : PLift (Upto 13264) :=
  ⟨us 13244 13264 p232.down (by decide +kernel)⟩

def p234 : PLift (Upto 13284) :=
  ⟨us 13264 13284 p233.down (by decide +kernel)⟩

def p235 : PLift (Upto 13304) :=
  ⟨us 13284 13304 p234.down (by decide +kernel)⟩

def p236 : PLift (Upto 13324) :=
  ⟨us 13304 13324 p235.down (by decide +kernel)⟩

def p237 : PLift (Upto 13344) :=
  ⟨us 13324 13344 p236.down (by decide +kernel)⟩

def p238 : PLift (Upto 13364) :=
  ⟨us 13344 13364 p237.down (by decide +kernel)⟩

def p239 : PLift (Upto 13384) :=
  ⟨us 13364 13384 p238.down (by decide +kernel)⟩

def p240 : PLift (Upto 13403) :=
  ⟨us 13384 13403 p239.down (by decide +kernel)⟩

def p241 : PLift (Upto 13422) :=
  ⟨us 13403 13422 p240.down (by decide +kernel)⟩

def p242 : PLift (Upto 13441) :=
  ⟨us 13422 13441 p241.down (by decide +kernel)⟩

def p243 : PLift (Upto 13460) :=
  ⟨us 13441 13460 p242.down (by decide +kernel)⟩

def p244 : PLift (Upto 13479) :=
  ⟨us 13460 13479 p243.down (by decide +kernel)⟩

def p245 : PLift (Upto 13498) :=
  ⟨us 13479 13498 p244.down (by decide +kernel)⟩

def p246 : PLift (Upto 13517) :=
  ⟨us 13498 13517 p245.down (by decide +kernel)⟩

def p247 : PLift (Upto 13536) :=
  ⟨us 13517 13536 p246.down (by decide +kernel)⟩

def p248 : PLift (Upto 13555) :=
  ⟨us 13536 13555 p247.down (by decide +kernel)⟩

def p249 : PLift (Upto 13574) :=
  ⟨us 13555 13574 p248.down (by decide +kernel)⟩

def p250 : PLift (Upto 13593) :=
  ⟨us 13574 13593 p249.down (by decide +kernel)⟩

def p251 : PLift (Upto 13612) :=
  ⟨us 13593 13612 p250.down (by decide +kernel)⟩

def p252 : PLift (Upto 13631) :=
  ⟨us 13612 13631 p251.down (by decide +kernel)⟩

def p253 : PLift (Upto 13650) :=
  ⟨us 13631 13650 p252.down (by decide +kernel)⟩

def p254 : PLift (Upto 13669) :=
  ⟨us 13650 13669 p253.down (by decide +kernel)⟩

def p255 : PLift (Upto 13688) :=
  ⟨us 13669 13688 p254.down (by decide +kernel)⟩

def p256 : PLift (Upto 13707) :=
  ⟨us 13688 13707 p255.down (by decide +kernel)⟩

def p257 : PLift (Upto 13726) :=
  ⟨us 13707 13726 p256.down (by decide +kernel)⟩

def p258 : PLift (Upto 13745) :=
  ⟨us 13726 13745 p257.down (by decide +kernel)⟩

def p259 : PLift (Upto 13763) :=
  ⟨us 13745 13763 p258.down (by decide +kernel)⟩

def p260 : PLift (Upto 13781) :=
  ⟨us 13763 13781 p259.down (by decide +kernel)⟩

def p261 : PLift (Upto 13799) :=
  ⟨us 13781 13799 p260.down (by decide +kernel)⟩

def p262 : PLift (Upto 13817) :=
  ⟨us 13799 13817 p261.down (by decide +kernel)⟩

def p263 : PLift (Upto 13835) :=
  ⟨us 13817 13835 p262.down (by decide +kernel)⟩

def p264 : PLift (Upto 13853) :=
  ⟨us 13835 13853 p263.down (by decide +kernel)⟩

def p265 : PLift (Upto 13871) :=
  ⟨us 13853 13871 p264.down (by decide +kernel)⟩

def p266 : PLift (Upto 13889) :=
  ⟨us 13871 13889 p265.down (by decide +kernel)⟩

def p267 : PLift (Upto 13907) :=
  ⟨us 13889 13907 p266.down (by decide +kernel)⟩

def p268 : PLift (Upto 13925) :=
  ⟨us 13907 13925 p267.down (by decide +kernel)⟩

def p269 : PLift (Upto 13943) :=
  ⟨us 13925 13943 p268.down (by decide +kernel)⟩

def p270 : PLift (Upto 13961) :=
  ⟨us 13943 13961 p269.down (by decide +kernel)⟩

def p271 : PLift (Upto 13979) :=
  ⟨us 13961 13979 p270.down (by decide +kernel)⟩

def p272 : PLift (Upto 13997) :=
  ⟨us 13979 13997 p271.down (by decide +kernel)⟩

def p273 : PLift (Upto 14015) :=
  ⟨us 13997 14015 p272.down (by decide +kernel)⟩

def p274 : PLift (Upto 14033) :=
  ⟨us 14015 14033 p273.down (by decide +kernel)⟩

def p275 : PLift (Upto 14051) :=
  ⟨us 14033 14051 p274.down (by decide +kernel)⟩

def p276 : PLift (Upto 14069) :=
  ⟨us 14051 14069 p275.down (by decide +kernel)⟩

def p277 : PLift (Upto 14087) :=
  ⟨us 14069 14087 p276.down (by decide +kernel)⟩

def p278 : PLift (Upto 14105) :=
  ⟨us 14087 14105 p277.down (by decide +kernel)⟩

def p279 : PLift (Upto 14123) :=
  ⟨us 14105 14123 p278.down (by decide +kernel)⟩

def p280 : PLift (Upto 14141) :=
  ⟨us 14123 14141 p279.down (by decide +kernel)⟩

def p281 : PLift (Upto 14159) :=
  ⟨us 14141 14159 p280.down (by decide +kernel)⟩

def p282 : PLift (Upto 14176) :=
  ⟨us 14159 14176 p281.down (by decide +kernel)⟩

def p283 : PLift (Upto 14193) :=
  ⟨us 14176 14193 p282.down (by decide +kernel)⟩

def p284 : PLift (Upto 14210) :=
  ⟨us 14193 14210 p283.down (by decide +kernel)⟩

def p285 : PLift (Upto 14227) :=
  ⟨us 14210 14227 p284.down (by decide +kernel)⟩

def p286 : PLift (Upto 14244) :=
  ⟨us 14227 14244 p285.down (by decide +kernel)⟩

def p287 : PLift (Upto 14261) :=
  ⟨us 14244 14261 p286.down (by decide +kernel)⟩

def p288 : PLift (Upto 14278) :=
  ⟨us 14261 14278 p287.down (by decide +kernel)⟩

def p289 : PLift (Upto 14295) :=
  ⟨us 14278 14295 p288.down (by decide +kernel)⟩

def p290 : PLift (Upto 14312) :=
  ⟨us 14295 14312 p289.down (by decide +kernel)⟩

def p291 : PLift (Upto 14329) :=
  ⟨us 14312 14329 p290.down (by decide +kernel)⟩

def p292 : PLift (Upto 14346) :=
  ⟨us 14329 14346 p291.down (by decide +kernel)⟩

def p293 : PLift (Upto 14363) :=
  ⟨us 14346 14363 p292.down (by decide +kernel)⟩

def p294 : PLift (Upto 14380) :=
  ⟨us 14363 14380 p293.down (by decide +kernel)⟩

def p295 : PLift (Upto 14397) :=
  ⟨us 14380 14397 p294.down (by decide +kernel)⟩

def p296 : PLift (Upto 14414) :=
  ⟨us 14397 14414 p295.down (by decide +kernel)⟩

def p297 : PLift (Upto 14431) :=
  ⟨us 14414 14431 p296.down (by decide +kernel)⟩

def p298 : PLift (Upto 14448) :=
  ⟨us 14431 14448 p297.down (by decide +kernel)⟩

def p299 : PLift (Upto 14465) :=
  ⟨us 14448 14465 p298.down (by decide +kernel)⟩

def p300 : PLift (Upto 14482) :=
  ⟨us 14465 14482 p299.down (by decide +kernel)⟩

def p301 : PLift (Upto 14499) :=
  ⟨us 14482 14499 p300.down (by decide +kernel)⟩

def p302 : PLift (Upto 14516) :=
  ⟨us 14499 14516 p301.down (by decide +kernel)⟩

def p303 : PLift (Upto 14533) :=
  ⟨us 14516 14533 p302.down (by decide +kernel)⟩

def p304 : PLift (Upto 14550) :=
  ⟨us 14533 14550 p303.down (by decide +kernel)⟩

def p305 : PLift (Upto 14567) :=
  ⟨us 14550 14567 p304.down (by decide +kernel)⟩

def p306 : PLift (Upto 14584) :=
  ⟨us 14567 14584 p305.down (by decide +kernel)⟩

def p307 : PLift (Upto 14601) :=
  ⟨us 14584 14601 p306.down (by decide +kernel)⟩

def p308 : PLift (Upto 14618) :=
  ⟨us 14601 14618 p307.down (by decide +kernel)⟩

def p309 : PLift (Upto 14634) :=
  ⟨us 14618 14634 p308.down (by decide +kernel)⟩

def p310 : PLift (Upto 14650) :=
  ⟨us 14634 14650 p309.down (by decide +kernel)⟩

def p311 : PLift (Upto 14666) :=
  ⟨us 14650 14666 p310.down (by decide +kernel)⟩

def p312 : PLift (Upto 14682) :=
  ⟨us 14666 14682 p311.down (by decide +kernel)⟩

def p313 : PLift (Upto 14698) :=
  ⟨us 14682 14698 p312.down (by decide +kernel)⟩

def p314 : PLift (Upto 14714) :=
  ⟨us 14698 14714 p313.down (by decide +kernel)⟩

def p315 : PLift (Upto 14730) :=
  ⟨us 14714 14730 p314.down (by decide +kernel)⟩

def p316 : PLift (Upto 14746) :=
  ⟨us 14730 14746 p315.down (by decide +kernel)⟩

def p317 : PLift (Upto 14762) :=
  ⟨us 14746 14762 p316.down (by decide +kernel)⟩

def p318 : PLift (Upto 14778) :=
  ⟨us 14762 14778 p317.down (by decide +kernel)⟩

def p319 : PLift (Upto 14794) :=
  ⟨us 14778 14794 p318.down (by decide +kernel)⟩

def p320 : PLift (Upto 14810) :=
  ⟨us 14794 14810 p319.down (by decide +kernel)⟩

def p321 : PLift (Upto 14826) :=
  ⟨us 14810 14826 p320.down (by decide +kernel)⟩

def p322 : PLift (Upto 14842) :=
  ⟨us 14826 14842 p321.down (by decide +kernel)⟩

def p323 : PLift (Upto 14858) :=
  ⟨us 14842 14858 p322.down (by decide +kernel)⟩

def p324 : PLift (Upto 14874) :=
  ⟨us 14858 14874 p323.down (by decide +kernel)⟩

def p325 : PLift (Upto 14890) :=
  ⟨us 14874 14890 p324.down (by decide +kernel)⟩

def p326 : PLift (Upto 14906) :=
  ⟨us 14890 14906 p325.down (by decide +kernel)⟩

def p327 : PLift (Upto 14922) :=
  ⟨us 14906 14922 p326.down (by decide +kernel)⟩

def p328 : PLift (Upto 14938) :=
  ⟨us 14922 14938 p327.down (by decide +kernel)⟩

def p329 : PLift (Upto 14954) :=
  ⟨us 14938 14954 p328.down (by decide +kernel)⟩

def p330 : PLift (Upto 14970) :=
  ⟨us 14954 14970 p329.down (by decide +kernel)⟩

def p331 : PLift (Upto 14986) :=
  ⟨us 14970 14986 p330.down (by decide +kernel)⟩

def p332 : PLift (Upto 15002) :=
  ⟨us 14986 15002 p331.down (by decide +kernel)⟩

def p333 : PLift (Upto 15018) :=
  ⟨us 15002 15018 p332.down (by decide +kernel)⟩

def p334 : PLift (Upto 15034) :=
  ⟨us 15018 15034 p333.down (by decide +kernel)⟩

def p335 : PLift (Upto 15050) :=
  ⟨us 15034 15050 p334.down (by decide +kernel)⟩

def p336 : PLift (Upto 15066) :=
  ⟨us 15050 15066 p335.down (by decide +kernel)⟩

def p337 : PLift (Upto 15082) :=
  ⟨us 15066 15082 p336.down (by decide +kernel)⟩

def p338 : PLift (Upto 15097) :=
  ⟨us 15082 15097 p337.down (by decide +kernel)⟩

def p339 : PLift (Upto 15112) :=
  ⟨us 15097 15112 p338.down (by decide +kernel)⟩

def p340 : PLift (Upto 15127) :=
  ⟨us 15112 15127 p339.down (by decide +kernel)⟩

def p341 : PLift (Upto 15142) :=
  ⟨us 15127 15142 p340.down (by decide +kernel)⟩

def p342 : PLift (Upto 15157) :=
  ⟨us 15142 15157 p341.down (by decide +kernel)⟩

def p343 : PLift (Upto 15172) :=
  ⟨us 15157 15172 p342.down (by decide +kernel)⟩

def p344 : PLift (Upto 15187) :=
  ⟨us 15172 15187 p343.down (by decide +kernel)⟩

def p345 : PLift (Upto 15202) :=
  ⟨us 15187 15202 p344.down (by decide +kernel)⟩

def p346 : PLift (Upto 15217) :=
  ⟨us 15202 15217 p345.down (by decide +kernel)⟩

def p347 : PLift (Upto 15232) :=
  ⟨us 15217 15232 p346.down (by decide +kernel)⟩

def p348 : PLift (Upto 15247) :=
  ⟨us 15232 15247 p347.down (by decide +kernel)⟩

def p349 : PLift (Upto 15262) :=
  ⟨us 15247 15262 p348.down (by decide +kernel)⟩

def p350 : PLift (Upto 15277) :=
  ⟨us 15262 15277 p349.down (by decide +kernel)⟩

def p351 : PLift (Upto 15292) :=
  ⟨us 15277 15292 p350.down (by decide +kernel)⟩

def p352 : PLift (Upto 15307) :=
  ⟨us 15292 15307 p351.down (by decide +kernel)⟩

def p353 : PLift (Upto 15322) :=
  ⟨us 15307 15322 p352.down (by decide +kernel)⟩

def p354 : PLift (Upto 15337) :=
  ⟨us 15322 15337 p353.down (by decide +kernel)⟩

def p355 : PLift (Upto 15352) :=
  ⟨us 15337 15352 p354.down (by decide +kernel)⟩

def p356 : PLift (Upto 15367) :=
  ⟨us 15352 15367 p355.down (by decide +kernel)⟩

def p357 : PLift (Upto 15382) :=
  ⟨us 15367 15382 p356.down (by decide +kernel)⟩

def p358 : PLift (Upto 15397) :=
  ⟨us 15382 15397 p357.down (by decide +kernel)⟩

def p359 : PLift (Upto 15412) :=
  ⟨us 15397 15412 p358.down (by decide +kernel)⟩

def p360 : PLift (Upto 15427) :=
  ⟨us 15412 15427 p359.down (by decide +kernel)⟩

def p361 : PLift (Upto 15442) :=
  ⟨us 15427 15442 p360.down (by decide +kernel)⟩

def p362 : PLift (Upto 15457) :=
  ⟨us 15442 15457 p361.down (by decide +kernel)⟩

def p363 : PLift (Upto 15472) :=
  ⟨us 15457 15472 p362.down (by decide +kernel)⟩

def p364 : PLift (Upto 15487) :=
  ⟨us 15472 15487 p363.down (by decide +kernel)⟩

def p365 : PLift (Upto 15502) :=
  ⟨us 15487 15502 p364.down (by decide +kernel)⟩

def p366 : PLift (Upto 15517) :=
  ⟨us 15502 15517 p365.down (by decide +kernel)⟩

def p367 : PLift (Upto 15532) :=
  ⟨us 15517 15532 p366.down (by decide +kernel)⟩

def p368 : PLift (Upto 15547) :=
  ⟨us 15532 15547 p367.down (by decide +kernel)⟩

def p369 : PLift (Upto 15562) :=
  ⟨us 15547 15562 p368.down (by decide +kernel)⟩

def p370 : PLift (Upto 15577) :=
  ⟨us 15562 15577 p369.down (by decide +kernel)⟩

def p371 : PLift (Upto 15592) :=
  ⟨us 15577 15592 p370.down (by decide +kernel)⟩

def p372 : PLift (Upto 15606) :=
  ⟨us 15592 15606 p371.down (by decide +kernel)⟩

def p373 : PLift (Upto 15620) :=
  ⟨us 15606 15620 p372.down (by decide +kernel)⟩

def p374 : PLift (Upto 15634) :=
  ⟨us 15620 15634 p373.down (by decide +kernel)⟩

def p375 : PLift (Upto 15648) :=
  ⟨us 15634 15648 p374.down (by decide +kernel)⟩

theorem allD (m : ℕ) (hm : m < 15648) :
    Nat.count (fun k => Nat.Prime (m ^ 2 + 1 + k)) (2 * m + 1) = tbl m := by
  by_cases h0 : m < 3
  · interval_cases m
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · exact p375.down m (by omega) hm

theorem pi_sq : ∀ m, m ≤ 15648 → Nat.primeCounting (m ^ 2) = ps m := by
  intro m
  induction m with
  | zero =>
    intro _
    decide
  | succ m ih =>
    intro hm
    rw [ps_succ, ← ih (by omega), ← allD m (by omega)]
    unfold Nat.primeCounting Nat.primeCounting'
    rw [show (m + 1) ^ 2 + 1 = (m ^ 2 + 1) + (2 * m + 1) by ring, Nat.count_add]

/-- For the values `m ≥ 2`: the ratio at `m` differs from the ratios at `m + 1` and `m + 2` and exceeds
the ratios at `m + 3`, `m + 4`, `m + 5` (as far as these are at most `15647`); `a` is the table sum
below `m`. -/
def run1 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, m, a =>
    (decide (m < 2) ||
      ((decide (15647 < m + 1) || decide (a * (m + 1) ^ 2 ≠ (a + tbl m) * m ^ 2)) &&
       (decide (15647 < m + 2) ||
         decide (a * (m + 2) ^ 2 ≠ (a + tbl m + tbl (m + 1)) * m ^ 2)) &&
       (decide (15647 < m + 3) ||
         decide ((a + tbl m + tbl (m + 1) + tbl (m + 2)) * m ^ 2 < a * (m + 3) ^ 2)) &&
       (decide (15647 < m + 4) ||
         decide ((a + tbl m + tbl (m + 1) + tbl (m + 2) + tbl (m + 3)) * m ^ 2 <
           a * (m + 4) ^ 2)) &&
       (decide (15647 < m + 5) ||
         decide ((a + tbl m + tbl (m + 1) + tbl (m + 2) + tbl (m + 3) + tbl (m + 4)) * m ^ 2 <
           a * (m + 5) ^ 2)))) &&
    run1 n (m + 1) (a + tbl m)

/-- The ratio at `k` exceeds the ratio at `k + j`. -/
def G (k j : ℕ) : Prop := ps (k + j) * k ^ 2 < ps k * (k + j) ^ 2

theorem run1_spec : ∀ (n m : ℕ), run1 n m (ps m) = true → ∀ k, m ≤ k → k < m + n → 2 ≤ k →
    (k + 1 ≤ 15647 → ps k * (k + 1) ^ 2 ≠ ps (k + 1) * k ^ 2) ∧
    (k + 2 ≤ 15647 → ps k * (k + 2) ^ 2 ≠ ps (k + 2) * k ^ 2) ∧
    (k + 3 ≤ 15647 → G k 3) ∧ (k + 4 ≤ 15647 → G k 4) ∧ (k + 5 ≤ 15647 → G k 5) := by
  intro n
  induction n with
  | zero => intro m _ k h1 h2; omega
  | succ n ih =>
    intro m h k h1 h2 h3
    rw [run1, Bool.and_eq_true, ← ps_succ] at h
    rcases Nat.eq_or_lt_of_le h1 with h4 | h4
    · subst h4
      have h5 := h.1
      have e2 : ps (m + 1) + tbl (m + 1) = ps (m + 2) := (ps_succ (m + 1)).symm
      have e3 : ps (m + 2) + tbl (m + 2) = ps (m + 3) := (ps_succ (m + 2)).symm
      have e4 : ps (m + 3) + tbl (m + 3) = ps (m + 4) := (ps_succ (m + 3)).symm
      have e5 : ps (m + 4) + tbl (m + 4) = ps (m + 5) := (ps_succ (m + 4)).symm
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e2, e3, e4, e5] at h5
      rcases h5 with h5 | ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩
      · omega
      · refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
        · rcases g1 with g | g
          · omega
          · exact g
        · rcases g2 with g | g
          · omega
          · exact g
        · rcases g3 with g | g
          · omega
          · exact g
        · rcases g4 with g | g
          · omega
          · exact g
        · rcases g5 with g | g
          · omega
          · exact g
    · exact ih (m + 1) h.2 k h4 (by omega) h3

theorem run1_ok : run1 15648 0 0 = true := by decide +kernel

theorem run1_all : ∀ k, 2 ≤ k → k < 15648 →
    (k + 1 ≤ 15647 → ps k * (k + 1) ^ 2 ≠ ps (k + 1) * k ^ 2) ∧
    (k + 2 ≤ 15647 → ps k * (k + 2) ^ 2 ≠ ps (k + 2) * k ^ 2) ∧
    (k + 3 ≤ 15647 → G k 3) ∧ (k + 4 ≤ 15647 → G k 4) ∧ (k + 5 ≤ 15647 → G k 5) := by
  intro k h1 h2
  have h0 : ps 0 = 0 := by simp [ps]
  have hr : run1 15648 0 (ps 0) = true := by
    rw [h0]
    exact run1_ok
  exact run1_spec 15648 0 hr k (Nat.zero_le k) (by omega) h1

theorem trans_lt {A B C x y z : ℕ} (hx : 0 < x) (hz : 0 < z) (h1 : B * x < A * y)
    (h2 : C * y < B * z) : C * x < A * z := by
  have e1 : C * y * x < B * z * x := Nat.mul_lt_mul_of_pos_right h2 hx
  have e2 : B * x * z < A * y * z := Nat.mul_lt_mul_of_pos_right h1 hz
  have e3 : C * x * y < A * z * y := by
    calc C * x * y = C * y * x := by ring
      _ < B * z * x := e1
      _ = B * x * z := by ring
      _ < A * y * z := e2
      _ = A * z * y := by ring
  exact lt_of_mul_lt_mul_right e3 (Nat.zero_le y)

theorem far : ∀ j, 3 ≤ j → ∀ k, 2 ≤ k → k + j ≤ 15647 → G k j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj k hk hkj
    obtain ⟨-, -, g3, g4, g5⟩ := run1_all k hk (by omega)
    by_cases h6 : j < 6
    · have h7 : j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases h7 with rfl | rfl | rfl
      · exact g3 hkj
      · exact g4 hkj
      · exact g5 hkj
    · have h8 := ih (j - 3) (by omega) (by omega) (k + 3) (by omega) (by omega)
      have h9 := g3 (by omega)
      unfold G at h8 h9 ⊢
      have e : k + 3 + (j - 3) = k + j := by omega
      rw [e] at h8
      exact trans_lt (by positivity) (by positivity) h9 h8

theorem distinct (m n : ℕ) (h1 : 2 ≤ m) (h2 : m < n) (h3 : n ≤ 15647) :
    ps m * n ^ 2 ≠ ps n * m ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
  obtain ⟨g1, g2, -⟩ := run1_all m h1 (by omega)
  by_cases h4 : j < 3
  · have h5 : j = 1 ∨ j = 2 := by omega
    rcases h5 with rfl | rfl
    · exact g1 h3
    · exact g2 h3
  · have h6 := far j (by omega) m h1 h3
    unfold G at h6
    omega

end OMA.A38098

theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R2.H1 := by
  intro m n h1 h2 h3 h4 _
  rw [OMA.A38098.pi_sq m (by omega), OMA.A38098.pi_sq n (by omega)]
  exact OMA.A38098.distinct m n h1 h3 (by omega)
