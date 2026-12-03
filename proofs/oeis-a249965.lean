import OMAStatements.S_oeis_a249965
import Mathlib



namespace Mine.S_oeis_a249965

/-- `ilt x v` is `1` when `x < v`, else `0`. -/
def ilt (x v : ℕ) : ℕ := if x < v then 1 else 0

/-- `ile x v` is `1` when `x ≤ v`, else `0`. -/
def ile (x v : ℕ) : ℕ := if x ≤ v then 1 else 0

/-- `PP6 w.. v`: at most 1 of the window's values are below `v` and at least 3 are at most `v`. -/
def PP6 (w0 w1 w2 w3 w4 w5 v : ℕ) : Prop :=
  ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt w4 v + ilt w5 v ≤ 1 ∧
    3 ≤ ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile w4 v + ile w5 v

instance (w0 w1 w2 w3 w4 w5 v : ℕ) : Decidable (PP6 w0 w1 w2 w3 w4 w5 v) :=
  inferInstanceAs (Decidable (ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt w4 v + ilt w5 v ≤ 1 ∧
    3 ≤ ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile w4 v + ile w5 v))

/-- the window is not a hit: no entry `v` of it satisfies `PP6` -/
def GP (w0 w1 w2 w3 w4 w5 : ℕ) : Prop :=
  ¬PP6 w0 w1 w2 w3 w4 w5 w0 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w1 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w2 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w3 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w4 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w5

instance (w0 w1 w2 w3 w4 w5 : ℕ) : Decidable (GP w0 w1 w2 w3 w4 w5) :=
  inferInstanceAs (Decidable (¬PP6 w0 w1 w2 w3 w4 w5 w0 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w1 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w2 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w3 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w4 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w5))

/-- the array condition, window by window -/
def Q (x : Fin 10 → ℕ) : Prop :=
  GP (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    GP (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) ∧
    GP (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) ∧
    GP (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) ∧
    GP (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

/-- `a n` = number of arrays `x : Fin 10 → Fin (n + 1)` in which no window of 6 consecutive
entries is a hit. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 10 → Fin (n + 1))).filter fun x =>
    Q (fun i => (x i).val)).card

/-- The closed form and Colin Barker's conjectures for A249965: the closed form, the linear
recurrence for `n > 11`, and the g.f.
`x*(15 + 2660*x + 69986*x^2 + 497638*x^3 + 1254698*x^4 + 1248320*x^5 + 488690*x^6 + 65078*x^7 + 1715*x^8 + 0*x^9 + 0*x^10) / (1 - x)^11`. -/
def MainProp : Prop :=
    (∀ n : ℕ, 3628800 * (a n : ℤ) =
      3628800 * (n : ℤ) ^ 10 + 322560 * (n : ℤ) ^ 9 + 18748800 * (n : ℤ) ^ 8 + 7303680 * (n : ℤ) ^ 7 + -3810240 * (n : ℤ) ^ 6 + 30683520 * (n : ℤ) ^ 5 + -5745600 * (n : ℤ) ^ 4 + -7620480 * (n : ℤ) ^ 3 + 14394240 * (n : ℤ) ^ 2 + -3473280 * (n : ℤ) + 0) ∧
    (∀ n : ℕ, 11 < n →
      (a n : ℤ) = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3) - 330 * a (n - 4) + 462 * a (n - 5) - 462 * a (n - 6) + 330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9) - 11 * a (n - 10) + a (n - 11)) ∧
    (1 - PowerSeries.X) ^ 11 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.X * (15 + 2660 * PowerSeries.X + 69986 * PowerSeries.X ^ 2 + 497638 * PowerSeries.X ^ 3 + 1254698 * PowerSeries.X ^ 4 + 1248320 * PowerSeries.X ^ 5 + 488690 * PowerSeries.X ^ 6 + 65078 * PowerSeries.X ^ 7 + 1715 * PowerSeries.X ^ 8 + 0 * PowerSeries.X ^ 9 + 0 * PowerSeries.X ^ 10)


end Mine.S_oeis_a249965
open Mine.S_oeis_a249965


namespace Bulk
open Finset

/-- digits `V 0, V 1, .., V (n-1)` in base `2^B`, packed into one number -/
def pack (B : ℕ) (V : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack B V n + V n * 2 ^ (B * n)

theorem pack_congr (B : ℕ) (V U : ℕ → ℕ) : ∀ n, (∀ i, i < n → V i = U i) → pack B V n = pack B U n
  | 0, _ => rfl
  | n + 1, h => by
    show pack B V n + V n * 2 ^ (B * n) = pack B U n + U n * 2 ^ (B * n)
    rw [pack_congr B V U n (fun i hi => h i (by omega)), h n (by omega)]

theorem pack_lt (B : ℕ) (V : ℕ → ℕ) : ∀ n, (∀ i, i < n → V i < 2 ^ B) → pack B V n < 2 ^ (B * n)
  | 0, _ => by simp [pack]
  | n + 1, h => by
    have h1 := pack_lt B V n (fun i hi => h i (by omega))
    have h2 : V n + 1 ≤ 2 ^ B := h n (by omega)
    show pack B V n + V n * 2 ^ (B * n) < 2 ^ (B * (n + 1))
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by rw [Nat.mul_succ, pow_add, mul_comm]
    rw [h3]
    nlinarith [Nat.mul_le_mul_right (2 ^ (B * n)) h2]

theorem pack_add (B : ℕ) (V U : ℕ → ℕ) : ∀ n, pack B (fun i => V i + U i) n = pack B V n + pack B U n
  | 0 => rfl
  | n + 1 => by
    show pack B (fun i => V i + U i) n + (V n + U n) * 2 ^ (B * n) =
      pack B V n + V n * 2 ^ (B * n) + (pack B U n + U n * 2 ^ (B * n))
    rw [pack_add B V U n]; ring

theorem pack_zero (B : ℕ) : ∀ n, pack B (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by show pack B (fun _ => 0) n + 0 * 2 ^ (B * n) = 0; rw [pack_zero B n]; simp

theorem pack_mul (B c : ℕ) (V : ℕ → ℕ) : ∀ n, pack B (fun i => c * V i) n = c * pack B V n
  | 0 => rfl
  | n + 1 => by
    show pack B (fun i => c * V i) n + c * V n * 2 ^ (B * n) = c * (pack B V n + V n * 2 ^ (B * n))
    rw [pack_mul B c V n]; ring

/-- splitting off the low `j` digits -/
theorem pack_split (B : ℕ) (V : ℕ → ℕ) (j : ℕ) : ∀ n,
    pack B V (j + n) = pack B V j + 2 ^ (B * j) * pack B (fun i => V (i + j)) n
  | 0 => by simp [pack]
  | n + 1 => by
    show pack B V (j + n) + V (j + n) * 2 ^ (B * (j + n)) =
      pack B V j + 2 ^ (B * j) * (pack B (fun i => V (i + j)) n + V (n + j) * 2 ^ (B * n))
    rw [pack_split B V j n, Nat.mul_add B j n, pow_add, Nat.add_comm n j]; ring

theorem pack_shiftRight (B : ℕ) (V : ℕ → ℕ) (j n : ℕ) (h : ∀ i, i < j → V i < 2 ^ B) :
    pack B V (j + n) >>> (B * j) = pack B (fun i => V (i + j)) n := by
  rw [pack_split, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (pack_lt B V j h), Nat.zero_add]

theorem pack_shiftLeft (B : ℕ) (V : ℕ → ℕ) (j n : ℕ) :
    pack B V n <<< (B * j) = pack B (fun i => if i < j then 0 else V (i - j)) (j + n) := by
  rw [pack_split, Nat.shiftLeft_eq, pack_congr B (fun i => if i < j then 0 else V (i - j)) (fun _ => 0) j
    (fun i hi => by simp [hi]), pack_zero, Nat.zero_add, Nat.mul_comm]
  congr 1
  exact pack_congr B _ _ n (fun i _ => by simp)

theorem land_block (s a b c d : ℕ) (ha : a < 2 ^ s) (hc : c < 2 ^ s) :
    (a + b * 2 ^ s) &&& (c + d * 2 ^ s) = (a &&& c) + (b &&& d) * 2 ^ s := by
  have hac : a &&& c < 2 ^ s := Nat.and_lt_two_pow a hc
  have e1 : a + b * 2 ^ s = 2 ^ s * b + a := by ring
  have e2 : c + d * 2 ^ s = 2 ^ s * d + c := by ring
  have e3 : (a &&& c) + (b &&& d) * 2 ^ s = 2 ^ s * (b &&& d) + (a &&& c) := by ring
  rw [e1, e2, e3]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split <;> simp [Nat.testBit_and]

theorem pack_land (B : ℕ) (V U : ℕ → ℕ) : ∀ n, (∀ i, i < n → V i < 2 ^ B) → (∀ i, i < n → U i < 2 ^ B) →
    pack B V n &&& pack B U n = pack B (fun i => V i &&& U i) n
  | 0, _, _ => by simp [pack]
  | n + 1, hV, hU => by
    show (pack B V n + V n * 2 ^ (B * n)) &&& (pack B U n + U n * 2 ^ (B * n)) =
      pack B (fun i => V i &&& U i) n + (V n &&& U n) * 2 ^ (B * n)
    rw [land_block _ _ _ _ _ (pack_lt B V n (fun i hi => hV i (by omega)))
      (pack_lt B U n (fun i hi => hU i (by omega))),
      pack_land B V U n (fun i hi => hV i (by omega)) (fun i hi => hU i (by omega))]

theorem lor_block (s a b c d : ℕ) (ha : a < 2 ^ s) (hc : c < 2 ^ s) :
    (a + b * 2 ^ s) ||| (c + d * 2 ^ s) = (a ||| c) + (b ||| d) * 2 ^ s := by
  have hac : a ||| c < 2 ^ s := Nat.or_lt_two_pow ha hc
  have e1 : a + b * 2 ^ s = 2 ^ s * b + a := by ring
  have e2 : c + d * 2 ^ s = 2 ^ s * d + c := by ring
  have e3 : (a ||| c) + (b ||| d) * 2 ^ s = 2 ^ s * (b ||| d) + (a ||| c) := by ring
  rw [e1, e2, e3]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split <;> simp [Nat.testBit_or]

theorem pack_lor (B : ℕ) (V U : ℕ → ℕ) : ∀ n, (∀ i, i < n → V i < 2 ^ B) → (∀ i, i < n → U i < 2 ^ B) →
    pack B V n ||| pack B U n = pack B (fun i => V i ||| U i) n
  | 0, _, _ => by simp [pack]
  | n + 1, hV, hU => by
    show (pack B V n + V n * 2 ^ (B * n)) ||| (pack B U n + U n * 2 ^ (B * n)) =
      pack B (fun i => V i ||| U i) n + (V n ||| U n) * 2 ^ (B * n)
    rw [lor_block _ _ _ _ _ (pack_lt B V n (fun i hi => hV i (by omega)))
      (pack_lt B U n (fun i hi => hU i (by omega))),
      pack_lor B V U n (fun i hi => hV i (by omega)) (fun i hi => hU i (by omega))]

/-- the sum of the digits, read off with one `mod` -/
theorem pack_modEq (B : ℕ) (V : ℕ → ℕ) : ∀ n, pack B V n ≡ ∑ i ∈ range n, V i [MOD 2 ^ B - 1]
  | 0 => by simp [pack]; rfl
  | n + 1 => by
    show pack B V n + V n * 2 ^ (B * n) ≡ _ [MOD 2 ^ B - 1]
    rw [Finset.sum_range_succ]
    have h1 : 2 ^ B ≡ 1 [MOD 2 ^ B - 1] := by
      have : 2 ^ B = (2 ^ B - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm
      conv_lhs => rw [this]
      exact Nat.ModEq.symm (by simp [Nat.ModEq])
    have h2 : 2 ^ (B * n) ≡ 1 [MOD 2 ^ B - 1] := by
      rw [pow_mul]; simpa using h1.pow n
    have h3 := (Nat.ModEq.refl (V n)).mul h2
    rw [mul_one] at h3
    exact (pack_modEq B V n).add h3

theorem pack_sum (B : ℕ) (V : ℕ → ℕ) (n : ℕ) (h : ∑ i ∈ range n, V i < 2 ^ B - 1) :
    pack B V n % (2 ^ B - 1) = ∑ i ∈ range n, V i := by
  have := pack_modEq B V n
  rw [Nat.ModEq, Nat.mod_eq_of_lt h] at this
  exact this

/-- a table with `N1 * N2` entries as `N2` blocks of `N1` -/
theorem pack_pack (B N1 : ℕ) (V : ℕ → ℕ) : ∀ N2,
    pack B V (N1 * N2) = pack (B * N1) (fun j => pack B (fun i => V (i + N1 * j)) N1) N2
  | 0 => rfl
  | N2 + 1 => by
    show pack B V (N1 * (N2 + 1)) = pack (B * N1) (fun j => pack B (fun i => V (i + N1 * j)) N1) N2 +
      pack B (fun i => V (i + N1 * N2)) N1 * 2 ^ (B * N1 * N2)
    rw [Nat.mul_succ, pack_split, pack_pack B N1 V N2, Nat.mul_assoc]; ring


theorem pack_ext (B : ℕ) (V : ℕ → ℕ) (n : ℕ) : ∀ e, (∀ i, n ≤ i → i < n + e → V i = 0) →
    pack B V (n + e) = pack B V n
  | 0, _ => rfl
  | e + 1, h => by
    show pack B V (n + e) + V (n + e) * 2 ^ (B * (n + e)) = pack B V n
    rw [h (n + e) (by omega) (by omega), pack_ext B V n e (fun i h1 h2 => h i h1 (by omega))]; simp

theorem pack_sub (B : ℕ) (V U : ℕ → ℕ) (n : ℕ) (h : ∀ i, i < n → U i ≤ V i) :
    pack B (fun i => V i - U i) n = pack B V n - pack B U n := by
  have h1 := pack_add B (fun i => V i - U i) U n
  rw [pack_congr B (fun i => V i - U i + U i) V n (fun i hi => Nat.sub_add_cancel (h i hi))] at h1
  omega

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_congr (f g : ℕ → ℕ) : ∀ k, (∀ a, a < k → f a = g a) → sumTo f k = sumTo g k
  | 0, _ => rfl
  | k + 1, h => by
    show sumTo f k + f k = sumTo g k + g k
    rw [sumTo_congr f g k (fun a ha => h a (by omega)), h k (by omega)]

theorem sumTo_zero : ∀ k, sumTo (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by show sumTo (fun _ => 0) k + 0 = 0; rw [sumTo_zero k]

theorem sumTo_single (f : ℕ → ℕ) (t : ℕ) : ∀ k, t < k → (∀ a, a < k → a ≠ t → f a = 0) → sumTo f k = f t
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, h, h0 => by
    show sumTo f k + f k = f t
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
    · rw [sumTo_single f t k h1 (fun a ha hne => h0 a (by omega) hne), h0 k (by omega) (by omega), Nat.add_zero]
    · rw [h1, sumTo_congr f (fun _ => 0) k (fun a ha => h0 a (by omega) (by omega)), sumTo_zero]; simp

theorem pack_sumTo (B : ℕ) (V : ℕ → ℕ → ℕ) (n : ℕ) : ∀ m,
    pack B (fun i => sumTo (fun a => V a i) m) n = sumTo (fun a => pack B (V a) n) m
  | 0 => pack_zero B n
  | m + 1 => by
    show pack B (fun i => sumTo (fun a => V a i) m + V m i) n = sumTo (fun a => pack B (V a) n) m + pack B (V m) n
    rw [pack_add, pack_sumTo B V n m]

theorem pack_sumTo2 (B : ℕ) (G : ℕ → ℕ → ℕ → ℕ) (n k1 k2 : ℕ) :
    sumTo (fun a => sumTo (fun b => pack B (G a b) n) k2) k1 =
      pack B (fun i => sumTo (fun a => sumTo (fun b => G a b i) k2) k1) n := by
  have h1 : sumTo (fun a => sumTo (fun b => pack B (G a b) n) k2) k1 =
      sumTo (fun a => pack B (fun i => sumTo (fun b => G a b i) k2) n) k1 :=
    sumTo_congr _ _ k1 (fun a _ => (pack_sumTo B (G a) n k2).symm)
  exact h1.trans (pack_sumTo B (fun a i => sumTo (fun b => G a b i) k2) n k1).symm

/-- one level of the table: the digit at weight `K` is replaced, under the masks `M s0 d` -/
def step (B k K : ℕ) (M : ℕ → ℕ → ℕ) (T : ℕ) : ℕ :=
  sumTo (fun s0 => sumTo (fun d => ((T >>> (B * (d * K))) &&& M s0 d) <<< (B * (s0 * K))) k) k

theorem step_spec (B k K N : ℕ) (hk : 0 < k) (hK : 0 < K) (hKN : k * K ≤ N)
    (μ : ℕ → ℕ → ℕ → Bool) (H : ℕ → ℕ)
    (hH : ∀ i, i < N → H i < 2 ^ B)
    (hμ : ∀ s0 d J, μ s0 d J = true → J / K % k = 0 ∧ J < N)
    (hN : ∀ J d, J < N → J / K % k = 0 → d < k → J + d * K < N) :
    step B k K (fun s0 d => pack B (fun J => cond (μ s0 d J) (2 ^ B - 1) 0) N) (pack B H N) =
      pack B (fun i => sumTo (fun d => cond (μ (i / K % k) d (i - i / K % k * K))
        (H (i - i / K % k * K + d * K)) 0) k) N := by
  have hone : 2 ^ B - 1 < 2 ^ B := Nat.sub_lt (Nat.two_pow_pos B) Nat.one_pos
  have hterm : ∀ s0, s0 < k → ∀ d, d < k →
      ((pack B H N >>> (B * (d * K))) &&& pack B (fun J => cond (μ s0 d J) (2 ^ B - 1) 0) N) <<< (B * (s0 * K)) =
      pack B (fun i => if i < s0 * K then 0 else
        (H (i - s0 * K + d * K) &&& cond (μ s0 d (i - s0 * K)) (2 ^ B - 1) 0)) (N + N) := by
    intro s0 hs0 d hd
    have hdK : d * K ≤ N := le_trans (Nat.mul_le_mul_right K hd.le) hKN
    have hsK : s0 * K ≤ N := le_trans (Nat.mul_le_mul_right K hs0.le) hKN
    have hm0 : ∀ J, N - d * K ≤ J → cond (μ s0 d J) (2 ^ B - 1) 0 = 0 := by
      intro J hJ
      cases hm : μ s0 d J with
      | false => rfl
      | true =>
        obtain ⟨h1, h2⟩ := hμ s0 d J hm
        have := hN J d h2 h1 hd
        omega
    have e1 : pack B H N >>> (B * (d * K)) = pack B (fun i => H (i + d * K)) (N - d * K) := by
      have hN' : N = d * K + (N - d * K) := by omega
      conv_lhs => rw [hN']
      exact pack_shiftRight B H (d * K) (N - d * K) (fun i hi => hH i (by omega))
    have e2 : pack B (fun J => cond (μ s0 d J) (2 ^ B - 1) 0) N =
        pack B (fun J => cond (μ s0 d J) (2 ^ B - 1) 0) (N - d * K) := by
      have hN' : N = (N - d * K) + d * K := by omega
      conv_lhs => rw [hN']
      exact pack_ext B _ (N - d * K) (d * K) (fun J h1 _ => hm0 J h1)
    have e3 := pack_land B (fun i => H (i + d * K)) (fun J => cond (μ s0 d J) (2 ^ B - 1) 0) (N - d * K)
      (fun i hi => hH _ (by omega))
      (fun J _ => by
        show cond (μ s0 d J) (2 ^ B - 1) 0 < 2 ^ B
        cases μ s0 d J
        · exact Nat.two_pow_pos B
        · exact hone)
    rw [e1, e2, e3, pack_shiftLeft]
    have e4 : N + N = (s0 * K + (N - d * K)) + (N + N - (s0 * K + (N - d * K))) := by omega
    rw [e4]
    symm
    apply pack_ext
    intro i h1 _
    have hnl : ¬ i < s0 * K := by omega
    rw [if_neg hnl, hm0 (i - s0 * K) (by omega)]
    simp
  have hstep : step B k K (fun s0 d => pack B (fun J => cond (μ s0 d J) (2 ^ B - 1) 0) N) (pack B H N) =
      sumTo (fun s0 => sumTo (fun d => pack B (fun i => if i < s0 * K then 0 else
        (H (i - s0 * K + d * K) &&& cond (μ s0 d (i - s0 * K)) (2 ^ B - 1) 0)) (N + N)) k) k :=
    sumTo_congr _ _ k (fun s0 hs0 => sumTo_congr _ _ k (fun d hd => hterm s0 hs0 d hd))
  have hpt : ∀ i, sumTo (fun s0 => sumTo (fun d => if i < s0 * K then 0 else
        (H (i - s0 * K + d * K) &&& cond (μ s0 d (i - s0 * K)) (2 ^ B - 1) 0)) k) k =
      sumTo (fun d => cond (μ (i / K % k) d (i - i / K % k * K)) (H (i - i / K % k * K + d * K)) 0) k := by
    intro i
    have ht : i / K % k < k := Nat.mod_lt _ hk
    have htK : i / K % k * K ≤ i :=
      le_trans (Nat.mul_le_mul_right K (Nat.mod_le _ _)) (Nat.div_mul_le_self i K)
    have hz : ∀ s0, s0 < k → s0 ≠ i / K % k → sumTo (fun d => if i < s0 * K then 0 else
        (H (i - s0 * K + d * K) &&& cond (μ s0 d (i - s0 * K)) (2 ^ B - 1) 0)) k = 0 := by
      intro s0 hs0 hne
      refine (sumTo_congr _ (fun _ => 0) k (fun d hd => ?_)).trans (sumTo_zero k)
      by_cases hlt : i < s0 * K
      · exact if_pos hlt
      · rw [if_neg hlt]
        cases hm : μ s0 d (i - s0 * K) with
        | false => simp
        | true =>
          exfalso
          obtain ⟨h1, -⟩ := hμ _ _ _ hm
          apply hne
          have h5 : i = (i - s0 * K) + s0 * K := by omega
          have h6 : i / K = (i - s0 * K) / K + s0 := by
            conv_lhs => rw [h5]
            exact Nat.add_mul_div_right _ _ hK
          rw [h6, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs0]
    rw [sumTo_single _ (i / K % k) k ht hz]
    refine sumTo_congr _ _ k (fun d hd => ?_)
    have hnl : ¬ i < i / K % k * K := by omega
    show (if i < i / K % k * K then 0 else
        (H (i - i / K % k * K + d * K) &&& cond (μ (i / K % k) d (i - i / K % k * K)) (2 ^ B - 1) 0)) = _
    rw [if_neg hnl]
    cases hm : μ (i / K % k) d (i - i / K % k * K) with
    | false => simp
    | true =>
      obtain ⟨h1, h2⟩ := hμ _ _ _ hm
      have h3 := hH _ (hN _ d h2 h1 hd)
      simp only [cond_true]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h3]
  refine hstep.trans ((pack_sumTo2 B _ (N + N) k k).trans ?_)
  refine (pack_congr B _ _ (N + N) (fun i _ => hpt i)).trans ?_
  refine pack_ext B _ N N (fun i h1 _ => ?_)
  have ht : i / K % k < k := Nat.mod_lt _ hk
  have htK : i / K % k * K ≤ i :=
    le_trans (Nat.mul_le_mul_right K (Nat.mod_le _ _)) (Nat.div_mul_le_self i K)
  refine (sumTo_congr _ (fun _ => 0) k (fun d hd => ?_)).trans (sumTo_zero k)
  cases hm : μ (i / K % k) d (i - i / K % k * K) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨h1, h2⟩ := hμ _ _ _ hm
    have := hN _ (i / K % k) h2 h1 ht
    omega


/-- the pack of `n` ones, in closed form -/
def rep (B n : ℕ) : ℕ := (2 ^ (B * n) - 1) / (2 ^ B - 1)

theorem pack_one_mul (B : ℕ) : ∀ n, pack B (fun _ => 1) n * (2 ^ B - 1) = 2 ^ (B * n) - 1
  | 0 => by simp [pack]
  | n + 1 => by
    show (pack B (fun _ => 1) n + 1 * 2 ^ (B * n)) * (2 ^ B - 1) = 2 ^ (B * (n + 1)) - 1
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (B * n) := Nat.one_le_two_pow
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ (B * n) * 2 ^ B := by rw [Nat.mul_succ, pow_add]
    rw [Nat.add_mul, pack_one_mul B n, h3]
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ B = a + 1 := ⟨2 ^ B - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, 2 ^ (B * n) = b + 1 := ⟨2 ^ (B * n) - 1, by omega⟩
    rw [ha, hb]
    have h4 : (b + 1) * (a + 1) = b + 1 - 1 + 1 * (b + 1) * (a + 1 - 1) + 1 := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h4]
    omega

theorem rep_eq (B n : ℕ) (hB : 0 < B) : rep B n = pack B (fun _ => 1) n := by
  have h1 : 1 < 2 ^ B := Nat.one_lt_two_pow (by omega)
  unfold rep
  rw [← pack_one_mul B n]
  exact Nat.mul_div_cancel _ (by omega)

theorem pack_tensor_div (B N1 : ℕ) (g : ℕ → ℕ) (hN : 0 < N1) (N2 : ℕ) :
    pack B (fun i => g (i / N1)) (N1 * N2) = pack B (fun _ => 1) N1 * pack (B * N1) g N2 := by
  rw [pack_pack, ← pack_mul]
  refine pack_congr _ _ _ N2 (fun j _ => ?_)
  show pack B (fun i => g ((i + N1 * j) / N1)) N1 = pack B (fun _ => 1) N1 * g j
  rw [Nat.mul_comm (pack B (fun _ => 1) N1) (g j), ← pack_mul]
  refine pack_congr _ _ _ N1 (fun i hi => ?_)
  show g ((i + N1 * j) / N1) = g j * 1
  rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hi, Nat.zero_add, Nat.mul_one]

theorem pack_tensor_mod (B N1 : ℕ) (g : ℕ → ℕ) (N2 : ℕ) :
    pack B (fun i => g (i % N1)) (N1 * N2) = pack B g N1 * pack (B * N1) (fun _ => 1) N2 := by
  rw [pack_pack, ← pack_mul]
  refine pack_congr _ _ _ N2 (fun j _ => ?_)
  show pack B (fun i => g ((i + N1 * j) % N1)) N1 = pack B g N1 * 1
  rw [Nat.mul_one]
  refine pack_congr _ _ _ N1 (fun i hi => ?_)
  show g ((i + N1 * j) % N1) = g i
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem pack_ilt (B v k : ℕ) (h : v ≤ k) :
    pack B (fun j => if j < v then 1 else 0) k = pack B (fun _ => 1) v := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pack_ext B (fun j => if j < v then 1 else 0) v e (fun i h1 _ => if_neg (by omega))]
  exact pack_congr _ _ _ v (fun i hi => if_pos hi)

/-- the indicator "the digit of weight `K` is below `v`" over a table of `K * (k * K2)` entries -/
theorem pack_digit_lt (B k K K2 v : ℕ) (hB : 0 < B) (hk : 0 < k) (hK : 0 < K) (hv : v ≤ k) :
    pack B (fun i => if i / K % k < v then 1 else 0) (K * (k * K2)) =
      rep B K * rep (B * K) v * rep (B * K * k) K2 := by
  have h1 := pack_tensor_div B K (fun j => if j % k < v then 1 else 0) hK (k * K2)
  have h2 := pack_tensor_mod (B * K) k (fun t => if t < v then 1 else 0) K2
  rw [h2, pack_ilt (B * K) v k hv] at h1
  rw [rep_eq B K hB, rep_eq (B * K) v (Nat.mul_pos hB hK),
    rep_eq (B * K * k) K2 (Nat.mul_pos (Nat.mul_pos hB hK) hk)]
  exact h1.trans (Nat.mul_assoc _ _ _).symm

theorem digit_dec (k K u t r : ℕ) (hk : 0 < k) (hK : 0 < K) (ht : t < k) (hr : r < K) :
    (K * (k * u + t) + r) / K % k = t ∧ (K * (k * u + t) + r) % K = r ∧
      (K * (k * u + t) + r) / (K * k) = u := by
  have a : (K * (k * u + t) + r) / K = k * u + t := by
    rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hr, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [a, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [← Nat.div_div_eq_div_mul, a, Nat.mul_add_div hk, Nat.div_eq_of_lt ht, Nat.add_zero]

/-- the three facts about replacing the digit of weight `K` -/
theorem digit_set (k K i d : ℕ) (hk : 0 < k) (hK : 0 < K) (hd : d < k) :
    (i - i / K % k * K + d * K) / K % k = d ∧
    (i - i / K % k * K + d * K) % K = i % K ∧
    (i - i / K % k * K + d * K) / (K * k) = i / (K * k) := by
  have hr : i % K < K := Nat.mod_lt _ hK
  have hi : i = K * (k * (i / K / k) + i / K % k) + i % K := by
    rw [Nat.div_add_mod, Nat.div_add_mod]
  have h4 : i = K * (k * (i / K / k)) + i % K + i / K % k * K := hi.trans (by ring)
  have h5 : K * (k * (i / K / k) + d) + i % K = K * (k * (i / K / k)) + i % K + d * K := by ring
  have h3 : i - i / K % k * K + d * K = K * (k * (i / K / k) + d) + i % K := by omega
  obtain ⟨a, b, c⟩ := digit_dec k K (i / K / k) d (i % K) hk hK hd hr
  rw [h3]
  exact ⟨a, b, c.trans (Nat.div_div_eq_div_mul i K k)⟩


/-- how many of the 5 digits of `i` are below `v` -/
def clt (k i v : ℕ) : ℕ :=
  (if i / k ^ 0 % k < v then 1 else 0) + (if i / k ^ 1 % k < v then 1 else 0) + (if i / k ^ 2 % k < v then 1 else 0) + (if i / k ^ 3 % k < v then 1 else 0) + (if i / k ^ 4 % k < v then 1 else 0)

def ILT (B k p v : ℕ) : ℕ := rep B (k ^ p) * rep (B * k ^ p) v * rep (B * k ^ p * k) (k ^ (4 - p))

def CLT (B k v : ℕ) : ℕ := ILT B k 0 v + ILT B k 1 v + ILT B k 2 v + ILT B k 3 v + ILT B k 4 v

theorem ILT_eq (B k p v : ℕ) (hB : 0 < B) (hk : 0 < k) (hp : p ≤ 4) (hv : v ≤ k) :
    ILT B k p v = pack B (fun i => if i / k ^ p % k < v then 1 else 0) (k ^ 5) := by
  have h := pack_digit_lt B k (k ^ p) (k ^ (4 - p)) v hB hk (pow_pos hk p) hv
  have e : k ^ p * (k * k ^ (4 - p)) = k ^ 5 := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [e] at h
  exact h.symm

theorem CLT_eq (B k v : ℕ) (hB : 0 < B) (hk : 0 < k) (hv : v ≤ k) :
    CLT B k v = pack B (fun i => clt k i v) (k ^ 5) := by
  unfold CLT
  rw [ILT_eq B k 0 v hB hk (by omega) hv, ILT_eq B k 1 v hB hk (by omega) hv, ILT_eq B k 2 v hB hk (by omega) hv, ILT_eq B k 3 v hB hk (by omega) hv, ILT_eq B k 4 v hB hk (by omega) hv, ← pack_add, ← pack_add, ← pack_add, ← pack_add]
  rfl

theorem clt_le (k i v : ℕ) : clt k i v ≤ 5 := by
  unfold clt
  have h : ∀ c : Prop, [Decidable c] → (if c then 1 else 0) ≤ 1 := fun c _ => by split <;> omega
  have h0 := h (i / k ^ 0 % k < v)
  have h1 := h (i / k ^ 1 % k < v)
  have h2 := h (i / k ^ 2 % k < v)
  have h3 := h (i / k ^ 3 % k < v)
  have h4 := h (i / k ^ 4 % k < v)
  omega

theorem and8 : ∀ x < 16, ∀ y < 16, x &&& y &&& 8 = if 8 ≤ x ∧ 8 ≤ y then 8 else 0 := by decide +kernel
theorem and256 : ∀ z < 512, z &&& 256 = 256 * (z / 256) := by decide +kernel
theorem and256' : ∀ a < 2, ∀ s < 2, (256 * a) &&& (256 * s) = 256 * (a * s) := by decide +kernel

def ilt (x v : ℕ) : ℕ := if x < v then 1 else 0
def ile (x v : ℕ) : ℕ := if x ≤ v then 1 else 0

/-- digits of the hit test at threshold `v` (px = 8 + P - 1, cy = 6 - P); bit 3 of `hx` is set iff
at most P-1 window entries are below v, bit 3 of `hy` iff at least P+1 are at most v
(window = s0, the four digits of J other than the selected one, which is 0, and d) -/
def hx (px k s0 d v J : ℕ) : ℕ := (px + (if 0 < v then 1 else 0)) - (clt k J v + (ilt s0 v + ilt d v))
def hy (cy k s0 d v J : ℕ) : ℕ := clt k J (v + 1) + (ile s0 v + ile d v + cy)
def hS (px cy k s0 d J : ℕ) : ℕ := sumTo (fun v => hx px k s0 d v J &&& hy cy k s0 d v J &&& 8) k
def eJ (px cy k s0 d J : ℕ) : ℕ := (hS px cy k s0 d J + 248) / 256

-- the same, as whole tables
def ONES (B k : ℕ) : ℕ := rep B (k ^ 5)
def HX (B px k s0 d v : ℕ) : ℕ :=
  (px + (if 0 < v then 1 else 0)) * ONES B k - (CLT B k v + (ilt s0 v + ilt d v) * ONES B k)
def HY (B cy k s0 d v : ℕ) : ℕ := CLT B k (v + 1) + (ile s0 v + ile d v + cy) * ONES B k
def HS (B px cy k s0 d : ℕ) : ℕ :=
  sumTo (fun v => HX B px k s0 d v &&& HY B cy k s0 d v &&& (8 * ONES B k)) k
def E256 (B px cy k s0 d : ℕ) : ℕ := (HS B px cy k s0 d + 248 * ONES B k) &&& (256 * ONES B k)
def MASK (B px cy k q s0 d : ℕ) : ℕ :=
  (2 ^ B - 1) * ((E256 B px cy k s0 d &&& (256 * ILT B k q 1)) / 256)


theorem sumTo_le (f : ℕ → ℕ) (c : ℕ) : ∀ k, (∀ a, a < k → f a ≤ c) → sumTo f k ≤ c * k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    show sumTo f k + f k ≤ c * (k + 1)
    have h1 := sumTo_le f c k (fun a ha => h a (by omega))
    have h2 := h k (by omega)
    rw [Nat.mul_succ]; omega

theorem ilt_le (x v : ℕ) : ilt x v ≤ 1 := by unfold ilt; split <;> omega
theorem ile_le (x v : ℕ) : ile x v ≤ 1 := by unfold ile; split <;> omega

theorem ONES_mul (B k c : ℕ) (hB : 0 < B) : c * ONES B k = pack B (fun _ => c) (k ^ 5) := by
  unfold ONES
  rw [rep_eq B _ hB, ← pack_mul]
  exact pack_congr B _ _ _ (fun i _ => Nat.mul_one c)

theorem hx_lt (px k s0 d v J : ℕ) (hpx : px ≤ 14) : hx px k s0 d v J < 16 := by
  unfold hx; split <;> omega

theorem hy_lt (cy k s0 d v J : ℕ) (hcy : cy ≤ 8) : hy cy k s0 d v J < 16 := by
  have h1 := clt_le k J (v + 1)
  have h2 := ile_le s0 v
  have h3 := ile_le d v
  unfold hy; omega

theorem HX_eq (B px k s0 d v : ℕ) (hB : 0 < B) (hk : 0 < k) (hv : v ≤ k) (hpx : 7 ≤ px) :
    HX B px k s0 d v = pack B (fun J => hx px k s0 d v J) (k ^ 5) := by
  unfold HX
  rw [ONES_mul B k _ hB, ONES_mul B k _ hB, CLT_eq B k v hB hk hv, ← pack_add]
  refine (pack_sub B (fun _ => px + (if 0 < v then 1 else 0))
    (fun J => clt k J v + (ilt s0 v + ilt d v)) (k ^ 5) (fun J _ => ?_)).symm
  have h1 := clt_le k J v
  have h2 := ilt_le s0 v
  have h3 := ilt_le d v
  show clt k J v + (ilt s0 v + ilt d v) ≤ px + (if 0 < v then 1 else 0)
  omega

theorem HY_eq (B cy k s0 d v : ℕ) (hB : 0 < B) (hk : 0 < k) (hv : v < k) :
    HY B cy k s0 d v = pack B (fun J => hy cy k s0 d v J) (k ^ 5) := by
  unfold HY
  rw [ONES_mul B k _ hB, CLT_eq B k (v + 1) hB hk hv, ← pack_add]
  rfl

theorem HS_eq (B px cy k s0 d : ℕ) (hB : 4 ≤ B) (hk : 0 < k) (hpx : 7 ≤ px ∧ px ≤ 14) (hcy : cy ≤ 8) :
    HS B px cy k s0 d = pack B (fun J => hS px cy k s0 d J) (k ^ 5) := by
  have h16 : (16 : ℕ) ≤ 2 ^ B := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have hH : ∀ v, v < k → HX B px k s0 d v &&& HY B cy k s0 d v &&& (8 * ONES B k) =
      pack B (fun J => hx px k s0 d v J &&& hy cy k s0 d v J &&& 8) (k ^ 5) := by
    intro v hv
    have hxb : ∀ J, hx px k s0 d v J < 2 ^ B := fun J => lt_of_lt_of_le (hx_lt px k s0 d v J hpx.2) h16
    have hyb : ∀ J, hy cy k s0 d v J < 2 ^ B := fun J => lt_of_lt_of_le (hy_lt cy k s0 d v J hcy) h16
    rw [HX_eq B px k s0 d v (by omega) hk hv.le hpx.1, HY_eq B cy k s0 d v (by omega) hk hv,
      ONES_mul B k 8 (by omega),
      pack_land B (fun J => hx px k s0 d v J) (fun J => hy cy k s0 d v J) (k ^ 5) (fun J _ => hxb J) (fun J _ => hyb J),
      pack_land B (fun J => hx px k s0 d v J &&& hy cy k s0 d v J) (fun _ => 8) (k ^ 5)
        (fun J _ => Nat.and_lt_two_pow _ (hyb J)) (fun _ _ => by omega)]
  unfold HS
  exact (sumTo_congr _ _ k hH).trans
    (pack_sumTo B (fun v J => hx px k s0 d v J &&& hy cy k s0 d v J &&& 8) (k ^ 5) k).symm

theorem hS_le (px cy k s0 d J : ℕ) : hS px cy k s0 d J ≤ 8 * k :=
  sumTo_le _ 8 k (fun _ _ => Nat.and_le_right)

theorem MASK_eq (B px cy k q s0 d : ℕ) (hB : 10 ≤ B) (hk : 0 < k) (hk' : k ≤ 30)
    (hpx : 7 ≤ px ∧ px ≤ 14) (hcy : cy ≤ 8) (hq : q ≤ 4) :
    MASK B px cy k q s0 d =
      pack B (fun J => (2 ^ B - 1) * (eJ px cy k s0 d J * (if J / k ^ q % k < 1 then 1 else 0))) (k ^ 5) := by
  have h1024 : (1024 : ℕ) ≤ 2 ^ B := by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have hz : ∀ J, hS px cy k s0 d J + 248 < 512 := fun J => by
    have := hS_le px cy k s0 d J; omega
  have he : ∀ J, eJ px cy k s0 d J < 2 := fun J => by
    unfold eJ; have := hz J; omega
  have hE : E256 B px cy k s0 d = pack B (fun J => 256 * eJ px cy k s0 d J) (k ^ 5) := by
    unfold E256
    rw [HS_eq B px cy k s0 d (by omega) hk hpx hcy, ONES_mul B k 248 (by omega), ← pack_add,
      ONES_mul B k 256 (by omega),
      pack_land B (fun J => hS px cy k s0 d J + 248) (fun _ => 256) (k ^ 5)
        (fun J _ => by have := hz J; omega) (fun _ _ => by omega)]
    exact pack_congr B _ _ _ (fun J _ => and256 _ (hz J))
  unfold MASK
  rw [hE, ILT_eq B k q 1 (by omega) hk hq (by omega), ← pack_mul,
    pack_land B (fun J => 256 * eJ px cy k s0 d J) (fun J => 256 * (if J / k ^ q % k < 1 then 1 else 0)) (k ^ 5)
      (fun J _ => by have := he J; omega) (fun J _ => by split <;> omega),
    pack_congr B _ (fun J => 256 * (eJ px cy k s0 d J * (if J / k ^ q % k < 1 then 1 else 0))) (k ^ 5)
      (fun J _ => and256' _ (he J) _ (by split <;> omega)),
    pack_mul, Nat.mul_div_cancel_left _ (by norm_num : 0 < 256), ← pack_mul]

def MASKn (B px cy k q s0 d : ℕ) : ℕ :=
  (2 ^ B - 1) * (((256 * ONES B k - E256 B px cy k s0 d) &&& (256 * ILT B k q 1)) / 256)

theorem MASKn_eq (B px cy k q s0 d : ℕ) (hB : 10 ≤ B) (hk : 0 < k) (hk' : k ≤ 30)
    (hpx : 7 ≤ px ∧ px ≤ 14) (hcy : cy ≤ 8) (hq : q ≤ 4) :
    MASKn B px cy k q s0 d =
      pack B (fun J => (2 ^ B - 1) * ((1 - eJ px cy k s0 d J) * (if J / k ^ q % k < 1 then 1 else 0))) (k ^ 5) := by
  have h1024 : (1024 : ℕ) ≤ 2 ^ B := by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have hz : ∀ J, hS px cy k s0 d J + 248 < 512 := fun J => by
    have := hS_le px cy k s0 d J; omega
  have he : ∀ J, eJ px cy k s0 d J < 2 := fun J => by
    unfold eJ; have := hz J; omega
  have hE : E256 B px cy k s0 d = pack B (fun J => 256 * eJ px cy k s0 d J) (k ^ 5) := by
    unfold E256
    rw [HS_eq B px cy k s0 d (by omega) hk hpx hcy, ONES_mul B k 248 (by omega), ← pack_add,
      ONES_mul B k 256 (by omega),
      pack_land B (fun J => hS px cy k s0 d J + 248) (fun _ => 256) (k ^ 5)
        (fun J _ => by have := hz J; omega) (fun _ _ => by omega)]
    exact pack_congr B _ _ _ (fun J _ => and256 _ (hz J))
  have hE' : 256 * ONES B k - E256 B px cy k s0 d = pack B (fun J => 256 * (1 - eJ px cy k s0 d J)) (k ^ 5) := by
    rw [hE, ONES_mul B k 256 (by omega),
      ← pack_sub B (fun _ => 256) (fun J => 256 * eJ px cy k s0 d J) (k ^ 5) (fun J _ => by
          show 256 * eJ px cy k s0 d J ≤ 256
          have := he J; omega)]
    exact pack_congr B _ _ _ (fun J _ => by
      show 256 - 256 * eJ px cy k s0 d J = 256 * (1 - eJ px cy k s0 d J)
      have := he J; omega)
  unfold MASKn
  rw [hE', ILT_eq B k q 1 (by omega) hk hq (by omega), ← pack_mul,
    pack_land B (fun J => 256 * (1 - eJ px cy k s0 d J)) (fun J => 256 * (if J / k ^ q % k < 1 then 1 else 0)) (k ^ 5)
      (fun J _ => by have := he J; omega) (fun J _ => by split <;> omega),
    pack_congr B _ (fun J => 256 * ((1 - eJ px cy k s0 d J) * (if J / k ^ q % k < 1 then 1 else 0))) (k ^ 5)
      (fun J _ => and256' _ (by have := he J; omega) _ (by split <;> omega)),
    pack_mul, Nat.mul_div_cancel_left _ (by norm_num : 0 < 256), ← pack_mul]



theorem ilt_succ (x v : ℕ) : ilt x (v + 1) = ile x v := by
  unfold ilt ile; split_ifs <;> omega

theorem sumTo_eq (f : ℕ → ℕ) : ∀ k, sumTo f k = ∑ a ∈ range k, f a
  | 0 => rfl
  | k + 1 => by rw [Finset.sum_range_succ, ← sumTo_eq f k]; rfl

theorem sumTo_ge (f : ℕ → ℕ) (v : ℕ) : ∀ k, v < k → f v ≤ sumTo f k
  | 0, h => absurd h (Nat.not_lt_zero v)
  | k + 1, h => by
    show f v ≤ sumTo f k + f k
    by_cases h1 : v < k
    · have := sumTo_ge f v k h1; omega
    · have h2 : v = k := by omega
      rw [h2]; omega

theorem sumTo_add (g : ℕ → ℕ) (a : ℕ) : ∀ b, sumTo g (a + b) = sumTo g a + sumTo (fun j => g (a + j)) b
  | 0 => rfl
  | b + 1 => by
    show sumTo g (a + b) + g (a + b) = sumTo g a + (sumTo (fun j => g (a + j)) b + g (a + b))
    rw [sumTo_add g a b]; omega

theorem peel (g : ℕ → ℕ) (K : ℕ) : ∀ n, sumTo g (K * n) = sumTo (fun a => sumTo (fun j => g (j + K * a)) K) n
  | 0 => rfl
  | n + 1 => by
    show sumTo g (K * (n + 1)) = sumTo (fun a => sumTo (fun j => g (j + K * a)) K) n + sumTo (fun j => g (j + K * n)) K
    rw [Nat.mul_succ, sumTo_add, peel g K n]
    congr 1
    exact sumTo_congr _ _ K (fun j _ => congrArg g (Nat.add_comm _ _))

/-- the window test read off the digit counts -/
theorem eJ_iff (k s0 d J w0 w1 w2 w3 : ℕ) (hk' : k ≤ 30)
    (hclt : ∀ v, clt k J v = ilt 0 v + (ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v)) :
    eJ 9 4 k s0 d J = 1 ↔ ∃ v, v < k ∧ (ilt s0 v + ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt d v ≤ 1 ∧ 3 ≤ ile s0 v + ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile d v) := by
  have hterm : ∀ v, hx 9 k s0 d v J &&& hy 4 k s0 d v J &&& 8 =
      if (ilt s0 v + ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt d v ≤ 1 ∧ 3 ≤ ile s0 v + ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile d v) then 8 else 0 := by
    intro v
    rw [and8 _ (hx_lt 9 k s0 d v J (by norm_num)) _ (hy_lt 4 k s0 d v J (by norm_num))]
    have h1 := hclt v
    have h2 := hclt (v + 1)
    simp only [ilt_succ] at h2
    have h3 : ile 0 v = 1 := by unfold ile; simp
    have hxe : hx 9 k s0 d v J = (9 + ilt 0 v) - (clt k J v + (ilt s0 v + ilt d v)) := rfl
    have hye : hy 4 k s0 d v J = clt k J (v + 1) + (ile s0 v + ile d v + 4) := rfl
    rw [hxe, hye, h1, h2, h3]
    refine if_congr ?_ rfl rfl
    omega
  have hle := hS_le 9 4 k s0 d J
  constructor
  · intro h
    by_contra hn
    have hz : hS 9 4 k s0 d J = 0 :=
      (sumTo_congr (fun v => hx 9 k s0 d v J &&& hy 4 k s0 d v J &&& 8) (fun _ => 0) k
        (fun v hv => (hterm v).trans (if_neg (fun hp => hn ⟨v, hv, hp⟩)))).trans (sumTo_zero k)
    unfold eJ at h
    rw [hz] at h
    omega
  · rintro ⟨v, hv, hp⟩
    have h8 : hx 9 k s0 d v J &&& hy 4 k s0 d v J &&& 8 ≤ hS 9 4 k s0 d J :=
      sumTo_ge (fun v => hx 9 k s0 d v J &&& hy 4 k s0 d v J &&& 8) v k hv
    rw [hterm v, if_pos hp] at h8
    unfold eJ
    omega

theorem dig_lo (k i p q : ℕ) (h : p < q) : i % k ^ q / k ^ p % k = i / k ^ p % k := by
  obtain ⟨r, rfl⟩ : ∃ r, q = p + (r + 1) := ⟨q - p - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ, Nat.mod_mul_left_mod]

theorem dig_hi (k i q r : ℕ) : i / (k ^ q * k) / k ^ r = i / k ^ (q + 1 + r) := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ, ← pow_add]

/-- the digits after the digit of weight `k ^ q` is replaced by `d` -/
theorem dig_repl (k q i d p : ℕ) (hk : 0 < k) (hd : d < k) :
    (i - i / k ^ q % k * k ^ q + d * k ^ q) / k ^ p % k = if p = q then d else i / k ^ p % k := by
  obtain ⟨h1, h2, h3⟩ := digit_set k (k ^ q) i d hk (pow_pos hk q) hd
  rcases Nat.lt_trichotomy p q with h | h | h
  · rw [if_neg (by omega), ← dig_lo k _ p q h, h2, dig_lo k i p q h]
  · rw [if_pos h, h]; exact h1
  · obtain ⟨r, rfl⟩ : ∃ r, p = q + 1 + r := ⟨p - q - 1, by omega⟩
    rw [if_neg (by omega), ← dig_hi k _ q r, ← dig_hi k i q r, h3]

theorem dig_zero (k q i p : ℕ) (hk : 0 < k) :
    (i - i / k ^ q % k * k ^ q) / k ^ p % k = if p = q then 0 else i / k ^ p % k := by
  have h := dig_repl k q i 0 p hk hk
  rw [Nat.zero_mul, Nat.add_zero] at h
  exact h

theorem dig_add (k j a p n : ℕ) (hk : 0 < k) (h : p < n) : (j + k ^ n * a) / k ^ p % k = j / k ^ p % k := by
  obtain ⟨r, rfl⟩ : ∃ r, n = p + (r + 1) := ⟨n - p - 1, by omega⟩
  have e : k ^ (p + (r + 1)) * a = k ^ p * (k * (k ^ r * a)) := by ring
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hk p), Nat.add_mul_mod_self_left]

theorem dig_top (k j a n : ℕ) (hk : 0 < k) (hj : j < k ^ n) (ha : a < k) : (j + k ^ n * a) / k ^ n % k = a := by
  rw [Nat.add_mul_div_left _ _ (pow_pos hk n), Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt ha]

theorem add_dig_lt (k q J d : ℕ) (hk : 0 < k) (hq : q ≤ 4) (hJ : J < k ^ 5) (h0 : J / k ^ q % k = 0) (hd : d < k) :
    J + d * k ^ q < k ^ 5 := by
  have hK : 0 < k ^ q := pow_pos hk q
  have e : k ^ 5 = k ^ q * k * k ^ (4 - q) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hm : J % (k ^ q * k) = J % k ^ q + k ^ q * (J / k ^ q % k) := Nat.mod_mul
  rw [h0, Nat.mul_zero, Nat.add_zero] at hm
  have hr : J % k ^ q < k ^ q := Nat.mod_lt _ hK
  have hu : J / (k ^ q * k) < k ^ (4 - q) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hK hk)]
    rw [e] at hJ
    exact lt_of_lt_of_eq hJ (Nat.mul_comm _ _)
  have hJ' := Nat.div_add_mod J (k ^ q * k)
  rw [hm] at hJ'
  have hd' : (d + 1) * k ^ q ≤ k * k ^ q := Nat.mul_le_mul_right _ hd
  have hu' : k ^ q * k * (J / (k ^ q * k) + 1) ≤ k ^ q * k * k ^ (4 - q) := Nat.mul_le_mul_left _ hu
  rw [e]
  nlinarith [hd', hu', hJ', hr]

/-- where the mask of level digit `q` is set -/
def mu (k q s0 d J : ℕ) : Bool := decide (J < k ^ 5 ∧ J / k ^ q % k = 0 ∧ eJ 9 4 k s0 d J = 0)

theorem MASK_mu (B k q s0 d : ℕ) (hB : 10 ≤ B) (hk : 0 < k) (hk' : k ≤ 30) (hq : q ≤ 4) :
    MASKn B 9 4 k q s0 d = pack B (fun J => cond (mu k q s0 d J) (2 ^ B - 1) 0) (k ^ 5) := by
  rw [MASKn_eq B 9 4 k q s0 d hB hk hk' (by norm_num) (by norm_num) hq]
  refine pack_congr B _ _ _ (fun J hJ => ?_)
  show (2 ^ B - 1) * ((1 - eJ 9 4 k s0 d J) * (if J / k ^ q % k < 1 then 1 else 0)) = cond (mu k q s0 d J) (2 ^ B - 1) 0
  have he : eJ 9 4 k s0 d J < 2 := by
    have := hS_le 9 4 k s0 d J
    unfold eJ; omega
  unfold mu
  by_cases h0 : J / k ^ q % k = 0
  · by_cases h1 : eJ 9 4 k s0 d J = 0
    · rw [decide_eq_true (show J < k ^ 5 ∧ J / k ^ q % k = 0 ∧ eJ 9 4 k s0 d J = 0 from ⟨hJ, h0, h1⟩), h1,
        if_pos (show J / k ^ q % k < 1 by omega)]
      simp
    · have h2 : eJ 9 4 k s0 d J = 1 := by omega
      rw [decide_eq_false (show ¬(J < k ^ 5 ∧ J / k ^ q % k = 0 ∧ eJ 9 4 k s0 d J = 0) from fun h => h1 h.2.2), h2]
      simp
  · rw [decide_eq_false (show ¬(J < k ^ 5 ∧ J / k ^ q % k = 0 ∧ eJ 9 4 k s0 d J = 0) from fun h => h0 h.2.1),
      if_neg (show ¬(J / k ^ q % k < 1) by omega)]
    simp

theorem level (B k q : ℕ) (hB : 10 ≤ B) (hk : 0 < k) (hk' : k ≤ 30) (hq : q ≤ 4) (F F' : ℕ → ℕ) (T : ℕ)
    (hT : T = pack B F (k ^ 5)) (hF : ∀ i, i < k ^ 5 → F i < 2 ^ B)
    (hstep : ∀ i, i < k ^ 5 → F' i = sumTo (fun d => cond (mu k q (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q))
        (F (i - i / k ^ q % k * k ^ q + d * k ^ q)) 0) k) :
    step B k (k ^ q) (MASKn B 9 4 k q) T = pack B F' (k ^ 5) := by
  have hM : MASKn B 9 4 k q = fun s0 d => pack B (fun J => cond (mu k q s0 d J) (2 ^ B - 1) 0) (k ^ 5) := by
    funext s0 d
    exact MASK_mu B k q s0 d hB hk hk' hq
  have hKN : k * k ^ q ≤ k ^ 5 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hk (by omega)
  rw [hM, hT]
  refine (step_spec B k (k ^ q) (k ^ 5) hk (pow_pos hk q) hKN (mu k q) F hF
    (fun s0 d J h => by
      unfold mu at h
      have h' := of_decide_eq_true h
      exact ⟨h'.2.1, h'.1⟩)
    (fun J d hJ h0 hd => add_dig_lt k q J d hk hq hJ h0 hd)).trans ?_
  exact pack_congr B _ _ _ (fun i hi => (hstep i hi).symm)

theorem levelG (B k : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (bad : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hB : 10 ≤ B) (hk : 0 < k) (hk' : k ≤ 30)
    (hrec : ∀ m s0 s1 s2 s3 s4, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → G (m + 1) s0 s1 s2 s3 s4 =
      sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (G m s1 s2 s3 s4 d)) k)
    (hbad : ∀ s0 s1 s2 s3 s4 d, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → d < k →
      (bad s0 s1 s2 s3 s4 d = false ↔ ¬∃ v, v < k ∧ (ilt s0 v + ilt s1 v + ilt s2 v + ilt s3 v + ilt s4 v + ilt d v ≤ 1 ∧ 3 ≤ ile s0 v + ile s1 v + ile s2 v + ile s3 v + ile s4 v + ile d v)))
    (m q p0 p1 p2 p3 : ℕ) (hq : q ≤ 4) (hp0 : p0 ≠ q) (hp1 : p1 ≠ q) (hp2 : p2 ≠ q) (hp3 : p3 ≠ q)
    (hperm : ∀ f : ℕ → ℕ, f 0 + f 1 + f 2 + f 3 + f 4 = f q + (f p0 + f p1 + f p2 + f p3))
    (hGm : ∀ s0 s1 s2 s3 s4, G m s0 s1 s2 s3 s4 < 2 ^ B) (T : ℕ)
    (hT : T = pack B (fun i => G m (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k) (i / k ^ q % k)) (k ^ 5)) :
    step B k (k ^ q) (MASKn B 9 4 k q) T =
      pack B (fun i => G (m + 1) (i / k ^ q % k) (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k)) (k ^ 5) := by
  refine level B k q hB hk hk' hq _ _ T hT (fun i _ => hGm _ _ _ _ _) (fun i hi => ?_)
  have hm : ∀ p, i / k ^ p % k < k := fun p => Nat.mod_lt _ hk
  show G (m + 1) (i / k ^ q % k) (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k) = _
  rw [hrec m _ _ _ _ _ (hm q) (hm p0) (hm p1) (hm p2) (hm p3)]
  refine sumTo_congr _ _ k (fun d hd => ?_)
  show cond (bad (i / k ^ q % k) (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k) d) 0 (G m (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k) d) =
    cond (mu k q (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q))
      (G m (((i - i / k ^ q % k * k ^ q) + d * k ^ q) / k ^ p0 % k) (((i - i / k ^ q % k * k ^ q) + d * k ^ q) / k ^ p1 % k) (((i - i / k ^ q % k * k ^ q) + d * k ^ q) / k ^ p2 % k) (((i - i / k ^ q % k * k ^ q) + d * k ^ q) / k ^ p3 % k) (((i - i / k ^ q % k * k ^ q) + d * k ^ q) / k ^ q % k)) 0
  rw [dig_repl k q i d p0 hk hd, if_neg hp0, dig_repl k q i d p1 hk hd, if_neg hp1, dig_repl k q i d p2 hk hd, if_neg hp2, dig_repl k q i d p3 hk hd, if_neg hp3, dig_repl k q i d q hk hd, if_pos rfl]
  have hJ : (i - i / k ^ q % k * k ^ q) < k ^ 5 := lt_of_le_of_lt (Nat.sub_le _ _) hi
  have hJ0 : (i - i / k ^ q % k * k ^ q) / k ^ q % k = 0 := by rw [dig_zero k q i q hk, if_pos rfl]
  have hclt : ∀ v, clt k (i - i / k ^ q % k * k ^ q) v = ilt 0 v + (ilt (i / k ^ p0 % k) v + ilt (i / k ^ p1 % k) v + ilt (i / k ^ p2 % k) v + ilt (i / k ^ p3 % k) v) := by
    intro v
    have h := hperm (fun p => if (i - i / k ^ q % k * k ^ q) / k ^ p % k < v then 1 else 0)
    have h' : clt k (i - i / k ^ q % k * k ^ q) v = _ := h
    rw [h', dig_zero k q i q hk, if_pos rfl, dig_zero k q i p0 hk, if_neg hp0, dig_zero k q i p1 hk, if_neg hp1, dig_zero k q i p2 hk, if_neg hp2, dig_zero k q i p3 hk, if_neg hp3]
    rfl
  have he := eJ_iff k (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q) (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k) hk' hclt
  have hb := hbad (i / k ^ q % k) (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k) d (hm q) (hm p0) (hm p1) (hm p2) (hm p3) hd
  have hlt : eJ 9 4 k (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q) < 2 := by
    have := hS_le 9 4 k (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q)
    unfold eJ; omega
  unfold mu
  cases hbv : bad (i / k ^ q % k) (i / k ^ p0 % k) (i / k ^ p1 % k) (i / k ^ p2 % k) (i / k ^ p3 % k) d
  · rw [decide_eq_true (show (i - i / k ^ q % k * k ^ q) < k ^ 5 ∧ (i - i / k ^ q % k * k ^ q) / k ^ q % k = 0 ∧ eJ 9 4 k (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q) = 0 from
      ⟨hJ, hJ0, by have h3 : ¬(eJ 9 4 k (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q) = 1) := fun h1 => hb.mp hbv (he.mp h1); omega⟩)]
    rfl
  · rw [decide_eq_false (show ¬((i - i / k ^ q % k * k ^ q) < k ^ 5 ∧ (i - i / k ^ q % k * k ^ q) / k ^ q % k = 0 ∧ eJ 9 4 k (i / k ^ q % k) d (i - i / k ^ q % k * k ^ q) = 0) from
      fun h => by
        have h2 := hb.mpr (fun hex => by have h3 := he.mpr hex; have h4 := h.2.2; omega)
        rw [hbv] at h2
        exact Bool.noConfusion h2)]
    rfl

theorem nest1 (k : ℕ) (f : ℕ → ℕ) : sumTo (fun i => f (i / k ^ 0 % k)) (k ^ 1) = sumTo f k := by
  rw [pow_one]
  exact sumTo_congr _ _ k (fun i hi => by
    show f (i / k ^ 0 % k) = f i
    rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hi])

theorem nest2 (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℕ) :
    sumTo (fun i => f (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 2) = sumTo (fun a0 => sumTo (fun a1 => f a0 a1) k) k := by
  rw [show k ^ 2 = k ^ 1 * k from pow_succ k 1, peel]
  refine sumTo_congr _ _ k (fun a ha => ?_)
  refine Eq.trans (sumTo_congr _ (fun j => f a (j / k ^ 0 % k)) (k ^ 1) (fun j hj => ?_)) (nest1 k (f a))
  show f ((j + k ^ 1 * a) / k ^ 1 % k) ((j + k ^ 1 * a) / k ^ 0 % k) = f a (j / k ^ 0 % k)
  rw [dig_top k j a 1 hk hj ha, dig_add k j a 0 1 hk (by omega)]

theorem nest3 (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℕ → ℕ) :
    sumTo (fun i => f (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 3) = sumTo (fun a0 => sumTo (fun a1 => sumTo (fun a2 => f a0 a1 a2) k) k) k := by
  rw [show k ^ 3 = k ^ 2 * k from pow_succ k 2, peel]
  refine sumTo_congr _ _ k (fun a ha => ?_)
  refine Eq.trans (sumTo_congr _ (fun j => f a (j / k ^ 1 % k) (j / k ^ 0 % k)) (k ^ 2) (fun j hj => ?_)) (nest2 k hk (f a))
  show f ((j + k ^ 2 * a) / k ^ 2 % k) ((j + k ^ 2 * a) / k ^ 1 % k) ((j + k ^ 2 * a) / k ^ 0 % k) = f a (j / k ^ 1 % k) (j / k ^ 0 % k)
  rw [dig_top k j a 2 hk hj ha, dig_add k j a 1 2 hk (by omega), dig_add k j a 0 2 hk (by omega)]

theorem nest4 (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    sumTo (fun i => f (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 4) = sumTo (fun a0 => sumTo (fun a1 => sumTo (fun a2 => sumTo (fun a3 => f a0 a1 a2 a3) k) k) k) k := by
  rw [show k ^ 4 = k ^ 3 * k from pow_succ k 3, peel]
  refine sumTo_congr _ _ k (fun a ha => ?_)
  refine Eq.trans (sumTo_congr _ (fun j => f a (j / k ^ 2 % k) (j / k ^ 1 % k) (j / k ^ 0 % k)) (k ^ 3) (fun j hj => ?_)) (nest3 k hk (f a))
  show f ((j + k ^ 3 * a) / k ^ 3 % k) ((j + k ^ 3 * a) / k ^ 2 % k) ((j + k ^ 3 * a) / k ^ 1 % k) ((j + k ^ 3 * a) / k ^ 0 % k) = f a (j / k ^ 2 % k) (j / k ^ 1 % k) (j / k ^ 0 % k)
  rw [dig_top k j a 3 hk hj ha, dig_add k j a 2 3 hk (by omega), dig_add k j a 1 3 hk (by omega), dig_add k j a 0 3 hk (by omega)]

theorem nest5 (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    sumTo (fun i => f (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 5) = sumTo (fun a0 => sumTo (fun a1 => sumTo (fun a2 => sumTo (fun a3 => sumTo (fun a4 => f a0 a1 a2 a3 a4) k) k) k) k) k := by
  rw [show k ^ 5 = k ^ 4 * k from pow_succ k 4, peel]
  refine sumTo_congr _ _ k (fun a ha => ?_)
  refine Eq.trans (sumTo_congr _ (fun j => f a (j / k ^ 3 % k) (j / k ^ 2 % k) (j / k ^ 1 % k) (j / k ^ 0 % k)) (k ^ 4) (fun j hj => ?_)) (nest4 k hk (f a))
  show f ((j + k ^ 4 * a) / k ^ 4 % k) ((j + k ^ 4 * a) / k ^ 3 % k) ((j + k ^ 4 * a) / k ^ 2 % k) ((j + k ^ 4 * a) / k ^ 1 % k) ((j + k ^ 4 * a) / k ^ 0 % k) = f a (j / k ^ 3 % k) (j / k ^ 2 % k) (j / k ^ 1 % k) (j / k ^ 0 % k)
  rw [dig_top k j a 4 hk hj ha, dig_add k j a 3 4 hk (by omega), dig_add k j a 2 4 hk (by omega), dig_add k j a 1 4 hk (by omega), dig_add k j a 0 4 hk (by omega)]

def T0 (k : ℕ) : ℕ := ONES 40 k
def T1 (k : ℕ) : ℕ := step 40 k (k ^ 0) (MASKn 40 9 4 k 0) (T0 k)
def T2 (k : ℕ) : ℕ := step 40 k (k ^ 1) (MASKn 40 9 4 k 1) (T1 k)
def T3 (k : ℕ) : ℕ := step 40 k (k ^ 2) (MASKn 40 9 4 k 2) (T2 k)
def T4 (k : ℕ) : ℕ := step 40 k (k ^ 3) (MASKn 40 9 4 k 3) (T3 k)
def T5 (k : ℕ) : ℕ := step 40 k (k ^ 4) (MASKn 40 9 4 k 4) (T4 k)
def totB (k : ℕ) : ℕ := T5 k % (2 ^ 40 - 1)

theorem tables (k : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (bad : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : 0 < k) (hk' : k ≤ 10)
    (hG0 : ∀ s0 s1 s2 s3 s4, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → G 0 s0 s1 s2 s3 s4 = 1)
    (hrec : ∀ m s0 s1 s2 s3 s4, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → G (m + 1) s0 s1 s2 s3 s4 =
      sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (G m s1 s2 s3 s4 d)) k)
    (hbad : ∀ s0 s1 s2 s3 s4 d, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → d < k →
      (bad s0 s1 s2 s3 s4 d = false ↔ ¬∃ v, v < k ∧ (ilt s0 v + ilt s1 v + ilt s2 v + ilt s3 v + ilt s4 v + ilt d v ≤ 1 ∧ 3 ≤ ile s0 v + ile s1 v + ile s2 v + ile s3 v + ile s4 v + ile d v)))
    (hbound : ∀ m s0 s1 s2 s3 s4, G m s0 s1 s2 s3 s4 ≤ k ^ m) :
    T5 k = pack 40 (fun i => G 5 (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 5) := by
  have hm : ∀ i p, i / k ^ p % k < k := fun i p => Nat.mod_lt _ hk
  have h0 : T0 k = pack 40 (fun i => G 0 (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 5) := by
    unfold T0
    rw [← Nat.one_mul (ONES 40 k), ONES_mul 40 k 1 (by norm_num)]
    exact pack_congr 40 _ _ _ (fun i _ => (hG0 _ _ _ _ _ (hm i 4) (hm i 3) (hm i 2) (hm i 1) (hm i 0)).symm)
  have h1 : T1 k = pack 40 (fun i => G 1 (i / k ^ 0 % k) (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k)) (k ^ 5) :=
    levelG 40 k G bad (by norm_num) hk (by omega) hrec hbad 0 0 4 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun f => by omega)
      (fun s0 s1 s2 s3 s4 => lt_of_le_of_lt ((hbound 0 s0 s1 s2 s3 s4).trans (Nat.pow_le_pow_left hk' 0)) (by norm_num)) (T0 k) h0
  have h2 : T2 k = pack 40 (fun i => G 2 (i / k ^ 1 % k) (i / k ^ 0 % k) (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k)) (k ^ 5) :=
    levelG 40 k G bad (by norm_num) hk (by omega) hrec hbad 1 1 0 4 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun f => by omega)
      (fun s0 s1 s2 s3 s4 => lt_of_le_of_lt ((hbound 1 s0 s1 s2 s3 s4).trans (Nat.pow_le_pow_left hk' 1)) (by norm_num)) (T1 k) h1
  have h3 : T3 k = pack 40 (fun i => G 3 (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k) (i / k ^ 4 % k) (i / k ^ 3 % k)) (k ^ 5) :=
    levelG 40 k G bad (by norm_num) hk (by omega) hrec hbad 2 2 1 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun f => by omega)
      (fun s0 s1 s2 s3 s4 => lt_of_le_of_lt ((hbound 2 s0 s1 s2 s3 s4).trans (Nat.pow_le_pow_left hk' 2)) (by norm_num)) (T2 k) h2
  have h4 : T4 k = pack 40 (fun i => G 4 (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k) (i / k ^ 4 % k)) (k ^ 5) :=
    levelG 40 k G bad (by norm_num) hk (by omega) hrec hbad 3 3 2 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun f => by omega)
      (fun s0 s1 s2 s3 s4 => lt_of_le_of_lt ((hbound 3 s0 s1 s2 s3 s4).trans (Nat.pow_le_pow_left hk' 3)) (by norm_num)) (T3 k) h3
  have h5 : T5 k = pack 40 (fun i => G 5 (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 5) :=
    levelG 40 k G bad (by norm_num) hk (by omega) hrec hbad 4 4 3 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun f => by omega)
      (fun s0 s1 s2 s3 s4 => lt_of_le_of_lt ((hbound 4 s0 s1 s2 s3 s4).trans (Nat.pow_le_pow_left hk' 4)) (by norm_num)) (T4 k) h4
  exact h5

theorem bulk_total (k : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (bad : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : 0 < k) (hk' : k ≤ 10)
    (hG0 : ∀ s0 s1 s2 s3 s4, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → G 0 s0 s1 s2 s3 s4 = 1)
    (hrec : ∀ m s0 s1 s2 s3 s4, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → G (m + 1) s0 s1 s2 s3 s4 =
      sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (G m s1 s2 s3 s4 d)) k)
    (hbad : ∀ s0 s1 s2 s3 s4 d, s0 < k → s1 < k → s2 < k → s3 < k → s4 < k → d < k →
      (bad s0 s1 s2 s3 s4 d = false ↔ ¬∃ v, v < k ∧ (ilt s0 v + ilt s1 v + ilt s2 v + ilt s3 v + ilt s4 v + ilt d v ≤ 1 ∧ 3 ≤ ile s0 v + ile s1 v + ile s2 v + ile s3 v + ile s4 v + ile d v)))
    (hbound : ∀ m s0 s1 s2 s3 s4, G m s0 s1 s2 s3 s4 ≤ k ^ m)
    (htot : sumTo (fun a0 => sumTo (fun a1 => sumTo (fun a2 => sumTo (fun a3 => sumTo (fun a4 => G 5 a0 a1 a2 a3 a4) k) k) k) k) k < 2 ^ 40 - 1) :
    totB k = sumTo (fun a0 => sumTo (fun a1 => sumTo (fun a2 => sumTo (fun a3 => sumTo (fun a4 => G 5 a0 a1 a2 a3 a4) k) k) k) k) k := by
  have e1 := tables k G bad hk hk' hG0 hrec hbad hbound
  have e2 : ∑ i ∈ range (k ^ 5), G 5 (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k) = sumTo (fun a0 => sumTo (fun a1 => sumTo (fun a2 => sumTo (fun a3 => sumTo (fun a4 => G 5 a0 a1 a2 a3 a4) k) k) k) k) k :=
    (sumTo_eq (fun i => G 5 (i / k ^ 4 % k) (i / k ^ 3 % k) (i / k ^ 2 % k) (i / k ^ 1 % k) (i / k ^ 0 % k)) (k ^ 5)).symm.trans (nest5 k hk (G 5))
  unfold totB
  rw [e1, pack_sum 40 _ (k ^ 5) (by rw [e2]; exact htot)]
  exact e2

end Bulk



namespace A249965
open Finset
open Bulk (sumTo sumTo_congr sumTo_zero)
/-- number of surjective arrays onto `Fin k` with the property `Q` -/
def cnt (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) : ℕ :=
  (univ.filter fun y : Fin m → Fin k => Function.Surjective y ∧ Q (fun i => (y i).val)).card

theorem fib (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y))
    (S : Finset (Fin N)) :
    cnt m Q S.card =
    ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
      fun x => univ.image x = S).card := by
  have hlt : ∀ a b : Fin S.card,
      ((S.orderEmbOfFin rfl a : Fin N).val < (S.orderEmbOfFin rfl b : Fin N).val) ↔
        a.val < b.val := by
    intro a b
    show (S.orderEmbOfFin rfl a) < (S.orderEmbOfFin rfl b) ↔ a < b
    exact OrderEmbedding.lt_iff_lt _
  unfold cnt
  refine Finset.card_bij (fun y _ i => S.orderEmbOfFin rfl (y i)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨-, hsurj, hq⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hQ (fun i => ((S.orderEmbOfFin rfl (y i) : Fin N)).val) (fun i => (y i).val)
        (fun i j => hlt (y i) (y j))).2 hq
    · ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (y i)
      · intro hs
        have h2 : s ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := h2
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  · intro y1 _ y2 _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    obtain ⟨hx1, himg⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hx1
    have hmem : ∀ i, ∃ j, S.orderEmbOfFin rfl j = x i := by
      intro i
      have h1 : x i ∈ S := by
        rw [← himg]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have h2 : x i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact h2
    choose y hy using hmem
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, funext hy⟩
    · intro j
      have h1 : S.orderEmbOfFin rfl j ∈ univ.image x := by
        rw [himg]; exact Finset.orderEmbOfFin_mem S rfl j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      exact ⟨i, (S.orderEmbOfFin rfl).injective ((hy i).trans hi)⟩
    · refine (hQ (fun i => (x i).val) (fun i => (y i).val) (fun i j => ?_)).1 hq
      have h3 := hlt (y i) (y j)
      rw [hy i, hy j] at h3
      exact h3

/-- an order-pattern property is counted by a sum of binomials -/
theorem pattern_count (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y)) :
    (univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).card =
      ∑ k ∈ range (N + 1), N.choose k * cnt m Q k := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m → Fin N => univ.image x)
    (s := univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val))
    (t := (univ : Finset (Fin N)).powerset)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.subset_univ _)))
  rw [h1]
  have h2 : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
        fun x => univ.image x = S).card = cnt m Q S.card :=
    fun S _ => (fib m N Q hQ S).symm
  rw [Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_zero (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) (hk : m < k) :
    cnt m Q k = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y - ⟨hs, -⟩
  have h := Fintype.card_le_of_surjective y hs
  simp only [Fintype.card_fin] at h
  omega


/-- the pattern condition -/
def Q (x : Fin 10 → ℕ) : Prop := Mine.S_oeis_a249965.Q x

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

open Mine.S_oeis_a249965 (ile ilt PP6 GP)

theorem hQ (x y : Fin 10 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  unfold Q Mine.S_oeis_a249965.Q GP PP6 ile ilt
  simp only [← not_lt, h]

theorem char (n : ℕ) (x : Fin 10 → Fin (n + 1)) :
    (Mine.S_oeis_a249965.Q (fun i => (x i).val)) ↔
      Q (fun i => (x i).val) := Iff.rfl

theorem ieq (x v : ℕ) (h : ¬v = x) : ile x v = ilt x v := by
  unfold ile ilt
  split_ifs <;> omega

theorem cand6 (w0 w1 w2 w3 w4 w5 v : ℕ) (h : PP6 w0 w1 w2 w3 w4 w5 v) :
    v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 ∨ v = w5 := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hn
  have e0 := ieq w0 v h0
  have e1 := ieq w1 v h1
  have e2 := ieq w2 v h2
  have e3 := ieq w3 v h3
  have e4 := ieq w4 v h4
  have e5 := ieq w5 v h5
  unfold PP6 at h
  omega

theorem GP_iff (w0 w1 w2 w3 w4 w5 : ℕ) : GP w0 w1 w2 w3 w4 w5 ↔ ∀ v, ¬PP6 w0 w1 w2 w3 w4 w5 v := by
  constructor
  · intro hG v hv
    unfold GP at hG
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hG
    rcases cand6 w0 w1 w2 w3 w4 w5 v hv with e | e | e | e | e | e
    · rw [e] at hv; exact h0 hv
    · rw [e] at hv; exact h1 hv
    · rw [e] at hv; exact h2 hv
    · rw [e] at hv; exact h3 hv
    · rw [e] at hv; exact h4 hv
    · rw [e] at hv; exact h5 hv
  · intro h
    unfold GP
    exact ⟨h _, h _, h _, h _, h _, h _⟩

/-- the same counts with boolean tests, for the kernel -/
def bl (x v : ℕ) : ℕ := cond (Nat.blt x v) 1 0
def be (x v : ℕ) : ℕ := cond (Nat.ble x v) 1 0

theorem bl_eq (x v : ℕ) : bl x v = ilt x v := by
  unfold bl ilt
  by_cases h : x < v
  · have e : Nat.blt x v = true := by rw [Nat.blt_eq]; exact h
    rw [if_pos h, e]
    rfl
  · have e : Nat.blt x v = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h, e]
    rfl

theorem be_eq (x v : ℕ) : be x v = ile x v := by
  unfold be ile
  by_cases h : x ≤ v
  · have e : Nat.ble x v = true := by rw [Nat.ble_eq]; exact h
    rw [if_pos h, e]
    rfl
  · have e : Nat.ble x v = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [if_neg h, e]
    rfl

def pb (a b c d e f v : ℕ) : Bool :=
  Nat.ble (bl a v + bl b v + bl c v + bl d v + bl e v + bl f v) 1 &&
    Nat.ble 3 (be a v + be b v + be c v + be d v + be e v + be f v)

theorem pb_iff (a b c d e f v : ℕ) : pb a b c d e f v = true ↔ PP6 a b c d e f v := by
  unfold pb PP6
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  simp only [bl_eq, be_eq]

/-- the window is a hit (boolean) -/
def hitb (a b c d e f : ℕ) : Bool :=
  pb a b c d e f a || pb a b c d e f b || pb a b c d e f c || pb a b c d e f d || pb a b c d e f e || pb a b c d e f f

theorem hitb_iff (a b c d e f : ℕ) : hitb a b c d e f = true ↔ ¬GP a b c d e f := by
  unfold hitb GP
  simp only [Bool.or_eq_true, pb_iff]
  tauto

/-- the window is forbidden (boolean) -/
def bad (a b c d e f : ℕ) : Bool := hitb a b c d e f

theorem bad_iff (a b c d e f : ℕ) : bad a b c d e f = false ↔ GP a b c d e f := by
  unfold bad
  rw [← Bool.not_eq_true, hitb_iff, not_not]

theorem sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ a ∈ range k, f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- number of lists of `m` values below `k` passing the test `B`, by direct recursion -/
def cntL : (m : ℕ) → (k : ℕ) → (B : List ℕ → Bool) → ℕ
  | 0, _, B => cond (B []) 1 0
  | m + 1, k, B => sumTo (fun a => cntL m k (fun l => B (a :: l))) k

theorem linkL : ∀ (m k : ℕ) (B : List ℕ → Bool),
    (univ.filter fun x : Fin m → Fin k => B (List.ofFn fun i => (x i).val) = true).card =
      cntL m k B
  | 0, k, B => by
    cases h : B [] <;> simp [cntL, h]
  | m + 1, k, B => by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Fin k => x 0)
      (t := univ) (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    have hf : ∀ b : Fin k,
        (filter (fun x => x 0 = b)
          (univ.filter fun x : Fin (m + 1) → Fin k =>
            B (List.ofFn fun i => (x i).val) = true)).card =
        cntL m k (fun l => B (b.val :: l)) := by
      intro b
      rw [← linkL m k (fun l => B (b.val :: l))]
      refine Finset.card_bij (fun x _ => fun i => x i.succ) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx0⟩ := Finset.mem_filter.1 hx
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 hx1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [List.ofFn_succ, hx0] at hp
        exact hp
      · intro x1 h1 x2 h2 h
        have a1 := (Finset.mem_filter.1 h1).2
        have a2 := (Finset.mem_filter.1 h2).2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact a1.trans a2.symm
        · exact congrFun h j
      · intro t ht
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 ht
        refine ⟨Fin.cons b t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [List.ofFn_succ]
          simpa using hp
        · simp
        · funext i
          simp
    rw [Finset.sum_congr rfl (fun b _ => hf b)]
    show _ = sumTo _ k
    rw [sumTo_eq,
      ← Fin.sum_univ_eq_sum_range (fun a => cntL m k (fun l => B (a :: l))) k]

/-- which lists of values are still allowed after the 5 elements before them -/
def R : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, _, _, [] => true
  | s0, s1, s2, s3, s4, d :: t => !(bad s0 s1 s2 s3 s4 d) && R s1 s2 s3 s4 d t

/-- the test on a whole list -/
def B0 : List ℕ → Bool
  | s0 :: s1 :: s2 :: s3 :: s4 :: t => R s0 s1 s2 s3 s4 t
  | _ => true

abbrev Bin (f : ℕ → ℕ) : Prop := ∀ N, cntL 10 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j

theorem cntL_false (m k : ℕ) : cntL m k (fun _ => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumTo (fun _ => cntL m k (fun _ => false)) k = 0
    rw [ih]
    exact sumTo_zero k

/-- a table of depth 5 built from a function -/
def mkT (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : List (List (List (List (List ℕ)))) :=
  (List.range k).map fun s0 => (List.range k).map fun s1 => (List.range k).map fun s2 => (List.range k).map fun s3 => (List.range k).map fun s4 => f s0 s1 s2 s3 s4

def look (T : List (List (List (List (List ℕ))))) (s0 s1 s2 s3 s4 : ℕ) : ℕ := (((((T.getD s0 []).getD s1 []).getD s2 []).getD s3 []).getD s4 0)

theorem look_mkT (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s0 s1 s2 s3 s4 : ℕ) (hs0 : s0 < k) (hs1 : s1 < k) (hs2 : s2 < k) (hs3 : s3 < k) (hs4 : s4 < k) :
    look (mkT k f) s0 s1 s2 s3 s4 = f s0 s1 s2 s3 s4 := by
  simp [look, mkT, List.getD_eq_getElem?_getD, hs0, hs1, hs2, hs3, hs4]

/-- the table of counts -/
def tab (k : ℕ) : ℕ → List (List (List (List (List ℕ))))
  | 0 => mkT k fun _ _ _ _ _ => 1
  | m + 1 => mkT k fun s0 s1 s2 s3 s4 => sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (look (tab k m) s1 s2 s3 s4 d)) k

theorem dp (k : ℕ) : ∀ (m s0 s1 s2 s3 s4 : ℕ), s0 < k → s1 < k → s2 < k → s3 < k → s4 < k →
    cntL m k (R s0 s1 s2 s3 s4) = look (tab k m) s0 s1 s2 s3 s4
  | 0, s0, s1, s2, s3, s4, hs0, hs1, hs2, hs3, hs4 => by
    rw [show tab k 0 = mkT k fun _ _ _ _ _ => 1 from rfl, look_mkT k _ s0 s1 s2 s3 s4 hs0 hs1 hs2 hs3 hs4]
    rfl
  | m + 1, s0, s1, s2, s3, s4, hs0, hs1, hs2, hs3, hs4 => by
    rw [show tab k (m + 1) = mkT k fun s0 s1 s2 s3 s4 =>
      sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (look (tab k m) s1 s2 s3 s4 d)) k from rfl,
      look_mkT k _ s0 s1 s2 s3 s4 hs0 hs1 hs2 hs3 hs4]
    show sumTo (fun d => cntL m k (fun t => R s0 s1 s2 s3 s4 (d :: t))) k = _
    refine sumTo_congr _ _ k (fun d hd => ?_)
    show cntL m k (fun t => !(bad s0 s1 s2 s3 s4 d) && R s1 s2 s3 s4 d t) = _
    cases bad s0 s1 s2 s3 s4 d
    · show cntL m k (fun t => R s1 s2 s3 s4 d t) = look (tab k m) s1 s2 s3 s4 d
      exact dp k m s1 s2 s3 s4 d hs1 hs2 hs3 hs4 hd
    · exact cntL_false m k

/-- the total read off the table -/
def tot (k m : ℕ) : ℕ :=
  sumTo (fun s0 => sumTo (fun s1 => sumTo (fun s2 => sumTo (fun s3 => sumTo (fun s4 => look (tab k m) s0 s1 s2 s3 s4) k) k) k) k) k

theorem cnt_total (m k : ℕ) : cntL (m + 5) k B0 = tot k m := by
  show sumTo (fun s0 => sumTo (fun s1 => sumTo (fun s2 => sumTo (fun s3 => sumTo (fun s4 => cntL m k (fun t => R s0 s1 s2 s3 s4 t)) k) k) k) k) k = _
  exact sumTo_congr _ _ k (fun s0 hs0 => sumTo_congr _ _ k (fun s1 hs1 => sumTo_congr _ _ k (fun s2 hs2 => sumTo_congr _ _ k (fun s3 hs3 => sumTo_congr _ _ k (fun s4 hs4 => dp k m s0 s1 s2 s3 s4 hs0 hs1 hs2 hs3 hs4)))))

theorem hQB (x : Fin 10 → ℕ) : Q x ↔ B0 (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9] := by
    rfl
  rw [e]
  simp only [B0, R, Bool.and_eq_true, Bool.not_eq_true', bad_iff, and_true]
  exact Iff.rfl

theorem linkQ (k : ℕ) :
    (univ.filter fun x : Fin 10 → Fin k => Q (fun i => (x i).val)).card = cntL 10 k B0 := by
  rw [← linkL]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB _)

theorem cnt_totalQ (k : ℕ) :
    cntL 10 k B0 = tot k 5 :=
  cnt_total 5 k

theorem cntL_le : ∀ (m k : ℕ) (B : List ℕ → Bool), cntL m k B ≤ k ^ m
  | 0, k, B => by
    rw [pow_zero]
    show cond (B []) 1 0 ≤ 1
    cases B [] <;> decide
  | m + 1, k, B => by
    show sumTo (fun a => cntL m k (fun l => B (a :: l))) k ≤ k ^ (m + 1)
    rw [pow_succ]
    exact Bulk.sumTo_le _ (k ^ m) k (fun a _ => cntL_le m k _)

theorem hbadB (k s0 s1 s2 s3 s4 d : ℕ) (h0 : s0 < k) (h1 : s1 < k) (h2 : s2 < k) (h3 : s3 < k) (h4 : s4 < k) (hd : d < k) :
    bad s0 s1 s2 s3 s4 d = false ↔ ¬∃ v, v < k ∧ (Bulk.ilt s0 v + Bulk.ilt s1 v + Bulk.ilt s2 v + Bulk.ilt s3 v + Bulk.ilt s4 v + Bulk.ilt d v ≤ 1 ∧ 3 ≤ Bulk.ile s0 v + Bulk.ile s1 v + Bulk.ile s2 v + Bulk.ile s3 v + Bulk.ile s4 v + Bulk.ile d v) := by
  rw [bad_iff, GP_iff]
  constructor
  · rintro h ⟨v, _, hv⟩
    exact h v hv
  · intro h v hv
    exact h ⟨v, by rcases cand6 _ _ _ _ _ _ v hv with e | e | e | e | e | e <;> omega, hv⟩

/-- the count read off the bulk tables -/
theorem bulkQ (k : ℕ) (hk : 0 < k) (hk' : k ≤ 10) : cntL 10 k B0 = Bulk.totB k := by
  have hb : cntL 10 k B0 ≤ k ^ 10 := cntL_le 10 k B0
  have h9 : k ^ 10 ≤ 10 ^ 10 := Nat.pow_le_pow_left hk' 10
  have e : cntL 10 k B0 = sumTo (fun a0 => sumTo (fun a1 => sumTo (fun a2 => sumTo (fun a3 => sumTo (fun a4 => cntL 5 k (R a0 a1 a2 a3 a4)) k) k) k) k) k := rfl
  have key := Bulk.bulk_total k (fun m s0 s1 s2 s3 s4 => cntL m k (R s0 s1 s2 s3 s4)) bad hk hk'
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun m s0 s1 s2 s3 s4 _ _ _ _ _ => by
      show sumTo (fun d => cntL m k (fun t => R s0 s1 s2 s3 s4 (d :: t))) k =
        sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (cntL m k (R s1 s2 s3 s4 d))) k
      refine sumTo_congr _ _ k (fun d _ => ?_)
      show cntL m k (fun t => !(bad s0 s1 s2 s3 s4 d) && R s1 s2 s3 s4 d t) =
        cond (bad s0 s1 s2 s3 s4 d) 0 (cntL m k (R s1 s2 s3 s4 d))
      cases bad s0 s1 s2 s3 s4 d
      · rfl
      · exact cntL_false m k)
    (fun s0 s1 s2 s3 s4 d h0 h1 h2 h3 h4 hd => hbadB k s0 s1 s2 s3 s4 d h0 h1 h2 h3 h4 hd)
    (fun m s0 s1 s2 s3 s4 => cntL_le m k _)
    (lt_of_eq_of_lt e.symm (by omega))
  exact e.trans key.symm

theorem A0 : tot 0 5 = 0 := by decide +kernel
theorem A1 : tot 1 5 = 0 := by
  rw [← cnt_totalQ 1, bulkQ 1 (by norm_num) (by norm_num)]
  decide +kernel
theorem A2 : tot 2 5 = 15 := by
  rw [← cnt_totalQ 2, bulkQ 2 (by norm_num) (by norm_num)]
  decide +kernel
theorem A3 : tot 3 5 = 2825 := by
  rw [← cnt_totalQ 3, bulkQ 3 (by norm_num) (by norm_num)]
  decide +kernel
theorem A4 : tot 4 5 = 100236 := by
  rw [← cnt_totalQ 4, bulkQ 4 (by norm_num) (by norm_num)]
  decide +kernel
theorem A5 : tot 5 5 = 1447334 := by
  rw [← cnt_totalQ 5, bulkQ 5 (by norm_num) (by norm_num)]
  decide +kernel
theorem A6 : tot 6 5 = 12123567 := by
  rw [← cnt_totalQ 6, bulkQ 6 (by norm_num) (by norm_num)]
  decide +kernel
theorem A7 : tot 7 5 = 70617807 := by
  rw [← cnt_totalQ 7, bulkQ 7 (by norm_num) (by norm_num)]
  decide +kernel
theorem A8 : tot 8 5 = 317518832 := by
  rw [← cnt_totalQ 8, bulkQ 8 (by norm_num) (by norm_num)]
  decide +kernel
theorem A9 : tot 9 5 = 1176570012 := by
  rw [← cnt_totalQ 9, bulkQ 9 (by norm_num) (by norm_num)]
  decide +kernel
theorem A10 : tot 10 5 = 3753186183 := by
  rw [← cnt_totalQ 10, bulkQ 10 (by norm_num) (by norm_num)]
  decide +kernel

theorem cg0 (f : ℕ → ℕ) (hf : Bin f) : f 0 = 0 := by
  have h := hf 0
  rw [cnt_totalQ 0, A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at h
  norm_num at h
  omega

theorem c0 : cnt 10 Q 0 = 0 :=
  cg0 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg1 (f : ℕ → ℕ) (hf : Bin f) : f 1 = 0 := by
  have h := hf 1
  rw [cnt_totalQ 1, A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c1 : cnt 10 Q 1 = 0 :=
  cg1 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg2 (f : ℕ → ℕ) (hf : Bin f) : f 2 = 15 := by
  have h := hf 2
  rw [cnt_totalQ 2, A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c2 : cnt 10 Q 2 = 15 :=
  cg2 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg3 (f : ℕ → ℕ) (hf : Bin f) : f 3 = 2780 := by
  have h := hf 3
  rw [cnt_totalQ 3, A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c3 : cnt 10 Q 3 = 2780 :=
  cg3 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg4 (f : ℕ → ℕ) (hf : Bin f) : f 4 = 89026 := by
  have h := hf 4
  rw [cnt_totalQ 4, A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c4 : cnt 10 Q 4 = 89026 :=
  cg4 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg5 (f : ℕ → ℕ) (hf : Bin f) : f 5 = 974254 := by
  have h := hf 5
  rw [cnt_totalQ 5, A5] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c5 : cnt 10 Q 5 = 974254 :=
  cg5 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg6 (f : ℕ → ℕ) (hf : Bin f) : f 6 = 4886828 := by
  have h := hf 6
  rw [cnt_totalQ 6, A6] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c6 : cnt 10 Q 6 = 4886828 :=
  cg6 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg7 (f : ℕ → ℕ) (hf : Bin f) : f 7 = 12737152 := by
  have h := hf 7
  rw [cnt_totalQ 7, A7] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c7 : cnt 10 Q 7 = 12737152 :=
  cg7 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg8 (f : ℕ → ℕ) (hf : Bin f) : f 8 = 17844288 := by
  have h := hf 8
  rw [cnt_totalQ 8, A8] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c8 : cnt 10 Q 8 = 17844288 :=
  cg8 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg9 (f : ℕ → ℕ) (hf : Bin f) : f 9 = 12733056 := by
  have h := hf 9
  rw [cnt_totalQ 9, A9] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, cg8 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c9 : cnt 10 Q 9 = 12733056 :=
  cg9 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem cg10 (f : ℕ → ℕ) (hf : Bin f) : f 10 = 3628800 := by
  have h := hf 10
  rw [cnt_totalQ 10, A10] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, cg8 f hf, cg9 f hf, Nat.choose] at h
  norm_num at h
  omega

theorem c10 : cnt 10 Q 10 = 3628800 :=
  cg10 (cnt 10 Q) (fun N => (linkQ N).symm.trans (pattern_count 10 N Q hQ))

theorem a_sum (n : ℕ) : a n =
    (n + 1).choose 1 * 0 + (n + 1).choose 2 * 15 + (n + 1).choose 3 * 2780 + (n + 1).choose 4 * 89026 + (n + 1).choose 5 * 974254 + (n + 1).choose 6 * 4886828 + (n + 1).choose 7 * 12737152 + (n + 1).choose 8 * 17844288 + (n + 1).choose 9 * 12733056 + (n + 1).choose 10 * 3628800 := by
  have h : a n =
      (univ.filter fun x : Fin 10 → Fin (n + 1) => Q (fun i => (x i).val)).card := by
    unfold a
    exact congrArg Finset.card (Finset.filter_congr (fun x _ => char n x))
  rw [h, pattern_count 10 (n + 1) Q hQ]
  have e1 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * cnt 10 Q k =
      ∑ k ∈ range (n + 13), (n + 1).choose k * cnt 10 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : n + 1 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 11, (n + 1).choose k * cnt 10 Q k =
      ∑ k ∈ range (n + 13), (n + 1).choose k * cnt 10 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 10 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 10 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  ring

theorem ch1 (N : ℕ) : (1 : ℤ) * (N.choose 1 : ℤ) = N := by
  rw [Nat.choose_one_right, one_mul]

theorem ch2 (N : ℕ) : 2 * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 2 = N.choose 1 + N.choose 2 := Nat.choose_succ_succ' N 1
    have h1 := ch1 N
    rw [e]
    push_cast
    linarith

theorem ch3 (N : ℕ) : 6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 3 = N.choose 2 + N.choose 3 := Nat.choose_succ_succ' N 2
    have h1 := ch2 N
    rw [e]
    push_cast
    linarith

theorem ch4 (N : ℕ) : 24 * (N.choose 4 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 4 = N.choose 3 + N.choose 4 := Nat.choose_succ_succ' N 3
    have h1 := ch3 N
    rw [e]
    push_cast
    linarith

theorem ch5 (N : ℕ) : 120 * (N.choose 5 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 5 = N.choose 4 + N.choose 5 := Nat.choose_succ_succ' N 4
    have h1 := ch4 N
    rw [e]
    push_cast
    linarith

theorem ch6 (N : ℕ) : 720 * (N.choose 6 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 6 = N.choose 5 + N.choose 6 := Nat.choose_succ_succ' N 5
    have h1 := ch5 N
    rw [e]
    push_cast
    linarith

theorem ch7 (N : ℕ) : 5040 * (N.choose 7 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 7 = N.choose 6 + N.choose 7 := Nat.choose_succ_succ' N 6
    have h1 := ch6 N
    rw [e]
    push_cast
    linarith

theorem ch8 (N : ℕ) : 40320 * (N.choose 8 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) * ((N : ℤ) - 7) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 8 = N.choose 7 + N.choose 8 := Nat.choose_succ_succ' N 7
    have h1 := ch7 N
    rw [e]
    push_cast
    linarith

theorem ch9 (N : ℕ) : 362880 * (N.choose 9 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) * ((N : ℤ) - 7) * ((N : ℤ) - 8) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 9 = N.choose 8 + N.choose 9 := Nat.choose_succ_succ' N 8
    have h1 := ch8 N
    rw [e]
    push_cast
    linarith

theorem ch10 (N : ℕ) : 3628800 * (N.choose 10 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) * ((N : ℤ) - 7) * ((N : ℤ) - 8) * ((N : ℤ) - 9) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 10 = N.choose 9 + N.choose 10 := Nat.choose_succ_succ' N 9
    have h1 := ch9 N
    rw [e]
    push_cast
    linarith

theorem hF (n : ℕ) : 3628800 * (a n : ℤ) =
    0 * (((n : ℤ) + 1)) + 27216000 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 1681344000 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 13460731200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 29461440960 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 24629613120 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 9170749440 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) + 1605985920 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7)) + 127330560 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8)) + 3628800 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9)) := by
  have ha : (a n : ℤ) =
      ((n + 1).choose 1 : ℤ) * 0 + ((n + 1).choose 2 : ℤ) * 15 + ((n + 1).choose 3 : ℤ) * 2780 + ((n + 1).choose 4 : ℤ) * 89026 + ((n + 1).choose 5 : ℤ) * 974254 + ((n + 1).choose 6 : ℤ) * 4886828 + ((n + 1).choose 7 : ℤ) * 12737152 + ((n + 1).choose 8 : ℤ) * 17844288 + ((n + 1).choose 9 : ℤ) * 12733056 + ((n + 1).choose 10 : ℤ) * 3628800 := by
    rw [a_sum]
    push_cast
    ring
  have h1 : 1 * ((n + 1).choose 1 : ℤ) = ((n : ℤ) + 1) := by
    have := ch1 (n + 1)
    push_cast at this
    linear_combination this
  have h2 : 2 * ((n + 1).choose 2 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) := by
    have := ch2 (n + 1)
    push_cast at this
    linear_combination this
  have h3 : 6 * ((n + 1).choose 3 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) := by
    have := ch3 (n + 1)
    push_cast at this
    linear_combination this
  have h4 : 24 * ((n + 1).choose 4 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) := by
    have := ch4 (n + 1)
    push_cast at this
    linear_combination this
  have h5 : 120 * ((n + 1).choose 5 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) := by
    have := ch5 (n + 1)
    push_cast at this
    linear_combination this
  have h6 : 720 * ((n + 1).choose 6 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) := by
    have := ch6 (n + 1)
    push_cast at this
    linear_combination this
  have h7 : 5040 * ((n + 1).choose 7 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) := by
    have := ch7 (n + 1)
    push_cast at this
    linear_combination this
  have h8 : 40320 * ((n + 1).choose 8 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) := by
    have := ch8 (n + 1)
    push_cast at this
    linear_combination this
  have h9 : 362880 * ((n + 1).choose 9 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) := by
    have := ch9 (n + 1)
    push_cast at this
    linear_combination this
  have h10 : 3628800 * ((n + 1).choose 10 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9) := by
    have := ch10 (n + 1)
    push_cast at this
    linear_combination this
  linear_combination 3628800 * ha + 0 * h1 + 27216000 * h2 + 1681344000 * h3 + 13460731200 * h4 + 29461440960 * h5 + 24629613120 * h6 + 9170749440 * h7 + 1605985920 * h8 + 127330560 * h9 + 3628800 * h10

theorem a_val (n : ℕ) (v : ℤ)
    (h : 0 * (((n : ℤ) + 1)) + 27216000 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 1681344000 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 13460731200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 29461440960 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 24629613120 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 9170749440 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) + 1605985920 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7)) + 127330560 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8)) + 3628800 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9)) = 3628800 * v) :
    (a n : ℤ) = v := by
  have := hF n
  linarith

/-- the coefficients of the entry's generating function (offset 1) -/
def b (n : ℕ) : ℤ := if n = 0 then (0 : ℤ) else (a n : ℤ)

end A249965
open A249965 (hF a_val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sol : MainProp := by
  unfold MainProp
  have hrec : ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3) - 330 * a (n - 4) + 462 * a (n - 5) - 462 * a (n - 6) + 330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9) - 11 * a (n - 10) + a (n - 11) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
    have e1 : j + 12 - 1 = j + 11 := by omega
    have e2 : j + 12 - 2 = j + 10 := by omega
    have e3 : j + 12 - 3 = j + 9 := by omega
    have e4 : j + 12 - 4 = j + 8 := by omega
    have e5 : j + 12 - 5 = j + 7 := by omega
    have e6 : j + 12 - 6 = j + 6 := by omega
    have e7 : j + 12 - 7 = j + 5 := by omega
    have e8 : j + 12 - 8 = j + 4 := by omega
    have e9 : j + 12 - 9 = j + 3 := by omega
    have e10 : j + 12 - 10 = j + 2 := by omega
    have e11 : j + 12 - 11 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    have g0 := hF (j + 12)
    have g1 := hF (j + 11)
    have g2 := hF (j + 10)
    have g3 := hF (j + 9)
    have g4 := hF (j + 8)
    have g5 := hF (j + 7)
    have g6 := hF (j + 6)
    have g7 := hF (j + 5)
    have g8 := hF (j + 4)
    have g9 := hF (j + 3)
    have g10 := hF (j + 2)
    have g11 := hF (j + 1)
    push_cast at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
    have keyF : 3628800 * (a (j + 12) : ℤ) =
        3628800 * (11 * (a (j + 11) : ℤ) - 55 * (a (j + 10) : ℤ) + 165 * (a (j + 9) : ℤ) - 330 * (a (j + 8) : ℤ) + 462 * (a (j + 7) : ℤ) - 462 * (a (j + 6) : ℤ) + 330 * (a (j + 5) : ℤ) - 165 * (a (j + 4) : ℤ) + 55 * (a (j + 3) : ℤ) - 11 * (a (j + 2) : ℤ) + (a (j + 1) : ℤ)) := by
      linear_combination g0 - 11 * g1 + 55 * g2 - 165 * g3 + 330 * g4 - 462 * g5 + 462 * g6 - 330 * g7 + 165 * g8 - 55 * g9 + 11 * g10 - g11
    linarith
  have hcf : ∀ n : ℕ, 3628800 * (a n : ℤ) =
      3628800 * (n : ℤ) ^ 10 + 322560 * (n : ℤ) ^ 9 + 18748800 * (n : ℤ) ^ 8 + 7303680 * (n : ℤ) ^ 7 + -3810240 * (n : ℤ) ^ 6 + 30683520 * (n : ℤ) ^ 5 + -5745600 * (n : ℤ) ^ 4 + -7620480 * (n : ℤ) ^ 3 + 14394240 * (n : ℤ) ^ 2 + -3473280 * (n : ℤ) + 0 := by
    intro n
    linear_combination hF n
  refine ⟨hcf, hrec, ?_⟩
  have v1 : (a 1 : ℤ) = 15 := a_val 1 15 (by norm_num)
  have v2 : (a 2 : ℤ) = 2825 := a_val 2 2825 (by norm_num)
  have v3 : (a 3 : ℤ) = 100236 := a_val 3 100236 (by norm_num)
  have v4 : (a 4 : ℤ) = 1447334 := a_val 4 1447334 (by norm_num)
  have v5 : (a 5 : ℤ) = 12123567 := a_val 5 12123567 (by norm_num)
  have v6 : (a 6 : ℤ) = 70617807 := a_val 6 70617807 (by norm_num)
  have v7 : (a 7 : ℤ) = 317518832 := a_val 7 317518832 (by norm_num)
  have v8 : (a 8 : ℤ) = 1176570012 := a_val 8 1176570012 (by norm_num)
  have v9 : (a 9 : ℤ) = 3753186183 := a_val 9 3753186183 (by norm_num)
  have v10 : (a 10 : ℤ) = 10625460549 := a_val 10 10625460549 (by norm_num)
  have v11 : (a 11 : ℤ) = 27293238764 := a_val 11 27293238764 (by norm_num)
  have hb : ∀ m : ℕ, 0 < m → A249965.b m = (a m : ℤ) :=
    fun m hm => if_neg (by omega)
  have keyG : ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 15 → f 2 = 2825 → f 3 = 100236 → f 4 = 1447334 → f 5 = 12123567 → f 6 = 70617807 → f 7 = 317518832 → f 8 = 1176570012 → f 9 = 3753186183 → f 10 = 10625460549 → f 11 = 27293238764 →
      (∀ n : ℕ, 11 < n → f n = 11 * f (n - 1) - 55 * f (n - 2) + 165 * f (n - 3) - 330 * f (n - 4) + 462 * f (n - 5) - 462 * f (n - 6) + 330 * f (n - 7) - 165 * f (n - 8) + 55 * f (n - 9) - 11 * f (n - 10) + f (n - 11)) →
      ∀ n : ℕ, f n
      - 11 * (if 1 ≤ n then f (n - 1) else 0)
      + 55 * (if 2 ≤ n then f (n - 2) else 0)
      - 165 * (if 3 ≤ n then f (n - 3) else 0)
      + 330 * (if 4 ≤ n then f (n - 4) else 0)
      - 462 * (if 5 ≤ n then f (n - 5) else 0)
      + 462 * (if 6 ≤ n then f (n - 6) else 0)
      - 330 * (if 7 ≤ n then f (n - 7) else 0)
      + 165 * (if 8 ≤ n then f (n - 8) else 0)
      - 55 * (if 9 ≤ n then f (n - 9) else 0)
      + 11 * (if 10 ≤ n then f (n - 10) else 0)
      - (if 11 ≤ n then f (n - 11) else 0)
      = 15 * (if n = 1 then 1 else 0) + 2660 * (if n = 2 then 1 else 0) + 69986 * (if n = 3 then 1 else 0) + 497638 * (if n = 4 then 1 else 0) + 1254698 * (if n = 5 then 1 else 0) + 1248320 * (if n = 6 then 1 else 0) + 488690 * (if n = 7 then 1 else 0) + 65078 * (if n = 8 then 1 else 0) + 1715 * (if n = 9 then 1 else 0) := by
    intro f w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hr n
    by_cases hn : n < 12
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
      · norm_num [w0]
      · norm_num [w1, w0]
      · norm_num [w2, w1, w0]
      · norm_num [w3, w2, w1, w0]
      · norm_num [w4, w3, w2, w1, w0]
      · norm_num [w5, w4, w3, w2, w1, w0]
      · norm_num [w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w8, w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    · have h := hr n (by omega)
      simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega), if_pos (show 11 ≤ n by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 7 by omega), if_neg (show ¬ n = 8 by omega), if_neg (show ¬ n = 9 by omega)]
      linear_combination h
  have hrb : ∀ n : ℕ, 11 < n → A249965.b n = 11 * A249965.b (n - 1) - 55 * A249965.b (n - 2) + 165 * A249965.b (n - 3) - 330 * A249965.b (n - 4) + 462 * A249965.b (n - 5) - 462 * A249965.b (n - 6) + 330 * A249965.b (n - 7) - 165 * A249965.b (n - 8) + 55 * A249965.b (n - 9) - 11 * A249965.b (n - 10) + A249965.b (n - 11) := by
    intro n hn
    have h := hrec n hn
    have e0 := hb n (by omega)
    have e1 := hb (n - 1) (by omega)
    have e2 := hb (n - 2) (by omega)
    have e3 := hb (n - 3) (by omega)
    have e4 := hb (n - 4) (by omega)
    have e5 := hb (n - 5) (by omega)
    have e6 := hb (n - 6) (by omega)
    have e7 := hb (n - 7) (by omega)
    have e8 := hb (n - 8) (by omega)
    have e9 := hb (n - 9) (by omega)
    have e10 := hb (n - 10) (by omega)
    have e11 := hb (n - 11) (by omega)
    linear_combination h + e0 - 11 * e1 + 55 * e2 - 165 * e3 + 330 * e4 - 462 * e5 + 462 * e6 - 330 * e7 + 165 * e8 - 55 * e9 + 11 * e10 - e11
  have key : ∀ n : ℕ, A249965.b n
      - 11 * (if 1 ≤ n then A249965.b (n - 1) else 0)
      + 55 * (if 2 ≤ n then A249965.b (n - 2) else 0)
      - 165 * (if 3 ≤ n then A249965.b (n - 3) else 0)
      + 330 * (if 4 ≤ n then A249965.b (n - 4) else 0)
      - 462 * (if 5 ≤ n then A249965.b (n - 5) else 0)
      + 462 * (if 6 ≤ n then A249965.b (n - 6) else 0)
      - 330 * (if 7 ≤ n then A249965.b (n - 7) else 0)
      + 165 * (if 8 ≤ n then A249965.b (n - 8) else 0)
      - 55 * (if 9 ≤ n then A249965.b (n - 9) else 0)
      + 11 * (if 10 ≤ n then A249965.b (n - 10) else 0)
      - (if 11 ≤ n then A249965.b (n - 11) else 0)
      = 15 * (if n = 1 then 1 else 0) + 2660 * (if n = 2 then 1 else 0) + 69986 * (if n = 3 then 1 else 0) + 497638 * (if n = 4 then 1 else 0) + 1254698 * (if n = 5 then 1 else 0) + 1248320 * (if n = 6 then 1 else 0) + 488690 * (if n = 7 then 1 else 0) + 65078 * (if n = 8 then 1 else 0) + 1715 * (if n = 9 then 1 else 0) :=
    keyG A249965.b (if_pos rfl) ((hb 1 (by decide)).trans v1) ((hb 2 (by decide)).trans v2) ((hb 3 (by decide)).trans v3) ((hb 4 (by decide)).trans v4) ((hb 5 (by decide)).trans v5) ((hb 6 (by decide)).trans v6) ((hb 7 (by decide)).trans v7) ((hb 8 (by decide)).trans v8) ((hb 9 (by decide)).trans v9) ((hb 10 (by decide)).trans v10) ((hb 11 (by decide)).trans v11) hrb
  have k11 : (PowerSeries.C (11 : ℤ)) = 11 := map_ofNat _ 11
  have k15 : (PowerSeries.C (15 : ℤ)) = 15 := map_ofNat _ 15
  have k55 : (PowerSeries.C (55 : ℤ)) = 55 := map_ofNat _ 55
  have k165 : (PowerSeries.C (165 : ℤ)) = 165 := map_ofNat _ 165
  have k330 : (PowerSeries.C (330 : ℤ)) = 330 := map_ofNat _ 330
  have k462 : (PowerSeries.C (462 : ℤ)) = 462 := map_ofNat _ 462
  have k1715 : (PowerSeries.C (1715 : ℤ)) = 1715 := map_ofNat _ 1715
  have k2660 : (PowerSeries.C (2660 : ℤ)) = 2660 := map_ofNat _ 2660
  have k65078 : (PowerSeries.C (65078 : ℤ)) = 65078 := map_ofNat _ 65078
  have k69986 : (PowerSeries.C (69986 : ℤ)) = 69986 := map_ofNat _ 69986
  have k488690 : (PowerSeries.C (488690 : ℤ)) = 488690 := map_ofNat _ 488690
  have k497638 : (PowerSeries.C (497638 : ℤ)) = 497638 := map_ofNat _ 497638
  have k1248320 : (PowerSeries.C (1248320 : ℤ)) = 1248320 := map_ofNat _ 1248320
  have k1254698 : (PowerSeries.C (1254698 : ℤ)) = 1254698 := map_ofNat _ 1254698
  show (1 - PowerSeries.X) ^ 11 * PowerSeries.mk A249965.b =
      PowerSeries.X * (15 + 2660 * PowerSeries.X + 69986 * PowerSeries.X ^ 2 + 497638 * PowerSeries.X ^ 3 + 1254698 * PowerSeries.X ^ 4 + 1248320 * PowerSeries.X ^ 5 + 488690 * PowerSeries.X ^ 6 + 65078 * PowerSeries.X ^ 7 + 1715 * PowerSeries.X ^ 8 + 0 * PowerSeries.X ^ 9 + 0 * PowerSeries.X ^ 10)
  have el : (1 - PowerSeries.X) ^ 11 * PowerSeries.mk A249965.b
      = PowerSeries.mk A249965.b
        - PowerSeries.C (11 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 1)
        + PowerSeries.C (55 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 2)
        - PowerSeries.C (165 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 3)
        + PowerSeries.C (330 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 4)
        - PowerSeries.C (462 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 5)
        + PowerSeries.C (462 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 6)
        - PowerSeries.C (330 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 7)
        + PowerSeries.C (165 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 8)
        - PowerSeries.C (55 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 9)
        + PowerSeries.C (11 : ℤ) * (PowerSeries.mk A249965.b * PowerSeries.X ^ 10)
        - PowerSeries.mk A249965.b * PowerSeries.X ^ 11 := by
    rw [k11, k55, k165, k330, k462]
    ring
  have er : (PowerSeries.X : PowerSeries ℤ) * (15 + 2660 * PowerSeries.X + 69986 * PowerSeries.X ^ 2 + 497638 * PowerSeries.X ^ 3 + 1254698 * PowerSeries.X ^ 4 + 1248320 * PowerSeries.X ^ 5 + 488690 * PowerSeries.X ^ 6 + 65078 * PowerSeries.X ^ 7 + 1715 * PowerSeries.X ^ 8 + 0 * PowerSeries.X ^ 9 + 0 * PowerSeries.X ^ 10)
      = PowerSeries.C (15 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (2660 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.C (69986 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.C (497638 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (1254698 : ℤ) * PowerSeries.X ^ 5 + PowerSeries.C (1248320 : ℤ) * PowerSeries.X ^ 6 + PowerSeries.C (488690 : ℤ) * PowerSeries.X ^ 7 + PowerSeries.C (65078 : ℤ) * PowerSeries.X ^ 8 + PowerSeries.C (1715 : ℤ) * PowerSeries.X ^ 9 := by
    rw [k15, k1715, k2660, k65078, k69986, k488690, k497638, k1248320, k1254698]
    ring
  rw [el, er]
  ext n
  have hC : ∀ (k : ℕ) (c : ℤ) (m : ℕ),
      (if k ≤ m then (if m - k = 0 then c else 0) else 0) = c * (if m = k then 1 else 0) := by
    intro k c m
    split_ifs <;> omega
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_C, hC]
  exact key n


theorem Mine.cardlt (g : Fin 6 → ℕ) (v : ℕ) :
    (Finset.univ.filter fun t : Fin 6 => g t < v).card =
      ilt (g 0) v + ilt (g 1) v + ilt (g 2) v + ilt (g 3) v + ilt (g 4) v + ilt (g 5) v := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  rfl

theorem Mine.cardle (g : Fin 6 → ℕ) (v : ℕ) :
    (Finset.univ.filter fun t : Fin 6 => g t ≤ v).card =
      ile (g 0) v + ile (g 1) v + ile (g 2) v + ile (g 3) v + ile (g 4) v + ile (g 5) v := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  rfl

theorem Mine.win6 (N : ℕ) (g : Fin 6 → ℕ) (hg : ∀ t, g t < N) :
    (∃ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, ∃ v < N, (∀ t ∈ S, g t ≤ v) ∧ (∃ t ∈ S, g t = v) ∧ (∀ t ∉ S, v ≤ g t) ∧ (∃ t ∉ S, g t = v)) ↔
      ¬GP (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) := by
  rw [A249965.GP_iff]
  constructor
  · rintro ⟨S, hS, v, -, h1, ⟨t1, ht1, e1⟩, h3, ⟨t2, ht2, e2⟩⟩ hall
    have hc2 := (Finset.mem_powersetCard.1 hS).2
    refine hall v ?_
    unfold PP6
    rw [← Mine.cardlt g v, ← Mine.cardle g v]
    constructor
    · have hsub : (Finset.univ.filter fun t : Fin 6 => g t < v) ⊆ S.erase t1 := by
        intro t ht
        have h' := (Finset.mem_filter.1 ht).2
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · intro htt
          rw [htt] at h'
          omega
        · by_contra hns
          have := h3 t hns
          omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ht1, hc2] at hc
      omega
    · have hsub : insert t2 S ⊆ (Finset.univ.filter fun t : Fin 6 => g t ≤ v) := by
        intro t ht
        rcases Finset.mem_insert.1 ht with htt | hts
        · rw [htt]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 t hts⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ht2, hc2] at hc
      omega
  · intro hng
    obtain ⟨v, hv⟩ := not_forall_not.1 hng
    unfold PP6 at hv
    rw [← Mine.cardlt g v, ← Mine.cardle g v] at hv
    obtain ⟨hlt, hle⟩ := hv
    have hLF : (Finset.univ.filter fun t : Fin 6 => g t < v) ⊆
        (Finset.univ.filter fun t : Fin 6 => g t ≤ v) := by
      intro t ht
      have h' := (Finset.mem_filter.1 ht).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨S, hLS, hSF, hSc⟩ := Finset.exists_subsuperset_card_eq (n := 2) hLF (by omega) (by omega)
    have ex1 : ∃ t ∈ S, t ∉ (Finset.univ.filter fun t : Fin 6 => g t < v) := by
      by_contra hcon
      have hsub : S ⊆ (Finset.univ.filter fun t : Fin 6 => g t < v) := by
        intro t ht
        by_contra hnt
        exact hcon ⟨t, ht, hnt⟩
      have := Finset.card_le_card hsub
      omega
    have ex2 : ∃ t ∈ (Finset.univ.filter fun t : Fin 6 => g t ≤ v), t ∉ S := by
      by_contra hcon
      have hsub : (Finset.univ.filter fun t : Fin 6 => g t ≤ v) ⊆ S := by
        intro t ht
        by_contra hnt
        exact hcon ⟨t, ht, hnt⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨t1, ht1S, ht1L⟩ := ex1
    obtain ⟨t2, ht2F, ht2S⟩ := ex2
    have e1 : g t1 = v := by
      have a := (Finset.mem_filter.1 (hSF ht1S)).2
      have b : ¬g t1 < v := fun h => ht1L (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      omega
    have e2 : g t2 = v := by
      have a := (Finset.mem_filter.1 ht2F).2
      have b : ¬g t2 < v := fun h => ht2S (hLS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      omega
    have hvN : v < N := by
      have := hg t1
      omega
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hSc⟩, v, hvN,
      fun t ht => (Finset.mem_filter.1 (hSF ht)).2, ⟨t1, ht1S, e1⟩, fun t ht => ?_, ⟨t2, ht2S, e2⟩⟩
    by_contra hlt2
    exact ht (hLS (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))

theorem Mine.get_lt {n : ℕ} (x : Fin 10 → Fin (n + 1)) (k : ℕ) : OMA.S_oeis_a249965.get x k < n + 1 := by
  unfold OMA.S_oeis_a249965.get
  split
  · exact (x _).isLt
  · omega

theorem Mine.goodQ {n : ℕ} (x : Fin 10 → Fin (n + 1)) :
    OMA.S_oeis_a249965.good x = true ↔ Mine.S_oeis_a249965.Q (fun i => (x i).val) := by
  unfold OMA.S_oeis_a249965.good
  rw [decide_eq_true_eq]
  have W : ∀ i : ℕ, (∃ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, ∃ v < n + 1,
      (∀ t ∈ S, OMA.S_oeis_a249965.get x (i + t) ≤ v) ∧ (∃ t ∈ S, OMA.S_oeis_a249965.get x (i + t) = v) ∧
      (∀ t ∉ S, v ≤ OMA.S_oeis_a249965.get x (i + t)) ∧ (∃ t ∉ S, OMA.S_oeis_a249965.get x (i + t) = v)) ↔
      ¬GP (OMA.S_oeis_a249965.get x i) (OMA.S_oeis_a249965.get x (i + 1)) (OMA.S_oeis_a249965.get x (i + 2)) (OMA.S_oeis_a249965.get x (i + 3)) (OMA.S_oeis_a249965.get x (i + 4)) (OMA.S_oeis_a249965.get x (i + 5)) :=
    fun i => Mine.win6 (n + 1) (fun t => OMA.S_oeis_a249965.get x (i + t)) (fun t => Mine.get_lt x _)
  simp only [W, not_not]
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)⟩
  · rintro ⟨q0, q1, q2, q3, q4⟩ i hi
    interval_cases i
    · exact q0
    · exact q1
    · exact q2
    · exact q3
    · exact q4

theorem aeq (n : ℕ) : OMA.S_oeis_a249965.a n = (a n : ℤ) := by
  unfold OMA.S_oeis_a249965.a a
  exact congrArg (fun s : Finset (Fin 10 → Fin (n + 1)) => (s.card : ℤ))
    (Finset.filter_congr (fun x _ => Mine.goodQ x))

theorem OMA.solution : type_of% @OMA.S_oeis_a249965.main := by
  have hm : MainProp := sol
  unfold MainProp at hm
  obtain ⟨-, hrec, hgf⟩ := hm
  have hmk : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.mk fun n => if n < 1 then 0 else (OMA.S_oeis_a249965.a n : ℚ) := by
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn, if_neg (by omega), aeq n]
      simp
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_zero, map_ofNat, PowerSeries.map_X, hmk] at h
  refine ⟨by linear_combination h, ?_⟩
  intro n hn
  rw [aeq n, aeq (n - 1), aeq (n - 2), aeq (n - 3), aeq (n - 4), aeq (n - 5), aeq (n - 6), aeq (n - 7), aeq (n - 8), aeq (n - 9), aeq (n - 10), aeq (n - 11)]
  have h2 := hrec n (by omega)
  exact_mod_cast h2
