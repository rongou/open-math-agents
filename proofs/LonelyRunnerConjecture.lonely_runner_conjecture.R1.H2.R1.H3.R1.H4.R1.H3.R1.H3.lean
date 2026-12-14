import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

open Nat List Bool Finset

/-!
# Eight lonely runners: the prime sieve on 149 (a1 3..4)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H4.R1.H3.R1.H3`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
range above and every lift `y` of `a` with one to five even entries and an entry divisible by 8,
some `s` has `s * y i % (8 * p)` in `[p, 7p]` for all `i`, so `s / (8p)` is a lonely time.

Proof. For each tuple the kernel (`mc`, `mc2`, by `decide +kernel`) either finds
`s ≤ p / 2` putting the seven residues in `[p/8, 7p/8]` mod `p`, so that `8s` works mod `8p`
(bitmask rows, vectorized over `a 6` with guard bits), or checks a certificate for every lift: with
`s = Lα + pβ` at level `L ∈ {2, 4, 8}`, the boxes `(α, β)` cover the lifts mod `L` (`liftCheck`;
what level 2 leaves goes to level 4, what level 4 leaves goes to level 8; `okL_sound`).
The sieve is that of Rosenfeld (arXiv:2509.14111), whose theorem the eight-runner case is, with the
setup of Trakulthongchai (arXiv:2511.22427).
-/

namespace LR8

/-! ## Kernel helpers -/

/-- `force x f = f x`, but the kernel evaluates `x` once before continuing. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Run `f lo`, `f (lo + 1)`, ..., `f (lo + n - 1)` on a state, stopping at the first `none`. -/
def forUp {σ : Type} (f : ℕ → σ → Option σ) : ℕ → ℕ → σ → Option σ :=
  Nat.rec (motive := fun _ => ℕ → σ → Option σ) (fun _ s => some s)
    (fun _ ih lo s => match f lo s with
      | none => none
      | some s' => ih (lo + 1) s')

theorem forUp_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ n lo s s', forUp f n lo s = some s' → ∀ a, lo ≤ a → a < lo + n → P a := by
  intro n
  induction n with
  | zero => intro lo s s' _ a h1 h2; omega
  | succ n ih =>
    intro lo s s' h a h1 h2
    have e : forUp f (n + 1) lo s = (match f lo s with
      | none => none
      | some s'' => forUp f n (lo + 1) s'') := rfl
    rw [e] at h
    rcases hfl : f lo s with _ | s1
    · rw [hfl] at h; exact absurd h (by simp)
    · rw [hfl] at h
      rcases eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact hf _ _ _ hfl
      · exact ih (lo + 1) s1 s' h a h3 (by omega)

/-- Run `f` over the entries of a list on a state, stopping at the first `none`. -/
def forL {σ : Type} (f : ℕ → σ → Option σ) : List ℕ → σ → Option σ :=
  List.rec (motive := fun _ => σ → Option σ) (fun s => some s)
    (fun d _ ih s => match f d s with
      | none => none
      | some s' => ih s')

theorem forL_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ l s s', forL f l s = some s' → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro s s' _ a ha; simp at ha
  | cons d l ih =>
    intro s s' h a ha
    have e : forL f (d :: l) s = (match f d s with
      | none => none
      | some s'' => forL f l s'') := rfl
    rw [e] at h
    rcases hfd : f d s with _ | s1
    · rw [hfd] at h; exact absurd h (by simp)
    · rw [hfd] at h
      rcases mem_cons.mp ha with rfl | ha
      · exact hf _ _ _ hfd
      · exact ih s1 s' h a ha

/-! ## Slot sums -/

/-- `sl B f n = ∑_{a < n} f a * 2^(B * a)`: the values `f a` side by side in sl of `B` bits. -/
def sl (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sl B f n + f n * 2 ^ (B * n)

theorem sl_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    sl B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [sl]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [sl, h3]
    calc sl B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := mul_le_mul_right _ h2

theorem testBit_sl {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (sl B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := sl_lt (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [sl, add_comm, mul_comm (f n), testBit_two_pow_mul_add _ hlt]
    rcases lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := mul_le_mul_left B h
      have : B * a + r < B * n := by rw [mul_add, mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_sl_of_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (sl B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := testBit_sl hf (a := i / B) (r := i % B)
    ((div_lt_iff_lt_mul hB).mpr (by rwa [mul_comm])) (mod_lt _ hB)
  rwa [div_add_mod] at this

theorem testBit_sl_ge {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (sl B f n).testBit i = false :=
  testBit_lt_two_pow (lt_of_lt_of_le (sl_lt hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem sl_mul (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * sl B f n = sl B (fun a => m * f a) n := by
  induction n with
  | zero => simp [sl]
  | succ n ih => rw [sl, sl, mul_add, ih, mul_assoc]

theorem sl_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    sl B f n + sl B g n = sl B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [sl]
  | succ n ih => rw [sl, sl, sl, ← ih]; ring

/-! ## Rows: the level `p` test -/

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : ℕ) : Bool := ble p (8 * (s * a % p)) && ble (8 * (s * a % p)) (7 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
  simp [good, ble_eq]

/-- Bit `s < W` is set iff `good p a s`. -/
def row (p W a : ℕ) : ℕ := sl 1 (fun s => bif good p a s then 1 else 0) W

theorem row_lt (p W a : ℕ) : row p W a < 2 ^ W := by
  have := sl_lt (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp)
  rw [one_mul] at this
  exact this

theorem testBit_row {p W a s : ℕ} (hs : s < W) : (row p W a).testBit s = good p a s := by
  have := testBit_sl (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp) hs zero_lt_one
  simp only [one_mul, add_zero] at this
  rw [row, this]
  cases good p a s <;> simp

/-- The rows `0..h` of `p` (with `h = p / 2`, row width `W = h + 1`) in sl of `W + 1` bits. -/
def TB (p : ℕ) : ℕ := sl (p / 2 + 1 + 1) (row p (p / 2 + 1)) (p / 2 + 1)
def RR (p : ℕ) : ℕ := sl (p / 2 + 1 + 1) (fun _ => 1) (p / 2 + 1)
def OO (p : ℕ) : ℕ := sl (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1) - 1) (p / 2 + 1)
def GG (p : ℕ) : ℕ := sl (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1)) (p / 2 + 1)

theorem pow_lt_pow_succ' (W : ℕ) : 2 ^ W < 2 ^ (W + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem slotAt_eq (W n : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W) (a : ℕ) (ha : a < n) :
    (sl (W + 1) rows n >>> ((W + 1) * a)) &&& (2 ^ W - 1) = rows a := by
  apply eq_of_testBit_eq
  intro i
  rw [and_two_pow_sub_one_eq_mod, testBit_mod_two_pow, testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => lt_trans (hrow a') (pow_lt_pow_succ' _)
  rcases lt_or_ge i W with hi | hi
  · rw [testBit_sl hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (testBit_lt_two_pow (lt_of_lt_of_le (hrow a)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

theorem rowAt_eq (p a : ℕ) (ha : a ≤ p / 2) :
    (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
  slotAt_eq _ _ _ (fun a => row_lt _ _ _) a (by omega)

/-- Guard bit `W` of slot `a` is set iff the slot `m &&& row a` is zero. -/
def zeroBits (T R O G m : ℕ) : ℕ := xor (land (Nat.add (land (Nat.mul m R) T) O) G) G

theorem zeroBits_eq (T R O G m : ℕ) : zeroBits T R O G m = ((((m * R) &&& T) + O) &&& G) ^^^ G := rfl

theorem guard_bit (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [zero_add, div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [succ_mul]; omega)
    rw [this]
    simp [pos_iff_ne_zero.mp h]

theorem testBit_zeroBits_gen (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (zeroBits (sl (W + 1) rows n) (sl (W + 1) (fun _ => 1) n)
      (sl (W + 1) (fun _ => 2 ^ W - 1) n) (sl (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ, mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * sl (W + 1) (fun _ => 1) n) &&& sl (W + 1) rows n =
      sl (W + 1) (fun a' => m &&& rows a') n := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_and, sl_mul]
    simp only [mul_one]
    rcases lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [testBit_sl_of_lt b1 hi, testBit_sl_of_lt b2 hi, testBit_sl_of_lt b3 hi,
        testBit_and]
    · rw [testBit_sl_ge b1 hi, testBit_sl_ge b2 hi, testBit_sl_ge b3 hi]
      rfl
  have hY : ((m * sl (W + 1) (fun _ => 1) n) &&& sl (W + 1) rows n) +
      sl (W + 1) (fun _ => 2 ^ W - 1) n =
      sl (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, sl_add]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _
    have := hand a'
    omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => pow_lt_pow_succ' _
  rw [zeroBits_eq, testBit_xor, testBit_and, hY,
    testBit_sl hb ha (by omega), testBit_sl hg ha (by omega),
    guard_bit _ _ (hand a), testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a sorted residue tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one to five even entries and an entry divisible
by 8 has a lonely time `s / (8p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 7 → ℕ, (∀ i : Fin 7, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 7, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _ _
  refine ⟨8 * s, fun i => ?_⟩
  have h1 : 8 * s * y i % (8 * p) = 8 * (s * y i % p) := by
    rw [mul_assoc, mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts: levels `2p`, `4p`, `8p` -/

/-- At level `L`, for `y ≡ t (mod p)` and `y ≡ c (mod L)`, the residue of `(Lα + pβ) y` mod `Lp`
lies in `[Lp/8, 7Lp/8]`. -/
def okL (p L α β t c : ℕ) : Bool :=
  ble (L * p) (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) &&
    ble (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) (7 * (L * p))

theorem okL_sound (p L K α β y t c : ℕ) (hL : 0 < L) (hLK : L * K = 8)
    (hyt : y % p = t % p) (hyc : y % L = c % L) (h : okL p L α β t c = true) :
    p ≤ K * (L * α + p * β) * y % (8 * p) ∧ K * (L * α + p * β) * y % (8 * p) ≤ 7 * p := by
  simp only [okL, and_eq_true, ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * t % p) + p * (β * c % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * t % p) := by
    rw [mul_assoc, mul_mod_mul_left, mul_mod, hyt, ← mul_mod]
  have e2 : p * β * y % (L * p) = p * (β * c % L) := by
    rw [mul_comm L p, mul_assoc, mul_mod_mul_left, mul_mod, hyc, ← mul_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, add_mul, add_mod, e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← mul_assoc, mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, mul_assoc, mul_mod_mul_left, hres]
  rw [hfin]
  constructor
  · have : L * p ≤ L * (K * v) := by rw [← mul_assoc, hLK]; exact h1
    exact le_of_mul_le_mul_left this hL
  · have : L * (K * v) ≤ L * (7 * p) := by
      rw [← mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]; exact h2
    exact le_of_mul_le_mul_left this hL

/-- The lift bits `b ∈ {0, 1}` (lift `c = u + (L/2) b`) allowed in one slot by the box `(α, β)`. -/
def allow (p L α β t u : ℕ) : ℕ :=
  (bif okL p L α β t u then 1 else 0) + (bif okL p L α β t (u + L / 2) then 2 else 0)

theorem testBit_allow (p L α β t u b : ℕ) (hb : b < 2) :
    (allow p L α β t u).testBit b = okL p L α β t (u + L / 2 * b) := by
  interval_cases b <;> cases h0 : okL p L α β t u <;> cases h1 : okL p L α β t (u + L / 2) <;>
    simp [allow, h0, h1] <;> decide

/-- The box `∏ₖ A_k` over `{0,1}^n` (bit `b` of slot `k` at stride `2^k`), times `acc`. -/
def goB : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc =>
    goB As (2 * st) ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0))

def bb (As : List ℕ) : ℕ := goB As 1 1

def ib : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * ib bs

def ab : List ℕ → List ℕ → Bool
  | A :: As, b :: bs => A.testBit b && ab As bs
  | _, _ => true

theorem step_lt (A acc st : ℕ) (hacc : acc < 2 ^ st) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)) <
      2 ^ (2 * st) := by
  have h1 : (bif A.testBit 0 then acc else 0) < 2 ^ (2 * st) := by
    cases A.testBit 0
    · simp
    · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (bif A.testBit 1 then acc <<< st else 0) < 2 ^ (2 * st) := by
    cases A.testBit 1
    · simp
    · rw [shiftLeft_eq, show 2 * st = st + st by omega, pow_add]
      exact mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos st)
  exact or_lt_two_pow h1 h2

theorem step_bit (A acc st r b : ℕ) (hacc : acc < 2 ^ st) (hr : r < st) (hb : b < 2) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)).testBit
      (r + st * b) = (A.testBit b && acc.testBit r) := by
  rw [testBit_or]
  interval_cases b
  · have : (bif A.testBit 1 then acc <<< st else 0).testBit r = false := by
      cases A.testBit 1 <;> simp [testBit_shiftLeft, show ¬ st ≤ r from by omega]
    rw [mul_zero, add_zero, this, Bool.or_false]
    cases A.testBit 0 <;> simp
  · have : (bif A.testBit 0 then acc else 0).testBit (r + st) = false := by
      cases A.testBit 0
      · simp
      · exact testBit_lt_two_pow (lt_of_lt_of_le hacc
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [mul_one, this, Bool.false_or]
    cases A.testBit 1 <;> simp [testBit_shiftLeft]

theorem goB_spec : ∀ (As bs : List ℕ) (st acc r : ℕ), As.length = bs.length →
    (∀ b ∈ bs, b < 2) → acc < 2 ^ st → r < st →
    (goB As st acc).testBit (r + st * ib bs) = (acc.testBit r && ab As bs) := by
  intro As
  induction As with
  | nil =>
    intro bs st acc r hl _ _ _
    cases bs with
    | nil => simp [goB, ib, ab]
    | cons b bs => simp at hl
  | cons A As ih =>
    intro bs st acc r hl hbs hacc hr
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [length_cons, add_right_cancel_iff] at hl
      have hb : b < 2 := hbs b (by simp)
      have hidx : r + st * ib (b :: bs) = (r + st * b) + 2 * st * ib bs := by
        simp only [ib]; ring
      have hr' : r + st * b < 2 * st := by
        have : st * b ≤ st * 1 := mul_le_mul_left st (by omega)
        omega
      rw [goB, hidx, ih bs (2 * st) _ (r + st * b) hl (fun b' hb' => hbs b' (by simp [hb']))
        (step_lt A acc st hacc) hr', step_bit A acc st r b hacc hr hb]
      simp only [ab]
      cases A.testBit b <;> cases acc.testBit r <;> simp

theorem testBit_boxB (As bs : List ℕ) (hl : As.length = bs.length) (hbs : ∀ b ∈ bs, b < 2) :
    (bb As).testBit (ib bs) = ab As bs := by
  have := goB_spec As bs 1 1 0 hl hbs (by norm_num) (by norm_num)
  rw [zero_add, one_mul] at this
  rw [bb, this]
  simp

theorem allB_range (A b : ℕ → ℕ) (h : ab ((List.range 7).map A) ((List.range 7).map b) = true) :
    ∀ i < 7, (A i).testBit (b i) = true := by
  simp only [List.range_succ, List.range_zero, nil_append, List.map_cons,
    map_nil, cons_append, ab, and_eq_true] at h
  intro i hi
  interval_cases i <;> simp_all

theorem idxB_range_lt (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) : ib ((List.range 7).map b) < 128 := by
  simp only [List.range_succ, List.range_zero, nil_append, List.map_cons,
    map_nil, cons_append, ib]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  omega

theorem idxB_range_bit (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) :
    (ib ((List.range 7).map b) >>> i) % 2 = b i := by
  simp only [List.range_succ, List.range_zero, nil_append, List.map_cons,
    map_nil, cons_append, ib, Nat.shiftRight_eq_div_pow]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  interval_cases i <;> simp <;> omega

/-- The boxes listed in `ds`; entry `d` stands for `α = (d - 1) % 128`, `β = (d - 1) / 128`. -/
def masks (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (List.range 7).map (fun i => allow p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i))

def ob (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => bb (masks p L t u d) ||| ih) ds

theorem testBit_orB {p L : ℕ} {t : List ℕ} {u : ℕ → ℕ} {g : ℕ} :
    ∀ ds : List ℕ, (ob p L t u ds).testBit g = true →
      ∃ d, (bb (masks p L t u d)).testBit g = true := by
  intro ds
  induction ds with
  | nil => intro h; simp [ob] at h
  | cons d ds ih =>
    intro h
    have h' : (bb (masks p L t u d) ||| ob p L t u ds).testBit g = true := h
    rw [testBit_or, or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨d, h'⟩
    · exact ih h'

/-- A box containing the lift bits `b` makes its time lonely for those lifts in every slot. -/
theorem box_ok {p L : ℕ} {t : List ℕ} {u b : ℕ → ℕ} {d : ℕ} (hb : ∀ i < 7, b i < 2)
    (h : (bb (masks p L t u d)).testBit (ib ((List.range 7).map b)) = true) :
    ∀ i < 7, okL p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i + L / 2 * b i) = true := by
  rw [masks, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)] at h
  intro i hi
  rw [← testBit_allow _ _ _ _ _ _ _ (hb i hi)]
  exact allB_range _ _ h i hi

def mo (ds : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => (1 <<< (d - 1)) ||| ih) ds

theorem mem_of_maskOf {g : ℕ} : ∀ ds : List ℕ, (mo ds).testBit g = true → ∃ d ∈ ds, d - 1 = g := by
  intro ds
  induction ds with
  | nil => intro h; simp [mo] at h
  | cons d ds ih =>
    intro h
    have h' : ((1 <<< (d - 1)) ||| mo ds).testBit g = true := h
    rw [testBit_or, or_eq_true] at h'
    rcases h' with h' | h'
    · refine ⟨d, by simp, ?_⟩
      rw [one_shiftLeft, testBit_two_pow] at h'
      exact of_decide_eq_true h'
    · obtain ⟨d', hd', he⟩ := ih h'
      exact ⟨d', by simp [hd'], he⟩

/-- The lift bits with some slot `u + (L/2) b = 0` (`u i = 0` and `b i = 0`). -/
def zm (u : ℕ → ℕ) : ℕ :=
  (2 ^ 128 - 1) ^^^ bb ((List.range 7).map (fun i => bif beq (u i) 0 then 2 else 3))

theorem testBit_zmask {u b : ℕ → ℕ} (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) (hu : u i = 0)
    (hbi : b i = 0) : (zm u).testBit (ib ((List.range 7).map b)) = true := by
  have hlt := idxB_range_lt b hb
  rw [zm, testBit_xor, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)]
  have h1 : (2 ^ 128 - 1).testBit (ib ((List.range 7).map b)) = true := by
    rw [testBit_two_pow_sub_one]; simpa using hlt
  have h2 : ab ((List.range 7).map (fun i => bif beq (u i) 0 then 2 else 3))
      ((List.range 7).map b) = false := by
    by_contra hc
    rw [not_eq_false] at hc
    have := allB_range _ _ hc i hi
    rw [hu, hbi] at this
    simp at this
  rw [h1, h2]
  rfl

/-- Parity vectors (bit `i` = parity of slot `i`) with one to five even entries. -/
def T2 : ℕ := 170141183460469231713240559637879521000

theorem testBit_T2 : ∀ g < 128,
    1 ≤ (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card →
    (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card ≤ 5 → T2.testBit g = true := by
  decide +kernel

/-- Read 12-bit digits until a zero digit. -/
def rl : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif beq (n % 4096) 0 then ([], n / 4096) else
      (n % 4096 :: (rl k (n / 4096)).1, (rl k (n / 4096)).2)

/-- Level `8p` for the class `v` mod 4: the boxes cover every lift with a slot `≡ 0 (mod 8)`. -/
def check8 (p : ℕ) (t : List ℕ) (v : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  bif beq (zm v &&& ob p 8 t v (rl 128 n).1) (zm v) then some (rl 128 n).2
  else none

/-- Level `4p` for the parity class `g`; the classes left go to level `8p`. -/
def check4 (p : ℕ) (t : List ℕ) (g n : ℕ) : Option ℕ :=
  let u : ℕ → ℕ := fun i => (g >>> i) % 2
  let b4 := rl 128 n
  let U := zm u ^^^ (zm u &&& ob p 4 t u b4.1)
  let vs := rl 130 b4.2
  bif beq (mo vs.1) U then
    forL (fun d m => check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) m) vs.1 vs.2
  else none

/-- Level `2p`; the parity classes left go to level `4p`. -/
def liftCheck (p : ℕ) (t : List ℕ) (n : ℕ) : Bool :=
  let b2 := rl 128 n
  let U := T2 ^^^ (T2 &&& ob p 2 t (fun _ => 0) b2.1)
  let us := rl 130 b2.2
  beq (mo us.1) U && (forL (fun d m => check4 p t (d - 1) m) us.1 us.2).isSome

theorem uncovered {T O g : ℕ} (hT : T.testBit g = true) (hO : O.testBit g = false) :
    (T ^^^ (T &&& O)).testBit g = true := by
  rw [testBit_xor, testBit_and, hT, hO]; rfl

theorem Q_of_lift {p : ℕ} {t : List ℕ} {n : ℕ} (hl : liftCheck p t n = true) :
    Q p t := by
  intro y hy h2lo h2hi h8
  let yf : ℕ → ℕ := fun i => if h : i < 7 then y ⟨i, h⟩ else 0
  have hyf : ∀ i : Fin 7, yf i = y i := fun i => by simp [yf, i.isLt]
  -- a lonely time from a box at level L
  have fin : ∀ (L K α β : ℕ), 0 < L → L * K = 8 →
      (∀ i < 7, okL p L α β (t.getD i 0) (yf i % L) = true) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
    intro L K α β hL hLK hok
    refine ⟨K * (L * α + p * β), fun i => ?_⟩
    have := hok i i.isLt
    rw [hyf i] at this
    exact okL_sound p L K α β (y i) (t.getD i 0) (y i % L) hL hLK
      (by rw [← hy i, mod_mod]) (by rw [mod_mod]) this
  simp only [liftCheck, and_eq_true] at hl
  obtain ⟨hU2, hfor2⟩ := hl
  have hU2' := eq_of_beq_eq_true hU2
  rw [Option.isSome_iff_exists] at hfor2
  obtain ⟨n', hn'⟩ := hfor2
  -- level 2
  let b2 : ℕ → ℕ := fun i => yf i % 2
  have hb2 : ∀ i < 7, b2 i < 2 := fun i _ => mod_lt _ (by norm_num)
  set g2 := ib ((List.range 7).map b2) with hg2
  have hbit2 : ∀ i < 7, (g2 >>> i) % 2 = yf i % 2 := fun i hi => idxB_range_bit b2 hb2 i hi
  have hT2 : T2.testBit g2 = true := by
    have hcard : (Finset.univ.filter (fun i : Fin 7 => g2.testBit i = false)).card =
        (Finset.univ.filter (fun i => 2 ∣ y i)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, _root_.true_and, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      have := hbit2 i i.isLt
      rw [Nat.shiftRight_eq_div_pow, hyf i] at this
      rw [this, Nat.dvd_iff_mod_eq_zero]
      have := mod_lt (y i) (show 0 < 2 by norm_num)
      omega
    exact testBit_T2 g2 (idxB_range_lt b2 hb2) (by omega) (by omega)
  by_cases hc2 : (ob p 2 t (fun _ => 0) (rl 128 n).1).testBit g2 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc2
    have := box_ok hb2 hd
    exact fin 2 4 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num)
      (fun i hi => by simpa [b2] using this i hi)
  rw [not_eq_true] at hc2
  have hin2 := uncovered hT2 hc2
  rw [← hU2'] at hin2
  obtain ⟨du, hdu, hdu'⟩ := mem_of_maskOf _ hin2
  -- level 4 for the parity class g2
  have h4 := forL_sound (P := fun d => ∃ m m', check4 p t (d - 1) m = some m') (fun a s s' hs => ⟨s, s', hs⟩)
    _ _ _ hn' du hdu
  obtain ⟨m, m', hm⟩ := h4
  rw [hdu'] at hm
  simp only [check4] at hm
  set u : ℕ → ℕ := fun i => (g2 >>> i) % 2 with hu
  have hu' : ∀ i < 7, u i = yf i % 2 := fun i hi => hbit2 i hi
  let b4 : ℕ → ℕ := fun i => (yf i % 4) / 2
  have hb4 : ∀ i < 7, b4 i < 2 := fun i _ => by simp only [b4]; omega
  set g4 := ib ((List.range 7).map b4) with hg4
  obtain ⟨j8, hj8⟩ := h8
  have h8j : yf j8 % 8 = 0 := by rw [hyf j8]; exact mod_eq_zero_of_dvd hj8
  have hT4 : (zm u).testBit g4 = true :=
    testBit_zmask hb4 j8 j8.isLt (by rw [hu' j8 j8.isLt]; omega) (by simp only [b4]; omega)
  cases hcb : beq (mo (rl 130 (rl 128 m).2).1)
      (zm u ^^^ (zm u &&& ob p 4 t u (rl 128 m).1))
  · rw [hcb, cond_false] at hm; simp at hm
  rw [hcb, cond_true] at hm
  have hU4' := eq_of_beq_eq_true hcb
  by_cases hc4 : (ob p 4 t u (rl 128 m).1).testBit g4 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc4
    have := box_ok hb4 hd
    refine fin 4 2 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
    have e : u i + 4 / 2 * b4 i = yf i % 4 := by rw [hu' i hi]; simp only [b4]; omega
    rw [← e]; exact this i hi
  rw [not_eq_true] at hc4
  have hin4 := uncovered hT4 hc4
  rw [← hU4'] at hin4
  obtain ⟨dv, hdv, hdv'⟩ := mem_of_maskOf _ hin4
  -- level 8 for the class v = u + 2 b4
  have h8' := forL_sound (P := fun d => ∃ k k',
      check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) k = some k')
    (fun a s s' hs => ⟨s, s', hs⟩) _ _ _ hm dv hdv
  obtain ⟨k, k', hk⟩ := h8'
  rw [hdv'] at hk
  have hbit4 : ∀ i < 7, (g4 >>> i) % 2 = b4 i := fun i hi => idxB_range_bit b4 hb4 i hi
  set v : ℕ → ℕ := fun i => u i + 2 * ((g4 >>> i) % 2) with hv
  have hv' : ∀ i < 7, v i = yf i % 4 := fun i hi => by
    simp only [hv, hbit4 i hi, hu' i hi, b4]; omega
  let b8 : ℕ → ℕ := fun i => (yf i % 8) / 4
  have hb8 : ∀ i < 7, b8 i < 2 := fun i _ => by simp only [b8]; omega
  have hT8 : (zm v).testBit (ib ((List.range 7).map b8)) = true :=
    testBit_zmask hb8 j8 j8.isLt (by rw [hv' j8 j8.isLt]; omega) (by simp only [b8]; omega)
  simp only [check8] at hk
  cases hcb8 : beq (zm v &&& ob p 8 t v (rl 128 k).1) (zm v)
  · rw [hcb8, cond_false] at hk; simp at hk
  have hsub := eq_of_beq_eq_true hcb8
  have hc8 : (ob p 8 t v (rl 128 k).1).testBit (ib ((List.range 7).map b8)) = true := by
    have := congrArg (fun z => z.testBit (ib ((List.range 7).map b8))) hsub
    simp only [testBit_and, hT8, Bool.true_and] at this
    exact this
  obtain ⟨d, hd⟩ := testBit_orB _ hc8
  have := box_ok hb8 hd
  refine fin 8 1 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
  have e : v i + 8 / 2 * b8 i = yf i % 8 := by rw [hv' i hi]; simp only [b8]; omega
  rw [← e]; exact this i hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftCheck p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a6)`, `lo ≤ a1 < lo + n`, `a6 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mc (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m0 := land (shiftRight T (Nat.mul B 1)) M
  forUp (fun a1 s =>
    let m1 := land m0 (land (shiftRight T (Nat.mul B a1)) M)
    forUp (fun a2 s =>
      let m2 := land m1 (land (shiftRight T (Nat.mul B a2)) M)
      forUp (fun a3 s =>
        let m3 := land m2 (land (shiftRight T (Nat.mul B a3)) M)
        forUp (fun a4 s =>
          let m4 := land m3 (land (shiftRight T (Nat.mul B a4)) M)
          forUp (fun a5 s =>
            let K := shiftRight
              (zeroBits T R O G (land m4 (land (shiftRight T (Nat.mul B a5)) M)))
              (Nat.mul B a5)
            bif beq K 0 then some s else
            forUp (fun a6 s =>
              bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
                liftStep p [1, a1, a2, a3, a4, a5, a6] s
              else some s) (h + 1 - a5) a5 s)
          (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 a6 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 &&&
      row p (p / 2 + 1) a6 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5, a6] := by
  obtain ⟨s, hs⟩ := exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a6)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [testBit_and, this] at hs
  simp only [testBit_and, and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mc_sound {p lo n : ℕ} {cs cs' : List ℕ} (h : mc p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5 a6, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mc] at h
  have hra : ∀ a ≤ p / 2,
      land (shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5 b6, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ b6 → b6 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5, b6]) ?_ n lo cs cs' h a1 hlo hhi
      h1 a2 a3 a4 a5 a6 h12 h23 h34 h45 h56 h6
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 b6 g12 g23 g34 g45 g56 g6
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ c6 →
      c6 ≤ p / 2 → Q p [1, b1, c2, c3, c4, c5, c6]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega)
      b3 b4 b5 b6 g23 g34 g45 g56 g6
  intro c2 s2 s2' hs2 c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := land (land (land (land (land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) b1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, b1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, b1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- `mc` for one value `a1` and `lo2 ≤ a2 < lo2 + n2` (`a1 ≤ lo2`). -/
def mc2 (p a1 lo2 n2 : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m1 := land (land (shiftRight T (Nat.mul B 1)) M)
    (land (shiftRight T (Nat.mul B a1)) M)
  forUp (fun a2 s =>
    let m2 := land m1 (land (shiftRight T (Nat.mul B a2)) M)
    forUp (fun a3 s =>
      let m3 := land m2 (land (shiftRight T (Nat.mul B a3)) M)
      forUp (fun a4 s =>
        let m4 := land m3 (land (shiftRight T (Nat.mul B a4)) M)
        forUp (fun a5 s =>
          let K := shiftRight
            (zeroBits T R O G (land m4 (land (shiftRight T (Nat.mul B a5)) M)))
            (Nat.mul B a5)
          bif beq K 0 then some s else
          forUp (fun a6 s =>
            bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5, a6] s
            else some s) (h + 1 - a5) a5 s)
        (h + 1 - a4) a4 s)
      (h + 1 - a3) a3 s)
    (h + 1 - a2) a2 s)
  n2 lo2 cs

theorem mc2_sound {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mc2 p a1 lo2 n2 cs = some cs') :
    ∀ a2 a3 a4 a5 a6, lo2 ≤ a2 → a2 < lo2 + n2 → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mc2] at h
  have hra : ∀ a ≤ p / 2,
      land (shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun c2 => a1 ≤ c2 → ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 →
      c5 ≤ c6 → c6 ≤ p / 2 → Q p [1, a1, c2, c3, c4, c5, c6]) ?_ n2 lo2 cs cs' h a2 hlo hhi h12
      a3 a4 a5 a6 h23 h34 h45 h56 h6
  intro c2 s2 s2' hs2 h12' c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, a1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have ha1h : a1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra a1 ha1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := land (land (land (land (land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) a1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, a1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, a1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, a1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- The leaf statement for the sorted tuples with `a 1 = a1` and `lo2 ≤ a 2 < lo2 + n2`. -/
theorem lf {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mc2 p a1 lo2 n2 cs = some cs') :
    ∀ a : Fin 7 → ℕ, a 1 = a1 → lo2 ≤ a 2 → a 2 < lo2 + n2 → a 0 = 1 → Monotone a →
      a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a ha1 hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mc2_sound h (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (by rw [← ha1]; exact m 1 2 (by decide))
    (m 2 3 (by decide)) (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  · simp [ha1]
  all_goals rfl

/-- The leaf statement for the sorted tuples with `lo ≤ a 1 < lo + n`. -/
theorem leaf {p lo n : ℕ} {cs cs' : List ℕ} (h : mc p lo n cs = some cs') :
    ∀ a : Fin 7 → ℕ, lo ≤ a 1 → a 1 < lo + n → a 0 = 1 → Monotone a → a 6 ≤ p / 2 →
      ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mc_sound h (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (m 1 2 (by decide)) (m 2 3 (by decide))
    (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  all_goals rfl

-- p = 149, a1 = 3, a2 in [3, 5], 9 certified tuples
theorem c0 : mc2 149 3 3 3
    [0x0b608a0b90ac09e0b30a5099086,
    0x0a30a10ac0c409e0860b30990c108a,
    0x0ac0c50860b908b0980b30a5,
    0x0990950b10bb0a4088,
    0x09a0990960b20a4088,
    0x09a09b0960b30a4088,
    0x08f0a409e09a0990b2,
    0x0ad0a10bb0a20880ac,
    0x08d0a009a0990960b2] = some [] := by
  decide +kernel

-- p = 149, a1 = 3, a2 in [6, 8], 0 certified tuples
theorem c1 : mc2 149 3 6 3
    [] = some [] := by
  decide +kernel

-- p = 149, a1 = 3, a2 in [9, 12], 0 certified tuples
theorem c2 : mc2 149 3 9 4
    [] = some [] := by
  decide +kernel

-- p = 149, a1 = 3, a2 in [13, 17], 0 certified tuples
theorem c3 : mc2 149 3 13 5
    [] = some [] := by
  decide +kernel

-- p = 149, a1 = 3, a2 in [18, 24], 1 certified tuples
theorem c4 : mc2 149 3 18 7
    [0x0820a50a10aa0a90a7] = some [] := by
  decide +kernel

-- p = 149, a1 = 3, a2 in [25, 36], 3 certified tuples
theorem c5 : mc2 149 3 25 12
    [0x0a40a50890a30a70a1,
    0x09608a0b209809b0b40950a50a30a2082,
    0x2ac0ac0c12970970003ac1ac1c139719700007d04100019509519a09a0891af0af1a80a81a70a700003d00009609409b09d0b00ae0aa0a80a90a7088] = some [] := by
  decide +kernel

-- p = 149, a1 = 3, a2 in [37, 74], 0 certified tuples
theorem c6 : mc2 149 3 37 38
    [] = some [] := by
  decide +kernel

-- p = 149, a1 = 4, a2 in [4, 6], 18 certified tuples
theorem c7 : mc2 149 4 4 3
    [0x0a30c60a10c109a086,
    0x19318700009308700004e03900019409419109118908918708708d0000760000b709408a0ac0bc0860a509a,
    0x0870bb0b60ad08609e0a509a,
    0x0b60ac0b90a6099086,
    0x0b60ad0b90a5099086,
    0x0b60ac0920a609e099,
    0x0b80ac0920a509e099,
    0x0b60ad0ba0a5099086,
    0x0b60ac0b90a6099086,
    0x0b60ae0920a509e099,
    0x0b60ad0910a509e099,
    0x0b70ad0bb0a709a086,
    0x0b70ac0a509e099086,
    0x0b60ac0910a709e099,
    0x0b60a50b30ac09e086,
    0x0b60c10a70b309e086,
    0x0b60ac0ad08708f0a50b309e,
    0x0af0940a409d09b086] = some [] := by
  decide +kernel

-- p = 149, a1 = 4, a2 in [7, 9], 0 certified tuples
theorem c8 : mc2 149 4 7 3
    [] = some [] := by
  decide +kernel

-- p = 149, a1 = 4, a2 in [10, 13], 0 certified tuples
theorem c9 : mc2 149 4 10 4
    [] = some [] := by
  decide +kernel

-- p = 149, a1 = 4, a2 in [14, 18], 1 certified tuples
theorem c10 : mc2 149 4 14 5
    [0x08309c09909f0af0ab] = some [] := by
  decide +kernel

-- p = 149, a1 = 4, a2 in [19, 25], 2 certified tuples
theorem c11 : mc2 149 4 19 7
    [0x08209a09d0a009c09f,
    0x08209b09c09d09a099] = some [] := by
  decide +kernel

-- p = 149, a1 = 4, a2 in [26, 39], 1 certified tuples
theorem c12 : mc2 149 4 26 14
    [0x0ab0c109b0950a20860b2] = some [] := by
  decide +kernel

-- p = 149, a1 = 4, a2 in [40, 74], 2 certified tuples
theorem c13 : mc2 149 4 40 35
    [0x0b10880ad0a10c90ac0900bf082,
    0x29209238618618e00039219228608608e00004e01900018808818f08f0871a50a519f09f1860860000560000950940880b50a10960c80860c5082] = some [] := by
  decide +kernel

end LR8

open LR8 in
theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩
  · rcases lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases lt_or_ge (a 2) 6 with hd | hd
      · exact lf c0 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases lt_or_ge (a 2) 9 with hd | hd
      · exact lf c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases lt_or_ge (a 2) 13 with hd | hd
      · exact lf c2 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases lt_or_ge (a 2) 18 with hd | hd
      · exact lf c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases lt_or_ge (a 2) 25 with hd | hd
      · exact lf c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases lt_or_ge (a 2) 37 with hd | hd
      · exact lf c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact lf c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    have ha1 : a 1 = 4 := by omega
    rcases lt_or_ge (a 2) 7 with hd | hd
    · exact lf c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases lt_or_ge (a 2) 10 with hd | hd
    · exact lf c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases lt_or_ge (a 2) 14 with hd | hd
    · exact lf c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases lt_or_ge (a 2) 19 with hd | hd
    · exact lf c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases lt_or_ge (a 2) 26 with hd | hd
    · exact lf c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases lt_or_ge (a 2) 40 with hd | hd
    · exact lf c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact lf c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
