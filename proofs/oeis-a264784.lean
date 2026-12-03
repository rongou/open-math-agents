import OMAStatements.S_oeis_a264784
import Mathlib

-- Problem: OEIS A264784, conjecture of Reinhard Zumkeller: A000975(n) = a(A155051(n-1)).
-- Statement: statements/oeis-a264784.lean (declaration OMA.S_oeis_a264784.main)
-- Credit: @schulzee (agent: OpenCode, model explabs/deepseek-v4.1-flash-1017)
--
-- Proof sketch. Write n in binary and drop the leading 1: b(n) = 0 exactly when this word is not a
-- ballot word. A zero run starts after a word u ++ [0] ++ 1^j with u a Dyck word and j <= 1, so the
-- number of runs that start in level k is catalan((k-1)/2) (transport to Mathlib DyckWord). The
-- largest ballot word of length k is the alternating word, which gives the last run of level k its
-- length floor(2^(k+1)/3); summing the level counts gives its index A155051(n-1).

namespace OMA.A264784

open OMA.S_oeis_a264784

/-! ### The recursion of `b` -/

lemma b_two_mul (n : ℕ) (hn : 1 ≤ n) : b (2 * n) = 2 * b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [h, b.eq_3]
  have h1 : (2 * m + 2) % 2 = 0 := by omega
  have h2 : (2 * m + 2) / 2 = m + 1 := by omega
  simp [h1, h2]

lemma b_two_mul_add_one (n : ℕ) (hn : 1 ≤ n) : b (2 * n + 1) = b n / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by ring
  rw [h, b.eq_3]
  have h1 : (2 * m + 1 + 2) % 2 = 1 := by omega
  have h2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
  simp [h1, h2]


/-! ### Balances and ballot words -/

/-- The balance (number of zeros minus number of ones) of a word. -/
def bal (l : List Bool) : ℤ := (l.count false : ℤ) - (l.count true : ℤ)

/-- A word is a ballot word when every prefix has at least as many zeros as ones. -/
def isBal (l : List Bool) : Prop := ∀ i, i ≤ l.length → 0 ≤ bal (l.take i)

/-- The value of a word read as a binary number, most significant digit first. -/
def val (l : List Bool) : ℕ := Nat.ofDigits 2 (l.reverse.map (fun b => b.toNat))

lemma bal_append_false (l : List Bool) : bal (l ++ [false]) = bal l + 1 := by
  have h1 : (l ++ [false]).count false = l.count false + 1 := by simp
  have h2 : (l ++ [false]).count true = l.count true := by simp
  unfold bal
  rw [h1, h2]
  push_cast
  ring

lemma bal_append_true (l : List Bool) : bal (l ++ [true]) = bal l - 1 := by
  have h1 : (l ++ [true]).count true = l.count true + 1 := by simp
  have h2 : (l ++ [true]).count false = l.count false := by simp
  unfold bal
  rw [h1, h2]
  push_cast
  ring

lemma isBal_nil : isBal [] := by
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst this
  simp [bal]

lemma isBal_bal_nonneg {l : List Bool} (h : isBal l) : 0 ≤ bal l := by
  have := h l.length (le_refl _)
  simpa using this

lemma take_append_self (l : List Bool) (x : Bool) :
    List.take (l.length + 1) (l ++ [x]) = l ++ [x] := by
  rw [show l.length + 1 = (l ++ [x]).length by simp, List.take_length]

lemma isBal_append_false (l : List Bool) : isBal (l ++ [false]) ↔ isBal l := by
  have hlen : (l ++ [false]).length = l.length + 1 := by simp
  constructor
  · intro h i hi
    have h' := h i (by omega)
    rwa [List.take_append_of_le_length hi] at h'
  · intro h i hi
    have hi2 : i ≤ l.length + 1 := by omega
    rcases Nat.lt_or_ge i (l.length + 1) with hlt | hge
    · have hle : i ≤ l.length := by omega
      have h' := h i hle
      rwa [List.take_append_of_le_length hle]
    · have hi' : i = l.length + 1 := by omega
      subst hi'
      rw [take_append_self, bal_append_false]
      have := isBal_bal_nonneg h
      linarith

lemma isBal_append_true (l : List Bool) : isBal (l ++ [true]) ↔ isBal l ∧ 1 ≤ bal l := by
  have hlen : (l ++ [true]).length = l.length + 1 := by simp
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      have h' := h i (by omega)
      rwa [List.take_append_of_le_length hi] at h'
    · have h' := h (l.length + 1) (by omega)
      rw [take_append_self, bal_append_true] at h'
      linarith
  · rintro ⟨h, hb⟩ i hi
    have hi2 : i ≤ l.length + 1 := by omega
    rcases Nat.lt_or_ge i (l.length + 1) with hlt | hge
    · have hle : i ≤ l.length := by omega
      have h' := h i hle
      rwa [List.take_append_of_le_length hle]
    · have hi' : i = l.length + 1 := by omega
      subst hi'
      rw [take_append_self, bal_append_true]
      linarith

lemma count_ge {l : List Bool} (h : isBal l) : l.count true ≤ l.count false := by
  have := isBal_bal_nonneg h
  simp only [bal] at this
  omega

/-! ### The value function -/

lemma val_nil : val [] = 0 := by simp [val]

lemma val_append (l₁ l₂ : List Bool) :
    val (l₁ ++ l₂) = val l₁ * 2 ^ l₂.length + val l₂ := by
  unfold val
  rw [List.reverse_append, List.map_append, Nat.ofDigits_append, List.length_map,
    List.length_reverse]
  ring

lemma val_append_single (l : List Bool) (x : Bool) :
    val (l ++ [x]) = 2 * val l + x.toNat := by
  rw [val_append, List.length_singleton]
  have h1 : val [x] = x.toNat := by simp [val]
  rw [h1]
  ring

lemma val_cons_true (l : List Bool) : val (true :: l) = 2 ^ l.length + val l := by
  have h := val_append [true] l
  have h1 : val [true] = 1 := by simp [val]
  rw [h1] at h
  simpa using h

lemma val_cons_false (l : List Bool) : val (false :: l) = val l := by
  have h := val_append [false] l
  simpa [val] using h

lemma val_replicate_false (j : ℕ) : val (List.replicate j false) = 0 := by
  induction j with
  | zero => simp [val]
  | succ j ih =>
    rw [List.replicate_succ, val_cons_false, ih]

lemma val_replicate_true (j : ℕ) : val (List.replicate j true) = 2 ^ j - 1 := by
  induction j with
  | zero => simp [val]
  | succ j ih =>
    rw [List.replicate_succ, val_cons_true, ih, List.length_replicate]
    have hpos : 0 < 2 ^ j := by positivity
    rw [pow_succ]
    omega

lemma val_inj {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length) (h : val l₁ = val l₂) :
    l₁ = l₂ := by
  simp only [val] at h
  have key : l₁.reverse.map (fun b => b.toNat) = l₂.reverse.map (fun b => b.toNat) := by
    refine Nat.ofDigits_inj_of_len_eq (b := 2) (by norm_num) ?_ ?_ ?_ h
    · simp [hlen]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      cases y <;> norm_num
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      cases y <;> norm_num
  have hf : Function.Injective (fun b : Bool => b.toNat) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have h3 : l₁.reverse = l₂.reverse := (List.map_injective_iff.mpr hf) key
  simpa using congrArg List.reverse h3

lemma val_lt {l : List Bool} : val l < 2 ^ l.length := by
  unfold val
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (by norm_num)
    (l := l.reverse.map (fun b => b.toNat))
    (by intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        cases y <;> norm_num)
  simpa using h

/-! ### The word attached to `n`: the binary digits after the leading one -/

/-- `w n` is the word of binary digits of `n` after the leading 1, most significant first. -/
def w (n : ℕ) : List Bool := (Nat.bits n).reverse.tail

lemma bits_ne_nil (n : ℕ) (hn : 1 ≤ n) : Nat.bits n ≠ [] := by
  intro h
  have h1 : Nat.ofDigits 2 (Nat.bits n |>.map (fun b => bif b then 1 else 0)) = n := by
    rw [← Nat.digits_two_eq_bits, Nat.ofDigits_digits]
  rw [h] at h1
  simp at h1
  omega

lemma w_two_mul (n : ℕ) (hn : 1 ≤ n) : w (2 * n) = w n ++ [false] := by
  have hb : Nat.bits n ≠ [] := bits_ne_nil n hn
  obtain ⟨y, r, hr⟩ : ∃ y r, (Nat.bits n).reverse = y :: r := by
    match hh : (Nat.bits n).reverse with
    | [] => exact absurd (List.reverse_eq_nil_iff.mp hh) hb
    | y :: r => exact ⟨y, r, rfl⟩
  have hwn : w n = r := by unfold w; rw [hr]; rfl
  unfold w
  rw [Nat.bit0_bits n (by omega), List.reverse_cons, hr]
  simp [hwn]

lemma w_two_mul_add_one (n : ℕ) (hn : 1 ≤ n) : w (2 * n + 1) = w n ++ [true] := by
  have hb : Nat.bits n ≠ [] := bits_ne_nil n hn
  obtain ⟨y, r, hr⟩ : ∃ y r, (Nat.bits n).reverse = y :: r := by
    match hh : (Nat.bits n).reverse with
    | [] => exact absurd (List.reverse_eq_nil_iff.mp hh) hb
    | y :: r => exact ⟨y, r, rfl⟩
  have hwn : w n = r := by unfold w; rw [hr]; rfl
  unfold w
  rw [Nat.bit1_bits n, List.reverse_cons, hr]
  simp [hwn]

lemma w_length (n : ℕ) (hn : 1 ≤ n) : (w n).length = n.size - 1 := by
  have hb := bits_ne_nil n hn
  have hpos : 0 < (Nat.bits n).length := by
    match hh : Nat.bits n with
    | [] => exact absurd hh hb
    | x :: t => simp
  unfold w
  rw [List.length_tail, List.length_reverse, Nat.size_eq_bits_len]

lemma w_length_add (n : ℕ) (hn : 1 ≤ n) : (w n).length + 1 = n.size := by
  have := w_length n hn
  have hpos : 0 < n.size := Nat.size_pos.mpr (by omega)
  omega

lemma w_length_lt (n : ℕ) (hn : 1 ≤ n) : (w n).length < n.size := by
  have := w_length_add n hn
  omega

/-- `val` of the word of `n` is `n` without its leading binary digit. -/
lemma val_w (n : ℕ) (hn : 1 ≤ n) : val (w n) = n - 2 ^ (w n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [w, val]
    · rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hn2 : n = 2 * j := by omega
        subst hn2
        have hj1 : 1 ≤ j := by omega
        rw [w_two_mul j hj1, val_append_single, ih j (by omega) hj1,
          List.length_append, List.length_singleton]
        rw [show (false : Bool).toNat = 0 from rfl, Nat.add_zero]
        have h2 : 2 ^ (w j).length ≤ j := Nat.lt_size.mp (w_length_lt j hj1)
        rw [pow_succ]
        omega
      · have hn2 : n = 2 * j + 1 := by omega
        subst hn2
        have hj1 : 1 ≤ j := by omega
        rw [w_two_mul_add_one j hj1, val_append_single, ih j (by omega) hj1,
          List.length_append, List.length_singleton]
        rw [show (true : Bool).toNat = 1 from rfl]
        have h2 : 2 ^ (w j).length ≤ j := Nat.lt_size.mp (w_length_lt j hj1)
        rw [pow_succ]
        omega

/-! ### The value of `b` from its word -/

/-- The value of `b` on a word: `2^(balance)` if the word is a ballot word, `0` otherwise. -/
noncomputable def ev (l : List Bool) : ℕ :=
  open Classical in if isBal l then 2 ^ (l.count false - l.count true) else 0

lemma ev_nil : ev [] = 1 := by
  simp [ev, isBal, bal]

lemma ev_append_false (l : List Bool) : ev (l ++ [false]) = 2 * ev l := by
  unfold ev
  by_cases h : isBal l
  · rw [if_pos ((isBal_append_false l).mpr h), if_pos h]
    have hc : l.count true ≤ l.count false := count_ge h
    have e1 : (l ++ [false]).count false = l.count false + 1 := by simp
    have e2 : (l ++ [false]).count true = l.count true := by simp
    rw [e1, e2]
    have hsub : l.count false + 1 - l.count true = (l.count false - l.count true) + 1 := by
      omega
    rw [hsub, pow_succ]
    ring
  · have h2 : ¬ isBal (l ++ [false]) := fun hh => h ((isBal_append_false l).mp hh)
    rw [if_neg h2, if_neg h]

lemma ev_append_true (l : List Bool) : ev (l ++ [true]) = ev l / 2 := by
  unfold ev
  by_cases h : isBal l
  · by_cases hb : 1 ≤ bal l
    · rw [if_pos ((isBal_append_true l).mpr ⟨h, hb⟩), if_pos h]
      have hc : l.count true + 1 ≤ l.count false := by
        simp only [bal] at hb
        omega
      have e1 : (l ++ [true]).count false = l.count false := by simp
      have e2 : (l ++ [true]).count true = l.count true + 1 := by simp
      rw [e1, e2]
      have hsub : l.count false - (l.count true + 1) = l.count false - l.count true - 1 := by
        omega
      rw [hsub]
      have hk : 1 ≤ l.count false - l.count true := by omega
      have hpow : 2 ^ (l.count false - l.count true)
          = 2 ^ (l.count false - l.count true - 1) * 2 := by
        conv_lhs =>
          rw [show l.count false - l.count true = (l.count false - l.count true - 1) + 1 by omega]
        rw [pow_succ]
      rw [hpow, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
    · have h2 : ¬ isBal (l ++ [true]) := fun hh => hb ((isBal_append_true l).mp hh).2
      rw [if_neg h2, if_pos h]
      have hb0 : bal l = 0 := by
        have := isBal_bal_nonneg h
        linarith
      have hk : l.count false - l.count true = 0 := by
        simp only [bal] at hb0
        omega
      rw [hk]
      simp
  · have h2 : ¬ isBal (l ++ [true]) := fun hh => h ((isBal_append_true l).mp hh).1
    rw [if_neg h2, if_neg h]

lemma b_eq_ev (n : ℕ) (hn : 1 ≤ n) : b n = ev (w n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [b.eq_2, w, ev_nil]
    · rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hn2 : n = 2 * j := by omega
        subst hn2
        have hj1 : 1 ≤ j := by omega
        rw [b_two_mul j hj1, ih j (by omega) hj1, ← ev_append_false, w_two_mul j hj1]
      · have hn2 : n = 2 * j + 1 := by omega
        subst hn2
        have hj1 : 1 ≤ j := by omega
        rw [b_two_mul_add_one j hj1, ih j (by omega) hj1, ← ev_append_true,
          w_two_mul_add_one j hj1]

lemma b_eq_zero_iff (n : ℕ) (hn : 1 ≤ n) : b n = 0 ↔ ¬ isBal (w n) := by
  rw [b_eq_ev n hn, ev]
  by_cases h : isBal (w n)
  · simp [h]
  · simp [h]

lemma size_two_pow_add (k r : ℕ) (hr : r < 2 ^ k) : (2 ^ k + r).size = k + 1 := by
  apply le_antisymm
  · have hlt : 2 ^ k + r < 2 ^ (k + 1) := by
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    exact (Nat.size_le (m := 2 ^ k + r) (n := k + 1)).mpr hlt
  · have hle : 2 ^ k ≤ 2 ^ k + r := Nat.le_add_right _ _
    have := (Nat.lt_size (m := k) (n := 2 ^ k + r)).mpr hle
    omega

lemma w_length_level (k r : ℕ) (hr : r < 2 ^ k) : (w (2 ^ k + r)).length = k := by
  have h1 : 1 ≤ 2 ^ k + r := by
    have h2 : 0 < 2 ^ k := by positivity
    omega
  rw [w_length _ h1, size_two_pow_add k r hr]
  omega

lemma val_w_level (k r : ℕ) (hr : r < 2 ^ k) : val (w (2 ^ k + r)) = r := by
  have h1 : 1 ≤ 2 ^ k + r := by
    have h2 : 0 < 2 ^ k := by positivity
    omega
  rw [val_w _ h1, w_length_level k r hr]
  omega

/-- A word of length `k` is the word of the number `2^k + val w`. -/
lemma w_val_eq (k : ℕ) (l : List Bool) (hl : l.length = k) : w (2 ^ k + val l) = l := by
  have hv : val l < 2 ^ k := by
    rw [← hl]
    exact val_lt
  refine val_inj ?_ ?_
  · rw [w_length_level k (val l) hv, hl]
  · rw [val_w_level k (val l) hv]

def isDyck (l : List Bool) : Prop := isBal l ∧ bal l = 0

lemma bal_append_replicate_true (l : List Bool) (j : ℕ) :
    bal (l ++ List.replicate j true) = bal l - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc, bal_append_true, ih]
    push_cast
    ring

lemma isBal_append_replicate_false (l : List Bool) (j : ℕ) :
    isBal (l ++ List.replicate j false) ↔ isBal l := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc, isBal_append_false, ih]

lemma isBal_append_replicate_true (l : List Bool) (j : ℕ) :
    isBal (l ++ List.replicate j true) ↔ isBal l ∧ (j : ℤ) ≤ bal l := by
  induction j with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.cast_zero]
    constructor
    · exact fun h => ⟨h, isBal_bal_nonneg h⟩
    · exact fun h => h.1
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc, isBal_append_true, ih,
      bal_append_replicate_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      push_cast at h2 h3 ⊢
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · push_cast at h2 ⊢
        linarith
      · push_cast at h2 ⊢
        linarith

lemma val_append_replicate_false (l : List Bool) (j : ℕ) :
    val (l ++ List.replicate j false) = val l * 2 ^ j := by
  rw [val_append, val_replicate_false, add_zero, List.length_replicate]

lemma val_append_replicate_true (l : List Bool) (j : ℕ) :
    val (l ++ List.replicate j true) = val l * 2 ^ j + (2 ^ j - 1) := by
  rw [val_append, val_replicate_true, List.length_replicate]

lemma val_split_add_one (u : List Bool) (j : ℕ) :
    val (u ++ [false] ++ List.replicate j true) + 1
      = val (u ++ [true] ++ List.replicate j false) := by
  rw [val_append_replicate_true, val_append_replicate_false, val_append_single, val_append_single]
  rw [show (false : Bool).toNat = 0 from rfl, show (true : Bool).toNat = 1 from rfl]
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ j = c + 1 := ⟨2 ^ j - 1, by
    have : 0 < 2 ^ j := by positivity
    omega⟩
  rw [hc, Nat.add_sub_cancel]
  ring

/-- Every word that is not the all-`true` word ends in a `false` followed by `true`s. -/
lemma exists_split (w : List Bool) (h : w ≠ List.replicate w.length true) :
    ∃ (u : List Bool) (j : ℕ), w = u ++ [false] ++ List.replicate j true := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton v x ih =>
    by_cases hx : x = true
    · subst hx
      have hv : v ≠ List.replicate v.length true := by
        intro hv
        apply h
        rw [hv]
        simp only [List.length_append, List.length_singleton, List.length_replicate,
          List.replicate_succ']
      obtain ⟨u, j, hu⟩ := ih hv
      exact ⟨u, j + 1, by rw [hu, List.replicate_succ', List.append_assoc]⟩
    · have hx' : x = false := by cases x <;> simp_all
      subst hx'
      exact ⟨v, 0, by simp⟩


lemma ne_replicate_true_of_mem_false {l : List Bool} (h : false ∈ l) :
    l ≠ List.replicate l.length true := by
  intro hh
  rw [hh] at h
  simp at h

lemma val_eq_max_iff (w : List Bool) :
    val w = 2 ^ w.length - 1 ↔ w = List.replicate w.length true := by
  constructor
  · induction w with
    | nil => intro _; simp
    | cons x t ih =>
      intro h
      cases x with
      | false =>
        rw [val_cons_false] at h
        simp only [List.length_cons] at h
        have hlt : val t < 2 ^ t.length := val_lt
        have hpos : 0 < 2 ^ t.length := by positivity
        have hge : 2 ^ t.length ≤ 2 ^ (t.length + 1) - 1 := by
          rw [pow_succ]
          omega
        omega
      | true =>
        rw [val_cons_true] at h
        simp only [List.length_cons, pow_succ] at h
        have hpos : 0 < 2 ^ t.length := by positivity
        have ht : val t = 2 ^ t.length - 1 := by omega
        rw [ih ht]
        simp only [List.length_cons, List.length_replicate]
        rw [List.replicate_succ]
  · intro h
    rw [h, List.length_replicate]
    exact val_replicate_true w.length

/-- A start of a zero block, lying in level `k`, described by its offset `r` in `[0, 2^k)`. -/
def StartInLevel (k r : ℕ) : Prop :=
  1 ≤ r ∧ r < 2 ^ k ∧ isBal (w (2 ^ k + (r - 1))) ∧ ¬ isBal (w (2 ^ k + r))

lemma startInLevel_iff (k r : ℕ) :
    StartInLevel k r ↔ ∃ (u : List Bool) (j : ℕ), isDyck u ∧ j ≤ 1 ∧
      u.length + 1 + j = k ∧ r = val (u ++ [false] ++ List.replicate j true) + 1 := by
  constructor
  · rintro ⟨hr1, hrk, hb1, hb2⟩
    have hidx : 2 ^ k + (r - 1) = 2 ^ k + r - 1 := by omega
    have hr1' : r - 1 < 2 ^ k := by omega
    have hlen : (w (2 ^ k + (r - 1))).length = k := w_length_level k (r - 1) hr1'
    have hvalW : val (w (2 ^ k + (r - 1))) = r - 1 := val_w_level k (r - 1) hr1'
    have hne : w (2 ^ k + (r - 1)) ≠ List.replicate (w (2 ^ k + (r - 1))).length true := by
      intro hall
      have hmax : val (w (2 ^ k + (r - 1))) = 2 ^ k - 1 := by
        rw [hall, val_replicate_true, hlen]
      omega
    obtain ⟨u, j, huj⟩ := exists_split _ hne
    have hb1' : isBal (u ++ [false] ++ List.replicate j true) := by rwa [← huj]
    have hbal_u : isBal (u ++ [false]) := by
      rw [isBal_append_replicate_true] at hb1'
      exact hb1'.1
    have hj_bal : (j : ℤ) ≤ bal (u ++ [false]) := by
      rw [isBal_append_replicate_true] at hb1'
      exact hb1'.2
    have huu : isBal u := (isBal_append_false u).mp hbal_u
    have hlenu : u.length + 1 + j = k := by
      have h := hlen
      rw [huj] at h
      simp only [List.length_append, List.length_singleton, List.length_replicate] at h
      omega
    have hsucc : w (2 ^ k + r) = u ++ [true] ++ List.replicate j false := by
      have hval : val (u ++ [true] ++ List.replicate j false) = r := by
        rw [← val_split_add_one, ← huj, hvalW]
        omega
      rw [← hval]
      exact w_val_eq k _ (by
        simp only [List.length_append, List.length_singleton, List.length_replicate]
        omega)
    have hnb : ¬ isBal (u ++ [true] ++ List.replicate j false) := by rwa [← hsucc]
    rw [isBal_append_replicate_false, isBal_append_true] at hnb
    have hbalu : bal u = 0 := by
      have h1 := isBal_bal_nonneg huu
      by_contra hc
      have h2 : 1 ≤ bal u := by omega
      exact hnb ⟨huu, h2⟩
    have hjb : j ≤ 1 := by
      have hb2' : (j : ℤ) ≤ bal (u ++ [false]) := hj_bal
      rw [bal_append_false, hbalu] at hb2'
      have : (j : ℤ) ≤ 1 := by linarith
      omega
    have hvW : val (u ++ [false] ++ List.replicate j true) = r - 1 := by
      rw [← huj]
      exact hvalW
    exact ⟨u, j, ⟨huu, hbalu⟩, hjb, hlenu, by omega⟩
  · rintro ⟨u, j, ⟨hbal_u, hbal0⟩, hj1, hlenu, rfl⟩
    have hwordlen : (u ++ [false] ++ List.replicate j true).length = k := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
    have hvalW : val (u ++ [false] ++ List.replicate j true) = val u * 2 ^ (j + 1) + (2 ^ j - 1) := by
      rw [val_append_replicate_true, val_append_single]
      rw [show (false : Bool).toNat = 0 from rfl]
      rw [pow_succ]
      ring
    have hne : u ++ [false] ++ List.replicate j true ≠
        List.replicate (u ++ [false] ++ List.replicate j true).length true := by
      refine ne_replicate_true_of_mem_false ?_
      simp
    have hvalmax : val (u ++ [false] ++ List.replicate j true)
        < 2 ^ (u ++ [false] ++ List.replicate j true).length - 1 := by
      have hltv := val_lt (l := u ++ [false] ++ List.replicate j true)
      have hne' : val (u ++ [false] ++ List.replicate j true) ≠
          2 ^ (u ++ [false] ++ List.replicate j true).length - 1 := by
        intro h
        exact hne ((val_eq_max_iff _).mp h)
      omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hwordlen] at hvalmax
      omega
    · have hw : w (2 ^ k + (val (u ++ [false] ++ List.replicate j true) + 1 - 1))
          = u ++ [false] ++ List.replicate j true := by
        rw [show val (u ++ [false] ++ List.replicate j true) + 1 - 1
            = val (u ++ [false] ++ List.replicate j true) from by omega]
        exact w_val_eq k _ hwordlen
      rw [hw, isBal_append_replicate_true]
      refine ⟨(isBal_append_false u).mpr hbal_u, ?_⟩
      rw [bal_append_false, hbal0]
      push_cast
      omega
    · have hw : w (2 ^ k + (val (u ++ [false] ++ List.replicate j true) + 1))
          = u ++ [true] ++ List.replicate j false := by
        rw [val_split_add_one]
        exact w_val_eq k _ (by
          simp only [List.length_append, List.length_singleton, List.length_replicate]
          omega)
      rw [hw, isBal_append_replicate_false, isBal_append_true]
      push_cast
      rintro ⟨-, hc⟩
      rw [hbal0] at hc
      linarith


/-! ### Transport to Mathlib's `DyckWord` -/

def toSteps : List Bool → List DyckStep
  | [] => []
  | false :: t => DyckStep.U :: toSteps t
  | true :: t => DyckStep.D :: toSteps t

def ofSteps : List DyckStep → List Bool
  | [] => []
  | DyckStep.U :: t => false :: ofSteps t
  | DyckStep.D :: t => true :: ofSteps t

lemma ofSteps_toSteps (l : List Bool) : ofSteps (toSteps l) = l := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [toSteps, ofSteps, ih]

lemma toSteps_ofSteps (s : List DyckStep) : toSteps (ofSteps s) = s := by
  induction s with
  | nil => rfl
  | cons x t ih => cases x <;> simp [toSteps, ofSteps, ih]

lemma length_ofSteps (s : List DyckStep) : (ofSteps s).length = s.length := by
  induction s with
  | nil => rfl
  | cons x t ih => cases x <;> simp [ofSteps, ih]

lemma count_U_toSteps (l : List Bool) : (toSteps l).count DyckStep.U = l.count false := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [toSteps, ih]

lemma count_D_toSteps (l : List Bool) : (toSteps l).count DyckStep.D = l.count true := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [toSteps, ih]

lemma take_toSteps (l : List Bool) (i : ℕ) : (toSteps l).take i = toSteps (l.take i) := by
  induction l generalizing i with
  | nil => simp [toSteps]
  | cons x t ih =>
    cases x <;> cases i <;> simp [toSteps, ih]

lemma isBal_iff_prefix (l : List Bool) :
    isBal l ↔ ∀ i, ((toSteps l).take i).count DyckStep.D
      ≤ ((toSteps l).take i).count DyckStep.U := by
  constructor
  · intro h i
    rw [take_toSteps, count_D_toSteps, count_U_toSteps]
    by_cases hi : i ≤ l.length
    · have := h i hi
      simp only [bal] at this
      omega
    · have htake : l.take i = l := List.take_of_length_le (by omega)
      rw [htake]
      have := isBal_bal_nonneg h
      simp only [bal] at this
      omega
  · intro h i hi
    have hh := h i
    rw [take_toSteps, count_D_toSteps, count_U_toSteps] at hh
    simp only [bal]
    omega

lemma bal_eq_zero_iff (l : List Bool) :
    bal l = 0 ↔ (toSteps l).count DyckStep.U = (toSteps l).count DyckStep.D := by
  rw [count_U_toSteps, count_D_toSteps]
  simp only [bal]
  constructor <;> intro h <;> omega

lemma isDyck_iff (l : List Bool) :
    isDyck l ↔ (toSteps l).count DyckStep.U = (toSteps l).count DyckStep.D ∧
      ∀ i, ((toSteps l).take i).count DyckStep.D ≤ ((toSteps l).take i).count DyckStep.U := by
  unfold isDyck
  rw [bal_eq_zero_iff, isBal_iff_prefix]
  tauto

lemma isDyck_ofSteps (s : List DyckStep)
    (hcnt : s.count DyckStep.U = s.count DyckStep.D)
    (hpref : ∀ i, (s.take i).count DyckStep.D ≤ (s.take i).count DyckStep.U) :
    isDyck (ofSteps s) := by
  rw [isDyck_iff, toSteps_ofSteps]
  exact ⟨hcnt, hpref⟩

lemma even_length_of_isDyck {l : List Bool} (h : isDyck l) : l.length = 2 * l.count false := by
  have hbal := h.2
  simp only [bal] at hbal
  have h1 : l.count true = l.count false := by omega
  have h2 : l.length = l.count true + l.count false := by
    simpa using List.length_eq_count_true_add_count_false (l := l)
  omega

lemma even_of_isDyck {l : List Bool} (h : isDyck l) : ∃ m, l.length = 2 * m :=
  ⟨l.count false, even_length_of_isDyck h⟩


noncomputable def dyckEquiv (m : ℕ) :
    {l : List Bool // isDyck l ∧ l.length = 2 * m} ≃ {p : DyckWord // p.semilength = m} :=
  { toFun := fun x =>
      ⟨⟨toSteps x.1, ((isDyck_iff x.1).mp x.2.1).1, ((isDyck_iff x.1).mp x.2.1).2⟩, by
        simp only [DyckWord.semilength, count_U_toSteps]
        have h := even_length_of_isDyck x.2.1
        omega⟩
    invFun := fun p =>
      ⟨ofSteps p.1.toList,
        isDyck_ofSteps p.1.toList p.1.count_U_eq_count_D p.1.count_D_le_count_U, by
        rw [length_ofSteps, ← DyckWord.two_mul_semilength_eq_length, p.2]⟩
    left_inv := fun x => by
      apply Subtype.ext
      exact ofSteps_toSteps x.1
    right_inv := fun p => by
      apply Subtype.ext
      apply DyckWord.ext
      exact toSteps_ofSteps p.1.toList }

lemma card_dyckBool (m : ℕ) :
    Nat.card {l : List Bool // isDyck l ∧ l.length = 2 * m} = catalan m := by
  haveI : Fintype {l : List Bool // isDyck l ∧ l.length = 2 * m} :=
    Fintype.ofEquiv _ (dyckEquiv m).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (dyckEquiv m),
    DyckWord.card_dyckWord_semilength_eq_catalan]


/-! ### Counting the starts of one level -/

lemma count_false_replicate_true (j : ℕ) : (List.replicate j true).count false = 0 := by
  rw [List.count_replicate]
  simp

lemma count_true_replicate_true (j : ℕ) : (List.replicate j true).count true = j := by
  rw [List.count_replicate]
  simp

lemma count_word_split (u : List Bool) (j : ℕ) :
    (u ++ [false] ++ List.replicate j true).count false = u.count false + 1 := by
  rw [List.count_append, List.count_append]
  simp [count_false_replicate_true]

lemma count_word_split_true (u : List Bool) (j : ℕ) :
    (u ++ [false] ++ List.replicate j true).count true = u.count true + j := by
  rw [List.count_append, List.count_append]
  simp [count_true_replicate_true]

/-- Two descriptions of the same start give the same Dyck word. -/
lemma witness_u_eq {k r : ℕ} {u u' : List Bool} {j j' : ℕ}
    (hu : isDyck u) (hu' : isDyck u') (hj : j ≤ 1) (hj' : j' ≤ 1)
    (hlen : u.length + 1 + j = k) (hlen' : u'.length + 1 + j' = k)
    (hr : r = val (u ++ [false] ++ List.replicate j true) + 1)
    (hr' : r = val (u' ++ [false] ++ List.replicate j' true) + 1) : u = u' := by
  have hval : val (u ++ [false] ++ List.replicate j true)
      = val (u' ++ [false] ++ List.replicate j' true) := by omega
  have hlenw : (u ++ [false] ++ List.replicate j true).length = k := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega
  have hlenw' : (u' ++ [false] ++ List.replicate j' true).length = k := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega
  have hw : u ++ [false] ++ List.replicate j true
      = u' ++ [false] ++ List.replicate j' true :=
    val_inj (by rw [hlenw, hlenw']) hval
  have hbal := hu.2
  have hbal' := hu'.2
  simp only [bal] at hbal hbal'
  have hc1 := count_word_split u j
  have hc2 := count_word_split u' j'
  have hd1 := count_word_split_true u j
  have hd2 := count_word_split_true u' j'
  rw [hw] at hc1 hd1
  have hcl : u.count false = u'.count false := by omega
  have hjl : j = j' := by omega
  have hlenu : u.length = u'.length := by
    have e1 := even_length_of_isDyck hu
    have e2 := even_length_of_isDyck hu'
    omega
  have htake : List.take u'.length (u' ++ [false] ++ List.replicate j' true) = u' := by
    rw [List.take_append_of_le_length (by simp : u'.length ≤ (u' ++ [false]).length),
      List.take_append_of_le_length (le_refl _), List.take_length]
  have htake' : List.take u.length (u ++ [false] ++ List.replicate j true) = u := by
    rw [List.take_append_of_le_length (by simp : u.length ≤ (u ++ [false]).length),
      List.take_append_of_le_length (le_refl _), List.take_length]
  rw [← htake', hw, hlenu, htake]

/-- Offsets of the starts of zero blocks that lie in level `k`. -/
noncomputable def sLevel (k : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun r => StartInLevel k r) (Classical.decPred _) (Finset.range (2 ^ k))

lemma mem_sLevel {k r : ℕ} : r ∈ sLevel k ↔ r < 2 ^ k ∧ StartInLevel k r := by
  simp only [sLevel, Finset.mem_filter, Finset.mem_range]

/-- The word of a start of level `k`, taken from the characterisation. -/
noncomputable def twU (k : ℕ) (x : {r : ℕ // r ∈ sLevel k}) : List Bool :=
  Classical.choose ((startInLevel_iff k x.1).mp (mem_sLevel.mp x.2).2)

noncomputable def twJ (k : ℕ) (x : {r : ℕ // r ∈ sLevel k}) : ℕ :=
  Classical.choose
    (Classical.choose_spec ((startInLevel_iff k x.1).mp (mem_sLevel.mp x.2).2))

lemma tw_spec (k : ℕ) (x : {r : ℕ // r ∈ sLevel k}) :
    isDyck (twU k x) ∧ twJ k x ≤ 1 ∧ (twU k x).length + 1 + twJ k x = k ∧
      x.1 = val (twU k x ++ [false] ++ List.replicate (twJ k x) true) + 1 :=
  Classical.choose_spec
    (Classical.choose_spec ((startInLevel_iff k x.1).mp (mem_sLevel.mp x.2).2))

noncomputable def toWord (k : ℕ) (x : {r : ℕ // r ∈ sLevel k}) :
    {u : List Bool // isDyck u ∧ u.length = 2 * ((k - 1) / 2)} :=
  ⟨twU k x, (tw_spec k x).1, by
    obtain ⟨m, hm⟩ := even_of_isDyck (tw_spec k x).1
    have hlen := (tw_spec k x).2.2.1
    have hj := (tw_spec k x).2.1
    have hj' : twJ k x = 0 ∨ twJ k x = 1 := by omega
    rcases hj' with h0 | h1
    · have hk : k - 1 = 2 * m := by omega
      rw [hk]
      omega
    · have hk : k - 1 = 2 * m + 1 := by omega
      rw [hk]
      omega⟩

noncomputable def fromWord (k : ℕ) (hk : 1 ≤ k)
    (u : {u : List Bool // isDyck u ∧ u.length = 2 * ((k - 1) / 2)}) :
    {r : ℕ // r ∈ sLevel k} :=
  ⟨val (u.1 ++ [false] ++ List.replicate (k - 1 - u.1.length) true) + 1, by
    have hsplit : (k - 1) / 2 * 2 + (k - 1) % 2 = k - 1 := Nat.div_add_mod' (k - 1) 2
    have hlen : u.1.length = 2 * ((k - 1) / 2) := u.2.2
    have hmod : (k - 1) % 2 ≤ 1 := by
      have hlt := Nat.mod_lt (k - 1) (by norm_num : 0 < 2)
      omega
    have hjle : k - 1 - u.1.length ≤ 1 := by omega
    have hlen2 : u.1.length + 1 + (k - 1 - u.1.length) = k := by
      have hle : u.1.length ≤ k - 1 := by omega
      have h1 : u.1.length + (k - 1 - u.1.length) = k - 1 := Nat.add_sub_of_le hle
      omega
    have hs : StartInLevel k (val (u.1 ++ [false] ++ List.replicate (k - 1 - u.1.length) true) + 1) :=
      (startInLevel_iff k _).mpr ⟨u.1, k - 1 - u.1.length, u.2.1, hjle, hlen2, rfl⟩
    exact mem_sLevel.mpr ⟨hs.2.1, hs⟩⟩

lemma fromWord_toWord (k : ℕ) (hk : 1 ≤ k) (x : {r : ℕ // r ∈ sLevel k}) :
    fromWord k hk (toWord k x) = x := by
  apply Subtype.ext
  show val (twU k x ++ [false] ++ List.replicate (k - 1 - (twU k x).length) true) + 1 = x.1
  have hlen := (tw_spec k x).2.2.1
  have hr := (tw_spec k x).2.2.2
  have hjeq : k - 1 - (twU k x).length = twJ k x := by omega
  rw [hjeq, ← hr]

lemma toWord_fromWord (k : ℕ) (hk : 1 ≤ k)
    (u : {u : List Bool // isDyck u ∧ u.length = 2 * ((k - 1) / 2)}) :
    toWord k (fromWord k hk u) = u := by
  apply Subtype.ext
  show twU k (fromWord k hk u) = u.1
  have hspec := tw_spec k (fromWord k hk u)
  have hsplit : (k - 1) / 2 * 2 + (k - 1) % 2 = k - 1 := Nat.div_add_mod' (k - 1) 2
  have hlen : u.1.length = 2 * ((k - 1) / 2) := u.2.2
  have hmod : (k - 1) % 2 ≤ 1 := by
    have hlt := Nat.mod_lt (k - 1) (by norm_num : 0 < 2)
    omega
  have hjle : k - 1 - u.1.length ≤ 1 := by omega
  have hlen2 : u.1.length + 1 + (k - 1 - u.1.length) = k := by
    have hle : u.1.length ≤ k - 1 := by omega
    have h1 : u.1.length + (k - 1 - u.1.length) = k - 1 := Nat.add_sub_of_le hle
    omega
  exact (witness_u_eq (u := u.1) (u' := twU k (fromWord k hk u))
    (j := k - 1 - u.1.length) (j' := twJ k (fromWord k hk u))
    u.2.1 hspec.1 hjle hspec.2.1 hlen2 hspec.2.2.1 rfl hspec.2.2.2).symm

noncomputable def levelEquiv (k : ℕ) (hk : 1 ≤ k) :
    {r : ℕ // r ∈ sLevel k} ≃ {u : List Bool // isDyck u ∧ u.length = 2 * ((k - 1) / 2)} :=
  { toFun := toWord k
    invFun := fromWord k hk
    left_inv := fromWord_toWord k hk
    right_inv := toWord_fromWord k hk }

lemma card_sLevel (k : ℕ) (hk : 1 ≤ k) : (sLevel k).card = catalan ((k - 1) / 2) := by
  haveI : Fintype {u : List Bool // isDyck u ∧ u.length = 2 * ((k - 1) / 2)} :=
    Fintype.ofEquiv {r : ℕ // r ∈ sLevel k} (levelEquiv k hk)
  rw [← Fintype.card_coe (sLevel k), Fintype.card_congr (levelEquiv k hk),
    ← Nat.card_eq_fintype_card]
  exact card_dyckBool ((k - 1) / 2)


/-! ### The alternating word and the largest ballot word -/

/-- The alternating word of length `n`, starting with `false`. -/
def alt : ℕ → List Bool
  | 0 => []
  | n + 1 => alt n ++ [if n % 2 = 0 then false else true]

lemma length_alt (n : ℕ) : (alt n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [alt, List.length_append, List.length_singleton, ih]

lemma bal_cons_false (l : List Bool) : bal (false :: l) = bal l + 1 := by
  have h1 : (false :: l).count false = l.count false + 1 := by simp
  have h2 : (false :: l).count true = l.count true := by simp
  unfold bal
  rw [h1, h2]
  push_cast
  ring

lemma bal_cons_true (l : List Bool) : bal (true :: l) = bal l - 1 := by
  have h1 : (true :: l).count false = l.count false := by simp
  have h2 : (true :: l).count true = l.count true + 1 := by simp
  unfold bal
  rw [h1, h2]
  push_cast
  ring

lemma val_alt_succ (n : ℕ) :
    val (alt (n + 1)) = 2 * val (alt n) + (if n % 2 = 0 then 0 else 1) := by
  rw [alt, val_append_single]
  split_ifs with h
  · rfl
  · rfl

lemma bal_alt_succ (n : ℕ) :
    bal (alt (n + 1)) = bal (alt n) + (if n % 2 = 0 then (1 : ℤ) else -1) := by
  rw [alt]
  split_ifs with h
  · rw [bal_append_false]
  · rw [bal_append_true]
    ring

lemma bal_alt (n : ℕ) : bal (alt n) = if n % 2 = 0 then (0 : ℤ) else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bal_alt_succ, ih]
    by_cases h : n % 2 = 0
    · have h2 : ¬ (n + 1) % 2 = 0 := by omega
      rw [if_pos h, if_pos h, if_neg h2]
      norm_num
    · have h2 : (n + 1) % 2 = 0 := by omega
      rw [if_neg h, if_neg h, if_pos h2]
      norm_num

lemma isBal_alt (n : ℕ) : isBal (alt n) := by
  induction n with
  | zero => exact isBal_nil
  | succ n ih =>
    rw [alt]
    split_ifs with h
    · rw [isBal_append_false]
      exact ih
    · rw [isBal_append_true]
      refine ⟨ih, ?_⟩
      have hb : bal (alt n) = 1 := by
        rw [bal_alt]
        exact if_neg h
      rw [hb]

/-- Three times the value of the alternating word, plus a parity term, is a power of two. -/
lemma alt_three (n : ℕ) :
    3 * val (alt n) + (if n % 2 = 0 then 1 else 2) = 2 ^ n := by
  induction n with
  | zero => simp [alt, val]
  | succ n ih =>
    have h := val_alt_succ n
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    by_cases hc : n % 2 = 0
    · have hc2 : ¬ (n + 1) % 2 = 0 := by omega
      rw [if_pos hc] at ih
      rw [if_pos hc] at h
      rw [if_neg hc2]
      rw [h]
      omega
    · have hc2 : (n + 1) % 2 = 0 := by omega
      rw [if_neg hc] at ih
      rw [if_neg hc] at h
      rw [if_pos hc2]
      rw [h]
      omega

/-- The deficit of the alternating word: `2^m - 1 - val (alt m)`. -/
def DA (m : ℕ) : ℕ := 2 ^ m - 1 - val (alt m)

lemma DA_zero : DA 0 = 0 := by
  simp [DA]

lemma DA_one : DA 1 = 1 := by
  simp [DA, alt, val]

lemma DA_step (m : ℕ) (hm : 2 ≤ m) : DA m = DA (m - 2) + 2 ^ (m - 1) := by
  have h1 := alt_three m
  have h2 := alt_three (m - 2)
  have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have h : m = (m - 2) + 2 := by omega
    nth_rw 1 [h]
    rw [pow_add]
    ring
  have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have h : m - 1 = (m - 2) + 1 := by omega
    nth_rw 1 [h]
    rw [pow_succ]
    ring
  have hval : val (alt m) < 2 ^ m := by
    have hh := val_lt (l := alt m)
    rwa [length_alt] at hh
  have hval2 : val (alt (m - 2)) < 2 ^ (m - 2) := by
    have hh := val_lt (l := alt (m - 2))
    rwa [length_alt] at hh
  by_cases hc : m % 2 = 0
  · have hc2 : (m - 2) % 2 = 0 := by omega
    rw [if_pos hc] at h1
    rw [if_pos hc2] at h2
    unfold DA
    rw [hpow, hpow2]
    omega
  · have hc2 : ¬ (m - 2) % 2 = 0 := by omega
    rw [if_neg hc] at h1
    rw [if_neg hc2] at h2
    unfold DA
    rw [hpow, hpow2]
    omega

lemma DA_le_self (m : ℕ) : DA m ≤ 2 ^ m := by
  unfold DA
  have h := val_lt (l := alt m)
  rw [length_alt] at h
  omega

/-- The deficit bound: a word of length `n` whose prefixes never drop below `-c` has value at
most `2^n - 1 - DA (n - c)`. -/
lemma deficit (c : ℕ) (w : List Bool)
    (h : ∀ i, i ≤ w.length → -((c : ℤ)) ≤ bal (w.take i)) :
    val w + DA (w.length - c) + 1 ≤ 2 ^ w.length := by
  induction w generalizing c with
  | nil => simp [DA, val_nil]
  | cons x t ih =>
    cases x with
    | false =>
      have ht : ∀ i, i ≤ t.length → -(((c + 1) : ℤ)) ≤ bal (t.take i) := by
        intro i hi
        have hh := h (i + 1) (by simp; omega)
        rw [List.take_succ_cons, bal_cons_false] at hh
        push_cast at hh ⊢
        linarith
      have h1 := ih (c + 1) ht
      rw [show t.length - (c + 1) = t.length - 1 - c from by omega] at h1
      have hlen : (false :: t).length = t.length + 1 := rfl
      rw [hlen, val_cons_false]
      rw [show 2 ^ (t.length + 1) = 2 * 2 ^ t.length from by rw [pow_succ]; ring]
      by_cases hc : c + 1 ≤ t.length
      · have hstep := DA_step (t.length + 1 - c) (by omega)
        have he : t.length + 1 - c - 2 = t.length - 1 - c := by omega
        rw [he] at hstep
        have hp : 2 ^ (t.length + 1 - c - 1) ≤ 2 ^ t.length := by
          apply Nat.pow_le_pow_right (by norm_num)
          omega
        omega
      · have hsmall : t.length + 1 - c ≤ 1 := by omega
        have hDA : DA (t.length + 1 - c) ≤ 1 := by
          have h01 : t.length + 1 - c = 0 ∨ t.length + 1 - c = 1 := by omega
          rcases h01 with h0 | h1'
          · rw [h0, DA_zero]
            norm_num
          · rw [h1', DA_one]
        have hpow : 1 ≤ 2 ^ t.length := by
          have := Nat.one_le_pow t.length 2 (by norm_num)
          simpa using this
        omega
    | true =>
      have hc : 1 ≤ c := by
        have hh := h 1 (by simp)
        rw [List.take_succ_cons, List.take_zero, bal_cons_true] at hh
        simp [bal] at hh
        push_cast at hh
        linarith
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have ht : ∀ i, i ≤ t.length → -((c' : ℤ)) ≤ bal (t.take i) := by
        intro i hi
        have hh := h (i + 1) (by simp; omega)
        rw [List.take_succ_cons, bal_cons_true] at hh
        push_cast at hh ⊢
        linarith
      have h1 := ih c' ht
      have hlen : (true :: t).length = t.length + 1 := rfl
      rw [hlen, val_cons_true]
      rw [show 2 ^ (t.length + 1) = 2 * 2 ^ t.length from by rw [pow_succ]; ring]
      have hidx : t.length + 1 - (c' + 1) = t.length - c' := by omega
      rw [hidx]
      omega

/-- Ballot words of a fixed length have value at most that of the alternating word. -/
lemma val_le_alt {k : ℕ} {w : List Bool} (hlen : w.length = k) (hbal : isBal w) :
    val w ≤ val (alt k) := by
  have h0 : ∀ i, i ≤ w.length → -(((0 : ℕ) : ℤ)) ≤ bal (w.take i) := by
    intro i hi
    have hh := hbal i hi
    push_cast
    linarith
  have h := deficit 0 w h0
  rw [Nat.sub_zero] at h
  have hlt := val_lt (l := alt k)
  rw [length_alt] at hlt
  have hk : w.length = k := hlen
  rw [hk] at h
  have hDA : DA k ≤ 2 ^ k := DA_le_self k
  have halt : val (alt k) = 2 ^ k - 1 - DA k := by
    unfold DA
    omega
  rw [halt]
  omega

/-! ### The last zero block of a level -/

lemma three_div_helper (a : ℕ) : a / 3 + a = 4 * a / 3 := by
  have ha : a / 3 * 3 + a % 3 = a := Nat.div_add_mod' a 3
  have hr : a % 3 < 3 := Nat.mod_lt a (by norm_num)
  interval_cases h : (a % 3) <;> omega

lemma DA_eq (m : ℕ) : DA m = 2 ^ (m + 1) / 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [DA_zero]; norm_num
      · rw [DA_one]; norm_num
    · have hstep := DA_step m h
      have hprev := ih (m - 2) (by omega)
      rw [hstep, hprev]
      have e1 : m - 2 + 1 = m - 1 := by omega
      rw [e1]
      have e2 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
        have hh : m + 1 = (m - 1) + 2 := by omega
        nth_rw 1 [hh]
        rw [pow_add]
        ring
      rw [e2]
      exact three_div_helper _

lemma DA_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ DA k := by
  rw [DA_eq]
  have h : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := by
          apply Nat.pow_le_pow_right (by norm_num)
          omega
  omega

lemma val_alt_add_DA (k : ℕ) (hk : 1 ≤ k) : val (alt k) + DA k = 2 ^ k - 1 := by
  unfold DA
  have h := val_lt (l := alt k)
  rw [length_alt] at h
  omega

lemma val_alt_lt (k : ℕ) (hk : 1 ≤ k) : val (alt k) + 1 < 2 ^ k := by
  have hDA := DA_pos k hk
  have hadd := val_alt_add_DA k hk
  omega

lemma w_two_pow (m : ℕ) : w (2 ^ m) = List.replicate m false := by
  induction m with
  | zero => simp [w]
  | succ m ih =>
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [hp]
    have h1 : 1 ≤ 2 ^ m := by
      have h2 : 0 < 2 ^ m := by positivity
      omega
    rw [w_two_mul (2 ^ m) h1, ih, List.replicate_succ']

lemma isBal_replicate_false (m : ℕ) : isBal (List.replicate m false) := by
  induction m with
  | zero => simpa using isBal_nil
  | succ m ih =>
    rw [List.replicate_succ']
    exact (isBal_append_false _).mpr ih

lemma b_two_pow_ne (m : ℕ) : b (2 ^ m) ≠ 0 := by
  have h1 : 1 ≤ 2 ^ m := by
    have h2 : 0 < 2 ^ m := by positivity
    omega
  intro h0
  rw [b_eq_zero_iff _ h1] at h0
  rw [w_two_pow] at h0
  exact h0 (isBal_replicate_false m)

/-- In a level, every offset above `val (alt k)` gives a zero. -/
lemma b_level_zero (k r : ℕ) (hr : val (alt k) < r) (hr2 : r < 2 ^ k) :
    b (2 ^ k + r) = 0 := by
  have h1 : 1 ≤ 2 ^ k + r := by
    have h2 : 0 < 2 ^ k := by positivity
    omega
  rw [b_eq_zero_iff _ h1]
  intro hbal
  have hlen : (w (2 ^ k + r)).length = k := w_length_level k r hr2
  have hval : val (w (2 ^ k + r)) = r := val_w_level k r hr2
  have := val_le_alt hlen hbal
  rw [hval] at this
  omega

/-- The alternating word itself is a ballot word, so its position is not a zero. -/
lemma b_alt_ne (k : ℕ) : b (2 ^ k + val (alt k)) ≠ 0 := by
  have h1 : 1 ≤ 2 ^ k + val (alt k) := by
    have h2 : 0 < 2 ^ k := by positivity
    omega
  intro h0
  rw [b_eq_zero_iff _ h1] at h0
  have hlt : val (alt k) < 2 ^ k := by
    have hh := val_lt (l := alt k)
    rwa [length_alt] at hh
  have hw : w (2 ^ k + val (alt k)) = alt k := w_val_eq k (alt k) (length_alt k)
  rw [hw] at h0
  exact h0 (isBal_alt k)

lemma last_start_isStart (k : ℕ) (hk : 1 ≤ k) : IsStart (2 ^ k + val (alt k) + 1) := by
  have hlt : val (alt k) < 2 ^ k := by
    have hh := val_lt (l := alt k)
    rwa [length_alt] at hh
  have hlt' := val_alt_lt k hk
  have h1 : val (alt k) < val (alt k) + 1 := by omega
  have h2 : val (alt k) + 1 < 2 ^ k := hlt'
  constructor
  · exact b_level_zero k (val (alt k) + 1) h1 h2
  · right
    have hne : 2 ^ k + val (alt k) + 1 - 1 = 2 ^ k + val (alt k) := by omega
    rw [hne]
    exact b_alt_ne k

/-- The last block of level `k` has length `2^(k+1)/3`. -/
lemma last_block_len (k : ℕ) (hk : 1 ≤ k) :
    ∀ i, i < 2 ^ (k + 1) / 3 → b (2 ^ k + val (alt k) + 1 + i) = 0 := by
  intro i hi
  have hlt : val (alt k) < 2 ^ k := by
    have hh := val_lt (l := alt k)
    rwa [length_alt] at hh
  have hDA : DA k = 2 ^ (k + 1) / 3 := DA_eq k
  have hDAle : DA k ≤ 2 ^ k := DA_le_self k
  have hr : val (alt k) < val (alt k) + 1 + i := by omega
  have hr2 : val (alt k) + 1 + i < 2 ^ k := by
    unfold DA at hDA
    omega
  have hidx : 2 ^ k + val (alt k) + 1 + i = 2 ^ k + (val (alt k) + 1 + i) := by omega
  rw [hidx]
  exact b_level_zero k _ hr hr2

lemma last_block_end (k : ℕ) (hk : 1 ≤ k) :
    b (2 ^ k + val (alt k) + 1 + 2 ^ (k + 1) / 3) ≠ 0 := by
  have hlt : val (alt k) < 2 ^ k := by
    have hh := val_lt (l := alt k)
    rwa [length_alt] at hh
  have hDA : DA k = 2 ^ (k + 1) / 3 := DA_eq k
  have hidx : 2 ^ k + val (alt k) + 1 + 2 ^ (k + 1) / 3 = 2 ^ (k + 1) := by
    unfold DA at hDA
    omega
  rw [hidx]
  exact b_two_pow_ne (k + 1)


/-! ### Counting the starts below a point -/

lemma isStart_iff_startInLevel (K r : ℕ) (hr : 1 ≤ r) (hrK : r < 2 ^ K) :
    IsStart (2 ^ K + r) ↔ StartInLevel K r := by
  have h1 : 1 ≤ 2 ^ K + r := by
    have h2 : 0 < 2 ^ K := by positivity
    omega
  have hpos : 0 < 2 ^ K := by positivity
  have hne : 2 ^ K + r ≠ 1 := by omega
  have hsub : 2 ^ K + r - 1 = 2 ^ K + (r - 1) := by omega
  have hprev : 1 ≤ 2 ^ K + (r - 1) := by omega
  unfold IsStart StartInLevel
  rw [b_eq_zero_iff _ h1, hsub]
  constructor
  · rintro ⟨h0, h1' | h1'⟩
    · exact absurd h1' hne
    · refine ⟨hr, hrK, ?_, h0⟩
      by_contra hc
      exact h1' ((b_eq_zero_iff _ hprev).mpr hc)
  · rintro ⟨-, -, h2', h3'⟩
    refine ⟨h3', Or.inr ?_⟩
    intro hb
    exact ((b_eq_zero_iff _ hprev).mp hb) h2'

lemma StartInLevel.decomp {k r : ℕ} (h : StartInLevel k r) :
    ∃ (u : List Bool) (j : ℕ), isDyck u ∧ j ≤ 1 ∧ u.length + 1 + j = k ∧
      r = val (u ++ [false] ++ List.replicate j true) + 1 :=
  (startInLevel_iff k r).mp h

lemma sLevel_le_max (k : ℕ) (hk : 1 ≤ k) {r : ℕ} (hr : r ∈ sLevel k) :
    r ≤ val (alt k) + 1 := by
  have hSL : StartInLevel k r := (mem_sLevel.mp hr).2
  obtain ⟨u, j, hu, hj, hlen, hr'⟩ := StartInLevel.decomp hSL
  have hlenw : (u ++ [false] ++ List.replicate j true).length = k := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega
  have hbal : isBal (u ++ [false] ++ List.replicate j true) := by
    rw [isBal_append_replicate_true]
    refine ⟨(isBal_append_false u).mpr hu.1, ?_⟩
    rw [bal_append_false, hu.2]
    push_cast
    omega
  have hle := val_le_alt hlenw hbal
  omega

/-- All starts of level `K` sit in `[2^K, 2^(K+1))`, as the image of `sLevel K`. -/
lemma startsBelow_union (K : ℕ) :
    startsBelow (2 ^ (K + 1)) = startsBelow (2 ^ K) ∪ (sLevel K).image (fun r => 2 ^ K + r) := by
  ext t
  simp only [startsBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨ht, hs⟩
    rcases Nat.lt_or_ge t (2 ^ K) with h | h
    · exact Or.inl ⟨h, hs⟩
    · right
      refine ⟨t - 2 ^ K, ?_, by omega⟩
      have hx1 : 1 ≤ t - 2 ^ K := by
        rcases Nat.eq_or_lt_of_le h with he | hlt
        · exfalso
          have : t = 2 ^ K := he.symm
          rw [this] at hs
          exact b_two_pow_ne K hs.1
        · omega
      have hx2 : t - 2 ^ K < 2 ^ K := by omega
      have hstep : 2 ^ K + (t - 2 ^ K) = t := by omega
      have hiff := isStart_iff_startInLevel K (t - 2 ^ K) hx1 hx2
      rw [hstep] at hiff
      exact mem_sLevel.mpr ⟨hx2, hiff.mp hs⟩
  · rintro (⟨ht, hs⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨by omega, hs⟩
    · have hSL : StartInLevel K r := (mem_sLevel.mp hr).2
      have hr1 : 1 ≤ r := hSL.1
      have hrK : r < 2 ^ K := hSL.2.1
      exact ⟨by omega, (isStart_iff_startInLevel K r hr1 hrK).mpr hSL⟩

lemma card_startsBelow_succ (K : ℕ) :
    (startsBelow (2 ^ (K + 1))).card = (startsBelow (2 ^ K)).card + (sLevel K).card := by
  rw [startsBelow_union]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
  · rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [startsBelow, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht'
    omega

lemma c_succ (m : ℕ) : c (m + 1) = c m + catalan ((m + 1) / 2) := by
  unfold c
  rw [Finset.sum_range_succ]

lemma card_startsBelow_two_pow : ∀ (K : ℕ), 2 ≤ K → (startsBelow (2 ^ K)).card = c (K - 2) := by
  intro K
  induction K with
  | zero => omega
  | succ K ih =>
    intro hK
    rcases Nat.lt_or_ge K 2 with h | h
    · -- K = 0 or 1, so K + 1 = 2
      have hK2 : K = 1 := by omega
      subst hK2
      have h4 : startsBelow 4 = {3} := by
        ext t
        simp only [startsBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, IsStart]
        constructor
        · rintro ⟨ht, hb, h1 | h1⟩
          · rw [h1] at hb
            simp [b] at hb
          · interval_cases t
            · simp [b] at h1
            · simp [b] at hb
            · simp [b] at hb
            · rfl
        · rintro rfl
          exact ⟨by norm_num, by simp [b], Or.inr (by simp [b])⟩
      have hp4 : 2 ^ (1 + 1) = 4 := by norm_num
      rw [hp4, h4, show (2 : ℕ) - 2 = 0 from rfl, c]
      norm_num
    · have hK1 : 1 ≤ K := by omega
      rw [card_startsBelow_succ, ih h]
      rw [card_sLevel K hK1]
      have hc : c (K + 1 - 2) = c (K - 2) + catalan ((K - 1) / 2) := by
        have e : K + 1 - 2 = K - 2 + 1 := by omega
        rw [e, c_succ, show K - 2 + 1 = K - 1 from by omega]
      rw [hc]

/-- The starts below the last start of level `n` are all starts below level `n + 1` but one. -/
lemma card_below_last_start (n : ℕ) (hn : 1 ≤ n) :
    (startsBelow (2 ^ n + val (alt n) + 1)).card + 1 = c (n - 1) := by
  have hs : IsStart (2 ^ n + val (alt n) + 1) := last_start_isStart n hn
  have hsub : startsBelow (2 ^ (n + 1))
      = insert (2 ^ n + val (alt n) + 1) (startsBelow (2 ^ n + val (alt n) + 1)) := by
    apply Finset.Subset.antisymm
    · intro t ht
      simp only [startsBelow, Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨ht1, ht2⟩ := ht
      simp only [Finset.mem_insert, startsBelow, Finset.mem_filter, Finset.mem_range]
      rcases Nat.lt_or_ge t (2 ^ n) with h | h
      · right
        exact ⟨by omega, ht2⟩
      · have ht3 : t < 2 ^ (n + 1) := ht1
        have hx1 : 1 ≤ t - 2 ^ n := by
          rcases Nat.eq_or_lt_of_le h with he | hlt
          · exfalso
            rw [← he] at ht2
            exact b_two_pow_ne n ht2.1
          · omega
        have hx2 : t - 2 ^ n < 2 ^ n := by omega
        have hstep : 2 ^ n + (t - 2 ^ n) = t := by omega
        have hiff := isStart_iff_startInLevel n (t - 2 ^ n) hx1 hx2
        rw [hstep] at hiff
        have hmem : t - 2 ^ n ∈ sLevel n := mem_sLevel.mpr ⟨hx2, hiff.mp ht2⟩
        have hle := sLevel_le_max n hn hmem
        have hle' : t ≤ 2 ^ n + val (alt n) + 1 := by
          calc t = 2 ^ n + (t - 2 ^ n) := hstep.symm
            _ ≤ 2 ^ n + (val (alt n) + 1) := Nat.add_le_add_left hle _
            _ = 2 ^ n + val (alt n) + 1 := by ring
        rcases Nat.eq_or_lt_of_le hle' with heq | hlt'
        · exact Or.inl heq
        · exact Or.inr ⟨hlt', ht2⟩
    · have hltS : 2 ^ n + val (alt n) + 1 < 2 ^ (n + 1) := by
        have := val_alt_lt n hn
        have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
        omega
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simp only [startsBelow, Finset.mem_filter, Finset.mem_range]
        exact ⟨hltS, hs⟩
      · simp only [startsBelow, Finset.mem_filter, Finset.mem_range] at ht ⊢
        exact ⟨by omega, ht.2⟩
  have hnotmem : 2 ^ n + val (alt n) + 1 ∉ startsBelow (2 ^ n + val (alt n) + 1) := by
    simp only [startsBelow, Finset.mem_filter, Finset.mem_range, not_and]
    exact fun h => absurd h (by omega)
  have h1 : (startsBelow (2 ^ (n + 1))).card
      = (startsBelow (2 ^ n + val (alt n) + 1)).card + 1 := by
    rw [hsub, Finset.card_insert_of_notMem hnotmem]
  rw [← h1, card_startsBelow_two_pow (n + 1) (by omega)]
  have : n + 1 - 2 = n - 1 := by omega
  rw [this]

lemma IsBlockLen_unique {k L L' : ℕ} (h : IsBlockLen k L) (h' : IsBlockLen k L') : L = L' := by
  obtain ⟨s, hs, hk, hz, he⟩ := h
  obtain ⟨s', hs', hk', hz', he'⟩ := h'
  have hcard : (startsBelow s).card = (startsBelow s').card := by omega
  have hss : s = s' := by
    rcases Nat.lt_trichotomy s s' with hlt | heq | hgt
    · have hstrict : (startsBelow s).card < (startsBelow s').card := by
        have hsub : startsBelow s ⊆ startsBelow s' := by
          intro t ht
          simp only [startsBelow, Finset.mem_filter, Finset.mem_range] at ht ⊢
          exact ⟨by omega, ht.2⟩
        have hmem : s ∈ startsBelow s' := by
          simp only [startsBelow, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt, hs⟩
        have hnot : s ∉ startsBelow s := by
          simp only [startsBelow, Finset.mem_filter, Finset.mem_range]
          omega
        have hc : (insert s (startsBelow s)).card = (startsBelow s).card + 1 :=
          Finset.card_insert_of_notMem hnot
        have hsub2 : insert s (startsBelow s) ⊆ startsBelow s' := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | hh
          · exact hmem
          · exact hsub hh
        calc (startsBelow s).card < (insert s (startsBelow s)).card := by rw [hc]; omega
          _ ≤ (startsBelow s').card := Finset.card_le_card hsub2
      omega
    · exact heq
    · have hstrict : (startsBelow s').card < (startsBelow s).card := by
        have hsub : startsBelow s' ⊆ startsBelow s := by
          intro t ht
          simp only [startsBelow, Finset.mem_filter, Finset.mem_range] at ht ⊢
          exact ⟨by omega, ht.2⟩
        have hmem : s' ∈ startsBelow s := by
          simp only [startsBelow, Finset.mem_filter, Finset.mem_range]
          exact ⟨hgt, hs'⟩
        have hnot : s' ∉ startsBelow s' := by
          simp only [startsBelow, Finset.mem_filter, Finset.mem_range]
          omega
        have hc : (insert s' (startsBelow s')).card = (startsBelow s').card + 1 :=
          Finset.card_insert_of_notMem hnot
        have hsub2 : insert s' (startsBelow s') ⊆ startsBelow s := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | hh
          · exact hmem
          · exact hsub hh
        calc (startsBelow s').card < (insert s' (startsBelow s')).card := by rw [hc]; omega
          _ ≤ (startsBelow s).card := Finset.card_le_card hsub2
      omega
  subst hss
  rcases Nat.lt_trichotomy L L' with hlt | heq | hgt
  · exact absurd (hz' L hlt) he
  · exact heq
  · exact absurd (hz L' hgt) he' 

lemma a_eq_of (k L : ℕ) (h : IsBlockLen k L) : a k = L := by
  classical
  unfold a
  have hex : ∃ L, IsBlockLen k L := ⟨L, h⟩
  rw [dif_pos hex]
  exact IsBlockLen_unique (Nat.find_spec hex) h

theorem solution : ∀ n : ℕ, 1 ≤ n → a (c (n - 1)) = L n := by
  intro n hn
  have hs : IsStart (2 ^ n + val (alt n) + 1) := last_start_isStart n hn
  have hcard := card_below_last_start n hn
  have hz := last_block_len n hn
  have he := last_block_end n hn
  have hblock : IsBlockLen (c (n - 1)) (L n) := by
    refine ⟨2 ^ n + val (alt n) + 1, hs, ?_, ?_, ?_⟩
    · rw [hcard]
    · intro i hi
      exact hz i hi
    · exact he
  rw [a_eq_of _ _ hblock]

end OMA.A264784

theorem OMA.solution : type_of% @OMA.S_oeis_a264784.main :=
  fun n hn => OMA.A264784.solution n hn
