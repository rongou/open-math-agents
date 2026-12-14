import OMAReductions.R_oeis_a401314_R3
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Find

/-!
# OEIS A401314, step R3.H2

The six residue classes in this step already capture the full Collatz
conjecture. For the map in A401314, the Collatz coordinate of a doubled
integer state 2n is 3n+1. The clocks synchronize within two steps
(`advance`, `simulation`).
In fact, convergence on any one progression 2^a t + r suffices.
After `a` shortcut steps the Collatz coordinates fill a progression
3^(k+1) t + b with b prime to 3. Every positive x prime to 3 has some
2^v x in this progression by ternary lifting. Every odd x has successor
prime to 3. See `progression_iff` and the specialization `collatz_iff`,
which uses only 63 modulo 256.

The reduction uses the shortcut map g, counting an odd step and its
subsequent halving as one. H1 bounds the fraction of odd inputs on
suitable blocks. Applied at a minimum of an orbit tail, this forces a
repetition. H2 is a divisibility condition on binary words. It rules out
a large periodic minimum. The small cases and the lower bound of 200
odd steps are checked in the kernel. The converse is proved in `split_iff`.

Background on the map: OEIS A401314 and M. Cerdá Bennassar,
Un sistema dinámico sobre enteros y mitades de impares,
doi:10.5281/zenodo.23490957.
-/
-- Credit: @Eloitor

namespace OMA.R_oeis_a401314_R3_H2_R1

open OMA.S_oeis_a401314

variable {f : ℕ → ℕ}

/- Compare the two orbits only at integer states. The ordinary Collatz
   coordinate of the state 2n is 3n+1. Both clocks advance by one or two. -/
lemma advance (hf : ∀ x, f x = if x % 2 = 0 then x / 2 else 3*x+1) (n : ℕ) :
    ∃ m a b : ℕ, 0 < a ∧ a ≤ 2 ∧ 0 < b ∧ b ≤ 2 ∧
      step^[a] (2*n) = 2*m ∧ f^[b] (3*n+1) = 3*m+1 := by
  by_cases he : n % 2 = 0
  · refine ⟨3*n+1, 1, 1, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · change step (2*n) = _
      unfold step
      split_ifs <;> omega
    · change f (3*n+1) = _
      rw [hf, if_neg (by omega)]
  by_cases ho : n % 4 = 1
  · refine ⟨n/4, 1, 2, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · change step (2*n) = _
      unfold step
      split_ifs <;> omega
    · change f (f (3*n+1)) = _
      rw [hf (3*n+1), if_pos (by omega), hf, if_pos (by omega)]
      omega
  · refine ⟨(3*n+1)/2, 2, 2, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · change step (step (2*n)) = _
      rw [show step (2*n) = (2*n-2)/4 by unfold step; split_ifs <;> omega]
      unfold step
      split_ifs <;> omega
    · change f (f (3*n+1)) = _
      rw [hf (3*n+1), if_pos (by omega), hf, if_neg (by omega)]

private lemma transfer (A B p q : ℕ → ℕ) (u v : ℕ)
    (base : ∀ n, p n = u ∨ A (p n) = u → ∃ k, B^[k] (q n) = v)
    (jump : ∀ n, ∃ m a b : ℕ, 0 < a ∧ a ≤ 2 ∧
      A^[a] (p n) = p m ∧ B^[b] (q n) = q m)
    (n : ℕ) (h : ∃ t, A^[t] (p n) = u) : ∃ k, B^[k] (q n) = v := by
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    by_cases h0 : t = 0
    · subst t
      exact base n (.inl ht)
    by_cases h1 : t = 1
    · subst t
      exact base n (.inr ht)
    obtain ⟨m, a, b, ha, ha', hp, hq⟩ := jump n
    rw [show t = t-a+a by omega, Function.iterate_add_apply, hp] at ht
    obtain ⟨k, hk⟩ := ih (t-a) (by omega) m ht
    exact ⟨k+b, by rw [Function.iterate_add_apply, hq, hk]⟩

lemma simulation (hf : ∀ x, f x = if x % 2 = 0 then x / 2 else 3*x+1) (n : ℕ) :
    (∃ t, step^[t] (2*n) = 2) ↔ ∃ k, f^[k] (3*n+1) = 1 := by
  constructor
  · apply transfer step f (fun x => 2*x) (fun x => 3*x+1) 2 1 _ _ n
    · intro x hx
      have h : x = 0 ∨ x = 1 ∨ x = 5 := by
        unfold step at hx
        split_ifs at hx <;> omega
      rcases h with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, by change f (f 4) = 1; rw [hf 4, if_pos (by decide), hf]; decide⟩
      · exact ⟨4, by change f (f (f (f 16))) = 1; simp [hf]⟩
    · intro x
      obtain ⟨m, a, b, ha, ha', _, _, hp, hq⟩ := advance hf x
      exact ⟨m, a, b, ha, ha', hp, hq⟩
  · apply transfer f step (fun x => 3*x+1) (fun x => 2*x) 1 2 _ _ n
    · intro x hx
      rw [hf] at hx
      have h : x = 0 := by split_ifs at hx <;> omega
      subst x
      exact ⟨1, by decide⟩
    · intro x
      obtain ⟨m, a, b, _, _, hb, hb', hp, hq⟩ := advance hf x
      exact ⟨m, b, a, hb, hb', hq, hp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a265099.lean#L102-L116 (via LTS Wiki)
theorem four_pow (m : ℕ) : ∃ q : ℕ, 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * q ∧ q % 3 = 1 := by
  induction m with
  | zero => exact ⟨1, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨q, hq, hq3⟩ := ih
    refine ⟨q + 3 ^ (m + 1) * q ^ 2 + 3 ^ (2 * m + 1) * q ^ 3, ?_, ?_⟩
    · have h4 : 4 ^ 3 ^ (m + 1) = (4 ^ 3 ^ m) ^ 3 := by rw [pow_succ 3 m, pow_mul]
      rw [h4, hq]
      ring
    · have e : q + 3 ^ (m + 1) * q ^ 2 + 3 ^ (2 * m + 1) * q ^ 3
          = q + 3 * (3 ^ m * q ^ 2 + 3 ^ (2 * m) * q ^ 3) := by ring
      rw [e]
      omega

/-- Lift an exact equality, retaining a nonnegative quotient. Multiplying
    by 4^(3^k) changes the next ternary digit by b mod 3, so at most two
    multiplications are needed at each stage. -/
lemma lift_power (x b : ℕ) (hx : x % 3 ≠ 0) (hb : b % 3 ≠ 0) (k : ℕ) :
    ∃ v t : ℕ, 2^v*x = 3^(k+1)*t + b := by
  induction k with
  | zero =>
    have hpow (i : ℕ) : 2^i*x % 3 ≠ 0 := by
      induction i with
      | zero => simpa using hx
      | succ i ih => rw [Nat.pow_succ', Nat.mul_assoc]; omega
    have hl : b ≤ 2^b*x :=
      (Nat.lt_two_pow_self (n := b)).le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h := hpow b
    by_cases he : 2^b*x % 3 = b % 3
    · exact ⟨b, (2^b*x-b)/3, by rw [Nat.pow_one]; omega⟩
    · have hcases : 2^b*x%3 = 1 ∨ 2^b*x%3 = 2 := by omega
      refine ⟨b+1, (2*(2^b*x)-b)/3, ?_⟩
      rw [Nat.pow_one, Nat.pow_succ', Nat.mul_assoc]
      rcases hcases with h1 | h2 <;> omega
  | succ k ih =>
    obtain ⟨v,t,ht⟩ := ih
    obtain ⟨q,hq,hq3⟩ := four_pow k
    let d := 2*3^k
    have hd : 2^d = 1 + 3^(k+1)*q := by
      unfold d
      rw [Nat.pow_mul]
      exact hq
    have shift (v t : ℕ) (h : 2^v*x = 3^(k+1)*t+b) :
        ∃ s : ℕ, 2^(d+v)*x = 3^(k+1)*s+b ∧ s%3 = (t+b)%3 := by
      refine ⟨t + q*(2^v*x), ?_, ?_⟩
      · rw [Nat.pow_add, Nat.mul_assoc, hd, h]
        ring
      · have hy : 2^v*x % 3 = b%3 := by rw [h, Nat.pow_succ', Nat.mul_assoc]; omega
        rw [Nat.add_mod, Nat.mul_mod, hq3, hy, one_mul, Nat.mod_mod, Nat.add_mod t b 3]
    have finish (v t : ℕ) (h : 2^v*x = 3^(k+1)*t+b) (hz : t%3 = 0) :
        ∃ v t : ℕ, 2^v*x = 3^(k+1+1)*t+b := by
      refine ⟨v,t/3,?_⟩
      rw [Nat.pow_succ 3 (k+1), Nat.mul_assoc, show 3*(t/3) = t by omega,h]
    by_cases h0 : t%3 = 0
    · exact finish v t ht h0
    obtain ⟨s,hs,hs3⟩ := shift v t ht
    by_cases h1 : s%3 = 0
    · exact finish _ s hs h1
    obtain ⟨r,hr,hr3⟩ := shift _ s hs
    apply finish _ r hr
    rw [hr3]
    have hbc : b%3 = 1 ∨ b%3 = 2 := by omega
    have htc : t%3 = 1 ∨ t%3 = 2 := by omega
    rcases hbc with hb1 | hb2 <;> rcases htc with ht1 | ht2 <;> omega

lemma after_steps (hf : ∀ x, f x = if x % 2 = 0 then x / 2 else 3*x+1)
    {x : ℕ} (h : ∃ t, f^[t] x = 1) (k : ℕ) : ∃ t, f^[t] (f^[k] x) = 1 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨t, ht⟩ := ih
    cases t with
    | zero =>
      change f^[k] x = 1 at ht
      rw [ht]
      exact ⟨2, by change f (f (f 1)) = 1; simp [hf]⟩
    | succ t => exact ⟨t, by rw [Function.iterate_succ_apply] at ht; exact ht⟩

/- Each halving removes a factor 2 from the slope of the progression.
   The intercept remains prime to 3. Once the slope is a power of 3,
   lift_power reaches any desired x prime to 3 up to extra halvings. -/
lemma cover (hf : ∀ x, f x = if x % 2 = 0 then x / 2 else 3*x+1)
    (a k b : ℕ) (hb : b % 3 ≠ 0)
    (h : ∀ t : ℕ, ∃ j, f^[j] (2^a * (3^(k+1)*t) + b) = 1)
    (x : ℕ) (hx : x % 3 ≠ 0) : ∃ t, f^[t] x = 1 := by
  induction a generalizing k b with
  | zero =>
    obtain ⟨v,t,ht⟩ := lift_power x b hx hb k
    have reach := h t
    rw [Nat.pow_zero, one_mul, ← ht] at reach
    have half (i : ℕ) : f^[i] (2^i*x) = x := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply, Nat.pow_succ', Nat.mul_assoc, hf,
          if_pos (by omega), show 2 * (2^i*x) / 2 = 2^i*x by omega, ih]
    simpa only [half] using after_steps hf reach v
  | succ a ih =>
    by_cases he : b % 2 = 0
    · apply ih k (b/2) (by omega)
      intro t
      have reach := after_steps hf (h t) 1
      rw [Function.iterate_one, Nat.pow_succ', Nat.mul_assoc, hf, if_pos (by omega)] at reach
      rw [show (2*(2^a * (3^(k+1)*t)) + b)/2 = 2^a * (3^(k+1)*t) + b/2 by omega] at reach
      exact reach
    · apply ih (k+1) ((3*b+1)/2) (by omega)
      intro t
      have reach := after_steps hf (h t) 2
      let y := 2^a * (3^(k+1)*t)
      have hs : 2^(a+1) * (3^(k+1)*t) + b = 2*y + b := by
        rw [Nat.pow_succ', Nat.mul_assoc]
      rw [hs] at reach
      have hh : f (f (2*y+b)) = 3*y + (3*b+1)/2 := by
        rw [hf (2*y+b), if_neg (by omega), hf, if_pos (by omega)]
        omega
      change ∃ j, f^[j] (f (f (2*y+b))) = 1 at reach
      rw [hh, show 3*y = 2^a * (3^(k+1+1)*t) by unfold y; rw [Nat.pow_succ 3 (k+1)]; ring] at reach
      exact reach

/-- Each arithmetic progression with power-of-two difference is sufficient
    on its own. The offset need not be smaller than the difference. -/
theorem progression_iff (hf : ∀ x, f x = if x % 2 = 0 then x / 2 else 3*x+1)
    (a r : ℕ) :
    (∀ t : ℕ, ∃ j, step^[j] (2*(2^a*t+r)) = 2) ↔
      ∀ x : ℕ, 0 < x → ∃ j, f^[j] x = 1 := by
  constructor
  · intro h x
    have prog (t : ℕ) : ∃ j, f^[j] (2^a * (3^(0+1)*t) + (3*r+1)) = 1 := by
      rw [show 2^a * (3^(0+1)*t) + (3*r+1) = 3*(2^a*t+r)+1 by ring]
      exact (simulation hf _).mp (h t)
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      have tail : ∃ t, f^[t] (f x) = 1 := by
        rw [hf]
        split
        · exact ih (x/2) (by omega) (by omega)
        · exact cover hf a 0 (3*r+1) (by omega) prog (3*x+1) (by omega)
      obtain ⟨t, ht⟩ := tail
      exact ⟨t+1, by rw [Function.iterate_succ_apply, ht]⟩
  · intro h t
    exact (simulation hf _).mpr (h _ (by omega))

theorem collatz_iff (hf : ∀ x, f x = if x % 2 = 0 then x / 2 else 3*x+1) :
    OMA.R_oeis_a401314_R3.H2 ↔ ∀ x : ℕ, 0 < x → ∃ t, f^[t] x = 1 := by
  constructor
  · intro h
    apply (progression_iff hf 8 63).mp
    intro t
    apply h
    change (256*t+63) % 256 ∈ [63,127,159,191,223,255]
    rw [Nat.mul_add_mod]
    decide
  · intro h n _
    exact (simulation hf n).mpr (h _ (by omega))

/- We now use the shortcut Collatz map g, which includes one halving
   in every odd step. A block of length k with o odd inputs has linear
   coefficient 3^o / 2^k. -/

/-- At every position there is a nonempty block with sufficiently few
    odd inputs. The margin above 3 may depend on the initial seed. -/
def H1 : Prop :=
  let g := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  ∀ x : ℕ, 0 < x → ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, ∃ k : ℕ, 0 < k ∧
    let o := ((List.range k).map fun j => g^[j] (g^[i] x) % 2 == 1).count true
    (3*B+1)^o ≤ 2^k * B^o

/-- A purely arithmetic obstruction to large cycles. Read a binary word
    from right to left to compute the numerator 3^o * x + b. In the
    indicated narrow range, the gap cannot divide a large offset. -/
def H2 : Prop :=
  ∀ w : List Bool,
    let o := w.count true
    let b := (w.foldr (fun t (p : ℕ × ℕ) =>
      if t then (3*p.1, p.1 + 2*p.2) else (p.1, 2*p.2)) (1,0)).2
    let d := 2^w.length - 3^o
    200 ≤ o → 0 < d → 2^w.length * 10000^o ≤ 30001^o →
      10000*d < b → ¬ d ∣ b

variable {g : ℕ → ℕ}

lemma word_succ (g : ℕ → ℕ) (k x : ℕ) :
    ((List.range (k+1)).map fun j => g^[j] x % 2 == 1) =
    (x % 2 == 1) :: ((List.range k).map fun j => g^[j] (g x) % 2 == 1) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero_apply]

lemma pos_iter (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    {x : ℕ} (h : 0 < x) (k : ℕ) : 0 < g^[k] x := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', hg]
    split <;> omega

lemma upper (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (B x k : ℕ) (hx : ∀ i, B ≤ g^[i] x) :
    let o := ((List.range k).map fun j => g^[j] x % 2 == 1).count true
    2^k * B^o * g^[k] x ≤ (3*B+1)^o * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [word_succ, Function.iterate_succ_apply]
    have hi := ih (g x) (fun i => by rw [← Function.iterate_succ_apply]; exact hx _)
    let o := ((List.range k).map fun j => g^[j] (g x) % 2 == 1).count true
    change 2^k * B^o * g^[k] (g x) ≤ (3*B+1)^o * g x at hi
    have h0 : B ≤ x := hx 0
    by_cases he : x % 2 = 0
    · simp only [he, show ((0 : ℕ) == 1) = false by decide,
        List.count_cons_of_ne (by decide : false ≠ true)]
      have h : 2*g x = x := by rw [hg, if_pos he]; omega
      calc
        _ = 2 * (2^k * B^o * g^[k] (g x)) := by rw [Nat.pow_succ']; ring
        _ ≤ 2 * ((3*B+1)^o * g x) := Nat.mul_le_mul_left _ hi
        _ = (3*B+1)^o * x := by rw [Nat.mul_left_comm, h]
    · have h : 2*g x = 3*x+1 := by rw [hg, if_neg he]; omega
      have h' : 2*B*g x ≤ (3*B+1)*x := by
        rw [Nat.mul_right_comm, h]
        nlinarith
      simp only [show x % 2 = 1 by omega, beq_self_eq_true, List.count_cons_self]
      calc
        _ = 2*B * (2^k * B^o * g^[k] (g x)) := by rw [Nat.pow_succ', Nat.pow_succ B]; ring
        _ ≤ 2*B * ((3*B+1)^o * g x) := Nat.mul_le_mul_left _ hi
        _ = (3*B+1)^o * (2*B*g x) := by ring
        _ ≤ (3*B+1)^o * ((3*B+1)*x) := Nat.mul_le_mul_left _ h'
        _ = _ := by rw [Nat.pow_succ (3*B+1)]; ring

/- An integral solution of the word equation forces all of its parities,
   including the first one since the slope numerator is odd. -/
lemma word_equation (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (w : List Bool) (x y : ℕ) :
    let b := (w.foldr (fun t (p : ℕ × ℕ) =>
      if t then (3*p.1, p.1 + 2*p.2) else (p.1, 2*p.2)) (1,0)).2
    2^w.length * y = 3^(w.count true) * x + b ↔
      w = ((List.range w.length).map fun j => g^[j] x % 2 == 1) ∧ g^[w.length] x = y := by
  let F := fun (t : Bool) (p : ℕ × ℕ) =>
    if t then (3*p.1, p.1 + 2*p.2) else (p.1, 2*p.2)
  have slope (l : List Bool) : (l.foldr F (1,0)).1 = 3^(l.count true) := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.foldr_cons]
      cases t
      · exact ih
      · change 3 * (l.foldr F (1,0)).1 = _
        rw [ih, List.count_cons_self, Nat.pow_succ']
  change 2^w.length * y = 3^(w.count true) * x + (w.foldr F (1,0)).2 ↔ _
  induction w generalizing x with
  | nil => simp [eq_comm]
  | cons t l ih =>
    let a := 3^(l.count true)
    let b := (l.foldr F (1,0)).2
    let D := 2^l.length * y
    have ha : a % 2 = 1 := by
      dsimp [a]
      rw [Nat.pow_mod, show 3%2 = 1 by decide, one_pow]
      rfl
    have hpar (z : ℕ) : a*z % 2 = z % 2 := by rw [← Nat.mod_mul_mod, ha, one_mul]
    rw [List.length_cons, word_succ, Function.iterate_succ_apply, List.cons.injEq,
      and_assoc, ← ih (g x), List.foldr_cons, Nat.pow_succ', Nat.mul_assoc]
    cases t
    · change 2*D = a*x + 2*b ↔ false = (x%2 == 1) ∧ D = a*g x + b
      have hh : x%2 = 0 → a*x = 2*(a*g x) := by
        intro he
        rw [Nat.mul_left_comm, show 2*g x = x by rw [hg, if_pos he]; omega]
      constructor
      · intro heq
        have h : x%2 = 0 := by have := hpar x; omega
        exact ⟨by simp [h], by rw [hh h] at heq; omega⟩
      · rintro ⟨ht, heq⟩
        have h : x%2 = 0 := by by_contra hn; simp [show x%2 = 1 by omega] at ht
        rw [hh h, heq, Nat.mul_add]
    · rw [List.count_cons_self, Nat.pow_succ]
      change 2*D = a*3*x + ((l.foldr F (1,0)).1 + 2*b) ↔
        true = (x%2 == 1) ∧ D = a*g x + b
      rw [slope, show 3^(l.count true) = a from rfl,
        show a*3*x + (a + 2*b) = a*(3*x+1) + 2*b by ring]
      have hh : x%2 = 1 → a*(3*x+1) = 2*(a*g x) := by
        intro ho
        rw [Nat.mul_left_comm, show 2*g x = 3*x+1 by rw [hg, if_neg (by omega)]; omega]
      constructor
      · intro heq
        have h : x%2 = 1 := by have := hpar (3*x+1); omega
        exact ⟨by simp [h], by rw [hh h] at heq; omega⟩
      · rintro ⟨ht, heq⟩
        have h : x%2 = 1 := by by_contra hn; simp [show x%2 = 0 by omega] at ht
        rw [hh h, heq, Nat.mul_add]

/- Kernel computation of strict descent for the first 10000 positive inputs
    other than 1. Each computation stops at its first smaller value. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma small_descent {g : ℕ → ℕ}
    (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (m : ℕ) (hm : 1 < m) (hm' : m ≤ 10000) : ∃ t, g^[t] m < m := by
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  have he : g = T := funext hg
  subst g
  let run := fun (b k : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false) (fun _ prev x => decide (x < b) || prev (T x)) k
  have ok : ∀ q < 100, ∀ r < 100, run (100*q+r+2) 82 (100*q+r+2) = true := by
    unfold run T
    decide +kernel
  have sound (k x : ℕ) (h : run m k x = true) : ∃ t, T^[t] x < m := by
    induction k generalizing x with
    | zero => cases h
    | succ k ih =>
      change (decide (x < m) || run m k (T x)) = true at h
      rw [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨0,h⟩
      obtain ⟨t, ht⟩ := ih (T x) h
      exact ⟨t+1, by rw [Function.iterate_succ_apply]; exact ht⟩
  have h := ok ((m-2)/100) (by omega) ((m-2)%100) (by omega)
  rw [show 100*((m-2)/100)+(m-2)%100+2 = m by omega] at h
  exact sound 82 m h

-- Adapted to the larger cutoff from the log2 argument in the following proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
lemma odd_bound {o k : ℕ} (h : 3^o < 2^k)
    (h' : 2^k * 10000^o ≤ 30001^o) : 200 ≤ o := by
  by_contra hc
  have gap : ∀ i < 200, 30001^i < 10000^i * 2^((3^i).log2 + 1) := by
    decide +kernel
  have he := (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3)))).2 h
  have bad := (gap o (by omega)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))
  rw [Nat.mul_comm] at h'
  exact (Nat.not_lt_of_ge h') bad

lemma minimum_index (g : ℕ → ℕ) (x : ℕ) :
    ∃ i : ℕ, ∀ j : ℕ, g^[i] x ≤ g^[j] (g^[i] x) := by
  classical
  have ex : ∃ y : ℕ, ∃ i, g^[i] x = y := ⟨x, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  refine ⟨i, fun j => ?_⟩
  rw [← Function.iterate_add_apply, hi]
  exact Nat.find_min' ex ⟨j+i, rfl⟩

/- Without repetition every tail eventually clears any fixed threshold.
   Above B the block supplied by H1 cannot increase a tail minimum. -/
lemma periodic_minimum (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (x B : ℕ) (hB : 0 < B)
    (hb : ∀ i : ℕ, ∃ k : ℕ, 0 < k ∧
      let o := ((List.range k).map fun j => g^[j] (g^[i] x) % 2 == 1).count true
      (3*B+1)^o ≤ 2^k * B^o) :
    ∃ i k : ℕ, 0 < k ∧ g^[k] (g^[i] x) = g^[i] x ∧
      ∀ j : ℕ, g^[i] x ≤ g^[j] (g^[i] x) := by
  have rep : ∃ i k : ℕ, 0 < k ∧ g^[k] (g^[i] x) = g^[i] x := by
    by_contra hn
    have escape (R : ℕ) : ∃ N, ∀ i ≥ N, R ≤ g^[i] x := by
      induction R with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ R ih =>
        obtain ⟨N, hN⟩ := ih
        by_cases hit : ∃ i ≥ N, g^[i] x = R
        · obtain ⟨i, hi, he⟩ := hit
          refine ⟨i+1, fun j hj => ?_⟩
          have low := hN j (by omega)
          by_contra h
          apply hn
          refine ⟨i, j-i, by omega, ?_⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ j)]
          omega
        · refine ⟨N, fun i hi => ?_⟩
          have low := hN i hi
          by_contra h
          exact hit ⟨i, hi, by omega⟩
    obtain ⟨N,hN⟩ := escape B
    obtain ⟨i, hmin⟩ := minimum_index g (g^[N] x)
    rw [← Function.iterate_add_apply] at hmin
    obtain ⟨k,hk,hc⟩ := hb (i+N)
    let m := g^[i+N] x
    have hm : B ≤ m := hN _ (by omega)
    have hu := upper hg B m k (fun j => hm.trans (hmin j))
    have hle := hu.trans (Nat.mul_le_mul_right m hc)
    have hsmall : g^[k] m ≤ m :=
      Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hB))
    exact hn ⟨i+N, k, hk, Nat.le_antisymm hsmall (hmin k)⟩
  obtain ⟨i,k,hk,he⟩ := rep
  obtain ⟨j, hmin⟩ := minimum_index g (g^[i] x)
  refine ⟨j+i,k,hk,?_,by rw [Function.iterate_add_apply]; exact hmin⟩
  rw [Function.iterate_add_apply g j i, ← Function.iterate_add_apply g k j,
    Nat.add_comm k j, Function.iterate_add_apply, he]

lemma cycle_minimum (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (h₂ : H2) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (he : g^[k] m = m)
    (hmin : ∀ j, m ≤ g^[j] m) : m = 1 := by
  by_contra hn
  have large : 10000 < m := by
    by_contra h
    obtain ⟨t, ht⟩ := small_descent hg m (by omega) (by omega)
    exact (hmin t).not_gt ht
  let w := (List.range k).map fun j => g^[j] m % 2 == 1
  let o := w.count true
  let b := (w.foldr (fun t (p : ℕ × ℕ) =>
    if t then (3*p.1, p.1 + 2*p.2) else (p.1, 2*p.2)) (1,0)).2
  have hw : w.length = k := by simp [w]
  have eq : 2^k * m = 3^o * m + b := by
    have hh := word_equation hg w m m
    dsimp only at hh
    rw [hw] at hh
    exact hh.mpr ⟨rfl,he⟩
  have hlt : 3^o < 2^k := by
    have hle : 3^o ≤ 2^k := Nat.le_of_mul_le_mul_right (by rw [eq]; omega) hm
    have ha : 3^o % 2 = 1 := by rw [Nat.pow_mod, show 3%2 = 1 by decide, one_pow]; rfl
    have hb : 2^k % 2 = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [Nat.pow_succ', Nat.mul_mod_right]
    omega
  have hu := upper hg 10000 m k (fun j => large.le.trans (hmin j))
  change 2^k * 10000^o * g^[k] m ≤ 30001^o * m at hu
  rw [he] at hu
  have hgap := Nat.le_of_mul_le_mul_right hu hm
  let d := 2^k - 3^o
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hb : b = d*m := by unfold d; rw [Nat.sub_mul, eq]; omega
  have hbad := h₂ w
  dsimp only at hbad
  rw [hw] at hbad
  apply hbad (odd_bound hlt hgap) hd hgap _ ⟨m,hb⟩
  change 10000*d < b
  rw [hb, Nat.mul_comm d m]
  exact Nat.mul_lt_mul_of_pos_right large hd

lemma shortcut (hf : ∀ x, f x = if x % 2 = 0 then x / 2 else 3*x+1)
    (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2) (x : ℕ) :
    (∃ t, g^[t] x = 1) ↔ ∃ k, f^[k] x = 1 := by
  have move (n : ℕ) : ∃ a : ℕ, 0 < a ∧ a ≤ 2 ∧ f^[a] n = g n := by
    by_cases hn : n % 2 = 0
    · exact ⟨1, by decide, by decide, by change f n = _; rw [hf, hg, if_pos hn, if_pos hn]⟩
    · refine ⟨2, by decide, by decide, ?_⟩
      change f (f n) = _
      rw [hf n, if_neg hn, hf, if_pos (by omega), hg, if_neg hn]
  constructor
  · apply transfer g f id id 1 1 _ _ x
    · rintro n (h | h)
      · exact ⟨0,h⟩
      obtain ⟨a,_,_,ha⟩ := move n
      exact ⟨a,ha.trans h⟩
    · intro n
      obtain ⟨a,_,_,ha⟩ := move n
      exact ⟨g n,1,a,by decide,by decide,rfl,ha⟩
  · apply transfer f g id id 1 1 _ _ x
    · rintro n (h | h)
      · exact ⟨0,h⟩
      change f n = 1 at h
      rw [hf] at h
      refine ⟨1, ?_⟩
      change g n = 1
      rw [hg]
      split_ifs at * <;> omega
    · intro n
      obtain ⟨a,ha,ha',he⟩ := move n
      exact ⟨g n,a,1,ha,ha',he,rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a401314_R3.H2 := by
  intro h₁ h₂
  let f := fun x : ℕ => if x % 2 = 0 then x / 2 else 3*x+1
  let g := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  apply (collatz_iff (f := f) (fun _ => rfl)).mpr
  intro x hx
  apply (shortcut (f := f) (g := g) (fun _ => rfl) (fun _ => rfl) x).mp
  obtain ⟨B,hB,hb⟩ := h₁ x hx
  obtain ⟨i,k,hk,he,hmin⟩ := periodic_minimum (g := g) (fun _ => rfl) x B hB hb
  exact ⟨i, cycle_minimum (g := g) (fun _ => rfl) h₂ (pos_iter (fun _ => rfl) hx i) hk he hmin⟩

lemma lower (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (B x k : ℕ) (hx : ∀ i, g^[i] x ≤ B) :
    let o := ((List.range k).map fun j => g^[j] x % 2 == 1).count true
    (3*B+1)^o * x ≤ 2^k * B^o * g^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [word_succ, Function.iterate_succ_apply]
    have hi := ih (g x) (fun i => by rw [← Function.iterate_succ_apply]; exact hx _)
    let o := ((List.range k).map fun j => g^[j] (g x) % 2 == 1).count true
    change (3*B+1)^o * g x ≤ 2^k * B^o * g^[k] (g x) at hi
    have h0 : x ≤ B := hx 0
    by_cases he : x % 2 = 0
    · simp only [he, show ((0 : ℕ) == 1) = false by decide,
        List.count_cons_of_ne (by decide : false ≠ true)]
      have h : 2*g x = x := by rw [hg, if_pos he]; omega
      calc
        _ = 2 * ((3*B+1)^o * g x) := by rw [Nat.mul_left_comm 2, h]
        _ ≤ 2 * (2^k * B^o * g^[k] (g x)) := Nat.mul_le_mul_left _ hi
        _ = _ := by rw [Nat.pow_succ']; ring
    · have h : 2*g x = 3*x+1 := by rw [hg, if_neg he]; omega
      have h' : (3*B+1)*x ≤ 2*B*g x := by
        rw [Nat.mul_right_comm, h]
        nlinarith
      simp only [show x % 2 = 1 by omega, beq_self_eq_true, List.count_cons_self]
      calc
        _ = (3*B+1)^o * ((3*B+1)*x) := by rw [Nat.pow_succ (3*B+1)]; ring
        _ ≤ (3*B+1)^o * (2*B*g x) := Nat.mul_le_mul_left _ h'
        _ = 2*B * ((3*B+1)^o * g x) := by ring
        _ ≤ 2*B * (2^k * B^o * g^[k] (g x)) := Nat.mul_le_mul_left _ hi
        _ = _ := by rw [Nat.pow_succ', Nat.pow_succ B]; ring

lemma trivial_orbit (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (i : ℕ) : g^[i] 1 ≤ 2 := by
  have h : g^[i] 1 = 1 ∨ g^[i] 1 = 2 := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', hg]
      rcases ih with h | h <;> rw [h] <;> decide
  omega

lemma bounded (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    {x k : ℕ} (h : g^[k] x = 1) : ∃ B, 0 < B ∧ ∀ i, g^[i] x ≤ B := by
  induction k generalizing x with
  | zero =>
    change x = 1 at h
    subst x
    exact ⟨2, by decide, trivial_orbit hg⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨B,hB,hb⟩ := ih h
    refine ⟨B+x, by omega, ?_⟩
    rintro (_|i)
    · exact Nat.le_add_left _ _
    · rw [Function.iterate_succ_apply]
      exact (hb i).trans (Nat.le_add_right _ _)

lemma required_blocks (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (conv : ∀ x : ℕ, 0 < x → ∃ k, g^[k] x = 1) (x : ℕ) (hx : 0 < x) :
    ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, ∃ k : ℕ, 0 < k ∧
      let o := ((List.range k).map fun j => g^[j] (g^[i] x) % 2 == 1).count true
      (3*B+1)^o ≤ 2^k * B^o := by
  obtain ⟨t,ht⟩ := conv x hx
  obtain ⟨B,hB,hb⟩ := bounded hg ht
  refine ⟨B,hB,fun i => ?_⟩
  let y := g^[i] x
  have hy : 0 < y := pos_iter hg hx i
  obtain ⟨k,hk⟩ := conv (g y) (pos_iter hg hy 1)
  have he : g^[k+1] y = 1 := by rw [Function.iterate_succ_apply, hk]
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  have hu := lower hg B y (k+1) (fun j => by
    unfold y
    rw [← Function.iterate_add_apply]
    exact hb _)
  dsimp only at hu
  rw [he, Nat.mul_one] at hu
  exact (Nat.le_mul_of_pos_right _ hy).trans hu

lemma required_gap (hg : ∀ x, g x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (conv : ∀ x : ℕ, 0 < x → ∃ k, g^[k] x = 1) : H2 := by
  intro w
  let k := w.length
  let o := w.count true
  let b := (w.foldr (fun t (p : ℕ × ℕ) =>
    if t then (3*p.1, p.1 + 2*p.2) else (p.1, 2*p.2)) (1,0)).2
  let d := 2^k - 3^o
  change 200 ≤ o → 0 < d → 2^k * 10000^o ≤ 30001^o → 10000*d < b → ¬ d ∣ b
  rintro _ hd _ hb ⟨m,hm⟩
  have hm' : 10000 < m := by
    rw [hm, Nat.mul_comm 10000] at hb
    exact Nat.lt_of_mul_lt_mul_left hb
  have hpow : 3^o < 2^k := Nat.lt_of_sub_pos hd
  have hk : 0 < k := by
    by_contra hn
    rw [show k = 0 by omega, Nat.pow_zero] at hpow
    exact (Nat.not_lt_of_ge (Nat.one_le_pow o 3 (by decide))) hpow
  have eq : 2^k * m = 3^o * m + b := by
    rw [hm, ← Nat.add_mul, Nat.add_sub_of_le hpow.le]
  have cyc : g^[k] m = m := ((word_equation hg w m m).mp eq).2
  obtain ⟨i,hi⟩ := conv m (by omega)
  have rep : g^[k*i] m = m := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed cyc i
  have hlo : i ≤ k*i := Nat.le_mul_of_pos_left i hk
  have rep' : g^[k*i-i] 1 = m := by
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hlo, rep]
  have := trivial_orbit hg (k*i-i)
  omega

/-- The arithmetic conditions are also necessary. In particular, they
    introduce no extra conjecture beyond the original step. -/
theorem split_iff : OMA.R_oeis_a401314_R3.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    let f := fun x : ℕ => if x % 2 = 0 then x / 2 else 3*x+1
    let g := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    have hc := (collatz_iff (f := f) (fun _ => rfl)).mp h
    have conv (x : ℕ) (hx : 0 < x) : ∃ k, g^[k] x = 1 :=
      (shortcut (f := f) (g := g) (fun _ => rfl) (fun _ => rfl) x).mpr (hc x hx)
    exact ⟨required_blocks (g := g) (fun _ => rfl) conv,
      required_gap (g := g) (fun _ => rfl) conv⟩
  · exact fun h => main h.1 h.2

end OMA.R_oeis_a401314_R3_H2_R1
