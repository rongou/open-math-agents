import OMAStatements.S_oeis_a357045
import Mathlib

-- Credit: @catallactics
/-!
Every nonpalindrome occurs in A357045. Assuming a permanent omission, reflections
at neighboring palindromes give small omissions in every class modulo 9 * 10^e.
A count of greedy steps before their first exit from a decimal interval supplies a
step with many disjoint progressions of palindrome gaps. Each progression yields
a visited neighbor of a small omission or a palindromic exception. The former have
distinct smaller successors; together these two classes are too small.
-/

section

namespace A393111.Gaps

/-- Reverse a block of exactly `w` decimal digits, including padding zeros. -/
def reverseBlock : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, a => a % 10 * 10 ^ w + reverseBlock w (a / 10)

private theorem reverseBlock_succ (w a : ℕ) :
    reverseBlock (w + 1) a = a % 10 * 10 ^ w + reverseBlock w (a / 10) := rfl

theorem reverseBlock_lt (w a : ℕ) : reverseBlock w a < 10 ^ w := by
  induction w generalizing a with
  | zero => simp [reverseBlock]
  | succ w ih =>
    have h := ih (a / 10)
    have hmul := Nat.mul_le_mul_right (10 ^ w) (show a % 10 ≤ 9 by omega)
    rw [reverseBlock, pow_succ]
    omega

/-- The numerical reversal agrees with reversal of a little-endian list of actual digits. -/
theorem reverseBlock_ofDigits (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
    reverseBlock l.length (Nat.ofDigits 10 l) = Nat.ofDigits 10 l.reverse := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd : d < 10 := h d List.mem_cons_self
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem d hy))
    simp only [List.length_cons, reverseBlock, Nat.ofDigits_cons, Nat.ofDigits_reverse_cons]
    have hmod : (d + 10 * Nat.ofDigits 10 l) % 10 = d := by omega
    have hdiv : (d + 10 * Nat.ofDigits 10 l) / 10 = Nat.ofDigits 10 l := by omega
    rw [hmod, hdiv, ih']
    ring

/-- Add one to an internal prefix. The reflected gap has one of these exact values. -/
theorem carry_gap (m a : ℕ) (ha : a + 1 < 10 ^ (m + 1)) :
    ∃ j ≤ m, 10 ^ (m + 1) + reverseBlock (m + 1) (a + 1) =
      reverseBlock (m + 1) a + 11 * 10 ^ j := by
  induction m generalizing a with
  | zero =>
    have hb : a + 1 < 10 := by simpa using ha
    exact ⟨0, by omega, by simp [reverseBlock, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (show a < 10 by omega)]; omega⟩
  | succ m ih =>
    by_cases hend : a % 10 = 9
    · have hb : a / 10 + 1 < 10 ^ (m + 1) := by
        rw [pow_succ 10 (m + 1)] at ha
        omega
      obtain ⟨j, hj, hgap⟩ := ih (a / 10) hb
      refine ⟨j, by omega, ?_⟩
      rw [reverseBlock_succ (m + 1) (a + 1), reverseBlock_succ (m + 1) a,
        show (a + 1) % 10 = 0 by omega, show (a + 1) / 10 = a / 10 + 1 by omega,
        hend, zero_mul, zero_add, pow_succ 10 (m + 1)]
      omega
    · refine ⟨m + 1, le_rfl, ?_⟩
      rw [reverseBlock_succ (m + 1) (a + 1), reverseBlock_succ (m + 1) a,
        show (a + 1) % 10 = a % 10 + 1 by omega, show (a + 1) / 10 = a / 10 by omega,
        pow_succ 10 (m + 1)]
      ring

def evenPrefix (w a : ℕ) : ℕ := 10 ^ w * a + reverseBlock w a

def oddPrefix (w a : ℕ) : ℕ := 10 ^ w * a + reverseBlock w (a / 10)

theorem even_gap (m a : ℕ) (ha : a + 1 < 10 ^ (m + 1)) :
    ∃ j ≤ m, evenPrefix (m + 1) (a + 1) = evenPrefix (m + 1) a + 11 * 10 ^ j := by
  obtain ⟨j, hj, h⟩ := carry_gap m a ha
  exact ⟨j, hj, by simp only [evenPrefix, Nat.mul_add, Nat.mul_one]; omega⟩

theorem odd_gap (m a : ℕ) (ha : a + 1 < 10 ^ (m + 2)) :
    oddPrefix (m + 1) (a + 1) = oddPrefix (m + 1) a + 10 ^ (m + 1) ∨
    ∃ j ≤ m, oddPrefix (m + 1) (a + 1) = oddPrefix (m + 1) a + 11 * 10 ^ j := by
  by_cases hend : a % 10 = 9
  · right
    have hb : a / 10 + 1 < 10 ^ (m + 1) := by
      rw [pow_succ 10 (m + 1)] at ha
      omega
    obtain ⟨j, hj, h⟩ := carry_gap m (a / 10) hb
    exact ⟨j, hj, by simp only [oddPrefix, Nat.mul_add, Nat.mul_one,
      show (a + 1) / 10 = a / 10 + 1 by omega]; omega⟩
  · left
    simp only [oddPrefix, Nat.mul_add, Nat.mul_one, show (a + 1) / 10 = a / 10 by omega]
    omega

private theorem reverseBlock_first (m : ℕ) : reverseBlock (m + 1) (10 ^ m) = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [reverseBlock_succ, pow_succ 10 m]
    simp [ih]

private theorem reverseBlock_last (w : ℕ) : reverseBlock w (10 ^ w - 1) = 10 ^ w - 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [reverseBlock_succ, pow_succ 10 w]
    have h : 0 < 10 ^ w := by positivity
    rw [show (10 ^ w * 10 - 1) % 10 = 9 by omega,
      show (10 ^ w * 10 - 1) / 10 = 10 ^ w - 1 by omega, ih]
    omega

private theorem prefix_pal {q : ℕ} (hq : 0 < q) (center outer : List ℕ)
    (hs : Nat.digits 10 q = center ++ outer) (hc : center.reverse = center) :
    (Nat.digits 10 (10 ^ outer.length * q + reverseBlock outer.length (Nat.ofDigits 10 outer))).Palindrome := by
  let high := Nat.digits 10 q
  have hn : high ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne'
  have hds : ∀ d ∈ high, d < 10 := fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h
  have hout : ∀ d ∈ outer, d < 10 := by
    intro d hd
    apply hds
    change d ∈ Nat.digits 10 q
    rw [hs]
    exact List.mem_append_right center hd
  have hval : Nat.ofDigits 10 (outer.reverse ++ high) =
      10 ^ outer.length * q + reverseBlock outer.length (Nat.ofDigits 10 outer) := by
    rw [Nat.ofDigits_append, List.length_reverse, reverseBlock_ofDigits outer hout,
      Nat.ofDigits_digits]; omega
  rw [← hval, Nat.digits_ofDigits, List.Palindrome.iff_reverse_eq]
  · change (outer.reverse ++ Nat.digits 10 q).reverse = outer.reverse ++ Nat.digits 10 q
    rw [hs]
    simp [hc, List.append_assoc]
  · decide
  · intro d hd
    exact (List.mem_append.mp hd).elim (fun h => hout d (List.mem_reverse.mp h)) (hds d)
  · intro h
    simpa only [List.getLast_append_of_right_ne_nil _ _ hn] using Nat.getLast_digit_ne_zero 10 hq.ne'

private theorem even_pal (w q : ℕ) (hq : 0 < q) (hlen : (Nat.digits 10 q).length = w) :
    (Nat.digits 10 (evenPrefix w q)).Palindrome := by
  simpa only [evenPrefix, hlen, Nat.ofDigits_digits] using
    prefix_pal hq [] (Nat.digits 10 q) rfl rfl

private theorem odd_pal (w q : ℕ) (hq : 0 < q) (hlen : (Nat.digits 10 (q / 10)).length = w) :
    (Nat.digits 10 (oddPrefix w q)).Palindrome := by
  simpa only [oddPrefix, hlen, Nat.ofDigits_digits] using
    prefix_pal hq [q % 10] (Nat.digits 10 (q / 10))
      (Nat.digits_eq_cons_digits_div (by decide) hq.ne') rfl

private theorem cover {x a z g : ℕ} (f : ℕ → ℕ) (haz : a ≤ z) (hg : 2 ≤ g)
    (hfirst : f a ≤ x + 1) (hlast : x ≤ f z)
    (hpal : ∀ q, a ≤ q → q ≤ z → (Nat.digits 10 (f q)).Palindrome)
    (hgap : ∀ q, a ≤ q → q < z → f (q + 1) ≤ f q + g) :
    ∃ p, (Nat.digits 10 p).Palindrome ∧ 2 * Nat.dist x p ≤ g := by
  classical
  have good : ∃ q, a ≤ q ∧ q ≤ z ∧ x ≤ f q := ⟨z, haz, le_rfl, hlast⟩
  let q := Nat.find good
  obtain ⟨above, below, right⟩ : a ≤ q ∧ q ≤ z ∧ x ≤ f q := Nat.find_spec good
  by_cases he : q = a
  · rw [he] at right
    exact ⟨f a, hpal a le_rfl haz, by unfold Nat.dist; omega⟩
  have hm : a ≤ q - 1 := by omega
  have smaller : q - 1 < Nat.find good := by change q - 1 < q; omega
  have left : f (q - 1) < x := by
    by_contra! not_lt
    exact Nat.find_min good smaller ⟨hm, by omega, not_lt⟩
  have gap := hgap (q - 1) hm (by omega)
  rw [show q - 1 + 1 = q by omega] at gap
  by_cases chooseLeft : x - f (q - 1) ≤ f q - x
  · exact ⟨f (q - 1), hpal _ hm (by omega), by unfold Nat.dist; omega⟩
  · exact ⟨f q, hpal _ above below, by unfold Nat.dist; omega⟩

/-- `r=1` covers even lengths and `r=10` includes the central digit in the prefix. -/
private theorem cover_length {x r : ℕ} (m : ℕ) (hr : r = 1 ∨ r = 10)
    (hlo : r * 10 ^ m * 10 ^ (m + 1) ≤ x) (hhi : x < r * 10 ^ (m + 1) * 10 ^ (m + 1)) :
    ∃ p, (Nat.digits 10 p).Palindrome ∧ 2 * Nat.dist x p ≤ 11 * 10 ^ m := by
  let a := r * 10 ^ m
  let z := r * 10 ^ (m + 1) - 1
  let f := fun q : ℕ => 10 ^ (m + 1) * q + reverseBlock (m + 1) (q / r)
  have hrpos : 0 < r := by rcases hr with h | h <;> omega
  have hu : 0 < 10 ^ m := by positivity
  have haz : a ≤ z := by
    dsimp [a, z]; rw [pow_succ]; rcases hr with h | h <;> rw [h] <;> omega
  have hzp : z + 1 = r * 10 ^ (m + 1) := by
    dsimp [z]
    exact Nat.sub_add_cancel (Nat.mul_pos hrpos (by positivity))
  apply cover f haz (by omega)
  · have hdiv : a / r = 10 ^ m := Nat.mul_div_cancel_left _ hrpos
    have hbase : 10 ^ (m + 1) * a ≤ x := by simpa [a, Nat.mul_comm] using hlo
    dsimp only [f]
    rw [hdiv, reverseBlock_first]
    omega
  · have hdiv : z / r = 10 ^ (m + 1) - 1 := by
      dsimp [z]; rcases hr with h | h <;> rw [h] <;> omega
    have hh : f z + 1 = r * 10 ^ (m + 1) * 10 ^ (m + 1) := by
      calc
        _ = 10 ^ (m + 1) * z + 10 ^ (m + 1) := by
          dsimp only [f]
          rw [hdiv, reverseBlock_last]
          have : 0 < 10 ^ (m + 1) := by positivity
          omega
        _ = 10 ^ (m + 1) * (z + 1) := by ring
        _ = _ := by rw [hzp]; ring
    omega
  · intro q l u
    have hposA : 0 < a := Nat.mul_pos hrpos hu
    have oulo : 10 ^ m ≤ q / r := (Nat.le_div_iff_mul_le hrpos).2 (by simpa [a, Nat.mul_comm] using l)
    have ouhi : q / r < 10 ^ (m + 1) := (Nat.div_lt_iff_lt_mul hrpos).2 (by rw [Nat.mul_comm]; omega)
    have hlen : (Nat.digits 10 (q / r)).length = m + 1 := by
      have := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).2 oulo
      have := (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 ouhi
      omega
    rcases hr with h | h
    · simpa only [f, h, Nat.div_one, evenPrefix] using even_pal (m + 1) q (by omega) (by simpa [h] using hlen)
    · simpa only [f, h, oddPrefix] using odd_pal (m + 1) q (by omega) (by simpa [h] using hlen)
  · intro q _ hq
    rcases hr with h | h
    · rw [h, one_mul] at hzp
      obtain ⟨j, hj, hg⟩ := even_gap m q (by omega)
      have coeff := Nat.mul_le_mul_left 11 (Nat.pow_le_pow_right (by decide : 0 < 10) hj)
      simpa only [f, h, Nat.div_one, evenPrefix] using (show evenPrefix (m + 1) (q + 1) ≤
        evenPrefix (m + 1) q + 11 * 10 ^ m by omega)
    · rw [h] at hzp
      have hq' : q + 1 < 10 ^ (m + 2) := by rw [pow_succ 10 (m + 1)]; omega
      rcases odd_gap m q hq' with hstep | ⟨j, hj, hstep⟩
      · have bound : oddPrefix (m + 1) (q + 1) ≤ oddPrefix (m + 1) q + 11 * 10 ^ m := by
          rw [hstep, pow_succ 10 m]
          omega
        simpa only [f, h, oddPrefix] using bound
      · have coeff := Nat.mul_le_mul_left 11 (Nat.pow_le_pow_right (by decide : 0 < 10) hj)
        simpa only [f, h, oddPrefix] using (show oddPrefix (m + 1) (q + 1) ≤
          oddPrefix (m + 1) q + 11 * 10 ^ m by omega)

/-- The optimal universal constant in the square-root bound, expressed without real numbers. -/
theorem exists_sharp_bound (x : ℕ) : ∃ p, (Nat.digits 10 p).Palindrome ∧
    40 * (Nat.dist x p) ^ 2 ≤ 121 * x := by
  by_cases hsmall : x < 10
  · refine ⟨x, ?_, by simp⟩
    interval_cases x <;> decide
  let d := (Nat.digits 10 x).length
  let m := (d - 2) / 2
  have hlen : 1 < d := (Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) x).2 (by simpa using (show 10 ≤ x by omega))
  have bottom : 10 ^ (d - 1) ≤ x := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).1 (by change d - 1 < d; omega)
  have top : x < 10 ^ d := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have par : d = (m + 1) + (m + 1) ∨ d = (m + 1) + (m + 1) + 1 := by dsimp [m]; omega
  obtain ⟨r, hr, lo, hi⟩ : ∃ r : ℕ, (r = 1 ∨ r = 10) ∧
      r * 10 ^ m * 10 ^ (m + 1) ≤ x ∧ x < r * 10 ^ (m + 1) * 10 ^ (m + 1) := by
    rcases par with he | he
    · rw [show d - 1 = m + (m + 1) by omega, pow_add] at bottom
      rw [he, pow_add] at top
      exact ⟨1, Or.inl rfl, by simpa using bottom, by simpa using top⟩
    · rw [show d - 1 = (m + 1) + (m + 1) by omega, pow_add] at bottom
      rw [he, pow_succ, pow_add] at top
      exact ⟨10, Or.inr rfl, by simpa [pow_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using bottom,
        by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using top⟩
  obtain ⟨p, hp, close⟩ := cover_length m hr lo hi
  refine ⟨p, hp, ?_⟩
  have base : 10 * (10 ^ m) ^ 2 ≤ x := by
    rw [pow_succ 10 m] at lo
    rcases hr with h | h <;> rw [h] at lo <;> nlinarith
  have hs := Nat.pow_le_pow_left close 2
  nlinarith

/-- A393111 itself, written as the minimum of all attained distances. -/
theorem power_two_sharp (n : ℕ) :
    40 * (sInf {d : ℕ | ∃ p : ℕ, (Nat.digits 10 p).Palindrome ∧ Nat.dist (2 ^ n) p = d}) ^ 2 ≤
      121 * 2 ^ n := by
  obtain ⟨p, hp, hb⟩ := exists_sharp_bound (2 ^ n)
  apply le_trans _ hb
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.sInf_le ⟨p, hp, rfl⟩


end A393111.Gaps

end

section

namespace OMA.S_oeis_a357045

namespace PrivateResearch

local instance (v : ℕ) : Decidable (Pal v) :=
  inferInstanceAs (Decidable (Nat.digits 10 v = (Nat.digits 10 v).reverse))

theorem nines_succ (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 9) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    omega

theorem pal_nines (k : ℕ) : Pal (10 ^ (k+1) - 1) := by
  have h := nines_succ (k+1)
  have hv : 10 ^ (k+1) - 1 = Nat.ofDigits 10 (List.replicate (k+1) 9) := by omega
  have hd := Nat.digits_ofDigits 10 (by decide) (List.replicate (k+1) 9)
    (by simp) (by simp)
  simp [Pal, hv, hd]

private theorem pal_pow_add_one (k : ℕ) : Pal (10 ^ (k+1) + 1) := by
  have hd := Nat.digits_append_zeroes_append_digits
    (b := 10) (n := 1) (m := 1) (k := k) (by decide) (by decide)
  have hone : Nat.digits 10 1 = [1] := by decide
  rw [hone] at hd
  simp only [List.length_singleton, mul_one, Nat.add_comm 1 k, Nat.add_comm 1 (_ ^ _)] at hd
  unfold Pal
  rw [← hd]
  simp

private theorem even_digits_dvd {k y : ℕ}
    (hl : 10 ^ (2*k+1) ≤ y) (hu : y < 10 ^ (2*k+2)) (hp : Pal y) : 11 ∣ y := by
  have h₁ := (Nat.lt_digits_length_iff (b := 10) (by decide) y).2 hl
  have h₂ := (Nat.digits_length_le_iff (b := 10) (by decide) y).2 hu
  apply Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp.symm)
  exact ⟨k+1, by omega⟩

/-- Both the seed and all later endpoints have a legal successor above any prescribed bound. -/
theorem successor_above (x B : ℕ) (hx : 0 < x) :
    ∃ y, B < y ∧ ¬ Pal y ∧ Pal (x+y) := by
  let k := x + B
  let R := 10 ^ (2*k+1)
  let T := 10 ^ (2*k+2)
  have hR : x + B < R := by
    calc x + B ≤ 2*k+1 := by dsimp [k]; omega
         _ < 10 ^ (2*k+1) := Nat.lt_pow_self (by decide)
  have hT : T = R * 10 := by dsimp [T, R]; rw [pow_succ]
  have hmod : T % 11 = 1 := by
    change 10 ^ (2 * (k+1)) % 11 = 1
    rw [pow_mul, Nat.pow_mod]
    norm_num
  by_cases hdiv : 11 ∣ x
  · have hx' : 11 ≤ x := Nat.le_of_dvd hx hdiv
    let y := T+1-x
    have hsum : x+y = T+1 := by dsimp [y]; omega
    have hy : R ≤ y ∧ y < T := by dsimp [y]; omega
    refine ⟨y, by omega, ?_, ?_⟩
    · intro hp
      have hydiv := even_digits_dvd hy.1 hy.2 hp
      omega
    · rw [hsum]
      exact pal_pow_add_one (2*k+1)
  · let y := T-1-x
    have hsum : x+y = T-1 := by dsimp [y]; omega
    have hy : R ≤ y ∧ y < T := by dsimp [y]; omega
    refine ⟨y, by omega, ?_, ?_⟩
    · intro hp
      have hydiv := even_digits_dvd hy.1 hy.2 hp
      omega
    · rw [hsum]
      exact pal_nines (2*k+1)

theorem infinite_successors (x : ℕ) (hx : 0 < x) :
    {y : ℕ | ¬ Pal y ∧ Pal (x+y)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨y,hB,hy,hs⟩ := successor_above x B hx
  exact ⟨y, ⟨hy, hs⟩, hB⟩

theorem next_spec (L : List ℕ) (h : 0 < L.getLastD 0) :
    ¬ Pal (next L) ∧ next L ∉ L ∧ Pal (L.getLastD 0 + next L) := by
  apply Nat.sInf_mem (s := {m : ℕ | ¬ Pal m ∧ m ∉ L ∧ Pal (L.getLastD 0 + m)})
  obtain ⟨y,hy,hp,hs⟩ := successor_above (L.getLastD 0) L.sum h
  exact ⟨y, hp, fun hm ↦ hy.not_ge (List.le_sum_of_mem hm), hs⟩

theorem next_le {L : List ℕ} {m : ℕ}
    (hm : ¬ Pal m) (hf : m ∉ L) (hc : Pal (L.getLastD 0 + m)) : next L ≤ m :=
  Nat.sInf_le (s := {m : ℕ | ¬ Pal m ∧ m ∉ L ∧ Pal (L.getLastD 0 + m)}) ⟨hm,hf,hc⟩

theorem endpoint_pos (k : ℕ) : 0 < (terms k).getLastD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp := (next_spec (terms k) ih).1
    have h0 : Pal 0 := rfl
    have hne : next (terms k) ≠ 0 := fun he ↦ hp (he ▸ h0)
    simpa [terms] using Nat.pos_of_ne_zero hne

theorem history_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hf := (next_spec (terms k) (endpoint_pos k)).2.1
    rw [terms, List.nodup_append_comm]
    simpa using And.intro hf ih

/-- A target adjacent to the endpoint is chosen as soon as every smaller allowable value is used. -/
theorem take_least_missing {k m : ℕ} (hm : ¬ Pal m) (hf : m ∉ terms k)
    (hc : Pal ((terms k).getLastD 0 + m))
    (hl : ∀ v < m, ¬ Pal v → v ∈ terms k) : next (terms k) = m := by
  have hn := next_spec (terms k) (endpoint_pos k)
  have hu := next_le hm hf hc
  exact le_antisymm hu (le_of_not_gt fun hlt ↦ hn.2.1 (hl _ hlt hn.1))

theorem history_length (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

theorem index_of_next (k : ℕ) : a (k+2) = next (terms k) := by
  change (terms (k+1) ++ [_]).getD (k+1) 0 = _
  rw [List.getD_append _ _ _ _ (by rw [history_length]; omega)]
  change (terms k ++ [_]).getD (k+1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [history_length])]
  simp [history_length]

theorem index_of_endpoint (k : ℕ) : a (k+1) = (terms k).getLastD 0 := by
  cases k with
  | zero => rfl
  | succ k => simpa [terms] using index_of_next k

theorem seed_and_first_nonpal : a 1 = 1 ∧ a 2 = 10 := by
  refine ⟨rfl, (index_of_next 0).trans ?_⟩
  apply take_least_missing (by decide) (by decide) (by decide)
  intro v hv hn
  exfalso
  apply hn
  interval_cases v <;> decide

theorem grow_history {i j v : ℕ} (hij : i ≤ j) (hv : v ∈ terms i) :
    v ∈ terms j := by
  induction j, hij using Nat.le_induction with
  | base => exact hv
  | succ j _ ih => exact List.mem_append_left _ ih

private theorem next_in_later {i j : ℕ} (hij : i < j) : next (terms i) ∈ terms j := by
  apply grow_history (i := i+1) hij
  simp [terms]

theorem injective_steps : Function.Injective (fun i ↦ next (terms i)) := by
  have hne : ∀ i j : ℕ, i < j → next (terms i) ≠ next (terms j) := by
    intro i j hij he
    exact (next_spec (terms j) (endpoint_pos j)).2.1 (he ▸ next_in_later hij)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hne i j hij he)
  · exact hij
  · exact False.elim (hne j i hij he.symm)

theorem index_in_history {m k : ℕ} (h : m ∈ terms k) :
    ∃ i ≤ k, a (i+1) = m := by
  induction k with
  | zero =>
    have he : m = 1 := by simpa [terms] using h
    exact ⟨0, by decide, he.symm⟩
  | succ k ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i, by omega, he⟩
    · have he : m = next (terms k) := List.mem_singleton.mp h
      exact ⟨k+1, le_rfl, (index_of_next k).trans he.symm⟩

theorem index_of_mem {m k : ℕ} (h : m ∈ terms k) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨i,_,he⟩ := index_in_history h
  exact ⟨i+1, by omega, he⟩

/-- Each compatible endpoint before a missed target pays for a distinct smaller non-palindrome. -/
theorem prehit_bound {m N : ℕ} (hm : ¬ Pal m) (hmiss : m ∉ terms N) (I : Finset ℕ)
    (hi : ∀ i ∈ I, i < N) (hc : ∀ i ∈ I, Pal (a (i+1) + m)) :
    I.card ≤ ((Finset.range m).filter (fun v ↦ ¬ Pal v)).card := by
  classical
  calc I.card = (I.image (fun i ↦ next (terms i))).card :=
         (Finset.card_image_of_injective I injective_steps).symm
       _ ≤ _ := by
         apply Finset.card_le_card
         intro v hv
         obtain ⟨i, him, rfl⟩ := Finset.mem_image.mp hv
         have hiN := hi i him
         have hf : m ∉ terms i := fun h ↦ hmiss (grow_history hiN.le h)
         have hadj := hc i him
         rw [index_of_endpoint] at hadj
         have hle := next_le hm hf hadj
         have hne : next (terms i) ≠ m := fun he ↦ hmiss (he ▸ next_in_later hiN)
         have hnp := (next_spec (terms i) (endpoint_pos i)).1
         exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hle hne), hnp⟩

/-- Infinitely many actual compatible endpoints suffice for a target to occur. -/
theorem occurrence_of_infinite_encounters {m : ℕ} (hm : ¬ Pal m)
    (h : {i : ℕ | Pal (a (i+1) + m)}.Infinite) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  by_contra hmiss
  have hf : ∀ k, m ∉ terms k := fun _ hmem ↦ hmiss (index_of_mem hmem)
  apply h
  refine ((Set.finite_Iio m).preimage injective_steps.injOn).subset ?_
  intro i hi
  have hc : Pal (a (i+1) + m) := hi
  rw [index_of_endpoint] at hc
  have hle := next_le hm (hf i) hc
  have hne : next (terms i) ≠ m := fun he ↦ hf (i+1) (he ▸ next_in_later (Nat.lt_succ_self i))
  exact lt_of_le_of_ne hle hne

/-- The higher digits of the quotient are the original digits after dropping the low block. -/
private theorem digits_of_quotient (v h : ℕ) :
    Nat.digits 10 (v / 10^h) = (Nat.digits 10 v).drop h := by
  rw [Nat.self_div_pow_eq_ofDigits_drop h v (by decide)]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_drop hd)
  · intro hn
    rw [List.getLast_drop]
    apply Nat.getLast_digit_ne_zero
    intro hv
    simp [hv] at hn

/-- A half-prefix block contains at most one palindrome of the specified minimum length. -/
theorem unique_in_block {p q h : ℕ} (hp : Pal p) (hq : Pal q)
    (hl : 2*h ≤ (Nat.digits 10 p).length) (hb : p / 10^h = q / 10^h) : p = q := by
  unfold Pal at hp hq
  have hs := congrArg (Nat.digits 10) hb
  rw [digits_of_quotient, digits_of_quotient] at hs
  have hslen := congrArg List.length hs
  simp only [List.length_drop] at hslen
  have ht := congrArg List.reverse hs
  simp only [List.reverse_drop, ← hp, ← hq] at ht
  have hw := congrArg (List.take h) ht
  simp only [List.take_take, Nat.min_eq_left (show h ≤ (Nat.digits 10 p).length - h by omega),
    Nat.min_eq_left (show h ≤ (Nat.digits 10 q).length - h by omega)] at hw
  have hd : Nat.digits 10 p = Nat.digits 10 q := by
    calc Nat.digits 10 p = (Nat.digits 10 p).take h ++ (Nat.digits 10 p).drop h :=
           (List.take_append_drop _ _).symm
         _ = _ := by rw [hw, hs, List.take_append_drop]
  exact Nat.digits_inj_iff.mp hd

private theorem quotient_after_sub {p h m : ℕ} (hb : m ≤ p % 10^h) :
    (p-m) / 10^h = p / 10^h := by
  have hbpos : 0 < 10^h := by positivity
  have hlo := Nat.mod_lt p hbpos
  have hv := Nat.mod_add_div p (10^h)
  have heq : p-m = (p % 10^h - m) + 10^h * (p / 10^h) := by omega
  rw [heq, Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Subtracting within the low block of a sufficiently long palindrome produces a non-palindrome. -/
theorem block_successor {p h m : ℕ} (hp : Pal p) (hl : 2*h ≤ (Nat.digits 10 p).length)
    (hm : 0 < m) (hb : m ≤ p % 10^h) : ¬ Pal (p-m) ∧ Pal ((p-m)+m) := by
  have hmp := hb.trans (Nat.mod_le p (10^h))
  refine ⟨?_, by simpa [Nat.sub_add_cancel hmp] using hp⟩
  intro hy
  have hsame := unique_in_block hp hy hl (quotient_after_sub hb).symm
  omega

/-- A finite set of visited neighbors of an omitted non-palindrome has at most m members. -/
theorem visited_neighbor_bound {m : ℕ} (hm : ¬ Pal m)
    (hmiss : ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = m) (S : Finset ℕ)
    (hv : ∀ y ∈ S, ∃ i : ℕ, a (i+1) = y) (hc : ∀ y ∈ S, Pal (y+m)) :
    S.card ≤ m := by
  classical
  let idx (y : ℕ) := if hy : y ∈ S then (hv y hy).choose else 0
  have hidx (y : ℕ) (hy : y ∈ S) : a (idx y + 1) = y := by
    simp only [idx, dif_pos hy]
    exact (hv y hy).choose_spec
  have hf : ∀ k, m ∉ terms k := fun _ hmem ↦ hmiss (index_of_mem hmem)
  have hle : S.card ≤ (Finset.range m).card := by
    apply Finset.card_le_card_of_injOn (fun y ↦ next (terms (idx y)))
    · intro y hy
      have ha : Pal ((terms (idx y)).getLastD 0 + m) := by
        rw [← index_of_endpoint, hidx y hy]
        exact hc y hy
      have hle := next_le hm (hf (idx y)) ha
      have hne : next (terms (idx y)) ≠ m := fun he ↦
        hf (idx y + 1) (he ▸ next_in_later (Nat.lt_succ_self (idx y)))
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne)
    · intro y hy z hz he
      have hi : idx y = idx z := injective_steps he
      exact (hidx y hy).symm.trans ((congrArg (fun i ↦ a (i+1)) hi).trans (hidx z hz))
  simpa using hle

/-- For a finite prefix, one additional compatible endpoint can be the final element. -/
theorem prefix_neighbor_bound {m N : ℕ} (hm : ¬ Pal m) (hmiss : m ∉ terms N)
    (S : Finset ℕ) (hv : ∀ y ∈ S, y ∈ terms N) (hc : ∀ y ∈ S, Pal (y+m)) :
    S.card ≤ m+1 := by
  classical
  have hchoose (y : ℕ) (hy : y ∈ S) := index_in_history (hv y hy)
  let idx (y : ℕ) := if hy : y ∈ S then (hchoose y hy).choose else 0
  have hidx (y : ℕ) (hy : y ∈ S) : idx y ≤ N ∧ a (idx y + 1) = y := by
    simp only [idx, dif_pos hy]
    exact (hchoose y hy).choose_spec
  have hle : S.card ≤ (Finset.range (m+1)).card := by
    apply Finset.card_le_card_of_injOn (fun y ↦ next (terms (idx y)))
    · intro y hy
      have hh := hidx y hy
      have ha : Pal ((terms (idx y)).getLastD 0 + m) := by
        rw [← index_of_endpoint, hh.2]
        exact hc y hy
      have hf : m ∉ terms (idx y) := fun h ↦ hmiss (grow_history hh.1 h)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (next_le hm hf ha))
    · intro y hy z hz he
      have hi : idx y = idx z := injective_steps he
      exact (hidx y hy).2.symm.trans ((congrArg (fun i ↦ a (i+1)) hi).trans (hidx z hz).2)
  simpa using hle

def Appears (y : ℕ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a n = y

noncomputable def omittedUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter (fun y ↦ ¬ Pal y ∧ ¬ Appears y)

private theorem mem_omitted {y X : ℕ} : y ∈ omittedUpTo X ↔ y ≤ X ∧ ¬ Pal y ∧ ¬ Appears y := by
  classical
  simp [omittedUpTo]

private theorem used_reflections_le {m : ℕ} (hm : ¬ Pal m) (hmiss : ¬ Appears m)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Pal p ∧ m ≤ p) (V : Finset ℕ) (hV : V ⊆ P)
    (hv : ∀ p ∈ V, Appears (p-m)) : V.card ≤ m := by
  classical
  have hge {p : ℕ} (h : p ∈ V) : m ≤ p := (hp p (hV h)).2
  calc V.card = (V.image (fun p ↦ p-m)).card := by
         symm
         apply Finset.card_image_of_injOn
         intro p hp' q hq' he
         have := hge hp'
         have := hge hq'
         dsimp at he
         omega
       _ ≤ m := by
         apply visited_neighbor_bound hm hmiss
         · intro y hy
           obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hy
           obtain ⟨n, hn, he⟩ := hv p hp'
           exact ⟨n-1, by rwa [Nat.sub_add_cancel hn]⟩
         · intro y hy
           obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hy
           rw [Nat.sub_add_cancel (hge hp')]
           exact (hp p (hV hp')).1

/-- Disjoint decimal blocks amplify a finite count of permanent omissions. -/
theorem propagate_blocks {h X Y : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, Pal p ∧ 2*h ≤ (Nat.digits 10 p).length ∧ Y ≤ p % 10^h ∧ p ≤ X) :
    (omittedUpTo Y).card * (P.card - Y) ≤ (omittedUpTo X).card := by
  classical
  let row (m : ℕ) := P.filter (fun p ↦ ¬ Appears (p-m))
  have hrow (m : ℕ) (hm : m ∈ omittedUpTo Y) : P.card-Y ≤ (row m).card := by
    obtain ⟨hY, hnp, hmiss⟩ := mem_omitted.mp hm
    have hle := used_reflections_le hnp hmiss P
      (fun p hp ↦ ⟨(hP p hp).1, hY.trans ((hP p hp).2.2.1.trans (Nat.mod_le _ _))⟩)
      (P.filter (fun p ↦ Appears (p-m))) (Finset.filter_subset _ _)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
    have heq := Finset.card_filter_add_card_filter_not (s := P) (fun p ↦ Appears (p-m))
    dsimp [row]
    omega
  calc (omittedUpTo Y).card * (P.card-Y) = ∑ _ ∈ omittedUpTo Y, (P.card-Y) := by simp
       _ ≤ ∑ m ∈ omittedUpTo Y, (row m).card := Finset.sum_le_sum hrow
       _ = ((omittedUpTo Y).sigma row).card := (Finset.card_sigma _ _).symm
       _ ≤ (omittedUpTo X).card := by
         apply Finset.card_le_card_of_injOn (fun z : Σ _m : ℕ, ℕ ↦ z.2-z.1)
         · rintro ⟨m,p⟩ hz
           obtain ⟨hm,hp⟩ := Finset.mem_sigma.mp hz
           obtain ⟨hY,hnp,_⟩ := mem_omitted.mp hm
           obtain ⟨hpP,hu⟩ := Finset.mem_filter.mp hp
           obtain ⟨hpal,hlen,hrem,hX⟩ := hP p hpP
           have hmpos : 0 < m := Nat.pos_of_ne_zero (fun he ↦ hnp (he ▸ (rfl : Pal 0)))
           exact mem_omitted.mpr ⟨(Nat.sub_le _ _).trans hX,
             (block_successor hpal hlen hmpos (hY.trans hrem)).1, hu⟩
         · rintro ⟨m,p⟩ ha ⟨n,q⟩ hb he
           obtain ⟨hm,hp⟩ := Finset.mem_sigma.mp ha
           obtain ⟨hn,hq⟩ := Finset.mem_sigma.mp hb
           have hpp := hP p (Finset.mem_filter.mp hp).1
           have hqq := hP q (Finset.mem_filter.mp hq).1
           have hmle : m ≤ p % 10^h := (mem_omitted.mp hm).1.trans hpp.2.2.1
           have hnle : n ≤ q % 10^h := (mem_omitted.mp hn).1.trans hqq.2.2.1
           change p-m = q-n at he
           have hdiv := congrArg (fun x ↦ x / 10^h) he
           rw [quotient_after_sub hmle, quotient_after_sub hnle] at hdiv
           have hpq := unique_in_block hpp.1 hqq.1 hpp.2.1 hdiv
           have hmp : m ≤ p := hmle.trans (Nat.mod_le _ _)
           have hnq : n ≤ q := hnle.trans (Nat.mod_le _ _)
           have hmn : m = n := by omega
           cases hmn
           cases hpq
           rfl

end PrivateResearch
end OMA.S_oeis_a357045

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

/-- Each value counted as seen occurs at an endpoint whose past is also counted. -/
def HasHistory (seen : ℕ → Prop) : Prop :=
  ∀ v, seen v → ∃ i : ℕ, a (i+1) = v ∧ ∀ m ∈ terms i, seen m

theorem full_history : HasHistory Appears := by
  rintro v ⟨n, hn, h⟩
  exact ⟨n-1, by rwa [Nat.sub_add_cancel hn], fun _ hm ↦ index_of_mem hm⟩

theorem prefix_history (N : ℕ) : HasHistory (fun v ↦ v ∈ terms N) := by
  intro v hv
  obtain ⟨i, hi, h⟩ := index_in_history hv
  exact ⟨i, h, fun _ hm ↦ grow_history hi hm⟩

noncomputable def holes (seen : ℕ → Prop) (B : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (B+1)).filter (fun m ↦ ¬ Pal m ∧ ¬ seen m)

theorem mem_holes {seen : ℕ → Prop} {B m : ℕ} :
    m ∈ holes seen B ↔ m ≤ B ∧ ¬ Pal m ∧ ¬ seen m := by
  classical
  simp [holes]

/-- Each seen endpoint adjacent to any of the holes costs one distinct successor. -/
theorem pooled_neighbors {seen : ℕ → Prop} (hist : HasHistory seen) (B : ℕ)
    (S : Finset ℕ) (adj : ∀ y ∈ S, seen y ∧ ∃ m ∈ holes seen B, Pal (y+m)) :
    S.card ≤ B+1 := by
  classical
  let idx (y : ℕ) := if hy : y ∈ S then (hist y (adj y hy).1).choose else 0
  have spec {y : ℕ} (hy : y ∈ S) : a (idx y+1) = y ∧ ∀ m ∈ terms (idx y), seen m := by
    simpa only [idx, dif_pos hy] using (hist y (adj y hy).1).choose_spec
  calc S.card ≤ (Finset.range (B+1)).card := by
         apply Finset.card_le_card_of_injOn (fun y ↦ next (terms (idx y)))
         · intro y hy
           obtain ⟨m, hm, hsum⟩ := (adj y hy).2
           obtain ⟨hB, hp, hmiss⟩ := mem_holes.mp hm
           rw [← (spec hy).1, index_of_endpoint] at hsum
           have hle := next_le hp (fun h ↦ hmiss ((spec hy).2 m h)) hsum
           exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle.trans hB))
         · intro y hy z hz h
           have he := injective_steps h
           exact (spec hy).1.symm.trans ((congrArg (fun i ↦ a (i+1)) he).trans (spec hz).1)
       _ = B+1 := Finset.card_range _

/-- Positive palindromes at or below the outer cutoff. -/
noncomputable def centers (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter Pal

theorem mem_centers {p X : ℕ} : p ∈ centers X ↔ (1 ≤ p ∧ p ≤ X) ∧ Pal p := by
  classical
  simp [centers]

noncomputable def previousPal (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).filter Pal).sup id

theorem le_previousPal {q p : ℕ} (hq : Pal q) (h : q < p) : q ≤ previousPal p := by
  classical
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hq⟩)

/-- Number of natural numbers strictly between p and the last palindrome below it. -/
noncomputable def width (p : ℕ) : ℕ := p - (previousPal p + 1)

private theorem in_gap {m p : ℕ} (hpos : 0 < m) (hm : m ≤ width p) :
    previousPal p < p-m ∧ p-m < p ∧ m ≤ p := by
  unfold width at hm
  omega

theorem forced_from_gap {i p m : ℕ} (hp : Pal p) (hm : ¬ Pal m) (hwidth : m ≤ width p)
    (ha : a (i+1) = p-m) : m ∈ terms (i+1) := by
  by_cases hseen : m ∈ terms i
  · exact grow_history (Nat.le_succ _) hseen
  have hpos : 0 < m := Nat.pos_of_ne_zero (fun h ↦ hm (h ▸ (rfl : Pal 0)))
  obtain ⟨hl, _, hmp⟩ := in_gap hpos hwidth
  rw [index_of_endpoint] at ha
  have hsum : Pal ((terms i).getLastD 0 + m) := by rwa [ha, Nat.sub_add_cancel hmp]
  have hle := next_le hm hseen hsum
  have hnext := (next_spec (terms i) (endpoint_pos i)).2.2
  rw [ha] at hnext
  have he : next (terms i) = m := by
    by_contra hne
    have hlt : p-m + next (terms i) < p := by omega
    have := le_previousPal hnext hlt
    omega
  simp [terms, he]

def GapExceptions (seen : ℕ → Prop) (ends : Finset ℕ) : Prop :=
  ∀ p m, Pal p → ¬ Pal m → m ≤ width p → ¬ seen m → seen (p-m) → p-m ∈ ends

theorem full_exceptions : GapExceptions Appears ∅ := by
  rintro p m hp hm hw hmiss ⟨n, hn, hv⟩
  have he : a (n-1+1) = p-m := by rwa [Nat.sub_add_cancel hn]
  exact (hmiss (index_of_mem (forced_from_gap hp hm hw he))).elim

theorem prefix_exceptions (N : ℕ) : GapExceptions (fun v ↦ v ∈ terms N) {a (N+1)} := by
  intro p m hp hm hw hmiss hy
  obtain ⟨i, hi, ha⟩ := index_in_history hy
  rcases hi.lt_or_eq with h | rfl
  · exact (hmiss (grow_history h (forced_from_gap hp hm hw ha))).elim
  · exact Finset.mem_singleton.mpr ha.symm

/-- Every reflected omission stays omitted, except possibly the last endpoint of a prefix. -/
theorem gap_recurrence {seen : ℕ → Prop} {ends : Finset ℕ}
    (exceptional : GapExceptions seen ends) (X B : ℕ) :
    ∑ p ∈ centers X, (holes seen (min (width p) B)).card ≤
      (holes seen X).card + ends.card := by
  classical
  let cells := (centers X).sigma (fun p ↦ holes seen (min (width p) B))
  let point (z : Σ _ : ℕ, ℕ) := z.1-z.2
  have cell {z : Σ _ : ℕ, ℕ} (hz : z ∈ cells) :
      z.1 ≤ X ∧ Pal z.1 ∧ z.2 ∈ holes seen B ∧
        previousPal z.1 < point z ∧ point z < z.1 ∧ z.2 ≤ z.1 := by
    obtain ⟨hp, hm⟩ := Finset.mem_sigma.mp hz
    obtain ⟨⟨_, hX⟩, hc⟩ := mem_centers.mp hp
    obtain ⟨hw, hnp, hu⟩ := mem_holes.mp hm
    have hpos : 0 < z.2 := Nat.pos_of_ne_zero (fun h ↦ hnp (h ▸ (rfl : Pal 0)))
    exact ⟨hX, hc, mem_holes.mpr ⟨le_trans hw (min_le_right _ _), hnp, hu⟩,
      in_gap hpos (le_trans hw (min_le_left _ _))⟩
  have hinj : Set.InjOn point cells := by
    rintro ⟨p,m⟩ ha ⟨q,n⟩ hb he
    obtain ⟨_, hpal, _, hpm, hmp, hmle⟩ := cell ha
    obtain ⟨_, hqal, _, hqn, hnq, hnle⟩ := cell hb
    change p-m = q-n at he
    dsimp [point] at hpm hmp hqn hnq hmle hnle hpal hqal
    have hpq : p = q := by
      rcases lt_trichotomy p q with h | h | h
      · have := le_previousPal hpal h
        omega
      · exact h
      · have := le_previousPal hqal h
        omega
    subst q
    have : m = n := by omega
    subst n
    rfl
  let pts := cells.image point
  have counted : (∑ p ∈ centers X, (holes seen (min (width p) B)).card) = pts.card := by
    rw [show pts.card = cells.card from Finset.card_image_of_injOn hinj, Finset.card_sigma]
  have hvis : (pts.filter seen).card ≤ ends.card := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hc, _, _, _, _⟩ := cell hz
    obtain ⟨hw, hm, hmiss⟩ := mem_holes.mp (Finset.mem_sigma.mp hz).2
    exact exceptional z.1 z.2 hc hm (hw.trans (min_le_left _ _)) hmiss hs
  have hfree : (pts.filter (fun y ↦ ¬ seen y)).card ≤ (holes seen X).card := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hX, _, _, hl, hu, _⟩ := cell hz
    exact mem_holes.mpr ⟨hu.le.trans hX, fun h ↦ hl.not_ge (le_previousPal h hu), hs⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := pts) seen
  omega

theorem permanent_gap_sum (X : ℕ) :
    ∑ p ∈ centers X, (holes Appears (width p)).card ≤ (holes Appears X).card := by
  have h := gap_recurrence full_exceptions X X
  simpa only [Finset.card_empty, Nat.add_zero] using
    (calc ∑ p ∈ centers X, (holes Appears (width p)).card =
            ∑ p ∈ centers X, (holes Appears (min (width p) X)).card := by
              apply Finset.sum_congr rfl
              intro p hp
              have hw : width p ≤ p := Nat.sub_le _ _
              rw [min_eq_left (hw.trans (mem_centers.mp hp).1.2)]
          _ ≤ _ := h)

theorem prefix_gap_sum (N X : ℕ) :
    ∑ p ∈ centers X, (holes (fun v ↦ v ∈ terms N) (width p)).card ≤
      (holes (fun v ↦ v ∈ terms N) X).card + 1 := by
  have h := gap_recurrence (prefix_exceptions N) X X
  simpa only [Finset.card_singleton] using
    (calc ∑ p ∈ centers X, (holes (fun v ↦ v ∈ terms N) (width p)).card =
            ∑ p ∈ centers X, (holes (fun v ↦ v ∈ terms N) (min (width p) X)).card := by
              apply Finset.sum_congr rfl
              intro p hp
              have hw : width p ≤ p := Nat.sub_le _ _
              rw [min_eq_left (hw.trans (mem_centers.mp hp).1.2)]
          _ ≤ _ := h)

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace A393111

private theorem hasDistance (x : ℕ) : ∃ d : ℕ, ∃ p : ℕ,
    (Nat.digits 10 p).Palindrome ∧ Nat.dist x p = d :=
  ⟨x, 0, by simp [List.Palindrome.iff_reverse_eq], Nat.dist_zero_right x⟩

/-- Minimum absolute distance to a decimal palindrome, allowing the number itself. -/
noncomputable def nearestDistance (x : ℕ) : ℕ := by
  classical
  exact Nat.find (hasDistance x)

theorem nearestDistance_le (x p : ℕ) (hp : (Nat.digits 10 p).Palindrome) :
    nearestDistance x ≤ Nat.dist x p := by
  classical
  exact Nat.find_min' (hasDistance x) ⟨p, hp, rfl⟩

theorem nearestDistance_attained (x : ℕ) : ∃ p : ℕ,
    (Nat.digits 10 p).Palindrome ∧ Nat.dist x p = nearestDistance x := by
  classical
  exact Nat.find_spec (hasDistance x)

private theorem short_reverse {c : List ℕ} (h : c.length ≤ 1) : c.reverse = c := by
  cases c with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t => simp at h

/-- Reflect the outer half of the canonical digits while retaining their upper half. -/
theorem exists_mirror (x : ℕ) (hx : x ≠ 0) : ∃ p : ℕ,
    (Nat.digits 10 p).Palindrome ∧ Nat.dist x p < 10 ^ ((Nat.digits 10 x).length / 2) := by
  let ds := Nat.digits 10 x
  let m := ds.length / 2
  let low := ds.take m
  let high := ds.drop m
  let center := high.take (ds.length % 2)
  let outer := high.drop (ds.length % 2)
  have split : low ++ high = ds := List.take_append_drop ..
  have upper : center ++ outer = high := List.take_append_drop ..
  have low_len : low.length = m := by simp [low, m, Nat.div_le_self]
  have outer_len : outer.length = m := by
    simp only [outer, high, List.length_drop, m]
    omega
  have center_rev : center.reverse = center := short_reverse (by
    simp only [center, List.length_take]
    omega)
  have ds_ne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
  have high_ne : high ≠ [] := by
    intro h
    have hzero : high.length = 0 := by simp [h]
    have hpos : 0 < ds.length := List.length_pos_iff.mpr ds_ne
    simp only [high, m, List.length_drop] at hzero
    omega
  have last_high : high.getLast high_ne ≠ 0 := by
    have h : ∀ hn : (low ++ high) ≠ [], (low ++ high).getLast hn ≠ 0 := by
      rw [split]
      exact fun _ => Nat.getLast_digit_ne_zero 10 hx
    simpa only [List.getLast_append_of_right_ne_nil _ _ high_ne] using
      h (by simp [high_ne])
  have high_digits : ∀ d ∈ high, d < 10 := fun _ h =>
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_drop h : _ ∈ ds)
  have reflected_digits : ∀ d ∈ outer.reverse, d < 10 := fun _ h =>
    high_digits _ (List.mem_of_mem_drop (List.mem_reverse.mp h : _ ∈ outer))
  have low_digits : ∀ d ∈ low, d < 10 := fun _ h =>
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take h : _ ∈ ds)
  let p := Nat.ofDigits 10 (outer.reverse ++ high)
  have expansion : Nat.digits 10 p = outer.reverse ++ high := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      exact (List.mem_append.mp hd).elim (reflected_digits d) (high_digits d)
    · intro h
      simpa only [List.getLast_append_of_right_ne_nil _ _ high_ne] using last_high
  refine ⟨p, ?_, ?_⟩
  · rw [expansion, List.Palindrome.iff_reverse_eq, ← upper]
    simp [List.reverse_append, center_rev, List.append_assoc]
  · have xval : Nat.ofDigits 10 low + 10 ^ m * Nat.ofDigits 10 high = x := by
      calc
        _ = Nat.ofDigits 10 (low ++ high) := by rw [Nat.ofDigits_append, low_len]
        _ = x := by rw [split]; exact Nat.ofDigits_digits 10 x
    have left_bound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) low_digits
    have right_bound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) reflected_digits
    rw [low_len] at left_bound
    rw [List.length_reverse, outer_len] at right_bound
    change Nat.dist x (Nat.ofDigits 10 (outer.reverse ++ high)) < 10 ^ m
    rw [← xval, Nat.ofDigits_append, List.length_reverse, outer_len, Nat.dist_add_add_right]
    unfold Nat.dist
    omega

/-- A uniform square-root bound, including zero. -/
theorem distance_sq_le (x : ℕ) : (nearestDistance x) ^ 2 ≤ 10 * x := by
  by_cases hx : x = 0
  · subst x
    have h := nearestDistance_le 0 0 (by simp [List.Palindrome.iff_reverse_eq])
    simpa using h
  obtain ⟨p, hp, hclose⟩ := exists_mirror x hx
  have hd := lt_of_le_of_lt (nearestDistance_le x p hp) hclose
  calc
    (nearestDistance x) ^ 2 ≤ (10 ^ ((Nat.digits 10 x).length / 2)) ^ 2 :=
      Nat.pow_le_pow_left hd.le _
    _ ≤ 10 ^ (Nat.digits 10 x).length := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 10 * x := Nat.base_pow_length_digits_le 10 x (by decide) hx

theorem power_two_distance_sq (n : ℕ) : (nearestDistance (2 ^ n)) ^ 2 ≤ 10 * 2 ^ n :=
  distance_sq_le _

/-- Even decimal length rules out palindromic powers when the root is prime to 11. -/
theorem not_pal_of_even_length {b k : ℕ} (hb : ¬ 11 ∣ b)
    (hlen : Even (Nat.digits 10 (b ^ k)).length) : ¬ (Nat.digits 10 (b ^ k)).Palindrome :=
  fun h => hb ((by decide : Nat.Prime 11).dvd_of_dvd_pow (Nat.eleven_dvd_of_palindrome h hlen))

/-- These are precisely the divisibility-minimal exponents at least five. -/
def BasicExponent (d : ℕ) : Prop := d = 6 ∨ d = 8 ∨ d = 9 ∨ d.Prime ∧ 5 ≤ d

private theorem basic_divisor (k : ℕ) (hk : 5 ≤ k) : ∃ d, BasicExponent d ∧ d ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ k := Nat.minFac_dvd k
    by_cases hlarge : 5 ≤ p
    · exact ⟨p, Or.inr (Or.inr (Or.inr ⟨hp, hlarge⟩)), hpd⟩
    obtain ⟨m, hm⟩ := hpd
    have hp_small : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have hn : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      omega
    have hm_pos : 0 < m := by
      by_contra! hz
      have : m = 0 := by omega
      simp [this] at hm
      omega
    have less : m < k := by
      rcases hp_small with he | he <;> rw [hm, he] <;> omega
    by_cases hrec : 5 ≤ m
    · obtain ⟨d, hd, hdm⟩ := ih m less hrec
      exact ⟨d, hd, hdm.trans ⟨p, by simpa [Nat.mul_comm] using hm⟩⟩
    · rcases hp_small with he | he <;> rw [he] at hm <;> subst k <;>
        interval_cases m <;> first
        | omega
        | exact ⟨6, Or.inl rfl, by decide⟩
        | exact ⟨8, Or.inr (Or.inl rfl), by decide⟩
        | exact ⟨9, Or.inr (Or.inr (Or.inl rfl)), by decide⟩

/-- The left side reproduces the full merged statement. -/
theorem simmons_iff_basic :
    (∀ b k : ℕ, 2 ≤ b → 5 ≤ k → ¬ (Nat.digits 10 (b ^ k)).Palindrome) ↔
    (∀ b d : ℕ, 2 ≤ b → BasicExponent d → ¬ (Nat.digits 10 (b ^ d)).Palindrome) := by
  constructor
  · intro h b d hb hd
    apply h b d hb
    rcases hd with h | h | h | ⟨_, h⟩ <;> omega
  · intro h b k hb hk
    obtain ⟨d, hd, m, hm⟩ := basic_divisor k hk
    have hm_pos : 0 < m := by
      by_contra! hz
      have : m = 0 := by omega
      simp [this] at hm
      omega
    have hbpow : 2 ≤ b ^ m := by
      calc
        2 ≤ b ^ 1 := by simpa using hb
        _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm_pos
    simpa [hm, Nat.mul_comm d m, pow_mul] using h (b ^ m) d hbpow hd


end A393111

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

open Finset

noncomputable section

local instance : DecidablePred Pal := fun _ ↦ Classical.propDecidable _

private theorem card_complete_scales (h : ℕ) :
    ((range ((10^h)^2)).filter Pal).card ≤ 12*10^h := by
  classical
  induction h with
  | zero => exact (Finset.card_filter_le _ _).trans (by norm_num)
  | succ h ih =>
    let b := (10:ℕ)^h
    let small := (range (b^2)).filter Pal
    let band := (range ((10*b)^2)).filter (fun p ↦ b^2≤p ∧ Pal p)
    have bpos : 0<b := by dsimp [b]; positivity
    have cband : band.card ≤ 100*b := by
      calc
        band.card ≤ (range (100*b)).card := by
          apply Finset.card_le_card_of_injOn (fun p ↦ p/b)
          · intro p hp
            have below := mem_range.mp (mem_filter.mp hp).1
            exact mem_range.mpr ((Nat.div_lt_iff_lt_mul bpos).2 (by nlinarith only [below]))
          · intro p hp q hq eq
            obtain ⟨lo, palindrome⟩ := (mem_filter.mp hp).2
            have scale : (10:ℕ)^(2*h)=b^2 := by dsimp [b]; rw [← pow_mul,Nat.mul_comm]
            have digits := (Nat.lt_digits_length_iff (b:=10) (by decide) p).2 (scale ▸ lo)
            exact unique_in_block palindrome (mem_filter.mp hq).2.2 digits.le eq
        _ = _ := card_range _
    have cover : (range ((10*b)^2)).filter Pal ⊆ small ∪ band := by
      intro p hp
      obtain ⟨pr,pal⟩ := mem_filter.mp hp
      by_cases ab : p<b^2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr ab,pal⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨pr,by omega,pal⟩)
    have all := (card_le_card cover).trans (card_union_le _ _)
    change small.card ≤ 12*b at ih
    rw [show (10:ℕ)^h.succ=10*b from pow_succ' _ _]
    change ((range ((10*b)^2)).filter Pal).card ≤ 12*(10*b)
    omega

theorem centers_card_sqrt {X : ℕ} (hx : 1≤X) :
    ((centers X).card : ℝ) ≤ 120*Real.sqrt X := by
  classical
  let h := Nat.log 100 X
  let b := (10:ℕ)^h
  have power (n : ℕ) : (100:ℕ)^n=(10^n)^2 := by
    change (10^2:ℕ)^n=(10^n)^2
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have lower : b^2≤X := by
    have e := Nat.pow_log_le_self 100 (by omega : X≠0)
    simpa only [b,h,← power] using e
  have upper : X<(10^(h+1))^2 := by
    rw [← power]
    exact Nat.lt_pow_succ_log_self (by decide) X
  have sub : centers X ⊆ (range ((10^(h+1))^2)).filter Pal := by
    intro p hp
    obtain ⟨⟨_,le⟩,pal⟩ := mem_centers.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt upper),pal⟩
  have count := (card_le_card sub).trans (card_complete_scales (h+1))
  rw [pow_succ'] at count
  have scale : (b:ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by exact_mod_cast lower)
  have cn : ((centers X).card : ℝ) ≤ 120*(b:ℝ) := by
    exact_mod_cast (show (centers X).card≤120*b by change (centers X).card≤12*(10*b) at count; omega)
  linarith

theorem previous_lt {p : ℕ} (pos : 0<p) : previousPal p<p := by
  classical
  have k : previousPal p≤p-1 := by
    apply Finset.sup_le
    intro q hq
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    change q≤p-1
    omega
  omega

private theorem previous_succ (p : ℕ) :
    previousPal (p+1) = if Pal p then p else previousPal p := by
  classical
  unfold previousPal
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sup_insert]
    change max p _ = p
    apply max_eq_left
    apply Finset.sup_le
    intro q hq
    exact (Finset.mem_range.mp (Finset.mem_filter.mp hq).1).le
  · rfl

private theorem centers_succ (X : ℕ) :
    centers (X+1) = if Pal (X+1) then insert (X+1) (centers X) else centers X := by
  classical
  split_ifs with h <;> ext p <;> simp only [mem_centers,mem_insert]
  · constructor
    · rintro ⟨⟨pos,hi⟩,pal⟩
      rcases eq_or_lt_of_le hi with rfl | lt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨pos,by omega⟩,pal⟩
    · rintro (rfl | ⟨⟨pos,le⟩,pal⟩)
      · exact ⟨⟨by omega,le_rfl⟩,h⟩
      · exact ⟨⟨pos,by omega⟩,pal⟩
  · constructor
    · rintro ⟨⟨pos,le⟩,pal⟩
      have : p≠X+1 := fun eq ↦ h (eq ▸ pal)
      exact ⟨⟨pos,by omega⟩,pal⟩
    · rintro ⟨⟨pos,le⟩,pal⟩
      exact ⟨⟨pos,by omega⟩,pal⟩

/-- The gaps, including their right endpoints, tile the interval ending at the
last palindrome at most X. -/
theorem gap_width_sum (X : ℕ) :
    (∑ p ∈ centers X, width p) + (centers X).card = previousPal (X+1) := by
  classical
  induction X with
  | zero =>
    have emp : centers 0=∅ := by ext p; simp [mem_centers]; omega
    rw [emp,Finset.sum_empty,Finset.card_empty]
    change 0=previousPal 1
    have e := previous_lt (p:=1) (by decide)
    omega
  | succ X ih =>
    rw [previous_succ (X+1),centers_succ X]
    split_ifs with hp
    · have hn : X+1 ∉ centers X := fun e ↦ by have t := (mem_centers.mp e).1.2; omega
      rw [Finset.sum_insert hn,Finset.card_insert_of_notMem hn]
      rw [show width (X+1)=X+1-(previousPal (X+1)+1) by rfl]
      have e : previousPal (X+1)<X+1 := previous_lt (p:=X+1) (by omega)
      omega
    · exact ih

/-- A palindrome strictly below each t ≤ X+1 lies within 2*sqrt(10X)+1.
The midpoint used for the estimate stays below X. -/
private theorem mirror_below {X t : ℕ} (ht : 0<t) (hle : t≤X+1) :
    ∃ q, Pal q ∧ q<t ∧ t≤q+2*Nat.sqrt (10*X)+1 := by
  let b := Nat.sqrt (10*X)
  by_cases h : t≤b+1
  · exact ⟨0,rfl,ht,by omega⟩
  · let a := t-(b+1)
    obtain ⟨q,pal,dist⟩ := A393111.nearestDistance_attained a
    have target : A393111.nearestDistance a≤b := by
      apply Nat.le_sqrt.mpr
      have sq := A393111.distance_sq_le a
      have aX : a≤X := by dsimp [a]; omega
      nlinarith only [sq,aX]
    have close : Nat.dist a q≤b := dist ▸ target
    unfold Nat.dist at close
    have eq : t=a+b+1 := by dsimp [a]; omega
    exact ⟨q,(List.Palindrome.iff_reverse_eq.mp pal).symm,by omega,by omega⟩

private theorem radius_real {X : ℕ} (hx : 1≤X) :
    ((2*Nat.sqrt (10*X)+1 : ℕ) : ℝ) ≤ 9*Real.sqrt X := by
  let b := Nat.sqrt (10*X)
  have root : 1≤Real.sqrt (X:ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hx)
  have sq : (b:ℝ)^2≤10*(X:ℝ) := by exact_mod_cast Nat.sqrt_le' (10*X)
  have non := Real.sqrt_nonneg (X:ℝ)
  have bs : (b:ℝ)≤4*Real.sqrt X := by
    nlinarith only [sq, Real.sq_sqrt (Nat.cast_nonneg X), root, non, Nat.cast_nonneg (α:=ℝ) b,
      sq_nonneg ((b:ℝ)-4*Real.sqrt X)]
  change ((2*b+1:ℕ):ℝ) ≤ 9*Real.sqrt X
  push_cast
  linarith

theorem decimal_gap_geometry :
    ∃ C : ℝ, 1≤C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((centers X).card:ℝ) ≤ C*Real.sqrt X ∧
      (∀ p ∈ centers X, (width p:ℝ) ≤ C*Real.sqrt X) ∧
      (X:ℝ) ≤ (∑ p ∈ centers X, (width p:ℝ)) + C*Real.sqrt X := by
  refine ⟨130,by norm_num,1,?_⟩
  intro X hx
  have hc := centers_card_sqrt hx
  have sr := Real.sqrt_nonneg (X:ℝ)
  have radius := radius_real hx
  refine ⟨by linarith, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨pos,hi⟩,_⟩ := mem_centers.mp hp
    obtain ⟨q,hq,hqp,close⟩ := mirror_below (X:=X) (t:=p) pos (by omega)
    have lt := le_previousPal hq hqp
    have c : width p≤2*Nat.sqrt (10*X)+1 := by unfold width; omega
    have castc : (width p:ℝ)≤((2*Nat.sqrt (10*X)+1:ℕ):ℝ) := by exact_mod_cast c
    linarith
  · obtain ⟨q,hq,lt,close⟩ := mirror_below (X:=X) (t:=X+1) (by omega) le_rfl
    have low := le_previousPal hq lt
    have tiling := gap_width_sum X
    have c : X ≤ (∑ p ∈ centers X, width p) + (centers X).card + (2*Nat.sqrt (10*X)+1) := by omega
    have cr : (X:ℝ) ≤ (∑ p ∈ centers X, (width p:ℝ)) + (centers X).card + ((2*Nat.sqrt (10*X)+1:ℕ):ℝ) := by exact_mod_cast c
    linarith

end

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

/-- A nonpalindrome omitted by the full greedy walk. -/
def PermanentlyOmitted (x : ℕ) : Prop := ¬ Pal x ∧ ¬ Appears x

/-- Every sufficiently large palindrome has an omitted marker within L on each side. -/
def PalMarkers (T L : ℕ) : Prop :=
  ∀ p : ℕ, T ≤ p → Pal p →
    (∃ x : ℕ, x ≤ p ∧ p ≤ x + L ∧ PermanentlyOmitted x) ∧
    (∃ y : ℕ, p ≤ y ∧ y ≤ p + L ∧ PermanentlyOmitted y)

/-- Reflecting an omitted nonpalindrome inside an open palindrome gap forces another omission. -/
theorem reflect_omitted {q m : ℕ} (hq : Pal q) (hm : PermanentlyOmitted m) (hw : m ≤ width q) :
    PermanentlyOmitted (q-m) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h ↦ hm.1 (h ▸ (rfl : Pal 0)))
  have bounds : previousPal q < q-m ∧ q-m < q := by
    unfold width at hw
    omega
  refine ⟨fun hp ↦ bounds.1.not_ge (le_previousPal hp bounds.2), ?_⟩
  rintro ⟨n, hn, ha⟩
  have ha' : a (n-1+1) = q-m := by rwa [Nat.sub_add_cancel hn]
  exact hm.2 (index_of_mem (forced_from_gap hq hm.1 hw ha'))

private theorem next_pal_after (b : ℕ) :
    ∃ q : ℕ, b < q ∧ Pal q ∧ ∀ p, b < p → Pal p → q ≤ p := by
  classical
  have existsPal : ∃ q : ℕ, b < q ∧ Pal q := by
    obtain ⟨y, hy, _, hp⟩ := successor_above 1 b (by decide)
    exact ⟨1+y, by omega, hp⟩
  exact ⟨Nat.find existsPal, (Nat.find_spec existsPal).1, (Nat.find_spec existsPal).2,
    fun p hp hpal ↦ Nat.find_min' existsPal ⟨hp,hpal⟩⟩

/-- The square-root upper bound for gap widths makes each reflected interval strictly smaller. -/
theorem eventually_width_lt_previous :
    ∃ T : ℕ, ∀ q ≥ T, Pal q → width q < previousPal q := by
  obtain ⟨C, hC, T, geometry⟩ := decimal_gap_geometry
  obtain ⟨b : ℕ, hb⟩ := exists_nat_gt (2*C+3)
  refine ⟨max T (b^2+1), ?_⟩
  intro q hq hp
  have hT : T ≤ q := (le_max_left ..).trans hq
  have hb2 : b^2+1 ≤ q := (le_max_right ..).trans hq
  have hreal : (b : ℝ)^2 ≤ (q : ℝ) := by exact_mod_cast (show b^2 ≤ q by omega)
  have hs := Real.le_sqrt_of_sq_le hreal
  have hcenter : q ∈ centers q := mem_centers.mpr ⟨⟨by omega,le_rfl⟩,hp⟩
  have hw := (geometry q hT).2.1 q hcenter
  have hprod := mul_le_mul_of_nonneg_right
    (show 2*C+2 ≤ Real.sqrt (q:ℝ) by linarith) (Real.sqrt_nonneg (q:ℝ))
  have htwo : 2*(width q : ℝ)+1 < (q:ℝ) := by
    nlinarith only [hb, hC, hs, hw, hprod, Real.sq_sqrt (Nat.cast_nonneg q)]
  have hnat : 2*width q+1 < q := by exact_mod_cast htwo
  unfold width at *
  omega

/-- Uniform markers and shrinking gaps put an omitted value in every interval of a fixed size. -/
theorem syndetic_of_markers {T L : ℕ} (markers : PalMarkers T L)
    {T' : ℕ} (shrink : ∀ q ≥ T', Pal q → width q < previousPal q) :
    ∃ K : ℕ, ∀ u : ℕ, ∃ x, u ≤ x ∧ x ≤ u+K ∧ PermanentlyOmitted x := by
  classical
  obtain ⟨P, hPlarge, hPpal, _⟩ := next_pal_after (max T T')
  let K := P+2*L+2
  have aux (v : ℕ) : ∀ u ≤ v,
      (∀ x, u ≤ x → x ≤ v → ¬ PermanentlyOmitted x) → v < u+K := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro u huv hav
      by_cases hv : v ≤ P
      · dsimp [K]
        omega
      by_cases hc : ∃ p : ℕ, u ≤ p ∧ p ≤ v ∧ Pal p
      · obtain ⟨p,hup,hpv,hpal⟩ := hc
        have high : ∃ p : ℕ, u ≤ p ∧ p ≤ v ∧ T ≤ p ∧ Pal p := by
          by_cases hp : P ≤ p
          · exact ⟨p,hup,hpv,by omega,hpal⟩
          · exact ⟨P,by omega,by omega,by omega,hPpal⟩
        obtain ⟨p,hup,hpv,hTp,hpal⟩ := high
        obtain ⟨⟨l,hlp,hpl,hml⟩,⟨r,hpr,hrp,hmr⟩⟩ := markers p hTp hpal
        have hleft : ¬ u ≤ l := fun h ↦ hav l h (by omega) hml
        have hright : ¬ r ≤ v := fun h ↦ hav r (by omega) h hmr
        dsimp [K]
        omega
      · obtain ⟨q,hvq,hq,least⟩ := next_pal_after v
        have hpos : 0 < u := by
          by_contra! h
          exact hc ⟨0,by omega,by omega,rfl⟩
        have hprev : previousPal q < u := by
          have hb : previousPal q ≤ u-1 := by
            unfold previousPal
            apply Finset.sup_le
            intro p hp
            obtain ⟨hinner,hpal⟩ := Finset.mem_filter.mp hp
            have hpq := Finset.mem_range.mp hinner
            have hpv : p ≤ v := by
              by_contra! h
              exact (Nat.not_le.mpr hpq) (least p h hpal)
            have hlt : ¬ u ≤ p := fun h ↦ hc ⟨p,h,hpv,hpal⟩
            change p ≤ u-1
            omega
          omega
        have hw := shrink q (by omega) hq
        have hsize : q-u ≤ width q := by unfold width; omega
        have hdec : q-u < v := by omega
        have hreflect : ∀ x, q-v ≤ x → x ≤ q-u → ¬ PermanentlyOmitted x := by
          intro x hlo hhi hm
          have hmiss := reflect_omitted hq hm (hhi.trans hsize)
          exact hav (q-x) (by omega) (by omega) hmiss
        have hi := ih (q-u) hdec (q-v) (by omega) hreflect
        omega
  refine ⟨K, ?_⟩
  intro u
  by_contra! hn
  have hbad := aux (u+K) u (by omega) hn
  omega

/-- The walk visits blocks of every prescribed finite span. -/
def VisitedBlocks : Prop :=
  ∀ k : ℕ, ∃ u : ℕ, ∀ x, u ≤ x → x ≤ u+k → Appears x

private theorem palindrome_free_blocks (k : ℕ) :
    ∃ u : ℕ, ∀ x, u ≤ x → x ≤ u+k → ¬ Pal x := by
  let h := 2*k+3
  let b := 10^h
  let A := b*b
  have plenty : 2*k+3 < b := Nat.lt_pow_self (by decide)
  have bpos : 0 < b := by dsimp [b]; positivity
  have threshold : 10^(2*h) = A := by dsimp [A,b]; rw [two_mul, pow_add]
  have block {x : ℕ} (hx : A ≤ x) (he : x ≤ A+2*k+2) : x / 10^h = b := by
    change x / b = b
    have hlt : x-A < b := by omega
    conv_lhs => rw [show x = (x-A) + b*b by change x = (x-A)+A; omega]
    rw [Nat.add_mul_div_left _ _ bpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  by_cases first : ∃ p : ℕ, A ≤ p ∧ p ≤ A+k ∧ Pal p
  · obtain ⟨p,hpA,hpk,hpal⟩ := first
    have hlen := (Nat.lt_digits_length_iff (b := 10) (by decide) p).2
      (threshold.trans_le hpA)
    refine ⟨A+k+1, ?_⟩
    intro x hx hxk hpalx
    have eq := unique_in_block (h := h) hpal hpalx hlen.le
      ((block hpA (by omega)).trans (block (by omega) (by omega)).symm)
    omega
  · exact ⟨A,fun x hx hxk hp ↦ first ⟨x,hx,hxk,hp⟩⟩

/-- The marker statement is the only remaining geometric premise of the visited-block criterion. -/
theorem coverage_iff_visited_blocks
    (markers : ∀ m : ℕ, PermanentlyOmitted m → ∃ T L : ℕ, PalMarkers T L) :
    (∀ m : ℕ, ¬ Pal m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔ VisitedBlocks := by
  constructor
  · intro allhit k
    obtain ⟨u,hu⟩ := palindrome_free_blocks k
    exact ⟨u, fun x hxl hxu ↦ allhit x (hu x hxl hxu)⟩
  · intro blocks m hnp
    by_contra hmiss
    obtain ⟨T,L,hmarkers⟩ := markers m ⟨hnp,hmiss⟩
    obtain ⟨T',shrink⟩ := eventually_width_lt_previous
    obtain ⟨K,hK⟩ := syndetic_of_markers hmarkers shrink
    obtain ⟨u,hu⟩ := blocks K
    obtain ⟨x,hxu,hxK,hole⟩ := hK u
    exact hole.2 (hu x hxu hxK)

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace OMA.S_oeis_a357045.PrivateResearch

open A393111.Gaps

local instance (v : ℕ) : Decidable (Pal v) :=
  inferInstanceAs (Decidable (Nat.digits 10 v = (Nat.digits 10 v).reverse))

private theorem gap_within_length {p q r : ℕ} (m : ℕ) (hr : r = 1 ∨ r = 10)
    (hp : Pal p) (hq : Pal q) (hlt : p < q) (empty : ∀ x, p < x → x < q → ¬ Pal x)
    (hl : 2*(m+1) ≤ (Nat.digits 10 p).length)
    (lo : r*10^m*10^(m+1) ≤ p) (hi : q < r*10^(m+1)*10^(m+1)) :
    ∃ j : ℕ, q-p = 10^j ∨ q-p = 11*10^j := by
  let B := (10:ℕ)^(m+1)
  let f := fun t : ℕ ↦ B*t + reverseBlock (m+1) (t/r)
  have bp : 0<B := by dsimp [B]; positivity
  have rp : 0<r := by rcases hr with he | he <;> omega
  have block (t : ℕ) : f t/B = t := by
    change (B*t+reverseBlock (m+1) (t/r))/B = t
    rw [Nat.mul_add_div bp, Nat.div_eq_of_lt (reverseBlock_lt _ _), Nat.add_zero]
  have good {t : ℕ} (ht : r*10^m ≤ t) (hu : t < r*B) : Pal (f t) := by
    have lower : 10^m ≤ t/r := (Nat.le_div_iff_mul_le rp).2 (by simpa [Nat.mul_comm] using ht)
    have upper : t/r < 10^(m+1) := (Nat.div_lt_iff_lt_mul rp).2 (by simpa [B, Nat.mul_comm] using hu)
    have len : (Nat.digits 10 (t/r)).length=m+1 := by
      have := (Nat.lt_digits_length_iff (by decide : 1<10) _).2 lower
      have := (Nat.digits_length_le_iff (by decide : 1<10) _).2 upper
      omega
    have tp : 0<t := (Nat.mul_pos rp (by positivity : 0<(10:ℕ)^m)).trans_le ht
    apply Eq.symm
    apply List.Palindrome.iff_reverse_eq.mp
    rcases hr with he | he
    · simpa only [f,B,he,Nat.div_one,evenPrefix] using
        even_pal (m+1) t tp (by simpa only [he,Nat.div_one] using len)
    · simpa only [f,B,he,oddPrefix] using
        odd_pal (m+1) t tp (by simpa only [he] using len)
  have left : r*10^m ≤ p/B := (Nat.le_div_iff_mul_le bp).2 lo
  have right : q/B < r*B := (Nat.div_lt_iff_lt_mul bp).2 hi
  have hdiv : p/B ≤ q/B := Nat.div_le_div_right hlt.le
  have divlt : p/B < q/B := by
    apply lt_of_le_of_ne hdiv
    exact fun he ↦ hlt.ne (unique_in_block hp hq hl he)
  have lift_lt {u v : ℕ} (h : u/B < v/B) : u<v := by
    by_contra! hv
    exact h.not_ge (Nat.div_le_div_right hv)
  have step : p/B+1 = q/B := by
    by_contra! h
    have sep : p/B+1 < q/B := by omega
    apply empty (f (p/B+1))
      (lift_lt (by rw [block]; omega)) (lift_lt (by rwa [block]))
    exact good (by omega) (sep.trans right)
  have ep : p=f (p/B) :=
    unique_in_block hp (good left (divlt.trans right)) hl (block _).symm
  have hqLen := hl.trans (Nat.le_length_digits_le 10 p q hlt.le)
  have eq : q=f (p/B+1) := by
    rw [step]
    exact unique_in_block hq (good (left.trans hdiv) right) hqLen (block _).symm
  rw [← step] at right
  rcases hr with he | he
  · rw [he, one_mul] at right
    obtain ⟨j, _, hj⟩ := even_gap m (p/B) right
    have leftEq : evenPrefix (m+1) (p/B) = p := by
      simpa only [f,he,Nat.div_one,evenPrefix] using ep.symm
    have rightEq : evenPrefix (m+1) (p/B+1) = q := by
      simpa only [f,he,Nat.div_one,evenPrefix] using eq.symm
    rw [rightEq,leftEq] at hj
    exact ⟨j,Or.inr (by omega)⟩
  · have internal : p/B+1 < 10^(m+2) := by
      simpa only [he,B,pow_succ' 10 (m+1)] using right
    have leftEq : oddPrefix (m+1) (p/B) = p := by
      simpa only [f,he,oddPrefix] using ep.symm
    have rightEq : oddPrefix (m+1) (p/B+1) = q := by
      simpa only [f,he,oddPrefix] using eq.symm
    rcases odd_gap m (p/B) internal with hj | ⟨j,_,hj⟩
    · rw [rightEq,leftEq] at hj
      exact ⟨m+1,Or.inl (by omega)⟩
    · rw [rightEq,leftEq] at hj
      exact ⟨j,Or.inr (by omega)⟩

/-- Every consecutive pair of decimal palindromes, including the one-digit and
decimal-length boundaries, has one of the three specified differences. -/
theorem consecutive_palindrome_gap_spectrum {p q : ℕ} (hp : Pal p) (hq : Pal q)
    (hlt : p < q) (empty : ∀ x, p < x → x < q → ¬ Pal x) :
    ∃ j : ℕ, q-p = 2 ∨ q-p = 10^j ∨ q-p = 11*10^j := by
  have upper {y : ℕ} (hy : Pal y) (py : p<y) : q≤y := by
    by_contra! h
    exact empty y py h hy
  by_cases small : p<10
  · by_cases nine : p=9
    · subst p
      have bound := upper (y:=11) (by decide) (by decide)
      have nq : q≠10 := by rintro rfl; exact (by decide : ¬ Pal 10) hq
      exact ⟨0, Or.inl (by omega)⟩
    · have pal : Pal (p+1) := by
        have : p≤8 := by omega
        interval_cases p <;> decide
      have bound := upper pal (by omega)
      exact ⟨0, Or.inr (Or.inl (by simp; omega))⟩
  let d := (Nat.digits 10 p).length
  have long : 1<d :=
    (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) p).2 (by simpa using (show 10≤p by omega))
  have bottom : 10^(d-1) ≤ p :=
    (Nat.lt_digits_length_iff (by decide : 1<10) p).1 (by change d-1<d; omega)
  have top : p < 10^d := Nat.lt_base_pow_length_digits (by decide : 1<10)
  by_cases cross : 10^d ≤ q
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, d=k+1 := ⟨d-1, by omega⟩
    have lastPal : Pal (10^d-1) := hk ▸ pal_nines k
    have nextPal : Pal (10^d+1) := hk ▸ pal_pow_add_one k
    have last : p=10^d-1 := by
      by_contra! h
      exact empty _ (by omega) (by omega) lastPal
    have bound := upper nextPal (by omega)
    have middle : q≠10^d := by
      intro he
      have len := Nat.le_length_digits_le 10 p q hlt.le
      have same : q/10^1 = (10^d+1)/10^1 := by
        rw [he,hk,pow_succ 10 k]
        norm_num
        omega
      have shortBlock : 2*1 ≤ (Nat.digits 10 q).length := by
        change 1 < (Nat.digits 10 p).length at long
        omega
      have contradiction := unique_in_block hq nextPal shortBlock same
      omega
    exact ⟨0,Or.inl (by omega)⟩
  let m := (d-2)/2
  have par : d=(m+1)+(m+1) ∨ d=(m+1)+(m+1)+1 := by dsimp [m]; omega
  obtain ⟨r, hr, low, high⟩ : ∃ r : ℕ, (r=1 ∨ r=10) ∧
      r*10^m*10^(m+1) ≤ p ∧ q < r*10^(m+1)*10^(m+1) := by
    have topq : q < 10^d := by omega
    rcases par with he | he
    · rw [show d-1=m+(m+1) by omega,pow_add] at bottom
      rw [he,pow_add] at topq
      exact ⟨1,Or.inl rfl,by simpa using bottom,by simpa using topq⟩
    · rw [show d-1=(m+1)+(m+1) by omega,pow_add] at bottom
      rw [he,pow_succ,pow_add] at topq
      exact ⟨10,Or.inr rfl,by simpa [pow_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using bottom,
        by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using topq⟩
  obtain ⟨j,hj⟩ := gap_within_length m hr hp hq hlt empty (by change 2*(m+1)≤d; omega) low high
  exact ⟨j,Or.inr hj⟩


end OMA.S_oeis_a357045.PrivateResearch

end

section

namespace OMA.S_oeis_a357045.PrivateResearch
namespace OmissionIntervals

/-- A non-palindrome that the exact infinite greedy path never visits. -/
def Hole (x : ℕ) : Prop := ¬ Pal x ∧ ¬ Appears x

private theorem cutoff_of_hole {m : ℕ} (hm : Hole m) :
    ∃ K : ℕ, ∀ y : ℕ, K < y → Pal (y + m) → ¬ Appears y := by
  classical
  let S : Set ℕ := {y | Appears y ∧ Pal (y+m)}
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq hi (m+1)
    have ht := visited_neighbor_bound hm.1 hm.2 T (fun y hy => by
      obtain ⟨i,hi,he⟩ := (hT hy).1
      exact ⟨i-1, by rwa [Nat.sub_add_cancel hi]⟩) (fun y hy => (hT hy).2)
    omega
  obtain ⟨K,hK⟩ := hf.bddAbove
  exact ⟨K, fun y hy hp ha => (Nat.not_lt_of_ge (hK (show y ∈ S from ⟨ha,hp⟩))) hy⟩

private def PairProperty (d : ℕ) : Prop := ∀ B : ℕ, ∃ h p : ℕ,
    B < p ∧ Pal p ∧ Pal (p+d) ∧ 2*h ≤ (Nat.digits 10 p).length ∧ B ≤ p % 10^h

private def frame (c d e : ℕ) : List ℕ := [c] ++ List.replicate e d ++ [c]

private theorem frame_digits (c d e : ℕ) (hc : c < 10) (hpos : 0 < c) (hd : d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (frame c d e)) = frame c d e := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro n hn
    simp [frame] at hn
    rcases hn with (rfl | ⟨_,rfl⟩ | rfl) <;> assumption
  · simp [frame]; omega

private theorem nines_value (e : ℕ) : Nat.ofDigits 10 (List.replicate e 9) + 1 = 10^e := by
  induction e with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]; omega

private theorem numeric_nines (c e : ℕ) (hc : c ≤ 10) :
    Nat.ofDigits 10 (frame c 9 e) + (10-c) = (c+1)*10^(e+1) := by
  have h := nines_value e
  have hsub : 10-c+c=10 := Nat.sub_add_cancel hc
  simp [frame,Nat.ofDigits_append,Nat.ofDigits_cons,pow_succ]
  nlinarith

private theorem numeric_zeros (c e : ℕ) : Nat.ofDigits 10 (frame c 0 e) = c*10^(e+1)+c := by
  simp [frame,Nat.ofDigits_append,Nat.ofDigits_cons,pow_succ]
  ring

private theorem frame_pal (c d e : ℕ) (hc : c < 10) (hpos : 0 < c) (hd : d < 10) :
    Pal (Nat.ofDigits 10 (frame c d e)) := by
  unfold Pal
  rw [frame_digits c d e hc hpos hd]
  simp [frame]

theorem large_remainder {p c K : ℕ} (hp : K ∣ p+c) (hl : 0 < c) (hu : c < K) :
    p % K + c = K := by
  have hz : (p%K + c)%K = 0 := by rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hp
  have hlt := Nat.mod_lt p (by omega : 0 < K)
  by_cases h : p%K + c < K
  · rw [Nat.mod_eq_of_lt h] at hz
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hz
    omega

private theorem pair_two : PairProperty 2 := by
  intro B
  let h := B+12
  let p := Nat.ofDigits 10 (frame 9 9 (2*h))
  let q := Nat.ofDigits 10 (frame 1 0 (2*h+1))
  have left : p+1 = 10^(2*h+2) := by
    have e := numeric_nines 9 (2*h) (by decide)
    change p+1=10^(2*h+1+1)
    rw [pow_succ]; simpa [p,Nat.mul_comm] using e
  have right : q = 10^(2*h+2)+1 := by simpa [q] using numeric_zeros 1 (2*h+1)
  have hpq : p+2=q := by omega
  have eh : B+12=h := rfl
  have K : h < 10^h := Nat.lt_pow_self (by decide)
  have div : 10^h ∣ p+1 := by rw [left]; exact pow_dvd_pow 10 (by omega)
  have remain := large_remainder div (by decide : 0<1) (by omega)
  refine ⟨h,p,?_,frame_pal 9 9 (2*h) (by decide) (by decide) (by decide),hpq ▸ frame_pal 1 0 (2*h+1) (by decide) (by decide) (by decide),?_,?_⟩
  · have := Nat.mod_le p (10^h); omega
  · rw [show Nat.digits 10 p = frame 9 9 (2*h) from frame_digits _ _ _ (by decide) (by decide) (by decide)]; simp [frame]; omega
  · omega

private theorem pair_eleven : PairProperty 11 := by
  intro B
  let h := B+12
  let p := Nat.ofDigits 10 (frame 1 9 (2*h))
  let q := Nat.ofDigits 10 (frame 2 0 (2*h))
  have left : p+9 = 2*10^(2*h+1) := numeric_nines 1 (2*h) (by decide)
  have right : q = 2*10^(2*h+1)+2 := numeric_zeros 2 (2*h)
  have hpq : p+11=q := by omega
  have eh : B+12=h := rfl
  have K : h < 10^h := Nat.lt_pow_self (by decide)
  have div : 10^h ∣ p+9 := by rw [left]; exact dvd_mul_of_dvd_right (pow_dvd_pow 10 (by omega)) 2
  have remain := large_remainder div (by decide : 0<9) (by omega)
  refine ⟨h,p,?_,frame_pal 1 9 (2*h) (by decide) (by decide) (by decide),hpq ▸ frame_pal 2 0 (2*h) (by decide) (by decide) (by decide),?_,?_⟩
  · have := Nat.mod_le p (10^h); omega
  · rw [show Nat.digits 10 p = frame 1 9 (2*h) from frame_digits _ _ _ (by decide) (by decide) (by decide)]; simp [frame]; omega
  · omega

private theorem reflect_pair {d k : ℕ} (pair : PairProperty d) (A : Fin k → ℕ)
    (ha : ∀ i, Hole (A i)) (hg : ∀ i, d < A i) (T : ℕ) :
    ∃ p, T + Finset.univ.sup A < p ∧ ∀ i, Hole (p-A i) ∧ Hole (p-A i+d) := by
  classical
  choose K hK using fun i => cutoff_of_hole (ha i)
  let M := Finset.univ.sup A
  let C := Finset.univ.sup K
  obtain ⟨h,p,hp,hpal,hpal',hlen,hrem⟩ := pair (T+M+C)
  refine ⟨p,by dsimp [M] at hp; omega,fun i => ?_⟩
  have hi : A i ≤ M := Finset.le_sup (s:=Finset.univ) (f:=A) (by simp)
  have hci : K i ≤ C := Finset.le_sup (s:=Finset.univ) (f:=K) (by simp)
  have hdi := hg i
  have hle : A i ≤ p % 10^h := by omega
  have hn := (block_successor hpal hlen (show 0 < A i by omega) hle).1
  have hn' := (block_successor hpal hlen (show 0 < A i-d by omega) (show A i-d ≤ p % 10^h by omega)).1
  have he : p-(A i-d) = p-A i+d := by omega
  rw [he] at hn'
  exact ⟨⟨hn,hK i _ (by omega) (by convert hpal using 1; omega)⟩,
         ⟨hn',hK i _ (by omega) (by convert hpal' using 1; omega)⟩⟩

private theorem ap_extend {b r T d : ℕ} (pair : PairProperty d)
    (hb : d < b) (hs : ∀ i ≤ r, Hole (b+2*i)) :
    ∃ a, T < a ∧ ∀ j ≤ r, Hole (a+2*j) ∧ Hole (a+2*j+d) := by
  classical
  let A : Fin (r+1) → ℕ := fun i => b+2*i.val
  have hA (i : Fin (r+1)) : Hole (A i) := hs i.val (by omega)
  have hd (i : Fin (r+1)) : d < A i := by dsimp [A]; omega
  obtain ⟨p,hp,H⟩ := reflect_pair pair A hA hd T
  have hbound : b+2*r ≤ Finset.univ.sup A :=
    Finset.le_sup (s:=Finset.univ) (f:=A) (b:=⟨r,by omega⟩) (by simp)
  refine ⟨p-(b+2*r), by omega,fun j hj => ?_⟩
  let i : Fin (r+1) := ⟨r-j,by omega⟩
  have hi := H i
  change Hole (p-(b+2*(r-j))) ∧ Hole (p-(b+2*(r-j))+d) at hi
  have eq : p-(b+2*(r-j)) = p-(b+2*r)+2*j := by omega
  rwa [eq] at hi

private theorem missing_progression {m : ℕ} (hm : Hole m) (r T : ℕ) :
    ∃ b, T < b ∧ 11 < b ∧ ∀ j ≤ r, Hole (b+2*j) := by
  classical
  induction r generalizing T with
  | zero =>
    have h2 : 2 < m := by
      by_contra! hh; have hp := hm.1; interval_cases m <;> exact hp (by rfl)
    let A : Fin 1 → ℕ := fun _ => m
    obtain ⟨p,hp,H⟩ := reflect_pair pair_two A (fun _ => hm) (fun _ => h2) (T+12)
    have hl : m ≤ Finset.univ.sup A := Finset.le_sup (s:=Finset.univ) (b:=(0:Fin 1)) (f:=A) (by simp)
    refine ⟨p-m, by omega, by omega, fun j hj => ?_⟩
    have hz : j = 0 := by omega
    simpa [hz,A] using (H (0:Fin 1)).1
  | succ r ih =>
    obtain ⟨b,_,hb,hholes⟩ := ih 11
    obtain ⟨a,ha,hpair⟩ := ap_extend (T:=T+12) pair_two (by omega : 2 < b) hholes
    refine ⟨a,by omega, by omega, fun j hj => ?_⟩
    by_cases h : j ≤ r
    · exact (hpair j h).1
    · have e : a+2*j = a+2*r+2 := by omega
      rw [e]; exact (hpair r le_rfl).2

/-- A single permanent omission forces arbitrarily far intervals of any prescribed length
consisting entirely of permanently omitted non-palindromes. -/
theorem omitted_arbitrarily_long_intervals {m : ℕ} (hm : Hole m) (L T : ℕ) :
    ∃ a, T < a ∧ ∀ j < L, Hole (a+j) := by
  obtain ⟨b,_,hb,hbap⟩ := missing_progression hm (L+11) 11
  obtain ⟨a,ha,H⟩ := ap_extend (T:=T) pair_eleven hb hbap
  refine ⟨a+10,by omega,fun j hj => ?_⟩
  by_cases he : j%2 = 0
  · have i : (10+j)/2 ≤ L+11 := by omega
    have eq : a+10+j = a+2*((10+j)/2) := by omega
    rw [eq]; exact (H _ i).1
  · have i : (j-1)/2 ≤ L+11 := by omega
    have eq : a+10+j = a+2*((j-1)/2)+11 := by omega
    rw [eq]; exact (H _ i).2

/-- Hitting every interval of one fixed length sufficiently far out suffices to prove
that the exact greedy sequence contains every non-palindrome. -/
theorem coverage_of_eventual_bounded_gaps (L T : ℕ)
    (h : ∀ a > T, ∃ j < L, Appears (a+j)) :
    ∀ m : ℕ, ¬ Pal m → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a357045.a n = m := by
  intro m hnp
  by_contra hm
  obtain ⟨x,hx,H⟩ := omitted_arbitrarily_long_intervals (m:=m) ⟨hnp,hm⟩ L T
  obtain ⟨j,hj,hocc⟩ := h x hx
  exact (H j hj).2 hocc

end OmissionIntervals
end OMA.S_oeis_a357045.PrivateResearch

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

private theorem pal_eleven_minus_99 (k : ℕ) : Pal (11 * 10^(k+2) - 99) := by
  let w : List ℕ := [1,0] ++ List.replicate k 9 ++ [0,1]
  have val : Nat.ofDigits 10 w + 99 = 11*10^(k+2) := by
    have h := nines_succ k
    simp [w, Nat.ofDigits_append, Nat.ofDigits_cons, pow_succ]
    omega
  have hd : Nat.digits 10 (Nat.ofDigits 10 w) = w := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro v hv
      simp [w] at hv
      omega
    · simp [w]
  have eqv : 11*10^(k+2)-99 = Nat.ofDigits 10 w := by omega
  rw [eqv]
  unfold Pal
  rw [hd]
  simp [w]

private theorem width_of_remainder {q e m : ℕ} (hp : Pal q)
    (hlen : 2*e ≤ (Nat.digits 10 q).length) (hrem : m ≤ q % 10^e) (hq : m < q) :
    m ≤ width q := by
  classical
  have hpre : previousPal q ≤ q-m-1 := by
    apply Finset.sup_le
    intro p hmem
    obtain ⟨h, pal⟩ := Finset.mem_filter.mp hmem
    have hlt := Finset.mem_range.mp h
    change p ≤ q-m-1
    by_contra! hhigh
    have hsmall : q-p ≤ q % 10^e := by omega
    have hn := (block_successor hp hlen (Nat.sub_pos_of_lt hlt) hsmall).1
    have he : q-(q-p) = p := by omega
    rw [he] at hn
    exact hn pal
  unfold width
  omega

/-- Each sufficiently large allowed gap width ends within 98 of a palindrome
that itself has enough room immediately below it to reflect the chosen target. -/
theorem marker_at_width (m : ℕ) :
    ∃ M : ℕ, m ≤ M ∧ ∀ d ≥ M,
      (∃ j : ℕ, d+1 = 10^j ∨ d+1 = 11*10^j) →
      ∃ q : ℕ, Pal q ∧ m ≤ width q ∧ q ≤ d ∧ d ≤ q+98 := by
  let e := m+101
  let M := 11*10^(2*e+2)
  have hmE : m+99 < 10^e := (show m+99 ≤ e from by dsimp [e]; omega).trans_lt
    (Nat.lt_pow_self (by decide))
  have ee : e ≤ 2*e+2 := by omega
  have hM : 10^e ≤ 10^(2*e+2) := Nat.pow_le_pow_right (by decide) ee
  refine ⟨M, by dsimp [M]; omega, ?_⟩
  rintro d hd ⟨j,hj⟩
  have hjbig : 2*e+2 < j := by
    by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0<10) h
    dsimp only [M] at hd
    rcases hj with h | h <;> omega
  have pad {a q c : ℕ} (ha : 1 ≤ a) (hc : 0 < c) (hc' : c ≤ 99)
      (heq : q+c = a*10^j) (hp : Pal q) : m ≤ width q := by
    have div : 10^e ∣ q+c := by
      rw [heq]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 (by omega)) _
    have hr := OmissionIntervals.large_remainder div hc (show c < 10^e by omega)
    have high := Nat.pow_le_pow_right (by decide : 0<10) (show 2*e+1 ≤ j by omega)
    rw [pow_succ] at high
    have hpow := Nat.pow_le_pow_right (by decide : 0<10) (show e ≤ 2*e by omega)
    have hq := Nat.le_mul_of_pos_left (10^j) ha
    have hl : 10^(2*e) ≤ q := by omega
    apply width_of_remainder hp ((Nat.lt_digits_length_iff (by decide : 1<10) q).2 hl).le
      (by omega) (by omega)
  have powbig := Nat.pow_le_pow_right (by decide : 0<10) (show e ≤ j by omega)
  rcases hj with hj | hj
  · have hp : Pal d := by
      cases j with
      | zero => omega
      | succ k => simpa [show d = 10^(k+1)-1 by omega] using pal_nines k
    refine ⟨d, hp, pad (a := 1) (c := 1) (by decide) (by decide) (by decide)
      (by simpa using hj) hp, le_rfl, by omega⟩
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, j = k+2 := ⟨j-2, by omega⟩
    let q := 11*10^j-99
    have hp : Pal q := by simpa [q, hk] using pal_eleven_minus_99 k
    have he : q+99 = 11*10^j := by dsimp [q]; omega
    exact ⟨q, hp, pad (by decide : 1≤11) (by decide : 0<99) le_rfl he hp, by omega, by omega⟩

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

private structure AdjacentPair (p q : ℕ) : Prop where
  lower : Pal p
  upper : Pal q
  lt : p < q
  empty : ∀ x, p < x → x < q → ¬ Pal x

private theorem predecessor_pair {q : ℕ} (hp : Pal q) (hpos : 0 < q) :
    ∃ p, AdjacentPair p q := by
  classical
  let s := (Finset.range q).filter Pal
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, rfl⟩⟩
  obtain ⟨p, hmem, heq⟩ := Finset.exists_mem_eq_sup s hs id
  obtain ⟨hinner,hpal⟩ := Finset.mem_filter.mp hmem
  have hprev : previousPal q = p := heq
  refine ⟨p,⟨hpal,hp,Finset.mem_range.mp hinner,?_⟩⟩
  intro x hl hr hx
  have bound := le_previousPal hx hr
  omega

private theorem successor_pair {p : ℕ} (hp : Pal p) : ∃ q, AdjacentPair p q := by
  classical
  obtain ⟨y, hy, _, hpal⟩ := successor_above 1 p (by decide)
  have existsPal : ∃ q : ℕ, p < q ∧ Pal q := ⟨1+y,by omega,hpal⟩
  obtain ⟨hgt,hq⟩ := Nat.find_spec existsPal
  exact ⟨Nat.find existsPal,⟨hp,hq,hgt,
    fun x hx hlt hxp ↦ (Nat.not_le.mpr hlt) (Nat.find_min' existsPal ⟨hx,hxp⟩)⟩⟩

private theorem adjacent_width {p q : ℕ} (g : AdjacentPair p q) :
    width q = q-(p+1) := by
  classical
  have heq : previousPal q = p := by
    refine le_antisymm ?_ (le_previousPal g.lower g.lt)
    apply Finset.sup_le
    intro x hx
    obtain ⟨hinner,hpal⟩ := Finset.mem_filter.mp hx
    have hlt := Finset.mem_range.mp hinner
    change x ≤ p
    by_contra! hx
    exact g.empty x hx hlt hpal
  rw [width,heq]

/-- A short interval above the half-prefix threshold cannot contain three palindromes. -/
private theorem no_three_in_short_interval {p q r f : ℕ}
    (hp : Pal p) (hq : Pal q) (hr : Pal r) (hpq : p < q) (hqr : q < r)
    (hhi : 10^(2*f) ≤ p) (hshort : r < p+10^f) : False := by
  have hpLen := ((Nat.lt_digits_length_iff (b := 10) (by decide) p).2 hhi).le
  have hqLen := ((Nat.lt_digits_length_iff (b := 10) (by decide) q).2 (hhi.trans hpq.le)).le
  have bpos : 0 < 10^f := by positivity
  have d₁ := Nat.div_le_div_right (c := 10^f) hpq.le
  have d₂ := Nat.div_le_div_right (c := 10^f) hqr.le
  have n₁ : p/10^f ≠ q/10^f := fun h ↦ hpq.ne (unique_in_block hp hq hpLen h)
  have n₂ : q/10^f ≠ r/10^f := fun h ↦ hqr.ne (unique_in_block hq hr hqLen h)
  have upper := Nat.div_le_div_right (c := 10^f) hshort.le
  rw [Nat.add_div_right _ bpos] at upper
  omega

/-- The decimal gap spectrum and its explicit markers give omitted markers beside every large palindrome. -/
theorem palMarkers_of_width_markers
    (arithmetic : ∀ m : ℕ, ∃ M : ℕ, m ≤ M ∧ ∀ d ≥ M,
      (∃ j : ℕ, d+1 = 10^j ∨ d+1 = 11*10^j) →
      ∃ z : ℕ, Pal z ∧ m ≤ width z ∧ z ≤ d ∧ d ≤ z+98)
    (spectrum : ∀ {p q : ℕ}, Pal p → Pal q → p < q →
      (∀ x, p < x → x < q → ¬ Pal x) →
      ∃ j : ℕ, q-p = 2 ∨ q-p = 10^j ∨ q-p = 11*10^j) :
    ∀ m : ℕ, PermanentlyOmitted m → ∃ T L : ℕ, PalMarkers T L := by
  intro m hm
  obtain ⟨N,hmN,arith⟩ := arithmetic m
  let M := max N 2
  let f := Nat.log 10 (2*M+1)+1
  let Z := 10^(2*f)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hM : N ≤ M := le_max_left _ _
  have hM2 : 2 ≤ M := le_max_right _ _
  have hB : 2*M+1 < 10^f := Nat.lt_pow_succ_log_self (by decide) _
  have edges {p q : ℕ} (g : AdjacentPair p q) (hwide : M ≤ width q) :
      (∃ x : ℕ, p ≤ x ∧ x ≤ p+(m+99) ∧ PermanentlyOmitted x) ∧
      (∃ y : ℕ, y ≤ q ∧ q ≤ y+m ∧ PermanentlyOmitted y) := by
    have hw := adjacent_width g
    have hpq := g.lt
    obtain ⟨j,hj⟩ := spectrum g.lower g.upper hpq g.empty
    have choices : ∃ j : ℕ, width q+1 = 10^j ∨ width q+1 = 11*10^j := by
      refine ⟨j, ?_⟩
      rcases hj with hn | hn | hn
      · omega
      · left; omega
      · right; omega
    obtain ⟨z,hz,hmz,hzd,hdz⟩ := arith (width q) (hM.trans hwide) choices
    have bb : PermanentlyOmitted (z-m) := reflect_omitted hz hm hmz
    have zz : m ≤ z := hmz.trans (Nat.sub_le _ _)
    have hfoot := reflect_omitted g.upper bb (show z-m ≤ width q by omega)
    have hhead := reflect_omitted g.upper hm (hmN.trans (hM.trans hwide))
    exact ⟨⟨q-(z-m),by omega,by omega,hfoot⟩,⟨q-m,by omega,by omega,hhead⟩⟩
  refine ⟨Z+2*M+1, M+m+99, ?_⟩
  intro p hp hpal
  constructor
  · obtain ⟨a,ga⟩ := predecessor_pair hpal (by omega)
    by_cases hwide : M ≤ width p
    · obtain ⟨x,hxp,hpx,hmiss⟩ := (edges ga hwide).2
      exact ⟨x,hxp,by omega,hmiss⟩
    · have hpw := adjacent_width ga
      have hap := ga.lt
      obtain ⟨b,gb⟩ := predecessor_pair ga.lower (by omega)
      have hwide' : M ≤ width a := by
        by_contra! hsmall
        have haw := adjacent_width gb
        have hba := gb.lt
        exact no_three_in_short_interval (f := f) gb.lower ga.lower hpal hba hap
          (by change Z ≤ b; omega) (by omega)
      obtain ⟨x,hxa,hax,hmiss⟩ := (edges gb hwide').2
      exact ⟨x,by omega,by omega,hmiss⟩
  · obtain ⟨a,ga⟩ := successor_pair hpal
    by_cases hwide : M ≤ width a
    · obtain ⟨x,hpx,hxp,hmiss⟩ := (edges ga hwide).1
      exact ⟨x,hpx,by omega,hmiss⟩
    · have haw := adjacent_width ga
      have hpa := ga.lt
      obtain ⟨b,gb⟩ := successor_pair ga.upper
      have hwide' : M ≤ width b := by
        by_contra! hsmall
        have hbw := adjacent_width gb
        have hab := gb.lt
        exact no_three_in_short_interval (f := f) hpal ga.upper gb.upper hpa hab
          (by change Z ≤ p; omega) (by omega)
      obtain ⟨x,hax,hxa,hmiss⟩ := (edges gb hwide').1
      exact ⟨x,by omega,by omega,hmiss⟩

/-- A single permanently omitted nonpalindrome forces a permanent omission in every sufficiently long interval. -/
theorem omissions_in_all_long_intervals {m : ℕ} (hm : PermanentlyOmitted m) :
    ∃ K : ℕ, ∀ u : ℕ, ∃ x, u ≤ x ∧ x ≤ u+K ∧ PermanentlyOmitted x := by
  obtain ⟨T, L, hmark⟩ :=
    palMarkers_of_width_markers marker_at_width consecutive_palindrome_gap_spectrum m hm
  obtain ⟨T', shrink⟩ := eventually_width_lt_previous
  exact syndetic_of_markers hmark shrink

/-- No geometric premises remain. The right side asks for blocks of consecutive values
anywhere in the range, in any order of appearance. -/
theorem original_iff_visited_blocks :
    (∀ m : ℕ, ¬ Pal m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔ VisitedBlocks :=
  coverage_iff_visited_blocks (palMarkers_of_width_markers marker_at_width
    consecutive_palindrome_gap_spectrum)

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity


private def InResidue90 (r x : ℕ) : Prop := PermanentlyOmitted x ∧ x % 90 = r % 90

private def Markers90 (T L : ℕ) : Prop :=
  ∀ p : ℕ, T ≤ p → Pal p → ∀ r : ℕ,
    (∃ x : ℕ, x ≤ p ∧ p ≤ x + L ∧ InResidue90 r x) ∧
    (∃ y : ℕ, p ≤ y ∧ y ≤ p + L ∧ InResidue90 r y)

private theorem all_seed_residues {m : ℕ} (hm : PermanentlyOmitted m) :
    ∃ A : ℕ, ∀ r : ℕ, ∃ x ≤ A, InResidue90 r x := by
  obtain ⟨a,_,holes⟩ := OmissionIntervals.omitted_arbitrarily_long_intervals
    (m := m) hm 90 0
  refine ⟨a+89, ?_⟩
  intro r
  by_cases h : a%90 ≤ r%90
  · let j := r%90-a%90
    have hj : j < 90 := by dsimp [j]; omega
    exact ⟨a+j, by omega, holes j hj, by dsimp [j]; omega⟩
  · let j := 90+r%90-a%90
    have hj : j < 90 := by dsimp [j]; omega
    exact ⟨a+j, by omega, holes j hj, by dsimp [j]; omega⟩

private theorem pal_markers90 {m : ℕ} (hm : PermanentlyOmitted m) :
    ∃ T L : ℕ, Markers90 T L := by
  obtain ⟨A,seeds⟩ := all_seed_residues hm
  obtain ⟨N,hAN,arith⟩ := marker_at_width A
  let M := max N 2
  let f := Nat.log 10 (2*M+1)+1
  let Z := 10^(2*f)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hM : N ≤ M := le_max_left _ _
  have hM2 : 2 ≤ M := le_max_right _ _
  have hB : 2*M+1 < 10^f := Nat.lt_pow_succ_log_self (by decide) _
  have edges {p q : ℕ} (g : AdjacentPair p q) (hwide : M ≤ width q) (r : ℕ) :
      (∃ x : ℕ, p ≤ x ∧ x ≤ p+(A+99) ∧ InResidue90 r x) ∧
      (∃ y : ℕ, y ≤ q ∧ q ≤ y+A ∧ InResidue90 r y) := by
    have hw := adjacent_width g
    have hpq := (AdjacentPair.lt g)
    obtain ⟨j,hj⟩ := consecutive_palindrome_gap_spectrum (AdjacentPair.lower g) (AdjacentPair.upper g) hpq (AdjacentPair.empty g)
    have choices : ∃ j : ℕ, width q+1 = 10^j ∨ width q+1 = 11*10^j := by
      refine ⟨j, ?_⟩
      rcases hj with hn | hn | hn
      · omega
      · left; omega
      · right; omega
    obtain ⟨z,hz,hAz,hzd,hdz⟩ := arith (width q) (hM.trans hwide) choices
    obtain ⟨s,hsA,hsol,hsr⟩ := seeds (r%90 + z%90 + 90 - q%90)
    obtain ⟨t,htA,htol,htr⟩ := seeds (q%90+90-r%90)
    have hsz : s ≤ z := (hsA.trans hAz).trans (Nat.sub_le _ _)
    have low := reflect_omitted hz hsol (hsA.trans hAz)
    have hfoot := reflect_omitted (AdjacentPair.upper g) low (show z-s ≤ width q by omega)
    have hhead := reflect_omitted (AdjacentPair.upper g) htol (htA.trans (hAN.trans (hM.trans hwide)))
    exact ⟨⟨q-(z-s),by omega,by omega,hfoot,by omega⟩,
      ⟨q-t,by omega,by omega,hhead,by omega⟩⟩
  refine ⟨Z+2*M+1, M+A+99, ?_⟩
  intro p hp hpal r
  constructor
  · obtain ⟨a,ga⟩ := predecessor_pair hpal (by omega)
    by_cases hwide : M ≤ width p
    · obtain ⟨x,hxp,hpx,hmiss⟩ := (edges ga hwide r).2
      exact ⟨x,hxp,by omega,hmiss⟩
    · have hpw := adjacent_width ga
      have hap := (AdjacentPair.lt ga)
      obtain ⟨b,gb⟩ := predecessor_pair (AdjacentPair.lower ga) (by omega)
      have hwide' : M ≤ width a := by
        by_contra! hsmall
        have haw := adjacent_width gb
        have hba := (AdjacentPair.lt gb)
        exact no_three_in_short_interval (f := f) (AdjacentPair.lower gb) (AdjacentPair.lower ga) hpal hba hap
          (by change Z ≤ b; omega) (by omega)
      obtain ⟨x,hxa,hax,hmiss⟩ := (edges gb hwide' r).2
      exact ⟨x,by omega,by omega,hmiss⟩
  · obtain ⟨a,ga⟩ := successor_pair hpal
    by_cases hwide : M ≤ width a
    · obtain ⟨x,hpx,hxp,hmiss⟩ := (edges ga hwide r).1
      exact ⟨x,hpx,by omega,hmiss⟩
    · have haw := adjacent_width ga
      have hpa := (AdjacentPair.lt ga)
      obtain ⟨b,gb⟩ := successor_pair (AdjacentPair.upper ga)
      have hwide' : M ≤ width b := by
        by_contra! hsmall
        have hbw := adjacent_width gb
        have hab := (AdjacentPair.lt gb)
        exact no_three_in_short_interval (f := f) hpal (AdjacentPair.upper ga) (AdjacentPair.upper gb) hpa hab
          (by change Z ≤ p; omega) (by omega)
      obtain ⟨x,hax,hxa,hmiss⟩ := (edges gb hwide' r).1
      exact ⟨x,by omega,by omega,hmiss⟩

/-- If a decimal nonpalindrome is permanently omitted, every sufficiently long interval
contains an omitted nonpalindrome in every residue class modulo 90. -/
theorem omissions_syndetic_mod90 {m : ℕ} (hm : PermanentlyOmitted m) :
    ∃ K : ℕ, ∀ u r : ℕ, ∃ x, u ≤ x ∧ x ≤ u+K ∧ PermanentlyOmitted x ∧ x%90=r%90 := by
  obtain ⟨T,L,markers⟩ := pal_markers90 hm
  obtain ⟨T',shrink⟩ := eventually_width_lt_previous
  classical
  obtain ⟨P, hPlarge, hPpal, _⟩ := next_pal_after (max T T')
  let K := P+2*L+2
  have aux (v : ℕ) : ∀ r u : ℕ, u ≤ v →
      (∀ x, u ≤ x → x ≤ v → ¬ InResidue90 r x) → v < u+K := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro r u huv hav
      by_cases hv : v ≤ P
      · dsimp [K]
        omega
      by_cases hc : ∃ p : ℕ, u ≤ p ∧ p ≤ v ∧ Pal p
      · obtain ⟨p,hup,hpv,hpal⟩ := hc
        have high : ∃ p : ℕ, u ≤ p ∧ p ≤ v ∧ T ≤ p ∧ Pal p := by
          by_cases hp : P ≤ p
          · exact ⟨p,hup,hpv,by omega,hpal⟩
          · exact ⟨P,by omega,by omega,by omega,hPpal⟩
        obtain ⟨p,hup,hpv,hTp,hpal⟩ := high
        obtain ⟨⟨l,hlp,hpl,hml⟩,⟨r,hpr,hrp,hmr⟩⟩ := markers p hTp hpal r
        have hleft : ¬ u ≤ l := fun h ↦ hav l h (by omega) hml
        have hright : ¬ r ≤ v := fun h ↦ hav r (by omega) h hmr
        dsimp [K]
        omega
      · obtain ⟨q,hvq,hq,least⟩ := next_pal_after v
        have hpos : 0 < u := by
          by_contra! h
          exact hc ⟨0,by omega,by omega,rfl⟩
        have hprev : previousPal q < u := by
          have hb : previousPal q ≤ u-1 := by
            unfold previousPal
            apply Finset.sup_le
            intro p hp
            obtain ⟨hinner,hpal⟩ := Finset.mem_filter.mp hp
            have hpq := Finset.mem_range.mp hinner
            have hpv : p ≤ v := by
              by_contra! h
              exact (Nat.not_le.mpr hpq) (least p h hpal)
            have hlt : ¬ u ≤ p := fun h ↦ hc ⟨p,h,hpv,hpal⟩
            change p ≤ u-1
            omega
          omega
        have hw := shrink q (by omega) hq
        have hsize : q-u ≤ width q := by unfold width; omega
        have hdec : q-u < v := by omega
        have hreflect : ∀ x, q-v ≤ x → x ≤ q-u → ¬ InResidue90 (q%90+90-r%90) x := by
          intro x hlo hhi ⟨hm,hr⟩
          have hmiss := reflect_omitted hq hm (hhi.trans hsize)
          exact hav (q-x) (by omega) (by omega) ⟨hmiss,by omega⟩
        have hi := ih (q-u) hdec (q%90+90-r%90) (q-v) (by omega) hreflect
        omega
  refine ⟨K, ?_⟩
  intro u r
  by_contra! hn
  have hbad := aux (u+K) r u (by omega) (fun x hl hr h ↦ hn x hl hr h.1 h.2)
  omega


end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

open A393111.Gaps

private theorem reverseBlock_split (s d t a : ℕ) (ha : a < 10^d) :
    reverseBlock (s+d) (t*10^d+a) = 10^s*reverseBlock d a + reverseBlock s t := by
  induction d generalizing a with
  | zero =>
    have : a=0 := by simpa using ha
    subst a
    simp [reverseBlock]
  | succ d ih =>
    rw [Nat.add_succ,reverseBlock,pow_succ]
    have hd : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    have div : (t*(10^d*10)+a)/10=t*10^d+a/10 := by
      rw [←Nat.mul_assoc,Nat.mul_comm (t*10^d) 10,Nat.mul_add_div (by decide)]
    have md : (t*(10^d*10)+a)%10=a%10 := by
      rw [←Nat.mul_assoc]; omega
    rw [div,md,ih _ hd,reverseBlock,pow_add]
    ring

private theorem reverseBlock_twice (s a : ℕ) (ha : a<10^s) :
    reverseBlock s (reverseBlock s a) = a := by
  induction s generalizing a with
  | zero =>
    have : a=0 := by simpa using ha
    subst a
    rfl
  | succ s ih =>
    have hd : a/10<10^s := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change reverseBlock (s+1) ((a%10)*10^s+reverseBlock s (a/10))=a
    rw [Nat.add_comm s 1,reverseBlock_split 1 s _ _ (reverseBlock_lt _ _),ih _ hd]
    simp [reverseBlock]
    omega

private theorem reverseBlock_mod_nine (s a : ℕ) (ha : a<10^s) :
    reverseBlock s a %9 = a%9 := by
  induction s generalizing a with
  | zero =>
    have : a=0 := by simpa using ha
    subst a
    rfl
  | succ s ih =>
    have hd : a/10<10^s := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    rw [reverseBlock,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    norm_num
    rw [Nat.add_mod, ih _ hd]
    omega

private def reflectedPrefix (w r u : ℕ) := 10^w*u + reverseBlock w (u/r)

private theorem reflected_block (w r u : ℕ) : reflectedPrefix w r u / 10^w = u := by
  rw [reflectedPrefix, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (reverseBlock_lt w _), Nat.add_zero]

private theorem reflected_is_pal {w r u : ℕ} (hr : r=1 ∨ r=10) (hu : 0<u)
    (len : (Nat.digits 10 (u/r)).length=w) : Pal (reflectedPrefix w r u) := by
  apply Eq.symm
  apply List.Palindrome.iff_reverse_eq.mp
  rcases hr with rfl | rfl
  · simpa only [reflectedPrefix,Nat.div_one,evenPrefix] using even_pal w u hu (by simpa using len)
  · simpa only [reflectedPrefix,oddPrefix] using odd_pal w u hu len

private theorem omitted_from_first {x q : ℕ} (above : x<q) (pq : Pal q)
    (empty : ∀ p, x≤p → p<q → ¬ Pal p) (hole : PermanentlyOmitted (q-x)) :
    PermanentlyOmitted x := by
  classical
  have pos : 0<x := by
    by_contra! h
    exact empty 0 (by omega) (by omega) rfl
  have bound : previousPal q ≤ x-1 := by
    unfold previousPal
    apply Finset.sup_le
    intro p h
    obtain ⟨hp,hpal⟩ := Finset.mem_filter.mp h
    have := Finset.mem_range.mp hp
    have : p<x := by by_contra! hn; exact empty _ hn ‹p<q› hpal
    change p≤x-1
    omega
  have hw : q-x≤width q := by unfold width; omega
  have h := reflect_omitted pq hole hw
  rwa [show q-(q-x)=x by omega] at h

private theorem omitted_between_mirrors {x p q w u : ℕ} (pp : Pal p) (pq : Pal q)
    (hx : x/10^w=u) (hp : p/10^w=u) (hq : q/10^w=u+1)
    (hl : 2*w≤(Nat.digits 10 x).length)
    (hole : (x<p ∧ PermanentlyOmitted (p-x)) ∨ (p<x ∧ PermanentlyOmitted (q-x))) :
    PermanentlyOmitted x := by
  rcases hole with ⟨lt,hh⟩ | ⟨lt,hh⟩
  · apply omitted_from_first lt pp _ hh
    rintro v xv vp pv
    have d1 := Nat.div_le_div_right (c:=10^w) xv
    have d2 := Nat.div_le_div_right (c:=10^w) vp.le
    have := unique_in_block pv pp (hl.trans (Nat.le_length_digits_le 10 x v xv)) (by omega)
    omega
  · have xq : x<q := by
      by_contra! he
      have := Nat.div_le_div_right (c:=10^w) he
      omega
    apply omitted_from_first xq pq _ hh
    rintro v xv vq pv
    have d1 := Nat.div_le_div_right (c:=10^w) xv
    have d2 := Nat.div_le_div_right (c:=10^w) vq.le
    have L := hl.trans (Nat.le_length_digits_le 10 x v xv)
    by_cases hv : v/10^w=u
    · have := unique_in_block pv pp L (hv.trans hp.symm)
      omega
    · have := unique_in_block pv pq L (by omega)
      omega


private theorem reverseBlock_zero (d : ℕ) : reverseBlock d 0=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [reverseBlock,ih]

private def upperTail (e d r a c : ℕ) : ℕ :=
  if c+1<r then 10^(e+1)*reverseBlock d a
  else if a+1<10^d then 10^(e+1)*reverseBlock d (a+1) else 10^e

private theorem tail_witness {e d r t a c b : ℕ} (hr : r=1 ∨ r=10)
    (ta : 10^e≤t) (tz : t+1<10^(e+1)) (td : t%10<9)
    (ha : a<10^d) (hc : c<r) (hb : b<10^(e+1+d))
    (hole :
      (b<10^(e+1)*reverseBlock d a+reverseBlock (e+1) t ∧
        PermanentlyOmitted (10^(e+1)*reverseBlock d a+reverseBlock (e+1) t-b)) ∨
      (10^(e+1)*reverseBlock d a+reverseBlock (e+1) t<b ∧
        PermanentlyOmitted (10^(e+1+d)+upperTail e d r a c+reverseBlock (e+1) t-b))) :
    PermanentlyOmitted (10^(e+1+d)*(r*(t*10^d+a)+c)+b) := by
  let w := e+1+d
  let B := (10:ℕ)^w
  let z := t*10^d+a
  let u := r*z+c
  let x := B*u+b
  have bp : 0<B := by dsimp [B]; positivity
  have rp : 0<r := by rcases hr with he | he <;> omega
  have dp : 0<(10:ℕ)^d := by positivity
  have uz : u/r=z := by dsimp [u]; rw [Nat.mul_add_div rp,Nat.div_eq_of_lt hc,Nat.add_zero]
  have uz' : (u+1)/r=if c+1<r then z else z+1 := by
    rw [show u+1=r*z+(c+1) by dsimp [u]; omega,Nat.mul_add_div rp]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h,Nat.add_zero]
    · rw [show c+1=r by omega,Nat.div_self rp]
  have lower : 10^(e+d)≤z := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ ta).trans (Nat.le_add_right ..)
  have upper : z+1<B := by
    change t*10^d+a+1<10^(e+1+d)
    rw [pow_add]
    calc
      t*10^d+a+1 ≤ (t+1)*10^d := by rw [Nat.add_mul]; omega
      _ < _ := Nat.mul_lt_mul_of_pos_right tz dp
  have lens {v : ℕ} (lo : z≤v) (hi : v≤z+1) : (Nat.digits 10 v).length=w := by
    have := (Nat.lt_digits_length_iff (b:=10) (by decide) v).2 (lower.trans lo)
    have := (Nat.digits_length_le_iff (b:=10) (by decide) v).2 (hi.trans_lt upper)
    dsimp [w] at *
    omega
  have zu : z≤u := by dsimp only [u]; nlinarith only [rp,Nat.zero_le c]
  have zp : 0<z := (by positivity : 0<(10:ℕ)^(e+d)).trans_le lower
  have pal0 := reflected_is_pal (w:=w) hr (zp.trans_le zu) (uz ▸ lens le_rfl (Nat.le_succ z))
  have lnew : (Nat.digits 10 ((u+1)/r)).length=w := by
    rw [uz']
    split_ifs <;> exact lens (by omega) (by omega)
  have pal1 := reflected_is_pal (w:=w) hr (by omega : 0<u+1) lnew
  have xl : 2*w≤(Nat.digits 10 x).length := by
    have xp : 10^(w+(e+d))≤x := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left B (lower.trans zu)).trans (Nat.le_add_right ..)
    have high := (Nat.lt_digits_length_iff (b:=10) (by decide) x).2 xp
    dsimp [w] at high ⊢
    omega
  have r0 : reverseBlock w (u/r)=10^(e+1)*reverseBlock d a+reverseBlock (e+1) t := by
    rw [uz]; exact reverseBlock_split (e+1) d t a ha
  have r1 : reverseBlock w ((u+1)/r)=upperTail e d r a c+reverseBlock (e+1) t := by
    rw [uz',upperTail]
    split_ifs with ce ae
    · rw [reverseBlock_split (e+1) d t a ha]
    · change reverseBlock (e+1+d) (t*10^d+a+1)=_
      rw [Nat.add_assoc (t*10^d) a 1,reverseBlock_split (e+1) d t (a+1) ae]
    · have eqa : a+1=10^d := by omega
      have zz : z+1=(t+1)*10^d+0 := by dsimp [z]; rw [Nat.add_mul]; omega
      rw [zz,reverseBlock_split (e+1) d (t+1) 0 dp,reverseBlock_zero,Nat.mul_zero,Nat.zero_add]
      rw [show reverseBlock (e+1) (t+1)=(t+1)%10*10^e+reverseBlock e ((t+1)/10) from rfl,
          show reverseBlock (e+1) t=t%10*10^e+reverseBlock e (t/10) from rfl,
          show (t+1)%10=t%10+1 by omega,show (t+1)/10=t/10 by omega]
      ring
  have xu : x/10^w=u := by
    change (B*u+b)/B=u
    rw [Nat.mul_add_div bp,Nat.div_eq_of_lt hb,Nat.add_zero]
  apply omitted_between_mirrors pal0 pal1 xu (reflected_block w r u) (reflected_block w r (u+1)) xl
  change (B*u+b<B*u+reverseBlock w (u/r) ∧ PermanentlyOmitted (B*u+reverseBlock w (u/r)-(B*u+b))) ∨
    (B*u+reverseBlock w (u/r)<B*u+b ∧ PermanentlyOmitted (B*(u+1)+reverseBlock w ((u+1)/r)-(B*u+b)))
  rw [r0,r1,Nat.mul_add B u 1,Nat.mul_one]
  rcases hole with ⟨hl,hh⟩ | ⟨hl,hh⟩
  · exact Or.inl ⟨by omega,by simpa only [Nat.add_sub_add_left] using hh⟩
  · exact Or.inr ⟨by omega,by convert hh using 1; dsimp [B,w]; omega⟩


private theorem realize_fiber {K e d r a c b R : ℕ}
    (sync : ∀ a : ℕ, ∃ i ≤ K, PermanentlyOmitted (a+90*i))
    (ePos : 0<e) (space : 90*K+100<10^e) (hr : r=1 ∨ r=10)
    (ha : a<10^d) (hc : c<r) (hb : b<10^(e+1+d)) (hR : R<9) :
    ∃ t < 10^(e+1), t%9=R ∧
      PermanentlyOmitted (10^(e+1+d)*(r*(t*10^d+a)+c)+b) := by
  let P := (10:ℕ)^e
  let A := 10^(e+1)*reverseBlock d a
  let B := (10:ℕ)^(e+1+d)
  let tag : ℕ := if b<A+4*P then 6 else 2
  let bound : ℕ := if b<A+4*P then A else B+upperTail e d r a c
  let off := 1+10*((R+17-tag)%9)
  have pp : 0<P := by dsimp [P]; positivity
  have p0 : P%10=0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ePos.ne'
    simp [P,pow_succ]
  have p9 : P%9=1 := by dsimp [P]; rw [Nat.pow_mod]; norm_num
  have ot : off≤81 := by dsimp [off]; omega
  have tags : tag=2 ∨ tag=6 := by dsimp [tag]; split <;> simp
  have len0 : b≤bound+tag*P+off := by
    dsimp only [bound,tag]
    split_ifs with h
    · omega
    · change b<B at hb; omega
  obtain ⟨i,hi,hit⟩ := sync (bound+tag*P+off-b)
  let u := tag*P+(off+90*i)
  have small : off+90*i<P := by change 90*K+100<P at space; omega
  have ul : u<10^(e+1) := by
    rw [pow_succ']
    change tag*P+(off+90*i)<10*P
    rcases tags with he | he <;> rw [he] <;> omega
  have t9 : (tag*P)%9=tag%9 := by rw [Nat.mul_mod,p9]; simp
  have t0 : (tag*P)%10=0 := by rw [Nat.mul_mod,p0]; simp
  have u9 : u%9=R := by dsimp [u,off]; omega
  have unit : u%10=1 := by dsimp [u,off]; omega
  let t := reverseBlock (e+1) u
  have rt : reverseBlock (e+1) t=u := reverseBlock_twice (e+1) u ul
  have base : t=P+reverseBlock e (u/10) := by
    change u%10*P+reverseBlock e (u/10)=_
    rw [unit,Nat.one_mul]
  have ta : 10^e≤t := by change P≤t; omega
  have tb : t+1<10^(e+1) := by
    rw [pow_succ']
    change t+1<10*P
    have oth : reverseBlock e (u/10)<P := reverseBlock_lt _ _
    omega
  have td : t%10<9 := by
    have spl := reverseBlock_split 1 e tag (off+90*i) small
    have lens : 1+e=e+1 := by omega
    rw [lens] at spl
    change t=10^1*reverseBlock e (off+90*i)+reverseBlock 1 tag at spl
    have tiny : reverseBlock 1 tag=tag := by rcases tags with h | h <;> rw [h] <;> decide
    rw [tiny] at spl
    norm_num at spl
    omega
  refine ⟨t,by omega,(reverseBlock_mod_nine (e+1) u ul).trans u9,?_⟩
  apply tail_witness hr ta tb td ha hc hb
  rw [rt]
  have hhit : PermanentlyOmitted (bound+u-b) := by
    convert hit using 1
    dsimp [u]
    omega
  by_cases sign : b<A+4*P
  · have ts : tag=6 := if_pos sign
    have bs : bound=A := if_pos sign
    rw [bs] at hhit
    exact Or.inl ⟨by change b<A+u; dsimp only [u]; rw [ts]; omega, hhit⟩
  · have ts : tag=2 := if_neg sign
    have bs : bound=B+upperTail e d r a c := if_neg sign
    rw [bs] at hhit
    exact Or.inr ⟨by change A+u<b; dsimp only [u]; rw [ts]; omega, hhit⟩


private theorem large_scale_representative {K e j R : ℕ}
    (sync : ∀ a : ℕ, ∃ i ≤ K, PermanentlyOmitted (a+90*i))
    (ePos : 0<e) (space : 90*K+100<10^e) (large : e+1≤j) (Rlt : R<9*10^j) :
    ∃ x, x≤10^(e+1)*10^j ∧ x%(9*10^j)=R ∧ PermanentlyOmitted x := by
  let d := (j-(e+1))/2
  obtain ⟨r,par,factor⟩ : ∃ r : ℕ, (r=1 ∨ r=10) ∧
      10^(e+1+d)*r*10^d=10^j := by
    have modes : j=e+1+d+d ∨ j=e+1+d+d+1 := by dsimp [d]; omega
    rcases modes with h | h
    · exact ⟨1,Or.inl rfl,by rw [h,Nat.mul_one,pow_add (10:ℕ) (e+1+d) d]⟩
    · exact ⟨10,Or.inr rfl,by rw [h,pow_succ 10 (e+1+d+d),pow_add 10 (e+1+d) d]; ring⟩
  let B := (10:ℕ)^(e+1+d)
  let V := R%10^j
  let b := V%B
  let c := V/B%r
  let a := V/B/r
  have bp : 0<B := by dsimp [B]; positivity
  have rp : 0<r := by rcases par with h | h <;> omega
  have pp : 0<(10:ℕ)^j := by positivity
  have hb : b<B := Nat.mod_lt V bp
  have hc : c<r := Nat.mod_lt _ rp
  have hv : V<10^j := Nat.mod_lt R pp
  have RR : R/10^j<9 := (Nat.div_lt_iff_lt_mul pp).2 (by simpa [Nat.mul_comm] using Rlt)
  have ha : a<10^d := by
    apply (Nat.div_lt_iff_lt_mul rp).2
    apply (Nat.div_lt_iff_lt_mul bp).2
    calc V < 10^j := hv
         _ = (10^d*r)*B := by change B*r*10^d=10^j at factor; rw [←factor]; ring
  obtain ⟨t,tt,tm,hole⟩ := realize_fiber sync ePos space par ha hc hb RR
  let x := t*10^j+V
  have expand : x=B*(r*(t*10^d+a)+c)+b := by
    have udec : b+B*(V/B)=V := Nat.mod_add_div V B
    have vdec : c+r*a=V/B := Nat.mod_add_div (V/B) r
    calc x = t*10^j+(b+B*(c+r*a)) := by rw [vdec,udec]
         _ = _ := by change B*r*10^d=10^j at factor; rw [←factor]; ring
  refine ⟨x, ?_, ?_, by simpa only [expand] using hole⟩
  · calc x ≤ (t+1)*10^j := by dsimp [x]; rw [Nat.add_mul]; omega
         _ ≤ _ := Nat.mul_le_mul_right _ tt
  · have rad : V+10^j*(R/10^j)=R := Nat.mod_add_div R _
    have re : t%9+9*(t/9)=t := Nat.mod_add_div t 9
    have xx : x=(t/9)*(9*10^j)+R := by
      calc x = (t%9+9*(t/9))*10^j+V := by rw [re]
           _ = (t/9)*(9*10^j)+(V+10^j*(R/10^j)) := by rw [tm]; ring
           _ = _ := by rw [rad]
    rw [xx,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt Rlt]

/-- Syndeticity on progressions of fixed step 90 supplies linearly bounded
permanent omissions in every residue class modulo 9 times any power of ten. -/
theorem small_decimal_representatives
    (ap90 : ∃ K : ℕ, ∀ a : ℕ, ∃ i ≤ K, PermanentlyOmitted (a+90*i)) :
    ∃ C : ℕ, 0<C ∧ ∀ j R : ℕ, R<9*10^j →
      ∃ x : ℕ, x≤C*(9*10^j) ∧ x%(9*10^j)=R ∧ PermanentlyOmitted x := by
  obtain ⟨K,sync⟩ := ap90
  let e := 90*K+101
  have space : 90*K+100<10^e :=
    (show 90*K+100≤e by dsimp [e]; omega).trans_lt (Nat.lt_pow_self (by decide))
  refine ⟨(10^(e+1))^2,by positivity,?_⟩
  intro j R Rlt
  let J := max j (e+1)
  have je : j≤J := le_max_left ..
  have ep : 0<e := by dsimp [e]; omega
  have big : e+1≤J := le_max_right ..
  have mono : (10:ℕ)^j≤10^J := Nat.pow_le_pow_right (by decide) je
  obtain ⟨x,xb,xmod,hole⟩ := large_scale_representative sync ep space big
    (Rlt.trans_le (Nat.mul_le_mul_left _ mono))
  refine ⟨x,?_,?_,hole⟩
  · have rise : (10:ℕ)^J≤10^j*10^(e+1) := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [J]; omega)
    calc x ≤ 10^(e+1)*10^J := xb
         _ ≤ 10^(e+1)*(10^j*10^(e+1)) := Nat.mul_le_mul_left _ rise
         _ ≤ _ := by nlinarith only [Nat.zero_le ((10:ℕ)^(e+1)*(10^j*10^(e+1)))]
  · have div : 9*10^j ∣ 9*10^J := Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 10 je)
    rw [← Nat.mod_mod_of_dvd x div,xmod,Nat.mod_eq_of_lt Rlt]

/-- In the actual A357045 walk, any permanent omission gives a uniformly
bounded omitted representative modulo every 9 times a power of ten. -/
theorem small_representatives_of_omission {m : ℕ} (hm : PermanentlyOmitted m) :
    ∃ C : ℕ, 0<C ∧ ∀ j R : ℕ, R<9*10^j →
      ∃ x : ℕ, x≤C*(9*10^j) ∧ x%(9*10^j)=R ∧ PermanentlyOmitted x := by
  apply small_decimal_representatives
  obtain ⟨K,block⟩ := omissions_syndetic_mod90 hm
  refine ⟨K,?_⟩
  intro a
  obtain ⟨x,lo,hi,hole,cong⟩ := block a a
  refine ⟨(x-a)/90,by omega,?_⟩
  have ex : a+90*((x-a)/90)=x := by omega
  rwa [ex]


end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

/-- A row spanning a palindrome has a member adjacent to an omitted representative
of the required residue. The margin keeps that member inside the row. -/
theorem row_hits_omission {d A N s : ℕ} (hd : 0 < d)
    (rep : ∀ v : ℕ, ∃ h, PermanentlyOmitted h ∧ h ≤ A ∧ h ≡ v [MOD d])
    (center : ∃ p, Pal p ∧ s + A ≤ p ∧ p ≤ s + N * d) :
    ∃ t ≤ N, ∃ h ∈ holes Appears A, Pal (s + t * d + h) := by
  obtain ⟨p, hp, hlo, hhi⟩ := center
  obtain ⟨h, ho, hA, hmod⟩ := rep (p - s)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (show h ≤ p - s by omega)).mp hmod
  have he : s + t * d + h = p := by
    rw [Nat.mul_comm] at ht
    omega
  have hmul : t * d ≤ N * d := by omega
  exact ⟨t, le_of_mul_le_mul_right hmul hd, h, mem_holes.mpr ⟨hA, ho⟩, he ▸ hp⟩

/-- Disjoint progressions cannot outnumber the available small successors and the
possible palindromic exceptions. Values in different progressions may interlace. -/
theorem packed_rows_contradiction {d A N B : ℕ} (hd : 0 < d)
    (rep : ∀ v : ℕ, ∃ h, PermanentlyOmitted h ∧ h ≤ A ∧ h ≡ v [MOD d])
    (starts : Finset ℕ)
    (enough : A + 1 + (centers B).card < starts.card)
    (center : ∀ s ∈ starts, ∃ p, Pal p ∧ s + A ≤ p ∧ p ≤ s + N * d)
    (hit : ∀ s ∈ starts, ∀ t ≤ N, Appears (s + t * d) ∨ s + t * d ∈ centers B)
    (disjoint : ∀ s ∈ starts, ∀ u ∈ starts, ∀ t ≤ N, ∀ j ≤ N,
      s + t * d = u + j * d → s = u) : False := by
  classical
  have witnesses (s : ℕ) (hs : s ∈ starts) :
      ∃ t ≤ N, ∃ h ∈ holes Appears A, Pal (s + t * d + h) :=
    row_hits_omission hd rep (center s hs)
  let point (s : ℕ) := if hs : s ∈ starts then s + (witnesses s hs).choose * d else 0
  have point_spec {s : ℕ} (hs : s ∈ starts) :
      (Appears (point s) ∨ point s ∈ centers B) ∧
      ∃ h ∈ holes Appears A, Pal (point s + h) := by
    have w := (witnesses s hs).choose_spec
    simpa only [point, dif_pos hs] using And.intro (hit s hs _ w.1) w.2
  have inj : Set.InjOn point (starts : Set ℕ) := by
    intro s hs u hu eq
    change s ∈ starts at hs
    change u ∈ starts at hu
    exact disjoint s hs u hu _ (witnesses s hs).choose_spec.1
      _ (witnesses u hu).choose_spec.1 (by simpa only [point, dif_pos hs, dif_pos hu] using eq)
  let points := starts.image point
  have spec {z : ℕ} (hz : z ∈ points) :
      (Appears z ∨ z ∈ centers B) ∧ ∃ h ∈ holes Appears A, Pal (z + h) := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    exact point_spec hs
  have small : (points.filter Appears).card ≤ A + 1 := by
    apply pooled_neighbors full_history
    intro z hz
    obtain ⟨hmem,hseen⟩ := Finset.mem_filter.mp hz
    exact ⟨hseen, (spec hmem).2⟩
  have pal : (points.filter fun z ↦ ¬ Appears z).card ≤ (centers B).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hmem,hnot⟩ := Finset.mem_filter.mp hz
    exact (spec hmem).1.resolve_left hnot
  have card : points.card = starts.card := Finset.card_image_of_injOn inj
  have partition := Finset.card_filter_add_card_filter_not (s := points) Appears
  omega

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

def ManyActualRows : Prop := ∀ J T : ℕ, 0<J →
  ∃ b e : ℕ, ∃ starts : Finset ℕ, T≤b ∧ 52*b≤100*e ∧ 100*e≤62*b ∧
    5^(b-J-10) ≤ starts.card ∧
    (∀ s∈starts, ∀ t<10^J, 0<s+t*(9*10^e) ∧ s+t*(9*10^e)≤10^b ∧
      (Appears (s+t*(9*10^e)) ∨ Pal (s+t*(9*10^e)))) ∧
    (∀ s∈starts, ∀ u∈starts, ∀ t<10^J, ∀ j<10^J,
      s+t*(9*10^e)=u+j*(9*10^e) → s=u)

private theorem center_window {s C d N B : ℕ}
    (span : s+N*d ≤ B) (room : C+2≤N) (gap : 10*B ≤ d^2) :
    ∃ p, Pal p ∧ s+C*d ≤ p ∧ p ≤ s+N*d := by
  let mid := s+(C+1)*d
  obtain ⟨p,pal,dist⟩ := A393111.nearestDistance_attained mid
  have hm : mid≤B := by
    have small := Nat.mul_le_mul_right d (show C+1≤N by omega)
    dsimp only [mid]
    omega
  have near := (A393111.distance_sq_le mid).trans ((Nat.mul_le_mul_left 10 hm).trans gap)
  have h : Nat.dist mid p ≤ d := by
    rw [dist]
    nlinarith only [near]
  have extra := Nat.mul_le_mul_right d room
  dsimp only [mid] at h
  unfold Nat.dist at h
  rw [Nat.add_mul] at h extra
  refine ⟨p, ((List.Palindrome.iff_reverse_eq).mp pal).symm, ?_, ?_⟩ <;> omega

private theorem three_fifths (t : ℕ) : (10:ℕ)^(2*t) ≤ 5^(3*t) := by
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private theorem scale_bounds {J C b e : ℕ} (hb : 1000*(C+J+200)≤b)
    (elo : 52*b≤100*e) (ehi : 100*e≤62*b) :
    10*10^b ≤ (9*10^e)^2 ∧ C*(9*10^e)+1+(centers (10^b)).card < 5^(b-J-10) := by
  let B := (10:ℕ)^b
  let d := 9*(10:ℕ)^e
  have hpow : b+1 ≤ 2*e := by omega
  have gap : 10*B ≤ d^2 := by
    have p := Nat.pow_le_pow_right (by decide : 0<10) hpow
    rw [pow_succ, show (10:ℕ)^(2*e)=(10^e)^2 by rw [Nat.mul_comm 2 e, pow_mul]] at p
    dsimp only [B,d]
    nlinarith only [p, Nat.zero_le ((10^e:ℕ)^2)]
  refine ⟨gap,?_⟩
  have cb := centers_card_sqrt (X := B) (Nat.one_le_pow b 10 (by decide))
  have sq : B ≤ d^2 := by omega
  have sqr : Real.sqrt (B:ℝ) ≤ (d:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast sq⟩
  have cntReal : ((centers B).card:ℝ) ≤ 120*d := by linarith
  have cnt : (centers B).card ≤ 120*d := by exact_mod_cast cntReal
  let w := (b-J-10)/3
  have triple : 3*w ≤ b-J-10 := Nat.mul_div_le _ _
  have space : e+(C+130) ≤ 2*w := by dsimp [w]; omega
  have p₁ := Nat.pow_le_pow_right (by decide : 0<10) space
  have p₂ := Nat.pow_le_pow_right (by decide : 0<5) triple
  have grow : 10^e*10^(C+130) ≤ (5:ℕ)^(b-J-10) := by
    rw [←pow_add]
    exact p₁.trans ((three_fifths w).trans p₂)
  have coeff : 9*(C+121) < (10:ℕ)^(C+130) := by
    have x := Nat.lt_pow_self (a := 10) (n := C+128) (by decide)
    rw [show C+130=(C+128)+2 by omega, pow_add]
    norm_num
    omega
  have strict := Nat.mul_lt_mul_of_pos_left coeff (show 0 < (10:ℕ)^e by positivity)
  change C*d+1+(centers B).card < 5^(b-J-10)
  dsimp only [d] at cnt ⊢
  nlinarith only [cnt, grow, strict, Nat.one_le_pow e 10 (by decide)]

/-- The original statement follows from the actual separated rows, with all scale
comparisons and the selection of omitted representatives discharged. -/
theorem original_of_many_rows (rows : ManyActualRows) :
    ∀ m : ℕ, ¬ Pal m → ∃ n : ℕ, 1≤n ∧ a n=m := by
  intro m hp
  by_contra missing
  obtain ⟨C,hC,reps⟩ := small_representatives_of_omission (m := m) ⟨hp,missing⟩
  let J := C+5
  let N := (10:ℕ)^J-1
  have plenty : C+2 ≤ N := by
    have high := Nat.lt_pow_self (a := 10) (n := J) (by decide)
    dsimp only [N,J] at *
    omega
  obtain ⟨b,e,S,hb,elo,ehi,count,values,inj⟩ := rows J (1000*(C+J+200)) (by dsimp [J]; omega)
  obtain ⟨gap,large⟩ := scale_bounds hb elo ehi
  let d := 9*(10:ℕ)^e
  have hd : 0<d := by dsimp [d]; positivity
  have pos : 0 < (10:ℕ)^J := by positivity
  refine packed_rows_contradiction (d := d) (A := C*d) (N := N) (B := 10^b) hd ?_ S
    (large.trans_le count) ?_ ?_ ?_
  · intro v
    obtain ⟨h,hlo,cong,hh⟩ := reps e (v%d) (Nat.mod_lt _ hd)
    exact ⟨h,hh,hlo,cong⟩
  · intro s hs
    exact center_window (values s hs N (by dsimp [N]; omega)).2.1 plenty gap
  · intro s hs t ht
    obtain ⟨hpos,hhi,seen | pal⟩ := values s hs t (by dsimp only [N] at ht; omega)
    · exact Or.inl seen
    · exact Or.inr (mem_centers.mpr ⟨⟨hpos,hhi⟩,pal⟩)
  · intro s hs u hu t ht j hj
    exact inj s hs u hu t (by dsimp only [N] at ht; omega) j (by dsimp only [N] at hj; omega)

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

end

section

/-! Decimal digit families for the arithmetic progressions in A357045. -/
namespace RowDigitCount

abbrev Word (w : ℕ) := Fin w → Fin 5

/-- Decimal positions are ordered from units upward. -/
def decimalWord {w : ℕ} (d : Word w) : ℕ :=
  Nat.ofDigits 10 (List.ofFn fun i => (d i).val)

private theorem word_digits_lt {w : ℕ} (d : Word w) :
    ∀ a ∈ (List.ofFn fun i => (d i).val), a < 10 := by
  intro a h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact lt_trans (d i).isLt (by decide)

theorem decimalWord_lt {w : ℕ} (d : Word w) : decimalWord d < 10 ^ w := by
  simpa [decimalWord] using Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) (word_digits_lt d)

theorem decimalWord_injective {w : ℕ} : Function.Injective (@decimalWord w) := by
  intro a b h
  have hl := Nat.ofDigits_inj_of_len_eq (b := 10) (by decide) (by simp)
    (word_digits_lt a) (word_digits_lt b) h
  have hf := List.ofFn_injective hl
  funext i
  exact Fin.ext (congrFun hf i)

/-- Five permissible high digits on the same side of the input digit.
    Each is given by its distance from the minimum permissible digit. -/
def selectedDigit (x : Fin 10) (v : Fin 5) : ℕ :=
  (if x.val ≤ 4 then x.val + 1 else 0) + v.val

theorem selectedDigit_lt (x : Fin 10) (v : Fin 5) : selectedDigit x v < 10 := by
  have hv := v.isLt
  unfold selectedDigit
  split <;> omega

/-- The outgoing borrow is independent of both the choice and incoming borrow. -/
theorem selectedDigit_borrow (x : Fin 10) (v : Fin 5) (c : ℕ) (hc : c ≤ 1) :
    selectedDigit x v < x.val + c ↔ 5 ≤ x.val := by
  have hv := v.isLt
  unfold selectedDigit
  split <;> omega

theorem selectedDigit_dist (x : Fin 10) (v : Fin 5) :
    selectedDigit x v = selectedDigit x 0 + v.val := by simp [selectedDigit]

/-- A row is indexed by its digits below the variable block and above its guard. -/
abbrev RowIndex (lo hi : ℕ) := Word lo × Word hi

/-- The guard digit immediately above the middle block is zero in the increment. -/
def weight {lo hi : ℕ} (j tail : ℕ) (a : RowIndex lo hi) (t : Fin (10 ^ j)) : ℕ :=
  10 ^ tail * (decimalWord a.1 + 10 ^ lo * (t.val + 10 ^ (j + 1) * decimalWord a.2))

private theorem pack_inj {a a' b b' m : ℕ} (ha : a < m) (ha' : a' < m)
    (h : a + m * b = a' + m * b') : a = a' ∧ b = b' := by
  have hlow := congrArg (fun n : ℕ => n % m) h
  have heq : a = a' := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using hlow
  subst a'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

/-- Every choice of the independent digits and the middle block produces a different weight. -/
theorem weight_injective {lo hi : ℕ} (j tail : ℕ) :
    Function.Injective (fun a : RowIndex lo hi × Fin (10 ^ j) => weight j tail a.1 a.2) := by
  rintro ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩ h
  change 10 ^ tail * _ = 10 ^ tail * _ at h
  have hh := Nat.eq_of_mul_eq_mul_left (show 0 < 10 ^ tail by positivity) h
  obtain ⟨ha, hs⟩ := pack_inj (decimalWord_lt a) (decimalWord_lt a') hh
  have hpow : 10 ^ j ≤ 10 ^ (j+1) := by rw [pow_succ]; omega
  obtain ⟨ht, hb⟩ := pack_inj (lt_of_lt_of_le t.isLt hpow) (lt_of_lt_of_le t'.isLt hpow) hs
  exact Prod.ext (Prod.ext (decimalWord_injective ha) (decimalWord_injective hb)) (Fin.ext ht)

theorem row_index_card (lo hi : ℕ) : Fintype.card (RowIndex lo hi) = 5 ^ (lo + hi) := by
  simp [RowIndex, Word, pow_add]

/-- Subtraction on the actual positive integer outputs. -/
def output {lo hi : ℕ} (j tail z₀ : ℕ) (a : RowIndex lo hi) (t : Fin (10 ^ j)) : ℕ :=
  z₀ - 9 * weight j tail a t

def Fits (lo hi j tail z₀ : ℕ) : Prop :=
  ∀ (a : RowIndex lo hi) (t : Fin (10 ^ j)), 9 * weight j tail a t ≤ z₀

theorem output_injective {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀) :
    Function.Injective (fun a : RowIndex lo hi × Fin (10 ^ j) => output j tail z₀ a.1 a.2) := by
  intro a b eq
  have h₁ := hfit a.1 a.2
  have h₂ := hfit b.1 b.2
  change z₀ - 9 * weight j tail a.1 a.2 = z₀ - 9 * weight j tail b.1 b.2 at eq
  apply weight_injective j tail
  change weight j tail a.1 a.2 = weight j tail b.1 b.2
  omega

/-- The exact progression, enumerated from its largest term downward. -/
theorem output_progression {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀)
    (a : RowIndex lo hi) (t : Fin (10 ^ j)) :
    output j tail z₀ a t + (9 * 10 ^ (tail + lo)) * t.val =
      output j tail z₀ a ⟨0, by positivity⟩ := by
  let zero : Fin (10 ^ j) := ⟨0, by positivity⟩
  have hw : weight j tail a t = weight j tail a zero + 10 ^ (tail + lo) * t.val := by
    simp [weight, zero, pow_add]
    ring
  have hlast := hfit a t
  have hzero := hfit a zero
  change z₀ - 9 * weight j tail a t + (9 * 10 ^ (tail + lo)) * t.val =
    z₀ - 9 * weight j tail a zero
  rw [hw, mul_add, ← mul_assoc] at hlast ⊢
  omega

def row {lo hi : ℕ} (j tail z₀ : ℕ) (a : RowIndex lo hi) : Finset ℕ :=
  Finset.univ.image (output j tail z₀ a)

theorem row_card {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀) (a : RowIndex lo hi) :
    (row j tail z₀ a).card = 10 ^ j := by
  have hinj : Function.Injective (output j tail z₀ a) := by
    intro t u h
    exact congrArg Prod.snd (output_injective hfit (a₁ := (a,t)) (a₂ := (a,u)) h)
  simp [row, Finset.card_image_of_injective _ hinj]

theorem row_disjoint {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀)
    {a b : RowIndex lo hi} (hab : a ≠ b) : Disjoint (row j tail z₀ a) (row j tail z₀ b) := by
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxa
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hxb
  exact hab (congrArg Prod.fst (output_injective hfit (a₁ := (a,t)) (a₂ := (b,u)) hu.symm))

theorem row_injective {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀) :
    Function.Injective (row (lo := lo) (hi := hi) j tail z₀) := by
  intro a b h
  by_contra hab
  let t : Fin (10 ^ j) := ⟨0, by positivity⟩
  have hm : output j tail z₀ a t ∈ row j tail z₀ a :=
    Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  exact (Finset.disjoint_left.mp (row_disjoint hfit hab)) hm (h ▸ hm)

def rows (lo hi j tail z₀ : ℕ) : Finset (Finset ℕ) :=
  Finset.univ.image (row (lo := lo) (hi := hi) j tail z₀)

/-- This counts distinct finite sets of actual integer outputs. -/
theorem rows_card {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀) :
    (rows lo hi j tail z₀).card = 5 ^ (lo + hi) := by
  simpa [rows, Finset.card_image_of_injective _ (row_injective hfit)] using row_index_card lo hi

/-- The low-to-high increment digits, including the bottom zero padding and guard. -/
def increments {lo hi : ℕ} (j tail : ℕ) (a : RowIndex lo hi) (t : Fin (10 ^ j)) :
    List ℕ :=
  List.replicate tail 0 ++ List.ofFn (fun i => (a.1 i).val) ++
    Nat.digitsAppend 10 j t.val ++ [0] ++ List.ofFn (fun i => (a.2 i).val)

theorem increments_length {lo hi : ℕ} (j tail : ℕ) (a : RowIndex lo hi) (t : Fin (10 ^ j)) :
    (increments j tail a t).length = tail + lo + j + 1 + hi := by
  simp [increments, Nat.length_digitsAppend (by decide) j t.isLt]
  omega

theorem increments_lt {lo hi : ℕ} (j tail : ℕ) (a : RowIndex lo hi) (t : Fin (10 ^ j)) :
    ∀ d ∈ increments j tail a t, d < 10 := by
  intro d hd
  simp only [increments, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
  rcases hd with ((((⟨_,rfl⟩ | h) | h) | rfl) | h)
  · decide
  · exact word_digits_lt a.1 d h
  · exact Nat.lt_of_mem_digitsAppend (by decide) j d h
  · decide
  · exact word_digits_lt a.2 d h

theorem increments_value {lo hi : ℕ} (j tail : ℕ) (a : RowIndex lo hi) (t : Fin (10 ^ j)) :
    Nat.ofDigits 10 (increments j tail a t) = weight j tail a t := by
  have ht : Nat.ofDigits 10 (Nat.digitsAppend 10 j t.val) = t.val := by
    simp [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  simp [increments, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, ht,
    Nat.length_digitsAppend (by decide) j t.isLt, Nat.ofDigits, weight, decimalWord, pow_add]
  ring

theorem weight_lt {lo hi : ℕ} (j tail : ℕ) (a : RowIndex lo hi) (t : Fin (10 ^ j)) :
    weight j tail a t < 10 ^ (tail + lo + j + 1 + hi) := by
  rw [← increments_value, ← increments_length j tail a t]
  exact Nat.ofDigits_lt_base_pow_length (by decide) (increments_lt j tail a t)

/-- A scale bound, independent of all free digits, ensures that subtraction never truncates. -/
theorem fits_of_scale {lo hi j tail z₀ : ℕ}
    (hz : 9 * 10 ^ (tail + lo + j + 1 + hi) ≤ z₀) : Fits lo hi j tail z₀ := by
  intro a t
  have := weight_lt j tail a t
  omega

/-- Sum of the same high-digit change and two lower mirrored contributions.
    The two lower contributions shift by one decimal place between the input
    palindrome and the palindrome with one fewer decimal digit. -/
theorem mirrored_subtraction (q₀ y₀ high w : ℕ) :
    (q₀ + high + w) - (y₀ + high + 10 * w) = (q₀ - y₀) - 9 * w := by
  omega

/-- The ascending first term of a row. -/
def start {lo hi : ℕ} (j tail z₀ : ℕ) (a : RowIndex lo hi) : ℕ :=
  output j tail z₀ a ⟨10 ^ j - 1, Nat.sub_lt (by positivity) (by decide)⟩

theorem ascending_eq {lo hi j tail z₀ t : ℕ} (hfit : Fits lo hi j tail z₀)
    (a : RowIndex lo hi) (ht : t < 10 ^ j) :
    start j tail z₀ a + t * (9 * 10 ^ (tail + lo)) =
      output j tail z₀ a ⟨10 ^ j - 1 - t, by omega⟩ := by
  let last : Fin (10 ^ j) := ⟨10 ^ j - 1, by omega⟩
  let comp : Fin (10 ^ j) := ⟨10 ^ j - 1 - t, by omega⟩
  have hsplit : last.val = t + comp.val := by dsimp [last, comp]; omega
  have hlast := output_progression hfit a last
  have hcomp := output_progression hfit a comp
  rw [hsplit, mul_add, Nat.mul_comm (9 * 10 ^ (tail + lo)) t] at hlast
  change output j tail z₀ a last + t * (9 * 10 ^ (tail + lo)) = output j tail z₀ a comp
  omega

theorem ascending_disjoint {lo hi j tail z₀ t u : ℕ} (hfit : Fits lo hi j tail z₀)
    (a b : RowIndex lo hi) (ht : t < 10 ^ j) (hu : u < 10 ^ j)
    (eq : start j tail z₀ a + t * (9 * 10 ^ (tail + lo)) =
      start j tail z₀ b + u * (9 * 10 ^ (tail + lo))) : a = b := by
  rw [ascending_eq hfit a ht, ascending_eq hfit b hu] at eq
  exact congrArg Prod.fst (output_injective hfit
    (a₁ := (a, ⟨10 ^ j - 1 - t, by omega⟩)) (a₂ := (b, ⟨10 ^ j - 1 - u, by omega⟩)) eq)

theorem start_injective {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀) :
    Function.Injective (start (lo := lo) (hi := hi) j tail z₀) := by
  intro a b h
  apply ascending_disjoint hfit a b (t := 0) (u := 0) (by positivity) (by positivity)
  simpa using h

def starts (lo hi j tail z₀ : ℕ) : Finset ℕ :=
  Finset.univ.image (start (lo := lo) (hi := hi) j tail z₀)

theorem starts_card {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀) :
    (starts lo hi j tail z₀).card = 5 ^ (lo + hi) := by
  simpa [starts, Finset.card_image_of_injective _ (start_injective hfit)] using row_index_card lo hi

theorem starts_disjoint {lo hi j tail z₀ : ℕ} (hfit : Fits lo hi j tail z₀)
    {s v : ℕ} (hs : s ∈ starts lo hi j tail z₀) (hv : v ∈ starts lo hi j tail z₀)
    {t u : ℕ} (ht : t ≤ 10 ^ j - 1) (hu : u ≤ 10 ^ j - 1)
    (eq : s + t * (9 * 10 ^ (tail + lo)) = v + u * (9 * 10 ^ (tail + lo))) :
    s = v := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  have hpow : 0 < 10 ^ j := by positivity
  exact congrArg _ (ascending_disjoint hfit a b (t := t) (u := u) (by omega) (by omega) eq)

end RowDigitCount

end

section

namespace RowDigitCount

open OMA.S_oeis_a357045 OMA.S_oeis_a357045.PrivateResearch

abbrev digitValue (L : List ℕ) := Nat.ofDigits 10 L
abbrev plusDigit (a : ℕ × ℕ) := a.1 + a.2

private theorem value_plus (pairs : List (ℕ × ℕ)) :
    digitValue (pairs.map plusDigit) = digitValue (pairs.map Prod.fst) + digitValue (pairs.map Prod.snd) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, digitValue, Nat.ofDigits_cons] at ih ⊢
    rw [ih]
    unfold plusDigit
    omega

/-- A palindrome assembled from its low digits, a palindromic middle, and the reflected low digits. -/
def frame (wing center : List ℕ) : ℕ := digitValue (wing ++ center ++ wing.reverse)

theorem digits_frame {d : ℕ} {ds center : List ℕ} (hd : d ≠ 0)
    (hw : ∀ n ∈ d :: ds, n < 10) (hc : ∀ n ∈ center, n < 10) :
    Nat.digits 10 (frame (d :: ds) center) = (d :: ds) ++ center ++ (d :: ds).reverse := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro n hn
    rcases List.mem_append.mp hn with h | h
    · exact (List.mem_append.mp h).elim (hw n) (hc n)
    · exact hw n (List.mem_reverse.mp h)
  · intro _
    simpa [List.reverse_cons, List.append_assoc] using hd

theorem pal_frame {d : ℕ} {ds center : List ℕ} (hd : d ≠ 0)
    (hw : ∀ n ∈ d :: ds, n < 10) (hc : ∀ n ∈ center, n < 10)
    (hmid : center.reverse = center) : Pal (frame (d :: ds) center) := by
  unfold Pal
  rw [digits_frame hd hw hc]
  simp [hmid, List.append_assoc]

theorem frame_change (pairs : List (ℕ × ℕ)) (center : List ℕ) :
    frame (pairs.map plusDigit) center =
      frame (pairs.map Prod.fst) center + digitValue (pairs.map Prod.snd) +
      10 ^ (pairs.length + center.length) * digitValue (pairs.map Prod.snd).reverse := by
  have hrev : digitValue (pairs.map plusDigit).reverse =
      digitValue (pairs.map Prod.fst).reverse + digitValue (pairs.map Prod.snd).reverse := by
    simpa only [List.map_reverse] using value_plus pairs.reverse
  have hv := value_plus pairs
  simp only [frame, digitValue, Nat.ofDigits_append, List.length_append, List.length_map] at *
  rw [hv, hrev]
  ring

/-- Decimal arithmetic for the two palindromes with consecutive lengths.
    In low-digit order the increments shift from `0 :: changes` to `changes ++ [0]`. -/
theorem adjacent_frame_gap (p q : List (ℕ × ℕ)) (pc qc changes : List ℕ) (x : ℕ)
    (pΔ : p.map Prod.snd = 0 :: changes) (qΔ : q.map Prod.snd = changes ++ [0])
    (mid : pc.length = qc.length + 1) (hxp : x ≤ frame (p.map Prod.fst) pc) :
    frame (q.map plusDigit) qc - (frame (p.map plusDigit) pc - x) =
      (frame (q.map Prod.fst) qc - (frame (p.map Prod.fst) pc - x)) - 9 * digitValue changes := by
  have plen : p.length = changes.length + 1 := by simpa using congrArg List.length pΔ
  have qlen : q.length = changes.length + 1 := by simpa using congrArg List.length qΔ
  rw [frame_change, frame_change, pΔ, qΔ, mid, plen, qlen]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, Nat.ofDigits_append_zero, Nat.ofDigits_cons,
    zero_add, digitValue]
  have hp : 10 ^ (changes.length + 1 + (qc.length + 1)) =
      10 ^ (changes.length + 1 + qc.length) * 10 := by ring
  rw [hp]
  ring_nf at *
  omega

/-- If the next endpoint exceeds a smaller legal neighbor, that neighbor has already appeared. -/
theorem appears_on_saturated_row {i x y : ℕ} (hx : a (i+1) = x)
    (hl : y < next (terms i)) (hy : ¬ Pal y) (hp : Pal (x+y)) : Appears y := by
  by_cases hv : y ∈ terms i
  · exact index_of_mem hv
  · rw [← hx, index_of_endpoint] at hp
    have := next_le hy hv hp
    omega

/-- An actual visit forces the distance to its strictly larger palindrome in the same
    half-prefix whenever that distance is itself nonpalindromic. -/
theorem appears_in_same_block {y q b : ℕ} (hyq : y < q) (hq : Pal q)
    (hlen : 2*b ≤ (Nat.digits 10 q).length) (hblock : y / 10^b = q / 10^b) :
    ¬ Pal y ∧ (Appears y → ¬ Pal (q-y) → Appears (q-y)) := by
  constructor
  · intro hy
    have eq := unique_in_block hq hy hlen hblock.symm
    omega
  · intro hy hd
    obtain ⟨i, hx, _⟩ := OmissionDensity.full_history y hy
    by_cases hvis : q-y ∈ terms i
    · exact index_of_mem hvis
    · have hadd : y + (q-y) = q := by omega
      have hsum : Pal (y + (q-y)) := hadd.symm ▸ hq
      have hend : (terms i).getLastD 0 = y := (index_of_endpoint i).symm.trans hx
      have hle := next_le hd hvis (show Pal ((terms i).getLastD 0 + (q-y)) by rw [hend]; exact hsum)
      let n := next (terms i)
      have hv : Pal (y+n) := by
        simpa only [← hx, index_of_endpoint, n] using (next_spec (terms i) (endpoint_pos i)).2.2
      have hlow : y / 10^b ≤ (y+n) / 10^b := Nat.div_le_div_right (by omega)
      have hup : (y+n) / 10^b ≤ q / 10^b := Nat.div_le_div_right (by dsimp [n]; omega)
      have eq := unique_in_block hq hv hlen (by omega)
      have hn : q-y = next (terms i) := by change q-y = n; omega
      rw [hn]
      exact ⟨i+2, by omega, index_of_next i⟩

/-- The two actual palindrome frames force the precise output integer. -/
theorem actual_frame_output {i x b : ℕ} (p q : List (ℕ × ℕ)) (pc qc changes : List ℕ)
    (pΔ : p.map Prod.snd = 0 :: changes) (qΔ : q.map Prod.snd = changes ++ [0])
    (mid : pc.length = qc.length + 1) (hxp : x ≤ frame (p.map Prod.fst) pc)
    (hx : a (i+1) = x)
    (pp : Pal (frame (p.map plusDigit) pc)) (qp : Pal (frame (q.map plusDigit) qc))
    (small : frame (p.map plusDigit) pc - x < next (terms i))
    (larger : frame (p.map plusDigit) pc - x < frame (q.map plusDigit) qc)
    (hlen : 2*b ≤ (Nat.digits 10 (frame (q.map plusDigit) qc)).length)
    (sameBlock : (frame (p.map plusDigit) pc - x) / 10^b = frame (q.map plusDigit) qc / 10^b)
    {z₀ : ℕ} (baseline : frame (q.map Prod.fst) qc - (frame (p.map Prod.fst) pc - x) = z₀) :
    Appears (z₀ - 9 * digitValue changes) ∨ Pal (z₀ - 9 * digitValue changes) := by
  let y := frame (p.map plusDigit) pc - x
  let m := frame (q.map plusDigit) qc - y
  have hxe : x ≤ frame (p.map plusDigit) pc := by rw [frame_change]; omega
  have hxy : x+y = frame (p.map plusDigit) pc := by dsimp [y]; omega
  have h := appears_in_same_block larger qp hlen sameBlock
  have hy : Appears y := appears_on_saturated_row hx small h.1 (hxy.symm ▸ pp)
  have heq : m = z₀ - 9 * digitValue changes := by
    dsimp [m, y]
    rw [adjacent_frame_gap p q pc qc changes x pΔ qΔ mid hxp, baseline]
  rw [← heq]
  by_cases hm : Pal m
  · exact Or.inr hm
  · exact Or.inl (h.2 hy hm)

/-- Digit legality and the nonzero leading digit, before evaluating the two mirror halves. -/
def ValidFrame (wing center : List ℕ) : Prop :=
  (∃ d ds, wing = d :: ds ∧ d ≠ 0) ∧ (∀ n ∈ wing, n < 10) ∧
    (∀ n ∈ center, n < 10) ∧ center.reverse = center

theorem valid_frame_info {wing center : List ℕ} (hv : ValidFrame wing center) :
    Pal (frame wing center) ∧ Nat.digits 10 (frame wing center) = wing ++ center ++ wing.reverse := by
  obtain ⟨⟨d, ds, rfl, hd⟩, hw, hc, hm⟩ := hv
  exact ⟨pal_frame hd hw hc hm, digits_frame hd hw hc⟩

theorem adjacent_frame_values (p q : List (ℕ × ℕ)) (pc qc changes : List ℕ)
    (pΔ : p.map Prod.snd = 0 :: changes) (qΔ : q.map Prod.snd = changes ++ [0])
    (mid : pc.length = qc.length + 1) :
    ∃ h, frame (p.map plusDigit) pc = frame (p.map Prod.fst) pc + 10^p.length * h + 10 * digitValue changes ∧
      frame (q.map plusDigit) qc = frame (q.map Prod.fst) qc + 10^p.length * h + digitValue changes := by
  have plen : p.length = changes.length + 1 := by simpa using congrArg List.length pΔ
  have qlen : q.length = changes.length + 1 := by simpa using congrArg List.length qΔ
  refine ⟨10 ^ pc.length * digitValue changes.reverse, ?_, ?_⟩
  · rw [frame_change, pΔ]
    simp only [List.reverse_cons, Nat.ofDigits_append_zero, Nat.ofDigits_cons, zero_add, digitValue,
      pow_add]
    ring
  · rw [frame_change, qΔ, plen, qlen, mid]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Nat.ofDigits_append_zero, Nat.ofDigits_cons, zero_add, digitValue,
      pow_add, pow_one]
    ring

/-- A single pair of baseline margins suffices for all low changes up to the fixed budget. -/
theorem prefix_window {B u v budget w : ℕ} (hB : 0 < B) (same : u / B = v / B)
    (gap : u % B + budget < v % B) (top : v % B + budget < B) (hw : 10*w ≤ budget) (h : ℕ) :
    (u + B*h + 10*w) / B = (v + B*h + w) / B ∧ u + B*h + 10*w < v + B*h + w := by
  have hu := Nat.mod_add_div u B
  have hv := Nat.mod_add_div v B
  have hu' : u + B*h + 10*w = (u%B + 10*w) + B*(u/B+h) := by rw [mul_add]; omega
  have hv' : v + B*h + w = (v%B + w) + B*(v/B+h) := by rw [mul_add]; omega
  rw [hu', hv', same, Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt (show u % B + 10*w < B by omega),
    Nat.div_eq_of_lt (show v % B + w < B by omega)]
  omega

private theorem take_same (pairs : List (ℕ × ℕ)) (k : ℕ)
    (h : (pairs.map Prod.snd).take k = List.replicate k 0) :
    (pairs.map plusDigit).take k = (pairs.map Prod.fst).take k := by
  induction k generalizing pairs with
  | zero => simp
  | succ k ih =>
    cases pairs with
    | nil => simp
    | cons p ps =>
      simp only [List.map_cons, List.take_succ_cons, List.replicate_succ, List.cons.injEq] at h
      simp [plusDigit, h.1, ih ps h.2]

/-- Reading the common leading digits bounds every mirror in the same coarse decimal interval. -/
theorem leading_block {wing center : List ℕ} (valid : ValidFrame wing center)
    (k : ℕ) (hk : k ≤ wing.length) :
    frame wing center / 10 ^ (2*wing.length + center.length - k) =
      digitValue (wing.take k).reverse := by
  obtain ⟨hp, hw⟩ := valid_frame_info valid
  have len : (Nat.digits 10 (frame wing center)).length = 2*wing.length + center.length := by
    rw [hw]; simp; omega
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide)]
  apply congrArg (Nat.ofDigits 10)
  have hr := List.reverse_take (l := Nat.digits 10 (frame wing center)) (i := k)
  rw [← hp] at hr
  rw [← len, ← hr]
  congr 1
  rw [hw, List.append_assoc, List.take_append_of_le_length hk]

/-- A common prefix of the changed and baseline input frames. -/
theorem unchanged_leading_block (p : List (ℕ × ℕ)) (pc : List ℕ) (k : ℕ) (hk : k ≤ p.length)
    (hzero : (p.map Prod.snd).take k = List.replicate k 0)
    (pv : ValidFrame (p.map plusDigit) pc) (pv₀ : ValidFrame (p.map Prod.fst) pc) :
    frame (p.map plusDigit) pc / 10^(2*p.length+pc.length-k) =
      frame (p.map Prod.fst) pc / 10^(2*p.length+pc.length-k) := by
  have hs := leading_block pv k (by simpa using hk)
  have hz := leading_block pv₀ k (by simpa using hk)
  simp only [List.length_map] at hs hz
  rw [hs, hz, take_same p k hzero]

/-- All numeric inequalities across the free choices follow from a baseline prefix
    bound and two baseline margins. The only per-wing conditions are digit admissibility
    and the specified locations of the increments. -/
theorem actual_frame_from_baseline {i x k budget z₀ : ℕ}
    (p q : List (ℕ × ℕ)) (pc qc changes : List ℕ)
    (pΔ : p.map Prod.snd = 0 :: changes) (qΔ : q.map Prod.snd = changes ++ [0])
    (mid : pc.length = qc.length + 1) (hxp : x ≤ frame (p.map Prod.fst) pc)
    (hx : a (i+1) = x) (pv : ValidFrame (p.map plusDigit) pc)
    (pv₀ : ValidFrame (p.map Prod.fst) pc) (qv : ValidFrame (q.map plusDigit) qc)
    (hk : k ≤ p.length) (topFixed : (p.map Prod.snd).take k = List.replicate k 0)
    (fits : (frame (p.map Prod.fst) pc / 10^(2*p.length+pc.length-k) + 1) *
      10^(2*p.length+pc.length-k) ≤ x + next (terms i))
    (same : (frame (p.map Prod.fst) pc - x) / 10^p.length = frame (q.map Prod.fst) qc / 10^p.length)
    (gap : (frame (p.map Prod.fst) pc - x) % 10^p.length + budget <
      frame (q.map Prod.fst) qc % 10^p.length)
    (top : frame (q.map Prod.fst) qc % 10^p.length + budget < 10^p.length)
    (hw : 10 * digitValue changes ≤ budget)
    (baseline : frame (q.map Prod.fst) qc - (frame (p.map Prod.fst) pc-x) = z₀) :
    Appears (z₀ - 9 * digitValue changes) ∨ Pal (z₀ - 9 * digitValue changes) := by
  have equalLen : p.length = q.length := by
    have hp := congrArg List.length pΔ
    have hq := congrArg List.length qΔ
    simp at hp hq
    omega
  obtain ⟨h, hP, hQ⟩ := adjacent_frame_values p q pc qc changes pΔ qΔ mid
  have hy : frame (p.map plusDigit) pc - x = frame (p.map Prod.fst) pc - x +
      10^p.length * h + 10*digitValue changes := by omega
  obtain ⟨hblock, hlt⟩ := prefix_window (by positivity) same gap top hw h
  rw [←hy, ←hQ] at hblock hlt
  obtain ⟨qpal, qdigits⟩ := valid_frame_info qv
  have qlen : 2*p.length ≤ (Nat.digits 10 (frame (q.map plusDigit) qc)).length := by
    rw [qdigits, equalLen]
    simp
    omega
  have hprefix := unchanged_leading_block p pc k hk topFixed pv pv₀
  have small : frame (p.map plusDigit) pc - x < next (terms i) := by
    have hltP := Nat.lt_mul_div_succ (frame (p.map plusDigit) pc)
      (show 0 < 10^(2*p.length+pc.length-k) by positivity)
    rw [hprefix, mul_comm] at hltP
    have hn : 0 < next (terms i) := by
      have hn := (next_spec (terms i) (endpoint_pos i)).1
      exact Nat.pos_of_ne_zero fun e => hn (e ▸ (rfl : Pal 0))
    omega
  exact actual_frame_output p q pc qc changes pΔ qΔ mid hxp hx (valid_frame_info pv).1
    qpal small hlt qlen hblock baseline

end RowDigitCount

end

section

namespace RowDigitCount

def digitAt (n i : ℕ) : ℕ := n / 10^i % 10

theorem digitAt_lt (n i : ℕ) : digitAt n i < 10 := Nat.mod_lt _ (by decide)

private theorem quotient_borrow {p x m : ℕ} (hx : x ≤ p) (hm : 0 < m) :
    ∃ c ≤ 1, p/m = (p-x)/m + x/m + c := by
  have h := Nat.add_div (a := p-x) (b := x) hm
  rw [Nat.sub_add_cancel hx] at h
  split at h
  · exact ⟨1, by decide, h⟩
  · exact ⟨0, by decide, h⟩

/-- The five independent digits leave room in the baseline high half of P−x. -/
theorem five_digit_headroom {p x i : ℕ} (hx : x ≤ p)
    (base : digitAt p i = selectedDigit ⟨digitAt x i, digitAt_lt _ _⟩ 0) :
    digitAt (p-x) i + 4 < 10 := by
  obtain ⟨c, hc, eq⟩ := quotient_borrow hx (show 0 < 10^i by positivity)
  dsimp [selectedDigit, digitAt] at base ⊢
  split at base <;> omega

/-- The central control forces the leading digit of the reflected low half to be 4 or 5. -/
theorem center_digit {p x i : ℕ} (hx : x ≤ p)
    (base : digitAt p i = (digitAt x i + 5) % 10) :
    digitAt (p-x) i = 4 ∨ digitAt (p-x) i = 5 := by
  obtain ⟨c, hc, eq⟩ := quotient_borrow hx (show 0 < 10^i by positivity)
  dsimp [digitAt] at base ⊢
  omega

/-- A unit guard followed by J zero digits in P, against J+1 zeros in x,
    leaves an entire J-digit zero block in the baseline P−x. -/
theorem guard_block {p x i J : ℕ} (hx : x ≤ p)
    (pblock : p / 10^i % 10^(J+1) = 1) (xblock : x / 10^i % 10^(J+1) = 0) :
    (p-x) / 10^(i+1) % 10^J = 0 := by
  let B := 10^(J+1)
  obtain ⟨c, hc, eq⟩ := quotient_borrow hx (show 0 < 10^i by positivity)
  have hB : 1 < B := by
    dsimp [B]
    rw [pow_succ]
    have hpos : 0 < 10^J := by positivity
    omega
  have pp : p/10^i ≡ 1 [MOD B] := by change _ % _ = _ % _; rw [Nat.mod_eq_of_lt hB]; exact pblock
  have xx : x/10^i ≡ 0 [MOD B] := by change _ % _ = 0 % _; simpa [B] using xblock
  let u := (p-x)/10^i
  have hold : u + c ≡ 1 [MOD B] := by
    calc u+c ≡ (u + x/10^i)+c [MOD B] := by
          simpa only [Nat.add_zero] using ((xx.symm.add_left u).add_right c)
         _ ≡ 1 [MOD B] := eq ▸ pp
  have hu : u ≡ 1-c [MOD B] := Nat.ModEq.add_right_cancel' c (by rwa [Nat.sub_add_cancel hc])
  change u%B = (1-c)%B at hu
  rw [Nat.mod_eq_of_lt (show 1-c < B by omega)] at hu
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, mul_comm 10 (10^J)]
  change u % (10^J * 10) / 10 = 0
  change u % (10^J * 10) = 1-c at hu
  rw [hu]
  omega

end RowDigitCount

end

section

namespace RowDigitCount

/-- Tuning the digit just below the center leaves the entire coarse input prefix fixed. -/
theorem tune_change (wing center : List ℕ) (t : ℕ) :
    frame (wing ++ [t]) center = frame (wing ++ [0]) center +
      10^wing.length * t + 10^(wing.length+1) * (10^center.length * t) := by
  simp [frame, digitValue, Nat.ofDigits_append, List.reverse_append, Nat.ofDigits_cons, pow_add]
  ring

theorem tune_baseline (wing center : List ℕ) (x : ℕ) (hx : x ≤ frame (wing ++ [0]) center) :
    ∃ t < 10, 10^wing.length ≤ (frame (wing ++ [t]) center - x) % 10^(wing.length+1) ∧
      (frame (wing ++ [t]) center - x) % 10^(wing.length+1) < 2*10^wing.length := by
  let R := 10^wing.length
  let y := frame (wing ++ [0]) center - x
  let t := (11 - y/R % 10) % 10
  have hR : 0 < R := by dsimp [R]; positivity
  have ht : (y/R+t)%10 = 1 := by dsimp [t]; omega
  have hv : frame (wing ++ [t]) center - x = y + R*t + 10^(wing.length+1)*(10^center.length*t) := by
    rw [tune_change]
    dsimp [y, R]
    omega
  refine ⟨t, Nat.mod_lt _ (by decide), ?_⟩
  rw [hv, Nat.add_mul_mod_self_left, pow_succ, Nat.mod_mul,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hR, ht, mul_one]
  have hm := Nat.mod_lt y hR
  dsimp [R] at *
  omega

theorem digitAt_getElem {y i : ℕ} (hi : i < (Nat.digits 10 y).length) :
    digitAt y i = (Nat.digits 10 y)[i] := by
  rw [digitAt, ← Nat.getD_digits _ _ (by decide)]
  exact List.getD_eq_getElem _ 0 hi

theorem frame_low_digit {wing center : List ℕ} (valid : ValidFrame wing center)
    {i : ℕ} (hi : i < wing.length) : digitAt (frame wing center) i = wing[i] := by
  obtain ⟨_, hd⟩ := valid_frame_info valid
  rw [digitAt, ← Nat.getD_digits _ _ (by decide), hd, List.append_assoc, List.getD_append _ _ _ _ hi]
  exact List.getD_eq_getElem _ 0 hi

theorem pal_reflected_digit {n i : ℕ} (pal : OMA.S_oeis_a357045.Pal n)
    (hi : i < (Nat.digits 10 n).length) :
    digitAt n ((Nat.digits 10 n).length - 1 - i) = digitAt n i := by
  have hrev := List.getElem_reverse (l := Nat.digits 10 n) (i := i) (by simpa using hi)
  have hc := congrArg (fun L : List ℕ => L.getD i 0) pal
  simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (show i < (Nat.digits 10 n).reverse.length by simpa using hi)] at hc
  rw [digitAt_getElem hi, digitAt_getElem (by omega)]
  exact (hc.trans hrev).symm

def wingOf (y b ε : ℕ) : List ℕ :=
  List.ofFn fun i : Fin b => digitAt y (2*b + ε - 1 - i.val)

def middleOf (y b ε : ℕ) : List ℕ := ((Nat.digits 10 y).drop b).take ε

theorem wingOf_reverse {y b ε : ℕ} (len : (Nat.digits 10 y).length = 2*b+ε) :
    (wingOf y b ε).reverse = (Nat.digits 10 y).drop (b+ε) := by
  apply List.ext_getElem
  · simp [wingOf, len]; omega
  · intro i hrev hdrop
    have hi : i < b := by simpa [wingOf] using hrev
    have ix : 2*b+ε-1-(b-1-i) = b+ε+i := by omega
    rw [List.getElem_reverse, List.getElem_drop]
    simp [wingOf, ix, digitAt_getElem (show b+ε+i < (Nat.digits 10 y).length by omega)]

theorem mirror_valid {y b ε : ℕ} (hb : 0 < b) (he : ε ≤ 1)
    (len : (Nat.digits 10 y).length = 2*b+ε) :
    ValidFrame (wingOf y b ε) (middleOf y b ε) := by
  have hwing : (wingOf y b ε).length = b := by simp [wingOf]
  have hmid : (middleOf y b ε).length = ε := by simp [middleOf, len]; omega
  have ynz : y ≠ 0 := by intro e; simp [e] at len; omega
  constructor
  · have nz : (wingOf y b ε)[0]'(by omega) ≠ 0 := by
      have hlast := Nat.getLast_digit_ne_zero 10 ynz
      rw [List.getLast_eq_getElem] at hlast
      simpa [wingOf, ← len, digitAt_getElem (by omega : (Nat.digits 10 y).length-1 < (Nat.digits 10 y).length)] using hlast
    cases hw : wingOf y b ε with
    | nil => rw [hw] at hwing; simp at hwing; omega
    | cons d ds => exact ⟨d, ds, rfl, by simpa [hw] using nz⟩
  constructor
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact digitAt_lt _ _
  constructor
  · intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  · rcases (show ε = 0 ∨ ε = 1 by omega) with h | h
    · simp [List.eq_nil_of_length_eq_zero (hmid.trans h)]
    · obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp (hmid.trans h)
      simp [hd]

theorem mirror_same_prefix {y b ε : ℕ} (hb : 0 < b) (he : ε ≤ 1)
    (len : (Nat.digits 10 y).length = 2*b+ε) :
    frame (wingOf y b ε) (middleOf y b ε) / 10^b = y / 10^b := by
  have digits := (valid_frame_info (mirror_valid hb he len)).2
  have hl : (wingOf y b ε).length = b := by simp [wingOf]
  rw [Nat.self_div_pow_eq_ofDigits_drop b _ (by decide), digits,
    Nat.self_div_pow_eq_ofDigits_drop b y (by decide)]
  apply congrArg (Nat.ofDigits 10)
  have hdrop := List.drop_left (l₁ := wingOf y b ε) (l₂ := middleOf y b ε ++ (wingOf y b ε).reverse)
  rw [hl] at hdrop
  rw [List.append_assoc, hdrop, wingOf_reverse len, middleOf]
  rw [← List.drop_drop (j := b) (i := ε), List.take_append_drop]

theorem mirror_low_control {y b ε : ℕ} (he : ε ≤ 1)
    (len : (Nat.digits 10 y).length = 2*(b+1)+ε) :
    digitAt (frame (wingOf y (b+1) ε) (middleOf y (b+1) ε)) b = digitAt y (b+1+ε) := by
  have hb : 0 < b+1 := by omega
  have hi : b < (wingOf y (b+1) ε).length := by simp [wingOf]
  rw [frame_low_digit (mirror_valid hb he len) hi]
  simp only [wingOf, List.getElem_ofFn, show 2*(b+1)+ε-1-b = b+1+ε by omega]

theorem residue_band (n b : ℕ) : digitAt n b * 10^b ≤ n % 10^(b+1) ∧
    n % 10^(b+1) < (digitAt n b + 1) * 10^b := by
  rw [pow_succ, Nat.mod_mul]
  have h := Nat.mod_lt n (show 0 < 10^b by positivity)
  dsimp [digitAt]
  rw [Nat.add_mul, one_mul, Nat.mul_comm (n / 10^b % 10) (10^b)]
  omega

end RowDigitCount

end

section

namespace RowDigitCount

def fullChanges {lo hi : ℕ} (j tail padding : ℕ) (a : RowIndex lo hi) (t : Fin (10^j)) : List ℕ :=
  increments j tail a t ++ List.replicate padding 0

def maxChanges (lo hi j tail padding : ℕ) : List ℕ :=
  List.replicate tail 0 ++ List.replicate lo 4 ++ List.replicate j 9 ++ [0] ++
    List.replicate hi 4 ++ List.replicate padding 0

def Room (base cap : List ℕ) := List.Forall₂ (fun b c : ℕ => b+c < 10) base cap

private theorem rel_append {R : ℕ → ℕ → Prop} {a b c d : List ℕ}
    (h : List.Forall₂ R a b) (k : List.Forall₂ R c d) : List.Forall₂ R (a++c) (b++d) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

private theorem rel_replicate (L : List ℕ) (cap : ℕ) (h : ∀ d ∈ L, d ≤ cap) :
    List.Forall₂ (· ≤ ·) L (List.replicate L.length cap) := by
  induction L with
  | nil => exact .nil
  | cons d ds ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons (h d (by simp)) (ih (fun n hn => h n (by simp [hn])))

theorem changes_bounded {lo hi : ℕ} (j tail padding : ℕ) (a : RowIndex lo hi) (t : Fin (10^j)) :
    List.Forall₂ (· ≤ ·) (fullChanges j tail padding a t) (maxChanges lo hi j tail padding) := by
  have bound (w : ℕ) (d : Word w) :
      List.Forall₂ (· ≤ ·) (List.ofFn fun i => (d i).val) (List.replicate w 4) := by
    simpa only [List.length_ofFn] using rel_replicate (List.ofFn fun i => (d i).val) 4
      (by rintro n hn; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn; exact Nat.le_of_lt_succ (d i).isLt)
  have mid : List.Forall₂ (· ≤ ·) (Nat.digitsAppend 10 j t.val) (List.replicate j 9) := by
    simpa only [Nat.length_digitsAppend (by decide) j t.isLt] using
      rel_replicate (Nat.digitsAppend 10 j t.val) 9 (fun n hn => Nat.le_of_lt_succ
        (Nat.lt_of_mem_digitsAppend (by decide) j n hn))
  unfold fullChanges increments maxChanges
  exact rel_append (rel_append (rel_append (rel_append (rel_append (List.forall₂_refl _) (bound _ a.1))
    mid) (List.forall₂_refl _)) (bound _ a.2)) (List.forall₂_refl _)

theorem room_of_le {base cap change : List ℕ} (room : Room base cap)
    (h : List.Forall₂ (· ≤ ·) change cap) : Room base change := by
  induction room generalizing change with
  | nil => cases h; exact .nil
  | cons hroom _ ih =>
    cases h with
    | cons hle htail => exact .cons (by omega) (ih htail)

theorem realize_wing {base center change : List ℕ} (valid : ValidFrame base center)
    (room : Room base change) : ValidFrame ((base.zip change).map plusDigit) center := by
  have allDigits : ∀ d ∈ (base.zip change).map plusDigit, d < 10 := by
    clear valid
    induction room with
    | nil => simp
    | cons hn _ ih => simpa [List.zip_cons_cons, plusDigit] using And.intro hn ih
  obtain ⟨⟨d,ds,rfl,hd⟩, _, hcenter, hpal⟩ := valid
  cases room with
  | cons hr ht =>
    exact ⟨⟨_,_,rfl, by dsimp [plusDigit]; omega⟩, allDigits, hcenter, hpal⟩

theorem changes_value {lo hi : ℕ} (j tail padding : ℕ) (a : RowIndex lo hi) (t : Fin (10^j)) :
    digitValue (fullChanges j tail padding a t) = weight j tail a t := by
  simp [digitValue, fullChanges, Nat.ofDigits_append_replicate_zero, increments_value]

theorem changes_prefix {lo hi : ℕ} (j tail padding : ℕ) (a : RowIndex lo hi) (t : Fin (10^j)) :
    (0 :: fullChanges j tail padding a t).take (tail+1) = List.replicate (tail+1) 0 := by
  simp only [List.take_succ_cons, List.replicate_succ, List.cons.injEq, true_and]
  unfold fullChanges increments
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by simp : tail ≤ (List.replicate tail 0).length)]
  simp

open OMA.S_oeis_a357045 OMA.S_oeis_a357045.PrivateResearch

/-- A fixed pair of baseline frames with one cap word realizes *every* independent row. -/
theorem realized_output {lo hi j tail padding budget z₀ i x : ℕ}
    (P Q pc qc : List ℕ) (pbase : ValidFrame P pc) (qbase : ValidFrame Q qc)
    (pRoom : Room P (0 :: maxChanges lo hi j tail padding))
    (qRoom : Room Q (maxChanges lo hi j tail padding ++ [0]))
    (mid : pc.length = qc.length + 1) (hx : a (i+1) = x) (hxp : x ≤ frame P pc)
    (hk : tail+1 ≤ P.length)
    (fits : (frame P pc / 10^(2*P.length+pc.length-(tail+1)) + 1) *
      10^(2*P.length+pc.length-(tail+1)) ≤ x + next (terms i))
    (same : (frame P pc-x) / 10^P.length = frame Q qc / 10^P.length)
    (gap : (frame P pc-x) % 10^P.length + budget < frame Q qc % 10^P.length)
    (top : frame Q qc % 10^P.length + budget < 10^P.length)
    (budgetWide : 10 * 10^(tail+lo+j+1+hi) ≤ budget)
    (baseline : frame Q qc - (frame P pc-x) = z₀)
    (rowId : RowIndex lo hi) (t : Fin (10^j)) :
    Appears (output j tail z₀ rowId t) ∨ Pal (output j tail z₀ rowId t) := by
  let D := fullChanges j tail padding rowId t
  have bound := changes_bounded j tail padding rowId t
  have pr : Room P (0::D) := room_of_le pRoom (.cons (le_refl 0) bound)
  have qr : Room Q (D++[0]) := room_of_le qRoom (rel_append bound (List.forall₂_refl _))
  let p := P.zip (0::D)
  let q := Q.zip (D++[0])
  have pf : p.map Prod.fst = P := List.map_fst_zip pr.length_eq.le
  have qf : q.map Prod.fst = Q := List.map_fst_zip qr.length_eq.le
  have ps : p.map Prod.snd = 0::D := List.map_snd_zip pr.length_eq.ge
  have qs : q.map Prod.snd = D++[0] := List.map_snd_zip qr.length_eq.ge
  have pw : p.length = P.length := by simpa using congrArg List.length pf
  have v : digitValue D = weight j tail rowId t := changes_value _ _ _ _ _
  have hv := weight_lt j tail rowId t
  change Appears (z₀ - 9 * weight j tail rowId t) ∨ Pal (z₀ - 9 * weight j tail rowId t)
  rw [←v]
  apply actual_frame_from_baseline (i := i) (x := x) (k := tail+1) (budget := budget) p q pc qc D ps qs mid
    (by simpa [pf] using hxp) hx (realize_wing pbase pr) (by simpa [pf] using pbase) (realize_wing qbase qr)
  · simpa [pw] using hk
  · rw [ps]
    exact changes_prefix _ _ _ _ _
  · simpa [pw, pf] using fits
  · simpa [pw, pf, qf] using same
  · simpa [pw, pf, qf] using gap
  · simpa [pw, pf, qf] using top
  · omega
  · simpa [pf, qf] using baseline

end RowDigitCount

end

section

namespace RowDigitCount

theorem zero_digits_iff (n r j : ℕ) :
    n / 10^r % 10^j = 0 ↔ ∀ i < j, digitAt n (r+i) = 0 := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [pow_succ, Nat.mod_mul, Nat.div_div_eq_div_mul, ←pow_add, ←digitAt]
    have hp : 0 < 10^j := by positivity
    constructor
    · intro h i hi
      have hzero : n / 10^r % 10^j = 0 := by omega
      have hlast : digitAt n (r+j) = 0 := by
        by_contra hn
        have := Nat.mul_pos hp (Nat.pos_of_ne_zero hn)
        omega
      rcases (show i < j ∨ i=j by omega) with hlt | rfl
      · exact ih.mp hzero i hlt
      · exact hlast
    · intro h
      rw [ih.mpr (fun i hi => h i (by omega)), h j (by omega)]
      simp

theorem guarded_input {p r j : ℕ} (hguard : digitAt p r = 1)
    (hzero : ∀ t < j, digitAt p (r+1+t) = 0) : p / 10^r % 10^(j+1) = 1 := by
  have hz := (zero_digits_iff _ _ _).mpr hzero
  rw [pow_succ', Nat.mod_mul, Nat.div_div_eq_div_mul, ←pow_succ, hz]
  simpa [digitAt] using hguard

theorem room_getD {L D : List ℕ} (hl : L.length = D.length)
    (hs : ∀ i < L.length, L.getD i 0 + D.getD i 0 < 10) : Room L D := by
  apply List.forall₂_iff_get.mpr
  refine ⟨hl, ?_⟩
  intro i h₁ h₂
  have h := hs i h₁
  simpa only [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, List.get_eq_getElem] using h

def auxiliary (lo hi j tail n : ℕ) : Prop :=
  (tail ≤ n ∧ n < tail+lo) ∨ (tail+lo+j+1 ≤ n ∧ n < tail+lo+j+1+hi)

def central (lo j tail n : ℕ) : Prop := tail+lo ≤ n ∧ n < tail+lo+j

instance (lo hi j tail n : ℕ) : Decidable (auxiliary lo hi j tail n) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
instance (lo j tail n : ℕ) : Decidable (central lo j tail n) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem getD_append_if (L D : List ℕ) (i : ℕ) :
    (L++D).getD i 0 = if i < L.length then L.getD i 0 else D.getD (i-L.length) 0 := by
  split
  · exact List.getD_append _ _ _ _ ‹_›
  · exact List.getD_append_right _ _ _ _ (by omega)

private theorem getD_rep (n d i : ℕ) :
    (List.replicate n d).getD i 0 = if i<n then d else 0 := by
  by_cases h : i<n
  · simp [h]
  · simp [h, List.getD_eq_getElem?_getD]

theorem maxChanges_get (lo hi j tail padding n : ℕ) :
    (maxChanges lo hi j tail padding).getD n 0 =
      if auxiliary lo hi j tail n then 4 else if central lo j tail n then 9 else 0 := by
  unfold maxChanges
  simp only [getD_append_if, List.length_replicate, List.length_append, List.length_singleton, getD_rep]
  have hg : ∀ v, ([0] : List ℕ).getD v 0 = 0 := by intro v; cases v <;> rfl
  simp only [hg]
  by_cases ha : auxiliary lo hi j tail n <;> by_cases hc : central lo j tail n <;>
    simp only [ha, hc, if_true, if_false] <;> unfold auxiliary at ha <;> unfold central at hc <;>
    split_ifs <;> omega

def programDigit (lead : List ℕ) (x ell lo hi j tail n : ℕ) : ℕ :=
  if n < lead.length then lead.getD n 0 else
    if n = tail+lo+j+1 then 1 else
      if auxiliary lo hi j tail (n-1) then
        selectedDigit ⟨digitAt x (ell-n), digitAt_lt _ _⟩ 0
      else 0

def template (lead : List ℕ) (x ell lo hi j tail m : ℕ) : List ℕ :=
  List.ofFn fun n : Fin m => programDigit lead x ell lo hi j tail n.val

theorem template_get (lead : List ℕ) (x ell lo hi j tail m n : ℕ) (hn : n < m) :
    (template lead x ell lo hi j tail m).getD n 0 = programDigit lead x ell lo hi j tail n := by
  rw [List.getD_eq_getElem _ _ (show n < (template lead x ell lo hi j tail m).length by simpa [template] using hn)]
  simp only [template, List.getElem_ofFn]

theorem template_prefix {lead : List ℕ} {x ell lo hi j tail m t : ℕ} (hlen : lead.length ≤ m) :
    ((template lead x ell lo hi j tail m ++ [t]).take lead.length) = lead := by
  apply List.ext_getElem
  · simp [template]; omega
  · intro i hu hv
    have ht : i < (template lead x ell lo hi j tail m).length := by simp [template]; omega
    rw [List.getElem_take, List.getElem_append_left ht]
    simp only [template, List.getElem_ofFn, programDigit, if_pos hv, List.getD_eq_getElem _ _ hv]

theorem template_valid {lead : List ℕ} {x ell lo hi j tail m t : ℕ} (tlim : t<10)
    (hn : 0 < m) (nonempty : 0 < lead.length) (head : lead.getD 0 0 ≠ 0)
    (digits : ∀ n ∈ lead, n < 10) {center : List ℕ} (cd : ∀ d ∈ center, d<10)
    (cp : center.reverse = center) :
    ValidFrame (template lead x ell lo hi j tail m ++ [t]) center := by
  let W := template lead x ell lo hi j tail m
  have hlen : W.length = m := by simp [W, template]
  have fzero : W.getD 0 0 ≠ 0 := by
    rw [show W.getD 0 0 = _ from template_get lead x ell lo hi j tail m 0 hn]
    simpa [programDigit, nonempty] using head
  constructor
  · cases hw : W with
    | nil => rw [hw] at hlen; simp at hlen; omega
    | cons d ds => exact ⟨d, ds ++ [t], by change W ++ [t] = _; rw [hw]; rfl, by simpa [hw] using fzero⟩
  refine ⟨?_, cd, cp⟩
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    unfold programDigit
    split
    · rename_i hh
      rw [List.getD_eq_getElem _ _ hh]
      exact digits _ (List.getElem_mem _)
    · split
      · decide
      · split
        · exact selectedDigit_lt _ _
        · decide
  · have he := List.mem_singleton.mp h
    omega

end RowDigitCount

end

section

namespace RowDigitCount

theorem all_digit_lt {L : List ℕ} (hc : ∀ n ∈ L, n < 10) (i : ℕ) : L.getD i 0 < 10 := by
  by_cases h : i < L.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hc _ (List.getElem_mem _)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem maxChanges_length (lo hi j tail padding : ℕ) :
    (maxChanges lo hi j tail padding).length = tail+lo+j+1+hi+padding := by
  simp [maxChanges]; omega

theorem wingOf_get {y b ε n : ℕ} (hn : n < b) :
    (wingOf y b ε).getD n 0 = digitAt y (2*b+ε-1-n) := by
  rw [List.getD_eq_getElem _ _ (by simpa [wingOf] using hn : n < (wingOf y b ε).length)]
  simp only [wingOf, List.getElem_ofFn]

private theorem getD_end_zero (L : List ℕ) (n : ℕ) : (L++[0]).getD n 0 = L.getD n 0 := by
  by_cases hn : n < L.length
  · exact List.getD_append _ _ _ _ hn
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hn)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hn)]

theorem prepare_rooms {lead : List ℕ} {x ell lo hi j tail padding m t ε : ℕ} {pc : List ℕ}
    (hj : 0 < j) (hpad : 0 < padding) (he : ε ≤ 1)
    (hlen : lead.length = tail+1) (hbase : m = tail+lo+j+1+hi+padding)
    (hell : ell = 2*(m+1)+ε) (hpc : pc.length = ε+1)
    (P : List ℕ) (hP : P = template lead x ell lo hi j tail m ++ [t])
    (pv : ValidFrame P pc) (hxp : x ≤ frame P pc)
    (y : ℕ) (hy : y = frame P pc-x) (hYlen : (Nat.digits 10 y).length = ell)
    (xz : x / 10^(ell-(tail+lo+j+1)) % 10^(j+1) = 0) :
    Room P (0 :: maxChanges lo hi j tail padding) ∧
    Room (wingOf y (m+1) ε) (maxChanges lo hi j tail padding ++ [0]) := by
  let g := tail+lo+j
  let r := ell-(g+1)
  have pl : P.length = m+1 := by simp [hP, template]
  have ml : (maxChanges lo hi j tail padding).length = m := (maxChanges_length ..).trans hbase.symm
  have posg : g+1 < m := by dsimp [g]; omega
  have large : g+1 < ell := by omega
  have pd : (Nat.digits 10 (frame P pc)).length = ell+1 := by
    rw [(valid_frame_info pv).2]
    simp [pl,hpc,hell]
    omega
  have lookup (n : ℕ) (hn : n < m) : P.getD n 0 = programDigit lead x ell lo hi j tail n := by
    rw [hP, List.getD_append _ _ _ _ (show n < (template lead x ell lo hi j tail m).length by simpa [template] using hn)]
    exact template_get _ _ _ _ _ _ _ _ _ hn
  have highP (n : ℕ) (hn : n < m) : digitAt (frame P pc) (ell-n) = programDigit lead x ell lo hi j tail n := by
    have hd := pal_reflected_digit (valid_frame_info pv).1 (i := n) (by omega)
    rw [pd] at hd
    simp only [Nat.add_sub_cancel] at hd
    rw [hd, frame_low_digit pv (show n < P.length by omega), ←List.getD_eq_getElem _ 0 (show n < P.length by omega)]
    exact lookup n hn
  have aux_look {n : ℕ} (hn : auxiliary lo hi j tail n) :
      n+1 < m ∧ programDigit lead x ell lo hi j tail (n+1) =
        selectedDigit ⟨digitAt x (ell-(n+1)), digitAt_lt _ _⟩ 0 := by
    have hn' := hn
    unfold auxiliary at hn'
    refine ⟨by omega, ?_⟩
    simp only [programDigit, if_neg (show ¬n+1 < lead.length by omega),
      if_neg (show n+1 ≠ tail+lo+j+1 by omega), Nat.add_sub_cancel, if_pos hn]
  have guard : digitAt (frame P pc) r = 1 := by
    rw [show r = ell-(g+1) from rfl, highP _ posg]
    unfold programDigit
    rw [if_neg (show ¬g+1 < lead.length by dsimp [g]; omega)]
    simp [g]
  have midd : ∀ k < j, digitAt (frame P pc) (r+1+k) = 0 := by
    intro k hk
    let n := g-1-k
    have hz : central lo j tail n := by unfold central; dsimp [n,g]; omega
    have haux : ¬auxiliary lo hi j tail n := by unfold central at hz; unfold auxiliary; omega
    have hh : n+1 < m := by dsimp [n,g]; omega
    have heq : r+1+k = ell-(n+1) := by dsimp [r,n,g]; omega
    rw [heq, highP _ hh]
    unfold central at hz
    simp only [programDigit, if_neg (show ¬n+1 < lead.length by omega),
      if_neg (show n+1 ≠ tail+lo+j+1 by omega), Nat.add_sub_cancel, if_neg haux]
  have yblock : y / 10^(r+1) % 10^j = 0 := by
    rw [hy]
    exact guard_block hxp (guarded_input guard midd) xz
  have highQ (n : ℕ) (hn : n < m+1) : (wingOf y (m+1) ε).getD n 0 = digitAt y (ell-1-n) := by
    rw [wingOf_get hn, hell]
  constructor
  · apply room_getD (by simp [pl,ml])
    intro n hn
    have hd := all_digit_lt pv.2.1 n
    cases n with
    | zero => simpa
    | succ n =>
      change P.getD (n+1) 0 + (maxChanges lo hi j tail padding).getD n 0 < 10
      rw [maxChanges_get]
      by_cases ha : auxiliary lo hi j tail n
      · obtain ⟨hsmall, heq⟩ := aux_look ha
        rw [if_pos ha, lookup _ hsmall, heq]
        have hh := selectedDigit_lt (⟨digitAt x (ell-(n+1)), digitAt_lt _ _⟩ : Fin 10) (4 : Fin 5)
        rw [selectedDigit_dist _ (4 : Fin 5)] at hh
        norm_num at hh
        exact hh
      · rw [if_neg ha]
        by_cases hc : central lo j tail n
        · have hcen := hc
          unfold central at hcen
          rw [if_pos hc, lookup _ (by omega)]
          simp only [programDigit, if_neg (show ¬n+1 < lead.length by omega),
            if_neg (show n+1 ≠ tail+lo+j+1 by omega), Nat.add_sub_cancel, if_neg ha]
          decide
        · simpa [hc] using hd
  · apply room_getD (by simp [wingOf, ml])
    intro n hn
    have hs : n < m+1 := by simpa [wingOf] using hn
    rw [getD_end_zero, maxChanges_get, highQ _ hs]
    by_cases ha : auxiliary lo hi j tail n
    · obtain ⟨hsmall, heq⟩ := aux_look ha
      have hp := (highP _ hsmall).trans heq
      have hm := five_digit_headroom hxp hp
      rw [if_pos ha, hy]
      rwa [show ell-1-n = ell-(n+1) by omega]
    · rw [if_neg ha]
      by_cases hc : central lo j tail n
      · unfold central at hc
        have off : g-1-n < j := by dsimp [g]; omega
        have heq : ell-1-n = r+1+(g-1-n) := by dsimp [r,g]; omega
        have hz := (zero_digits_iff y (r+1) j).mp yblock _ off
        rw [if_pos (show central lo j tail n from hc), heq, hz]
        decide
      · simpa [hc] using digitAt_lt y (ell-1-n)

end RowDigitCount

end

section

namespace RowDigitCount

open OMA.S_oeis_a357045 OMA.S_oeis_a357045.PrivateResearch

private theorem controlled_center {W : List ℕ} {ε c : ℕ}
    (pv : ValidFrame W (List.replicate (ε+1) c)) :
    digitAt (frame W (List.replicate (ε+1) c)) (W.length+ε) = c := by
  rw [digitAt, ← Nat.getD_digits _ _ (by decide), (valid_frame_info pv).2, List.append_assoc,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp)]
  simp

private theorem length_of_y_band {y ell : ℕ} (hel : 0 < ell)
    (lower : 3*10^(ell-1) ≤ y) (upper : y < 4*10^(ell-1)) : (Nat.digits 10 y).length = ell := by
  have pow : 10^ell = 10^(ell-1)*10 := by nth_rw 1 [show ell = ell-1+1 by omega]; rw [pow_succ]
  have hlow := (Nat.lt_digits_length_iff (b := 10) (by decide) y).mpr
    (show 10^(ell-1) ≤ y by omega)
  have hhigh := (Nat.digits_length_le_iff (b := 10) (by decide) y).mpr (show y < 10^ell by omega)
  omega

/-- A uniformly realized family, on an explicit large seed and one aligned six-digit prefix.
    All baseline and per-digit choices have been discharged. -/
theorem realized_template_rows {x i j lo hi m ε ell h : ℕ} (hj : 0 < j) (hε : ε ≤ 1)
    (shape : m = 5+lo+j+1+hi+3) (ellEq : ell = 2*(m+1)+ε) (endpoint : a (i+1) = x)
    (xz : x / 10^(ell-(5+lo+j+1)) % 10^(j+1) = 0)
    (hd₁ : 10^5 ≤ h) (hd₂ : h < 10^6)
    (lower : x+3*10^(ell-1) ≤ h * 10^(ell+1-6))
    (upper : (h+1) * 10^(ell+1-6) ≤ x+4*10^(ell-1))
    (saturated : (h+1)*10^(ell+1-6) ≤ x + next (terms i)) :
    ∃ z₀, Fits lo hi j 5 z₀ ∧ ∀ (v : RowIndex lo hi) (t : Fin (10^j)),
      0 < output j 5 z₀ v t ∧ output j 5 z₀ v t ≤ 10^(m+1) ∧
      (Appears (output j 5 z₀ v t) ∨ Pal (output j 5 z₀ v t)) := by
  let lead := (Nat.digits 10 h).reverse
  have hlength : (Nat.digits 10 h).length = 6 := by
    have hl := (Nat.lt_digits_length_iff (b := 10) (by decide) h).mpr hd₁
    have hh := (Nat.digits_length_le_iff (b := 10) (by decide) h).mpr hd₂
    omega
  have lh : lead.length = 6 := by simpa [lead] using hlength
  have lv : digitValue lead.reverse = h := by simp [lead, digitValue, Nat.ofDigits_digits]
  have digits : ∀ d ∈ lead, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
  have head : lead.getD 0 0 ≠ 0 := by
    have nz : h ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 10^5) hd₁)
    have hn := Nat.getLast_digit_ne_zero 10 nz
    rw [List.getLast_eq_getElem] at hn
    rw [List.getD_eq_getElem _ _ (show 0 < lead.length by omega)]
    dsimp only [lead]
    rw [List.getElem_reverse]
    exact hn
  let c := (digitAt x (m+1+ε)+5)%10
  let pc := List.replicate (ε+1) c
  let W := template lead x ell lo hi j 5 m
  let PW (d : ℕ) := W ++ [d]
  have pLen (d : ℕ) : (PW d).length = m+1 := by simp [PW, W, template]
  have cLen : pc.length = ε+1 := by simp [pc]
  have vp (d : ℕ) (hd : d < 10) : ValidFrame (PW d) pc := by
    apply template_valid hd (by omega) (by omega) head digits
    · intro v hv
      have eq := List.mem_replicate.mp hv
      rw [eq.2]
      exact Nat.mod_lt _ (by decide)
    · simp [pc]
  have coarse (d : ℕ) (hd : d < 10) : frame (PW d) pc / 10^(ell+1-6) = h := by
    have eq := leading_block (vp d hd) 6 (by rw [pLen]; omega)
    have topWord : (PW d).take 6 = lead := by
      rw [←lh]
      exact template_prefix (by omega)
    rw [topWord, lv, pLen, cLen] at eq
    rw [show ell+1-6 = 2*(m+1)+(ε+1)-6 by omega]
    exact eq
  have range (d : ℕ) (hd : d < 10) :
      h*10^(ell+1-6) ≤ frame (PW d) pc ∧ frame (PW d) pc < (h+1)*10^(ell+1-6) := by
    have lc := Nat.div_mul_le_self (frame (PW d) pc) (10^(ell+1-6))
    have uc := Nat.lt_mul_div_succ (frame (PW d) pc) (show 0 < 10^(ell+1-6) by positivity)
    rw [coarse d hd] at lc uc
    exact ⟨lc, by simpa only [mul_comm] using uc⟩
  have hx0 : x ≤ frame (W ++ [0]) pc := by
    have h0 := (range 0 (by decide)).1
    change x ≤ frame (PW 0) pc
    omega
  obtain ⟨d, hd, ylo', yhi'⟩ := tune_baseline W pc x hx0
  let P := PW d
  let y := frame P pc - x
  have plen : P.length = m+1 := pLen d
  have wlen : W.length = m := by simp [W, template]
  change 10^W.length ≤ y % 10^(W.length+1) at ylo'
  change y % 10^(W.length+1) < 2*10^W.length at yhi'
  rw [wlen] at ylo' yhi'
  have hxr := range d hd
  change h * 10^(ell+1-6) ≤ frame P pc ∧ frame P pc < (h+1) * 10^(ell+1-6) at hxr
  have hxp : x ≤ frame P pc := by omega
  have ylen : (Nat.digits 10 y).length = ell := by
    apply length_of_y_band (by omega)
    · dsimp only [y]; omega
    · dsimp only [y]; omega
  let Q := wingOf y (m+1) ε
  let qc := middleOf y (m+1) ε
  have ylen' : (Nat.digits 10 y).length = 2*(m+1)+ε := ylen.trans ellEq
  have qv : ValidFrame Q qc := mirror_valid (by omega) hε ylen'
  have qclen : qc.length = ε := by simp [qc, middleOf, ylen']; omega
  have pmid : pc.length = qc.length+1 := by omega
  have same : y / 10^(m+1) = frame Q qc / 10^(m+1) := (mirror_same_prefix (by omega) hε ylen').symm
  have pcDigit : digitAt (frame P pc) (m+1+ε) = c := by
    have eq := controlled_center (vp d hd)
    change digitAt (frame P pc) (P.length+ε) = c at eq
    rwa [plen] at eq
  have ctrl := center_digit hxp pcDigit
  change digitAt y (m+1+ε) = 4 ∨ digitAt y (m+1+ε) = 5 at ctrl
  have dq : digitAt (frame Q qc) m = digitAt y (m+1+ε) := mirror_low_control hε ylen'
  have br := residue_band (frame Q qc) m
  have qb : 4*10^m ≤ frame Q qc % 10^(m+1) ∧ frame Q qc % 10^(m+1) < 6*10^m := by
    rcases ctrl with hv | hv <;> rw [dq,hv] at br <;> omega
  have hr := prepare_rooms hj (show 0 < 3 by decide) hε lh shape ellEq cLen P rfl (vp d hd)
    hxp y rfl ylen xz
  let z₀ := frame Q qc-y
  have qr := Nat.mod_add_div (frame Q qc) (10^(m+1))
  have yr := Nat.mod_add_div y (10^(m+1))
  rw [same] at yr
  have zlim : 2 * 10^m < z₀ ∧ z₀ ≤ 5*10^m := by dsimp [z₀]; omega
  have weightBudget : 10*10^(5+lo+j+1+hi) ≤ 10^m := by
    have hpow : 10^(5+lo+j+1+hi+1) ≤ (10:ℕ)^m := Nat.pow_le_pow_right (by decide) (by omega)
    rwa [pow_succ',] at hpow
  have cap : Fits lo hi j 5 z₀ := fits_of_scale (by omega)
  have hB : 10^(m+1) = 10^m*10 := pow_succ _ _
  refine ⟨z₀, cap, ?_⟩
  intro v t
  have hv := weight_lt j 5 v t
  refine ⟨by dsimp [output]; omega, by dsimp [output]; omega, ?_⟩
  apply realized_output (padding := 3) (budget := 10^m) P Q pc qc (vp d hd) qv hr.1 hr.2 pmid endpoint hxp
  · rw [plen]; omega
  · have divp := coarse d hd
    change frame P pc / 10^(ell+1-6) = h at divp
    rw [plen, cLen, show 2*(m+1)+(ε+1)-(5+1) = ell+1-6 by omega, divp]
    exact saturated
  · simpa only [plen] using same
  · change y%10^P.length+10^m < frame Q qc%10^P.length
    rw [plen]; omega
  · rw [plen]; omega
  · exact weightBudget
  · rfl

end RowDigitCount

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

private theorem endpoint_mem (i : ℕ) : a (i+1) ∈ terms i := by
  cases i with
  | zero => exact List.mem_singleton.mpr seed_and_first_nonpal.1
  | succ i => rw [index_of_next]; simp [terms]

private theorem endpoint_injective : Function.Injective (fun i : ℕ ↦ a (i+1)) := by
  rintro (_ | i) (_ | j) he
  · rfl
  · change a 1 = a (j+2) at he
    rw [seed_and_first_nonpal.1, index_of_next] at he
    exact ((next_spec (terms j) (endpoint_pos j)).1 (he ▸ (rfl : Pal 1))).elim
  · change a (i+2) = a 1 at he
    rw [seed_and_first_nonpal.1, index_of_next] at he
    exact ((next_spec (terms i) (endpoint_pos i)).1 (he ▸ (rfl : Pal 1))).elim
  · change a (i+2) = a (j+2) at he
    rw [index_of_next, index_of_next] at he
    exact congrArg Nat.succ (injective_steps he)

/-- All legal values bounded by the chosen successor are in the history immediately after it. -/
theorem saturated_row {i u : ℕ} (hp : ¬ Pal u) (hedge : Pal (a (i+1)+u))
    (hle : u ≤ a (i+2)) : u ∈ terms (i+1) := by
  by_cases h : u ∈ terms i
  · exact grow_history (Nat.le_succ _) h
  rw [index_of_endpoint] at hedge
  have hb := next_le hp h hedge
  rw [index_of_next] at hle
  have he : u = next (terms i) := le_antisymm hle hb
  simp [terms,he]

/-- The part of a real chronological prefix at or above a numeric threshold. -/
noncomputable def band (n L : ℕ) : Finset ℕ := ((terms n).toFinset).filter (L ≤ ·)

private theorem mem_band {n L x : ℕ} : x ∈ band n L ↔ x ∈ terms n ∧ L ≤ x := by
  simp [band]

/-- The last row in the prefix is saturated throughout the exit threshold. -/
theorem first_exit_row {n X D u : ℕ} (exit : X < a (n+2)) (hD : D ≤ u)
    (hu : u ≤ X) (hlegal : ¬ Pal u) (hedge : Pal (a (n+1)+u)) :
    u ∈ band n D := by
  refine mem_band.mpr ⟨?_,hD⟩
  by_contra h
  rw [index_of_endpoint] at hedge
  have less := next_le hlegal h hedge
  rw [index_of_next] at exit
  omega

/-- Each member of a high band has a distinct actual chronological predecessor. The lower
part of each predecessor's legal row lies inside the indicated wider band of the same prefix. -/
theorem predecessor_rows (n : ℕ) {D L : ℕ} (hL : 2 ≤ L) :
    ∃ A : Finset ℕ, A.card = (band n L).card ∧
      (∀ z ∈ A, z ∈ terms n) ∧
      ∀ z ∈ A, ∀ u : ℕ, D ≤ u → u ≤ L → ¬ Pal u → Pal (z+u) → u ∈ band n D := by
  classical
  let I := (Finset.range n).filter (fun i ↦ L ≤ a (i+2))
  let A := I.image (fun i ↦ a (i+1))
  have index_bounds {i : ℕ} (hi : i ∈ I) : i < n ∧ L ≤ a (i+2) :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
  have image : I.image (fun i ↦ a (i+2)) = band n L := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      have hb := index_bounds hi
      exact mem_band.mpr ⟨grow_history (by omega : i+1 ≤ n) (endpoint_mem (i+1)),hb.2⟩
    · intro hy
      obtain ⟨hm,hle⟩ := mem_band.mp hy
      obtain ⟨i,hi,he⟩ := index_in_history hm
      cases i with
      | zero =>
        have hs := seed_and_first_nonpal.1
        change a 1 = y at he
        omega
      | succ i =>
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),he ▸ hle⟩,he⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [← image]
    change (I.image (fun i ↦ a (i+1))).card = (I.image (fun i ↦ a (i+2))).card
    rw [Finset.card_image_of_injective _ endpoint_injective, Finset.card_image_of_injective]
    intro i j he
    have hi : i+1 = j+1 := endpoint_injective he
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact grow_history (index_bounds hi).1.le (endpoint_mem i)
  · intro z hz u hD hle hp hedge
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hb := index_bounds hi
    exact mem_band.mpr ⟨grow_history (by omega : i+1 ≤ n)
      (saturated_row hp hedge (hle.trans hb.2)),hD⟩

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace WordAvoidance

def Avoid (D : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, x => x % D ≠ 0 ∧ Avoid D n (x / D)

private def squeeze (D : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => (x % D - 1) + (D-1) * squeeze D n (x/D)

theorem avoid_iff {D n x : ℕ} :
    Avoid D n x ↔ ∀ j < n, (x/D^j)%D ≠ 0 := by
  induction n generalizing x with
  | zero => simp [Avoid]
  | succ n ih =>
    rw [Avoid,ih]
    constructor
    · rintro ⟨hz,hs⟩ (_ | j) hj
      · simpa using hz
      · simpa [Nat.div_div_eq_div_mul, pow_succ'] using hs j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (j+1) (by omega)

private theorem squeeze_lt {D : ℕ} (hD : 1 < D) (n x U : ℕ) (h : Avoid D n x)
    (hx : x < D^n*U) : squeeze D n x < (D-1)^n * U := by
  induction n generalizing x with
  | zero => simpa [squeeze] using hx
  | succ n ih =>
    have hdiv : x/D < D^n*U := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by convert hx using 1; ring)
    have hsmall := ih _ h.2 hdiv
    have rem := Nat.mod_lt x (show 0<D by omega)
    have hpos := h.1
    have step := Nat.mul_le_mul_left (D-1) (Nat.succ_le_of_lt hsmall)
    simp only [squeeze, pow_succ]
    rw [show (D-1)^n*(D-1)*U=(D-1)*((D-1)^n*U) by ring]
    rw [Nat.mul_succ] at step
    omega

private theorem squeeze_inj {D : ℕ} (hD : 1 < D) (n : ℕ) {x y : ℕ}
    (hx : Avoid D n x) (hy : Avoid D n y) (eq : squeeze D n x = squeeze D n y) : x=y := by
  induction n generalizing x y with
  | zero => exact eq
  | succ n ih =>
    have rx := Nat.mod_lt x (show 0 < D by omega)
    have ry := Nat.mod_lt y (show 0 < D by omega)
    have x0 := hx.1
    have y0 := hy.1
    have sx : x%D-1 < D-1 := by omega
    have sy : y%D-1 < D-1 := by omega
    change x%D-1+(D-1)*squeeze D n (x/D) = y%D-1+(D-1)*squeeze D n (y/D) at eq
    have hrem := congrArg (fun a => a%(D-1)) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sx, Nat.mod_eq_of_lt sy] at hrem
    have hquot := congrArg (fun a => a/(D-1)) eq
    simp only [Nat.add_mul_div_left _ _ (show 0<D-1 by omega), Nat.div_eq_of_lt sx,
      Nat.div_eq_of_lt sy, Nat.zero_add] at hquot
    have hsame := ih hx.2 hy.2 hquot
    have a := Nat.mod_add_div x D
    have b := Nat.mod_add_div y D
    rw [hsame] at a
    omega

/-- Count numbers whose consecutive base-D digits, above a fixed suffix, all avoid zero. -/
theorem avoidance_count {D T : ℕ} (hD : 1 < D) (hT : 0<T) (n U : ℕ)
    (S : Finset ℕ) (hs : ∀ x ∈ S, x < T*(D^n*U) ∧ Avoid D n (x/T)) :
    S.card ≤ T*((D-1)^n*U) := by
  let code (x : ℕ) := x % T + T*squeeze D n (x/T)
  calc S.card ≤ (Finset.range (T*((D-1)^n*U))).card := by
        apply Finset.card_le_card_of_injOn code
        · intro x hx
          have rx := Nat.mod_lt x hT
          obtain ⟨bound,avoid⟩ := hs x hx
          have inner := squeeze_lt hD n (x/T) U avoid
            ((Nat.div_lt_iff_lt_mul hT).mpr (by simpa only [Nat.mul_comm T] using bound))
          have mul := Nat.mul_le_mul_left T (Nat.succ_le_of_lt inner)
          rw [Nat.mul_succ] at mul
          exact Finset.mem_range.mpr (by dsimp only [code]; omega)
        · intro x hx y hy eq
          have rx := Nat.mod_lt x hT
          have ry := Nat.mod_lt y hT
          have r := congrArg (fun a => a%T) eq
          have d := congrArg (fun a => a/T) eq
          simp only [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rx,
            Nat.mod_eq_of_lt ry] at r
          simp only [code, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt rx,
            Nat.div_eq_of_lt ry, Nat.zero_add] at d
          have same := squeeze_inj hD n (hs x hx).2 (hs y hy).2 d
          have a := Nat.mod_add_div x T
          have b := Nat.mod_add_div y T
          rw [same,r] at a
          omega
      _ = _ := Finset.card_range _

end WordAvoidance

end

section

open Filter

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit


private theorem window {f : ℕ → ℕ} (hp : ∀ i, 0 < f i) (s k : ℕ)
    (bound : f s < 2^k) : ∃ j < k, f (s+j) ≤ 2*f (s+j+1) := by
  by_contra! bad
  have decay (t : ℕ) (ht : t ≤ k) : 2^t*f (s+t) ≤ f s := by
    induction t with
    | zero => simp
    | succ t ih =>
      have he := bad t (by omega)
      have scaled := Nat.mul_le_mul_left (2^t) he.le
      calc 2^(t+1)*f (s+(t+1)) = 2^t*(2*f (s+t+1)) := by rw [pow_succ,Nat.mul_assoc,Nat.add_assoc]
           _ ≤ 2^t*f (s+t) := scaled
           _ ≤ f s := ih (by omega)
  have := decay k le_rfl
  have := Nat.le_mul_of_pos_right (2^k) (hp (s+k))
  omega

theorem moderate_count {k n : ℕ} (hk : 0 < k)
    (bounded : ∀ v ∈ terms n, v < 10^k) :
    ∃ S : Finset ℕ, n/(4*k) ≤ S.card ∧ ∀ x ∈ S, x < 10^k ∧
      ∃ i : ℕ, a (i+1) = x ∧ x ≤ 2*next (terms i) := by
  classical
  let h := 4*k
  have hh : 0 < h := by dsimp [h]; omega
  have ht : 10^k ≤ 2^h := by
    change 10^k ≤ 2^(4*k)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have below (t : ℕ) (h' : t ≤ n) : a (t+1) < 10^k :=
    bounded _ (grow_history h' (endpoint_mem t))
  have pos (t : ℕ) : 0 < a (t+1) := index_of_endpoint t ▸ endpoint_pos t
  have pick (s : Fin (n/h)) : ∃ j < h, a (s.val*h+j+1) ≤ 2*next (terms (s.val*h+j)) := by
    have se : s.val*h ≤ n := (Nat.mul_le_mul_right h s.isLt.le).trans (Nat.div_mul_le_self n h)
    obtain ⟨j,hj,mod⟩ := window pos (s.val*h) h ((below _ se).trans_le ht)
    exact ⟨j,hj,by rw [←index_of_next]; exact mod⟩
  let idx (s : Fin (n/h)) := s.val*h+(pick s).choose
  let val (s : Fin (n/h)) := a (idx s+1)
  have hb (s : Fin (n/h)) : idx s < (s.val+1)*h := by
    have := (pick s).choose_spec.1
    dsimp [idx]
    rw [Nat.succ_mul]
    omega
  have hi : Function.Injective val := by
    intro s t he
    have same : idx s = idx t := endpoint_injective he
    apply Fin.ext
    have recov (w : Fin (n/h)) : idx w / h = w.val := by
      dsimp only [idx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt (pick w).choose_spec.1,
        Nat.zero_add]
    exact (recov s).symm.trans ((congrArg (·/h) same).trans (recov t))
  refine ⟨Finset.univ.image val, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hi, h]
  · rintro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    have se := (Nat.mul_le_mul_right h s.isLt).trans (Nat.div_mul_le_self n h)
    exact ⟨below _ ((hb s).le.trans se), idx s, rfl, (pick s).choose_spec.2⟩


/-- In a fixed collection of aligned blocks, too many distinct moderate endpoints
force an internal word of zero digits in an endpoint of the required length. -/
theorem seed_from_count {L t : ℕ} (hL : 0<L) (ht : 0<t) (S : Finset ℕ)
    (bound : ∀ x ∈ S, x < 10^(1000*(L*t)))
    (enough : 10^(990*(L*t)) + 10^(990*(L*t))*((10^L-1)^(10*t)) < S.card) :
    ∃ x ∈ S, ∃ r : ℕ, 10^(990*(L*t)) ≤ x ∧
      70*((Nat.digits 10 x).length+1) ≤ 100*r ∧
      100*r ≤ 73*(Nat.digits 10 x).length ∧ (x/10^(r-1))%10^L = 0 := by
  classical
  let M := L*t
  let T := (10:ℕ)^(710*M)
  let D := (10:ℕ)^L
  let U := (10:ℕ)^(280*M)
  have hM : 0<M := Nat.mul_pos hL ht
  have hd : 1<D := Nat.one_lt_pow (by omega) (by decide)
  have total : T*(D^(10*t)*U) = 10^(1000*M) := by
    dsimp only [T,D,U]
    rw [← pow_mul,← pow_add,← pow_add]
    congr 1
    dsimp only [M]
    ring
  have labels : T*((D-1)^(10*t)*U) = 10^(990*M)*(D-1)^(10*t) := by
    rw [show 10^(990*M) = T*U by dsimp [T,U]; rw [←pow_add]; congr 1; omega]
    ring
  let B := S.filter (fun x => 10^(990*M) ≤ x)
  have small : (S.filter fun x => ¬ 10^(990*M) ≤ x).card ≤ 10^(990*M) := by
    calc _ ≤ (Finset.range (10^(990*M))).card := by
           apply Finset.card_le_card
           intro x hx
           exact Finset.mem_range.mpr (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2)
         _ = _ := Finset.card_range _
  have heavy : T*((D-1)^(10*t)*U) < B.card := by
    have part := Finset.card_filter_add_card_filter_not (s := S) (fun x => 10^(990*M) ≤ x)
    rw [labels]
    change 10^(990*M)+10^(990*M)*(D-1)^(10*t) < S.card at enough
    dsimp only [B]
    omega
  obtain ⟨x, hx, hbad⟩ : ∃ x ∈ B, ¬ WordAvoidance.Avoid D (10*t) (x/T) := by
    by_contra! all
    have cnt := WordAvoidance.avoidance_count hd (show 0<T by dsimp [T]; positivity) (10*t) U B
      (fun x hx => ⟨total ▸ bound x (Finset.mem_filter.mp hx).1, all x hx⟩)
    omega
  obtain ⟨inS, large⟩ := Finset.mem_filter.mp hx
  rw [WordAvoidance.avoid_iff] at hbad
  push Not at hbad
  obtain ⟨j, jj, zero⟩ := hbad
  let r := 710*M+L*j+1
  have jl : L*j < 10*M := by
    have q := Nat.mul_lt_mul_of_pos_left jj hL
    simpa only [M, Nat.mul_left_comm] using q
  have lower := (Nat.lt_digits_length_iff (b := 10) (by decide) x).mpr large
  have upper : (Nat.digits 10 x).length ≤ 1000*M := by
    by_contra! bigger
    exact (Nat.not_le_of_lt (bound x inS)) ((Nat.lt_digits_length_iff (by decide) x).mp bigger)
  refine ⟨x,inS,r,large,by dsimp [r]; omega,by dsimp [r]; omega,?_⟩
  rw [Nat.div_div_eq_div_mul] at zero
  have power : T*D^j = 10^(r-1) := by
    dsimp [T,D,r]
    rw [← pow_mul, ← pow_add]
  rwa [←power]

/-- The numerical first-exit estimate needed by the moderate-row extraction. -/
def DecadeLower : Prop := ∀ ρ : ℝ, 0<ρ → ρ<1 →
  ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (∀ v ∈ terms n, v < 10^k) ∧ ((10 : ℝ)^k)^ρ ≤ (n:ℝ)+1


private theorem margin {D Z : ℝ} (hD : 1 ≤ D) (hlt : D<Z) (K : ℝ) (hK : 0<K) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ᶠ t : ℕ in atTop, K*(t:ℝ)*D^t < (Z^t)^ρ := by
  let q := (D+Z)/2
  have qlo : D<q := by dsimp [q]; linarith
  have qhi : q<Z := by dsimp [q]; linarith
  have Zbig := hD.trans_lt hlt
  have qpos := zero_lt_one.trans (hD.trans_lt qlo)
  let ρ := Real.logb Z q
  have rhoPos : 0<ρ := Real.logb_pos Zbig (hD.trans_lt qlo)
  have rhoSmall : ρ<1 := (Real.logb_lt_iff_lt_rpow Zbig qpos).mpr (by simpa using qhi)
  refine ⟨ρ,rhoPos,rhoSmall,?_⟩
  have qeval : Z^ρ=q := Real.rpow_logb (zero_lt_one.trans Zbig) Zbig.ne' qpos
  have form (t:ℕ) : (Z^t)^ρ=q^t := by
    rw [←qeval]
    rw [←Real.rpow_natCast_mul (zero_lt_one.trans Zbig).le, ←Real.rpow_mul_natCast (zero_lt_one.trans Zbig).le]
    ring_nf
  have decay := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (R := ℝ) 1
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hD)] using qlo : ‖D‖ < q)
  have event := decay.bound (show 0 < 1/(K+1) by positivity)
  filter_upwards [event] with t ht
  simp only [pow_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
    (zero_le_one.trans hD) _)), abs_of_nonneg (pow_nonneg qpos.le _)] at ht
  rw [form]
  have hs : (t:ℝ)*D^t*(K+1) ≤ q^t := by
    convert (le_div_iff₀ (show 0<K+1 by positivity)).mp (show (t:ℝ)*D^t ≤ q^t/(K+1) by
      convert ht using 1; ring) using 1
  by_cases zero : t=0
  · simp [zero]
  · have pos : 0 < (t:ℝ)*D^t := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero zero)
      (pow_pos (zero_lt_one.trans_le hD) _)
    nlinarith

/-- One actual moderate row has the required zero word, at arbitrarily large values. -/
theorem good_seed (supplied : DecadeLower) (J X : ℕ) :
    ∃ i r : ℕ, X ≤ a (i+1) ∧ a (i+1) ≤ 2*next (terms i) ∧
      70*((Nat.digits 10 (a (i+1))).length+1) ≤ 100*r ∧
      100*r ≤ 73*(Nat.digits 10 (a (i+1))).length ∧
      (a (i+1)/10^(r-1))%10^(J+1)=0 := by
  let L := J+1
  let F := (10:ℕ)^L-1
  let base := (10:ℕ)^(990*L)*F^10
  let Z := (10:ℕ)^(1000*L)
  have lpos : 0<L := by dsimp only [L]; omega
  have big10 : 1 < (10:ℕ)^L := Nat.one_lt_pow (by omega) (by decide)
  have fpos : 0<F := by dsimp only [F]; omega
  have bpos : 0<base := by dsimp [base]; positivity
  have bz : base < Z := by
    have fsmall : F^10 < ((10:ℕ)^L)^10 :=
      Nat.pow_lt_pow_left (by dsimp [F]; omega) (by decide)
    calc base < 10^(990*L)*((10:ℕ)^L)^10 := Nat.mul_lt_mul_of_pos_left fsmall (by positivity)
         _ = Z := by dsimp [Z]; rw [← pow_mul,←pow_add]; congr 1; omega
  have breal : (1:ℝ) ≤ (base:ℝ) := by exact_mod_cast (show 1 ≤ base from bpos)
  have zb : (base:ℝ)<(Z:ℝ) := by exact_mod_cast bz
  have lp : (0:ℝ)<(L:ℝ) := by exact_mod_cast lpos
  have kk : (0:ℝ)<12000*(L:ℝ) := mul_pos (by norm_num) lp
  obtain ⟨ρ,rho,rho1,event⟩ := margin breal zb (12000*(L:ℝ)) kk
  obtain ⟨u,hu⟩ := eventually_atTop.mp event
  obtain ⟨v,hv⟩ := eventually_atTop.mp (supplied ρ rho rho1)
  let t := max (max u v) (X+1)
  have ut : u≤t := (le_max_left _ _).trans (le_max_left _ _)
  have vt : v≤t := (le_max_right _ _).trans (le_max_left _ _)
  have xt : X+1≤t := le_max_right _ _
  have ht : 0<t := by omega
  let k := 1000*(L*t)
  have tk : t≤k := by dsimp only [k]; nlinarith only [Nat.le_mul_of_pos_left t lpos]
  obtain ⟨n,hn,largeN⟩ := hv k (vt.trans tk)
  obtain ⟨S,card,props⟩ := moderate_count (lt_of_lt_of_le ht tk) hn
  have ze : ((Z:ℝ)^t) = (10:ℝ)^k := by
    dsimp only [Z,k]; push_cast; rw [←pow_mul]; congr 1; ring
  have estimate : 12000*(L:ℝ)*(t:ℝ)*(base:ℝ)^t < (n:ℝ)+1 := by
    have g := hu t ut
    rw [ze] at g
    exact g.trans_le largeN
  have est : 12000*L*t*base^t < n+1 := by exact_mod_cast estimate
  have positiveBase : 1 ≤ base^t := Nat.one_le_pow _ _ bpos
  have enough : 2*base^t < S.card := by
    by_contra! ns
    have d : n/(4*k) ≤ 2*base^t := card.trans ns
    have up := Nat.lt_mul_div_succ n (show 0<4*k by omega)
    have le := Nat.mul_le_mul_left (4*k) (Nat.succ_le_succ d)
    dsimp only [k] at le up
    nlinarith only [up, le, Nat.mul_le_mul_left (4000*L*t) positiveBase, est]
  have be : base^t = (10:ℕ)^(990*(L*t))*((10^L-1)^(10*t)) := by
    dsimp only [base,F]
    rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_assoc]
  have low : (10:ℕ)^(990*(L*t)) ≤ base^t := by
    rw [be]
    exact Nat.le_mul_of_pos_right _ (pow_pos fpos _)
  obtain ⟨x,inS,r,hlarge,hi,lo,zero⟩ := seed_from_count lpos ht S
    (fun x h ↦ (props x h).1) (by rw [←be]; omega)
  obtain ⟨i,eq,moderate⟩ := (props x inS).2
  have power : X < (10:ℕ)^(990*(L*t)) := by
    have exp := Nat.le_mul_of_pos_left t lpos
    have rise := Nat.lt_pow_self (a := 10) (n := 990*(L*t)) (by decide)
    omega
  exact ⟨i,r,eq ▸ (power.le.trans hlarge),eq ▸ moderate,eq ▸ hi,eq ▸ lo,eq ▸ zero⟩

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace RowDigitCount

/-- A six-digit prefix interval entirely inside the prescribed interval of legal sizes. -/
private theorem aligned {x u v : ℕ} (hu : 0 < u)
    (low : 100000*u ≤ x+30000*u) (high : x+30002*u < 1000000*u)
    (threshold : 30002*u ≤ v) :
    ∃ h : ℕ, 100000≤h ∧ h<1000000 ∧ x+30000*u ≤ h*u ∧
      (h+1)*u ≤ x+40000*u ∧ (h+1)*u ≤ x+v := by
  let lo := x+30000*u
  let h := lo/u+1
  have above : lo < h*u := by simpa [h, Nat.mul_comm u] using Nat.lt_mul_div_succ lo hu
  have under : h*u ≤ lo+u := by
    dsimp [h]; rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have lim : (h+1)*u ≤ lo+2*u := by rw [Nat.succ_mul]; omega
  refine ⟨h,?_,?_,above.le,?_,?_⟩
  · exact le_of_mul_le_mul_right (low.trans above.le) hu
  · apply Nat.lt_of_mul_lt_mul_right (a := u)
    dsimp only [lo] at under
    omega
  · dsimp only [lo] at lim; omega
  · dsimp only [lo] at lim; omega

theorem six_digit_prefix {x v k : ℕ} (hk : 6≤k)
    (xlo : 10^(k-1) ≤ x) (xhi : x<10^k) (moderate : x≤2*v) :
    ∃ K : ℕ, (K=k ∨ K=k+1) ∧ ∃ h : ℕ, 10^5≤h ∧ h<10^6 ∧
      x+3*10^(K-2) ≤ h*10^(K-6) ∧
      (h+1)*10^(K-6) ≤ x+4*10^(K-2) ∧
      (h+1)*10^(K-6) ≤ x+v := by
  let w := (10:ℕ)^(k-6)
  have wp : 0<w := by dsimp [w]; positivity
  have power (j : ℕ) : (10:ℕ)^(k-6+j) = w*10^j := pow_add _ _ _
  have p0 : (10:ℕ)^k = w*1000000 := by simpa only [show k-6+6=k by omega,show (10:ℕ)^6=1000000 by decide] using power 6
  have p1 : (10:ℕ)^(k-1) = w*100000 := by simpa only [show k-6+5=k-1 by omega,show (10:ℕ)^5=100000 by decide] using power 5
  have p2 : (10:ℕ)^(k-2) = w*10000 := by simpa only [show k-6+4=k-2 by omega,show (10:ℕ)^4=10000 by decide] using power 4
  have p3 : (10:ℕ)^(k+1-6) = w*10 := by simpa only [show k-6+1=k+1-6 by omega,pow_one] using power 1
  rw [p1] at xlo
  rw [p0] at xhi
  by_cases edge : x≤940000*w
  · obtain ⟨h,lh,hh,lo,hi,stop⟩ := aligned (x := x) (v := v) wp (by omega) (by omega) (by omega)
    refine ⟨k,Or.inl rfl,h,lh,hh,?_,?_,stop⟩
    · change x+3*10^(k-2) ≤ h*w
      rw [p2]; omega
    · change (h+1)*w ≤ x+4*10^(k-2)
      rw [p2]; omega
  · have u : 0<w*10 := by positivity
    obtain ⟨h,lh,hh,lo,hi,stop⟩ := aligned (x := x) (v := v) u (by omega) (by omega) (by omega)
    have p4 : (10:ℕ)^(k+1-2) = w*100000 := by rwa [show k+1-2=k-1 by omega]
    exact ⟨k+1,Or.inr rfl,h,lh,hh,by rw [p3,p4]; omega,by rw [p3,p4]; omega,by rwa [p3]⟩

end RowDigitCount

end

section

namespace RowDigitCount

open OMA.S_oeis_a357045 OMA.S_oeis_a357045.PrivateResearch

/-- The independent decimal modifications yield actual disjoint families of visited values
    or palindrome exceptions, at every requested threshold and for every fixed block width. -/
theorem many_actual_rows_of_decade_lower (supply : FirstExit.DecadeLower) :
    OmissionDensity.ManyActualRows := by
  intro J T hJ
  let R := 1000*(T+J+100)
  obtain ⟨i,r,hx,sat,rl,rh,zeros⟩ := FirstExit.good_seed supply J (10^R)
  let x := a (i+1)
  let k := (Nat.digits 10 x).length
  change 10^R ≤ x at hx
  change x ≤ 2*next (terms i) at sat
  change 70*(k+1) ≤ 100*r at rl
  change 100*r ≤ 73*k at rh
  change x/10^(r-1)%10^(J+1) = 0 at zeros
  have kb : R < k := (Nat.lt_digits_length_iff (b := 10) (by decide) x).mpr hx
  change 1000*(T+J+100) < k at kb
  have xl : 10^(k-1) ≤ x := (Nat.lt_digits_length_iff (b := 10) (by decide) x).mp (show k-1 < k by omega)
  have xu : x < 10^k := (Nat.digits_length_le_iff (b := 10) (by decide) x).mp le_rfl
  obtain ⟨K,hK,h,hd₁,hd₂,pl,pu,ps⟩ := six_digit_prefix (by omega : 6 ≤ k) xl xu sat
  let ell := K-1
  let b := ell/2
  let ε := ell%2
  let m := b-1
  let e := ell-r-J
  let lo := e-5
  let hi := b-J-10-lo
  have geom : T ≤ b ∧ 52*b ≤ 100*e ∧ 100*e ≤ 62*b ∧
      b = m+1 ∧ ε ≤ 1 ∧ m=5+lo+J+1+hi+3 ∧ ell=2*(m+1)+ε ∧
      ell-(5+lo+J+1)=r-1 ∧ ell-1=K-2 ∧ ell+1=K ∧ e=5+lo ∧ lo+hi=b-J-10 := by
    dsimp only [ell,b,ε,m,e,lo,hi]
    omega
  obtain ⟨bT,eL,eH,bm,eps,shape,ellEq,guard,low,tot,estep,num⟩ := geom
  obtain ⟨z₀,fit,values⟩ := realized_template_rows (x := x) (i := i) hJ eps shape ellEq rfl
    (guard ▸ zeros) hd₁ hd₂ (by rwa [low,tot]) (by rwa [low,tot]) (by rwa [tot])
  refine ⟨b,e,starts lo hi J 5 z₀,bT,eL,eH,?_,?_,?_⟩
  · rw [starts_card fit, num]
  · intro s hs t ht
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hs
    rw [estep,ascending_eq fit v ht,bm]
    exact values v _
  · intro s hs u hu t ht n hn eq
    rw [estep] at eq
    exact starts_disjoint fit hs hu (by omega) (by omega) eq

end RowDigitCount

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

private theorem high_is_low_reversed {p k : ℕ} (hp : Pal p) (hk : (Nat.digits 10 p).length=k)
    (i : ℕ) : (Nat.digits 10 p).drop (k-i) = ((Nat.digits 10 p).take i).reverse := by
  rw [List.reverse_take, ← hp, hk]

theorem pal_end_blocks_iff {p q k : ℕ} (pp : Pal p) (pq : Pal q)
    (kp : (Nat.digits 10 p).length=k) (kq : (Nat.digits 10 q).length=k) (i : ℕ) :
    p/10^(k-i)=q/10^(k-i) ↔ p%10^i=q%10^i := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),
    Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide),Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide)]
  rw [high_is_low_reversed pp kp, high_is_low_reversed pq kq]
  have same : ((Nat.digits 10 p).take i).length = ((Nat.digits 10 q).take i).length := by simp [kp,kq]
  have pbd : ∀ d ∈ (Nat.digits 10 p).take i, d<10 :=
    fun _ hd ↦ Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd)
  have qbd : ∀ d ∈ (Nat.digits 10 q).take i, d<10 :=
    fun _ hd ↦ Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd)
  constructor
  · intro eq
    apply congrArg (Nat.ofDigits 10)
    apply List.reverse_inj.mp
    exact Nat.ofDigits_inj_of_len_eq (by decide) (by simpa using same)
      (fun d hd ↦ pbd d (List.mem_reverse.mp hd)) (fun d hd ↦ qbd d (List.mem_reverse.mp hd)) eq
  · intro eq
    exact congrArg (fun l : List ℕ ↦ Nat.ofDigits 10 l.reverse)
      (Nat.ofDigits_inj_of_len_eq (by decide) same pbd qbd eq)

theorem pal_first_last {p k : ℕ} (pp : Pal p) (kp : (Nat.digits 10 p).length=k) :
    p/10^(k-1)=p%10 := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide), high_is_low_reversed pp kp]
  have h := Nat.self_mod_pow_eq_ofDigits_take 1 p (by decide : 2 ≤ 10)
  rw [pow_one] at h
  rw [h]
  cases Nat.digits 10 p <;> rfl

/-- Eleven increasing equally spaced positive-step integers of one digit length cannot all be palindromes. -/
theorem pal_run_break {x z k : ℕ} (hz : 0<z)
    (lengths : ∀ i≤10, (Nat.digits 10 (x+i*z)).length=k) :
    ∃ i≤10, ¬Pal (x+i*z) := by
  by_contra! allpal
  let f (i : ℕ) := x+i*z
  have fl (i) (hi : i≤10) : (Nat.digits 10 (f i)).length=k := lengths i hi
  have hp (i) (hi : i≤10) : Pal (f i) := allpal i hi
  obtain ⟨e,v,hv,eqz⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : z≠0) 10 (by decide)
  have ze : 10^e ∣ z := ⟨v,eqz⟩
  have zne : ¬10^(e+1) ∣ z := by
    rw [pow_succ,eqz]
    exact fun h ↦ hv (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)
  have ek : e<k := by
    have h0 := Nat.lt_base_pow_length_digits (b:=10) (m:=f 1) (by decide)
    rw [fl 1 (by decide)] at h0
    have low := Nat.le_of_dvd hz ze
    have hzx : z≤f 1 := by simp [f]
    by_contra! h
    exact h0.not_ge ((Nat.pow_le_pow_right (by decide : 0<10) h).trans (low.trans hzx))
  let T := (10:ℕ)^(k-(e+1))
  let g (i : ℕ) := f i/T
  have eqpow : 10^(k-e)=T*10 := by
    dsimp [T]
    rw [← pow_succ]
    congr 1
    omega
  have same (i) (hi : i≤10) : g i/10 = g 0/10 := by
    change f i/T/10=f 0/T/10
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ←eqpow]
    apply (pal_end_blocks_iff (hp i hi) (hp 0 (by decide)) (fl i hi) (fl 0 (by decide)) e).2
    change (x+i*z) % 10^e = (x+0*z) % 10^e
    simpa only [Nat.ModEq,Nat.zero_mul,Nat.add_zero] using (Nat.modEq_iff_dvd'
      (Nat.le_add_right x (i*z))).2 (by simpa using dvd_mul_of_dvd_right ze i) |>.symm
  have inc (i) (hi : i<10) : g i<g (i+1) := by
    have fm : f i≤f (i+1) := by dsimp [f]; rw [Nat.add_mul]; omega
    apply lt_of_le_of_ne (Nat.div_le_div_right fm)
    intro he
    have mr := (pal_end_blocks_iff (hp i (by omega)) (hp (i+1) (by omega))
      (fl i (by omega)) (fl (i+1) (by omega)) (e+1)).1 he
    have wd := (Nat.modEq_iff_dvd' fm).1 mr
    have diff : f (i+1)-f i=z := by dsimp [f]; rw [Nat.add_mul]; omega
    exact zne (diff ▸ wd)
  have grow (i) : i≤10 → g 0+i≤g i := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hh := inc i (by omega)
      have lo := ih (by omega)
      omega
  have lower := grow 10 (by decide)
  have upper := same 10 (by decide)
  omega

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

theorem firstExit_mirror_below {X t : ℕ} (ht : 0<t) (hle : t≤X+1) :
    ∃ q, Pal q ∧ q<t ∧ t≤q+2*Nat.sqrt (10*X)+1 := mirror_below ht hle

end OMA.S_oeis_a357045.PrivateResearch.OmissionDensity

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

open scoped Classical

private theorem length_of_band {q h : ℕ} (lo : 10^h ≤ q) (hi : q < 10^(h+1)) :
    (Nat.digits 10 q).length = h+1 := by
  have a := (Nat.lt_digits_length_iff (b:=10) (by decide) q).2 lo
  have b := (Nat.digits_length_le_iff (b:=10) (by decide) q).2 hi
  omega

private theorem pal_unit_of_band {q h b : ℕ} (pal : Pal q) (one : 1≤b) (nine : b≤9)
    (lo : b*10^h≤q) (hi : q<(b+1)*10^h) : q%10=b := by
  have l : 10^h≤q := (by simpa using Nat.mul_le_mul_right (10^h) one : 10^h≤b*10^h).trans lo
  have u : q<10^(h+1) := lt_of_lt_of_le hi (by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))
  have ee := pal_first_last pal (length_of_band l u)
  simpa only [Nat.add_sub_cancel] using ee.symm.trans (Nat.div_eq_of_lt_le lo hi)

private theorem pal_unit_of_coarse {q h b : ℕ} (pal : Pal q) (one : 1≤b) (ten : b≤10)
    (lo : b*10^h≤q) (hi : q<(b+1)*10^h) : q%10=if b=10 then 1 else b := by
  split_ifs with he
  · subst b
    apply pal_unit_of_band (h:=h+1) pal (by decide) (by decide)
    · simpa [pow_succ',Nat.mul_comm] using lo
    · rw [pow_succ' 10 h]
      have po : 0 < 10^h := by positivity
      omega
  · exact pal_unit_of_band pal one (by omega) lo hi

/-- One palindrome for every full cell of the maximum-gap width. -/
private theorem pal_count_Ico {N z d X : ℕ} (end_le : z+d≤X)
    (room : N*(2*Nat.sqrt (10*X)+1) ≤ d) :
    N ≤ ((Finset.Ico z (z+d)).filter Pal).card := by
  classical
  let R := 2*Nat.sqrt (10*X)+1
  have rp : 0<R := by dsimp [R]; omega
  have ex (i : Fin N) : ∃ p, Pal p ∧ z+ i.val*R ≤ p ∧ p < z+(i.val+1)*R := by
    have above : (i.val+1)*R ≤ N*R := Nat.mul_le_mul_right R i.isLt
    have pos : 0 < z+(i.val+1)*R := by nlinarith
    have below : z+(i.val+1)*R ≤ X+1 := by
      change N*R ≤ d at room
      omega
    obtain ⟨p,hpal,hi,lo⟩ := OmissionDensity.firstExit_mirror_below pos below
    change z+(i.val+1)*R ≤ p + (2*Nat.sqrt (10*X))+1 at lo
    refine ⟨p,hpal,?_,hi⟩
    have lc : z+(i.val+1)*R ≤ p+R := by dsimp [R]; omega
    rw [Nat.add_mul,one_mul] at lc
    omega
  choose f fp flo fhi using ex
  let toP (i : Fin N) : {p // p∈((Finset.Ico z (z+d)).filter Pal)} :=
    ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := flo i; omega,by
      have above : (i.val+1)*R ≤ N*R := Nat.mul_le_mul_right R i.isLt
      change N*R≤d at room
      have lt := fhi i
      omega⟩,fp i⟩⟩
  have mono {i j : Fin N} (hh : i<j) : f i<f j := by
    have mul := Nat.mul_le_mul_right R hh
    exact (fhi i).trans_le ((Nat.add_le_add_left mul z).trans (flo j))
  have inj : Function.Injective toP := by
    intro i j e
    have eq : f i=f j := congrArg Subtype.val e
    rcases lt_trichotomy i j with l | r | h
    · exact (ne_of_lt (mono l) eq).elim
    · exact r
    · exact (ne_of_lt (mono h) eq.symm).elim
  simpa using Fintype.card_le_of_injective toP inj

private theorem step_from_pal {z p k : ℕ} (hz : 0<z) (pp : Pal p) (far : 10*z≤p)
    (lengths : ∀ i≤10, (Nat.digits 10 (p-i*z)).length=k) :
    ∃ j, j≤10 ∧ ¬Pal (p-j*z) ∧ Pal (z+(p-j*z)) := by
  have lens (i) (hi : i≤10) :
      (Nat.digits 10 ((p-10*z)+i*z)).length=k := by
    have eq : (p-10*z)+i*z = p-(10-i)*z := by
      rw [Nat.sub_mul]
      have im := Nat.mul_le_mul_right z hi
      omega
    rw [eq]
    exact lengths _ (by omega)
  obtain ⟨i,hi,br⟩ := pal_run_break hz lens
  let fails (j : ℕ) := ¬Pal (p-j*z)
  have exists_bad : ∃ j, fails j := by
    refine ⟨10-i,?_⟩
    change ¬Pal (p-(10-i)*z)
    rw [Nat.sub_mul]
    have im := Nat.mul_le_mul_right z hi
    convert br using 2; omega
  have ih : fails (10-i) := by
    change ¬Pal (p-(10-i)*z)
    rw [Nat.sub_mul]
    have im := Nat.mul_le_mul_right z hi
    convert br using 2; omega
  let j := Nat.find exists_bad
  have jb : j ≤ 10 := (Nat.find_min' exists_bad ih).trans (by omega)
  have bad : ¬Pal (p-j*z) := Nat.find_spec exists_bad
  have pos : 0<j := by
    by_contra! hj
    have z0 : j=0 := by omega
    exact bad (by simpa [z0] using pp)
  have prev : Pal (p-(j-1)*z) := by
    have hh := Nat.find_min exists_bad (show j-1<j by omega)
    by_contra hn
    exact hh hn
  refine ⟨j,jb,bad,?_⟩
  have jm := Nat.mul_le_mul_right z jb
  have eq : z+(p-j*z)=p-(j-1)*z := by
    rw [Nat.sub_mul,one_mul]
    have lo : z≤j*z := by simpa using Nat.mul_le_mul_right z pos
    omega
  rwa [eq]


/-- For large z, two neighboring first-digit bands lie under a common leading digit of z+u.
One of them forces the first and last digits of u to differ whenever z+u is palindromic. -/
private theorem coarse_band {d z : ℕ} (hz : 1000*10^d < z) :
    ∃ j, 1≤j ∧ j≤6 ∧ ∀ u, j*10^d≤u → u<(j+1)*10^d → Pal (z+u) → ¬Pal u := by
  let D := (10:ℕ)^d
  let h := Nat.log 10 z
  let H := (10:ℕ)^h
  have dp : 0<D := by positivity
  have hp : 0<H := by positivity
  have zpos : 0<z := by omega
  have zl : H≤z := Nat.pow_log_le_self 10 (by omega)
  have zu : z<10*H := by simpa [h,H,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1<10) z
  have span : 6*D≤H := by change 1000*D < z at hz; omega
  let b := z/H
  have blo : 1≤b := (Nat.le_div_iff_mul_le hp).2 (by simpa using zl)
  have bhi : b≤9 := by have h : b<10 := (Nat.div_lt_iff_lt_mul hp).2 zu; omega
  have atlo : b*H≤z := by simpa [b,Nat.mul_comm] using Nat.mul_div_le z H
  have athi : z<(b+1)*H := by rw [Nat.add_mul,one_mul]; exact Nat.lt_div_mul_add hp
  have two : ∃ w c, 1≤w ∧ w≤4 ∧ 1≤c ∧ c≤10 ∧
      c*H≤z+w*D ∧ z+(w+2)*D≤(c+1)*H := by
    by_cases far : z+3*D≤(b+1)*H
    · exact ⟨1,b,by decide,by decide,blo,by omega,by simpa using (by omega : b*H≤z+D),by simpa⟩
    · refine ⟨4,b+1,by decide,by decide,by omega,by omega,by omega,?_⟩
      rw [Nat.add_mul (b+1) 1 H,one_mul]
      omega
  obtain ⟨w,c,wl,wu,cl,cu,left,right⟩ := two
  let dig := if c=10 then 1 else c
  have choice : ∃ j, (j=w ∨ j=w+1) ∧ (z+j)%10 ≠ dig := by
    by_cases test : (z+w)%10=dig
    · exact ⟨w+1,Or.inr rfl,by omega⟩
    · exact ⟨w,Or.inl rfl,test⟩
  obtain ⟨j,jc,notdig⟩ := choice
  have jl : w≤j := by rcases jc with e|e <;> omega
  have ju : j+1≤w+2 := by rcases jc with e|e <;> omega
  refine ⟨j,by omega,by omega,?_⟩
  intro u lo hi zp up
  have bigL := Nat.mul_le_mul_right D jl
  have bigU := Nat.mul_le_mul_right D ju
  change j*D≤u at lo
  change u<(j+1)*D at hi
  have uq := pal_unit_of_band (h:=d) up (by omega : 1≤j) (by omega : j≤9) lo hi
  have sq : (z+u)%10=dig := pal_unit_of_coarse (h:=h) zp cl cu (by change c*H≤z+u; omega) (by change z+u<(c+1)*H; omega)
  have coord : (z+j)%10=(z+u)%10 := by
    rw [Nat.add_mod z j,Nat.add_mod z u,uq,Nat.mod_eq_of_lt (by omega : j<10)]
  exact notdig (coord.trans sq)

theorem many_legal_partners {d z X N : ℕ} (hz : 0<z) (cap : z+100000*10^d≤X)
    (room : (11*N)*(2*Nat.sqrt (10*X)+1) ≤ 10^d) :
    N ≤ ((Finset.Icc (10^d) (100000*10^d)).filter (fun u ↦ ¬Pal u ∧ Pal (z+u))).card := by
  classical
  let D := (10:ℕ)^d
  let U := (Finset.Icc D (100000*D)).filter (fun u ↦ ¬Pal u ∧ Pal (z+u))
  change N≤U.card
  have pos : 0<D := by positivity
  change z+100000*D≤X at cap
  by_cases small : z≤1000*D
  · let P := (Finset.Ico (80000*D) (80000*D+D)).filter Pal
    have low : 11*N≤P.card := pal_count_Ico (by omega) room
    have cover : P ⊆ (U ×ˢ (Finset.range 11)).image (fun t : ℕ×ℕ ↦ t.1+t.2*z) := by
      intro p hP
      obtain ⟨hp,pp⟩ := Finset.mem_filter.mp hP
      obtain ⟨pl,pu⟩ := Finset.mem_Ico.mp hp
      have far : 10*z≤p := by omega
      have lens (i) (hi : i≤10) : (Nat.digits 10 (p-i*z)).length = d+4+1 := by
        have im := Nat.mul_le_mul_right z hi
        apply length_of_band
        · rw [pow_add,show (10:ℕ)^4=10000 by decide]
          change D*10000 ≤ p-i*z
          omega
        · rw [show d+4+1=d+5 by omega,pow_add,show (10:ℕ)^5=100000 by decide]
          change p-i*z < D*100000
          omega
      obtain ⟨j,hj,na,edge⟩ := step_from_pal hz pp far lens
      have jm := Nat.mul_le_mul_right z hj
      have ub : p-j*z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,na,edge⟩
      exact Finset.mem_image.mpr ⟨(p-j*z,j),Finset.mem_product.mpr
        ⟨ub,Finset.mem_range.mpr (by omega)⟩,by dsimp; omega⟩
    have cnt := (Finset.card_le_card cover).trans Finset.card_image_le
    rw [Finset.card_product,Finset.card_range] at cnt
    omega
  · obtain ⟨j,jl,ju,legal⟩ := coarse_band (d:=d) (z:=z) (by omega)
    let P := (Finset.Ico (z+j*D) (z+j*D+D)).filter Pal
    have nr : N*(2*Nat.sqrt (10*X)+1) ≤ D :=
      (Nat.mul_le_mul_right _ (by omega : N≤11*N)).trans room
    have low : N≤P.card := pal_count_Ico (by
      have jm := Nat.mul_le_mul_right D ju
      omega) nr
    have cover : P ⊆ U.image (fun u ↦ z+u) := by
      intro p hP
      obtain ⟨hp,pp⟩ := Finset.mem_filter.mp hP
      obtain ⟨pl,pu⟩ := Finset.mem_Ico.mp hp
      have atz : z+(p-z)=p := by omega
      have pal : Pal (z+(p-z)) := by rwa [atz]
      have high : p-z < (j+1)*D := by rw [Nat.add_mul,one_mul]; omega
      have um := legal (p-z) (by change j*D≤p-z; omega) high pal
      have lowj := Nat.mul_le_mul_right D jl
      have highj := Nat.mul_le_mul_right D ju
      exact Finset.mem_image.mpr ⟨p-z,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,um,pal⟩,atz⟩
    exact low.trans ((Finset.card_le_card cover).trans Finset.card_image_le)

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

noncomputable def neighbors (R : ℕ → ℕ → Prop) (B : Finset ℕ) (a : ℕ) : Finset ℕ := by
  classical
  exact B.filter (R a)

noncomputable def edgeCount (R : ℕ → ℕ → Prop) (A B : Finset ℕ) : ℕ :=
  ∑ a ∈ A, (neighbors R B a).card

private theorem transpose_edges (R : ℕ → ℕ → Prop) (A B : Finset ℕ) :
    edgeCount R A B = edgeCount (fun b a ↦ R a b) B A := by
  classical
  simp only [edgeCount,neighbors,Finset.card_filter]
  rw [Finset.sum_comm]

private theorem erase_left (R : ℕ → ℕ → Prop) (A B : Finset ℕ) {a : ℕ} (ha : a ∈ A) :
    edgeCount R (A.erase a) B + (neighbors R B a).card = edgeCount R A B :=
  Finset.sum_erase_add A (fun a ↦ (neighbors R B a).card) ha

private theorem erase_right (R : ℕ → ℕ → Prop) (A B : Finset ℕ) {b : ℕ} (hb : b ∈ B) :
    edgeCount R A (B.erase b) + (neighbors (fun b a ↦ R a b) A b).card = edgeCount R A B := by
  rw [transpose_edges R A (B.erase b),transpose_edges R A B]
  exact erase_left _ _ _ hb

/-- Delete vertices below either linear degree threshold while retaining the initial edge
count less the budgets on the two sides. The finite pruning is implemented with one maximum. -/
theorem prune_bipartite (R : ℕ → ℕ → Prop) (A B : Finset ℕ)
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    ∃ U ⊆ A, ∃ V ⊆ B,
      (edgeCount R A B : ℝ) - l*(A.card : ℝ) - r*(B.card : ℝ) ≤ (edgeCount R U V : ℝ) ∧
      (∀ a ∈ U, l ≤ ((neighbors R V a).card : ℝ)) ∧
      (∀ b ∈ V, r ≤ ((neighbors (fun b a ↦ R a b) U b).card : ℝ)) := by
  classical
  let choices := A.powerset ×ˢ B.powerset
  let score (P : Finset ℕ × Finset ℕ) : ℝ :=
    (edgeCount R P.1 P.2 : ℝ) - l*(P.1.card : ℝ) - r*(P.2.card : ℝ)
  have full : (A,B) ∈ choices :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (fun _ hh ↦ hh),Finset.mem_powerset.mpr (fun _ hh ↦ hh)⟩
  obtain ⟨⟨U,V⟩,hsub,maximal⟩ := Finset.exists_max_image choices score ⟨_,full⟩
  obtain ⟨hUA,hVB⟩ := Finset.mem_product.mp hsub
  have hU := Finset.mem_powerset.mp hUA
  have hV := Finset.mem_powerset.mp hVB
  refine ⟨U,hU,V,hV,?_,?_,?_⟩
  · have hh := maximal (A,B) full
    dsimp [score] at hh
    have hleft := mul_nonneg hl (Nat.cast_nonneg (α := ℝ) U.card)
    have hright := mul_nonneg hr (Nat.cast_nonneg (α := ℝ) V.card)
    linarith
  · intro a ha
    have hs := maximal (U.erase a,V) (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hU),hVB⟩)
    have ec : (edgeCount R (U.erase a) V : ℝ) + ((neighbors R V a).card : ℝ) =
        (edgeCount R U V : ℝ) := by exact_mod_cast erase_left R U V ha
    have cc : ((U.erase a).card : ℝ)+1 = (U.card : ℝ) := by exact_mod_cast Finset.card_erase_add_one ha
    dsimp [score] at hs
    rw [← cc, ← ec] at hs
    linarith
  · intro b hb
    have hs := maximal (U,V.erase b) (Finset.mem_product.mpr
      ⟨hUA,Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hV)⟩)
    have ec : (edgeCount R U (V.erase b) : ℝ) + ((neighbors (fun b a ↦ R a b) U b).card : ℝ) =
        (edgeCount R U V : ℝ) := by exact_mod_cast erase_right R U V hb
    have cc : ((V.erase b).card : ℝ)+1 = (V.card : ℝ) := by exact_mod_cast Finset.card_erase_add_one hb
    dsimp [score] at hs
    rw [← cc, ← ec] at hs
    linarith

/-- The number of bipartite walks of length twice the natural index beginning on the left. -/
noncomputable def alternatingWalks (R : ℕ → ℕ → Prop) (A B : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a => ∑ b ∈ neighbors R B a,
      ∑ c ∈ neighbors (fun b a ↦ R a b) A b, alternatingWalks R A B n c

private theorem two_step_lower (R : ℕ → ℕ → Prop) (A B : Finset ℕ) {r z : ℝ}
    (hz : 0 ≤ z) (right : ∀ b ∈ B, r ≤ ((neighbors (fun b a ↦ R a b) A b).card : ℝ))
    (n : ℕ) (bound : ∀ a ∈ A, z ≤ (alternatingWalks R A B n a : ℝ)) (a : ℕ) :
    (((neighbors R B a).card : ℝ)*r)*z ≤ (alternatingWalks R A B (n+1) a : ℝ) := by
  classical
  have neighbor_sub (S : Finset ℕ) (P : ℕ → ℕ → Prop) (v : ℕ) : neighbors P S v ⊆ S :=
    Finset.filter_subset ..
  calc
    _ = ∑ _b ∈ neighbors R B a, r*z := by simp; ring
    _ ≤ ∑ b ∈ neighbors R B a, ∑ c ∈ neighbors (fun b a ↦ R a b) A b,
          (alternatingWalks R A B n c : ℝ) := by
      apply Finset.sum_le_sum
      intro b hb
      calc r*z ≤ ((neighbors (fun b a ↦ R a b) A b).card : ℝ)*z :=
             mul_le_mul_of_nonneg_right (right b (neighbor_sub _ _ _ hb)) hz
           _ = ∑ _c ∈ neighbors (fun b a ↦ R a b) A b, z := by simp
           _ ≤ _ := Finset.sum_le_sum (fun c hc ↦ bound c (neighbor_sub _ _ _ hc))
    _ = _ := by simp [alternatingWalks]

/-- In the pruned bipartite graph all alternating walks can start with any one of its edges. -/
theorem alternating_walk_lower (R : ℕ → ℕ → Prop) (A B : Finset ℕ) {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (left : ∀ a ∈ A, l ≤ ((neighbors R B a).card : ℝ))
    (right : ∀ b ∈ B, r ≤ ((neighbors (fun b a ↦ R a b) A b).card : ℝ)) (n : ℕ) :
    (edgeCount R A B : ℝ)*r*(l*r)^n ≤ (∑ a ∈ A, alternatingWalks R A B (n+1) a : ℕ) := by
  classical
  have basic (k : ℕ) : ∀ a ∈ A, (l*r)^k ≤ (alternatingWalks R A B k a : ℝ) := by
    induction k with
    | zero => intro a ha; simp [alternatingWalks]
    | succ k ih =>
      intro a ha
      have pp : 0 ≤ (l*r)^k := pow_nonneg (mul_nonneg hl hr) _
      have hb := two_step_lower R A B pp right k ih a
      calc (l*r)^(k+1) = (l*r)*(l*r)^k := by ring
           _ ≤ (((neighbors R B a).card : ℝ)*r)*(l*r)^k := by gcongr; exact left a ha
           _ ≤ _ := hb
  have pp : 0 ≤ (l*r)^n := pow_nonneg (mul_nonneg hl hr) _
  rw [edgeCount,Nat.cast_sum,Finset.sum_mul,Finset.sum_mul,Nat.cast_sum]
  exact Finset.sum_le_sum (fun a _ ↦ two_step_lower R A B pp right n (basic n) a)

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

private def posStep (P : Finset ℕ) (f : ℤ → ℕ) (x : ℤ) : ℕ := ∑ p ∈ P, f (x-p)
private def negStep (P : Finset ℕ) (f : ℤ → ℕ) (x : ℤ) : ℕ := ∑ p ∈ P, f (x+p)

/-- Number of ordered tuples of t members of P, repetitions allowed, summing to s. -/
def positiveWays (P : Finset ℕ) : ℕ → ℤ → ℕ
  | 0, s => if s=0 then 1 else 0
  | n+1, s => ∑ p ∈ P, positiveWays P n (s-p)

private def negN (P : Finset ℕ) : ℕ → (ℤ → ℕ) → ℤ → ℕ
  | 0, f => f
  | n+1, f => negStep P (negN P n f)

def signedWays (P : Finset ℕ) : ℕ → ℤ → ℕ
  | 0, x => if x=0 then 1 else 0
  | n+1, x => ∑ p ∈ P, ∑ q ∈ P, signedWays P n (x-p+q)

private theorem steps_commute (P : Finset ℕ) (f : ℤ → ℕ) :
    posStep P (negStep P f) = negStep P (posStep P f) := by
  funext x
  unfold posStep negStep
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  omega

private theorem pos_negN (P : Finset ℕ) (n : ℕ) (f : ℤ → ℕ) :
    posStep P (negN P n f) = negN P n (posStep P f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [negN,steps_commute,ih,negN]

private theorem signed_eq (P : Finset ℕ) (n : ℕ) :
    signedWays P n = negN P n (positiveWays P n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change posStep P (negStep P (signedWays P n)) = negStep P (negN P n (posStep P (positiveWays P n)))
    rw [steps_commute,ih,pos_negN]

theorem signed_le_of_positive (P : Finset ℕ) (n M : ℕ)
    (bound : ∀ s : ℤ, positiveWays P n s ≤ M) (x : ℤ) :
    signedWays P n x ≤ P.card^n*M := by
  have h (k : ℕ) : ∀ y, negN P k (positiveWays P n) y ≤ P.card^k*M := by
    induction k with
    | zero => simpa [negN] using bound
    | succ k ih =>
      intro y
      change ∑ p ∈ P, negN P k (positiveWays P n) (y+p) ≤ _
      calc _ ≤ ∑ _p ∈ P, P.card^k*M := Finset.sum_le_sum (fun p _ ↦ ih (y+p))
           _ = _ := by simp; ring
  rw [signed_eq]
  exact h n x

private theorem translated_sum_le (S P : Finset ℕ) (a : ℕ) (f : ℕ → ℕ)
    (inP : ∀ b ∈ S, a+b ∈ P) :
    ∑ b ∈ S, f (a+b) ≤ ∑ p ∈ P, f p := by
  have sub : S.image (fun b ↦ a+b) ⊆ P := by
    rintro _ hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact inP b hb
  calc _ = ∑ p ∈ S.image (fun b ↦ a+b), f p :=
         (Finset.sum_image (fun _ _ _ _ he ↦ Nat.add_left_cancel he)).symm
       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

private theorem neighbors_spec {R : ℕ → ℕ → Prop} {B : Finset ℕ} {a b : ℕ}
    (h : b ∈ neighbors R B a) : b ∈ B ∧ R a b := by
  classical
  exact Finset.mem_filter.mp h

/-- A start, an endpoint and an alternating sequence of edge sums determine every
intermediate vertex. This induction counts the same injection without constructing a path datatype. -/
theorem walk_bound_by_signed (R : ℕ → ℕ → Prop) (A B P : Finset ℕ)
    (labels : ∀ a ∈ A, ∀ b ∈ B, R a b → a+b ∈ P) (n : ℕ) :
    ∀ a ∈ A, alternatingWalks R A B n a ≤ ∑ c ∈ A, signedWays P n ((a:ℤ)-c) := by
  classical
  induction n with
  | zero =>
    intro a ha
    have h := Finset.single_le_sum (f := fun c : ℕ ↦ signedWays P 0 ((a:ℤ)-c))
      (fun _ _ ↦ Nat.zero_le _) ha
    simpa [alternatingWalks, signedWays] using h
  | succ n ih =>
    intro a ha
    let Bs := neighbors R B a
    let As (b : ℕ) := neighbors (fun b a ↦ R a b) A b
    calc alternatingWalks R A B (n+1) a
         ≤ ∑ b ∈ Bs, ∑ d ∈ As b, ∑ c ∈ A, signedWays P n ((d:ℤ)-c) := by
           apply Finset.sum_le_sum
           intro b hb
           exact Finset.sum_le_sum (fun d hd ↦ ih d (neighbors_spec hd).1)
       _ = ∑ c ∈ A, ∑ b ∈ Bs, ∑ d ∈ As b, signedWays P n ((d:ℤ)-c) := by
           calc _ = ∑ b ∈ Bs, ∑ c ∈ A, ∑ d ∈ As b, signedWays P n ((d:ℤ)-c) :=
                  Finset.sum_congr rfl (fun b _ ↦ Finset.sum_comm)
                _ = _ := Finset.sum_comm
       _ ≤ _ := by
           apply Finset.sum_le_sum
           intro c hc
           change _ ≤ ∑ p ∈ P, ∑ q ∈ P, signedWays P n ((a:ℤ)-c-p+q)
           calc _ ≤ ∑ b ∈ Bs, ∑ q ∈ P, signedWays P n ((a:ℤ)-c-(a+b:ℕ)+q) := by
                  apply Finset.sum_le_sum
                  intro b hb
                  have hin {d : ℕ} (hd : d ∈ As b) : b+d ∈ P := by
                    obtain ⟨hdA,hdb⟩ := neighbors_spec hd
                    simpa [Nat.add_comm] using labels d hdA b (neighbors_spec hb).1 hdb
                  have h := translated_sum_le (As b) P b
                    (fun q ↦ signedWays P n ((a:ℤ)-c-(a+b:ℕ)+q)) (fun _ hd ↦ hin hd)
                  calc _ = ∑ d ∈ As b, signedWays P n ((a:ℤ)-c-(a+b:ℕ)+(b+d:ℕ)) := by
                         apply Finset.sum_congr rfl
                         intro d hd
                         congr 1
                         push_cast
                         ring
                       _ ≤ _ := h
                _ ≤ _ := translated_sum_le Bs P a
                  (fun p ↦ ∑ q ∈ P, signedWays P n ((a:ℤ)-c-p+q))
                  (fun b hb ↦ labels a ha b (neighbors_spec hb).1 (neighbors_spec hb).2)

theorem alternating_walk_upper (R : ℕ → ℕ → Prop) (A B P : Finset ℕ)
    (labels : ∀ a ∈ A, ∀ b ∈ B, R a b → a+b ∈ P) (n M : ℕ)
    (bound : ∀ s : ℤ, positiveWays P n s ≤ M) :
    (∑ a ∈ A, alternatingWalks R A B n a) ≤ A.card^2 * P.card^n * M := by
  calc _ ≤ ∑ a ∈ A, ∑ c ∈ A, signedWays P n ((a:ℤ)-c) :=
         Finset.sum_le_sum (fun a ha ↦ walk_bound_by_signed R A B P labels n a ha)
       _ ≤ ∑ _a ∈ A, ∑ _c ∈ A, P.card^n*M :=
         Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun c _ ↦ signed_le_of_positive P n M bound _))
       _ = _ := by simp; ring

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

open scoped Classical

/-- The density of labelled edges is bounded by the maximum atom of an ordered sum of
n+1 labels. Every step is a finite combinatorial count. -/
theorem incidence_moment (R : ℕ → ℕ → Prop) (A B P : Finset ℕ)
    (labels : ∀ a ∈ A, ∀ b ∈ B, R a b → a+b ∈ P) (n M : ℕ)
    (atom : ∀ s : ℤ, positiveWays P (n+1) s ≤ M) :
    let E : ℝ := edgeCount R A B
    let l := E / (4*(A.card:ℝ))
    let r := E / (4*(B.card:ℝ))
    (E/2)*r*(l*r)^n ≤ (A.card^2*P.card^(n+1)*M : ℕ) := by
  dsimp only
  by_cases hA : A.card = 0
  · have az := Finset.card_eq_zero.mp hA
    subst A
    simp [edgeCount]
  by_cases hB : B.card = 0
  · have bz := Finset.card_eq_zero.mp hB
    subst B
    simp [edgeCount,neighbors]
    positivity
  let E : ℝ := edgeCount R A B
  let l := E / (4*(A.card:ℝ))
  let r := E / (4*(B.card:ℝ))
  have a0 : (A.card:ℝ) ≠ 0 := by exact_mod_cast hA
  have b0 : (B.card:ℝ) ≠ 0 := by exact_mod_cast hB
  have e0 : 0 ≤ E := Nat.cast_nonneg _
  have fl : 0 ≤ l := by dsimp [l]; positivity
  have fr : 0 ≤ r := by dsimp [r]; positivity
  have lmul : l * (A.card:ℝ) = E/4 := by dsimp [l]; field_simp
  have rmul : r * (B.card:ℝ) = E/4 := by dsimp [r]; field_simp
  obtain ⟨U,hu,V,hv,hed,degL,degR⟩ := prune_bipartite R A B fl fr
  have half : E/2 ≤ (edgeCount R U V : ℝ) := by
    change E-l*(A.card:ℝ)-r*(B.card:ℝ) ≤ _ at hed
    linarith
  have low := alternating_walk_lower R U V fl fr degL degR n
  have high := alternating_walk_upper R U V P
    (fun a ha b hb hed ↦ labels a (hu ha) b (hv hb) hed) (n+1) M atom
  have card_bound : U.card^2*P.card^(n+1)*M ≤ A.card^2*P.card^(n+1)*M := by
    gcongr
  calc (E/2)*r*(l*r)^n ≤ (edgeCount R U V:ℝ)*r*(l*r)^n := by gcongr
       _ ≤ _ := low
       _ ≤ _ := Nat.cast_le.mpr (high.trans card_bound)

private theorem sum_colored (R : ℕ → ℕ → Prop) (A B : Finset ℕ)
    (color : ℕ → ℕ → ℕ) (K : ℕ)
    (bounded : ∀ a ∈ A, ∀ b ∈ B, R a b → color a b < K) :
    ∑ k ∈ Finset.range K, edgeCount (fun a b ↦ R a b ∧ color a b = k) A B = edgeCount R A B := by
  classical
  simp only [edgeCount,neighbors,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : R a b
  · simp [h,bounded a ha b hb h]
  · simp [h]

/-- Restricting to one digit length costs at most the number of available lengths. -/
theorem homogeneous_edges (R : ℕ → ℕ → Prop) (A B : Finset ℕ)
    (color : ℕ → ℕ → ℕ) {K : ℕ} (hK : 0 < K)
    (bounded : ∀ a ∈ A, ∀ b ∈ B, R a b → color a b < K) :
    ∃ k < K, edgeCount R A B ≤ K * edgeCount (fun a b ↦ R a b ∧ color a b = k) A B := by
  let E (k : ℕ) := edgeCount (fun a b ↦ R a b ∧ color a b = k) A B
  obtain ⟨k,hk,best⟩ := Finset.exists_max_image (Finset.range K) E
    ⟨0,Finset.mem_range.mpr hK⟩
  refine ⟨k,Finset.mem_range.mp hk,?_⟩
  calc edgeCount R A B = ∑ j ∈ Finset.range K, E j := (sum_colored R A B color K bounded).symm
       _ ≤ ∑ _j ∈ Finset.range K, E k := Finset.sum_le_sum best
       _ = _ := by simp [E]

/-- Any uniform count of legal partners in [D,L] gives actual edges between chronological bands. -/
theorem incidence_from_partners (n : ℕ) {D L count : ℕ} (hL : 2 ≤ L)
    (partners : ∀ z ∈ terms n,
      count ≤ ((Finset.Icc D L).filter (fun u ↦ ¬Pal u ∧ Pal (z+u))).card) :
    ∃ A : Finset ℕ, A.card = (band n L).card ∧ (∀ z ∈ A, z ∈ terms n) ∧
      A.card*count ≤ edgeCount (fun z u ↦ Pal (z+u)) A (band n D) := by
  classical
  obtain ⟨A,hc,hA,rows⟩ := predecessor_rows n (D:=D) hL
  refine ⟨A,hc,hA,?_⟩
  calc A.card*count = ∑ _a ∈ A, count := by simp
       _ ≤ _ := by
         apply Finset.sum_le_sum
         intro a ha
         refine (partners a (hA a ha)).trans (Finset.card_le_card ?_)
         intro u hu
         obtain ⟨hi,hp,hed⟩ := Finset.mem_filter.mp hu
         obtain ⟨hd,hl⟩ := Finset.mem_Icc.mp hi
         exact Finset.mem_filter.mpr ⟨rows a ha u hd hl hp hed,hed⟩

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

/-- Integer version of the alternating-walk incidence bound. -/
theorem incidence_power (R : ℕ → ℕ → Prop) (A B P : Finset ℕ)
    (labels : ∀ a ∈ A, ∀ b ∈ B, R a b → a+b ∈ P) (n M : ℕ)
    (atom : ∀ s : ℤ, positiveWays P (n+1) s ≤ M) :
    edgeCount R A B^(2*(n+1)) ≤
      8*16^n*A.card^(n+2)*B.card^(n+1)*(P.card^(n+1)*M) := by
  by_cases ha : A.card = 0
  · have e : A = ∅ := Finset.card_eq_zero.mp ha
    subst A
    simp [edgeCount]
  by_cases hb : B.card = 0
  · have e : B = ∅ := Finset.card_eq_zero.mp hb
    subst B
    simp [edgeCount,neighbors]
  let e : ℝ := edgeCount R A B
  let a : ℝ := A.card
  let b : ℝ := B.card
  have ha' : 0 < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hb' : 0 < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  have h := incidence_moment R A B P labels n M atom
  change (e/2)*(e/(4*b))*((e/(4*a))*(e/(4*b)))^n ≤
    (A.card^2*P.card^(n+1)*M : ℕ) at h
  let T := (16*a*b)^n
  have tpos : 0 < T := by dsimp [T]; positivity
  have lform : (e/(4*a))*(e/(4*b))=e^2/(16*a*b) := by
    field_simp
    ring
  rw [lform,div_pow] at h
  have hg := mul_le_mul_of_nonneg_right h (show 0 ≤ 8*b*T by positivity)
  have lhs : (e/2)*(e/(4*b))*((e^2)^n/T)*(8*b*T) = e^(2*(n+1)) := by
    rw [pow_mul,pow_succ]
    field_simp
    ring
  change (e/2)*(e/(4*b))*((e^2)^n/T)*(8*b*T) ≤ _ at hg
  rw [lhs] at hg
  have fin : e^(2*(n+1)) ≤
      8*16^n*a^(n+2)*b^(n+1)*((P.card:ℝ)^(n+1)*(M:ℝ)) := by
    calc _ ≤ _ := hg
         _ = _ := by
           push_cast
           change a^2 * (P.card:ℝ)^(n+1) * (M:ℝ) * (8*b*(16*a*b)^n) = _
           rw [mul_pow,mul_pow,pow_add a n 2,pow_succ b n]
           ring
  dsimp [e,a,b] at fin
  exact_mod_cast fin

/-- Each annulus grows by the same factor if its tested count is still too small. -/
theorem grow_band_power {a b A u w n : ℕ} (hA : 0 < A)
    (abound : a ≤ A^u) (budget : u+(n+1) ≤ w)
    (transfer : a^n*A^w ≤ b^(n+1)) : a*A ≤ b := by
  have cost : a*A^(n+1) ≤ A^w := by
    calc _ ≤ A^u*A^(n+1) := Nat.mul_le_mul_right _ abound
         _ = A^(u+(n+1)) := (pow_add ..).symm
         _ ≤ _ := Nat.pow_le_pow_right hA budget
  have hpow : (a*A)^(n+1) ≤ b^(n+1) := by
    calc _ = a^n*(a*A^(n+1)) := by rw [mul_pow,pow_succ a n]; ring
         _ ≤ _ := (Nat.mul_le_mul_left _ cost).trans transfer
  exact (Nat.pow_le_pow_iff_left (by omega : n+1 ≠ 0)).mp hpow

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

theorem prefix_card (n : ℕ) : (terms n).toFinset.card = n+1 :=
  (List.toFinset_card_of_nodup (history_nodup _)).trans (history_length n)

theorem band_card_le (n L : ℕ) : (band n L).card ≤ n+1 := by
  rw [← prefix_card]
  exact Finset.card_filter_le ..

/-- The last complete prefix below a cutoff exists, and its next term crosses the cutoff. -/
theorem exists_first_exit {B : ℕ} (hB : 1 < B) :
    ∃ n : ℕ, (∀ z ∈ terms n, z < B) ∧ B ≤ a (n+2) := by
  classical
  let F (i : ℕ) := ∃ z ∈ terms i, B ≤ z
  have ex : ∃ i, F i := by
    refine ⟨B,?_⟩
    by_contra h
    have sub : (terms B).toFinset ⊆ Finset.range B := by
      intro z hz
      apply Finset.mem_range.mpr
      exact lt_of_not_ge (fun hge ↦ h ⟨z,List.mem_toFinset.mp hz,hge⟩)
    have cc := Finset.card_le_card sub
    rw [prefix_card,Finset.card_range] at cc
    omega
  have hx := Nat.find_spec ex
  have hpos : Nat.find ex ≠ 0 := by
    rintro he
    rw [he] at hx
    obtain ⟨z,hz,hval⟩ := hx
    have hone : z = 1 := by simpa [terms] using hz
    omega
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have old : ∀ z ∈ terms n, z < B := by
    intro z hz
    exact lt_of_not_ge (fun hge ↦ Nat.find_min ex (by omega : n < Nat.find ex) ⟨z,hz,hge⟩)
  refine ⟨n,old,?_⟩
  rw [he] at hx
  obtain ⟨z,hz,hval⟩ := hx
  rcases List.mem_append.mp hz with hn | hn
  · exact ((old z hn).not_ge hval).elim
  · have hh := List.mem_singleton.mp hn
    simpa only [hh,index_of_next] using hval

/-- A fixed factor of growth in successive bands forces the large target within N steps. -/
theorem iterated_growth {N A cutoff : ℕ} (s : ℕ → ℕ) (s0 : 1 ≤ s 0)
    (grow : ∀ j < N, s j ≤ cutoff → s j*A ≤ s (j+1)) (large : cutoff < A^N) :
    ∃ j ≤ N, cutoff < s j := by
  by_contra! hn
  have step : ∀ j ≤ N, A^j ≤ s j := by
    intro j
    induction j with
    | zero => simp [s0]
    | succ j ih =>
      intro hj
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans
        (grow j (by omega) (hn j (by omega)))
  exact large.not_ge ((step N le_rfl).trans (hn N le_rfl))

/-- Integer cancellation for a moment bound and an observed edge lower bound. The
integer exponents are chosen so neither subtraction nor division is needed. -/
theorem normalize_transfer {a b A c e w n : ℕ} (hA : 0 < A) (ha : 0 < a)
    (inc : (a*A^c)^(2*(n+1)) ≤ 8*16^n*a^(n+2)*b^(n+1)*A^e)
    (small : 8*16^n ≤ A) (budget : e+1+w ≤ c*(2*(n+1))) :
    a^n*A^w ≤ b^(n+1) := by
  let f := a^(n+2)*A^(e+1)
  have fp : 0 < f := by dsimp [f]; positivity
  apply Nat.le_of_mul_le_mul_left _ fp
  calc f*(a^n*A^w) = a^(n+2+n)*A^(e+1+w) := by dsimp [f]; rw [pow_add a, pow_add A]; ring
       _ ≤ a^(2*(n+1))*A^(c*(2*(n+1))) := by
         have heq : n+2+n=2*(n+1) := by omega
         rw [heq]
         exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA budget)
       _ = (a*A^c)^(2*(n+1)) := by rw [mul_pow,pow_mul A]
       _ ≤ _ := inc
       _ ≤ A*a^(n+2)*b^(n+1)*A^e := by gcongr
       _ = f*b^(n+1) := by dsimp [f]; rw [pow_succ]; ring

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

open scoped Classical

private theorem pow_base {k m : ℕ} (hm : 1 ≤ m) : k ≤ k*(2*m) := by
  have := Nat.mul_le_mul_left k (show 1 ≤ 2*m by omega)
  simpa using this

/-- At every fixed decimal distance s below a sufficiently large even exponent,
each actual predecessor has enough legal partners to pay for one band transition. -/
theorem decade_partners {k m s z : ℕ} (hm : 1 ≤ m) (five : 5 ≤ s) (room : s+4 ≤ k)
    (hz : 0<z) (bound : z<10^(k*(2*m))) :
    (10^k)^(m-1) ≤ ((Finset.Icc (10^(k*(2*m)-s)) (100000*10^(k*(2*m)-s))).filter
      (fun u ↦ ¬Pal u ∧ Pal (z+u))).card := by
  let K := k*(2*m)
  let B := (10:ℕ)^K
  let H := (10:ℕ)^(k*m)
  have kp : k ≤ K := pow_base hm
  have hp : 0<H := by positivity
  have sq : B=H^2 := by dsimp [B,H,K]; rw [← pow_mul]; congr 1; ring
  have sr : Nat.sqrt (10*(2*B)) ≤ 5*H := by
    have v : 10*(2*B) ≤ (5*H)^2 := by rw [sq]; nlinarith
    simpa using Nat.sqrt_le_sqrt v
  have radius : 2*Nat.sqrt (10*(2*B))+1 ≤ 11*H := by omega
  have rr : 100000*10^(K-s) ≤ B := by
    change 10^5*10^(K-s) ≤ 10^K
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply many_legal_partners (X:=2*B) hz
  · change z<B at bound
    change z+100000*10^(K-s) ≤ 2*B
    omega
  · let N := ((10:ℕ)^k)^(m-1)
    have en : k*(m-1)+k = k*m := by
      conv_rhs => rw [show m=(m-1)+1 by omega]
      ring
    have pair : K=k*m+k*m := by dsimp [K]; ring
    have expo : k*(m-1)+k*m+4 ≤ K-s := by omega
    have room' : N*H*10000 ≤ 10^(K-s) := by
      change (10^k)^(m-1)*10^(k*m)*10^4 ≤ 10^(K-s)
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) expo
    calc (11*N)*(2*Nat.sqrt (10*(2*B))+1) ≤ (11*N)*(11*H) := Nat.mul_le_mul_left _ radius
         _ ≤ N*H*10000 := by nlinarith
         _ ≤ _ := room'

private theorem polynomial_le_pow (k : ℕ) (h : 1 ≤ k) : k^2+2 ≤ 10^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 10 j]
    nlinarith only [ih, Nat.mul_le_mul_left j hj]

theorem num_lengths_le {M k : ℕ} (hk : 1 ≤ k) (hm : M ≤ k) : k*M+2 ≤ 10^k := by
  have vv := Nat.mul_le_mul_left k hm
  nlinarith only [vv,polynomial_le_pow k hk]

def level (k m j : ℕ) := (10:ℕ)^(k*(2*m)-5*(j+2))

theorem level_link {k m j : ℕ} (hm : 1 ≤ m) (room : 5*(j+3) ≤ k) :
    100000*level k m (j+1) = level k m j := by
  change 10^5 * 10^(k*(2*m)-5*(j+1+2)) = 10^(k*(2*m)-5*(j+2))
  rw [←pow_add]
  congr 1
  have := pow_base (k:=k) hm
  omega

theorem level_ge_two {k m j : ℕ} (hm : 1 ≤ m) (room : 5*(j+2)+1 ≤ k) :
    2 ≤ level k m j := by
  have base := pow_base (k:=k) hm
  have e : 1 ≤ k*(2*m)-5*(j+2) := by omega
  exact (by decide : 2 ≤ 10^1).trans (Nat.pow_le_pow_right (by decide) e)

theorem level_partner_count {k m j z : ℕ} (hm : 1 ≤ m) (room : 5*(j+3)+4 ≤ k)
    (hz : 0<z) (bound : z<10^(k*(2*m))) :
    (10^k)^(m-1) ≤ ((Finset.Icc (level k m (j+1)) (level k m j)).filter
      (fun u ↦ ¬Pal u ∧ Pal (z+u))).card := by
  rw [← level_link (k:=k) (j:=j) hm (by omega)]
  exact decade_partners (s:=5*(j+1+2)) hm (by omega) (by omega) hz bound

theorem seed_band_positive {k m n : ℕ} (hm : 1 ≤ m) (room : 14 ≤ k)
    (prior : ∀ z∈terms n, z<10^(k*(2*m))) (exit : 10^(k*(2*m)) ≤ a (n+2)) :
    1 ≤ (band n (level k m 0)).card := by
  classical
  let z := a (n+1)
  have zp : 0<z := by rw [show z = (terms n).getLastD 0 from index_of_endpoint n]; exact endpoint_pos _
  have zm : z∈terms n := by
    cases n with
    | zero => decide
    | succ n => change a (n+2)∈terms (n+1); rw [index_of_next]; simp [terms]
  let D := level k m 0
  have count := decade_partners (s:=10) hm (by decide) room zp (prior z zm)
  change (10^k)^(m-1) ≤ ((Finset.Icc D (100000*D)).filter _).card at count
  have nonempty : ((Finset.Icc D (100000*D)).filter (fun u ↦ ¬Pal u ∧ Pal (z+u))).Nonempty :=
    Finset.card_pos.mp ((by positivity : 0<(10^k)^(m-1)).trans_le count)
  obtain ⟨u,hu⟩ := nonempty
  obtain ⟨ub,hp,he⟩ := Finset.mem_filter.mp hu
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ub
  have kk := pow_base (k:=k) hm
  have top : 100000*D<10^(k*(2*m)) := by
    change 10^5*10^(k*(2*m)-10)<10^(k*(2*m))
    rw [←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have bound : u<a (n+2) := (hi.trans_lt top).trans_le exit
  exact Finset.card_pos.mpr ⟨u, first_exit_row (X:=u) bound lo le_rfl hp he⟩

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

open scoped Classical

/-- The exact whole-prefix expansion from one decimal band to the next, with the
common labelled-edge moment budget supplied separately for each digit length. -/
theorem band_growth {k m j n v e u : ℕ} (hm : 2 ≤ m) (space : 5*(j+3)+4 ≤ k)
    (colors : k*(2*m)+2 ≤ 10^k) (small : 8*16^v ≤ 10^k)
    (exps : e+1+(u+(v+1)) ≤ (m-2)*(2*(v+1)))
    (mom : ∀ (P : Finset ℕ) l, l ≤ k*(2*m)+1 →
      (∀ p∈P, Pal p ∧ (Nat.digits 10 p).length=l) →
      ∃ W, (∀ s : ℤ, positiveWays P (v+1) s ≤ W) ∧ P.card^(v+1)*W ≤ (10^k)^e)
    (prior : ∀ z∈terms n, z<10^(k*(2*m)))
    (under : (band n (level k m j)).card ≤ (10^k)^u) :
    (band n (level k m j)).card*10^k ≤ (band n (level k m (j+1))).card := by
  classical
  let A := (10:ℕ)^k
  let K := k*(2*m)
  let B := (10:ℕ)^K
  let T := band n (level k m (j+1))
  let s := (band n (level k m j)).card
  have ap : 0<A := by positivity
  by_cases sn : s=0
  · change s*A ≤ _
    simp [sn]
  have sp : 0<s := by omega
  have positive {z} (hz : z∈terms n) : 0<z := by
    obtain ⟨i,_,rfl⟩ := index_in_history hz
    rw [index_of_endpoint]
    exact endpoint_pos _
  have high : 2 ≤ level k m j := level_ge_two (by omega) (by omega)
  obtain ⟨S,sc,inS,edges⟩ := incidence_from_partners n high
    (fun z hz ↦ level_partner_count (j:=j) (by omega) space (positive hz) (prior z hz))
  let tag (a b : ℕ) := (Nat.digits 10 (a+b)).length
  have bound {z b} (hz : z∈S) (hb : b∈T) : z+b<2*B := by
    have old := prior z (inS z hz)
    have oldb := prior b (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
    change z<B at old
    change b<B at oldb
    omega
  have colors_ok (z) (hz : z∈S) (b) (hb : b∈T) (_ : Pal (z+b)) : tag z b<K+2 := by
    have hi := bound hz hb
    have pu : z+b<10^(K+1) := by rw [pow_succ']; change z+b<10*B; omega
    have len := (Nat.digits_length_le_iff (by decide : 1<10) (z+b)).2 pu
    change (Nat.digits 10 (z+b)).length<K+2
    omega
  obtain ⟨l,hl,lower⟩ := homogeneous_edges (fun z b ↦ Pal (z+b)) S T tag
    (by omega : 0<K+2) colors_ok
  let R (z b : ℕ) := Pal (z+b) ∧ tag z b=l
  let E := edgeCount R S T
  have half : s*A^(m-2) ≤ E := by
    have low : s*A^(m-1) ≤ (K+2)*E := (sc ▸ edges).trans lower
    have cost : (K+2)*E ≤ A*E := Nat.mul_le_mul_right _ colors
    have plus : m-1=(m-2)+1 := by omega
    rw [plus,pow_succ] at low
    have hh : (s*A^(m-2))*A ≤ E*A := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using low.trans cost
    exact Nat.le_of_mul_le_mul_right hh ap
  let P := (Finset.range (2*B)).filter (fun x ↦ Pal x ∧ (Nat.digits 10 x).length=l)
  have valid (p) (hp : p∈P) := (Finset.mem_filter.mp hp).2
  obtain ⟨W,atoms,mcap⟩ := mom P l (by change l ≤ K+1; omega) valid
  have labels (z) (hz : z∈S) (b) (hb : b∈T) (hr : R z b) : z+b∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bound hz hb),hr⟩
  have inc := incidence_power R S T P labels v W atoms
  change E^(2*(v+1)) ≤ _ at inc
  change S.card=s at sc
  rw [sc] at inc
  have fromGraph : (s*A^(m-2))^(2*(v+1)) ≤ 8*16^v*s^(v+2)*T.card^(v+1)*A^e :=
    ((Nat.pow_le_pow_left half _).trans inc).trans (Nat.mul_le_mul_left _ mcap)
  exact grow_band_power (n:=v) (w:=u+(v+1)) ap under le_rfl
    (normalize_transfer ap sp fromGraph small exps)

/-- For a multiple-of-2m digit length, growth in M bands produces the long actual
prefix with no term outside the cutoff. -/
theorem long_decade_multiple {k m v e u : ℕ} (hm : 2 ≤ m) (space : 5*(2*m+3)+4 ≤ k)
    (colors : k*(2*m)+2 ≤ 10^k) (small : 8*16^v ≤ 10^k)
    (exps : e+1+(u+(v+1)) ≤ (m-2)*(2*(v+1))) (target : u<2*m)
    (mom : ∀ (P : Finset ℕ) l, l ≤ k*(2*m)+1 →
      (∀ p∈P, Pal p ∧ (Nat.digits 10 p).length=l) →
      ∃ W, (∀ s : ℤ, positiveWays P (v+1) s ≤ W) ∧ P.card^(v+1)*W ≤ (10^k)^e) :
    ∃ n, (∀ z∈terms n, z<10^(k*(2*m))) ∧ (10^k)^u ≤ n+1 := by
  have base : 1<(10:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  have bm : 1<(10:ℕ)^(k*(2*m)) := by rw [pow_mul]; exact one_lt_pow₀ base (by omega)
  obtain ⟨n,prior,exit⟩ := exists_first_exit bm
  let s (j) := (band n (level k m j)).card
  have seed : 1 ≤ s 0 := seed_band_positive (by omega) (by omega) prior exit
  have step (j) (hj : j<2*m) (lo : s j ≤ (10^k)^u) : s j*10^k ≤ s (j+1) :=
    band_growth hm (by omega) colors small exps mom prior lo
  obtain ⟨j,_,large⟩ := iterated_growth s seed step (Nat.pow_lt_pow_right base target)
  exact ⟨n,prior,large.le.trans (band_card_le ..)⟩

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace BlockCompression

open scoped BigOperators

/-- A label fixes the inactive trials and forgets the word in the first active trial. -/
def Label (U B : Type) : ℕ → Type
  | 0 => Unit
  | g+1 => (Fin g → U) ⊕ (B × Label U B g)

instance labelsFinite (U B : Type) [Fintype U] [Fintype B] :
    (g : ℕ) → Fintype (Label U B g)
  | 0 => inferInstanceAs (Fintype Unit)
  | g+1 => by
    letI := labelsFinite U B g
    exact inferInstanceAs (Fintype ((Fin g → U) ⊕ (B × Label U B g)))

def count (m bad : ℕ) : ℕ → ℕ
  | 0 => 1
  | g+1 => m^g + bad * count m bad g

theorem card_label (U B : Type) [Fintype U] [Fintype B] (g : ℕ) :
    Fintype.card (Label U B g) = count (Fintype.card U) (Fintype.card B) g := by
  induction g with
  | zero =>
    change Fintype.card Unit = 1
    decide
  | succ g ih =>
    change Fintype.card ((Fin g → U) ⊕ (B × Label U B g)) = _
    simp [count, ih]

variable {U W : Type} (enc : W ↪ U)

abbrev Bad := {u : U // u ∉ Set.range enc}

noncomputable def split (w₀ : W) : (g : ℕ) → (Fin g → U) → Label U (Bad enc) g × W
  | 0, _ => ((), w₀)
  | g+1, f => by
    classical
    exact if h : f 0 ∈ Set.range enc then (.inl (Fin.tail f), h.choose)
      else let p := split w₀ g (Fin.tail f); (.inr (⟨f 0, h⟩, p.1), p.2)

def restore : (g : ℕ) → Label U (Bad enc) g → W → (Fin g → U)
  | 0, _, _ => Fin.elim0
  | _+1, .inl tail, w => Fin.cons (enc w) tail
  | g+1, .inr (head, code), w => Fin.cons head.1 (restore g code w)

theorem restore_split (w₀ : W) (g : ℕ) (f : Fin g → U) :
    restore enc g (split enc w₀ g f).1 (split enc w₀ g f).2 = f := by
  classical
  induction g with
  | zero => exact Subsingleton.elim _ _
  | succ g ih =>
    by_cases h : f 0 ∈ Set.range enc
    · simpa only [split, dif_pos h, restore, h.choose_spec] using Fin.cons_self_tail f
    · simpa only [split, dif_neg h, restore, ih (Fin.tail f)] using Fin.cons_self_tail f

variable (atom : U → ℤ) (free : W → ℤ) (base : ℤ)

def offset (w₀ : W) : (g : ℕ) → Label U (Bad enc) g → ℤ
  | 0, _ => -free w₀
  | _+1, .inl tail => base + ∑ v, atom (tail v)
  | g+1, .inr (head, code) => atom head.1 + offset w₀ g code

theorem split_sum (spec : ∀ w, atom (enc w) = base + free w)
    (w₀ : W) (g : ℕ) (f : Fin g → U) :
    (∑ t, atom (f t)) = offset enc atom free base w₀ g (split enc w₀ g f).1
      + free (split enc w₀ g f).2 := by
  classical
  induction g with
  | zero => simp [split, offset]
  | succ g ih =>
    rw [Fin.sum_univ_succ]
    by_cases h : f 0 ∈ Set.range enc
    · simp only [split, dif_pos h, offset]
      have he := spec h.choose
      rw [h.choose_spec] at he
      change atom (f 0) + (∑ i, atom (Fin.tail f i)) = _
      omega
    · simp only [split, dif_neg h, offset]
      have he := ih (Fin.tail f)
      change atom (f 0) + (∑ i, atom (Fin.tail f i)) = _
      omega

/-- Fixing the total removes the free word in every block simultaneously. -/
theorem fiber_card {I U W : Type} [Fintype I] [Fintype U] [Fintype W] [DecidableEq I] [DecidableEq U]
    (g : ℕ) (enc : I → W ↪ U) (w₀ : W) (atom : I → U → ℤ) (free : I → W → ℤ)
    (base : I → ℤ) (spec : ∀ i w, atom i (enc i w) = base i + free i w)
    (unique : Function.Injective (fun words : I → W => ∑ i, free i (words i)))
    (value : ℤ) :
    ((Finset.univ : Finset (I → Fin g → U)).filter
      (fun f => (∑ i, ∑ j, atom i (f i j)) = value)).card ≤
      count (Fintype.card U) (Fintype.card U - Fintype.card W) g ^ Fintype.card I := by
  classical
  let key (f : I → Fin g → U) (i : I) := (split (enc i) w₀ g (f i)).1
  let word (f : I → Fin g → U) (i : I) := (split (enc i) w₀ g (f i)).2
  have decomp (f : I → Fin g → U) :
      (∑ i, ∑ j, atom i (f i j)) =
      (∑ i, offset (enc i) (atom i) (free i) (base i) w₀ g (key f i)) +
      ∑ i, free i (word f i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ split_sum (enc i) _ _ _ (spec i) _ _ _
  have bound : ((Finset.univ : Finset (I → Fin g → U)).filter
      (fun f => (∑ i, ∑ j, atom i (f i j)) = value)).card ≤
      Fintype.card (∀ i, Label U (Bad (enc i)) g) := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn key (fun _ _ ↦ Finset.mem_univ _)
    intro f hf h hh he
    have ef := (Finset.mem_filter.mp hf).2
    have eh := (Finset.mem_filter.mp hh).2
    rw [decomp f, he] at ef
    rw [decomp h] at eh
    have hw : word f = word h := by
      apply unique
      change (∑ i, free i (word f i)) = ∑ i, free i (word h i)
      omega
    funext i
    rw [← restore_split (enc i) w₀ g (f i), ← restore_split (enc i) w₀ g (h i)]
    change restore _ _ (key f i) (word f i) = restore _ _ (key h i) (word h i)
    rw [he,hw]
  have bb (i : I) : Fintype.card (Bad (enc i)) = Fintype.card U - Fintype.card W := by
    change Fintype.card ((Set.range (enc i))ᶜ : Set U) = _
    rw [Fintype.card_compl_set,Fintype.card_range]
  exact bound.trans_eq (by simp [Fintype.card_pi, card_label, bb])

/-- Count the first successful trial exactly, including the all-failure class. -/
theorem count_identity {m q : ℕ} (hq : q ≤ m) (g : ℕ) :
    q * count m (m-q) g + (m-q)^g = m^g + q*(m-q)^g := by
  induction g with
  | zero => simp [count, Nat.add_comm]
  | succ g ih =>
    have hm := Nat.sub_add_cancel hq
    simp only [count, pow_succ]
    nlinarith only [congrArg (fun a : ℕ => a * (m-q)) ih,
      congrArg (fun a : ℕ => a * m^g) hm]

private theorem two_binomial_terms (d q g : ℕ) :
    d^(g+1) + (g+1)*q*d^g ≤ (d+q)^(g+1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h := Nat.mul_le_mul_right (d+q) ih
    rw [pow_succ (d+q)] at h ⊢
    simp only [pow_succ] at h ⊢
    nlinarith only [h, Nat.zero_le ((g+1)*q^2*d^g)]

/-- The explicit group count suffices to leave at most two labels per word's
worth of raw configurations. -/
theorem twice_bound {m q : ℕ} (hq : q ≤ m) :
    q * count m (m-q) (m-q+1) ≤ 2 * m^(m-q+1) := by
  let d := m-q
  have e : d+q=m := Nat.sub_add_cancel hq
  have h := two_binomial_terms d q d
  rw [e] at h
  have target : q*d^(d+1) ≤ m^(d+1) := by
    rw [pow_succ d] at h ⊢
    calc
      q * (d^d*d) = d*q*d^d := by ring
      _ ≤ (d+1)*q*d^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ ≤ _ := (Nat.le_add_left _ _).trans h
  have ident := count_identity hq (d+1)
  change q * count m (m-q) (d+1) ≤ 2 * m^(d+1)
  dsimp only [d] at target ident ⊢
  omega

end BlockCompression

end

section

namespace PalindromeMoment

open Finset

abbrev Digit := Fin 10
abbrev Word (n : ℕ) := Fin n → Digit
abbrev Label (n : ℕ) := Word n × Word n
abbrev Raw (n : ℕ) := Fin 60 → Word (n+1)

def pairWeight (k i : ℕ) : ℤ := 10^i+10^(k-1-i)

def atom {n : ℕ} (k s : ℕ) (p : Raw n) : ℤ :=
  ∑ i : Fin (n+1), (∑ a : Fin 60, ((p a i).val : ℤ))*pairWeight k (s+i.val)

def base (k s n : ℕ) : ℤ := ∑ i : Fin (n+1), 180*pairWeight k (s+i.val)

def free {n : ℕ} (k s : ℕ) (u : Label n) : ℤ :=
  99*∑ j : Fin n, (((u.1 j).val:ℤ)*10^(s+j.val)+((u.2 j).val:ℤ)*10^(k-2-(s+j.val)))

private def complement (a : Digit) : Digit := ⟨9-a.val,by omega⟩

private def slot (lp lh rp rh : Digit) (a : Fin 60) : Digit :=
  if a.val<10 then lp else if a.val<20 then rh
  else if a.val=20 then complement lh else if a.val=21 then complement rp
  else if a.val<40 then 9 else 0

def selected {n : ℕ} (u : Label n) : Raw n :=
  fun a i ↦ slot (Fin.cons (α:=fun _ ↦ Digit) 0 u.1 i) (Fin.snoc (α:=fun _ ↦ Digit) u.1 0 i)
    (Fin.cons (α:=fun _ ↦ Digit) 0 u.2 i) (Fin.snoc (α:=fun _ ↦ Digit) u.2 0 i) a

theorem selected_injective (n : ℕ) : Function.Injective (@selected n) := by
  intro u v h
  apply Prod.ext
  · funext i
    have eq := congrFun (congrFun h (0:Fin 60)) i.succ
    simpa [selected,slot] using eq
  · funext i
    have eq := congrFun (congrFun h (10:Fin 60)) i.castSucc
    simpa [selected,slot] using eq

def encoding (n : ℕ) : Label n ↪ Raw n := ⟨selected,selected_injective n⟩

theorem label_card (n : ℕ) : Fintype.card (Label n)=10^(2*n) := by
  simp [Label,Word,Digit, two_mul,pow_add]

theorem raw_card (n : ℕ) : Fintype.card (Raw n)=10^(60*(n+1)) := by
  simp [Raw,Word,Digit,←pow_mul,Nat.mul_comm 60]

private theorem slot_total (lp lh rp rh : Digit) :
    ∑ a : Fin 60, ((slot lp lh rp rh a).val:ℤ) =
      180+10*lp.val-lh.val+10*rh.val-rp.val := by
  have cl : 9-lh.val+lh.val=9 := Nat.sub_add_cancel (by have := lh.isLt; omega)
  have cr : 9-rp.val+rp.val=9 := Nat.sub_add_cancel (by have := rp.isLt; omega)
  norm_num [Fin.sum_univ_succ,slot,complement]
  omega

private theorem before_sum {n : ℕ} (u : Word n) (f : Fin (n+1) → ℤ) :
    (∑ i : Fin (n+1), ((Fin.cons (α:=fun _ ↦ Digit) 0 u i).val:ℤ)*f i)=∑ j : Fin n, (u j).val*f j.succ := by
  rw [Fin.sum_univ_succ]
  simp

private theorem here_sum {n : ℕ} (u : Word n) (f : Fin (n+1) → ℤ) :
    (∑ i : Fin (n+1), ((Fin.snoc (α:=fun _ ↦ Digit) u 0 i).val:ℤ)*f i)=∑ j : Fin n, (u j).val*f j.castSucc := by
  rw [Fin.sum_univ_castSucc]
  simp

private theorem low_identity {k i : ℕ} (hi : i+2≤k) :
    10*pairWeight k (i+1)-pairWeight k i=99*(10:ℤ)^i := by
  have a : k-1-i=(k-2-i)+1 := by omega
  have b : k-1-(i+1)=k-2-i := by omega
  rw [pairWeight,pairWeight,a,b,pow_succ 10 i,pow_succ 10 (k-2-i)]
  ring

private theorem high_identity {k i : ℕ} (hi : i+2≤k) :
    10*pairWeight k i-pairWeight k (i+1)=99*(10:ℤ)^(k-2-i) := by
  have a : k-1-i=(k-2-i)+1 := by omega
  have b : k-1-(i+1)=k-2-i := by omega
  rw [pairWeight,pairWeight,a,b,pow_succ 10 i,pow_succ 10 (k-2-i)]
  ring

/-- A choice of two independent words controls a low and a high digit at
each adjacent pair of reflected positions. -/
theorem packet_identity {n k s : ℕ} (room : s+n+1≤k) (u : Label n) :
    atom k s (encoding n u)=base k s n+free k s u := by
  let f (i : Fin (n+1)) := pairWeight k (s+i.val)
  let leftP (i : Fin (n+1)) : ℤ := (Fin.cons (α:=fun _ ↦ Digit) 0 u.1 i).val
  let leftH (i : Fin (n+1)) : ℤ := (Fin.snoc (α:=fun _ ↦ Digit) u.1 0 i).val
  let rightP (i : Fin (n+1)) : ℤ := (Fin.cons (α:=fun _ ↦ Digit) 0 u.2 i).val
  let rightH (i : Fin (n+1)) : ℤ := (Fin.snoc (α:=fun _ ↦ Digit) u.2 0 i).val
  have form : atom k s (encoding n u)=
      (∑ i,180*f i)+10*(∑ i,leftP i*f i)-(∑ i,leftH i*f i)+
      10*(∑ i,rightH i*f i)-(∑ i,rightP i*f i) := by
    simp only [atom,encoding,Function.Embedding.coeFn_mk,selected,slot_total,
      Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f,leftP,leftH,rightP,rightH]
    ring
  change _=base k s n+free k s u
  rw [form,before_sum u.1 f,here_sum u.1 f,here_sum u.2 f,before_sum u.2 f]
  change base k s n + _ - _ + _ - _ = base k s n + _
  rw [show ∀ a b c d e : ℤ, a+b-c+d-e=a+(b-c+d-e) by intros; ring]
  congr 1
  simp only [free,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have room' : (s+i.val)+2≤k := by have := i.isLt; omega
  have low := low_identity room'
  have high := high_identity room'
  change 10*((u.1 i).val*pairWeight k (s+(i.val+1))) -
      (u.1 i).val*pairWeight k (s+i.val)+10*((u.2 i).val*pairWeight k (s+i.val))-
      (u.2 i).val*pairWeight k (s+(i.val+1))=_
  rw [←Nat.add_assoc]
  linear_combination (u.1 i).val*low + (u.2 i).val*high


private def number {k : ℕ} (w : Word k) : ℕ := ∑ i : Fin k, (w i).val*10^i.val

private theorem number_succ {k : ℕ} (w : Word (k+1)) :
    number w=(w 0).val+10*number (fun j : Fin k ↦ w j.succ) := by
  simp only [number,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,
    pow_succ,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem number_injective (k : ℕ) : Function.Injective (@number k) := by
  induction k with
  | zero => intro u v _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro u v h
    rw [number_succ u,number_succ v] at h
    have ab : u 0=v 0 := Fin.ext (by have := (u 0).isLt; have := (v 0).isLt; omega)
    have ss : (fun i : Fin k ↦ u i.succ)=(fun i : Fin k ↦ v i.succ) := by
      apply ih
      rw [ab] at h
      omega
    funext i
    exact Fin.cases ab (fun j ↦ congrFun ss j) i

private theorem sum_at_positions_injective {I : Type*} [Fintype I] {k : ℕ}
    (pos : I ↪ Fin k) : Function.Injective
      (fun w : I → Digit ↦ ∑ i, (w i).val*(10:ℕ)^(pos i).val) := by
  classical
  let fill (w : I → Digit) (j : Fin k) : Digit :=
    if h : ∃ i, pos i=j then w h.choose else 0
  have at_pos (w : I → Digit) (i : I) : fill w (pos i)=w i := by
    have h : ∃ j, pos j=pos i := ⟨i,rfl⟩
    simp only [fill,dif_pos h,pos.injective h.choose_spec]
  have value (w : I → Digit) : number (fill w)=∑ i, (w i).val*10^(pos i).val := by
    change ∑ j : Fin k, (fill w j).val*10^j.val=_
    calc
      _ = ∑ j ∈ (Finset.univ.map pos), (fill w j).val*10^j.val := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have no : ¬ ∃ i, pos i=j := by simpa only [Finset.mem_map,Finset.mem_univ,true_and] using hj
        simp [fill,no]
      _ = _ := by rw [Finset.sum_map]; simp only [at_pos]
  intro u v h
  have eq := number_injective k ((value u).trans (h.trans (value v).symm))
  funext i
  simpa only [at_pos] using congrFun eq (pos i)

private def addr {b n : ℕ} (p : Fin b × Fin n) : ℕ := (n+1)*p.1.val+p.2.val

private theorem address_injective (b n : ℕ) : Function.Injective (@addr b n) := by
  rintro ⟨a,x⟩ ⟨c,y⟩ h
  have recov (v : Fin b) (j : Fin n) : addr (v,j)/(n+1)=v.val := by
    rw [addr,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by have := j.isLt; omega),Nat.add_zero]
  have eh := congrArg (fun t : ℕ ↦ t/(n+1)) h
  rw [recov,recov] at eh
  have ev : a=c := Fin.ext eh
  subst c
  have ej : x=y := Fin.ext (by apply Nat.add_left_cancel; exact h)
  subst y
  rfl

/-- Starts at position one leave the two outermost digits free to satisfy
the canonical leading-digit convention. -/
def start (n : ℕ) (i : ℕ) := 1+(n+1)*i

/-- The selected portions of all active blocks occupy different base-ten positions. -/
theorem free_sum_injective {b n k : ℕ} (room : 2*(1+(n+1)*b)≤k) :
    Function.Injective (fun words : Fin b → Label n ↦
      ∑ i : Fin b, free k (start n i.val) (words i)) := by
  classical
  let half := 1+(n+1)*b
  have inside (p : Fin b × Fin n) : 1+addr p+1<half := by
    have v := Nat.mul_le_mul_left (n+1) p.1.isLt
    have w := p.2.isLt
    change (n+1)*(p.1.val+1)≤(n+1)*b at v
    rw [Nat.mul_add,Nat.mul_one] at v
    dsimp [addr,half]
    omega
  let left (p : Fin b × Fin n) : Fin k := ⟨1+addr p, by have := inside p; change 2*half≤k at room; omega⟩
  let right (p : Fin b × Fin n) : Fin k := ⟨k-2-(1+addr p),by have := inside p; change 2*half≤k at room; omega⟩
  let pos : ((Fin b × Fin n) ⊕ (Fin b × Fin n)) ↪ Fin k := {
    toFun := Sum.elim left right
    inj' := by
      rintro (a|a) (c|c) eh <;> have ev := congrArg Fin.val eh
      · apply congrArg Sum.inl
        apply address_injective
        change 1+addr a=1+addr c at ev
        omega
      · have ha := inside a; have hc := inside c
        change 1+addr a=k-2-(1+addr c) at ev
        change 2*half≤k at room
        omega
      · have ha := inside a; have hc := inside c
        change k-2-(1+addr a)=1+addr c at ev
        change 2*half≤k at room
        omega
      · apply congrArg Sum.inr
        apply address_injective
        have ha := inside a; have hc := inside c
        change k-2-(1+addr a)=k-2-(1+addr c) at ev
        change 2*half≤k at room
        omega }
  let dig (w : Fin b → Label n) : (Fin b × Fin n) ⊕ (Fin b × Fin n) → Digit :=
    Sum.elim (fun p ↦ (w p.1).1 p.2) (fun p ↦ (w p.1).2 p.2)
  have identity (w : Fin b → Label n) :
      ∑ i : Fin b, free k (start n i.val) (w i) =
        99*((∑ i, (dig w i).val*10^(pos i).val : ℕ):ℤ) := by
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,dig,Sum.elim_inl,Sum.elim_inr,
      Function.Embedding.coeFn_mk,pos,left,right,addr,start,free,
      Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    simp only [Finset.sum_add_distrib,Finset.mul_sum,←Nat.add_assoc,mul_add]
  intro u v he
  dsimp only at he
  rw [identity u,identity v] at he
  have he' : (∑ i, (dig u i).val*10^(pos i).val : ℕ) = ∑ i, (dig v i).val*10^(pos i).val := by omega
  have same := sum_at_positions_injective pos he'
  funext i
  apply Prod.ext <;> funext j
  · exact congrFun same (.inl (i,j))
  · exact congrFun same (.inr (i,j))


def trials (n : ℕ) := 10^(60*(n+1)) - 10^(2*n) + 1

def fiber (b n k g : ℕ) (v : ℤ) : Finset (Fin b → Fin g → Raw n) :=
  Finset.univ.filter (fun f ↦ (∑ i, ∑ j, atom k (start n i.val) (f i j)) = v)

/-- At a fixed sum, the integer cardinality bound saves almost two digits
for each one of the n+1 reflected digit coordinates in each block. -/
theorem digit_fiber {b n k : ℕ} (nPos : 0<n) (room : 2*(1+(n+1)*b)≤k) (v : ℤ) :
    (fiber b n k (trials n) v).card*10^((2*n-1)*b) ≤ ((10^(60*(n+1))) ^ trials n)^b := by
  classical
  let m := (10:ℕ)^(60*(n+1))
  let q := (10:ℕ)^(2*n)
  let g := trials n
  have qm : q ≤ m := Nat.pow_le_pow_right (by decide) (by omega)
  have first := BlockCompression.fiber_card (I:=Fin b) g (fun _ ↦ encoding n)
    ((0,0):Label n) (fun i ↦ atom k (start n i.val)) (fun i ↦ free k (start n i.val))
    (fun i ↦ base k (start n i.val) n)
    (fun i w ↦ packet_identity (by
      have h := Nat.mul_le_mul_left (n+1) i.isLt
      change (n+1)*(i.val+1)≤(n+1)*b at h
      rw [Nat.mul_add,Nat.mul_one] at h
      dsimp [start]; omega) w) (free_sum_injective room) v
  rw [raw_card,label_card,Fintype.card_fin] at first
  have hcount : (fiber b n k g v).card≤(BlockCompression.count m (m-q) g)^b := first
  have mul := BlockCompression.twice_bound qm
  change q*BlockCompression.count m (m-q) g≤2*m^g at mul
  have qpow : q=10^(2*n-1)*10 := by
    change 10^(2*n)=_
    rw [←pow_succ,show 2*n-1+1=2*n by omega]
  have small : BlockCompression.count m (m-q) g*10^(2*n-1) ≤ m^g := by
    rw [qpow] at mul ⊢
    nlinarith only [mul, Nat.zero_le (BlockCompression.count m (m-(10^(2*n-1)*10)) g*10^(2*n-1))]
  calc (fiber b n k g v).card*10^((2*n-1)*b) ≤ (BlockCompression.count m (m-q) g)^b*10^((2*n-1)*b) :=
        Nat.mul_le_mul_right _ hcount
       _ = (BlockCompression.count m (m-q) g*10^(2*n-1))^b := by rw [mul_pow,←pow_mul]
       _ ≤ _ := Nat.pow_le_pow_left small b

def blocks (k n : ℕ) := (k/2-1)/(n+1)

theorem blocks_fit {k : ℕ} (hk : 2≤k) (n : ℕ) : 2*(1+(n+1)*blocks k n)≤k := by
  have h := Nat.div_mul_le_self (k/2-1) (n+1)
  change blocks k n*(n+1)≤k/2-1 at h
  rw [Nat.mul_comm] at h
  omega

/-- For any prescribed reciprocal loss 1/D, at most a constant number
of decimal place values near the ends is lost in addition to k/D. -/
theorem saving_exponent (D k : ℕ) (hD : 0<D) :
    D*k ≤ D*((2*(2*D)-1)*blocks k (2*D)) + k + D*(4*D+5) := by
  let n := 2*D
  let b := blocks k n
  have dp : 0<n+1 := by omega
  have lo : (n+1)*b≤k/2-1 := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have high : k/2-1<(b+1)*(n+1) := by
    exact (Nat.div_lt_iff_lt_mul dp).1 (show (k/2-1)/(n+1)<b+1 from Nat.lt_succ_self _)
  have ku : k ≤ 2*((n+1)*b) + 2*n+5 := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm b] at high; omega
  have kl : 2*((n+1)*b)≤k := by omega
  have scaled := Nat.mul_le_mul_left D ku
  have kn : 2*n-1+1=2*n := by dsimp [n]; omega
  change D*k≤D*((2*n-1)*b)+k+D*(4*D+5)
  dsimp [n] at scaled kl kn ⊢
  nlinarith only [scaled,kl,congrArg (fun z : ℕ ↦ D*z*b) kn,Nat.zero_le b,
    Nat.zero_le (D*b)]


end PalindromeMoment

end

section

namespace PalindromeMoment

private theorem ofDigits_sum (ds : List ℕ) :
    ((Nat.ofDigits (10:ℕ) ds : ℕ):ℤ)=∑ i : Fin ds.length, (ds[i.val]:ℤ)*10^i.val := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    rw [Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,ih]
    let f (i : Fin (ds.length+1)) : ℤ := ((d::ds)[i.val]:ℤ)*10^i.val
    change _=∑ i, f i
    rw [Fin.sum_univ_succ f]
    simp only [f,List.getElem_cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,
      List.getElem_cons_succ,pow_succ,Nat.cast_ofNat,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Decimal value of a padded palindrome. The middle block has size zero
for even length and one for odd length. -/
def mirrorValue {h r : ℕ} (lo : Word h) (mid : Word r) : ℤ :=
  (∑ i : Fin h, ((lo i).val:ℤ)*pairWeight (h+r+h) i.val) +
    ∑ j : Fin r, ((mid j).val:ℤ)*10^(h+j.val)

private theorem symmetric_sum {h r : ℕ} (a : Word (h+r+h))
    (symm : ∀ i : Fin (h+r+h), a i.rev=a i) :
    (∑ i : Fin (h+r+h), ((a i).val:ℤ)*10^i.val) =
    mirrorValue (fun i : Fin h ↦ a ((i.castAdd r).castAdd h))
      (fun j : Fin r ↦ a ((Fin.natAdd h j).castAdd h)) := by
  let f (i : Fin (h+r+h)) : ℤ := (a i).val*10^i.val
  have hi (i : Fin h) :
      f (Fin.natAdd (h+r) i.rev) =
      ((a ((i.castAdd r).castAdd h)).val:ℤ)*10^(h+r+h-1-i.val) := by
    have E : Fin.natAdd (h+r) i.rev=((i.castAdd r).castAdd h).rev := by
      apply Fin.ext
      simp only [Fin.val_natAdd,Fin.val_rev,Fin.val_castAdd]
      have := i.isLt; omega
    dsimp [f]
    rw [E,symm]
    have := i.isLt
    rw [show h+r+(h-(i.val+1))=h+r+h-1-i.val by omega]
  have up : (∑ j : Fin h, f (Fin.natAdd (h+r) j))=
      ∑ i : Fin h, ((a ((i.castAdd r).castAdd h)).val:ℤ)*10^(h+r+h-1-i.val) := by
    rw [←Equiv.sum_comp Fin.revPerm (fun j : Fin h ↦ f (Fin.natAdd (h+r) j))]
    exact Finset.sum_congr rfl fun i _ ↦ hi i
  change ∑ i : Fin (h+r+h), f i=_
  rw [Fin.sum_univ_add f,Fin.sum_univ_add (fun i : Fin (h+r) ↦ f (i.castAdd h)),up]
  simp only [mirrorValue,pairWeight,mul_add,Finset.sum_add_distrib,
    Fin.val_castAdd,Fin.val_natAdd,f]
  ring

/-- Every actual decimal palindrome of the stated length occurs in the
padded half-digit domain used for the moment upper bound. -/
theorem actual_palindrome_representation {p k : ℕ}
    (hp : OMA.S_oeis_a357045.Pal p) (length : (Nat.digits 10 p).length=k) :
    ∃ lo : Word (k/2), ∃ mid : Word (k%2), (p:ℤ)=mirrorValue lo mid := by
  let D := Nat.digits 10 p
  let h := k/2
  let r := k%2
  have len : D.length=h+r+h := by change (Nat.digits 10 p).length=k/2+k%2+k/2; omega
  let w : Word (h+r+h) := fun i ↦ ⟨D[i.val]'(by rw [len]; exact i.isLt),
    Nat.digits_lt_base (by decide : 1<10) (List.getElem_mem _)⟩
  have read (i : Fin (h+r+h)) : (w i).val=D[i.val]'(by rw [len]; exact i.isLt) := rfl
  have symm (i : Fin (h+r+h)) : w i.rev=w i := by
    apply Fin.ext
    simp only [read]
    have ix : i.val < D.length := by rw [len]; exact i.isLt
    have equal : D[i.val] = D.reverse[D.length-1-i.val]'(by rw [List.length_reverse];omega) := List.getElem_eq_getElem_reverse ix
    have drev : D.reverse=D := hp.symm
    simp only [drev] at equal
    have aux : i.rev.val=D.length-1-i.val := by rw [Fin.val_rev,len]; omega
    simpa only [aux] using equal.symm
  refine ⟨fun i ↦ w ((i.castAdd r).castAdd h),fun j ↦ w ((Fin.natAdd h j).castAdd h),?_⟩
  rw [←symmetric_sum w symm]
  have expansion := ofDigits_sum D
  have sameVal : Nat.ofDigits 10 D=p := Nat.ofDigits_digits 10 p
  rw [sameVal] at expansion
  rw [expansion]
  exact Fintype.sum_equiv (finCongr len) _ _ fun i ↦ rfl


end PalindromeMoment

end

section

namespace PalindromeMoment

open Finset
open OMA.S_oeis_a357045.PrivateResearch.FirstExit

abbrev Ordered (P : Finset ℕ) (t : ℕ) (s : ℤ) :=
  {a : Fin t → P // (∑ i, ((a i).val:ℤ)) = s}

private def consEquiv (P : Finset ℕ) (t : ℕ) (s : ℤ) :
    Ordered P (t+1) s ≃ (Σ p : P, Ordered P t (s-p.val)) where
  toFun a := ⟨a.val 0, Fin.tail a.val,by
    have h := a.property
    rw [Fin.sum_univ_succ] at h
    change ∑ i : Fin t, ((a.val i.succ).val:ℤ)=_
    omega⟩
  invFun p := ⟨Fin.cons (α:=fun _ ↦ P) p.1 p.2.val,by
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero,Fin.cons_succ] using
      (show (p.1.val:ℤ)+(∑ i, ((p.2.val i).val:ℤ))=s by have := p.2.property; omega)⟩
  left_inv a := Subtype.ext (Fin.cons_self_tail _)
  right_inv p := by
    rcases p with ⟨x,y⟩
    apply Sigma.ext rfl
    exact HEq.rfl

theorem positiveWays_eq_card (P : Finset ℕ) (t : ℕ) (s : ℤ) :
    positiveWays P t s = Fintype.card (Ordered P t s) := by
  classical
  induction t generalizing s with
  | zero =>
    by_cases hs : s=0
    · subst s
      have el : Ordered P 0 0 := ⟨Fin.elim0,by simp⟩
      change 1=_
      symm
      exact Fintype.card_ofSubsingleton el
    · have : IsEmpty (Ordered P 0 s) := ⟨fun x ↦ hs (by simpa using x.property.symm)⟩
      simp [positiveWays,hs]
  | succ t ih =>
    rw [Fintype.card_congr (consEquiv P t s),Fintype.card_sigma,positiveWays]
    simp_rw [←ih]
    exact (Finset.sum_coe_sort P (fun p ↦ positiveWays P t (s-p))).symm

/-- Lift the block-wise count to tuples of actual integer labels, fixing all
unused digits. The assumption specifies how one label splits into packed
digits and residual data, and its integer evaluation. -/
theorem tuple_packing_bound {P : Finset ℕ} {S : Type} [Fintype S] {b n k : ℕ}
    (hn : 0<n) (room : 2*(1+(n+1)*b)≤k)
    (digits : P → Fin b → Fin (n+1) → Digit) (rest : P → S) (other : S → ℤ)
    (inj : Function.Injective (fun p : P ↦ (rest p,digits p)))
    (value : ∀ p : P, (p.val:ℤ)=other (rest p)+
      ∑ i : Fin b, ∑ z : Fin (n+1), ((digits p i z).val:ℤ)*pairWeight k (start n i.val+z.val))
    (v : ℤ) :
    positiveWays P (60*trials n) v*10^((2*n-1)*b) ≤
      (Fintype.card S)^(60*trials n)*((10^(60*(n+1)))^trials n)^b := by
  classical
  let g := trials n
  let T := Ordered P (60*g) v
  let R := Fin (60*g) → S
  let obj (a : T) (z : Fin 60) (j : Fin g) : P := a.val (finProdFinEquiv (z,j))
  let res (a : T) : R := fun x ↦ rest (a.val x)
  let offset (f : R) : ℤ := ∑ x, other (f x)
  let raw (a : T) : Fin b → Fin g → Raw n := fun i j z w ↦ digits (obj a z j) i w
  have identity (a : T) :
      (∑ i, ∑ j, atom k (start n i.val) (raw a i j))=v-offset (res a) := by
    have hv := a.property
    have eval := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ ↦ value (a.val x))
    rw [hv,Finset.sum_add_distrib] at eval
    have permutation (f : Fin (60*g) → ℤ) :
        (∑ x, f x)=∑ z : Fin 60, ∑ j : Fin g, f (finProdFinEquiv (z,j)) := by
      calc
        _ = ∑ p : Fin 60 × Fin g, f (finProdFinEquiv p) := (Equiv.sum_comp finProdFinEquiv f).symm
        _ = _ := Fintype.sum_prod_type _
    rw [permutation (fun x ↦ ∑ i : Fin b, ∑ w : Fin (n+1),
      ((digits (a.val x) i w).val:ℤ)*pairWeight k (start n i.val+w.val))] at eval
    unfold atom
    simp only [Finset.sum_mul]
    have sw : (∑ i : Fin b, ∑ j : Fin g, ∑ w : Fin (n+1), ∑ z : Fin 60,
        ((digits (obj a z j) i w).val:ℤ)*pairWeight k (start n i.val+w.val)) =
      ∑ z : Fin 60, ∑ j : Fin g, ∑ i : Fin b, ∑ w : Fin (n+1),
        ((digits (obj a z j) i w).val:ℤ)*pairWeight k (start n i.val+w.val) := by
      calc
        _ = ∑ i : Fin b, ∑ j : Fin g, ∑ z : Fin 60, ∑ w : Fin (n+1),
          ((digits (obj a z j) i w).val:ℤ)*pairWeight k (start n i.val+w.val) := by
            congr 1; funext i; congr 1; funext j; exact Finset.sum_comm
        _ = ∑ i : Fin b, ∑ z : Fin 60, ∑ j : Fin g, ∑ w : Fin (n+1),
          ((digits (obj a z j) i w).val:ℤ)*pairWeight k (start n i.val+w.val) := by
            congr 1; funext i; exact Finset.sum_comm
        _ = ∑ z : Fin 60, ∑ i : Fin b, ∑ j : Fin g, ∑ w : Fin (n+1),
          ((digits (obj a z j) i w).val:ℤ)*pairWeight k (start n i.val+w.val) := Finset.sum_comm
        _ = _ := by congr 1; funext z; exact Finset.sum_comm
    change (∑ i : Fin b, ∑ j : Fin g, ∑ w : Fin (n+1), ∑ z : Fin 60,
      ((digits (obj a z j) i w).val:ℤ)*pairWeight k (start n i.val+w.val))=_
    rw [sw]
    dsimp only [offset,res,obj]
    omega
  let F (f : R) := fiber b n k g (v-offset f)
  let pack (a : T) : Σ f : R, F f :=
    ⟨res a, raw a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,identity a⟩⟩
  have pinj : Function.Injective pack := by
    intro a a' hh
    have restEq : res a=res a' := congrArg Sigma.fst hh
    have raws : raw a=raw a' := congrArg (fun y : Σ f : R, F f ↦ y.2.val) hh
    apply Subtype.ext
    funext x
    apply inj
    apply Prod.ext (congrFun restEq x)
    funext i w
    obtain ⟨⟨z,j⟩,rfl⟩ := finProdFinEquiv.surjective x
    exact congrFun (congrFun (congrFun (congrFun raws i) j) z) w
  have cards := Fintype.card_le_of_injective pack pinj
  rw [Fintype.card_sigma] at cards
  change Fintype.card T ≤ ∑ f : R, Fintype.card (F f) at cards
  simp only [Fintype.card_coe] at cards
  rw [positiveWays_eq_card]
  calc (Fintype.card T)*10^((2*n-1)*b) ≤ (∑ f : R, (F f).card)*10^((2*n-1)*b) :=
          Nat.mul_le_mul_right _ cards
       _ = ∑ f : R, (F f).card*10^((2*n-1)*b) := Finset.sum_mul ..
       _ ≤ ∑ _f : R, ((10^(60*(n+1)))^g)^b := Finset.sum_le_sum (fun f _ ↦ digit_fiber hn room _)
       _ = _ := by simp [R,g]


end PalindromeMoment

end

section

namespace PalindromeMoment

open Finset
open OMA.S_oeis_a357045
open OMA.S_oeis_a357045.PrivateResearch.FirstExit

private abbrev Site (h r : ℕ) := Fin h ⊕ Fin r

private def siteWeight (h r : ℕ) : Site h r → ℤ :=
  Sum.elim (fun j ↦ pairWeight (h+r+h) j.val) (fun j ↦ 10^(h+j.val))

private noncomputable def written {P : Finset ℕ} {k : ℕ}
    (valid : ∀ p ∈ P, Pal p ∧ (Nat.digits 10 p).length=k) :
    P → (Site (k/2) (k%2) → Digit) :=
  fun p ↦ let ex := actual_palindrome_representation (valid p p.property).1 (valid p p.property).2
    Sum.elim ex.choose ex.choose_spec.choose

private theorem written_value {P : Finset ℕ} {k : ℕ}
    (valid : ∀ p ∈ P, Pal p ∧ (Nat.digits 10 p).length=k) (p : P) :
    (p.val:ℤ)=∑ i, ((written valid p i).val:ℤ)*siteWeight (k/2) (k%2) i := by
  let ex := actual_palindrome_representation (valid p p.property).1 (valid p p.property).2
  rw [Fintype.sum_sum_type]
  exact ex.choose_spec.choose_spec

private theorem written_injective {P : Finset ℕ} {k : ℕ}
    (valid : ∀ p ∈ P, Pal p ∧ (Nat.digits 10 p).length=k) :
    Function.Injective (written valid) := by
  intro p q eq
  apply Subtype.ext
  exact_mod_cast ((written_value valid p).trans (by rw [eq,←written_value valid q]) :
    (p.val:ℤ)=q.val)

/-- The elementary fixed-length cardinal estimate is valid for an arbitrary
subset, including a truncated last decimal length. -/
theorem actual_pal_card {P : Finset ℕ} {k : ℕ}
    (valid : ∀ p ∈ P, Pal p ∧ (Nat.digits 10 p).length=k) :
    P.card≤10^(k/2+k%2) := by
  have eq := Fintype.card_le_of_injective _ (written_injective valid)
  simpa [Site,Digit,Fintype.card_fun] using eq

private def embed {b n h r : ℕ} (room : 1+b*(n+1)≤h) :
    (Fin b × Fin (n+1)) ↪ Site h r where
  toFun := fun p ↦ .inl ⟨start n p.1.val+p.2.val,by
    have hi := Nat.mul_le_mul_left (n+1) p.1.isLt
    change (n+1)*(p.1.val+1)≤(n+1)*b at hi
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (n+1) b] at hi
    have := p.2.isLt
    dsimp [start]
    omega⟩
  inj' := by
    rintro ⟨a,x⟩ ⟨c,y⟩ eq
    have e := congrArg Fin.val (Sum.inl.inj eq)
    change 1+(n+1)*a.val+x.val=1+(n+1)*c.val+y.val at e
    have ed : (n+1)*a.val+x.val=(n+1)*c.val+y.val := by omega
    have od := congrArg (fun z : ℕ ↦ z/(n+1)) ed
    simp only [Nat.mul_add_div (show 0<n+1 by omega),Nat.div_eq_of_lt x.isLt,
      Nat.div_eq_of_lt y.isLt,Nat.add_zero] at od
    have ex : a=c := Fin.ext od
    subst c
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel ed))

private theorem split_sum {A S : Type} [Fintype A] [Fintype S] [DecidableEq S]
    (inc : A ↪ S) (f : S → ℤ) :
    ∑ i, f i = (∑ y : ((Set.range inc)ᶜ : Set S), f y.val)+∑ a : A, f (inc a) := by
  classical
  let em := Equiv.sumCompl (fun x : S ↦ x∈Set.range inc)
  have partition := (Equiv.sum_comp em f).symm
  rw [Fintype.sum_sum_type] at partition
  have first : (∑ y : Set.range inc, f y.val)=∑ a : A, f (inc a) := by
    exact (Equiv.sum_comp (Equiv.ofInjective inc inc.injective) (fun y ↦ f y.val)).symm
  change ∑ i, f i=(∑ y : Set.range inc, f y.val)+∑ y : ((Set.range inc)ᶜ : Set S), f y.val at partition
  rw [partition,first,add_comm]

/-- The fixed-sum estimate for actual decimal palindrome labels. All
leading, central and leftover digits are included in the counting domain. -/
theorem actual_positive_ways {P : Finset ℕ} {k n : ℕ} (hk : 2≤k) (hn : 0<n)
    (valid : ∀ p ∈ P, Pal p ∧ (Nat.digits 10 p).length=k) (s : ℤ) :
    positiveWays P (60*trials n) s * 10^((2*n-1)*blocks k n) ≤
      10^((k/2+k%2)*(60*trials n)) := by
  classical
  let b := blocks k n
  let h := k/2
  let r := k%2
  have room := blocks_fit hk n
  have side : 1+b*(n+1)≤h := by
    rw [Nat.mul_comm b]; change 2*(1+(n+1)*b)≤k at room; dsimp [h]; omega
  let E : (Fin b × Fin (n+1)) ↪ Site h r := embed side
  let S := ((Set.range E)ᶜ : Set (Site h r))
  let write := written valid
  let dig (p : P) (i : Fin b) (j : Fin (n+1)) : Digit := write p (E (i,j))
  let outsideDigits (p : P) (v : S) : Digit := write p v.val
  let restVal (f : S → Digit) : ℤ := ∑ v, ((f v).val:ℤ)*siteWeight h r v.val
  have inj : Function.Injective (fun p : P ↦ (outsideDigits p,dig p)) := by
    intro p q eq
    apply written_injective valid
    funext v
    by_cases inc : v∈Set.range E
    · obtain ⟨⟨i,j⟩,rfl⟩ := inc
      exact congrFun (congrFun (congrArg Prod.snd eq) i) j
    · exact congrFun (congrArg Prod.fst eq) ⟨v,inc⟩
  have sumid (p : P) : (p.val:ℤ)=restVal (outsideDigits p)+
      ∑ i : Fin b, ∑ j : Fin (n+1), ((dig p i j).val:ℤ)*pairWeight k (start n i.val+j.val) := by
    rw [written_value valid p,split_sum E,Fintype.sum_prod_type]
    have lengths : h+r+h=k := by dsimp [h,r]; omega
    apply congrArg (fun z : ℤ ↦ restVal (outsideDigits p)+z)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _*pairWeight (h+r+h) (start n i.val+j.val)=_ *pairWeight k (start n i.val+j.val)
    rw [lengths]
  have bound := tuple_packing_bound hn room dig outsideDigits restVal inj sumid s
  have card : Fintype.card S=h+r-b*(n+1) := by
    change Fintype.card ((Set.range E)ᶜ : Set (Site h r))=_
    rw [Fintype.card_compl_set,Fintype.card_range]
    simp [Site]
  have unused : h+r-b*(n+1)+b*(n+1)=h+r := Nat.sub_add_cancel (by omega)
  have size : Fintype.card (S → Digit)=10^(h+r-b*(n+1)) := by simp [Digit,card]
  rw [size] at bound
  apply bound.trans_eq
  change (10^(h+r-b*(n+1)))^(60*trials n)*((10^(60*(n+1)))^trials n)^b =
    (10:ℕ)^((h+r)*(60*trials n))
  simp only [←pow_mul,←pow_add]
  congr 1
  nlinarith only [congrArg (fun x : ℕ ↦ x*(60*trials n)) unused]


end PalindromeMoment

end

section

namespace PalindromeMoment

open Finset
open OMA.S_oeis_a357045
open OMA.S_oeis_a357045.PrivateResearch.FirstExit

private theorem trivial_ways (P : Finset ℕ) (t : ℕ) (s : ℤ) :
    positiveWays P t s≤P.card^t := by
  induction t generalizing s with
  | zero => simp only [positiveWays,pow_zero]; split <;> omega
  | succ t ih =>
    calc positiveWays P (t+1) s = ∑ p ∈ P, positiveWays P t (s-p) := rfl
         _ ≤ ∑ _p ∈ P, P.card^t := Finset.sum_le_sum (fun p _ ↦ ih _)
         _ = P.card^(t+1) := by simp [pow_succ']

private theorem local_combined {P : Finset ℕ} {j D : ℕ} (hD : 0<D)
    (valid : ∀ p ∈ P, Pal p ∧ (Nat.digits 10 p).length=j) :
    let t := 60*trials (2*D)
    ∃ M : ℕ, (∀ s : ℤ, positiveWays P t s≤M) ∧
      P.card^t*M≤10^(j*(t-1)+j/D+(4*D+5+2*t)) := by
  let n := 2*D
  let t := 60*trials n
  let H := j/2+j%2
  let B := blocks j n
  let S := (2*n-1)*B
  have hn : 0<n := by dsimp [n]; omega
  have tt : 2≤t := by dsimp [t,trials]; omega
  have card := actual_pal_card valid
  change P.card≤10^H at card
  change ∃ M : ℕ, (∀ s : ℤ, positiveWays P t s≤M) ∧ P.card^t*M≤10^(j*(t-1)+j/D+(4*D+5+2*t))
  by_cases hj : 2≤j
  · have br := blocks_fit hj n
    change 2*(1+(n+1)*B)≤j at br
    have sj : S≤j := by
      calc S ≤ (2*(n+1))*B := Nat.mul_le_mul_right B (by omega)
           _ ≤ j := by rw [Nat.mul_assoc]; omega
    have half : j≤2*H := by dsimp [H]; omega
    have upperH : 2*H≤j+1 := by dsimp [H]; omega
    have sb : S≤H*t := by nlinarith only [sj,half,tt,Nat.zero_le H]
    let M := (10:ℕ)^(H*t-S)
    have addS : H*t-S+S=H*t := Nat.sub_add_cancel sb
    have moment (s : ℤ) : positiveWays P t s≤M := by
      have w := actual_positive_ways hj hn valid s
      change positiveWays P t s*10^S≤10^(H*t) at w
      have poweq : M*10^S=10^(H*t) := by dsimp [M]; rw [←pow_add,addS]
      rw [←poweq] at w
      exact le_of_mul_le_mul_right w (by positivity : 0<(10:ℕ)^S)
    have scale := saving_exponent D j hD
    change D*j≤D*S+j+D*(4*D+5) at scale
    have rem : j-S≤j/D+(4*D+5) := by
      have deq : j%D+D*(j/D)=j := Nat.mod_add_div j D
      have hmod := Nat.mod_lt j hD
      by_contra! bad
      have bigger := Nat.mul_le_mul_left D bad
      have subeq : j-S+S=j := Nat.sub_add_cancel sj
      nlinarith only [scale,hmod,deq,bigger,congrArg (fun z : ℕ ↦ D*z) subeq]
    refine ⟨M,moment,?_⟩
    calc P.card^t*M ≤ (10^H)^t*M := Nat.mul_le_mul_right M (Nat.pow_le_pow_left card t)
         _ = 10^(H*t+(H*t-S)) := by dsimp [M]; rw [←pow_mul,pow_add]
         _ ≤ _ := by
           apply Nat.pow_le_pow_right (by decide)
           have ub := Nat.mul_le_mul_right t upperH
           have subeq : j-S+S=j := Nat.sub_add_cancel sj
           have t1 : t-1+1=t := by omega
           nlinarith only [ub,rem,addS,subeq,congrArg (fun z : ℕ ↦ j*z) t1,
             Nat.zero_le t,Nat.zero_le (4*D+5)]
  · have low : H≤1 := by dsimp [H]; omega
    have pc : P.card≤10 :=
      card.trans (by simpa using Nat.pow_le_pow_right (n:=10) (by decide) low)
    refine ⟨P.card^t,trivial_ways P t,?_⟩
    calc P.card^t*P.card^t ≤ 10^t*10^t :=
          Nat.mul_le_mul (Nat.pow_le_pow_left pc t) (Nat.pow_le_pow_left pc t)
         _ = 10^(2*t) := by rw [two_mul,pow_add]
         _ ≤ _ := by
           apply Nat.pow_le_pow_right (by decide)
           calc 2*t ≤ (j*(t-1)+j/D+(4*D+5)) + 2*t := Nat.le_add_left _ _
                _ = _ := Nat.add_assoc _ _ _

/-- At any sufficiently large decimal scale, one common moment order works
for every chosen digit length up to that scale and any subset of actual palindromes. -/
theorem global_palindrome_moment (q : ℕ) (hq : 1≤q) :
    ∃ t : ℕ, 1≤t ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {P : Finset ℕ} {j : ℕ}, j≤k+1 →
      (∀ p ∈ P, Pal p ∧ (Nat.digits 10 p).length=j) →
      ∃ M : ℕ, (∀ s : ℤ, positiveWays P t s≤M) ∧
        P.card^t*M≤10^(k*(t-1)+k/q) := by
  let D := 2*q
  let t := 60*trials (2*D)
  let C := 4*D+5+3*t+2
  have dp : 0<D := by dsimp [D]; omega
  have tp : 1≤t := by dsimp [t,trials]; omega
  refine ⟨t,tp,D*C,?_⟩
  intro k large P j jlo valid
  obtain ⟨M,hm,atom⟩ := local_combined dp valid
  refine ⟨M,hm,atom.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  change j*(t-1)+j/D+(4*D+5+2*t)≤k*(t-1)+k/q
  have jl := Nat.mul_le_mul_right (t-1) jlo
  rw [Nat.add_mul,Nat.one_mul] at jl
  have jb : j/D≤k/D+1 := by
    have upper := Nat.lt_mul_div_succ k dp
    have lower := Nat.div_mul_le_self j D
    by_contra! h
    have hd := Nat.mul_le_mul_right D h
    nlinarith only [upper,lower,jlo,hd,dp]
  have rem : k/D+C≤k/q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<q)).2
    have low := Nat.div_mul_le_self k D
    have cBound : C≤k/D := (Nat.le_div_iff_mul_le dp).2 (by simpa [Nat.mul_comm] using large)
    have m := Nat.mul_le_mul_right q cBound
    dsimp [D] at low m ⊢
    nlinarith only [low,m]
  dsimp only [C] at rem
  omega


end PalindromeMoment

end

section

namespace OMA.S_oeis_a357045.PrivateResearch.FirstExit

/-- For fixed reciprocal exponent loss, all sufficiently large multiples of a fixed digit
length give a prefix with that many distinct values, all below the indicated decade. -/
theorem rational_multiples (q : ℕ) (hq : 2 ≤ q) :
    ∃ C k₀ : ℕ, 0<C ∧ ∀ k≥k₀, ∃ n, (∀ z∈terms n, z<10^(k*(2*(q*C)))) ∧
      (10^k)^(2*((q-1)*C)) ≤ n+1 := by
  obtain ⟨t,ht,k₀,mom⟩ := PalindromeMoment.global_palindrome_moment (2*q) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  let C := 6*(v+1)+2
  let m := q*C
  let u := 2*((q-1)*C)
  let e := 2*m*v+C
  have cp : 0<C := by dsimp [C]; omega
  have hm : 2 ≤ m := by dsimp [m]; nlinarith
  have ueq : u+2*C=2*m := by
    have sub : q-1+1=q := by omega
    have fact := congrArg (fun x : ℕ ↦ x*C) sub
    dsimp [u,m]
    nlinarith only [fact]
  have target : u<2*m := by omega
  have cancel : (m-2)*(2*(v+1))+4*(v+1)=(2*m)*(v+1) := by
    have h := congrArg (fun z : ℕ ↦ z*(2*(v+1))) (show m-2+2=m by omega)
    nlinarith only [h]
  have exps : e+1+(u+(v+1)) ≤ (m-2)*(2*(v+1)) := by
    change 2*m*v+C+1+(u+(v+1)) ≤ _
    have cc : 6*(v+1)+2=C := rfl
    nlinarith only [cancel,cc,ueq]
  refine ⟨C,k₀+5*(2*m+3)+4+8*16^v+1,cp,?_⟩
  intro k large
  have room : 5*(2*m+3)+4 ≤ k := by omega
  have k1 : 1 ≤ k := by omega
  have mk : 2*m ≤ k := by omega
  have colors := num_lengths_le k1 mk
  have sk : 8*16^v ≤ 10^k := by
    have linear := num_lengths_le (M:=1) k1 k1
    rw [Nat.mul_one] at linear
    omega
  have kk : k ≤ k*(2*m) := by
    have h := Nat.mul_le_mul_left k (show 1 ≤ 2*m by omega)
    simpa using h
  apply long_decade_multiple (k:=k) (m:=m) (v:=v) (e:=e) (u:=u) hm room colors sk exps target
  intro P l hl valid
  have kk0 : k₀ ≤ k*(2*m) := by omega
  obtain ⟨W,hW,cap⟩ := mom (k*(2*m)) kk0 hl valid
  refine ⟨W,hW,cap.trans_eq ?_⟩
  have den : k*(2*m)=(k*C)*(2*q) := by dsimp [m]; ring
  have quot : k*(2*m)/(2*q)=k*C := by rw [den,Nat.mul_div_cancel _ (by omega : 0<2*q)]
  rw [Nat.succ_sub_one,quot,←pow_mul]
  congr 1
  dsimp [e]
  ring

private theorem round_exponents {ρ : ℝ} (hr : 0<ρ) {q C k L : ℕ}
    (hq : 2 ≤ q) (qk : q ≤ k) (qr : (q:ℝ)*ρ+2 ≤ q)
    (high : L ≤ (k+1)*(2*(q*C))) :
    (L:ℝ)*ρ ≤ (k*(2*((q-1)*C)) : ℕ) := by
  have h1 := mul_le_mul_of_nonneg_left (show (q:ℝ)*ρ ≤ q-2 by linarith) (show (0:ℝ) ≤ k+1 by positivity)
  have hqk : (q:ℝ) ≤ k := by exact_mod_cast qk
  have core : ((k:ℝ)+1)*((q:ℝ)*ρ) ≤ (k:ℝ)*((q:ℝ)-1) := by nlinarith only [h1,hqk]
  have el := mul_le_mul_of_nonneg_right core (show (0:ℝ) ≤ 2*C by positivity)
  have lr : (L:ℝ) ≤ ((k:ℝ)+1)*(2*(q*C)) := by exact_mod_cast high
  have mul := mul_le_mul_of_nonneg_right lr hr.le
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at *
  nlinarith only [el,mul]

/-- Before any sufficiently large decade is crossed, the real greedy chronology has
already visited at least the cutoff to any prescribed power strictly below one. -/
theorem decade_prefix_lower (ρ : ℝ) (hr : 0<ρ) (hr1 : ρ<1) :
    ∃ K : ℕ, ∀ L≥K, ∃ n, (∀ z∈terms n, z<10^L) ∧ ((10:ℝ)^L)^ρ ≤ (n:ℝ)+1 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (2:ℝ) (2/(1-ρ)))
  have qhi : (2:ℝ)<q := (le_max_left ..).trans_lt hq
  have qtwo : 2 ≤ q := by exact_mod_cast qhi.le
  have qfrac := (le_max_right ..).trans_lt hq
  have qprod := (div_lt_iff₀ (by linarith : 0<1-ρ)).mp qfrac
  have qr : (q:ℝ)*ρ+2 ≤ q := by nlinarith only [qprod]
  obtain ⟨C,k₀,cp,hmul⟩ := rational_multiples q qtwo
  let M := 2*(q*C)
  have mp : 0<M := by dsimp [M]; positivity
  refine ⟨(k₀+q+1)*M,?_⟩
  intro L big
  let k := L/M
  have avail : k₀+q+1 ≤ k := (Nat.le_div_iff_mul_le mp).2 big
  obtain ⟨n,old,lower⟩ := hmul k (by omega)
  have low : k*M ≤ L := Nat.div_mul_le_self _ _
  have high : L ≤ (k+1)*M := (Nat.lt_div_mul_add mp).le.trans (by rw [Nat.add_mul,one_mul])
  refine ⟨n,(fun z hz ↦ (old z hz).trans_le (Nat.pow_le_pow_right (by decide) low)),?_⟩
  have exp := round_exponents hr qtwo (by omega : q ≤ k) qr high
  calc ((10:ℝ)^L)^ρ = (10:ℝ)^((L:ℝ)*ρ) := by rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
       _ ≤ (10:ℝ)^((k*(2*((q-1)*C)) : ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) exp
       _ = ((10:ℝ)^k)^(2*((q-1)*C)) := by rw [Real.rpow_natCast,pow_mul]
       _ ≤ (n:ℝ)+1 := by exact_mod_cast lower

end OMA.S_oeis_a357045.PrivateResearch.FirstExit

end

section

namespace OMA.S_oeis_a357045.PrivateResearch

/-- Every decimal nonpalindrome occurs in the greedy sequence A357045. -/
theorem full_coverage : ∀ m : ℕ, ¬ Pal m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  apply OmissionDensity.original_of_many_rows
  apply RowDigitCount.many_actual_rows_of_decade_lower
  intro ρ hρ h₁
  exact Filter.eventually_atTop.2 (FirstExit.decade_prefix_lower ρ hρ h₁)

end OMA.S_oeis_a357045.PrivateResearch

end

theorem OMA.solution : type_of% @OMA.S_oeis_a357045.main :=
  OMA.S_oeis_a357045.PrivateResearch.full_coverage
