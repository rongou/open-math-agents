import OMAStatements.S_oeis_a250818
import Mathlib

/-!
Proof of the conjectures of OEIS A250818 for the statement with the ternary column codes
(`tails`, `changes`, `countFrom`): Hardin's quartic, Barker's recurrence and Barker's
generating function.

For every column code `c < 2187`, `countFrom n c = Sum_{k < 5} tc818 c k * choose n k` with an
explicit table of Newton coefficients (`tc818 c 0 = 1`, and `tc818 c k` for `k = 1..4` packed in
base 1000 in the leaves of the ternary tree `TAB818`, looked up by the base-3 digits of `c`).
The induction step is Pascal's rule plus the finite check
`Sum_{s in changes c} tc818 s k = tc818 c (k + 1)` for all 2187 codes and `k <= 4`
(with `tc818 c 5 = 0`), verified by the kernel (`chk818`, five sums accumulated at once).
Summing over the codes,
`a n = 2187 + 11262 C(n,1) + 18058 C(n,2) + 12246 C(n,3) + 3264 C(n,4)`, which is Hardin's quartic;
the recurrence and the generating function follow.
-/

namespace OMA.Helpers

open OMA.S_oeis_a250818


/-- Ternary trees: tables indexed by the entries of a column, branching on rows 0, 1, ..., 6. -/
inductive Tr818 where
  | lf : ℕ → Tr818
  | nd : Tr818 → Tr818 → Tr818 → Tr818

open Tr818

/-- The value stored at a leaf. -/
def leaf818 : Tr818 → ℕ
  | lf x => x
  | nd _ _ _ => 0

/-- The subtree for the entry `d`. -/
def ch818 (d : ℕ) : Tr818 → Tr818
  | lf x => lf x
  | nd t0 t1 t2 => if d = 0 then t0 else if d = 1 then t1 else t2

/-- Lookup by the base-3 code (digit `i` is the entry of row `i`). -/
def lookC818 : ℕ → Tr818 → ℕ → ℕ
  | 0, t, _ => leaf818 t
  | n + 1, t, c => lookC818 n (ch818 (c % 3) t) (c / 3)


/-- Newton coefficient `k` from a packed leaf: `1` for `k = 0`, the base-1000 digit `k - 1` for
`k = 1..4`, and `0` beyond. -/
def G818 (k x : ℕ) : ℕ := if k = 0 then 1 else if k ≤ 4 then x / 1000 ^ (k - 1) % 1000 else 0

/-- The packed table: the leaf of a column holds `t1 + 1000 t2 + 1000^2 t3 + 1000^3 t4`, where
`tk` is the number of walks of length `k` without repeated column starting at that column. -/
private abbrev T1 : Tr818 := ( nd ( nd ( nd ( lf 9009 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 5006 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 8008 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 5006 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 4005 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 3004 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) )
private abbrev T2 : Tr818 := ( nd ( nd ( lf 4005 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 3004 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) )
private abbrev T3 : Tr818 := ( nd ( nd ( nd ( nd ( lf 16014 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 12011 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T2 ) ( nd ( nd ( nd ( lf 15013 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 12011 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T2 ) T1 )
private abbrev T4 : Tr818 := ( nd ( nd ( lf 12022011 ) ( lf 4005 ) ( lf 1 ) ) ( nd ( lf 9017009 ) ( lf 4005 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) )
private abbrev T5 : Tr818 := ( nd ( nd ( nd ( lf 27045019 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 15027013 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) ( nd ( nd ( lf 24040017 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 15027013 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T4 )
private abbrev T6 : Tr818 := ( nd ( nd ( lf 24063055017 ) ( lf 6013008 ) ( lf 1002 ) ) ( nd ( lf 18048043014 ) ( lf 6013008 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) )
private abbrev T7 : Tr818 := ( nd ( nd ( lf 24020 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 13014 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) )
private abbrev T8 : Tr818 := ( nd ( nd ( lf 16014 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) )
private abbrev T9 : Tr818 := ( nd ( nd ( nd ( lf 54135109029 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 30078067020 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) ) ( nd ( nd ( lf 48120097026 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 30078067020 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) ) T6 )
private abbrev T10 : Tr818 := ( nd ( nd ( nd ( lf 33025 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 13014 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T7 T2 )
private abbrev T11 : Tr818 := ( nd ( nd ( nd ( lf 21017 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T8 T2 )
private abbrev T12 : Tr818 := ( nd ( nd ( nd ( nd ( lf 48076029 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) ( nd ( nd ( lf 36058023 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T4 ) ( nd ( nd ( nd ( lf 45071027 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) ( nd ( nd ( lf 36058023 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T4 ) T5 )
private abbrev T13 : Tr818 := ( nd ( nd ( lf 120291223053 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 66168139038 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) )
private abbrev T14 : Tr818 := ( nd ( nd ( lf 66103038 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 36062027 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) )
private abbrev T15 : Tr818 := ( nd ( nd ( lf 60094035 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 33057025 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) )
private abbrev T16 : Tr818 := ( nd ( nd ( nd ( nd ( lf 40029 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 13014 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T7 T2 ) T10 T1 )
private abbrev T17 : Tr818 := ( nd ( nd ( nd ( nd ( lf 25020 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T8 T2 ) T11 T1 )
private abbrev T18 : Tr818 := ( nd ( nd ( nd ( nd ( lf 24019 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T8 T2 ) T11 T1 )
private abbrev T19 : Tr818 := ( nd ( nd ( nd ( lf 162387289065 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 66168139038 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) ) T13 T6 )
private abbrev T20 : Tr818 := ( nd ( nd ( lf 72177139035 ) ( lf 12025014 ) ( lf 1002 ) ) ( nd ( lf 42108091026 ) ( lf 12025014 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) )
private abbrev T21 : Tr818 := ( nd ( nd ( nd ( lf 90136047 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 36062027 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T14 T4 )
private abbrev T22 : Tr818 := ( nd ( nd ( nd ( lf 81123043 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 33057025 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T15 T4 )

def TAB818 : Tr818 :=
    (nd
      (nd
        (nd
          (nd (nd (nd (nd (lf 49035) (lf 7) (lf 0)) (nd (lf 13014) (lf 7) (lf 0)) (nd (lf 1002) (lf 1) (lf 0)))  T7   T2 )  T10   T1 )
           T16 
           T3 )
        (nd
          (nd (nd (nd (nd (lf 45032) (lf 7) (lf 0)) (nd (lf 13014) (lf 7) (lf 0)) (nd (lf 1002) (lf 1) (lf 0)))  T7   T2 )  T10   T1 )
           T16 
           T3 )
        (nd
           T17 
           T18 
           T3 ))
      (nd
        (nd
          (nd (nd (nd (nd (lf 126187062) (lf 13014) (lf 1)) (nd (lf 36062027) (lf 13014) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T14   T4 )  T21   T5 )
          (nd (nd (nd (nd (lf 108161054) (lf 13014) (lf 1)) (nd (lf 36062027) (lf 13014) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T14   T4 )  T21   T5 )
           T12 )
        (nd
          (nd (nd (nd (nd (lf 45032) (lf 7) (lf 0)) (nd (lf 13014) (lf 7) (lf 0)) (nd (lf 1002) (lf 1) (lf 0)))  T7   T2 )  T10   T1 )
           T16 
           T3 )
        (nd
           T17 
           T18 
           T3 ))
      (nd
        (nd
          (nd (nd (nd (nd (lf 216513379083) (lf 18037020) (lf 1002)) (nd (lf 66168139038) (lf 18037020) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T13   T6 )  T19   T9 )
          (nd (nd (nd (nd (lf 192456337074) (lf 18037020) (lf 1002)) (nd (lf 66168139038) (lf 18037020) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T13   T6 )  T19   T9 )
          (nd (nd (nd (nd (lf 96234181044) (lf 12025014) (lf 1002)) (nd (lf 42108091026) (lf 12025014) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T20   T6 ) (nd (nd (nd (lf 90219169041) (lf 12025014) (lf 1002)) (nd (lf 42108091026) (lf 12025014) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T20   T6 )  T9 ))
        (nd
          (nd (nd (nd (nd (lf 105157053) (lf 12013) (lf 1)) (nd (lf 33057025) (lf 12013) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T15   T4 )  T22   T5 )
          (nd (nd (nd (nd (lf 96144049) (lf 12013) (lf 1)) (nd (lf 33057025) (lf 12013) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T15   T4 )  T22   T5 )
           T12 )
        (nd
           T17 
           T18 
           T3 )))


/-- The Newton coefficient `k` of the column with code `c`. -/
def tc818 (c k : ℕ) : ℕ := G818 k (lookC818 7 TAB818 c)

/-- The sum of the coefficients `k` over a list of columns. -/
def sumk818 (l : List Column) (k : ℕ) : ℕ := (l.map (fun s => tc818 s.val k)).sum

/-- The five sums over a list of columns, with accumulators. -/
def acc818 : List Column → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | [], a0, a1, a2, a3, a4 => (a0, a1, a2, a3, a4)
  | s :: l, a0, a1, a2, a3, a4 =>
      acc818 l (a0 + tc818 s.val 0) (a1 + tc818 s.val 1) (a2 + tc818 s.val 2)
        (a3 + tc818 s.val 3) (a4 + tc818 s.val 4)

theorem acc_eq818 : ∀ (l : List Column) (a0 a1 a2 a3 a4 : ℕ),
    acc818 l a0 a1 a2 a3 a4 = (a0 + sumk818 l 0, a1 + sumk818 l 1, a2 + sumk818 l 2,
      a3 + sumk818 l 3, a4 + sumk818 l 4)
  | [], a0, a1, a2, a3, a4 => by simp [acc818, sumk818]
  | s :: l, a0, a1, a2, a3, a4 => by
    rw [acc818, acc_eq818 l]
    simp only [sumk818, List.map_cons, List.sum_cons, Prod.mk.injEq]
    omega

/-- The comparison of the five sums with the coefficients of the column with code `c`. -/
def eq5_818 (c : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  | (x0, x1, x2, x3, x4) =>
    (x0 == tc818 c 1) && (x1 == tc818 c 2) && (x2 == tc818 c 3) && (x3 == tc818 c 4) && (x4 == 0)

/-- The five step identities for the column with code `c`. -/
def chk818 (c : ℕ) : Bool :=
  if h : c < 2187 then eq5_818 c (acc818 (changes ⟨c, h⟩) 0 0 0 0 0) else true

/-- `chk818` on the codes `lo, lo + 1, ..., lo + n - 1`. -/
def all818 (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk818 lo && all818 (lo + 1) n

theorem all_sound818 : ∀ (n lo : ℕ), all818 lo n = true →
    ∀ c, lo ≤ c → c < lo + n → chk818 c = true
  | 0, lo, _, c, h1, h2 => by omega
  | n + 1, lo, h, c, h1, h2 => by
    rw [all818, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact h.1
    · exact all_sound818 n (lo + 1) h.2 c h1' (by omega)

theorem chunk1_818 : all818 0 729 = true := by
  decide +kernel

theorem chunk2_818 : all818 729 729 = true := by
  decide +kernel

theorem chunk3_818 : all818 1458 729 = true := by
  decide +kernel

theorem chk_all818 (c : ℕ) (hc : c < 2187) : chk818 c = true := by
  rcases (show c < 729 ∨ (729 ≤ c ∧ c < 1458) ∨ 1458 ≤ c by omega) with h | ⟨h1, h2⟩ | h
  · exact all_sound818 729 0 chunk1_818 c (Nat.zero_le _) (by omega)
  · exact all_sound818 729 729 chunk2_818 c h1 (by omega)
  · exact all_sound818 729 1458 chunk3_818 c h (by omega)

theorem step818 (s : Column) (k : ℕ) (hk : k ≤ 4) :
    sumk818 (changes s) k = tc818 s.val (k + 1) := by
  have h := chk_all818 s.val s.isLt
  rw [chk818, dif_pos s.isLt, acc_eq818] at h
  simp only [eq5_818, zero_add, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have h5 : tc818 s.val 5 = 0 := by simp [tc818, G818]
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · rw [h5]; exact h4

theorem lsum818 (n : ℕ) : ∀ l : List Column,
    (l.map (fun s => ∑ k ∈ Finset.range 5, tc818 s.val k * n.choose k)).sum =
      ∑ k ∈ Finset.range 5, sumk818 l k * n.choose k
  | [] => by simp [sumk818]
  | s :: l => by
    rw [List.map_cons, List.sum_cons, lsum818 n l]
    simp only [sumk818, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]

theorem cnt818 (n : ℕ) : ∀ s : Column,
    countFrom n s = ∑ k ∈ Finset.range 5, tc818 s.val k * n.choose k := by
  induction n with
  | zero =>
    intro s
    simp [countFrom, Finset.sum_range_succ, tc818, G818]
  | succ n ih =>
    intro s
    have hf : countFrom n = fun s => ∑ k ∈ Finset.range 5, tc818 s.val k * n.choose k :=
      funext ih
    rw [countFrom, hf, lsum818 n (changes s)]
    have e2 : ∀ k ∈ Finset.range 5,
        sumk818 (changes s) k * n.choose k = tc818 s.val (k + 1) * n.choose k := by
      intro k hk
      rw [step818 s k (by simp at hk; omega)]
    rw [Finset.sum_congr rfl e2]
    have h5 : tc818 s.val 5 = 0 := by simp [tc818, G818]
    have h0 : tc818 s.val 0 = 1 := by simp [tc818, G818]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_succ_succ',
      Nat.choose_zero_right, h5, h0]
    ring

/-- The sum of `f 0, ..., f (n - 1)` by structural recursion. -/
def rsum818 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rsum818 f n + f n

theorem rsum_eq818 (f : ℕ → ℕ) : ∀ n, ∑ i ∈ Finset.range n, f i = rsum818 f n
  | 0 => by simp [rsum818]
  | n + 1 => by rw [Finset.sum_range_succ, rsum_eq818 f n, rsum818]

theorem tot818 : rsum818 (fun c => tc818 c 0) 2187 = 2187 ∧
    rsum818 (fun c => tc818 c 1) 2187 = 11262 ∧
    rsum818 (fun c => tc818 c 2) 2187 = 18058 ∧
    rsum818 (fun c => tc818 c 3) 2187 = 12246 ∧
    rsum818 (fun c => tc818 c 4) 2187 = 3264 := by
  decide +kernel

theorem a_binom818 (n : ℕ) : a n = 2187 + 11262 * n.choose 1 + 18058 * n.choose 2 +
    12246 * n.choose 3 + 3264 * n.choose 4 := by
  unfold a
  rw [List.sum_ofFn]
  simp only [cnt818]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ s : Column, tc818 s.val k * n.choose k =
      rsum818 (fun c => tc818 c k) 2187 * n.choose k := by
    intro k
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun c => tc818 c k) 2187,
      rsum_eq818]
  simp only [hk, Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4⟩ := tot818
  rw [h0, h1, h2, h3, h4, Nat.choose_zero_right, mul_one, zero_add]

theorem choose_q818 (n : ℕ) :
    ((n.choose 1 : ℕ) : ℚ) = n ∧
    ((n.choose 2 : ℕ) : ℚ) = n * (n - 1) / 2 ∧
    ((n.choose 3 : ℕ) : ℚ) = n * (n - 1) * (n - 2) / 6 ∧
    ((n.choose 4 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Nat.choose_succ_succ' n 0, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2,
      Nat.choose_succ_succ' n 3]
    push_cast
    rw [h1, h2, h3, h4, Nat.choose_zero_right]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem a_closed818 (n : ℕ) :
    a n = 136 * n ^ 4 + 1225 * n ^ 3 + 4402 * n ^ 2 + 5499 * n + 2187 := by
  have h := a_binom818 n
  have hq : (a n : ℚ) = 136 * (n : ℚ) ^ 4 + 1225 * (n : ℚ) ^ 3 + 4402 * (n : ℚ) ^ 2 +
      5499 * (n : ℚ) + 2187 := by
    rw [h]
    obtain ⟨h1, h2, h3, h4⟩ := choose_q818 n
    push_cast
    rw [h1, h2, h3, h4]
    ring
  exact_mod_cast hq

theorem rec818 (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 10 * (a (n - 2) : ℤ) + 10 * (a (n - 3) : ℤ) -
      5 * (a (n - 4) : ℤ) + (a (n - 5) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]
  simp only [a_closed818]
  push_cast
  ring

/-- The quartic of the closed form, over the integers. -/
def Q818 (n : ℤ) : ℤ := 136 * n ^ 4 + 1225 * n ^ 3 + 4402 * n ^ 2 + 5499 * n + 2187

open PowerSeries in
theorem gf_generic818 (f : ℕ → ℤ) (hf0 : f 0 = 0) (hf : ∀ n, f (n + 1) = Q818 ((n : ℤ) + 1)) :
    PowerSeries.mk f * (1 - X) ^ 5 =
      X * (13449 - 24476 * X + 23038 * X ^ 2 - 10934 * X ^ 3 + 2187 * X ^ 4) := by
  have key : PowerSeries.mk f * (1 - X) ^ 5 =
      C 1 * (PowerSeries.mk f * X ^ 0) - C 5 * (PowerSeries.mk f * X ^ 1) +
        C 10 * (PowerSeries.mk f * X ^ 2) - C 10 * (PowerSeries.mk f * X ^ 3) +
        C 5 * (PowerSeries.mk f * X ^ 4) - C 1 * (PowerSeries.mk f * X ^ 5) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℤ⟦X⟧) * (13449 - 24476 * X + 23038 * X ^ 2 - 10934 * X ^ 3 + 2187 * X ^ 4) =
      C 13449 * X ^ 1 - C 24476 * X ^ 2 + C 23038 * X ^ 3 - C 10934 * X ^ 4 +
        C 2187 * X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 6
  · interval_cases k <;> simp [hf0, hf, Q818] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    simp only [show 0 ≤ j + 6 by omega, show 1 ≤ j + 6 by omega, show 2 ≤ j + 6 by omega,
      show 3 ≤ j + 6 by omega, show 4 ≤ j + 6 by omega, show 5 ≤ j + 6 by omega,
      show j + 6 - 0 = (j + 5) + 1 by omega, show j + 6 - 1 = (j + 4) + 1 by omega,
      show j + 6 - 2 = (j + 3) + 1 by omega, show j + 6 - 3 = (j + 2) + 1 by omega,
      show j + 6 - 4 = (j + 1) + 1 by omega, show j + 6 - 5 = j + 1 by omega,
      show ¬ (j + 6 = 1) by omega, show ¬ (j + 6 = 2) by omega, show ¬ (j + 6 = 3) by omega,
      show ¬ (j + 6 = 4) by omega, show ¬ (j + 6 = 5) by omega, if_true, if_false, hf]
    simp only [Q818]
    push_cast
    ring

open PowerSeries in
theorem gen_fun818 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - X) ^ 5 =
      X * (13449 - 24476 * X + 23038 * X ^ 2 - 10934 * X ^ 3 + 2187 * X ^ 4) := by
  refine gf_generic818 _ (by simp) fun n => ?_
  simp only [Nat.succ_ne_zero, if_false, Q818]
  rw [a_closed818]
  push_cast
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250818.main :=
  ⟨fun n _ => OMA.Helpers.a_closed818 n, fun n hn => OMA.Helpers.rec818 n hn,
    OMA.Helpers.gen_fun818⟩
-- Re-run after the statement or reduction merged upstream.
