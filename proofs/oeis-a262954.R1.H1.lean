import OMAReductions.R_oeis_a262954_R1

-- Step oeis-a262954.R1.H1: hypothesis H1 of reduction oeis-a262954.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 3000 → ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ)))
-- Proof: bit sets as in the proof of oeis-a297995.R1.H1 (credit @mkahugu). Bit m of SQ is set iff m = z^2 or
-- m = 8 z^2 with z ≤ 54; candidate j encodes the pair (x, y) = (j % 8, j / 8 + 1), and SQ <<< (x^4 + y(y+1)/2)
-- marks the n it represents. A balanced merge tree keeps the bits of n hit by at least one and by at least two
-- different pairs; one kernel evaluation checks both masks for every n ≤ 3000.

namespace OMA.A262954H1

open OMA.S_oeis_a262954

def sqm : ℕ → ℕ
  | 0 => 1
  | k + 1 => sqm k ||| 2 ^ ((k + 1) ^ 2) ||| 2 ^ (8 * (k + 1) ^ 2)

def SQ : ℕ := sqm 54

def F : ℕ := 2 ^ 3001 - 1

def dx (j : ℕ) : ℕ := j % 8
def dy (j : ℕ) : ℕ := j / 8 + 1

def sv (j : ℕ) : ℕ := dx j ^ 4 + dy j * (dy j + 1) / 2

def leaf (j : ℕ) : ℕ × ℕ := bif decide (j < 616) then ((SQ <<< sv j) &&& F, 0) else (0, 0)

def merge (p q : ℕ × ℕ) : ℕ × ℕ := (p.1 ||| q.1, p.2 ||| q.2 ||| (p.1 &&& q.1))

def rng : ℕ → ℕ → ℕ × ℕ
  | 0, lo => leaf lo
  | d + 1, lo => merge (rng d lo) (rng d (lo + 2 ^ d))

def E (L : List ℕ) : ℕ := L.foldr (fun e acc => acc ||| 2 ^ e) 0

def exc : List ℕ := [0, 1, 9, 13, 89, 449, 524, 1049, 2164]

def okP (p : ℕ × ℕ) : Bool := ((p.1 ||| E [0]) &&& F == F) && ((p.2 ||| E exc) &&& F == F)

theorem ok_true : okP (rng 10 0) = true := by decide +kernel

def R (n j : ℕ) : Prop := j < 616 ∧ P n (dx j) (dy j)

theorem sqm_bit : ∀ k m, (sqm k).testBit m = true → ∃ z, z ^ 2 = m ∨ 8 * z ^ 2 = m
  | 0, m, h => by
    have h' : (2 ^ 0 : ℕ).testBit m = true := h
    rw [Nat.testBit_two_pow] at h'
    simp only [decide_eq_true_eq] at h'
    exact ⟨0, Or.inl (by omega)⟩
  | k + 1, m, h => by
    simp only [sqm, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact sqm_bit k m h
    · exact ⟨k + 1, Or.inl h⟩
    · exact ⟨k + 1, Or.inr h⟩

theorem leaf_bit (j n : ℕ) : ((leaf j).1.testBit n = true → R n j) ∧ (leaf j).2.testBit n = false := by
  unfold leaf
  by_cases hj : j < 616
  · simp only [hj, decide_true, cond_true, Nat.zero_testBit, and_true]
    intro h
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    obtain ⟨z, hz⟩ := sqm_bit 54 _ h2
    refine ⟨hj, by unfold dy; omega, z, ?_⟩
    unfold sv at h1 hz
    omega
  · simp [hj]

theorem rng_bit : ∀ d lo n, ((rng d lo).1.testBit n = true → ∃ j, lo ≤ j ∧ j < lo + 2 ^ d ∧ R n j) ∧
    ((rng d lo).2.testBit n = true → ∃ j1 j2, j1 ≠ j2 ∧ R n j1 ∧ R n j2)
  | 0, lo, n => by
    obtain ⟨h1, h2⟩ := leaf_bit lo n
    refine ⟨fun h => ⟨lo, le_refl lo, by simp, h1 h⟩, fun h => ?_⟩
    simp only [rng] at h
    rw [h2] at h
    exact absurd h Bool.false_ne_true
  | d + 1, lo, n => by
    obtain ⟨a1, a2⟩ := rng_bit d lo n
    obtain ⟨b1, b2⟩ := rng_bit d (lo + 2 ^ d) n
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    constructor
    · intro h
      simp only [rng, merge, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨j, h1, h2, h3⟩ := a1 h
        exact ⟨j, h1, by omega, h3⟩
      · obtain ⟨j, h1, h2, h3⟩ := b1 h
        exact ⟨j, by omega, by omega, h3⟩
    · intro h
      simp only [rng, merge, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | ⟨h, h'⟩
      · exact a2 h
      · exact b2 h
      · obtain ⟨j, h1, h2, h3⟩ := a1 h
        obtain ⟨j', h1', h2', h3'⟩ := b1 h'
        exact ⟨j, j', by omega, h3, h3'⟩

theorem E_bit : ∀ (L : List ℕ) (n : ℕ), (E L).testBit n = true → n ∈ L
  | [], n, h => by simp [E] at h
  | e :: L, n, h => by
    have h' : (E L ||| 2 ^ e).testBit n = true := h
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h'
    rcases h' with h' | h'
    · exact List.mem_cons_of_mem e (E_bit L n h')
    · rw [h']; exact List.mem_cons_self

theorem F_bit {X n : ℕ} (h : (X &&& F == F) = true) (hn : n ≤ 3000) : X.testBit n = true := by
  have h' : X &&& F = F := by simpa using h
  have hF : F.testBit n = true := by
    unfold F
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq]
    omega
  have := congrArg (fun Y => Y.testBit n) h'
  simp only [Nat.testBit_and, hF, Bool.and_true] at this
  exact this

theorem fin_set (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply (Set.finite_Iic ((n, n) : ℕ × ℕ)).subset
  rintro ⟨x, y⟩ ⟨hy, z, h⟩
  dsimp only at h hy
  have hx : x ≤ x ^ 4 := Nat.le_self_pow (by norm_num) x
  have hy2 : y * 2 ≤ y * (y + 1) := Nat.mul_le_mul_left y (by omega)
  simp only [Set.mem_Iic, Prod.mk_le_mk]
  omega

theorem main_Q (n : ℕ) (hn : 0 < n) (hle : n ≤ 3000) :
    (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ)) := by
  have hok := ok_true
  simp only [okP, Bool.and_eq_true] at hok
  obtain ⟨ho, ht⟩ := hok
  have b1 := F_bit ho hle
  have b2 := F_bit ht hle
  simp only [Nat.testBit_or, Bool.or_eq_true] at b1 b2
  obtain ⟨r1, r2⟩ := rng_bit 10 0 n
  have hpos : 0 < a n := by
    rcases b1 with b1 | b1
    · obtain ⟨j, -, -, -, hv⟩ := r1 b1
      unfold a
      exact (Set.ncard_pos (fin_set n)).mpr ⟨(dx j, dy j), hv⟩
    · have := E_bit [0] n b1
      simp at this
      omega
  refine ⟨fun _ => hpos, fun ha => ?_⟩
  rcases b2 with b2 | b2
  · exfalso
    obtain ⟨j1, j2, hne, ⟨hj1, hv1⟩, ⟨hj2, hv2⟩⟩ := r2 b2
    have hlt : 1 < a n := by
      unfold a
      refine (Set.one_lt_ncard_iff (fin_set n)).mpr ⟨(dx j1, dy j1), (dx j2, dy j2), hv1, hv2, ?_⟩
      intro he
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      simp only [dx, dy] at e1 e2
      omega
    omega
  · have := E_bit exc n b2
    simp only [exc, List.mem_cons, List.not_mem_nil, or_false] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end OMA.A262954H1

theorem OMA.solution : OMA.R_oeis_a262954_R1.H1 := by
  intro n hn hle
  exact OMA.A262954H1.main_Q n hn hle
