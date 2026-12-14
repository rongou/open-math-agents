import OMAReductions.R_oeis_a238643_R1

/-!
Finite witness certificate for A238643.
Independent computation, with kernel-checked primality
and prime-counting certificates.
Mathlib dependencies are distributed under Apache-2.0.
-/

namespace A238643Certificate

private def trial (x : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (x < d * d)
  | f + 1, d =>
      if x < d * d then true
      else if x % d = 0 then false
      else trial x f (d + 1)

private theorem trialSound (x fuel d : ℕ)
    (h : trial x fuel d = true) :
    ∀ k : ℕ, d ≤ k → k * k ≤ x → ¬ k ∣ x := by
  induction fuel generalizing d with
  | zero =>
      intro k hk hs
      have hh : x < d * d := by
        simpa only [trial, decide_eq_true_eq] using h
      have hm := Nat.mul_self_le_mul_self hk
      exfalso
      omega
  | succ fuel ih =>
      intro k hk hs
      by_cases hlt : x < d * d
      · have hm := Nat.mul_self_le_mul_self hk
        exfalso
        omega
      · by_cases hz : x % d = 0
        · simp [trial, hlt, hz] at h
        · have ht : trial x fuel (d + 1) = true := by
            simpa only [trial, if_neg hlt, if_neg hz] using h
          by_cases he : k = d
          · subst k
            intro hd
            exact hz (Nat.mod_eq_zero_of_dvd hd)
          · exact ih (d + 1) ht k (by omega) hs

private theorem trialComplete (x fuel d : ℕ)
    (hd : 2 ≤ d)
    (hlarge : Nat.sqrt x < d + fuel)
    (h : ∀ k : ℕ, d ≤ k → k * k ≤ x → ¬ k ∣ x) :
    trial x fuel d = true := by
  induction fuel generalizing d with
  | zero =>
      have hlt : x < d * d := Nat.sqrt_lt.mp (by omega)
      simp [trial, hlt]
  | succ fuel ih =>
      by_cases hlt : x < d * d
      · simp [trial, hlt]
      · have hz : x % d ≠ 0 := by
          intro he
          exact h d le_rfl (by omega)
            (Nat.dvd_of_mod_eq_zero he)
        simp only [trial, if_neg hlt, if_neg hz]
        exact ih (d + 1) (by omega) (by omega)
          (fun k hk hs => h k (by omega) hs)

private def primeB (x : ℕ) : Bool :=
  decide (2 ≤ x) && trial x (x.sqrt + 1) 2

private theorem primeB_spec (x : ℕ) :
    primeB x = true ↔ x.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    have hh : 2 ≤ x ∧ trial x (x.sqrt + 1) 2 = true := by
      simpa [primeB] using h
    refine ⟨hh.1, ?_⟩
    intro d hd hs
    exact trialSound x (x.sqrt + 1) 2 hh.2 d hd
      (Nat.le_sqrt.mp hs)
  · rintro ⟨hx, hp⟩
    have ht : trial x (x.sqrt + 1) 2 = true :=
      trialComplete x (x.sqrt + 1) 2 (by decide) (by omega)
        (fun d hd hs => hp d hd (Nat.le_sqrt.mpr hs))
    simp [primeB, hx, ht]

private def rawCount (n : ℕ) : ℕ :=
  (List.range n).countP primeB

private theorem rawCount_eq (n : ℕ) :
    Nat.count Nat.Prime n = rawCount n := by
  have he :
      (fun x : ℕ => decide (Nat.Prime x)) = primeB := by
    funext x
    by_cases hx : Nat.Prime x
    · have hb := (primeB_spec x).2 hx
      simp [hx, hb]
    · have hb : primeB x = false := by
        cases h : primeB x
        · rfl
        · exact False.elim (hx ((primeB_spec x).1 h))
      simp [hx, hb]
  change
    (List.range n).countP
      (fun x => decide (Nat.Prime x)) =
    (List.range n).countP primeB
  rw [he]

private def evenCandidates : List ℕ :=
  [3, 5, 7, 13, 17, 23, 29, 37, 47, 53,
   67, 73, 79, 89, 103, 113, 127, 139,
   151, 157, 173, 181, 197, 227, 239, 251,
   257, 269, 349, 379, 449, 503, 727]

private def oddCandidates : List ℕ :=
  [3, 5, 11, 13, 19, 23, 31, 43, 47, 61,
   71, 73, 83, 101, 109, 113, 137, 149,
   151, 167, 179, 193, 223, 229, 241, 251,
   307, 337, 379, 443, 503]


-- The two short tables certify the conditions which only depend on the parity of n.
private def eligible (r p : ℕ) : Bool :=
  primeB p && primeB (2 * rawCount (p + 1) + 2 * r - 1)

set_option maxRecDepth 4000 in
private theorem even_ok : evenCandidates.all (eligible 0) = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem odd_ok : oddCandidates.all (eligible 1) = true := by decide +kernel

private def allowed (r : ℕ) : List ℕ :=
  if r = 0 then evenCandidates else oddCandidates

private theorem eligible_of_mem {n p : ℕ} (hp : p ∈ allowed (n % 2)) :
    eligible (n % 2) p = true := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h] at hp ⊢
    exact List.all_eq_true.mp even_ok p hp
  · rw [h] at hp ⊢
    exact List.all_eq_true.mp odd_ok p hp

private def checkWitness (n p : ℕ) : Bool :=
  decide (p ≤ n) && (allowed (n % 2)).contains p && primeB (p * n - (1 + n % 2))

private theorem witness_pos {n p : ℕ} (h : checkWitness n p = true) :
    0 < OMA.S_oeis_a238643.a n := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  have he := eligible_of_mem h.1.2
  simp only [eligible, Bool.and_eq_true, primeB_spec] at he
  unfold OMA.S_oeis_a238643.a
  apply (Set.ncard_pos ((Set.finite_Iic n).subset (fun q hq => hq.2.1))).2
  refine ⟨p, he.1, h.1.1, ?_, (primeB_spec _).1 h.2⟩
  change (2 * Nat.count Nat.Prime (p + 1) + 2 * (n % 2) - 1).Prime
  rw [rawCount_eq]
  exact he.2

-- In a block, the head of the list is the witness for the starting index.
private def verify (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkWitness n p && verify (n + 1) ps

private def Covers (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → 0 < OMA.S_oeis_a238643.a n

private theorem cover_of_verify (lo : ℕ) (ps : List ℕ) (h : verify lo ps = true) :
    Covers lo (lo + ps.length) := by
  induction ps generalizing lo with
  | nil => intro n h₁ h₂; simp at h₂; omega
  | cons p ps ih =>
    simp only [verify, Bool.and_eq_true] at h
    intro n hn htop
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact witness_pos h.1
    · simp only [List.length_cons] at htop
      exact ih (lo + 1) h.2 n (by omega) (by omega)

private theorem join {lo mid hi : ℕ} (a : Covers lo mid) (b : Covers mid hi) :
    Covers lo hi := by
  intro n hlo hhi
  by_cases h : n < mid
  · exact a n hlo h
  · exact b n (by omega) hhi


set_option maxRecDepth 4000 in
private theorem block3 : Covers 3 103 :=
  cover_of_verify 3
    [3, 3, 3, 3, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 5, 3, 19, 3, 3, 5,
     3, 3, 3, 7, 3, 3, 11, 3, 13, 7, 3, 3, 3, 3, 3, 3, 5, 5, 11, 7,
     3, 3, 5, 3, 3, 5, 19, 3, 3, 17, 3, 5, 3, 3, 5, 3, 5, 3, 3, 7,
     5, 3, 3, 3, 3, 13, 11, 5, 3, 5, 13, 67, 3, 3, 3, 3, 19, 3, 3, 5,
     11, 3, 13, 3, 5, 3, 5, 3, 3, 7, 3, 3, 3, 5, 13, 3, 11, 5, 5, 5] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block103 : Covers 103 203 :=
  cover_of_verify 103
    [3, 3, 3, 3, 23, 73, 19, 7, 3, 89, 3, 5, 13, 3, 3, 3, 5, 3, 13, 7,
     3, 5, 3, 7, 3, 3, 5, 3, 5, 5, 3, 3, 5, 17, 3, 29, 109, 3, 3, 5,
     11, 3, 3, 7, 3, 3, 5, 3, 31, 7, 3, 3, 3, 3, 13, 13, 11, 3, 23, 5,
     3, 3, 5, 5, 3, 3, 19, 3, 5, 5, 5, 3, 3, 7, 5, 23, 101, 7, 3, 37,
     3, 5, 23, 3, 43, 3, 31, 3, 3, 37, 3, 13, 11, 3, 5, 3, 19, 3, 3, 5] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block203 : Covers 203 303 :=
  cover_of_verify 203
    [3, 5, 3, 3, 3, 5, 11, 5, 3, 7, 5, 3, 3, 3, 13, 3, 5, 3, 3, 5,
     13, 7, 3, 3, 47, 3, 19, 7, 3, 17, 5, 3, 19, 13, 3, 53, 5, 3, 61, 7,
     3, 47, 3, 5, 3, 3, 19, 5, 3, 5, 3, 3, 11, 5, 3, 3, 19, 37, 5, 197,
     3, 5, 43, 3, 13, 23, 11, 3, 3, 67, 11, 3, 3, 3, 3, 13, 11, 3, 11, 5,
     13, 7, 3, 3, 3, 3, 61, 7, 5, 5, 3, 3, 3, 3, 5, 5, 5, 5, 13, 7] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block303 : Covers 303 403 :=
  cover_of_verify 303
    [3, 3, 5, 7, 3, 13, 5, 3, 5, 5, 3, 3, 11, 3, 5, 3, 31, 7, 11, 5,
     3, 3, 19, 3, 19, 3, 11, 7, 3, 79, 3, 5, 23, 7, 3, 3, 5, 3, 3, 5,
     13, 3, 3, 17, 3, 13, 109, 3, 3, 5, 11, 3, 3, 37, 3, 5, 11, 13, 13, 79,
     3, 3, 3, 3, 19, 3, 11, 3, 11, 17, 3, 7, 3, 5, 3, 5, 61, 7, 13, 89,
     5, 3, 3, 37, 5, 3, 71, 5, 3, 37, 13, 3, 5, 3, 19, 3, 5, 5, 3, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block403 : Covers 403 503 :=
  cover_of_verify 403
    [13, 37, 3, 3, 113, 3, 109, 3, 3, 197, 3, 5, 13, 13, 3, 5, 251, 3, 13, 7,
     5, 17, 11, 3, 3, 3, 5, 3, 3, 7, 3, 3, 3, 3, 83, 13, 61, 3, 3, 47,
     3, 17, 13, 7, 43, 5, 5, 13, 13, 7, 43, 3, 5, 3, 13, 3, 5, 29, 3, 5,
     73, 37, 11, 29, 3, 5, 31, 3, 11, 29, 47, 47, 3, 3, 3, 3, 5, 3, 19, 7,
     3, 3, 3, 13, 3, 13, 109, 17, 3, 5, 61, 3, 3, 3, 3, 3, 19, 3, 5, 29] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block503 : Covers 503 603 :=
  cover_of_verify 503
    [11, 3, 13, 7, 19, 3, 5, 5, 3, 7, 11, 17, 3, 5, 3, 3, 5, 3, 23, 5,
     3, 3, 13, 17, 3, 3, 229, 7, 11, 5, 3, 3, 19, 3, 3, 3, 5, 3, 3, 7,
     3, 5, 71, 3, 13, 79, 11, 5, 5, 7, 3, 7, 3, 3, 3, 5, 31, 7, 5, 251,
     47, 5, 3, 3, 3, 23, 5, 3, 19, 7, 11, 3, 3, 5, 13, 3, 11, 17, 3, 5,
     3, 13, 3, 23, 3, 5, 31, 7, 5, 29, 3, 5, 3, 3, 3, 29, 47, 5, 3, 37] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block603 : Covers 603 703 :=
  cover_of_verify 603
    [31, 3, 5, 7, 43, 3, 47, 5, 3, 7, 31, 7, 11, 3, 5, 5, 307, 7, 3, 5,
     3, 3, 3, 3, 3, 29, 11, 3, 19, 7, 5, 3, 11, 3, 19, 3, 11, 197, 5, 5,
     43, 3, 3, 5, 23, 13, 19, 3, 3, 5, 23, 13, 13, 7, 13, 3, 11, 3, 109, 151,
     3, 5, 3, 3, 3, 3, 5, 29, 3, 5, 3, 13, 5, 3, 3, 5, 19, 3, 11, 17,
     5, 7, 3, 7, 5, 3, 11, 3, 19, 37, 5, 3, 3, 3, 3, 139, 11, 3, 251, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block703 : Covers 703 803 :=
  cover_of_verify 703
    [13, 3, 3, 5, 5, 5, 19, 3, 3, 5, 3, 3, 3, 7, 5, 3, 5, 7, 3, 37,
     5, 23, 5, 7, 3, 13, 5, 17, 11, 5, 31, 67, 3, 3, 83, 3, 31, 7, 3, 5,
     11, 5, 19, 3, 3, 3, 11, 13, 3, 37, 13, 5, 101, 3, 3, 3, 5, 17, 3, 7,
     3, 7, 3, 3, 5, 29, 241, 3, 3, 197, 5, 7, 19, 7, 13, 3, 137, 3, 3, 37,
     3, 3, 5, 3, 19, 13, 5, 23, 3, 17, 3, 3, 3, 23, 3, 3, 31, 3, 5, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block803 : Covers 803 903 :=
  cover_of_verify 803
    [5, 3, 13, 3, 19, 3, 101, 5, 43, 7, 3, 3, 5, 3, 43, 79, 5, 3, 11, 67,
     3, 13, 3, 3, 5, 5, 19, 13, 5, 5, 11, 17, 3, 7, 19, 23, 11, 7, 3, 37,
     13, 3, 11, 5, 3, 3, 5, 3, 3, 5, 3, 103, 5, 17, 5, 5, 19, 3, 23, 17,
     11, 3, 3, 13, 179, 5, 47, 3, 13, 151, 3, 3, 5, 7, 13, 3, 19, 53, 11, 5,
     3, 13, 5, 3, 3, 3, 19, 7, 3, 29, 3, 7, 3, 3, 3, 3, 5, 3, 19, 79] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block903 : Covers 903 1003 :=
  cover_of_verify 903
    [3, 3, 3, 13, 3, 103, 101, 3, 3, 47, 13, 3, 19, 23, 3, 3, 109, 13, 5, 29,
     3, 13, 19, 3, 13, 5, 5, 3, 3, 37, 3, 3, 3, 5, 43, 73, 19, 3, 5, 47,
     31, 7, 3, 3, 5, 3, 229, 37, 3, 5, 3, 3, 13, 7, 5, 5, 5, 3, 13, 7,
     3, 23, 11, 3, 13, 3, 11, 3, 113, 7, 3, 37, 11, 3, 23, 5, 31, 3, 5, 5,
     47, 5, 3, 3, 5, 3, 5, 3, 3, 67, 13, 5, 5, 7, 13, 13, 5, 3, 3, 5] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1003 : Covers 1003 1103 :=
  cover_of_verify 1003
    [13, 3, 5, 29, 3, 3, 31, 7, 11, 5, 3, 3, 73, 37, 3, 239, 251, 5, 3, 37,
     3, 5, 11, 13, 3, 3, 11, 3, 5, 29, 43, 7, 11, 5, 3, 5, 19, 3, 3, 5,
     11, 7, 19, 3, 5, 23, 137, 7, 31, 37, 13, 47, 3, 3, 3, 181, 101, 23, 3, 5,
     3, 3, 5, 17, 5, 3, 241, 3, 11, 17, 3, 3, 229, 67, 3, 23, 5, 5, 13, 7,
     5, 3, 3, 3, 3, 13, 5, 5, 3, 7, 13, 13, 11, 5, 5, 23, 19, 3, 3, 29] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1103 : Covers 1103 1203 :=
  cover_of_verify 1103
    [3, 5, 3, 7, 3, 3, 11, 3, 3, 37, 5, 5, 3, 3, 13, 13, 31, 3, 3, 7,
     61, 3, 3, 17, 23, 5, 109, 3, 3, 5, 137, 5, 13, 3, 5, 3, 5, 17, 13, 7,
     47, 17, 3, 13, 337, 13, 5, 3, 11, 17, 3, 3, 3, 3, 3, 13, 241, 67, 13, 17,
     5, 3, 19, 7, 3, 5, 5, 5, 3, 139, 3, 5, 11, 3, 3, 3, 11, 3, 3, 7,
     3, 7, 5, 3, 3, 5, 31, 7, 3, 89, 11, 3, 3, 79, 13, 3, 11, 17, 19, 139] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1203 : Covers 1203 1303 :=
  cover_of_verify 1203
    [3, 23, 3, 3, 43, 3, 5, 29, 3, 37, 3, 37, 3, 5, 83, 5, 19, 3, 19, 17,
     5, 3, 3, 3, 5, 113, 5, 7, 3, 7, 3, 3, 5, 13, 3, 73, 11, 3, 5, 7,
     3, 7, 3, 5, 3, 13, 109, 13, 11, 17, 5, 3, 31, 3, 3, 23, 71, 3, 19, 181,
     13, 17, 3, 3, 19, 3, 5, 17, 5, 5, 13, 3, 3, 5, 47, 3, 61, 79, 13, 227,
     3, 3, 3, 7, 13, 3, 11, 5, 19, 7, 3, 3, 5, 17, 3, 151, 47, 29, 23, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1303 : Covers 1303 1403 :=
  cover_of_verify 1303
    [3, 3, 13, 3, 3, 3, 31, 3, 3, 17, 5, 5, 3, 3, 43, 23, 47, 5, 19, 151,
     3, 5, 47, 7, 43, 79, 101, 3, 5, 5, 13, 3, 3, 3, 83, 3, 19, 3, 3, 5,
     3, 5, 13, 7, 5, 53, 101, 3, 3, 7, 3, 17, 113, 5, 223, 3, 5, 3, 5, 7,
     73, 3, 3, 5, 3, 13, 31, 349, 3, 47, 5, 5, 43, 3, 3, 3, 47, 3, 19, 37,
     13, 53, 3, 3, 3, 13, 11, 5, 11, 5, 3, 13, 13, 29, 5, 53, 151, 13, 3, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1403 : Covers 1403 1503 :=
  cover_of_verify 1403
    [5, 3, 19, 3, 3, 5, 5, 3, 3, 7, 11, 3, 3, 5, 19, 3, 11, 3, 3, 5,
     31, 3, 3, 5, 137, 3, 307, 3, 11, 5, 3, 7, 31, 67, 13, 23, 5, 7, 13, 7,
     3, 5, 71, 3, 3, 103, 5, 3, 5, 7, 3, 7, 3, 23, 5, 3, 61, 13, 11, 5,
     11, 3, 31, 3, 5, 29, 71, 3, 13, 7, 43, 3, 3, 7, 229, 13, 5, 23, 3, 37,
     3, 3, 11, 3, 5, 3, 19, 7, 13, 5, 11, 3, 3, 13, 23, 3, 11, 5, 19, 7] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1503 : Covers 1503 1603 :=
  cover_of_verify 1503
    [3, 23, 3, 3, 3, 3, 19, 5, 11, 5, 31, 7, 5, 3, 3, 5, 19, 7, 3, 17,
     3, 7, 73, 67, 83, 3, 5, 5, 3, 7, 3, 5, 3, 17, 13, 13, 11, 5, 3, 157,
     43, 13, 5, 3, 3, 3, 19, 3, 3, 5, 3, 13, 3, 7, 19, 3, 5, 3, 43, 37,
     11, 3, 5, 5, 13, 3, 11, 23, 5, 7, 31, 3, 3, 5, 3, 3, 31, 7, 11, 17,
     113, 3, 19, 67, 3, 23, 11, 5, 13, 67, 5, 53, 3, 3, 3, 3, 5, 3, 3, 5] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1603 : Covers 1603 1703 :=
  cover_of_verify 1603
    [43, 67, 3, 3, 47, 5, 31, 13, 3, 5, 23, 5, 151, 7, 13, 5, 5, 13, 3, 7,
     11, 3, 5, 3, 13, 13, 19, 3, 11, 7, 13, 7, 3, 5, 3, 29, 19, 3, 11, 5,
     101, 3, 3, 3, 5, 3, 5, 7, 3, 139, 3, 5, 5, 3, 3, 3, 5, 17, 11, 7,
     3, 67, 3, 5, 3, 3, 61, 3, 3, 29, 5, 3, 3, 7, 13, 5, 149, 3, 13, 37,
     23, 3, 5, 5, 3, 13, 5, 17, 23, 37, 3, 3, 19, 3, 47, 13, 31, 3, 3, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1703 : Covers 1703 1803 :=
  cover_of_verify 1703
    [3, 7, 3, 7, 3, 5, 5, 7, 19, 139, 5, 17, 5, 3, 19, 3, 101, 5, 23, 5,
     3, 3, 5, 5, 3, 29, 31, 3, 13, 17, 3, 5, 31, 13, 3, 5, 5, 5, 43, 37,
     3, 3, 3, 3, 13, 103, 11, 197, 5, 7, 13, 3, 19, 5, 5, 3, 151, 3, 3, 47,
     11, 5, 13, 3, 23, 3, 11, 3, 13, 37, 5, 23, 3, 13, 13, 3, 5, 17, 23, 7,
     3, 3, 5, 5, 5, 73, 31, 13, 11, 47, 5, 3, 13, 3, 19, 3, 47, 3, 19, 7] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1803 : Covers 1803 1903 :=
  cover_of_verify 1803
    [3, 23, 3, 3, 3, 181, 5, 5, 3, 5, 3, 3, 3, 17, 3, 13, 151, 7, 5, 5,
     11, 3, 19, 3, 3, 3, 11, 7, 13, 7, 11, 3, 3, 3, 13, 13, 19, 3, 3, 5,
     3, 3, 19, 23, 149, 5, 19, 13, 11, 449, 3, 17, 3, 67, 3, 3, 5, 13, 3, 7,
     31, 3, 5, 17, 43, 79, 5, 5, 83, 7, 31, 37, 3, 17, 113, 13, 61, 3, 3, 29,
     3, 3, 3, 3, 3, 5, 101, 3, 73, 37, 5, 47, 3, 5, 3, 3, 11, 17, 3, 7] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block1903 : Covers 1903 2003 :=
  cover_of_verify 1903
    [31, 3, 13, 3, 5, 5, 19, 73, 11, 17, 3, 3, 3, 7, 3, 29, 11, 23, 13, 157,
     5, 5, 5, 5, 3, 3, 5, 5, 3, 7, 13, 3, 11, 3, 23, 3, 31, 13, 3, 17,
     3, 5, 31, 73, 3, 3, 5, 3, 3, 37, 3, 3, 11, 3, 3, 13, 31, 3, 3, 17,
     43, 103, 11, 3, 5, 3, 19, 7, 13, 5, 11, 37, 3, 3, 5, 89, 11, 3, 31, 7,
     31, 23, 3, 5, 43, 79, 31, 5, 71, 17, 31, 3, 5, 3, 83, 23, 31, 7, 23, 5] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2003 : Covers 2003 2103 :=
  cover_of_verify 2003
    [3, 3, 193, 67, 47, 5, 47, 3, 13, 7, 3, 5, 3, 3, 19, 3, 5, 5, 5, 7,
     3, 37, 3, 53, 3, 5, 31, 3, 3, 5, 5, 3, 61, 7, 13, 3, 5, 17, 3, 7,
     13, 3, 3, 7, 19, 3, 5, 17, 3, 5, 13, 13, 3, 23, 23, 3, 19, 7, 5, 17,
     5, 7, 19, 3, 3, 3, 5, 7, 3, 7, 3, 3, 47, 13, 3, 73, 19, 5, 83, 17,
     3, 13, 13, 3, 5, 3, 109, 3, 3, 5, 3, 7, 109, 3, 13, 113, 11, 3, 3, 7] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2103 : Covers 2103 2203 :=
  cover_of_verify 2103
    [5, 3, 23, 3, 19, 3, 11, 3, 83, 5, 3, 7, 3, 29, 47, 3, 31, 3, 3, 17,
     3, 7, 3, 79, 3, 5, 11, 3, 13, 7, 3, 17, 23, 7, 13, 13, 19, 257, 3, 5,
     3, 73, 5, 5, 5, 5, 19, 3, 3, 17, 83, 7, 109, 7, 3, 3, 11, 5, 3, 157,
     23, 3, 11, 7, 43, 13, 11, 29, 5, 5, 151, 3, 23, 23, 3, 5, 19, 7, 5, 5,
     3, 3, 3, 103, 13, 3, 11, 3, 3, 139, 3, 3, 5, 5, 13, 13, 5, 3, 5, 7] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2203 : Covers 2203 2303 :=
  cover_of_verify 2203
    [3, 7, 13, 17, 3, 13, 19, 13, 31, 5, 3, 5, 13, 7, 5, 3, 5, 3, 3, 67,
     5, 5, 3, 7, 3, 181, 11, 3, 3, 5, 13, 3, 3, 17, 3, 23, 379, 3, 13, 17,
     5, 47, 3, 3, 13, 5, 5, 7, 19, 67, 11, 3, 3, 5, 13, 151, 11, 3, 3, 17,
     61, 3, 3, 5, 83, 3, 61, 7, 5, 47, 443, 5, 3, 3, 3, 3, 5, 5, 3, 7,
     11, 47, 5, 3, 19, 3, 5, 3, 3, 29, 31, 7, 3, 23, 5, 5, 61, 3, 5, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2303 : Covers 2303 2403 :=
  cover_of_verify 2303
    [3, 3, 19, 3, 13, 29, 149, 5, 43, 7, 23, 173, 11, 3, 3, 13, 5, 3, 3, 7,
     3, 3, 13, 3, 5, 3, 19, 37, 3, 89, 3, 3, 31, 13, 109, 3, 251, 3, 13, 67,
     3, 5, 11, 7, 3, 3, 5, 23, 71, 17, 3, 7, 11, 5, 3, 5, 19, 3, 11, 17,
     5, 7, 43, 7, 5, 3, 47, 3, 61, 7, 5, 3, 23, 3, 3, 79, 109, 17, 5, 5,
     13, 3, 5, 23, 3, 5, 19, 7, 5, 5, 3, 5, 19, 3, 13, 3, 11, 37, 109, 37] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2403 : Covers 2403 2503 :=
  cover_of_verify 2403
    [3, 3, 3, 13, 3, 73, 5, 3, 71, 7, 3, 37, 3, 3, 23, 3, 19, 127, 23, 5,
     5, 5, 19, 7, 23, 3, 5, 5, 13, 37, 3, 53, 11, 3, 3, 79, 151, 17, 3, 7,
     31, 3, 3, 197, 149, 5, 241, 3, 3, 89, 5, 5, 19, 7, 3, 5, 47, 29, 13, 67,
     11, 17, 3, 5, 13, 13, 5, 23, 3, 17, 3, 7, 5, 5, 83, 3, 31, 7, 13, 5,
     5, 3, 13, 3, 3, 23, 47, 13, 13, 7, 3, 3, 5, 3, 3, 73, 11, 3, 5, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2503 : Covers 2503 2603 :=
  cover_of_verify 2503
    [3, 37, 13, 3, 113, 3, 307, 3, 5, 17, 3, 3, 13, 3, 3, 5, 167, 3, 3, 127,
     5, 5, 3, 3, 193, 3, 11, 3, 3, 5, 43, 7, 3, 3, 47, 5, 19, 37, 3, 227,
     5, 7, 13, 37, 3, 3, 5, 3, 13, 7, 5, 23, 23, 7, 3, 3, 19, 5, 3, 5,
     3, 3, 5, 5, 3, 3, 19, 7, 5, 29, 3, 13, 3, 3, 113, 5, 5, 5, 3, 67,
     11, 5, 3, 3, 3, 139, 11, 17, 5, 5, 43, 13, 5, 5, 3, 3, 31, 7, 5, 5] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2603 : Covers 2603 2703 :=
  cover_of_verify 2603
    [11, 13, 13, 3, 5, 3, 5, 3, 13, 37, 5, 3, 101, 7, 13, 3, 5, 5, 5, 5,
     3, 7, 3, 3, 3, 3, 61, 79, 31, 5, 5, 3, 13, 3, 5, 53, 11, 3, 19, 7,
     3, 5, 3, 3, 19, 181, 11, 3, 3, 5, 13, 13, 3, 29, 83, 29, 151, 37, 11, 5,
     5, 13, 3, 7, 19, 5, 47, 3, 3, 727, 3, 197, 11, 7, 109, 73, 31, 3, 503, 7,
     13, 7, 3, 29, 3, 29, 31, 3, 11, 17, 5, 3, 19, 3, 3, 3, 47, 5, 3, 7] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2703 : Covers 2703 2803 :=
  cover_of_verify 2703
    [5, 3, 5, 3, 19, 3, 47, 53, 5, 17, 13, 13, 11, 3, 83, 73, 19, 67, 3, 17,
     3, 3, 13, 7, 3, 23, 71, 5, 3, 79, 13, 5, 23, 5, 3, 13, 5, 3, 3, 5,
     73, 3, 3, 3, 23, 3, 151, 7, 11, 5, 5, 13, 3, 67, 3, 3, 11, 5, 19, 7,
     3, 3, 3, 3, 13, 13, 19, 23, 3, 5, 3, 7, 5, 5, 3, 89, 109, 37, 5, 17,
     5, 13, 3, 7, 5, 3, 11, 3, 43, 7, 3, 17, 23, 3, 3, 13, 31, 5, 11, 5] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2803 : Covers 2803 2903 :=
  cover_of_verify 2803
    [151, 13, 11, 5, 3, 3, 151, 3, 3, 29, 11, 7, 3, 3, 5, 269, 47, 7, 3, 7,
     3, 23, 71, 23, 13, 181, 5, 5, 5, 5, 73, 3, 5, 173, 47, 3, 19, 13, 3, 17,
     3, 37, 61, 3, 3, 3, 5, 5, 13, 7, 13, 113, 3, 7, 13, 3, 5, 17, 3, 29,
     13, 7, 5, 3, 3, 23, 31, 3, 13, 17, 11, 5, 3, 3, 3, 5, 11, 23, 3, 7,
     3, 5, 5, 7, 13, 3, 47, 3, 11, 67, 3, 3, 13, 5, 3, 3, 19, 3, 5, 17] (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block2903 : Covers 2903 3001 :=
  cover_of_verify 2903
    [3, 5, 3, 7, 3, 23, 5, 5, 3, 67, 3, 3, 11, 3, 43, 3, 5, 17, 3, 29,
     13, 13, 11, 5, 3, 3, 109, 7, 5, 17, 11, 5, 3, 3, 5, 29, 11, 3, 3, 7,
     5, 3, 5, 3, 3, 79, 137, 3, 5, 5, 31, 3, 3, 3, 5, 13, 61, 7, 11, 269,
     3, 7, 3, 13, 13, 53, 5, 7, 109, 157, 43, 5, 3, 5, 3, 3, 19, 23, 3, 7,
     151, 3, 5, 5, 23, 3, 31, 3, 3, 29, 71, 5, 13, 67, 5, 89, 11, 3] (by decide +kernel)

private theorem covered : Covers 3 3001 :=
  join block3 <| join block103 <| join block203 <| join block303 <|
  join block403 <| join block503 <| join block603 <| join block703 <|
  join block803 <| join block903 <| join block1003 <| join block1103 <|
  join block1203 <| join block1303 <| join block1403 <| join block1503 <|
  join block1603 <| join block1703 <| join block1803 <| join block1903 <|
  join block2003 <| join block2103 <| join block2203 <| join block2303 <|
  join block2403 <| join block2503 <| join block2603 <| join block2703 <|
  join block2803 <|
  block2903

end A238643Certificate

theorem OMA.solution : OMA.R_oeis_a238643_R1.H1 := by
  intro n hn hN
  exact A238643Certificate.covered n hn (Nat.lt_succ_of_le hN)
