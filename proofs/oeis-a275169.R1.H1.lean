import OMAReductions.R_oeis_a275169_R1

/-!
The finite part of https://oeis.org/A275169. First merged proof by @asieke (PR #167432).
AI agents by Baris Ari contributed this shorter proof.

Each shift adds a summand to all represented numbers. Take the complement through 375565
and read it in 1024-bit blocks to keep recursion shallow. Check that the resulting list
is strictly increasing and reconstructs the complement by summing powers of two.
-/

/-- Take the union of the first `k` bit sets in a family. -/
private def bitUnion (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitUnion f k ||| f k

/-- Each set bit occurs in one of the constituent bit sets. -/
private lemma bitUnion_spec (f : ℕ → ℕ) (k n : ℕ) :
    (bitUnion f k).testBit n = true ↔ ∃ i < k, (f i).testBit n = true := by
  induction k with
  | zero => simp [bitUnion]
  | succ k ih => rw [bitUnion, Nat.testBit_or, Bool.or_eq_true, ih, Nat.exists_lt_succ_right]

/-- Shifts add the square, twice the square, and the cube in succession. -/
private def represented : ℕ :=
  let squares := bitUnion (fun z => 1 <<< z ^ 2) 613
  let quadratic := bitUnion (fun y => squares <<< (2 * y ^ 2)) 434
  bitUnion (fun x => quadratic <<< x ^ 3) 73

/-- The bounds on the three indices cover all representations in the target range. -/
private lemma represented_spec (n : ℕ) (hn : n < 375566) :
    represented.testBit n = true ↔ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  simp [represented, bitUnion_spec, Nat.testBit_shiftLeft,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨x, _, hx, y, _, hy, z, _, hz, h⟩
    exact ⟨x, y, z, by omega⟩
  · rintro ⟨x, y, z, rfl⟩
    refine ⟨x, ?_, by omega, y, ?_, by omega, z, ?_, by omega, by omega⟩
    · exact lt_of_pow_lt_pow_left' 3 (by norm_num; omega)
    all_goals exact lt_of_pow_lt_pow_left' 2 (by norm_num; omega)

/-- Retain only the unrepresented positions up to the endpoint. -/
private def missing : ℕ := (2 ^ 375566 - 1) ^^^ (represented % 2 ^ 375566)

/-- Read the set bits in each 1024-bit block separately. -/
private def gaps : List ℕ :=
  (List.range 367).flatMap fun b =>
    ((missing >>> (1024 * b)) % 2 ^ 1024).bitIndices.map (1024 * b + ·)

/-- Reconstruct the entire mask and check the count and last exception. -/
private lemma certificate : gaps.SortedLT ∧ (gaps.map (2 ^ ·)).sum = missing ∧
    gaps.toFinset.card = 174 ∧ 375565 ∈ gaps := by
  decide +kernel

/-- Membership in the certificate is precisely failure of representability. -/
private lemma mem_gaps (n : ℕ) :
    n ∈ gaps ↔ 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  by_cases hz : n = 0
  · subst n
    simp [show 0 ∉ gaps by decide +kernel]
  rw [← Nat.bitIndices_sum_map_two_pow certificate.1, certificate.2.1, Nat.mem_bitIndices,
    missing, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    ← Nat.lt_succ_iff]
  by_cases hn : n < 375566
  · simp [hn, Nat.pos_of_ne_zero hz, ← represented_spec n hn]
  · simp [hn]

/-- There are 174 positive exceptions through 375565, including the endpoint. -/
theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := by
  refine ⟨?_, ((mem_gaps _).1 certificate.2.2.2).2.2⟩
  convert (Set.ncard_coe_finset gaps.toFinset).trans certificate.2.2.1 using 2
  exact Set.ext fun n => (mem_gaps n).symm.trans List.mem_toFinset.symm
