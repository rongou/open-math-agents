import OMAReductions.R_oeis_a230224_R1

-- Credit: @Suaffeng
/-! A bit at position `j` records a sum of offsets `h = (p-1)/2`. Four such offsets
summing to `n-2` correspond to four primes summing to `2*n`. Each union of shifted
bitsets supplies a summand, and sorting the four primes gives the requested order. -/
namespace OMA.A230224Finite

open OMA.S_oeis_a230224

private def offsets : List ℕ := [3, 5, 8, 9, 15, 18, 23, 39, 75, 114, 158, 183, 239, 260, 393, 590, 653, 690, 800, 848, 975, 1275, 1374, 1383, 1458]

private theorem admissible {h : ℕ} (hh : h ∈ offsets) : InA230223 (2 * h + 1) := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [InA230223]

private def extend (pool : List ℕ) (bits : ℕ) : ℕ :=
  pool.foldr (fun h acc => (bits <<< h) ||| acc) 0

private theorem extend_sound (pool : List ℕ) {bits k : ℕ}
    (hit : (extend pool bits).testBit k = true) :
    ∃ h ∈ pool, ∃ t, bits.testBit t = true ∧ k = h + t := by
  induction pool with
  | nil => simp [extend] at hit
  | cons h hs ih =>
    change ((bits <<< h) ||| extend hs bits).testBit k = true at hit
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with here | later
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at here
      exact ⟨h, by simp, k - h, here.2, by omega⟩
    · obtain ⟨x, hx, t, ht, he⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ hx, t, ht, he⟩

/-- The two-offset bitset is stored once so its computation is shared. -/
private def pairs : ℕ := 0x1000000000000000000201000000000000000040201000200000000000000000040200000000000000000000000040000000000000000000000000000200000000000000000040200000000004000000000004040000804000000000804000001000000800800000000A01000100100800000000000020300040000100000000000000020008000000800000000001808000000000004000030000001200010A04104120010000001060200024B0000400220502120CA42200420040204261F4DA010000408000000404042419400000000A0800004000020010000040000020000010000288000010044080800040404241940004404000020806000010800A84832D009020848B3800040020A0001000030002130CB00010926520000120002120CA0001000000800000010008080000401000000801004509067000004040020020800014000A00084932C64194021040004261B42120CA024002120CA40004241940004241D653DDB77D40

private theorem pair_bits : extend offsets (extend offsets 1) = pairs := by decide +kernel

private theorem covered : ((extend offsets (extend offsets pairs) >>> 16) % 2 ^ 2983) = 2 ^ 2983 - 1 := by
  decide +kernel

private theorem order_four {P : ℕ → Prop} {a b c d N : ℕ}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hs : a + b + c + d = N) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ P p ∧ P q ∧ P r ∧ P s ∧ p + q + r + s = N := by
  let M : Multiset ℕ := ([a,b,c,d] : List ℕ)
  obtain ⟨p,q,r,s,he⟩ := List.length_eq_four.mp (show (M.sort (· ≤ ·)).length = 4 by simp [M])
  have hperm : ([p,q,r,s] : List ℕ).Perm [a,b,c,d] := by
    apply Multiset.coe_eq_coe.mp
    change (([p,q,r,s] : List ℕ) : Multiset ℕ) = M
    rw [← he, Multiset.sort_eq]
  have horder := Multiset.pairwise_sort M (· ≤ ·)
  rw [he] at horder
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at horder
  have good (x : ℕ) (hx : x ∈ [p,q,r,s]) : P x := by
    have hh := hperm.mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨p,q,r,s, ?_, ?_, ?_, good p (by simp), good q (by simp), good r (by simp), good s (by simp), ?_⟩
  · omega
  · omega
  · omega
  · simpa [Nat.add_assoc] using hperm.sum_eq.trans (show [a,b,c,d].sum = N by simpa [Nat.add_assoc] using hs)

end OMA.A230224Finite

open OMA.A230224Finite in
theorem OMA.solution : OMA.R_oeis_a230224_R1.H1 := by
  intro n hn hmax
  have hlt : n - 18 < 2983 := by omega
  have h := congrArg (fun b : ℕ => b.testBit (n - 18)) covered
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hlt, decide_true, Bool.true_and] at h
  rw [← pair_bits] at h
  obtain ⟨a, ha, u, hu, eu⟩ := extend_sound _ h
  obtain ⟨b, hb, v, hv, ev⟩ := extend_sound _ hu
  obtain ⟨c, hc, w, hw, ew⟩ := extend_sound _ hv
  obtain ⟨d, hd, z, hz, ez⟩ := extend_sound _ hw
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
  exact order_four (admissible ha) (admissible hb) (admissible hc) (admissible hd) (by omega)
