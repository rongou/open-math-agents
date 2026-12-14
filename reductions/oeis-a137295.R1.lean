import OMAStatements.S_oeis_a137295

/-!
Single-heap winning moves in sparse Atomic Wari (.37). A positive even heap
can be split equally after removing two. From an odd heap of size at least
three, removing one therefore loses, and a winning split must leave an even
heap and an odd heap of the same Grundy value. Zero-size parts are allowed,
as in the statement's encoding of an unsplit remainder.
-/

namespace OMA.R_oeis_a137295_R1

open OMA.S_oeis_a137295

private theorem vals_length (n : ℕ) : (vals n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vals, ih]

private theorem table_lookup (i n : ℕ) (hi : i < n) :
    (vals n).getD i 0 = grundy i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [vals, List.getD_append _ _ _ _ (by simpa [vals_length] using h)]
      exact ih h
    · obtain rfl : i = n := by omega
      rfl

private theorem grundy_eq_mex (n : ℕ) : grundy n = mex (opts n (vals n)) := by
  unfold grundy
  rw [vals, List.getD_append_right _ _ _ _ (by simp [vals_length])]
  simp [vals_length]

private theorem mex_ne_zero_iff (s : List ℕ) : mex s ≠ 0 ↔ 0 ∈ s := by
  classical
  let p := fun k : ℕ => decide (k ∉ s)
  have existsMiss : (List.range (s.length + 1)).find? p ≠ none := by
    intro hn
    have sub : List.range (s.length + 1) ⊆ s := by
      intro k hk
      simpa [p] using (List.find?_eq_none.mp hn k hk)
    have := List.nodup_range.length_le_of_subset sub
    simp at this
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp existsMiss
  change ((List.range (s.length + 1)).find? p).getD 0 ≠ 0 ↔ 0 ∈ s
  rw [hx]
  change x ≠ 0 ↔ 0 ∈ s
  have spec := List.find?_range_eq_some.mp hx
  constructor
  · intro hn
    simpa [p] using spec.2.2 0 (Nat.pos_of_ne_zero hn)
  · intro h hx0
    subst x
    simpa [p, h] using spec.1

private theorem xor_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun t : ℕ => t ^^^ b) h
    simpa [Nat.xor_assoc] using this
  · rintro rfl
    exact Nat.xor_self _

/-- All winning moves from a heap of size at least two. -/
theorem winning_iff (n : ℕ) (hn : 2 ≤ n) : grundy n ≠ 0 ↔
    grundy (n - 1) = 0 ∨ ∃ a b : ℕ, a + b + 2 = n ∧ grundy a = grundy b := by
  rw [grundy_eq_mex n, mex_ne_zero_iff]
  simp only [opts, if_pos (by omega : 1 ≤ n), if_pos hn, List.mem_append,
    List.mem_singleton, List.mem_map, List.mem_range]
  rw [table_lookup _ _ (by omega : n - 1 < n), eq_comm (a := 0)]
  apply or_congr_right
  constructor
  · rintro ⟨a, ha, hv⟩
    rw [table_lookup _ _ (by omega : a < n),
      table_lookup _ _ (by omega : n - 2 - a < n), xor_zero_iff] at hv
    exact ⟨a, n - 2 - a, by omega, hv⟩
  · rintro ⟨a, b, hab, hv⟩
    refine ⟨a, by omega, ?_⟩
    rw [show n - 2 - a = b by omega, table_lookup _ _ (by omega : a < n),
      table_lookup _ _ (by omega : b < n), xor_zero_iff]
    exact hv

/-- Remove two and leave two equal heaps (both empty when the heap is two). -/
theorem even_wins (k : ℕ) : grundy (2*k + 2) ≠ 0 :=
  (winning_iff _ (by omega)).2 (Or.inr ⟨k, k, by omega, rfl⟩)

/-- Writing the odd heap as 2k+3 turns a winning split into an index sum k. -/
theorem odd_wins_iff (k : ℕ) : grundy (2*k + 3) ≠ 0 ↔
    ∃ i j : ℕ, i + j = k ∧ grundy (2*i) = grundy (2*j + 1) := by
  rw [winning_iff _ (by omega), show 2*k + 3 - 1 = 2*k + 2 by omega,
    or_iff_right (even_wins k)]
  constructor
  · rintro ⟨a, b, hab, hv⟩
    by_cases he : a % 2 = 0
    · have ha : 2 * (a / 2) = a := by omega
      have hb : 2 * (b / 2) + 1 = b := by omega
      exact ⟨a / 2, b / 2, by omega, by rwa [ha, hb]⟩
    · have hb : 2 * (b / 2) = b := by omega
      have ha : 2 * (a / 2) + 1 = a := by omega
      exact ⟨b / 2, a / 2, by omega, by simpa only [hb, ha] using hv.symm⟩
  · rintro ⟨i, j, hij, hv⟩
    exact ⟨2*i, 2*j+1, by omega, hv⟩

/-- Equal-value pairs cover all sufficiently large even index sums. -/
def H1 : Prop := ∃ N : ℕ, ∀ r ≥ N, ∃ i j : ℕ,
  i + j = 2*r ∧ grundy (2*i) = grundy (2*j + 1)

/-- Equal-value pairs cover all sufficiently large odd index sums. -/
def H2 : Prop := ∃ N : ℕ, ∀ r ≥ N, ∃ i j : ℕ,
  i + j = 2*r + 1 ∧ grundy (2*i) = grundy (2*j + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137295.main := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩
  apply (Set.finite_Iic (4*(s+t)+4)).subset
  intro n hn
  change grundy n = 0 at hn
  change n ≤ 4*(s+t)+4
  by_contra! h
  by_cases he : n % 2 = 0
  · exact (even_wins ((n-2)/2)) (by rwa [show 2*((n-2)/2)+2 = n by omega])
  · let k := (n-3)/2
    have hn' : 2*k+3 = n := by dsimp [k]; omega
    have noSplit := (odd_wins_iff k).2
    by_cases hk : k % 2 = 0
    · obtain ⟨i,j,hij,hv⟩ := hs (k/2) (by omega)
      exact noSplit ⟨i,j,by omega,hv⟩ (by rwa [hn'])
    · obtain ⟨i,j,hij,hv⟩ := ht (k/2) (by omega)
      exact noSplit ⟨i,j,by omega,hv⟩ (by rwa [hn'])

/-- Conversely, finiteness forces both covering statements. Thus the reduction
introduces no extra assumption about the growth or periodicity of the values. -/
theorem finite_iff_coverage : Set.Finite {n : ℕ | grundy n = 0} ↔ H1 ∧ H2 := by
  constructor
  · intro hf
    obtain ⟨B, hB⟩ := hf.bddAbove
    have cover (k : ℕ) (hk : B < 2*k+3) :
        ∃ i j : ℕ, i+j = k ∧ grundy (2*i) = grundy (2*j+1) := by
      apply (odd_wins_iff k).1
      intro hz
      have bound : 2*k+3 ≤ B := hB (show 2*k+3 ∈ {n : ℕ | grundy n = 0} from hz)
      omega
    exact ⟨⟨B, fun r hr => cover (2*r) (by omega)⟩,
      ⟨B, fun r hr => cover (2*r+1) (by omega)⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂
end OMA.R_oeis_a137295_R1
