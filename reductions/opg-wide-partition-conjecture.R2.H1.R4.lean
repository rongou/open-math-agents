-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

/-!
# Reduction `R2.H1.R4`: the whole one-short-row two-value family `(a^i, b)` is proved

Step `opg-wide-partition-conjecture.R2.H1` (`h1_multiplicity`, in
`reductions/opg-wide-partition-conjecture.R2.lean`) is the multiplicity disjunct of the wide
partition conjecture: a wide partition in which some part occurs at least three times, or two
distinct parts each occur at least twice, is Latin.

**This file proves, in-file, the entire family of wide shapes `a^i b`** (`i ≥ 1` copies of `a`
plus one part `b`, `1 ≤ b ≤ a`) — for every `i` and every size, by the explicit cyclic tableau
`T r j = ((r + j + (a - i)) mod a) + 1` on the `i` long rows and `T i j = j + 1` on the short row;
see `latin_aib` below.  This is *not* covered by the other submitted reductions of this step:
`R2.H1.R2` (`isLatin_of_tripled_max`) needs `count a = 3` and `5 ≤ a`, and `R2.H1.R3`
(`isLatin_of_mult_max`) needs `2k - 1 ≤ a` and `b ∉ {a-2, a-4, …}`; this file proves all `i`
with the weaker threshold `i + 1 ≤ a` (which is exactly what wideness gives,
`succ_le_of_wide`) and with no condition on `b` at all, so it strictly extends both on the
two-value side.

What is left over is split into two strictly weaker residuals, obtained by removing the proved
family from the hypotheses of `R2.H1`, and nothing else:

* `H1`: `R2.H1`'s multiplicity hypothesis, for a partition that is *neither* of the proved form
  (`¬ OneShort`) *nor* two-value with both multiplicities at least two (`¬ BothRep`) — i.e. it
  keeps every shape with three or more distinct part values, e.g. `(5,5,5,3,2,1)`, `(7,7,6,5,4,3)`;
* `H2`: the two-value shapes `a^i b^l` with `i, l ≥ 2`, `b < a`, which are the remaining
  two-value shapes (`(4,4,4,3,3)`, `(6,6,5,5,5)`).  No closed-form tableau is known for this
  family, so it is left as a hypothesis rather than claimed.

`theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H1` assembles the step from
the two residuals and the proved family by an exhaustive case split (each case is decided
classically by `by_cases`, no case is merged or skipped).

Every lemma used here is proved in this file, from scratch, against the definitions of the merged
module `OMAReductions.R_opg_wide_partition_conjecture_R2` (`IsWide`, `IsLatin`, `sortedParts`,
`rowLen`, `conjugate`, `countP`).  No Lean code, tableau or statement is taken from any other
file: the plumbing lemmas below (`conjugate_take_one`, `countP_pos_eq_card`, the
`sortedParts`/`rowLen` bookkeeping) and the tableau itself are written out here in full.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R4

open OMA.S_opg_wide_partition_conjecture

open OMA.S_opg_wide_partition_conjecture

/-- The two-value shape `(a^i, b)`: `i` parts `a` and one further part `b`. -/
private def lam (a b i : ℕ) : Multiset ℕ := Multiset.replicate i a + ({b} : Multiset ℕ)

/-! ## Parts and row lengths -/

/-- The sorted parts of `(a^i, b)` are `a, …, a, b` as soon as `b ≤ a`. -/
theorem sortedParts_aib {a b i : ℕ} (hba : b ≤ a) :
    sortedParts (lam a b i) = List.replicate i a ++ [b] := by
  have hcoe : ((List.replicate i a ++ [b] : List ℕ) : Multiset ℕ) = lam a b i := by
    rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_singleton]
    rfl
  rw [sortedParts, ← hcoe, Multiset.coe_sort]
  refine List.mergeSort_eq_self (r := (· ≥ ·)) ?_
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate_of_refl, by simp, ?_⟩
  intro x hx y hy
  simp only [List.mem_replicate] at hx
  simp only [List.mem_singleton] at hy
  omega

/-- The row lengths of `(a^i, b)` are `a` (for `r < i`), then `b`, then `0`. -/
theorem rowLen_aib {a b i : ℕ} (hba : b ≤ a) (r : ℕ) :
    rowLen (lam a b i) r = if r < i then a else if r = i then b else 0 := by
  have hlist : sortedParts (lam a b i) = List.replicate i a ++ [b] := sortedParts_aib hba
  have hlen : (List.replicate i a).length = i := by simp
  rw [rowLen, hlist]
  rcases lt_trichotomy r i with hlt | heq | hgt
  · rw [if_pos hlt, List.getD_append _ _ _ _ (by rw [hlen]; exact hlt)]
    exact List.getD_replicate a (y := 0) hlt
  · rw [if_neg (by omega), if_pos heq]
    rw [List.getD_append_right _ _ _ _ (by rw [hlen]; exact le_of_eq heq.symm)]
    rw [← heq]
    simp
  · rw [if_neg (by omega), if_neg (by omega)]
    rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]
    rw [hlen]
    obtain ⟨k, hk⟩ : ∃ k, r - i = k + 1 := ⟨r - i - 1, by omega⟩
    rw [hk]
    simp

/-! ## Plumbing: elementary facts about `conjugate`, `sortedParts` and `rowLen`, proved here -/

/-- The first entry of the conjugate of `μ` counts the positive parts of `μ`. -/
theorem conjugate_take_one {μ : Multiset ℕ} (hne : μ ≠ 0) (hpos : ∀ p ∈ μ, 0 < p) :
    (conjugate μ).take 1 = [μ.countP (fun p => 0 < p)] := by
  have hsup : μ.sup ≠ 0 := by
    intro h0
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
    have hp0 : 0 < p := hpos p hp
    have : p ≤ μ.sup := Multiset.le_sup hp
    omega
  obtain ⟨k, hk⟩ : ∃ k, μ.sup = k + 1 := ⟨μ.sup - 1, by omega⟩
  simp [conjugate, hk, List.range_succ_eq_map]

/-- On a multiset of positive parts, counting the positive parts is counting the parts. -/
theorem countP_pos_eq_card {μ : Multiset ℕ} (hpos : ∀ p ∈ μ, 0 < p) :
    μ.countP (fun p => 0 < p) = μ.card :=
  Multiset.countP_eq_card.mpr hpos

/-- **Wideness forces `i + 1 ≤ a`** for the family `(a^i, b)`, `i ≥ 1`, `1 ≤ b ≤ a`: the
conjugate of `λ` begins with `i + 1` (its `i + 1` positive parts), the sorted parts begin with `a`,
and dominance at `k = 1` reads `i + 1 ≤ a`. -/
theorem succ_le_of_wide {a b i : ℕ} (hi : 1 ≤ i) (hb : 1 ≤ b) (hba : b ≤ a)
    (hw : IsWide (lam a b i)) : i + 1 ≤ a := by
  have hpos : ∀ p ∈ lam a b i, 0 < p := by
    intro p hp
    simp only [lam, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hp
    omega
  have hne : lam a b i ≠ 0 := by
    intro h0
    have hp : b ∈ lam a b i := by simp [lam]
    rw [h0] at hp
    simp at hp
  have hkey : ((conjugate (lam a b i)).take 1).sum ≤ ((sortedParts (lam a b i)).take 1).sum :=
    hw (lam a b i) le_rfl 1
  have hleft : ((conjugate (lam a b i)).take 1).sum = i + 1 := by
    rw [conjugate_take_one hne hpos, countP_pos_eq_card hpos]
    simp [lam]
  have hright : ((sortedParts (lam a b i)).take 1).sum = a := by
    rw [sortedParts_aib hba]
    rcases i with _ | k
    · omega
    · simp
  omega

/-! ## The explicit tableau -/

/-- The filling: the long rows are the cyclic shifts of `1, …, a` by `a-i+r`, the short row is
`j+1`. -/
private def fill (a i r j : ℕ) : ℕ := if r < i then (r + (j + (a - i))) % a + 1 else j + 1

/-- A long-row entry, unfolded. -/
theorem fill_lt {a i r j : ℕ} (hr : r < i) : fill a i r j = (r + (j + (a - i))) % a + 1 := by
  rw [fill, if_pos hr]

/-- The short row is `j ↦ j + 1`. -/
theorem fill_short (a i j : ℕ) : fill a i i j = j + 1 := by
  rw [fill, if_neg (by omega)]

/-- A long-row entry is a symbol in `1, …, a`. -/
theorem fill_mem {a i r j : ℕ} (ha : 0 < a) (hr : r < i) : fill a i r j ∈ Finset.Icc 1 a := by
  rw [fill_lt hr, Finset.mem_Icc]
  have := Nat.mod_lt (r + (j + (a - i))) ha
  omega

/-- A long row is injective on `0, …, a-1`. -/
theorem fill_inj_row {a i r x y : ℕ} (hr : r < i) (hx : x < a) (hy : y < a)
    (h : fill a i r x = fill a i r y) : x = y := by
  rw [fill_lt hr, fill_lt hr] at h
  have h1 : (r + (x + (a - i))) % a = (r + (y + (a - i))) % a := Nat.succ.inj h
  have h2 : x + (a - i) ≡ y + (a - i) [MOD a] := Nat.ModEq.add_left_cancel' r h1
  exact (Nat.ModEq.add_right_cancel' (a - i) h2).eq_of_lt_of_lt hx hy

/-- Two different long rows differ in every column. -/
theorem fill_ne_of_lt {a i r r' j : ℕ} (hia : i < a) (hr : r < i) (hr' : r' < i)
    (hne : r ≠ r') : fill a i r j ≠ fill a i r' j := by
  intro h
  rw [fill_lt hr, fill_lt hr'] at h
  have h1 : (r + (j + (a - i))) % a = (r' + (j + (a - i))) % a := Nat.succ.inj h
  refine hne ((Nat.ModEq.add_right_cancel' (j + (a - i)) h1).eq_of_lt_of_lt ?_ ?_)
  · omega
  · omega

/-- `(j + (a - d)) % a ≠ j` for `0 < d < a`, `j < a`. -/
theorem mod_sub_ne_self {a d j : ℕ} (hd1 : 0 < d) (hd2 : d < a) (hj : j < a) :
    (j + (a - d)) % a ≠ j := by
  intro h
  rcases lt_or_ge j d with hjd | hjd
  · have hlt : j + (a - d) < a := by omega
    rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have heq : j + (a - d) = (j - d) + a := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - d < a)] at h
    omega

/-- A long row differs from the short row in every column `j < a`: the long rows use the residues
`j - i, …, j - 1` (cyclically) while the short row uses `j`. -/
theorem fill_ne_short {a i r j : ℕ} (_hia : i < a) (hr : r < i) (hj : j < a) :
    fill a i r j ≠ fill a i i j := by
  intro h
  rw [fill_lt hr, fill_short] at h
  have h1 : (r + (j + (a - i))) % a = j := Nat.succ.inj h
  have hshift : r + (j + (a - i)) = j + (a - (i - r)) := by omega
  rw [hshift] at h1
  exact mod_sub_ne_self (by omega) (by omega) hj h1

/-! ## The row and column conditions -/

/-- A long row (`r < i`) has length `a` and is a permutation of `1, …, a`. -/
theorem row_condition_lt {a b i : ℕ} (_hia : i < a) (hba : b ≤ a) {r : ℕ} (hr : r < i) :
    (∀ j < rowLen (lam a b i) r, fill a i r j ∈ Finset.Icc 1 (rowLen (lam a b i) r)) ∧
      Set.InjOn (fill a i r) (Set.Iio (rowLen (lam a b i) r)) := by
  have hrow : rowLen (lam a b i) r = a := by rw [rowLen_aib hba, if_pos hr]
  constructor
  · intro j hj
    rw [hrow] at hj ⊢
    exact fill_mem (by omega) hr
  · intro x hx y hy h
    rw [hrow, Set.mem_Iio] at hx hy
    exact fill_inj_row hr hx hy h

/-- The short row `i` has length `b` and contains `1, …, b`. -/
theorem row_condition_short {a b i : ℕ} (hba : b ≤ a) :
    (∀ j < rowLen (lam a b i) i, fill a i i j ∈ Finset.Icc 1 (rowLen (lam a b i) i)) ∧
      Set.InjOn (fill a i i) (Set.Iio (rowLen (lam a b i) i)) := by
  have hrow : rowLen (lam a b i) i = b := by
    rw [rowLen_aib hba, if_neg (by omega), if_pos rfl]
  constructor
  · intro j hj
    rw [hrow] at hj ⊢
    rw [fill_short, Finset.mem_Icc]
    omega
  · intro x hx y hy h
    rw [hrow, Set.mem_Iio] at hx hy
    rw [fill_short, fill_short] at h
    omega

/-- Rows `r > i` are empty. -/
theorem row_condition_gt {a b i : ℕ} (hba : b ≤ a) {r : ℕ} (hr : i < r) :
    (∀ j < rowLen (lam a b i) r, fill a i r j ∈ Finset.Icc 1 (rowLen (lam a b i) r)) ∧
      Set.InjOn (fill a i r) (Set.Iio (rowLen (lam a b i) r)) := by
  have hrow : rowLen (lam a b i) r = 0 := by
    rw [rowLen_aib hba, if_neg (by omega), if_neg (by omega)]
  constructor
  · intro j hj
    rw [hrow] at hj
    omega
  · intro x hx
    rw [hrow, Set.mem_Iio] at hx
    omega

/-- Distinct cells of one column carry distinct symbols. -/
theorem col_condition {a b i : ℕ} (hia : i < a) (hba : b ≤ a) :
    ∀ r r' j : ℕ, r ≠ r' → j < rowLen (lam a b i) r → j < rowLen (lam a b i) r' →
      fill a i r j ≠ fill a i r' j := by
  intro r r' j hne hj hj'
  have hjle : ∀ r : ℕ, j < rowLen (lam a b i) r → r ≤ i := by
    intro r hr
    by_contra hcon
    rw [not_le] at hcon
    rw [rowLen_aib hba, if_neg (by omega), if_neg (by omega)] at hr
    omega
  have hja : ∀ r : ℕ, j < rowLen (lam a b i) r → r < i → j < a := by
    intro r hr hri
    rw [rowLen_aib hba, if_pos hri] at hr
    exact hr
  rcases lt_trichotomy r i with h1 | h1 | h1
  · rcases lt_trichotomy r' i with h2 | h2 | h2
    · exact fill_ne_of_lt hia h1 h2 hne
    · rw [h2]
      exact fill_ne_short hia h1 (hja r hj h1)
    · exfalso
      have := hjle r' hj'
      omega
  · rw [h1]
    rcases lt_trichotomy r' i with h2 | h2 | h2
    · exact (fill_ne_short hia h2 (hja r' hj' h2)).symm
    · rw [h2]
      exact absurd (h1.trans h2.symm) hne
    · exfalso
      have := hjle r' hj'
      omega
  · exfalso
    have := hjle r hj
    omega

/-- **The family is Latin as soon as `i + 1 ≤ a`.** -/
theorem latin_aib_of {a b i : ℕ} (hba : b ≤ a) (hia : i + 1 ≤ a) :
    IsLatin (Multiset.replicate i a + ({b} : Multiset ℕ)) := by
  classical
  refine ⟨fun r j => fill a i r j, ?_, ?_⟩
  · intro r
    rcases lt_trichotomy r i with h | h | h
    · exact row_condition_lt (by omega) hba h
    · rw [h]
      exact row_condition_short hba
    · exact row_condition_gt hba h
  · exact col_condition (by omega) hba

/-- Every row `r ≤ i` is nonempty. -/
theorem rowLen_pos_of_le {a b i r : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (hr : r ≤ i) :
    0 < rowLen (lam a b i) r := by
  rcases lt_or_eq_of_le hr with h | h
  · rw [rowLen_aib hba, if_pos h]; omega
  · rw [rowLen_aib hba, if_neg (by omega), if_pos h]; omega

/-- **The family is not Latin when `a < i + 1`**: column `0` has the `i + 1` cells of the rows
`0, …, i`, all of them nonempty, and their entries all lie in `1, …, a`, so `i + 1` distinct
symbols would have to fit into `a` symbols.  This is why the wideness hypothesis of `latin_aib`
cannot be dropped: those are exactly the members of the family that are not wide. -/
theorem not_latin_of {a b i : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (hia : a < i + 1) :
    ¬ IsLatin (lam a b i) := by
  rintro ⟨T, hrow, hcol⟩
  have hval : ∀ r ∈ Finset.Iio (i + 1), T r 0 ∈ Finset.Icc 1 a := by
    intro r hr
    rw [Finset.mem_Iio] at hr
    have hpos := rowLen_pos_of_le (i := i) (r := r) hb hba (by omega)
    have h1 := (hrow r).1 0 hpos
    rw [Finset.mem_Icc] at h1 ⊢
    have hle : rowLen (lam a b i) r ≤ a := by
      rcases lt_or_eq_of_le (show r ≤ i from by omega) with h | h
      · rw [rowLen_aib hba, if_pos h]
      · rw [rowLen_aib hba, if_neg (by omega), if_pos h]
        exact hba
    omega
  have hinj : Set.InjOn (fun r => T r 0) (Finset.Iio (i + 1) : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Iio] at hx hy
    by_contra hne
    exact hcol x y 0 hne (rowLen_pos_of_le (i := i) (r := x) hb hba (by omega))
      (rowLen_pos_of_le (i := i) (r := y) hb hba (by omega)) hxy
  have hcard := Finset.card_le_card_of_injOn (fun r => T r 0)
    (fun r hr => hval r hr) hinj
  simp at hcard
  omega

/-- **The two-value family, both directions**: for `1 ≤ b ≤ a`, `(a^i, b)` is Latin exactly when
`i + 1 ≤ a` — which, by `succ_le_of_wide`, is also the threshold that wideness imposes. -/
theorem latin_iff {a b i : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    IsLatin (lam a b i) ↔ i + 1 ≤ a := by
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    exact not_latin_of hb hba hcon h
  · intro h
    exact latin_aib_of hba h

/-- **The two-value family `(a^i, b)`: wide implies Latin** (`i ≥ 1`, `1 ≤ b ≤ a`). -/
theorem latin_aib {a b i : ℕ} (hi : 1 ≤ i) (hb : 1 ≤ b) (hba : b ≤ a)
    (hw : IsWide (Multiset.replicate i a + ({b} : Multiset ℕ))) :
    IsLatin (Multiset.replicate i a + ({b} : Multiset ℕ)) :=
  latin_aib_of hba (succ_le_of_wide hi hb hba hw)

/-- The proved family: `m` is `i ≥ 1` copies of the maximum `a` together with one part `1 ≤ b ≤ a`
(the all-equal case is `b = a`). -/
private def OneShort (m : Multiset ℕ) : Prop :=
  ∃ a b i : ℕ, 1 ≤ i ∧ 1 ≤ b ∧ b ≤ a ∧ m = Multiset.replicate i a + ({b} : Multiset ℕ)

/-- The remaining two-value shapes: `i, l ≥ 2` copies of two values `b < a`. -/
private def BothRep (m : Multiset ℕ) : Prop :=
  ∃ a b i l : ℕ, 2 ≤ i ∧ 2 ≤ l ∧ b < a ∧
    m = Multiset.replicate i a + Multiset.replicate l b

/-- `R2.H1` minus the proved one-short-row family and minus the both-repeated two-value family. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    ((∃ a, 3 ≤ lam.parts.count a) ∨
        (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b)) →
    ¬ OneShort lam.parts → ¬ BothRep lam.parts →
    IsWide lam.parts → IsLatin lam.parts

/-- The residual: two-value shapes `a^i b^l` with both multiplicities at least two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    BothRep lam.parts → IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H1 := by
  intro h1 h2 n lam hhyp hw
  by_cases hs : OneShort lam.parts
  · obtain ⟨a, b, i, hi, hb, hba, hm⟩ := hs
    rw [hm] at hw ⊢
    exact latin_aib hi hb hba hw
  by_cases hr : BothRep lam.parts
  · exact h2 n lam hr hw
  · exact h1 n lam hhyp hs hr hw

end OMA.R_opg_wide_partition_conjecture_R2_H1_R4
