import OMAReductions.R_oeis_a330996_R1
import Mathlib

/-!
# The partition identities of hypothesis H2 of reduction oeis-a330996.R1

* Convolution: every partition of `n` splits uniquely as `μ + μ + ν` with `ν` into distinct
  parts (write each multiplicity `c` as `2 * (c / 2) + c % 2`), so
  `p n = ∑ j ≤ n / 2, p j * q (n - 2 * j)`.
* Doubling: `p (j + 1) ≤ 2 * p j`, by an injection of the partitions of `j + 1` into two copies
  of the partitions of `j` (erase a part `1` if there is one, otherwise lower the least part by one).
* Positivity: the one-part partition of `n` has distinct parts.
-/

namespace OMA.A330996H2

open Finset

theorem split_ms (M : Multiset ℕ) : ∃ H O : Multiset ℕ,
    (∀ a, H.count a = M.count a / 2) ∧ (∀ a, O.count a = M.count a % 2) := by
  refine ⟨(Finsupp.mapRange (fun c => c / 2) (by simp) (Multiset.toFinsupp M)).toMultiset,
    (Finsupp.mapRange (fun c => c % 2) (by simp) (Multiset.toFinsupp M)).toMultiset, ?_, ?_⟩
  · intro a
    rw [Finsupp.count_toMultiset, Finsupp.mapRange_apply, Multiset.toFinsupp_apply]
  · intro a
    rw [Finsupp.count_toMultiset, Finsupp.mapRange_apply, Multiset.toFinsupp_apply]

theorem q_pos (n : ℕ) : 0 < (Nat.Partition.distincts n).card := by
  apply Finset.card_pos.mpr
  refine ⟨Nat.Partition.indiscrete n, ?_⟩
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [Nat.Partition.indiscrete_parts (by omega)]
    exact Multiset.nodup_singleton n


theorem pos_of_count {M N : Multiset ℕ} (hN : ∀ i ∈ N, 0 < i)
    (h : ∀ a, M.count a ≤ N.count a) : ∀ i ∈ M, 0 < i := by
  intro i hi
  apply hN i
  rw [← Multiset.count_pos] at hi ⊢
  exact lt_of_lt_of_le hi (h i)

/-- The convolution identity: split each multiplicity `c` as `2 * (c / 2) + c % 2`. -/
theorem conv (n : ℕ) : Fintype.card (Nat.Partition n) =
    ∑ j ∈ range (n / 2 + 1), Fintype.card (Nat.Partition j) *
      (Nat.Partition.distincts (n - 2 * j)).card := by
  classical
  have hrhs : ∑ j ∈ range (n / 2 + 1), Fintype.card (Nat.Partition j) *
      (Nat.Partition.distincts (n - 2 * j)).card =
      ((range (n / 2 + 1)).sigma fun j =>
        (univ : Finset (Nat.Partition j)) ×ˢ Nat.Partition.distincts (n - 2 * j)).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_product, Finset.card_univ]
  rw [hrhs, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun a ha => (⟨a.2.1.parts + a.2.1.parts + a.2.2.parts, ?_, ?_⟩ :
    Nat.Partition n)) ?_ ?_ ?_
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · rcases Multiset.mem_add.mp hi with hi | hi <;> exact a.2.1.parts_pos hi
    · exact a.2.2.parts_pos hi
  · have hj := (Finset.mem_sigma.mp ha).1
    rw [Finset.mem_range] at hj
    rw [Multiset.sum_add, Multiset.sum_add, a.2.1.parts_sum, a.2.2.parts_sum]
    omega
  · intro a ha
    exact Finset.mem_univ _
  · rintro ⟨j, μ, ν⟩ ha ⟨j', μ', ν'⟩ ha' h
    have hν := (Finset.mem_product.mp (Finset.mem_sigma.mp ha).2).2
    have hν' := (Finset.mem_product.mp (Finset.mem_sigma.mp ha').2).2
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hν hν'
    have hp := congrArg Nat.Partition.parts h
    simp only at hp
    have hc : ∀ a, μ.parts.count a = μ'.parts.count a ∧ ν.parts.count a = ν'.parts.count a := by
      intro a
      have e := congrArg (Multiset.count a) hp
      simp only [Multiset.count_add] at e
      have d1 := (Multiset.nodup_iff_count_le_one.mp hν) a
      have d2 := (Multiset.nodup_iff_count_le_one.mp hν') a
      omega
    have hμ : μ.parts = μ'.parts := Multiset.ext.mpr fun a => (hc a).1
    have hν2 : ν.parts = ν'.parts := Multiset.ext.mpr fun a => (hc a).2
    have hjj : j = j' := by rw [← μ.parts_sum, ← μ'.parts_sum, hμ]
    subst hjj
    have e1 : μ = μ' := Nat.Partition.ext hμ
    have e2 : ν = ν' := Nat.Partition.ext hν2
    subst e1
    subst e2
    rfl
  · intro b _
    obtain ⟨H, O, hH, hO⟩ := split_ms b.parts
    have hsplit : b.parts = H + H + O := by
      ext a
      simp only [Multiset.count_add, hH, hO]
      omega
    have hsum : 2 * H.sum + O.sum = n := by
      rw [← b.parts_sum, hsplit, Multiset.sum_add, Multiset.sum_add]
      ring
    have hHpos : ∀ i ∈ H, 0 < i :=
      pos_of_count (fun i hi => b.parts_pos hi) (fun a => by rw [hH]; exact Nat.div_le_self _ _)
    have hOpos : ∀ i ∈ O, 0 < i :=
      pos_of_count (fun i hi => b.parts_pos hi) (fun a => by rw [hO]; exact Nat.mod_le _ _)
    let μ : Nat.Partition H.sum := ⟨H, fun hi => hHpos _ hi, rfl⟩
    let ν : Nat.Partition (n - 2 * H.sum) := ⟨O, fun hi => hOpos _ hi, by omega⟩
    refine ⟨⟨H.sum, μ, ν⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · show H.sum ∈ range (n / 2 + 1)
        rw [Finset.mem_range]
        omega
      · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        apply Multiset.nodup_iff_count_le_one.mpr
        intro a
        show O.count a ≤ 1
        rw [hO]
        omega
    · apply Nat.Partition.ext
      show H + H + O = b.parts
      exact hsplit.symm

theorem parts_ne_zero (j : ℕ) (b : Nat.Partition (j + 1)) : b.parts.toFinset.Nonempty := by
  rw [Multiset.toFinset_nonempty]
  intro h
  have := b.parts_sum
  rw [h, Multiset.sum_zero] at this
  omega

/-- Remove one part equal to `1`. -/
def eraseOne (j : ℕ) (b : Nat.Partition (j + 1)) (h : 1 ∈ b.parts) : Nat.Partition j where
  parts := b.parts.erase 1
  parts_pos hi := b.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have e := congrArg Multiset.sum (Multiset.cons_erase h)
    rw [Multiset.sum_cons, b.parts_sum] at e
    omega

/-- Lower the least part `m` (which is at least `2` when `1` is not a part) to `m - 1`. -/
def lowerMin (j : ℕ) (b : Nat.Partition (j + 1)) (h : 1 ∉ b.parts) : Nat.Partition j where
  parts := (b.parts.toFinset.min' (parts_ne_zero j b) - 1) ::ₘ
    b.parts.erase (b.parts.toFinset.min' (parts_ne_zero j b))
  parts_pos := by
    have hm : b.parts.toFinset.min' (parts_ne_zero j b) ∈ b.parts :=
      Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have h0 := b.parts_pos hm
    have h1 : b.parts.toFinset.min' (parts_ne_zero j b) ≠ 1 := fun e => h (by have hm' := hm; rw [e] at hm'; exact hm')
    intro i hi
    rcases Multiset.mem_cons.mp hi with hi | hi
    · omega
    · exact b.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have hm : b.parts.toFinset.min' (parts_ne_zero j b) ∈ b.parts :=
      Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have h0 := b.parts_pos hm
    have e := congrArg Multiset.sum (Multiset.cons_erase hm)
    rw [Multiset.sum_cons, b.parts_sum] at e
    rw [Multiset.sum_cons]
    omega

theorem lowerMin_facts (j : ℕ) (b : Nat.Partition (j + 1)) (h : 1 ∉ b.parts) :
    ∃ m ∈ b.parts, 2 ≤ m ∧ (∀ x ∈ b.parts, m ≤ x) ∧
      (lowerMin j b h).parts = (m - 1) ::ₘ b.parts.erase m := by
  have hm : b.parts.toFinset.min' (parts_ne_zero j b) ∈ b.parts :=
    Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have h0 := b.parts_pos hm
  have h1 : b.parts.toFinset.min' (parts_ne_zero j b) ≠ 1 := fun e => h (by have hm' := hm; rw [e] at hm'; exact hm')
  refine ⟨_, hm, by omega, ?_, rfl⟩
  intro x hx
  exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)

theorem lowerMin_inj (j : ℕ) (b c : Nat.Partition (j + 1)) (hb : 1 ∉ b.parts)
    (hc : 1 ∉ c.parts) (e : lowerMin j b hb = lowerMin j c hc) : b = c := by
  obtain ⟨m, hm, hm2, hmin, hb'⟩ := lowerMin_facts j b hb
  obtain ⟨k, hk, hk2, hkin, hc'⟩ := lowerMin_facts j c hc
  have ep := congrArg Nat.Partition.parts e
  rw [hb', hc'] at ep
  -- every element of the common multiset is at least `m - 1` and at least `k - 1`
  have lowb : ∀ x ∈ (m - 1) ::ₘ b.parts.erase m, m - 1 ≤ x := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with hx | hx
    · omega
    · have := hmin x (Multiset.mem_of_mem_erase hx)
      omega
  have lowc : ∀ x ∈ (k - 1) ::ₘ c.parts.erase k, k - 1 ≤ x := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with hx | hx
    · omega
    · have := hkin x (Multiset.mem_of_mem_erase hx)
      omega
  have h1 : m - 1 ≤ k - 1 := lowb (k - 1) (ep ▸ Multiset.mem_cons_self _ _)
  have h2 : k - 1 ≤ m - 1 := lowc (m - 1) (ep.symm ▸ Multiset.mem_cons_self _ _)
  have hmk : m = k := by omega
  subst hmk
  have er : b.parts.erase m = c.parts.erase m := (Multiset.cons_inj_right _).mp ep
  apply Nat.Partition.ext
  rw [← Multiset.cons_erase hm, ← Multiset.cons_erase hk, er]

theorem dbl (j : ℕ) : Fintype.card (Nat.Partition (j + 1)) ≤ 2 * Fintype.card (Nat.Partition j) := by
  classical
  let f : Nat.Partition (j + 1) → Nat.Partition j ⊕ Nat.Partition j := fun b =>
    if h : 1 ∈ b.parts then Sum.inl (eraseOne j b h) else Sum.inr (lowerMin j b h)
  have hf : Function.Injective f := by
    intro b c e
    by_cases hb : 1 ∈ b.parts <;> by_cases hc : 1 ∈ c.parts <;>
      simp only [f, hb, hc, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at e
    · apply Nat.Partition.ext
      have ep := congrArg Nat.Partition.parts e
      simp only [eraseOne] at ep
      rw [← Multiset.cons_erase hb, ← Multiset.cons_erase hc, ep]
    · exact lowerMin_inj j b c hb hc e
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum] at this
  omega

end OMA.A330996H2

theorem OMA.solution : OMA.R_oeis_a330996_R1.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact OMA.A330996H2.conv n
  · intro j
    exact OMA.A330996H2.dbl j
  · intro n
    exact OMA.A330996H2.q_pos n
