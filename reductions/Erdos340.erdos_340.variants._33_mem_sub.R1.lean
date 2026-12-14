import FormalConjectures.ErdosProblems.«340»

/-!
# A reduction for the difference 33 in Erdős Problem 340

In a Sidon set a positive difference determines its endpoints. Once the differences 1 through 32
have occurred, a later term that can be extended by 33 must have its next term exactly 33 away.

Credit: @UCHAkerman
-/

namespace OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1

open Finset
open scoped Pointwise

private abbrev greedyPrefix (n : ℕ) : Finset ℕ := (greedySidon.aux n).1.1

private theorem prefix_succ (n : ℕ) :
    greedyPrefix (n + 1) = greedyPrefix n ∪ {greedySidon (n + 1)} := rfl

private theorem mem_prefix {n x : ℕ} :
    x ∈ greedyPrefix n ↔ ∃ i ≤ n, greedySidon i = x := by
  induction n with
  | zero => simp [greedyPrefix, greedySidon, greedySidon.aux, eq_comm]
  | succ n ih =>
    rw [prefix_succ, Finset.mem_union, ih, Finset.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.le.step hi, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact Or.inr rfl
      · exact Or.inl ⟨i, Nat.le_of_lt_succ hi, rfl⟩

private theorem next_search (n : ℕ) (hmax : ∀ y ∈ greedyPrefix n, y ≤ greedySidon n) :
    greedySidon (n + 1) =
      (greedySidon.go (greedyPrefix n) (greedySidon.aux n).1.2 (greedySidon n + 1)).1 := by
  have hmem : greedySidon n ∈ greedyPrefix n := mem_prefix.mpr ⟨n, le_rfl, rfl⟩
  have hn : (greedyPrefix n).Nonempty := ⟨greedySidon n, hmem⟩
  have heq : (greedyPrefix n).max' hn = greedySidon n :=
    le_antisymm (Finset.max'_le _ _ _ hmax) (Finset.le_max' _ _ hmem)
  change (greedySidon.go _ _ (if h : (greedyPrefix n).Nonempty then
    (greedyPrefix n).max' h + 1 else greedySidon n)).1 = _
  rw [dif_pos hn, heq]

private theorem prefix_le (n : ℕ) : ∀ y ∈ greedyPrefix n, y ≤ greedySidon n := by
  induction n with
  | zero => simp [greedyPrefix, greedySidon, greedySidon.aux]
  | succ n ih =>
    intro y hy
    rw [prefix_succ, Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with hy | rfl
    · rw [next_search n ih]
      have hstep := (greedySidon.go (greedyPrefix n) (greedySidon.aux n).1.2
        (greedySidon n + 1)).2.1
      exact (ih y hy).trans (Nat.le_of_succ_le hstep)
    · exact le_rfl

private theorem next_term (n : ℕ) :
    greedySidon n < greedySidon (n + 1) ∧
      ∀ x, greedySidon n < x → IsSidon ((greedyPrefix n : Set ℕ) ∪ {x}) →
        greedySidon (n + 1) ≤ x := by
  let s := greedySidon.go (greedyPrefix n) (greedySidon.aux n).1.2 (greedySidon n + 1)
  rw [next_search n (prefix_le n)]
  refine ⟨s.2.1, fun x hx hS => ?_⟩
  have hnot : x ∉ greedyPrefix n := fun h => (not_le_of_gt hx) (prefix_le n x h)
  have hn : (greedyPrefix n).Nonempty := ⟨greedySidon n, mem_prefix.mpr ⟨n, le_rfl, rfl⟩⟩
  simp only [greedySidon.go, dif_pos hn]
  exact Nat.find_min' _ ⟨hx, hnot, by simpa using hS⟩

/-- Each positive gap below 33 is realized among the first 22 terms. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 33 →
    ∃ i j : ℕ, j ≤ 21 ∧ greedySidon j = greedySidon i + d

/-- At some term from index 21 onward, adding 33 gives a candidate with no sum collision
against the terms already chosen. -/
def H2 : Prop :=
  ∃ n : ℕ, 21 ≤ n ∧
    ∀ i j k : ℕ, i ≤ n → j ≤ n → k ≤ n →
      greedySidon n + 33 + greedySidon i ≠ greedySidon j + greedySidon k

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340.variants._33_mem_sub := by
  intro hshort hcandidate
  obtain ⟨n, hn, hsum⟩ := hcandidate
  have hmono : StrictMono greedySidon := strictMono_nat_of_lt_succ fun m => (next_term m).1
  have hS : IsSidon ((greedyPrefix n : Set ℕ) ∪ {greedySidon n + 33}) := by
    apply (Set.IsSidon.insert (greedySidon.aux n).1.2).2
    refine Or.inr fun a ha b hb => ⟨?_, fun c hc => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_prefix.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_prefix.mp hb
      have := hmono.monotone hi
      have := hmono.monotone hj
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_prefix.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_prefix.mp hb
      obtain ⟨k, hk, rfl⟩ := mem_prefix.mp hc
      exact hsum i j k hi hj hk
  have hle := (next_term n).2 (greedySidon n + 33) (by omega) hS
  have hlt := (next_term n).1
  have heq : greedySidon (n + 1) = greedySidon n + 33 := by
    by_contra hne
    let d := greedySidon (n + 1) - greedySidon n
    obtain ⟨i, j, hj, hij⟩ := hshort d (by dsimp [d]; omega) (by dsimp [d]; omega)
    have hi : i < j := hmono.lt_iff_lt.mp (by dsimp [d] at hij; omega)
    have hj' : j < n + 1 := by omega
    have hcollision := (greedySidon.aux (n + 1)).1.2
      _ (mem_prefix.mpr ⟨n + 1, le_rfl, rfl⟩)
      _ (mem_prefix.mpr ⟨j, hj'.le, rfl⟩)
      _ (mem_prefix.mpr ⟨i, (hi.trans hj').le, rfl⟩)
      _ (mem_prefix.mpr ⟨n, Nat.le_succ n, rfl⟩)
      (by dsimp [d] at hij; omega)
    exact hcollision.elim (fun h => (hmono hj').ne h.1.symm) (fun h => hlt.ne h.1.symm)
  rw [show (33 : ℕ) = greedySidon (n + 1) - greedySidon n by omega]
  exact Set.sub_mem_sub (Set.mem_range_self (n + 1)) (Set.mem_range_self n)

end OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1
