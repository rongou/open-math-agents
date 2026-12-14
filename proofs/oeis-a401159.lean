import OMAStatements.S_oeis_a401159
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
For any column capacity and any number of columns, count the rows present
in every column by their binomial moments. Fixing a set of k rows forces
each column independently to contain it. This gives a single formula for
every k and column count, with the original three-column count as a consequence.

Original statement by aaaaaaaa-d (#5200). The column encoding and original
three-column incidence count are due to caa1982 (#6077).
For @follperson, OpenAI Codex (gpt-6.2-astra) generalized the incidence
formula and formalized the new counting argument.
-/
namespace A401159Aux

open Finset

def columns (n cap : ℕ) : Finset (Finset (Fin n)) := univ.filter (fun s => s.card ≤ cap)

abbrev P (n : ℕ) := columns n 2

def toCols (n m : ℕ) : (Fin n → Fin m → Bool) ≃ (Fin m → Finset (Fin n)) where
  toFun A j := univ.filter (fun i => A i j = true)
  invFun c i j := decide (i ∈ c j)
  left_inv A := by funext i j; simp
  right_inv c := by funext j; ext i; simp

abbrev Good (n m : ℕ) (c : Fin m → Finset (Fin n)) : Prop :=
  ∀ i, (univ.filter (fun j => i ∈ c j)).card ≤ 2

theorem T_eq (n m : ℕ) : OMA.S_oeis_a401159.T n m =
    ((Fintype.piFinset (fun _ : Fin m => P n)).filter (fun c => Good n m c)).card := by
  classical
  unfold OMA.S_oeis_a401159.T
  rw [Fintype.card_congr ((toCols n m).subtypeEquiv
    (p := fun A => OMA.S_oeis_a401159.Admissible A)
    (q := fun c => (∀ j, (c j).card ≤ 2) ∧ Good n m c) ?_)]
  · rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext c
    simp [P, columns, Fintype.mem_piFinset]
  · intro A
    simp [OMA.S_oeis_a401159.Admissible, toCols, Good]

theorem card_P (n : ℕ) : (P n).card = 1 + n + n.choose 2 := by
  have : P n = (range 3).biUnion (fun k => powersetCard k (univ : Finset (Fin n))) := by
    ext s; simp [P, columns, mem_powersetCard]; omega
  rw [this, card_biUnion]
  · simp [sum_range_succ, card_powersetCard]
  · intro a _ b _ hab
    exact pairwise_disjoint_powersetCard _ hab

theorem T2 (n : ℕ) : OMA.S_oeis_a401159.T n 2 = (1 + n + n.choose 2)^2 := by
  rw [T_eq, filter_true_of_mem, Fintype.card_piFinset]
  · simp [card_P]
  · intro c _ i
    calc _ ≤ Fintype.card (Fin 2) := card_le_univ _
      _ = 2 := by simp

def X (n m cap : ℕ) := Fintype.piFinset (fun _ : Fin m => columns n cap)

def common {n m : ℕ} (c : Fin m → Finset (Fin n)) :=
  univ.filter (fun i => ∀ j, i ∈ c j)

/-- The number of permitted columns containing a prescribed set of rows. -/
theorem extensions {n : ℕ} (cap : ℕ) (s : Finset (Fin n)) :
    ((columns n cap).filter (s ⊆ ·)).card =
      ∑ b ∈ Icc s.card cap, (n - s.card).choose (b - s.card) := by
  let layer := fun b => (univ.powersetCard b).filter (s ⊆ ·)
  have eq : (columns n cap).filter (s ⊆ ·) = (Icc s.card cap).biUnion layer := by
    ext t
    simp only [columns, layer, mem_biUnion, mem_filter, mem_powersetCard, subset_univ,
      mem_univ, mem_Icc, true_and]
    constructor
    · rintro ⟨ht, hs⟩
      exact ⟨t.card, ⟨card_le_card hs, ht⟩, rfl, hs⟩
    · rintro ⟨b, ⟨_, hb⟩, rfl, hs⟩
      exact ⟨hb, hs⟩
  rw [eq, card_biUnion]
  · apply sum_congr rfl
    intro b hb
    simpa [layer] using card_filter_powersetCard_subset s univ b (subset_univ _) (mem_Icc.mp hb).1
  · intro a _ b _ hab
    exact (pairwise_disjoint_powersetCard _ hab).mono (filter_subset _ _) (filter_subset _ _)

/-- Binomial moments of the number of rows covered by every column. -/
theorem moment (n m cap k : ℕ) :
    ∑ t ∈ X n m cap, (common t).card.choose k =
      n.choose k * (∑ b ∈ Icc k cap, (n-k).choose (b-k)) ^ m := by
  let sets := (univ : Finset (Fin n)).powersetCard k
  calc
    _ = ∑ t ∈ X n m cap, ∑ s ∈ sets, if s ⊆ common t then 1 else 0 := by
      apply sum_congr rfl
      intro t _
      rw [← card_powersetCard, ← card_filter]
      congr 1
      ext s
      simp [sets, mem_powersetCard]
      tauto
    _ = ∑ s ∈ sets, ∑ t ∈ X n m cap, if s ⊆ common t then 1 else 0 := sum_comm
    _ = ∑ _s ∈ sets, (∑ b ∈ Icc k cap, (n-k).choose (b-k)) ^ m := by
      apply sum_congr rfl
      intro s hs
      have hk := (mem_powersetCard.mp hs).2
      have sub (t : Fin m → Finset (Fin n)) : s ⊆ common t ↔ ∀ j, s ⊆ t j := by
        simp only [common, subset_iff, mem_filter, mem_univ, true_and]
        exact ⟨fun h j a ha => h ha j, fun h a ha j => h j ha⟩
      have eq : (X n m cap).filter (s ⊆ common ·) =
          Fintype.piFinset (fun _ : Fin m => (columns n cap).filter (s ⊆ ·)) := by
        ext t
        simp [X, sub, Fintype.mem_piFinset, forall_and]
      rw [← card_filter, eq, Fintype.card_piFinset]
      simp [extensions, hk]
    _ = _ := by simp [sets, card_powersetCard]

/-- Inclusion-exclusion stops after pairs because each column has capacity two. -/
theorem empty_common (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ((X n m 2).filter (fun t => common t = ∅)).card + n * n^m =
      (1+n+n.choose 2)^m + n.choose 2 := by
  have h1 := moment n m 2 1
  have h2 := moment n m 2 2
  have s1 : Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  simp [s1, show 1 + (n-1) = n by omega] at h1
  simp at h2
  have hX : (X n m 2).card = (1+n+n.choose 2)^m := by
    change (Fintype.piFinset (fun _ : Fin m => P n)).card = _
    simp [Fintype.card_piFinset, card_P]
  rw [← h1, ← hX, ← h2, card_filter, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  let j : Fin m := ⟨0, hm⟩
  have sub : common t ⊆ t j := fun _ ha => (mem_filter.mp ha).2 j
  have hb := (card_le_card sub).trans (mem_filter.mp (Fintype.mem_piFinset.mp ht j)).2
  rw [if_congr card_eq_zero.symm rfl rfl]
  generalize (common t).card = b at hb ⊢
  interval_cases b <;> simp

theorem key3 (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a401159.T n 3 + n * n^3 = (1+n+n.choose 2)^3 + n.choose 2 := by
  rw [T_eq, ← empty_common n 3 hn (by decide)]
  congr 2
  apply filter_congr
  intro t _
  simp only [Good, common, filter_eq_empty_iff, mem_univ, true_implies]
  apply forall_congr'
  intro i
  have hle := card_le_univ (univ.filter (fun j : Fin 3 => i ∈ t j))
  simp only [Fintype.card_fin] at hle
  have hiff := @card_filter_eq_iff _ (univ : Finset (Fin 3)) (fun j => i ∈ t j) _
  simp only [card_univ, Fintype.card_fin, mem_univ, true_implies] at hiff
  rw [← hiff]
  omega

theorem T3 (n : ℕ) (hn : 0 < n) : 8 * OMA.S_oeis_a401159.T n 3 =
    8 + 8 * n + 22 * n ^ 2 + 13 * n ^ 3 + n ^ 4 + 3 * n ^ 5 + n ^ 6 := by
  have h1 := key3 n hn
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  set c := (k + 1).choose 2
  set G := OMA.S_oeis_a401159.T (k + 1) 3
  have h1' : (G : ℤ) + (k + 1) * (k + 1) ^ 3 = (1 + (k + 1) + c) ^ 3 + c := by exact_mod_cast h1
  have h2' : (2 * c : ℤ) = (k + 1) * k := by exact_mod_cast h2
  have : (8 * G : ℤ) = 8 + 8 * (k + 1) + 22 * (k + 1) ^ 2 + 13 * (k + 1) ^ 3 + (k + 1) ^ 4 +
      3 * (k + 1) ^ 5 + (k + 1) ^ 6 := by
    have scale : (2 : ℤ) * (1 + (k + 1) + c) = 2 + (k + 1) + (k + 1)^2 := by
      linarith only [h2']
    have cube := congrArg (fun z : ℤ => z^3) scale
    nlinarith only [h1', h2', cube]
  exact_mod_cast this

end A401159Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a401159.main := by
  exact ⟨fun n _ => A401159Aux.T2 n, fun n h => A401159Aux.T3 n (by omega)⟩
