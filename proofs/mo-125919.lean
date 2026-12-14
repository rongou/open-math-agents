import OMAStatements.S_mo_125919
import Mathlib

/-!
Let `S_j` be the set of matrices whose column `j` is null, and `R` the set of matrices with no null
row. Inclusion-exclusion over the columns gives
`count = Σ_{t ⊆ [n]} (-1)^|t| #(R ∩ ⋂_{j ∈ t} S_j)`.

A matrix lies in `R ∩ ⋂_{j ∈ t} S_j` iff each of its rows is nonzero and vanishes on `t`. There
are `2^(n - |t|) - 1` such rows, so this term is `(2^(n - |t|) - 1)^m`. Grouping the subsets `t`
by their size gives the formula.
-/


open OMA.S_mo_125919 Finset

/-- Rows vanishing on `t` and not identically zero. -/
def rows (n : ℕ) (t : Finset (Fin n)) : Finset (Fin n → Bool) :=
  {r | (∃ j, r j = true) ∧ ∀ j ∈ t, r j = false}

lemma card_zero_on (n : ℕ) (t : Finset (Fin n)) :
    #({r | ∀ j ∈ t, r j = false} : Finset (Fin n → Bool)) = 2 ^ (n - #t) := by
  have h : ({r | ∀ j ∈ t, r j = false} : Finset (Fin n → Bool)) =
      Fintype.piFinset fun j => if j ∈ t then {false} else univ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hr j
      split_ifs with hj
      · simp [hr j hj]
      · simp
    · intro hr j hj
      have := hr j
      rw [if_pos hj] at this
      simpa using this
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ j : Fin n, #(if j ∈ t then ({false} : Finset Bool) else univ) =
      2 ^ (if j ∈ t then 0 else 1) := by
    intro j
    split_ifs <;> simp
  rw [prod_congr rfl fun j _ => h2 j, prod_pow_eq_pow_sum]
  congr 1
  calc (∑ i : Fin n, if i ∈ t then 0 else 1) = ∑ i : Fin n, if i ∈ tᶜ then 1 else 0 :=
        sum_congr rfl fun i _ => by by_cases h : i ∈ t <;> simp [h]
    _ = #tᶜ := by rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
    _ = n - #t := by rw [card_compl, Fintype.card_fin]

lemma card_rows (n : ℕ) (t : Finset (Fin n)) : #(rows n t) = 2 ^ (n - #t) - 1 := by
  have h : rows n t = ({r | ∀ j ∈ t, r j = false} : Finset (Fin n → Bool)).erase
      (fun _ => false) := by
    ext r
    simp only [rows, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨⟨j, hj⟩, h⟩
      refine ⟨fun h0 => ?_, h⟩
      rw [h0] at hj
      simp at hj
    · rintro ⟨hne, h⟩
      refine ⟨?_, h⟩
      by_contra hc
      push_neg at hc
      exact hne (funext fun j => by simpa using hc j)
  rw [h, card_erase_of_mem (by simp), card_zero_on]

theorem OMA.solution : type_of% @OMA.S_mo_125919.main := by
  intro m n
  set S : Fin n → Finset (Fin m → Fin n → Bool) := fun j => {f | ∀ i, f i j = false}
  set R : Finset (Fin m → Fin n → Bool) := {f | ∀ i, ∃ j, f i j = true}
  have hIE := inclusion_exclusion_sum_inf_compl (G := ℤ) univ S
    (fun f => if f ∈ R then 1 else 0)
  have hL : ∑ a ∈ univ.inf (fun j => (S j)ᶜ), (if a ∈ R then (1 : ℤ) else 0) = count m n := by
    rw [sum_boole, count]
    congr 2
    ext f
    simp only [mem_filter, mem_inf, mem_univ, true_and, mem_compl, S, R, forall_const]
    constructor
    · rintro ⟨hc, hr⟩
      refine ⟨hr, fun j => ?_⟩
      have := hc j
      push_neg at this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by simpa using hi⟩
    · rintro ⟨hr, hc⟩
      refine ⟨fun j => ?_, hr⟩
      obtain ⟨i, hi⟩ := hc j
      push_neg
      exact ⟨i, by simp [hi]⟩
  have hT : ∀ t : Finset (Fin n), ∑ a ∈ t.inf S, (if a ∈ R then (1 : ℤ) else 0) =
      ((2 ^ (n - #t) - 1 : ℕ) : ℤ) ^ m := by
    intro t
    rw [sum_boole]
    have : (t.inf S).filter (· ∈ R) = Fintype.piFinset fun _ : Fin m => rows n t := by
      ext f
      simp only [mem_filter, mem_inf, Fintype.mem_piFinset, rows, mem_univ, true_and, S, R]
      constructor
      · rintro ⟨hz, hr⟩ i
        exact ⟨hr i, fun j hj => hz j hj i⟩
      · intro h
        exact ⟨fun j hj i => (h i).2 j hj, fun i => (h i).1⟩
    rw [this, Fintype.card_piFinset_const, card_rows]
    push_cast
    rfl
  rw [← hL, hIE]
  simp_rw [hT]
  rw [sum_powerset_apply_card (fun k => (-1 : ℤ) ^ k • ((2 ^ (n - k) - 1 : ℕ) : ℤ) ^ m),
    card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_sub (Nat.one_le_two_pow), nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

