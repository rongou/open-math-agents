import OMAStatements.S_oeis_a340138
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole

namespace OMA.P_oeis_a340138

open OMA.S_oeis_a340138

private lemma root_le_nine (x : ℕ) : root x ≤ 9 := by unfold root; split <;> omega

private lemma ten_pow_mod_nine : ∀ m : ℕ, 10 ^ m % 9 = 1
  | 0 => rfl
  | m + 1 => by rw [pow_succ, Nat.mul_mod, ten_pow_mod_nine m]

private lemma term_succ_mem (n : ℕ) :
    term (n + 1) ∉ history n ∧ 0 < term (n + 1) ∧ hasDigit (term (n + 1)) (root (term n)) := by
  have hne : {y : ℕ | y ∉ history n ∧ 0 < y ∧ hasDigit y (root ((history n).headD 0))}.Nonempty := by
    let d := root ((history n).headD 0)
    have hd : d ≤ 9 := root_le_nine _
    let k := (history n).sum + 1
    have h1 : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ 10 (by decide)
    have hlt : k + 1 < 10 ^ (k + 1) := Nat.lt_pow_self (by decide : 1 < 10)
    refine ⟨10 ^ (k + 1) + d, fun hmem => ?_, by omega, ⟨0, by omega, by rw [pow_zero, Nat.div_one, pow_succ]; omega⟩⟩
    have hle : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons a t ih =>
        intro x hx; simp only [List.mem_cons, List.sum_cons] at hx ⊢
        rcases hx with rfl | h
        · omega
        · have := ih h; omega
    have := hle hmem; dsimp only [k] at this hlt; omega
  exact Nat.sInf_mem hne

private lemma mem_history_iff (n x : ℕ) : x ∈ history n ↔ ∃ i ≤ n, term i = x := by
  induction n with
  | zero =>
    simp only [history, List.mem_singleton]
    constructor
    · intro h; exact ⟨0, le_rfl, by simp [term, history, h]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : i = 0 := by omega
      simp [term, history]
  | succ n ih =>
    simp only [history, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun h => ⟨n + 1, le_rfl, h.symm⟩) fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩,
      fun ⟨i, hi, h⟩ => (Nat.eq_or_lt_of_le hi).elim (fun e => Or.inl (by rw [← h, e]; rfl))
        (fun lt => Or.inr ⟨i, by omega, h⟩)⟩

private lemma term_inj : Function.Injective term := by
  intro i j hij
  by_contra hne
  have hlt : ∀ a b, a < b → term a ≠ term b := fun a b hab h =>
    (term_succ_mem (b - 1)).1 (by rw [show b - 1 + 1 = b by omega, ← h, mem_history_iff]; exact ⟨a, by omega, rfl⟩)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hlt i j h hij
  · exact hlt j i h hij.symm

private lemma mem_range_of_inf {d m : ℕ} (hinf : {n : ℕ | root (term n) = d}.Infinite)
    (hm : 0 < m) (hdig : hasDigit m d) : ∃ n : ℕ, term n = m := by
  by_contra hnot; push Not at hnot
  have hsub : (fun n => term (n + 1)) '' {n | root (term n) = d} ⊆ (Finset.range (m + 1) : Set ℕ) := by
    rintro _ ⟨n, hn, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    have hle : term (n + 1) ≤ m := Nat.sInf_le ⟨fun h => by
      obtain ⟨i, _, hi⟩ := (mem_history_iff n m).mp h; exact hnot i hi, hm, by
      show hasDigit m (root (term n)); rwa [hn]⟩
    omega
  exact (hinf.image (term_inj.comp fun _ _ h => by omega).injOn) ((Finset.finite_toSet _).subset hsub)

theorem main_proof : type_of% @OMA.S_oeis_a340138.main := by
  refine ⟨term_inj, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, rfl⟩
  · have hnz : ∀ m, 0 < m → ∃ d, 1 ≤ d ∧ d ≤ 9 ∧ hasDigit m d := by
      intro m; induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        by_cases h10 : m < 10
        · exact ⟨m, by omega, by omega, 0, by rw [pow_zero]; omega, by rw [pow_zero, Nat.div_one]; omega⟩
        · obtain ⟨d, hd1, hd9, j, hjl, hjd⟩ := ih (m / 10) (by omega) (by omega)
          exact ⟨d, hd1, hd9, j + 1, by rw [pow_succ']; have := Nat.mul_le_mul_left 10 hjl; omega,
            by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
    obtain ⟨r, hr1, hr9, hdig⟩ := hnz m hm
    have hex_inf : ∃ d ≤ 9, {n | root (term n) = d}.Infinite := by
      by_contra hall; push Not at hall
      have hfin : (⋃ d ∈ (Finset.range 10 : Finset ℕ), {n | root (term n) = d}).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet _) fun d hd => hall d (by simp at hd; omega)
      exact Set.infinite_univ (hfin.subset fun n _ => by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
        exact ⟨root (term n), by have := root_le_nine (term n); omega, rfl⟩)
    obtain ⟨d0, hd0, hd_inf⟩ := hex_inf
    let c := (r + 17 - d0) % 9
    have hex : ∀ k : ℕ, ∃ n, term n = 10 ^ (k + 2) + d0 * 10 + c := fun k => by
      have h100 : 10 ^ (k + 2) = 100 * 10 ^ k := by rw [pow_succ, pow_succ]; omega
      have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
      exact mem_range_of_inf hd_inf (by omega) ⟨1, by rw [pow_one]; omega, by rw [pow_one, h100]; omega⟩
    choose g hg using hex
    have hinf_r : {n | root (term n) = r}.Infinite := by
      have hg_inj : Function.Injective g := fun k1 k2 h => by
        have h1 : 10 ^ (k1 + 2) + d0 * 10 + c = 10 ^ (k2 + 2) + d0 * 10 + c := by rw [← hg k1, ← hg k2, h]
        have := Nat.pow_right_injective (by decide : 2 ≤ 10) (by omega : 10 ^ (k1 + 2) = 10 ^ (k2 + 2))
        omega
      refine (Set.infinite_range_of_injective hg_inj).mono ?_
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq, hg k, root]
      have := ten_pow_mod_nine (k + 2); have := Nat.one_le_pow (k + 2) 10 (by decide)
      rw [if_neg (by omega)]; omega
    exact mem_range_of_inf hinf_r hm hdig

end OMA.P_oeis_a340138

theorem OMA.solution : type_of% @OMA.S_oeis_a340138.main := OMA.P_oeis_a340138.main_proof
