import OMAStatements.S_oeis_a001752
import Mathlib

-- Proof adapted from @aryamthecodebreaker.

namespace OMA.S_oeis_a001752

private def divisionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((j.val : ℤ) - i.val + 1) / 2

private theorem matrix_eq (n : ℕ) : M n = divisionMatrix n := by
  ext i j
  exact Int.fdiv_eq_ediv_of_nonneg _ (by decide)

private def w (i : ℕ) : ℕ := i ^ 2 / 2 / 2

private def weighted (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (m - i) * w i

private theorem w_add_two (i : ℕ) : w (i + 2) = w i + (i + 1) := by
  unfold w
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [show (i+2)^2 = i^2 + (i+1)*(2*2) by ring]
  exact Nat.add_mul_div_right _ _ (by decide)

private theorem sum_first (m : ℕ) :
    ∑ i ∈ Finset.range m, (i+1) = (m+1).choose 2 := by
  cases m with
  | zero => decide
  | succ m => simpa [Nat.choose_one_right] using Nat.sum_range_add_choose m 1

private theorem sum_weight (m : ℕ) :
    ∑ i ∈ Finset.range m, (m-i)*(i+1) = (m+2).choose 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have he : ∀ i ∈ Finset.range m, (m+1-i)*(i+1) = (m-i)*(i+1)+(i+1) := by
      intro i hi
      rw [show m+1-i = (m-i)+1 by have := Finset.mem_range.mp hi; omega, Nat.add_mul, one_mul]
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ih, sum_first]
    change (m+2).choose 3 + (m+1).choose 2 + (m+1-m)*(m+1) = (m+2+1).choose 3
    rw [Nat.choose_succ_succ' (m+2) 2,
      Nat.choose_succ_succ' (m+1) 1, Nat.choose_one_right]
    rw [show m+1-m=1 by omega, one_mul]
    simp only [show (1:ℕ)+1 = 2 by rfl, show (2:ℕ)+1 = 3 by rfl]
    omega

private theorem weighted_add_two (m : ℕ) :
    weighted (m+2) = weighted m + (m+2).choose 3 := by
  unfold weighted
  rw [show m+2=2+m by omega, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range 2, (2+m-i)*w i) = 0 := by norm_num [Finset.sum_range_succ,w]
  rw [hzero, zero_add, show (2+m).choose 3 = (m+2).choose 3 by rw [Nat.add_comm 2 m], ← sum_weight]
  have hg : ∀ i ∈ Finset.range m, (2+m-(2+i))*w (2+i) = (m-i)*w i+(m-i)*(i+1) := by
    intro i _
    rw [show 2+m-(2+i)=m-i by omega, show 2+i=i+2 by omega, w_add_two, Nat.mul_add]
  rw [Finset.sum_congr rfl hg, Finset.sum_add_distrib]

private theorem a_add_two (n : ℕ) : a (n+2) = a n + (n+5).choose 3 := by
  unfold a
  rw [show (n+2)/2+1=(n/2+1)+1 by omega, Finset.sum_range_succ']
  have hg : ∀ i ∈ Finset.range (n/2+1),
      (n+2-2*(i+1)+3).choose 3 = (n-2*i+3).choose 3 := by
    intro i hi
    congr 1 <;> omega
  rw [Finset.sum_congr rfl hg]
  simp [Nat.add_comm]

private theorem sequence_eq (n : ℕ) : a n = weighted (n+3) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [a_add_two, ih]
    exact (weighted_add_two (n+3)).symm


lemma pc2_eq (n : ℕ) :
    (Finset.univ : Finset (Fin n)).powersetCard 2 =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).image
        (fun p => ({p.1, p.2} : Finset (Fin n))) := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Prod.exists]
  constructor
  · intro h
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact ⟨x, y, h1, rfl⟩
    · exact ⟨y, x, h1, Finset.pair_comm _ _⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact Finset.card_pair hab.ne

lemma sum_pc2 (n : ℕ) (f : Finset (Fin n) → ℤ) :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, f s =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f {p.1, p.2} := by
  rw [pc2_eq, Finset.sum_image]
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
  simp only at h
  have he : ({a, b} : Set (Fin n)) = {c, d} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) h
  rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (lt_asymm hp hq).elim

lemma det2 (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) (hab : a < b) :
    (M.submatrix (Subtype.val : ({a, b} : Finset (Fin n)) → Fin n) Subtype.val).det =
      M a a * M b b - M a b * M b a := by
  have hne : a ≠ b := hab.ne
  let e : Fin 2 → ({a, b} : Finset (Fin n)) := fun k => ⟨![a, b] k, by fin_cases k <;> simp⟩
  have he : Function.Bijective e := by
    constructor
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [e, Subtype.ext_iff, hne, hne.symm] at hxy ⊢
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp [e]⟩
      · exact ⟨1, by simp [e]⟩
  let E := Equiv.ofBijective e he
  have := Matrix.det_submatrix_equiv_self E (M.submatrix (Subtype.val : ({a, b} : Finset (Fin n)) → Fin n) Subtype.val)
  rw [← this, Matrix.det_fin_two]
  simp [E, e, Matrix.submatrix_apply]

lemma gd (d : ℕ) :
    -(((d : ℤ) + 1) / 2 * ((1 - (d : ℤ)) / 2)) = (((d ^ 2 / 2) / 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have e1 : (((2 * k : ℕ) : ℤ) + 1) / 2 = k := by push_cast; omega
    have e2 : (1 - ((2 * k : ℕ) : ℤ)) / 2 = -(k : ℤ) := by push_cast; omega
    have e3 : (2 * k) ^ 2 / 2 / 2 = k * k := by
      have : (2 * k) ^ 2 = 4 * (k * k) := by ring
      rw [this]; generalize k * k = q; omega
    rw [e1, e2, e3]; push_cast; ring
  · have e1 : (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 = k + 1 := by push_cast; omega
    have e2 : (1 - ((2 * k + 1 : ℕ) : ℤ)) / 2 = -(k : ℤ) := by push_cast; omega
    have e3 : (2 * k + 1) ^ 2 / 2 / 2 = k * k + k := by
      have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      rw [this]; generalize k * k + k = q; omega
    rw [e1, e2, e3]; push_cast; ring

open Finset in
private theorem diagonalSum (n : ℕ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      w (p.2.val - p.1.val)) = weighted n := by
  classical
  calc
    _ = ∑ p ∈ (Ioo 0 n).sigma (fun d => range (n - d)), w p.1 := by
      refine sum_bij (fun p _ => ⟨p.2.val - p.1.val, p.1.val⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        have h : p.1.val < p.2.val := (mem_filter.mp hp).2
        have := p.2.isLt
        simp only [mem_sigma, mem_Ioo, mem_range]
        omega
      · intro p hp q hq he
        have hp' : p.1.val < p.2.val := (mem_filter.mp hp).2
        have hq' : q.1.val < q.2.val := (mem_filter.mp hq).2
        have hi := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
        have hd := congrArg Sigma.fst he
        exact Prod.ext (Fin.ext hi) (Fin.ext (by dsimp at hi hd; omega))
      · rintro ⟨d, i⟩ hi
        simp only [mem_sigma, mem_Ioo, mem_range] at hi
        refine ⟨(⟨i, by omega⟩, ⟨i + d, by omega⟩), ?_, by simp⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change i < i + d
        omega
    _ = weighted n := by
      rw [sum_sigma, weighted]
      simp only [sum_const, card_range, nsmul_eq_mul]
      apply sum_subset (fun i hi => mem_range.2 (mem_Ioo.1 hi).2)
      intro i hi hn
      have : i = 0 := by simp only [mem_Ioo, mem_range] at hi hn; omega
      simp [this, w]

private theorem coefficient (n : ℕ) (hn : 2 < n) :
    (divisionMatrix n).charpoly.coeff (n-2) = (a (n-3) : ℤ) := by
  have key := Matrix.charpoly_coeff_eq_sum_minors (divisionMatrix n) 2 (by simp; omega)
  rw [Fintype.card_fin] at key
  let weight (d : ℕ) : ℤ := w d
  have hdet (i j : Fin n) (hij : i < j) :
      ((divisionMatrix n).submatrix (Subtype.val : ({i,j} : Finset (Fin n)) → Fin n) Subtype.val).det =
        weight (j.val - i.val) := by
    rw [det2 n _ i j hij]
    have hle : i.val ≤ j.val := le_of_lt hij
    have h := gd (j.val - i.val)
    rw [Nat.cast_sub hle] at h
    have hz (x : ℤ) : (x - x + 1) / 2 = 0 := by omega
    simp only [divisionMatrix, hz, zero_mul, zero_sub]
    rw [show (i.val : ℤ) - j.val + 1 = 1 - (j.val - (i.val : ℤ)) by ring]
    exact h
  rw [key, sum_pc2 n (fun s => ((divisionMatrix n).submatrix (Subtype.val : s → Fin n) Subtype.val).det)]
  rw [Finset.sum_congr rfl (fun p hp => hdet p.1 p.2 (Finset.mem_filter.mp hp).2)]
  simp only [neg_one_sq, one_mul]
  change (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    (w (p.2.val - p.1.val) : ℤ)) = (a (n-3) : ℤ)
  rw [← Nat.cast_sum, diagonalSum, sequence_eq, show n - 3 + 3 = n by omega]

end OMA.S_oeis_a001752

open OMA.S_oeis_a001752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001752.main := by
  intro n hn
  rw [matrix_eq, coefficient n hn]
  simp
