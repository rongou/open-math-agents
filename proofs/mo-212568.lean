import OMAStatements.S_mo_212568

open OMA.S_mo_212568

namespace OMA.P_mo_212568

def bit (b : Bool) : ℕ := if b = true then 1 else 0

lemma row_eq {n} (A : Fin n → Fin n → Bool) i :
    rowSum A i = ∑ j, bit (A i j) := by
  exact Finset.card_filter _ _

lemma col_eq {n} (A : Fin n → Fin n → Bool) j :
    colSum A j = ∑ i, bit (A i j) := by
  exact Finset.card_filter _ _

lemma total_col {n} (A : Fin n → Fin n → Bool) :
    total A = ∑ j, colSum A j := by
  simp only [total, row_eq, col_eq]
  exact Finset.sum_comm

def comp {n} (A : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => !A i j

lemma sum_comp {n} (f : Fin n → Bool) :
    (∑ i, bit (!f i)) + (∑ i, bit (f i)) = n := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases f i <;> decide
    _ = n := by simp

lemma comp_row {n} (A : Fin n → Fin n → Bool) i :
    rowSum (comp A) i + rowSum A i = n := by
  simp only [row_eq, comp]
  exact sum_comp _

lemma comp_col {n} (A : Fin n → Fin n → Bool) j :
    colSum (comp A) j + colSum A j = n := by
  simp only [col_eq, comp]
  exact sum_comp _

lemma comp_mem {n} (A : Fin n → Fin n → Bool) (h : A ∈ T n) :
    comp A ∈ T n := by
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at *
  intro i j he
  exact h i j (by have hr := comp_row A i; have hc := comp_col A j; omega)

lemma comp_total {n} (A : Fin n → Fin n → Bool) :
    total (comp A) + total A = n * n := by
  rw [total, total, ← Finset.sum_add_distrib]
  simp only [comp_row]
  simp

lemma comp_inj {n} : Function.Injective (@comp n) := by
  intro A B h
  funext i j
  have he := congrFun (congrFun h i) j
  simpa [comp] using he

lemma odd_count {n} (hn : Odd n) :
    ((T n).filter (fun A => Even (total A))).card =
      ((T n).filter (fun A => Odd (total A))).card := by
  have hnn : Odd (n * n) := hn.mul hn
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn comp _ comp_inj.injOn
    intro A ha
    have h := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨comp_mem A h.1, ?_⟩
    have he := comp_total A
    have hp := h.2
    simp only [Nat.even_iff, Nat.odd_iff] at hp hnn ⊢
    omega
  · apply Finset.card_le_card_of_injOn comp _ comp_inj.injOn
    intro A ha
    have h := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨comp_mem A h.1, ?_⟩
    have he := comp_total A
    have hp := h.2
    simp only [Nat.even_iff, Nat.odd_iff] at hp hnn ⊢
    omega

lemma even_fix (m : ℕ) : Even (m + bit (decide (Odd m))) := by
  by_cases h : Odd m
  · simp [bit, h, Nat.even_iff, Nat.odd_iff] at *
  · simpa [bit, h] using (Nat.not_odd_iff_even.mp h)

lemma odd_fix (m : ℕ) : Odd (m + bit (decide (Even m))) := by
  by_cases h : Even m
  · simp [bit, h, Nat.even_iff, Nat.odd_iff] at *
  · simpa [bit, h] using (Nat.not_even_iff_odd.mp h)

def extend {k} (B : Fin k → Fin k → Bool) : Fin (k+1) → Fin (k+1) → Bool :=
  let bottom := fun j : Fin k => decide (Even (colSum B j))
  Fin.lastCases
    (Fin.lastCases (decide (Odd (∑ j, bit (bottom j)))) bottom)
    (fun i => Fin.lastCases (decide (Odd (rowSum B i))) (B i))

lemma extend_rows {k} (B : Fin k → Fin k → Bool) (i : Fin (k+1)) :
    Even (rowSum (extend B) i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [row_eq, Fin.sum_univ_castSucc, extend, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact even_fix _
  | cast j =>
    simp only [row_eq, Fin.sum_univ_castSucc, extend, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact even_fix _

lemma extend_cols {k} (B : Fin k → Fin k → Bool) (j : Fin k) :
    Odd (colSum (extend B) j.castSucc) := by
  simp only [col_eq, Fin.sum_univ_castSucc, extend, Fin.lastCases_last, Fin.lastCases_castSucc]
  exact odd_fix _

lemma extend_total {k} (B : Fin k → Fin k → Bool) : Even (total (extend B)) := by
  unfold total
  rw [Finset.even_sum_iff_even_card_odd]
  simp [← Nat.not_even_iff_odd, extend_rows]

lemma extend_last {k} (hk : Odd k) (B : Fin k → Fin k → Bool) :
    Odd (colSum (extend B) (Fin.last k)) := by
  have hs : Odd (∑ j : Fin k, colSum (extend B) j.castSucc) := by
    rw [Finset.odd_sum_iff_odd_card_odd]
    simpa [extend_cols] using hk
  have ht := extend_total B
  rw [total_col, Fin.sum_univ_castSucc] at ht
  simp only [Nat.even_iff, Nat.odd_iff] at ht hs ⊢
  omega

lemma even_count {k} (hk : Odd k) :
    2 ^ (k ^ 2) ≤ ((T (k+1)).filter (fun A => Even (total A))).card := by
  have hn : (Finset.univ : Finset (Fin k → Fin k → Bool)).card = 2 ^ (k ^ 2) := by
    simp [Fintype.card_fun, ← pow_mul, pow_two]
  rw [← hn]
  apply Finset.card_le_card_of_injOn extend
  · intro B _
    refine Finset.mem_filter.mpr ⟨?_, extend_total B⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i j he
    have hr := extend_rows B i
    have hc : Odd (colSum (extend B) j) := by
      induction j using Fin.lastCases with
      | last => exact extend_last hk B
      | cast j => exact extend_cols B j
    rw [he] at hr
    exact (Nat.not_even_iff_odd.mpr hc) hr
  · intro A _ B _ h
    funext i j
    simpa [extend] using congrFun (congrFun h i.castSucc) j.castSucc

end OMA.P_mo_212568

open OMA.P_mo_212568

theorem OMA.solution : type_of% @OMA.S_mo_212568.main := by
  intro n
  refine ⟨odd_count, ?_⟩
  intro he hp
  cases n with
  | zero => omega
  | succ k =>
    have hk : Odd k := by
      simp only [Nat.even_iff, Nat.odd_iff] at *
      omega
    simpa using even_count hk
