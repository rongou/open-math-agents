import OMAStatements.S_arxiv_2403_09497
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09497.main := by
  intro n a t ht i
  -- extend the exponent vector by zero to a sequence indexed by the naturals
  let b : ℕ → ℕ := fun k => if h : k < n then a ⟨k, h⟩ else 0
  let phi : (ℕ → ℕ) → (ℕ → ℕ) := fun c k => ∑ j ∈ Iic k, c j
  have hb : ∀ j : Fin n, b (j : ℕ) = a j := fun j => by simp [b]
  have key : ∀ (f : ℕ → ℕ) (i : Fin n),
      ∑ j ∈ Iic i, f (j : ℕ) = ∑ j ∈ Iic (i : ℕ), f j := by
    intro f i
    rw [← Fin.map_valEmbedding_Iic, sum_map]
    rfl
  -- the iterates on Fin n agree with the iterates on sequences
  have hiter : ∀ (s : ℕ) (i : Fin n),
      ((OMA.S_arxiv_2403_09497.sigma n)^[s] a) i = (phi^[s] b) (i : ℕ) := by
    intro s
    induction s with
    | zero => intro i; simp [hb]
    | succ s ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      show ∑ j ∈ Iic i, ((OMA.S_arxiv_2403_09497.sigma n)^[s] a) j
        = ∑ j ∈ Iic (i : ℕ), (phi^[s] b) j
      rw [← key]
      exact sum_congr rfl fun j _ => ih j
  -- the formula for sequences
  have hseq : ∀ (s k : ℕ),
      (phi^[s + 1] b) k = ∑ j ∈ Iic k, b j * Nat.choose (s + (k - j)) s := by
    intro s
    induction s with
    | zero =>
      intro k
      simp [phi]
    | succ s ih =>
      intro k
      rw [Function.iterate_succ_apply']
      show ∑ j ∈ Iic k, (phi^[s + 1] b) j = _
      induction k with
      | zero =>
        have e0 : Iic 0 = ({0} : Finset ℕ) := by ext x; simp
        simp [ih, e0]
      | succ k ihk =>
        have e1 : Iic (k + 1) = insert (k + 1) (Iic k) := by
          ext x; simp only [mem_Iic, mem_insert]; omega
        have hn : (k + 1) ∉ Iic k := by simp
        rw [e1, sum_insert hn, sum_insert hn, ihk, ih (k + 1), e1,
          sum_insert hn]
        have e2 : ∀ j ∈ Iic k, b j * Nat.choose (s + 1 + (k + 1 - j)) (s + 1)
            = b j * Nat.choose (s + (k + 1 - j)) s
              + b j * Nat.choose (s + 1 + (k - j)) (s + 1) := by
          intro j hj
          have hj' : j ≤ k := mem_Iic.mp hj
          have e3 : s + 1 + (k + 1 - j) = (s + (k + 1 - j)) + 1 := by omega
          have e4 : s + (k + 1 - j) = s + 1 + (k - j) := by omega
          rw [e3, Nat.choose_succ_succ, ← e4, mul_add]
        rw [sum_congr rfl e2, sum_add_distrib]
        simp only [Nat.sub_self, Nat.add_zero, Nat.choose_self]
        ring
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [hiter, hseq, ← key (fun j => b j * Nat.choose (s + ((i : ℕ) - j)) s)]
  exact sum_congr rfl fun j _ => by rw [hb]; simp
