import OMAStatements.S_oeis_a134558

open Equiv (Perm)
open OMA.S_oeis_a134558 Finset

-- Problem: A134558: Array read by antidiagonals, a(n,k) = gamma(n+1,k)*e^k, where gamma(n,k) is the upper incomplete gamma function and e is the exponential constant 2.71828...
-- Upstream: formal-conjectures statements/oeis-a134558.lean:0 (declaration OMA.S_oeis_a134558.main)
-- Credit: @agchua (first proof); shorter proof by @CarrieYJL
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea (unchanged): the entry (sigma i, i) of the matrix is (if sigma i = i then k else 0) + 1,
-- so the product over i expands into the sum, over the subsets t of Fin n fixed pointwise by sigma,
-- of k^|t|. Exchanging the sums, the permutations fixing t pointwise are the permutations of the
-- complement of t, (n - |t|)! of them. Grouping the subsets by size gives
-- Sum_j binomial(n,j) (n-j)! k^j, which is the defining sum read backwards.

lemma A134558.p (n k : ℕ) (σ : Perm (Fin n)) :
    ∏ i, (if σ i = i then k + 1 else 1) =
      ∑ t ∈ univ.powerset, if ∀ i ∈ t, σ i = i then k ^ t.card else 0 := by
  rw [show ∏ i, (if σ i = i then k + 1 else 1) = ∏ i, ((if σ i = i then k else 0) + 1) from
    prod_congr rfl fun i _ => by split_ifs <;> rfl, prod_add]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_const_one, mul_one]
  split_ifs with h
  · rw [prod_congr rfl fun i hi => if_pos (h i hi), prod_const]
  · push_neg at h
    obtain ⟨i, hi, e⟩ := h
    exact prod_eq_zero hi (if_neg e)

lemma A134558.c (n : ℕ) (t : Finset (Fin n)) :
    (univ.filter fun σ : Perm (Fin n) => ∀ i ∈ t, σ i = i).card = (n - t.card).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr ((Equiv.subtypeEquivRight fun σ =>
    ⟨fun h a ha => h a (not_not.1 ha), fun h a ha => h a (not_not.2 ha)⟩).trans
    (Equiv.Perm.subtypeEquivSubtypePerm (· ∉ t)).symm), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_oeis_a134558.main := fun n k => by
  show ∑ σ : Perm (Fin n), ∏ i, (if σ i = i then k + 1 else 1) = _
  simp_rw [A134558.p]
  rw [sum_comm]
  simp_rw [← sum_filter, sum_const, smul_eq_mul, A134558.c]
  refine (sum_powerset_apply_card fun j => (n - j).factorial * k ^ j).trans ?_
  rw [card_univ, Fintype.card_fin, a]
  refine (sum_congr rfl fun j hj => ?_).trans (sum_range_reflect (fun m => m.factorial * n.choose m * k ^ (n - m)) _)
  have := mem_range.1 hj
  beta_reduce
  rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), smul_eq_mul]
  ring
