import OMAStatements.S_mo_355709
import Mathlib

open OMA.S_mo_355709 in
def mo355709_cocyc : Finset Pair :=
  {({3},{1,3}),({3},{1,3,4}),({3},{1,3,5}),({4},{1,4}),({4},{2,4}),({4},{1,2,4}),({4},{1,3,4}),
   ({4},{2,4,5}),({5},{2,5}),({5},{3,5}),({5},{2,3,5}),({5},{2,4,5}),({3,4},{1,3,4}),
   ({3,5},{1,3,5}),({4,5},{2,4,5})}

open OMA.S_mo_355709 in
theorem mo355709_t1 : bd1 W1 = 0 := by
  funext v
  revert v
  unfold bd1 W1
  decide +kernel

open OMA.S_mo_355709 in
theorem mo355709_cocyc_even0 : ∀ a ∈ faces, ∀ b ∈ faces, ∀ c ∈ faces, a ⊂ b → b ⊂ c →
    ((mo355709_cocyc.filter fun e => e = (a, b) ∨ e = (b, c) ∨ e = (a, c)).card % 2 = 0) := by
  unfold mo355709_cocyc faces tri
  decide +kernel

open OMA.S_mo_355709 in
theorem mo355709_cocyc_even : ∀ t ∈ tris', ((mo355709_cocyc.filter fun e =>
    e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.1, t.2.2)).card : ZMod 2) = 0 := by
  rintro ⟨a, b, c⟩ ht
  simp only [tris', Finset.mem_filter, Finset.mem_product] at ht
  have := mo355709_cocyc_even0 a ht.1.1 b ht.1.2.1 c ht.1.2.2 ht.2.1 ht.2.2
  rw [ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
  exact this

open OMA.S_mo_355709 in
theorem mo355709_cocyc_W1 : (∑ e ∈ mo355709_cocyc, W1 e) = 1 := by
  unfold mo355709_cocyc W1 edges' faces tri
  decide +kernel

open OMA.S_mo_355709 in
theorem mo355709_t2 (y : Triple → ZMod 2) : bd2 y ≠ W1 := by
  intro h
  have h1 : (∑ e ∈ mo355709_cocyc, bd2 y e) = 0 := by
    unfold bd2
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mo355709_cocyc_even t ht, zero_mul]
  rw [h, mo355709_cocyc_W1] at h1
  exact one_ne_zero h1

open OMA.S_mo_355709 in
theorem mo355709_t3 (x : Pair → ZMod 2) : bd1 x ≠ W0 := by
  intro h
  have h1 : (∑ v, bd1 x v) = 0 := by
    unfold bd1
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : e.1 ≠ e.2 := by
      unfold edges' at he
      exact ne_of_ssubset (Finset.mem_filter.1 he).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun v : Finset (Fin 6) => v = e.1 ∨ v = e.2) = {e.1, e.2} := by
      ext v; simp
    rw [this, Finset.card_pair hne]
    have : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [this, zero_mul]
  have h2 : (∑ v, W0 v) = 1 := by
    unfold W0 faces tri
    decide +kernel
  rw [h, h2] at h1
  exact one_ne_zero h1

theorem OMA.solution : type_of% @OMA.S_mo_355709.main :=
  ⟨mo355709_t1, mo355709_t2, mo355709_t3⟩
