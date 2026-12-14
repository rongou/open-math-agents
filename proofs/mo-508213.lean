import OMAStatements.S_mo_508213
import Mathlib

open OMA.S_mo_508213 in
theorem OMA.partialAlt_succ (l : List ℤ) (k : ℕ) :
    partialAlt l (k + 1) = l.getD k 0 - partialAlt l k := by
  unfold partialAlt
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
  have : ∀ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * l.getD (j - 1) 0
      = -((-1) ^ (k - j) * l.getD (j - 1) 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  ring

open OMA.S_mo_508213 in
theorem OMA.part1 : ∀ l : List ℤ, (∀ x ∈ l, 0 < x) → Valid l →
      ∀ i, i < l.length → l.getD i 0 = 1 → i = 0 ∨ i = l.length - 1 := by
  intro l _ hv i hi h1
  by_contra hne
  rw [not_or] at hne
  have h1' := hv.2 i (by omega) (by omega)
  have h2 := hv.2 (i + 1) (by omega) (by omega)
  rw [OMA.partialAlt_succ, h1] at h2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_508213.main := by
  refine ⟨OMA.part1, ?_⟩
  rintro ⟨l, hp, hv⟩
  have hlen := hp.length_eq
  have hpos : ∀ x ∈ l, 0 < x := by
    intro x hx
    have := hp.mem_iff.mp hx
    simp at this
    omega
  have key := OMA.part1 l hpos hv
  have hc := hp.count_eq 1
  match l, hlen, key, hc with
  | [a, b, c, d, e, f], _, key, hc =>
    have hb : b ≠ 1 := fun h => by have := key 1 (by simp) (by simpa using h); simp at this
    have hc' : c ≠ 1 := fun h => by have := key 2 (by simp) (by simpa using h); simp at this
    have hd : d ≠ 1 := fun h => by have := key 3 (by simp) (by simpa using h); simp at this
    have he : e ≠ 1 := fun h => by have := key 4 (by simp) (by simpa using h); simp at this
    simp [List.count_cons, hb, hc', hd, he] at hc
    split_ifs at hc <;> omega
