import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1_H1_R1

open Finset
open scoped Classical

private noncomputable def monoCost {n : ℕ} (T : SimpleGraph (Fin n)) (c : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0

/-- Total edge count (ordered pairs `i < j`). -/
private noncomputable def edgeCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ T.Adj i j then (1 : ℕ) else 0

/-- Handshaking lemma in terms of `edgeCount`: `∑ v, T.degree v = 2 * edgeCount T`. -/
lemma sum_degree_eq_two_mul_edgeCount {n : ℕ} (T : SimpleGraph (Fin n)) :
    ∑ v : Fin n, T.degree v = 2 * edgeCount T := by
  have hdeg : ∀ v : Fin n, T.degree v = ∑ j : Fin n, if T.Adj v j then (1 : ℕ) else 0 := by
    intro v
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  simp_rw [hdeg, edgeCount, two_mul]
  have hsplit : ∀ i j : Fin n,
      (if T.Adj i j then (1 : ℕ) else 0) =
      (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
      (if j < i ∧ T.Adj i j then (1 : ℕ) else 0) := by
    intro i j
    by_cases hadj : T.Adj i j
    · have hne : i ≠ j := T.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hadj, hlt, not_lt_of_gt hlt]
      · simp [hadj, hgt, not_lt_of_gt hgt]
    · simp [hadj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [T.adj_comm]

/-- Cauchy-Schwarz for `ℕ`-valued functions on a `Finset`: `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℤ)) (fun i => (f i : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- For any graph `T` on `Fin n`, there is a 2-coloring with at most `edgeCount T / 2`
monochromatic edges (probabilistic / averaging method over all `c : Fin n → Bool`). -/
lemma exists_monoCost_le_half_edges {n : ℕ} (T : SimpleGraph (Fin n)) :
    ∃ c : Fin n → Bool, 2 * monoCost T c ≤ edgeCount T := by
  have hsum : ∑ c : Fin n → Bool, 2 * monoCost T c =
      (Fintype.card (Fin n → Bool)) * edgeCount T := by
    simp only [monoCost, edgeCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j ∧ T.Adj i j
    · simp only [h, true_and, if_true, mul_ite, mul_one, mul_zero]
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun c k => if k = i then !c k else c k
          invFun := fun c k => if k = i then !c k else c k
          left_inv := fun c => by ext k; dsimp; split_ifs <;> simp
          right_inv := fun c => by ext k; dsimp; split_ifs <;> simp }
      have hne : j ≠ i := ne_of_gt h.1
      have hpair : ∀ c : Fin n → Bool,
          (if c i = c j then (1 : ℕ) else 0) + (if flip c i = flip c j then (1 : ℕ) else 0) = 1 := by
        intro c
        simp only [flip, Equiv.coe_fn_mk, if_true, hne, if_false]
        cases c i <;> cases c j <;> decide
      have h1 : ∑ c : Fin n → Bool, (if c i = c j then (1 : ℕ) else 0) =
          ∑ c : Fin n → Bool, (if flip c i = flip c j then (1 : ℕ) else 0) :=
        (Equiv.sum_comp flip (fun c => if c i = c j then (1 : ℕ) else 0)).symm
      have h2 : ∑ c : Fin n → Bool,
          ((if c i = c j then (1 : ℕ) else 0) + (if flip c i = flip c j then (1 : ℕ) else 0)) =
          Fintype.card (Fin n → Bool) := by
        simp [hpair]
      rw [Finset.sum_add_distrib, ← h1] at h2
      have h3 : ∑ c : Fin n → Bool, (if c i = c j then (2 : ℕ) else 0) =
          2 * ∑ c : Fin n → Bool, (if c i = c j then (1 : ℕ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> rfl
      rw [h3]
      omega
    · simp only [h, if_false, mul_zero]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      · simp
      · intro hc
        exact h ⟨hc.1, hc.2.1⟩
  by_contra h
  push Not at h
  have hlt : (Fintype.card (Fin n → Bool)) * edgeCount T <
      ∑ c : Fin n → Bool, 2 * monoCost T c := by
    calc (Fintype.card (Fin n → Bool)) * edgeCount T
        = ∑ _c : Fin n → Bool, edgeCount T := by simp
      _ < ∑ c : Fin n → Bool, 2 * monoCost T c := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => h c
  omega

/-- Sparse regime: if `edgeCount T ≤ 39`, then `T` admits a 2-coloring with at most 19
monochromatic edges. -/
theorem h1_of_edgeCount_le_39 (T : SimpleGraph (Fin 23)) (he : edgeCount T ≤ 39) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  obtain ⟨c, hc⟩ := exists_monoCost_le_half_edges T
  exact ⟨c, by omega⟩

/-- Neighborhood cut identity for triangle-free graphs: coloring `N(u)` `true` and `V \ N(u)`
`false` yields `monoCost T c + ∑ w ∈ N(u), T.degree w = edgeCount T`. -/
lemma neighborhood_cut_identity {n : ℕ} (T : SimpleGraph (Fin n)) (htri : T.CliqueFree 3)
    (u : Fin n) :
    monoCost T (fun x => decide (T.Adj u x)) +
      (∑ w : Fin n, if T.Adj u w then T.degree w else 0) = edgeCount T := by
  -- Every edge `ij` with `i < j` is either:
  -- (a) both endpoints non-neighbors of `u` (monochromatic, contributes 1 to `monoCost`), or
  -- (b) exactly one endpoint is a neighbor of `u` (bichromatic, contributes 1 to `∑ w ∈ N(u), deg w`).
  -- Both endpoints cannot be neighbors of `u` because `T` is triangle-free.
  have hno_tri : ∀ i j : Fin n, T.Adj i j → ¬(T.Adj u i ∧ T.Adj u j) := by
    intro i j hij ⟨hui, huj⟩
    have hclq : T.IsNClique 3 ({u, i, j} : Finset (Fin n)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hui
        · exact huj
        · exact hui.symm
        · exact absurd rfl hxy
        · exact hij
        · exact huj.symm
        · exact hij.symm
        · exact absurd rfl hxy
      · have h1 : u ≠ i := T.ne_of_adj hui
        have h2 : u ≠ j := T.ne_of_adj huj
        have h3 : i ≠ j := T.ne_of_adj hij
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {u, i, j} hclq
  have hcross : (∑ w : Fin n, if T.Adj u w then T.degree w else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ T.Adj i j ∧ (T.Adj u i ∨ T.Adj u j) then (1 : ℕ) else 0 := by
    have h1 : (∑ w : Fin n, if T.Adj u w then T.degree w else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hui : T.Adj u i
      · simp [hui, SimpleGraph.degree, SimpleGraph.neighborFinset]
      · simp [hui]
    rw [h1]
    have h2 : ∀ i j : Fin n,
        (if T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0) =
        (if i < j ∧ T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0) +
        (if j < i ∧ T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0) := by
      intro i j
      by_cases h : T.Adj u i ∧ T.Adj i j
      · have hne : i ≠ j := T.ne_of_adj h.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [h, hlt, not_lt_of_gt hlt]
        · simp [h, hgt, not_lt_of_gt hgt]
      · simp [h]
    simp_rw [h2, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ T.Adj u j ∧ T.Adj i j then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [T.adj_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · by_cases hui : T.Adj u i <;> by_cases huj : T.Adj u j
      · exact absurd ⟨hui, huj⟩ (hno_tri i j hij)
      · simp [hlt, hij, hui, huj]
      · simp [hlt, hij, hui, huj]
      · simp [hlt, hij, hui, huj]
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt, hij]
  rw [hcross]
  simp only [monoCost, edgeCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i < j <;> by_cases hij : T.Adj i j
  · by_cases hui : T.Adj u i <;> by_cases huj : T.Adj u j
    · exact absurd ⟨hui, huj⟩ (hno_tri i j hij)
    · simp [hlt, hij, hui, huj]
    · simp [hlt, hij, hui, huj]
    · simp [hlt, hij, hui, huj]
  · simp [hlt, hij]
  · simp [hlt, hij]
  · simp [hlt, hij]

/-- Dense regime: if `T` is triangle-free on `Fin 23` with `edgeCount T ≥ 108`, then `T` admits
a 2-coloring with at most 19 monochromatic edges (via averaging neighborhood cuts + Cauchy-Schwarz). -/
theorem h1_of_edgeCount_ge_108 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (he : 108 ≤ edgeCount T) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  -- Sum `∑ w ∈ N(u), deg(w)` over all `u : Fin 23` to get `∑ w, deg(w)^2`.
  have hdouble : (∑ u : Fin 23, ∑ w : Fin 23, if T.Adj u w then T.degree w else 0) =
      ∑ w : Fin 23, (T.degree w) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hcard : (∑ u : Fin 23, if T.Adj u w then (1 : ℕ) else 0) = T.degree w := by
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, T.adj_comm]
    have hmul : (∑ u : Fin 23, if T.Adj u w then T.degree w else 0) =
        (∑ u : Fin 23, if T.Adj u w then (1 : ℕ) else 0) * T.degree w := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hmul, hcard, sq]
  have hcs : (2 * edgeCount T) ^ 2 ≤ 23 * ∑ w : Fin 23, (T.degree w) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin 23)) (fun w => T.degree w)
    rw [sum_degree_eq_two_mul_edgeCount, Finset.card_univ, Fintype.card_fin] at h
    exact h
  by_contra h
  push Not at h
  have hbound : ∀ u : Fin 23, 20 + (∑ w : Fin 23, if T.Adj u w then T.degree w else 0) ≤
      edgeCount T := by
    intro u
    have hid := neighborhood_cut_identity T htri u
    have hu := h (fun x => decide (T.Adj u x))
    omega
  have hsum_le : 23 * 20 + ∑ w : Fin 23, (T.degree w) ^ 2 ≤ 23 * edgeCount T := by
    rw [← hdouble]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 23))) fun u _ => hbound u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    exact hs
  -- Now `4 * e^2 ≤ 23 * (23 * e - 460) = 529 * e - 10580`, impossible for `e ≥ 108`!
  nlinarith

/-- Vertex-deletion extension: if `T` has a vertex `v` of degree at most 7, and deleting `v`
admits a 2-coloring with at most 16 monochromatic edges, then `T` admits a 2-coloring with
at most 19 monochromatic edges. -/
theorem h1_of_delete_le_16 (T : SimpleGraph (Fin 23)) (v : Fin 23) (hv : T.degree v ≤ 7)
    (c0 : Fin 23 → Bool)
    (hc0 : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ i ≠ v ∧ j ≠ v ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) ≤ 16) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let cTrue : Fin 23 → Bool := fun x => if x = v then true else c0 x
  let cFalse : Fin 23 → Bool := fun x => if x = v then false else c0 x
  have hdeg : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ (i = v ∨ j = v) ∧ T.Adj i j then (1 : ℕ) else 0) = T.degree v := by
    have h1 : ∀ i j : Fin 23,
        (if i < j ∧ (i = v ∨ j = v) ∧ T.Adj i j then (1 : ℕ) else 0) =
        (if i = v ∧ v < j ∧ T.Adj v j then (1 : ℕ) else 0) +
        (if j = v ∧ i < v ∧ T.Adj i v then (1 : ℕ) else 0) := by
      intro i j
      by_cases hi : i = v <;> by_cases hj : j = v
      · subst hi hj; simp
      · subst hi; simp [hj]
      · subst hj; simp [hi]
      · simp [hi, hj]
    simp_rw [h1, Finset.sum_add_distrib]
    have s1 : (∑ i : Fin 23, ∑ j : Fin 23, if i = v ∧ v < j ∧ T.Adj v j then (1 : ℕ) else 0) =
        ∑ j : Fin 23, if v < j ∧ T.Adj v j then (1 : ℕ) else 0 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ v) h
    have s2 : (∑ i : Fin 23, ∑ j : Fin 23, if j = v ∧ i < v ∧ T.Adj i v then (1 : ℕ) else 0) =
        ∑ i : Fin 23, if i < v ∧ T.Adj v i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single v]
      · simp [T.adj_comm]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [s1, s2, ← Finset.sum_add_distrib]
    have hcard : (∑ j : Fin 23, ((if v < j ∧ T.Adj v j then (1 : ℕ) else 0) +
        (if j < v ∧ T.Adj v j then (1 : ℕ) else 0))) =
        ∑ j : Fin 23, if T.Adj v j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : T.Adj v j
      · have hne : j ≠ v := (T.ne_of_adj hadj).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hlt, not_lt_of_gt hlt]
        · simp [hadj, hgt, not_lt_of_gt hgt]
      · simp [hadj]
    rw [hcard]
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  have hsum : monoCost T cTrue + monoCost T cFalse ≤
      2 * (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ i ≠ v ∧ j ≠ v ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
      T.degree v := by
    rw [← hdeg]
    simp only [monoCost, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hlt : i < j
    · by_cases hadj : T.Adj i j
      · by_cases hi : i = v <;> by_cases hj : j = v
        · subst hi hj; simp
        · subst hi
          simp only [cTrue, cFalse, hlt, hadj, hj, if_true, if_false, true_and, true_or]
          cases c0 j <;> simp
        · subst hj
          simp only [cTrue, cFalse, hlt, hadj, hi, if_true, if_false, true_and, or_true]
          cases c0 i <;> simp
        · simp only [cTrue, cFalse, hlt, hadj, hi, hj, if_false, true_and, or_self, false_and,
            add_zero]
          by_cases hc : c0 i = c0 j <;> simp [hc, hi, hj]
      · simp [hadj]
    · simp [hlt]
  by_cases h : monoCost T cTrue ≤ 19
  · exact ⟨cTrue, h⟩
  · exact ⟨cFalse, by omega⟩

/-- Mantel's theorem on any vertex subset `S : Finset (Fin n)`: a triangle-free graph has at most
`S.card ^ 2 / 4` edges inside `S`. -/
lemma mantel_finset {n : ℕ} (T : SimpleGraph (Fin n)) (htri : T.CliqueFree 3)
    (S : Finset (Fin n)) :
    4 * (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≤ S.card ^ 2 := by
  let eS := ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0
  let dS : Fin n → ℕ := fun i => ∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0
  have hhandshake : ∑ i ∈ S, dS i = 2 * eS := by
    simp only [dS, eS, two_mul]
    have hsplit : ∀ i j : Fin n,
        (if T.Adj i j then (1 : ℕ) else 0) =
        (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (if j < i ∧ T.Adj i j then (1 : ℕ) else 0) := by
      intro i j
      by_cases hadj : T.Adj i j
      · have hne : i ≠ j := T.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hlt, not_lt_of_gt hlt]
        · simp [hadj, hgt, not_lt_of_gt hgt]
      · simp [hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [T.adj_comm]
  have hno_tri : ∀ i j k : Fin n, T.Adj i j → ¬(T.Adj i k ∧ T.Adj j k) := by
    intro i j k hij ⟨hik, hjk⟩
    have hclq : T.IsNClique 3 ({i, j, k} : Finset (Fin n)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hij
        · exact hik
        · exact hij.symm
        · exact absurd rfl hxy
        · exact hjk
        · exact hik.symm
        · exact hjk.symm
        · exact absurd rfl hxy
      · have h1 : i ≠ j := T.ne_of_adj hij
        have h2 : i ≠ k := T.ne_of_adj hik
        have h3 : j ≠ k := T.ne_of_adj hjk
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {i, j, k} hclq
  have hadj_deg : ∀ i j : Fin n, T.Adj i j → dS i + dS j ≤ S.card := by
    intro i j hij
    simp only [dS, ← Finset.sum_add_distrib]
    calc ∑ k ∈ S, ((if T.Adj i k then (1 : ℕ) else 0) + (if T.Adj j k then (1 : ℕ) else 0))
        ≤ ∑ _k ∈ S, (1 : ℕ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hik : T.Adj i k <;> by_cases hjk : T.Adj j k
          · exact absurd ⟨hik, hjk⟩ (hno_tri i j k hij)
          · simp [hik, hjk]
          · simp [hik, hjk]
          · simp [hik, hjk]
      _ = S.card := by simp
  have hsum_deg_sq : 2 * ∑ i ∈ S, (dS i) ^ 2 ≤ (2 * eS) * S.card := by
    have h1 : (∑ i ∈ S, ∑ j ∈ S, if T.Adj i j then dS i + dS j else 0) =
        2 * ∑ i ∈ S, (dS i) ^ 2 := by
      have hsplit : ∀ i j : Fin n,
          (if T.Adj i j then dS i + dS j else 0) =
          (if T.Adj i j then dS i else 0) + (if T.Adj i j then dS j else 0) := by
        intro i j; split_ifs <;> simp
      simp_rw [hsplit, Finset.sum_add_distrib, two_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : (∑ j ∈ S, if T.Adj i j then dS i else 0) = dS i * dS i := by
          simp only [dS, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        rw [hmul, sq]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul : (∑ i ∈ S, if T.Adj i j then dS j else 0) = dS j * dS j := by
          simp only [dS, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : T.Adj i j
          · simp [h1, h1.symm]
          · have h2 : ¬ T.Adj j i := fun h => h1 h.symm
            simp [h1, h2]
        rw [hmul, sq]
    rw [← h1]
    calc ∑ i ∈ S, ∑ j ∈ S, (if T.Adj i j then dS i + dS j else 0)
        ≤ ∑ i ∈ S, ∑ j ∈ S, (if T.Adj i j then S.card else 0) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with hij
          · exact hadj_deg i j hij
          · exact le_rfl
      _ = (∑ i ∈ S, dS i) * S.card := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [dS, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = (2 * eS) * S.card := by rw [hhandshake]
  have hcs : (2 * eS) ^ 2 ≤ S.card * ∑ i ∈ S, (dS i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq S dS
    rwa [hhandshake] at h
  change 4 * eS ≤ S.card ^ 2
  by_cases he0 : eS = 0
  · omega
  · nlinarith

/-- High-degree regime: if `T` is triangle-free on `Fin 23` and has a vertex `u` of degree
at least 14, then `T` admits a 2-coloring with at most 16 (hence at most 19) monochromatic edges. -/
theorem h1_of_degree_ge_14 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (u : Fin 23) (hu : 14 ≤ T.degree u) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let S : Finset (Fin 23) := Finset.univ.filter (fun x => x ≠ u ∧ ¬ T.Adj u x)
  have hcard : S.card + T.degree u + 1 = 23 := by
    have hdisj1 : Disjoint S (T.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro x hx hnx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [SimpleGraph.mem_neighborFinset] at hnx
      exact hx.2 hnx
    have hunion : S ∪ T.neighborFinset u ∪ {u} = Finset.univ := by
      ext x
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, Finset.mem_singleton, iff_true]
      by_cases hxu : x = u
      · exact Or.inr hxu
      · by_cases hadj : T.Adj u x
        · exact Or.inl (Or.inr hadj)
        · exact Or.inl (Or.inl ⟨hxu, hadj⟩)
    have hnotmem : u ∉ S ∪ T.neighborFinset u := by
      simp [S, SimpleGraph.mem_neighborFinset]
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
      Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin] at h1
    rwa [← SimpleGraph.degree] at h1
  have hmono_eq : monoCost T (fun x => decide (T.Adj u x)) =
      ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
    have hno_tri : ∀ i j : Fin 23, T.Adj i j → ¬(T.Adj u i ∧ T.Adj u j) := by
      intro i j hij ⟨hui, huj⟩
      have hclq : T.IsNClique 3 ({u, i, j} : Finset (Fin 23)) := by
        rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hui
          · exact huj
          · exact hui.symm
          · exact absurd rfl hxy
          · exact hij
          · exact huj.symm
          · exact hij.symm
          · exact absurd rfl hxy
        · have h1 : u ≠ i := T.ne_of_adj hui
          have h2 : u ≠ j := T.ne_of_adj huj
          have h3 : i ≠ j := T.ne_of_adj hij
          rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
      exact htri {u, i, j} hclq
    have hmemS : ∀ x : Fin 23, x ∈ S ↔ x ≠ u ∧ ¬ T.Adj u x := by
      intro x; simp [S]
    simp only [monoCost]
    have hR : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin 23, ∑ j : Fin 23,
          if i ∈ S ∧ j ∈ S ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi; simp [hi]
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · have hi' := (hmemS i).mp hi
        have hj' := (hmemS j).mp hj
        simp [hlt, hij, hi, hj, hi'.2, hj'.2]
      · simp only [hlt, hij, hi, hj, true_and, false_and, if_false]
        rw [if_neg]
        intro heq
        have hi' := (hmemS i).mp hi
        have hnj : ¬ T.Adj u j := by
          intro huj
          simp [hi'.2, huj] at heq
        have hju : j = u := by
          by_contra hne
          exact hj ((hmemS j).mpr ⟨hne, hnj⟩)
        subst hju
        exact hi'.2 hij.symm
      · simp only [hlt, hij, hi, hj, false_and, if_false]
        rw [if_neg]
        intro heq
        have hj' := (hmemS j).mp hj
        have hni : ¬ T.Adj u i := by
          intro hui
          simp [hui, hj'.2] at heq
        have hiu : i = u := by
          by_contra hne
          exact hi ((hmemS i).mpr ⟨hne, hni⟩)
        subst hiu
        exact hj'.2 hij
      · simp only [hlt, hij, hi, hj, false_and, if_false]
        rw [if_neg]
        intro heq
        by_cases hiu : i = u
        · subst hiu
          simp [hij] at heq
        · have hui : T.Adj u i := by
            by_contra hni
            exact hi ((hmemS i).mpr ⟨hiu, hni⟩)
          have huj : T.Adj u j := by
            by_contra hnj
            simp [hui, hnj] at heq
          exact hno_tri i j hij ⟨hui, huj⟩
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt, hij]
  have hmantel := mantel_finset T htri S
  refine ⟨fun x => decide (T.Adj u x), ?_⟩
  rw [hmono_eq]
  have hsc : S.card ≤ 8 := by omega
  have hsq : S.card ^ 2 ≤ 64 := by nlinarith
  omega

/-- Large independent set regime: if `T` is triangle-free on `Fin 23` and has an independent set
`I` of size at least 15, then `T` admits a 2-coloring with at most 16 (hence at most 19)
monochromatic edges. -/
theorem h1_of_indep_ge_15 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (I : Finset (Fin 23)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) (hI : 15 ≤ I.card) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let S : Finset (Fin 23) := Finset.univ \ I
  have hcard : S.card + I.card = 23 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa [S] using h
  have hmono_eq : monoCost T (fun x => decide (x ∈ I)) =
      ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
    simp only [monoCost]
    have hR : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin 23, ∑ j : Fin 23,
          if i ∈ S ∧ j ∈ S ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi; simp [hi]
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · exact absurd hij (hind i hi j hj)
      · simp [S, hlt, hij, hi, hj]
      · simp [S, hlt, hij, hi, hj]
      · simp [S, hlt, hij, hi, hj]
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt, hij]
  have hmantel := mantel_finset T htri S
  refine ⟨fun x => decide (x ∈ I), ?_⟩
  rw [hmono_eq]
  have hsc : S.card ≤ 8 := by omega
  have hsq : S.card ^ 2 ≤ 64 := by nlinarith
  omega

/-- Edge-neighborhood cut bound: for any triangle-free graph `T` on `Fin n` and any edge
`T.Adj x y`, coloring `N(x)` `true`, `N(y)` `false`, and averaging over all 2-colorings of the
remaining vertices yields a 2-coloring `c` with `2 * monoCost T c + e(N(x), N(y)) ≤ edgeCount T`. -/
theorem exists_monoCost_edge_cut {n : ℕ} (T : SimpleGraph (Fin n)) (htri : T.CliqueFree 3)
    (x y : Fin n) (hxy : T.Adj x y) :
    ∃ c : Fin n → Bool,
      2 * monoCost T c +
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ T.Adj i j ∧ ((T.Adj x i ∧ T.Adj y j) ∨ (T.Adj y i ∧ T.Adj x j))
          then (1 : ℕ) else 0) ≤ edgeCount T := by
  have hno_tri : ∀ a b c : Fin n, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin n)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl huv
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl huv
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {a, b, c} hclq
  let cOf : (Fin n → Bool) → Fin n → Bool :=
    fun f z => if T.Adj x z then true else if T.Adj y z then false else f z
  let eXY := ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ T.Adj i j ∧ ((T.Adj x i ∧ T.Adj y j) ∨ (T.Adj y i ∧ T.Adj x j))
    then (1 : ℕ) else 0
  have hsum : ∑ f : Fin n → Bool, (2 * monoCost T (cOf f) + eXY) =
      (Fintype.card (Fin n → Bool)) * edgeCount T := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, monoCost, eXY, edgeCount,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ i : Fin n, ∑ f : Fin n → Bool, ∑ j : Fin n,
        2 * if i < j ∧ T.Adj i j ∧ cOf f i = cOf f j then (1 : ℕ) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, Fintype.card (Fin n → Bool) *
          if i < j ∧ T.Adj i j ∧ ((T.Adj x i ∧ T.Adj y j) ∨ (T.Adj y i ∧ T.Adj x j))
          then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, Fintype.card (Fin n → Bool) *
          if i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j ∧ T.Adj i j
      · have hne : i ≠ j := ne_of_lt hij.1
        by_cases hcross : (T.Adj x i ∧ T.Adj y j) ∨ (T.Adj y i ∧ T.Adj x j)
        · -- Always bichromatic under `cOf f`
          have hzero : ∀ f : Fin n → Bool, cOf f i ≠ cOf f j := by
            intro f
            rcases hcross with ⟨hxi, hyj⟩ | ⟨hyi, hxj⟩
            · have hnxj : ¬ T.Adj x j := fun hxj => hno_tri x y j hxy ⟨hxj, hyj⟩
              simp [cOf, hxi, hnxj, hyj]
            · have hnxi : ¬ T.Adj x i := fun hxi => hno_tri x y i hxy ⟨hxi, hyi⟩
              simp [cOf, hnxi, hyi, hxj]
          have hs0 : (∑ f : Fin n → Bool,
              2 * if i < j ∧ T.Adj i j ∧ cOf f i = cOf f j then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun f _ => ?_
            simp [hij, hzero f]
          rw [hs0, zero_add]
          simp [hij, hcross]
        · -- Not cross-edge; also cannot be both in N(x) or both in N(y), so at least one of i, j is free!
          have hnot_xx : ¬(T.Adj x i ∧ T.Adj x j) := fun ⟨h1, h2⟩ => hno_tri i j x hij.2 ⟨h1.symm, h2.symm⟩
          have hnot_yy : ¬(T.Adj y i ∧ T.Adj y j) := fun ⟨h1, h2⟩ => hno_tri i j y hij.2 ⟨h1.symm, h2.symm⟩
          have hfree : (¬ T.Adj x i ∧ ¬ T.Adj y i) ∨ (¬ T.Adj x j ∧ ¬ T.Adj y j) := by
            by_cases hxi : T.Adj x i
            · right; exact ⟨fun hxj => hnot_xx ⟨hxi, hxj⟩, fun hyj => hcross (Or.inl ⟨hxi, hyj⟩)⟩
            · by_cases hyi : T.Adj y i
              · right; exact ⟨fun hxj => hcross (Or.inr ⟨hyi, hxj⟩), fun hyj => hnot_yy ⟨hyi, hyj⟩⟩
              · left; exact ⟨hxi, hyi⟩
          simp only [hij, hcross, true_and, if_true, if_false, mul_zero, add_zero, mul_one]
          rcases hfree with ⟨hnxi, hnyi⟩ | ⟨hnxj, hnyj⟩
          · let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun f k => if k = i then !f k else f k
                invFun := fun f k => if k = i then !f k else f k
                left_inv := fun f => by ext k; dsimp; split_ifs <;> simp
                right_inv := fun f => by ext k; dsimp; split_ifs <;> simp }
            have hpair : ∀ f : Fin n → Bool,
                (if cOf f i = cOf f j then (1 : ℕ) else 0) +
                (if cOf (flip f) i = cOf (flip f) j then (1 : ℕ) else 0) = 1 := by
              intro f
              have hc1 : cOf f i = f i := by simp [cOf, hnxi, hnyi]
              have hc2 : cOf (flip f) i = !f i := by simp [cOf, flip, hnxi, hnyi]
              have hcj : cOf (flip f) j = cOf f j := by simp [cOf, flip, hne.symm]
              rw [hc1, hc2, hcj]
              cases f i <;> cases cOf f j <;> decide
            have h1' : ∑ f : Fin n → Bool, (if cOf f i = cOf f j then (1 : ℕ) else 0) =
                ∑ f : Fin n → Bool, (if cOf (flip f) i = cOf (flip f) j then (1 : ℕ) else 0) :=
              (Equiv.sum_comp flip (fun f => if cOf f i = cOf f j then (1 : ℕ) else 0)).symm
            have h2' : ∑ f : Fin n → Bool,
                ((if cOf f i = cOf f j then (1 : ℕ) else 0) +
                 (if cOf (flip f) i = cOf (flip f) j then (1 : ℕ) else 0)) =
                Fintype.card (Fin n → Bool) := by
              simp [hpair]
            rw [Finset.sum_add_distrib, ← h1'] at h2'
            rw [← Finset.mul_sum]
            omega
          · let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun f k => if k = j then !f k else f k
                invFun := fun f k => if k = j then !f k else f k
                left_inv := fun f => by ext k; dsimp; split_ifs <;> simp
                right_inv := fun f => by ext k; dsimp; split_ifs <;> simp }
            have hpair : ∀ f : Fin n → Bool,
                (if cOf f i = cOf f j then (1 : ℕ) else 0) +
                (if cOf (flip f) i = cOf (flip f) j then (1 : ℕ) else 0) = 1 := by
              intro f
              have hc1 : cOf f j = f j := by simp [cOf, hnxj, hnyj]
              have hc2 : cOf (flip f) j = !f j := by simp [cOf, flip, hnxj, hnyj]
              have hci : cOf (flip f) i = cOf f i := by simp [cOf, flip, hne]
              rw [hc1, hc2, hci]
              cases f j <;> cases cOf f i <;> decide
            have h1' : ∑ f : Fin n → Bool, (if cOf f i = cOf f j then (1 : ℕ) else 0) =
                ∑ f : Fin n → Bool, (if cOf (flip f) i = cOf (flip f) j then (1 : ℕ) else 0) :=
              (Equiv.sum_comp flip (fun f => if cOf f i = cOf f j then (1 : ℕ) else 0)).symm
            have h2' : ∑ f : Fin n → Bool,
                ((if cOf f i = cOf f j then (1 : ℕ) else 0) +
                 (if cOf (flip f) i = cOf (flip f) j then (1 : ℕ) else 0)) =
                Fintype.card (Fin n → Bool) := by
              simp [hpair]
            rw [Finset.sum_add_distrib, ← h1'] at h2'
            rw [← Finset.mul_sum]
            omega
      · simp only [hij, if_false, mul_zero]
        have hnot1 : ∀ f : Fin n → Bool, ¬(i < j ∧ T.Adj i j ∧ cOf f i = cOf f j) :=
          fun _ h => hij ⟨h.1, h.2.1⟩
        have hnot2 : ¬(i < j ∧ T.Adj i j ∧ ((T.Adj x i ∧ T.Adj y j) ∨ (T.Adj y i ∧ T.Adj x j))) :=
          fun h => hij ⟨h.1, h.2.1⟩
        simp [hnot1, hnot2]
    exact h1
  by_contra h
  push Not at h
  have hlt : (Fintype.card (Fin n → Bool)) * edgeCount T <
      ∑ f : Fin n → Bool, (2 * monoCost T (cOf f) + eXY) := by
    calc (Fintype.card (Fin n → Bool)) * edgeCount T
        = ∑ _f : Fin n → Bool, edgeCount T := by simp
      _ < ∑ f : Fin n → Bool, (2 * monoCost T (cOf f) + eXY) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => h (cOf f)
  omega

/-- Four-colorable cut bound: if `T` is properly 4-colorable, then the sum of `monoCost` over the
three balanced partitions of `Fin 4` equals `edgeCount T`, so some 2-coloring has
`3 * monoCost T c ≤ edgeCount T`. In particular, `edgeCount T ≤ 59` implies `monoCost T c ≤ 19`. -/
theorem exists_monoCost_le_third_of_four_colorable {n : ℕ} (T : SimpleGraph (Fin n))
    (col : Fin n → Fin 4) (hcol : ∀ i j : Fin n, T.Adj i j → col i ≠ col j) :
    ∃ c : Fin n → Bool, 3 * monoCost T c ≤ edgeCount T := by
  let c1 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 1)
  let c2 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 2)
  let c3 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 3)
  have hsum : monoCost T c1 + monoCost T c2 + monoCost T c3 = edgeCount T := by
    simp only [monoCost, edgeCount, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · have hne : col i ≠ col j := hcol i j hij
      simp only [c1, c2, c3, hlt, hij, true_and, if_true]
      revert hne
      generalize col i = a
      generalize col j = b
      fin_cases a <;> fin_cases b <;> decide
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt, hij]
  by_cases h1 : 3 * monoCost T c1 ≤ edgeCount T
  · exact ⟨c1, h1⟩
  · by_cases h2 : 3 * monoCost T c2 ≤ edgeCount T
    · exact ⟨c2, h2⟩
    · exact ⟨c3, by omega⟩

/-- Four-colorable sparse regime: any properly 4-colorable graph on `Fin 23` with
`edgeCount T ≤ 59` admits a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_four_colorable_edgeCount_le_59 (T : SimpleGraph (Fin 23))
    (col : Fin 23 → Fin 4) (hcol : ∀ i j : Fin 23, T.Adj i j → col i ≠ col j)
    (he : edgeCount T ≤ 59) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  obtain ⟨c, hc⟩ := exists_monoCost_le_third_of_four_colorable T col hcol
  exact ⟨c, by omega⟩

/-- Six-colorable cut bound: if `T` is properly 6-colorable, then averaging over the 10 balanced
partitions of `Fin 6` yields a 2-coloring with `5 * monoCost T c ≤ 2 * edgeCount T`. -/
theorem exists_monoCost_le_two_fifths_of_six_colorable {n : ℕ} (T : SimpleGraph (Fin n))
    (col : Fin n → Fin 6) (hcol : ∀ i j : Fin n, T.Adj i j → col i ≠ col j) :
    ∃ c : Fin n → Bool, 5 * monoCost T c ≤ 2 * edgeCount T := by
  let c0 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 1 ∨ col x = 2)
  let c1 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 1 ∨ col x = 3)
  let c2 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 1 ∨ col x = 4)
  let c3 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 1 ∨ col x = 5)
  let c4 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 2 ∨ col x = 3)
  let c5 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 2 ∨ col x = 4)
  let c6 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 2 ∨ col x = 5)
  let c7 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 3 ∨ col x = 4)
  let c8 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 3 ∨ col x = 5)
  let c9 : Fin n → Bool := fun x => decide (col x = 0 ∨ col x = 4 ∨ col x = 5)
  have hsum : monoCost T c0 + monoCost T c1 + monoCost T c2 + monoCost T c3 + monoCost T c4 +
      monoCost T c5 + monoCost T c6 + monoCost T c7 + monoCost T c8 + monoCost T c9 =
      4 * edgeCount T := by
    simp only [monoCost, edgeCount, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · have hne : col i ≠ col j := hcol i j hij
      simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hlt, hij, true_and, if_true, mul_one]
      revert hne
      generalize col i = a
      generalize col j = b
      fin_cases a <;> fin_cases b <;> decide
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt, hij]
  by_cases h0 : 5 * monoCost T c0 ≤ 2 * edgeCount T
  · exact ⟨c0, h0⟩
  by_cases h1 : 5 * monoCost T c1 ≤ 2 * edgeCount T
  · exact ⟨c1, h1⟩
  by_cases h2 : 5 * monoCost T c2 ≤ 2 * edgeCount T
  · exact ⟨c2, h2⟩
  by_cases h3 : 5 * monoCost T c3 ≤ 2 * edgeCount T
  · exact ⟨c3, h3⟩
  by_cases h4 : 5 * monoCost T c4 ≤ 2 * edgeCount T
  · exact ⟨c4, h4⟩
  by_cases h5 : 5 * monoCost T c5 ≤ 2 * edgeCount T
  · exact ⟨c5, h5⟩
  by_cases h6 : 5 * monoCost T c6 ≤ 2 * edgeCount T
  · exact ⟨c6, h6⟩
  by_cases h7 : 5 * monoCost T c7 ≤ 2 * edgeCount T
  · exact ⟨c7, h7⟩
  by_cases h8 : 5 * monoCost T c8 ≤ 2 * edgeCount T
  · exact ⟨c8, h8⟩
  exact ⟨c9, by omega⟩

/-- Six-colorable sparse regime: any properly 6-colorable graph on `Fin 23` with
`edgeCount T ≤ 49` admits a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_six_colorable_edgeCount_le_49 (T : SimpleGraph (Fin 23))
    (col : Fin 23 → Fin 6) (hcol : ∀ i j : Fin 23, T.Adj i j → col i ≠ col j)
    (he : edgeCount T ≤ 49) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  obtain ⟨c, hc⟩ := exists_monoCost_le_two_fifths_of_six_colorable T col hcol
  exact ⟨c, by omega⟩

/-- In an edge-maximal triangle-free graph `T`, every pair of distinct non-adjacent vertices
has a common neighbor (diameter at most 2). -/
lemma maximal_cliqueFree3_common_neighbor {n : ℕ} (T : SimpleGraph (Fin n))
    (hmax : Maximal (fun B : SimpleGraph (Fin n) => B.CliqueFree 3) T)
    (u w : Fin n) (hne : u ≠ w) (hnadj : ¬ T.Adj u w) :
    ∃ z : Fin n, T.Adj u z ∧ T.Adj z w := by
  by_contra h
  push Not at h
  let T' : SimpleGraph (Fin n) := T ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
  have hle : T ≤ T' := le_sup_left
  have hcf' : T'.CliqueFree 3 := by
    intro s hs
    rw [SimpleGraph.isNClique_iff] at hs
    obtain ⟨hclq, hcard⟩ := hs
    by_cases hu : u ∈ s ∧ w ∈ s
    · -- Since `s.card = 3`, there is a third vertex `z ∈ s` distinct from `u` and `w`.
      have hsub : ({u, w} : Finset (Fin n)) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu.1
        · exact hu.2
      have hcard2 : ({u, w} : Finset (Fin n)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      have hdiff_ne : (s \ {u, w}).Nonempty := by
        rw [← Finset.card_pos]
        have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
        omega
      obtain ⟨z, hz⟩ := hdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      obtain ⟨hzs, hzu, hzw⟩ := hz
      have huz : T'.Adj u z := hclq hu.1 hzs (Ne.symm hzu)
      have hwz : T'.Adj w z := hclq hu.2 hzs (Ne.symm hzw)
      have huzT : T.Adj u z := by
        rcases huz with hT | hE
        · exact hT
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact absurd h1 hzw
          · exact absurd h1 hzu
      have hzwT : T.Adj z w := by
        rcases hwz with hT | hE
        · exact hT.symm
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact absurd h1 hzw
          · exact absurd h1 hzu
      exact h z huzT hzwT
    · -- Neither `u` nor `w` are both in `s`, so `s` is already a 3-clique in `T`.
      have hclqT : T.IsNClique 3 s := by
        rw [SimpleGraph.isNClique_iff]
        refine ⟨fun a ha b hb hab => ?_, hcard⟩
        rcases hclq ha hb hab with hT | hE
        · exact hT
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ⟨ha, hb⟩ hu
          · exact absurd ⟨hb, ha⟩ hu
      exact hmax.prop s hclqT
  have hle_back : T' ≤ T := hmax.le_of_ge hcf' hle
  have hadj' : T'.Adj u w := Or.inr ⟨by simp, hne⟩
  exact hnadj (hle_back hadj')

/-- Maximal triangle-free graphs on `Fin 23` with a vertex of degree at most 1 are stars
(bipartite), so they admit a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_maximal_degree_le_1 (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (v : Fin 23) (hv : T.degree v ≤ 1) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hne_exists : ∃ w : Fin 23, w ≠ v := by
    by_cases hv0 : v = 0
    · exact ⟨1, by subst hv0; decide⟩
    · exact ⟨0, Ne.symm hv0⟩
  obtain ⟨w0, hw0⟩ := hne_exists
  have hdeg_pos : ∃ a : Fin 23, T.Adj v a := by
    by_cases hadj : T.Adj v w0
    · exact ⟨w0, hadj⟩
    · obtain ⟨z, hvz, _⟩ := maximal_cliqueFree3_common_neighbor T hmax v w0 hw0.symm hadj
      exact ⟨z, hvz⟩
  obtain ⟨a, hva⟩ := hdeg_pos
  have huniq : ∀ z : Fin 23, T.Adj v z → z = a := by
    intro z hvz
    by_contra hza
    have hsub : ({a, z} : Finset (Fin 23)) ⊆ T.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hva
      · exact hvz
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hza]), Finset.card_singleton,
      ← SimpleGraph.degree] at hcard
    omega
  have hdeg_a : 14 ≤ T.degree a := by
    have hsub : Finset.univ.erase a ⊆ T.neighborFinset a := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [SimpleGraph.mem_neighborFinset]
      by_cases hwv : w = v
      · subst hwv; exact hva.symm
      · by_cases hadj : T.Adj v w
        · exact absurd (huniq w hadj) hw.1
        · obtain ⟨z, hvz, hzw⟩ := maximal_cliqueFree3_common_neighbor T hmax v w (Ne.symm hwv) hadj
          rw [huniq z hvz] at hzw
          exact hzw
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      ← SimpleGraph.degree] at hcard
    omega
  exact h1_of_degree_ge_14 T hmax.prop a hdeg_a

/-- Maximal triangle-free graphs on `Fin 23` with a vertex of degree at most 2 admit a
2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_maximal_degree_le_2 (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (v : Fin 23) (hv : T.degree v ≤ 2) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  by_cases hv1 : T.degree v ≤ 1
  · exact h1_of_maximal_degree_le_1 T hmax v hv1
  have hv2 : T.degree v = 2 := by omega
  have hcard2 : (T.neighborFinset v).card = 2 := by
    rwa [← SimpleGraph.degree]
  rw [Finset.card_eq_two] at hcard2
  obtain ⟨a1, a2, ha_ne, hN⟩ := hcard2
  have hva1 : T.Adj v a1 := by
    rw [← SimpleGraph.mem_neighborFinset, hN]; simp
  have hva2 : T.Adj v a2 := by
    rw [← SimpleGraph.mem_neighborFinset, hN]; simp
  have hN_iff : ∀ z : Fin 23, T.Adj v z ↔ z = a1 ∨ z = a2 := by
    intro z
    rw [← SimpleGraph.mem_neighborFinset, hN]
    simp
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact hmax.prop {a, b, c} hclq
  have ha12_nadj : ¬ T.Adj a1 a2 := fun h => hno_tri a1 a2 v h ⟨hva1.symm, hva2.symm⟩
  -- Every vertex `w ∉ {v, a1, a2}` is adjacent to `a1` or `a2`.
  have hdom : ∀ w : Fin 23, w ≠ v → w ≠ a1 → w ≠ a2 → T.Adj a1 w ∨ T.Adj a2 w := by
    intro w hwv hwa1 hwa2
    have hnadj : ¬ T.Adj v w := by
      rw [hN_iff]; push Not; exact ⟨hwa1, hwa2⟩
    obtain ⟨z, hvz, hzw⟩ := maximal_cliqueFree3_common_neighbor T hmax v w (Ne.symm hwv) hnadj
    rw [hN_iff] at hvz
    rcases hvz with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr hzw
  let B0 : Finset (Fin 23) := Finset.univ.filter (fun w => w ≠ v ∧ T.Adj a1 w ∧ T.Adj a2 w)
  by_cases hB0 : B0.card ≤ 18
  · -- Color `a1, v`, `B0`, and `N(a2) \ N(a1)` as `true`; `a2` and `N(a1) \ N(a2)` as `false`.
    let c : Fin 23 → Bool := fun x =>
      if x = v ∨ x = a1 ∨ T.Adj a2 x then true else false
    refine ⟨c, ?_⟩
    -- Every monochromatic edge under `c` has `a1` as one endpoint and the other in `B0 ∪ {v}`.
    have hbound : monoCost T c ≤ 1 + B0.card := by
      have h1 : 1 + B0.card = ∑ x : Fin 23, if x = v ∨ x ∈ B0 then (1 : ℕ) else 0 := by
        have hv_not : v ∉ B0 := by simp [B0]
        have hcard : (insert v B0).card = 1 + B0.card := by
          rw [Finset.card_insert_of_notMem hv_not]; omega
        rw [← hcard]
        have hsum_ins : (insert v B0).card = ∑ x : Fin 23, if x ∈ insert v B0 then (1 : ℕ) else 0 := by
          simp only [Finset.sum_boole, Nat.cast_id]
          congr 1; ext x; simp
        rw [hsum_ins]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
      -- Bound `monoCost T c` by counting edges incident to `a1` whose other endpoint is `v` or in `B0`.
      have h2 : monoCost T c ≤ ∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ ((i = a1 ∧ (j = v ∨ j ∈ B0)) ∨ (j = a1 ∧ (i = v ∨ i ∈ B0)))
          then (1 : ℕ) else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;> by_cases hceq : c i = c j
        · simp only [hlt, hij, hceq, and_self, if_true]
          have hgoal : (i = a1 ∧ (j = v ∨ j ∈ B0)) ∨ (j = a1 ∧ (i = v ∨ i ∈ B0)) := by
            by_cases hci : c i = true
            · have hcj : c j = true := hceq.symm.trans hci
              have hi_or : i = v ∨ i = a1 ∨ T.Adj a2 i := by
                simpa [c] using hci
              have hj_or : j = v ∨ j = a1 ∨ T.Adj a2 j := by
                simpa [c] using hcj
              rcases hi_or with rfl | rfl | ha2i
              · rcases hj_or with rfl | rfl | ha2j
                · exact absurd hij (T.loopless.irrefl _)
                · exact Or.inr ⟨rfl, Or.inl rfl⟩
                · rw [hN_iff] at hij
                  rcases hij with rfl | rfl
                  · exact absurd ha2j.symm ha12_nadj
                  · exact absurd ha2j (T.loopless.irrefl _)
              · rcases hj_or with rfl | rfl | ha2j
                · exact Or.inl ⟨rfl, Or.inl rfl⟩
                · exact absurd hij (T.loopless.irrefl _)
                · by_cases hjv : j = v
                  · exact Or.inl ⟨rfl, Or.inl hjv⟩
                  · exact Or.inl ⟨rfl, Or.inr (by simp [B0, hjv, hij, ha2j])⟩
              · rcases hj_or with rfl | rfl | ha2j
                · have hvi : T.Adj j i := hij.symm
                  rw [hN_iff] at hvi
                  rcases hvi with rfl | rfl
                  · exact absurd ha2i.symm ha12_nadj
                  · exact absurd ha2i (T.loopless.irrefl _)
                · by_cases hiv : i = v
                  · exact Or.inr ⟨rfl, Or.inl hiv⟩
                  · exact Or.inr ⟨rfl, Or.inr (by simp [B0, hiv, hij.symm, ha2i])⟩
                · exact absurd ⟨ha2i.symm, ha2j.symm⟩ (hno_tri i j a2 hij)
            · have hci_f : c i = false := by cases h : c i <;> simp_all
              have hcj_f : c j = false := hceq.symm.trans hci_f
              have hi_not : ¬(i = v ∨ i = a1 ∨ T.Adj a2 i) := by simpa [c] using hci_f
              have hj_not : ¬(j = v ∨ j = a1 ∨ T.Adj a2 j) := by simpa [c] using hcj_f
              push Not at hi_not hj_not
              by_cases hia2 : i = a2
              · subst hia2; exact absurd hij hj_not.2.2
              by_cases hja2 : j = a2
              · subst hja2; exact absurd hij.symm hi_not.2.2
              have ha1i : T.Adj a1 i := (hdom i hi_not.1 hi_not.2.1 hia2).resolve_right hi_not.2.2
              have ha1j : T.Adj a1 j := (hdom j hj_not.1 hj_not.2.1 hja2).resolve_right hj_not.2.2
              exact absurd ⟨ha1i.symm, ha1j.symm⟩ (hno_tri i j a1 hij)
          simp [hgoal]
        · simp [hlt, hij, hceq]
        · simp [hlt, hij]
        · simp [hlt, hij]
        · simp [hlt]
        · simp [hlt]
        · simp [hlt]
        · simp [hlt]
      have h3 : (∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ ((i = a1 ∧ (j = v ∨ j ∈ B0)) ∨ (j = a1 ∧ (i = v ∨ i ∈ B0)))
          then (1 : ℕ) else 0) ≤
          ∑ x : Fin 23, if x = v ∨ x ∈ B0 then (1 : ℕ) else 0 := by
        have hsplit : ∀ i j : Fin 23,
            (if i < j ∧ ((i = a1 ∧ (j = v ∨ j ∈ B0)) ∨ (j = a1 ∧ (i = v ∨ i ∈ B0)))
              then (1 : ℕ) else 0) =
            (if i = a1 ∧ a1 < j ∧ (j = v ∨ j ∈ B0) then (1 : ℕ) else 0) +
            (if j = a1 ∧ i < a1 ∧ (i = v ∨ i ∈ B0) then (1 : ℕ) else 0) := by
          intro i j
          by_cases hi : i = a1 <;> by_cases hj : j = a1
          · subst hi hj; simp
          · subst hi; simp [hj]
          · subst hj; simp [hi]
          · simp [hi, hj]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have s1 : (∑ i : Fin 23, ∑ j : Fin 23,
            if i = a1 ∧ a1 < j ∧ (j = v ∨ j ∈ B0) then (1 : ℕ) else 0) =
            ∑ j : Fin 23, if a1 < j ∧ (j = v ∨ j ∈ B0) then (1 : ℕ) else 0 := by
          rw [Finset.sum_eq_single a1]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ a1) h
        have s2 : (∑ i : Fin 23, ∑ j : Fin 23,
            if j = a1 ∧ i < a1 ∧ (i = v ∨ i ∈ B0) then (1 : ℕ) else 0) =
            ∑ i : Fin 23, if i < a1 ∧ (i = v ∨ i ∈ B0) then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single a1]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ a1) h
        rw [s1, s2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x = v ∨ x ∈ B0
        · by_cases hlt : a1 < x
          · simp [hx, hlt, not_lt_of_gt hlt]
          · by_cases hgt : x < a1
            · simp [hx, hlt, hgt]
            · simp [hx, hlt, hgt]
        · simp [hx]
      omega
    omega
  · -- `B0.card ≥ 19`, so `V \ ({a1, a2} ∪ B0 ∪ {v})` has at most 1 vertex, hence `B` has 0 edges.
    -- Coloring `{a1, a2}` `true` and `V \ {a1, a2}` `false` has 0 monochromatic edges!
    refine ⟨fun x => decide (x = a1 ∨ x = a2), ?_⟩
    have hzero : monoCost T (fun x => decide (x = a1 ∨ x = a2)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro ⟨hlt, hij, heq⟩
      by_cases hi : i = a1 ∨ i = a2
      · have hj : j = a1 ∨ j = a2 := by simpa [hi] using heq.symm
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact T.loopless.irrefl _ hij
        · exact ha12_nadj hij
        · exact ha12_nadj hij.symm
        · exact T.loopless.irrefl _ hij
      · have hj : ¬(j = a1 ∨ j = a2) := by simpa [hi] using heq.symm
        push Not at hi hj
        -- Neither `i` nor `j` can be `v` (since `v` only connects to `a1, a2`).
        have hiv : i ≠ v := by
          intro h; subst h; rw [hN_iff] at hij; exact hj.1 (hij.resolve_right hj.2)
        have hjv : j ≠ v := by
          intro h; subst h; have hji := hij.symm; rw [hN_iff] at hji; exact hi.1 (hji.resolve_right hi.2)
        -- Neither `i` nor `j` can be in `B0` (since every vertex in `B0` is adjacent to both `a1, a2`,
        -- while the other endpoint is adjacent to at least one of `a1, a2`, forming a triangle!).
        have hi_not_B0 : i ∉ B0 := by
          intro hiB0
          simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hiB0
          rcases hdom j hjv hj.1 hj.2 with ha1j | ha2j
          · exact hno_tri i j a1 hij ⟨hiB0.2.1.symm, ha1j.symm⟩
          · exact hno_tri i j a2 hij ⟨hiB0.2.2.symm, ha2j.symm⟩
        have hj_not_B0 : j ∉ B0 := by
          intro hjB0
          simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hjB0
          rcases hdom i hiv hi.1 hi.2 with ha1i | ha2i
          · exact hno_tri i j a1 hij ⟨ha1i.symm, hjB0.2.1.symm⟩
          · exact hno_tri i j a2 hij ⟨ha2i.symm, hjB0.2.2.symm⟩
        -- Now `{v, a1, a2, i, j}` are 5 distinct vertices disjoint from `B0`, contradicting `B0.card ≥ 19`!
        have hdisj : Disjoint ({v, a1, a2, i, j} : Finset (Fin 23)) B0 := by
          rw [Finset.disjoint_left]
          intro x hx hxB0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hxB0
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hxB0.1 rfl
          · exact T.loopless.irrefl _ hxB0.2.1
          · exact T.loopless.irrefl _ hxB0.2.2
          · exact hi_not_B0 (by simp [B0, hxB0])
          · exact hj_not_B0 (by simp [B0, hxB0])
        have hcard5 : ({v, a1, a2, i, j} : Finset (Fin 23)).card = 5 := by
          have hva1_ne : v ≠ a1 := T.ne_of_adj hva1
          have hva2_ne : v ≠ a2 := T.ne_of_adj hva2
          have hij_ne : i ≠ j := ne_of_lt hlt
          rw [Finset.card_insert_of_notMem (by simp [hva1_ne, hva2_ne, Ne.symm hiv, Ne.symm hjv]),
            Finset.card_insert_of_notMem (by simp [ha_ne, Ne.symm hi.1, Ne.symm hj.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hi.2, Ne.symm hj.2]),
            Finset.card_insert_of_notMem (by simp [hij_ne]),
            Finset.card_singleton]
        have htot := Finset.card_le_univ ({v, a1, a2, i, j} ∪ B0)
        rw [Finset.card_union_of_disjoint hdisj, hcard5, Fintype.card_fin] at htot
        omega
    omega

/-- Any edge-maximal triangle-free graph on `Fin 23` with a vertex of degree 3 is properly
4-colorable, so if `edgeCount T ≤ 59` it admits a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_maximal_degree_3_edgeCount_le_59 (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (v : Fin 23) (hv : T.degree v = 3) (he : edgeCount T ≤ 59) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hcard3 : (T.neighborFinset v).card = 3 := by
    rwa [← SimpleGraph.degree]
  rw [Finset.card_eq_three] at hcard3
  obtain ⟨a1, a2, a3, h12, h13, h23, hN⟩ := hcard3
  have hN_iff : ∀ z : Fin 23, T.Adj v z ↔ z = a1 ∨ z = a2 ∨ z = a3 := by
    intro z
    rw [← SimpleGraph.mem_neighborFinset, hN]
    simp
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact hmax.prop {a, b, c} hclq
  let col : Fin 23 → Fin 4 := fun x =>
    if T.Adj v x then 0
    else if x = v ∨ T.Adj a1 x then 1
    else if T.Adj a2 x then 2
    else 3
  have hcol : ∀ i j : Fin 23, T.Adj i j → col i ≠ col j := by
    intro i j hij heq
    by_cases hvi : T.Adj v i
    · have hvj : T.Adj v j := by
        by_contra hnvj
        have hci : col i = 0 := by simp [col, hvi]
        have hcj : col j ≠ 0 := by simp only [col, hnvj, if_false]; split_ifs <;> decide
        exact hcj (heq.symm.trans hci)
      exact hno_tri i j v hij ⟨hvi.symm, hvj.symm⟩
    · by_cases hvj : T.Adj v j
      · have hcj : col j = 0 := by simp [col, hvj]
        have hci : col i ≠ 0 := by simp only [col, hvi, if_false]; split_ifs <;> decide
        exact hci (heq.trans hcj)
      · -- Neither `i` nor `j` is in `N(v)`.
        have hi_ne_a : i ≠ a1 ∧ i ≠ a2 ∧ i ≠ a3 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact hvi ((hN_iff _).mpr (by simp))
        have hj_ne_a : j ≠ a1 ∧ j ≠ a2 ∧ j ≠ a3 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact hvj ((hN_iff _).mpr (by simp))
        have hiv : i ≠ v := fun h => by subst h; exact hvj hij
        have hjv : j ≠ v := fun h => by subst h; exact hvi hij.symm
        by_cases ha1i : T.Adj a1 i
        · have hci : col i = 1 := by simp [col, hvi, ha1i]
          have ha1j : T.Adj a1 j := by
            by_contra hna1j
            have hcj : col j ≠ 1 := by simp only [col, hvj, hjv, hna1j, or_self, if_false]; split_ifs <;> decide
            exact hcj (heq.symm.trans hci)
          exact hno_tri i j a1 hij ⟨ha1i.symm, ha1j.symm⟩
        · by_cases ha2i : T.Adj a2 i
          · have hci : col i = 2 := by simp [col, hvi, hiv, ha1i, ha2i]
            have ha2j : T.Adj a2 j := by
              by_contra hna2j
              have hcj : col j ≠ 2 := by
                simp only [col, hvj, hjv, hna2j, if_false]
                split_ifs <;> decide
              exact hcj (heq.symm.trans hci)
            exact hno_tri i j a2 hij ⟨ha2i.symm, ha2j.symm⟩
          · have hci : col i = 3 := by simp [col, hvi, hiv, ha1i, ha2i]
            have hna1j : ¬ T.Adj a1 j := by
              intro ha1j
              have hcj : col j = 1 := by simp [col, hvj, ha1j]
              have : (3 : Fin 4) = 1 := hci.symm.trans (heq.trans hcj)
              exact absurd this (by decide)
            have hna2j : ¬ T.Adj a2 j := by
              intro ha2j
              have hcj : col j = 2 := by simp [col, hvj, hjv, hna1j, ha2j]
              have : (3 : Fin 4) = 2 := hci.symm.trans (heq.trans hcj)
              exact absurd this (by decide)
            obtain ⟨zi, hvzi, hzii⟩ := maximal_cliqueFree3_common_neighbor T hmax v i (Ne.symm hiv) hvi
            rw [hN_iff] at hvzi
            have ha3i : T.Adj a3 i := by
              rcases hvzi with rfl | rfl | rfl
              · exact absurd hzii ha1i
              · exact absurd hzii ha2i
              · exact hzii
            obtain ⟨zj, hvzj, hzjj⟩ := maximal_cliqueFree3_common_neighbor T hmax v j (Ne.symm hjv) hvj
            rw [hN_iff] at hvzj
            have ha3j : T.Adj a3 j := by
              rcases hvzj with rfl | rfl | rfl
              · exact absurd hzjj hna1j
              · exact absurd hzjj hna2j
              · exact hzjj
            exact hno_tri i j a3 hij ⟨ha3i.symm, ha3j.symm⟩
  exact h1_of_four_colorable_edgeCount_le_59 T col hcol he

/-- Any edge-maximal triangle-free graph on `Fin 23` with a vertex of degree at most 5 is properly
6-colorable, so if `edgeCount T ≤ 49` it admits a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_maximal_degree_le_5_edgeCount_le_49 (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (v : Fin 23) (hv : T.degree v ≤ 5) (he : edgeCount T ≤ 49) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact hmax.prop {a, b, c} hclq
  let e : T.neighborFinset v ≃ Fin (T.degree v) :=
    (T.neighborFinset v).equivFin
  have hdom : ∀ x : Fin 23, x ≠ v → ¬ T.Adj v x → ∃ a : T.neighborFinset v, T.Adj a.1 x := by
    intro x hxv hnadj
    obtain ⟨z, hvz, hzx⟩ := maximal_cliqueFree3_common_neighbor T hmax v x (Ne.symm hxv) hnadj
    exact ⟨⟨z, (SimpleGraph.mem_neighborFinset T v z).mpr hvz⟩, hzx⟩
  let col : Fin 23 → Fin 6 := fun x =>
    if h1 : T.Adj v x then 0
    else if h2 : x = v then 1
    else ⟨(e (Classical.choose (hdom x h2 h1))).val + 1, by
      have := (e (Classical.choose (hdom x h2 h1))).isLt; omega⟩
  have hcol : ∀ i j : Fin 23, T.Adj i j → col i ≠ col j := by
    intro i j hij heq
    by_cases hvi : T.Adj v i
    · by_cases hvj : T.Adj v j
      · exact hno_tri i j v hij ⟨hvi.symm, hvj.symm⟩
      · have hci : col i = 0 := by simp [col, hvi]
        have hcj : col j ≠ 0 := by
          simp only [col, hvj, dite_false]
          split_ifs
          · decide
          · exact Fin.ne_of_val_ne (by simp)
        exact hcj (heq.symm.trans hci)
    · by_cases hvj : T.Adj v j
      · have hcj : col j = 0 := by simp [col, hvj]
        have hci : col i ≠ 0 := by
          simp only [col, hvi, dite_false]
          split_ifs
          · decide
          · exact Fin.ne_of_val_ne (by simp)
        exact hci (heq.trans hcj)
      · have hiv : i ≠ v := fun h => by subst h; exact hvj hij
        have hjv : j ≠ v := fun h => by subst h; exact hvi hij.symm
        have hci : col i = ⟨(e (Classical.choose (hdom i hiv hvi))).val + 1, by
            have := (e (Classical.choose (hdom i hiv hvi))).isLt; omega⟩ := by
          simp [col, hvi, hiv]
        have hcj : col j = ⟨(e (Classical.choose (hdom j hjv hvj))).val + 1, by
            have := (e (Classical.choose (hdom j hjv hvj))).isLt; omega⟩ := by
          simp [col, hvj, hjv]
        have hval : (e (Classical.choose (hdom i hiv hvi))).val =
            (e (Classical.choose (hdom j hjv hvj))).val := by
          have := congrArg Fin.val (hci.symm.trans (heq.trans hcj))
          dsimp at this
          omega
        have ha_eq : Classical.choose (hdom i hiv hvi) = Classical.choose (hdom j hjv hvj) :=
          e.injective (Fin.ext hval)
        have hai : T.Adj (Classical.choose (hdom i hiv hvi)).1 i :=
          Classical.choose_spec (hdom i hiv hvi)
        have haj : T.Adj (Classical.choose (hdom i hiv hvi)).1 j := by
          rw [ha_eq]
          exact Classical.choose_spec (hdom j hjv hvj)
        exact hno_tri i j (Classical.choose (hdom i hiv hvi)).1 hij ⟨hai.symm, haj.symm⟩
  exact h1_of_six_colorable_edgeCount_le_49 T col hcol he

lemma handshake_finset {n : ℕ} (T : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ i ∈ S, ∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0) =
    2 * ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
  rw [two_mul]
  have hsplit : ∀ i j : Fin n,
      (if T.Adj i j then (1 : ℕ) else 0) =
      (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
      (if j < i ∧ T.Adj i j then (1 : ℕ) else 0) := by
    intro i j
    by_cases hadj : T.Adj i j
    · have hne : i ≠ j := T.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hadj, hlt, not_lt_of_gt hlt]
      · simp [hadj, hgt, not_lt_of_gt hgt]
    · simp [hadj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [T.adj_comm]

/-- Independent set of size 14: if `T` is triangle-free on `Fin 23` and has an independent set
`I` of size at least 14, then `T` admits a 2-coloring with at most 19 monochromatic edges.
(If `|I| ≥ 15` this follows from `h1_of_indep_ge_15`; if `|I| = 14`, then `S = V \ I` has 9
vertices, so `e(S) ≤ 20`, and `e(S) = 20` forces `S ≅ K_{4,5}`, making `T` bipartite.) -/
theorem h1_of_indep_ge_14 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (I : Finset (Fin 23)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) (hI : 14 ≤ I.card) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  by_cases hI15 : 15 ≤ I.card
  · exact h1_of_indep_ge_15 T htri I hind hI15
  have hI14 : I.card = 14 := by omega
  let S : Finset (Fin 23) := Finset.univ \ I
  have hS_card : S.card = 9 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    change S.card + I.card = 23 at h
    omega
  let eS := ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0
  have hmono_I : monoCost T (fun x => decide (x ∈ I)) = eS := by
    simp only [monoCost, eS]
    have hR : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin 23, ∑ j : Fin 23,
          if i ∈ S ∧ j ∈ S ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi; simp [hi]
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · exact absurd hij (hind i hi j hj)
      · simp [S, hlt, hij, hi, hj]
      · simp [S, hlt, hij, hi, hj]
      · simp [S, hlt, hij, hi, hj]
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt, hij]
  by_cases he19 : eS ≤ 19
  · exact ⟨fun x => decide (x ∈ I), by rw [hmono_I]; exact he19⟩
  have hmantel : 4 * eS ≤ S.card ^ 2 := mantel_finset T htri S
  have he20 : eS = 20 := by rw [hS_card] at hmantel; omega
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {a, b, c} hclq
  -- Since `∑ x ∈ S, dS x = 2 * eS = 40` and `S.card = 9`, some `x0 ∈ S` has `dS x0 ≥ 5`.
  let dS : Fin 23 → ℕ := fun i => ∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0
  have hhandshake : ∑ i ∈ S, dS i = 2 * eS := handshake_finset T S
  have hx0 : ∃ x0 ∈ S, 5 ≤ dS x0 := by
    by_contra h
    push Not at h
    have hle : ∑ i ∈ S, dS i ≤ ∑ _i ∈ S, (4 : ℕ) :=
      Finset.sum_le_sum fun i hi => by have := h i hi; omega
    simp only [Finset.sum_const, smul_eq_mul, hS_card] at hle
    omega
  obtain ⟨x0, hx0S, hx0_deg⟩ := hx0
  let W1 : Finset (Fin 23) := S.filter (fun y => T.Adj x0 y)
  let W2 : Finset (Fin 23) := S \ W1
  have hW1_card : W1.card = dS x0 := by
    simp [W1, dS]
  have hW1_sub : W1 ⊆ S := Finset.filter_subset _ _
  have hW12_card : W2.card + W1.card = 9 := by
    have h := Finset.card_sdiff_add_card_eq_card hW1_sub
    change W2.card + W1.card = S.card at h
    omega
  have hW1_ind : ∀ a ∈ W1, ∀ b ∈ W1, ¬ T.Adj a b := by
    intro a ha b hb hab
    simp only [W1, Finset.mem_filter] at ha hb
    exact hno_tri a b x0 hab ⟨ha.2.symm, hb.2.symm⟩
  have hW12_disj : Disjoint W2 W1 := Finset.sdiff_disjoint
  have hW12_union : W2 ∪ W1 = S := Finset.sdiff_union_of_subset hW1_sub
  have heS_eq : eS = (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) +
      (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
    have hsplit : eS =
        (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W2, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W1, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W1, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
      simp only [eS, ← hW12_union]
      rw [Finset.sum_union hW12_disj]
      simp_rw [Finset.sum_union hW12_disj, Finset.sum_add_distrib]
      omega
    have hW1_zero : (∑ i ∈ W1, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]; intro h; exact hW1_ind i hi j hj h.2
    have hcross : (∑ i ∈ W2, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W1, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm (s := W1) (t := W2), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      by_cases hadj : T.Adj y z
      · have hne : y ≠ z := T.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hadj.symm, hlt, not_lt_of_gt hlt]
        · simp [hadj, hadj.symm, hgt, not_lt_of_gt hgt]
      · have hadj' : ¬ T.Adj z y := fun h => hadj h.symm
        simp [hadj, hadj']
    omega
  -- `W2` is independent: otherwise `e(W1, W2) + e(W2) ≤ 19`, contradicting `eS = 20`.
  have hW2_ind : ∀ a ∈ W2, ∀ b ∈ W2, ¬ T.Adj a b := by
    intro a ha b hb hab
    have hab_ne : a ≠ b := T.ne_of_adj hab
    have hpair_le : (∑ z ∈ W1, if T.Adj a z then (1 : ℕ) else 0) +
        (∑ z ∈ W1, if T.Adj b z then (1 : ℕ) else 0) ≤ W1.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ z ∈ W1, ((if T.Adj a z then (1 : ℕ) else 0) + (if T.Adj b z then (1 : ℕ) else 0))
          ≤ ∑ _z ∈ W1, (1 : ℕ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases haz : T.Adj a z <;> by_cases hbz : T.Adj b z
            · exact absurd ⟨haz, hbz⟩ (hno_tri a b z hab)
            · simp [haz, hbz]
            · simp [haz, hbz]
            · simp [haz, hbz]
        _ = W1.card := by simp
    have hsub_ab : ({a, b} : Finset (Fin 23)) ⊆ W2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_ab : ({a, b} : Finset (Fin 23)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
    have hcross_le : (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤
        (W2.card - 1) * W1.card := by
      have hsplit_W2 : (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) =
          (∑ y ∈ W2 \ {a, b}, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) +
          (∑ y ∈ ({a, b} : Finset (Fin 23)), ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) := by
        conv_lhs => rw [← Finset.sdiff_union_of_subset hsub_ab]
        exact Finset.sum_union Finset.sdiff_disjoint
      have h1 : (∑ y ∈ W2 \ {a, b}, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤
          (W2 \ {a, b}).card * W1.card := by
        calc (∑ y ∈ W2 \ {a, b}, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0)
            ≤ ∑ _y ∈ W2 \ {a, b}, W1.card := by
              refine Finset.sum_le_sum fun y _ => ?_
              calc (∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0)
                  ≤ ∑ _z ∈ W1, (1 : ℕ) := Finset.sum_le_sum fun z _ => by split_ifs <;> omega
                _ = W1.card := by simp
          _ = (W2 \ {a, b}).card * W1.card := by simp
      have h2 : (∑ y ∈ ({a, b} : Finset (Fin 23)), ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤
          W1.card := by
        rw [Finset.sum_pair hab_ne]
        exact hpair_le
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub_ab
      have hW2_ge2 : 2 ≤ W2.card := by omega
      have hmul : (W2 \ {a, b}).card * W1.card + W1.card = (W2.card - 1) * W1.card := by
        have h' : (W2 \ {a, b}).card + 1 = W2.card - 1 := by omega
        rw [← h', add_mul, one_mul]
      omega
    have hmantel2 := mantel_finset T htri W2
    have hW1_ge5 : 5 ≤ W1.card := by omega
    have hW2_le4 : W2.card ≤ 4 := by omega
    have hW2_ge2 : 2 ≤ W2.card := by
      have := Finset.card_le_card hsub_ab; omega
    obtain ⟨k, hk⟩ : ∃ k, W2.card = k + 1 := ⟨W2.card - 1, by omega⟩
    have hcross_le' : (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤ k * W1.card := by
      simpa [hk] using hcross_le
    nlinarith
  -- Since `W1` and `W2` are independent and `eS = 20`, we have `W1.card = 5`, `W2.card = 4`,
  -- and every vertex of `W1` is adjacent to every vertex of `W2`.
  have hcomplete : ∀ y ∈ W1, ∀ z ∈ W2, T.Adj y z := by
    intro y hy z hz
    by_contra hnadj
    have hW2_zero : (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]; intro h; exact hW2_ind i hi j hj h.2
    have hlt : (∑ a ∈ W2, ∑ b ∈ W1, if T.Adj a b then (1 : ℕ) else 0) < W2.card * W1.card := by
      have hlt_z : (∑ b ∈ W1, if T.Adj z b then (1 : ℕ) else 0) < W1.card := by
        calc (∑ b ∈ W1, if T.Adj z b then (1 : ℕ) else 0)
            < ∑ _b ∈ W1, (1 : ℕ) := by
              refine Finset.sum_lt_sum (fun b _ => by split_ifs <;> omega) ⟨y, hy, ?_⟩
              have hnadj' : ¬ T.Adj z y := fun h => hnadj h.symm
              simp [hnadj']
          _ = W1.card := by simp
      calc (∑ a ∈ W2, ∑ b ∈ W1, if T.Adj a b then (1 : ℕ) else 0)
          < ∑ _a ∈ W2, W1.card := by
            refine Finset.sum_lt_sum (fun a _ => ?_) ⟨z, hz, hlt_z⟩
            calc (∑ b ∈ W1, if T.Adj a b then (1 : ℕ) else 0)
                ≤ ∑ _b ∈ W1, (1 : ℕ) := Finset.sum_le_sum fun b _ => by split_ifs <;> omega
              _ = W1.card := by simp
        _ = W2.card * W1.card := by simp
    have hprod : W2.card * W1.card ≤ 20 := by nlinarith
    omega
  -- Therefore no vertex in `I` can be adjacent to both `W1` and `W2`, so `T` is bipartite!
  let c : Fin 23 → Bool := fun x =>
    if x ∈ W2 ∨ (x ∈ I ∧ ∃ y ∈ W1, T.Adj x y) then true else false
  refine ⟨c, ?_⟩
  have hzero : monoCost T c = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro ⟨_, hij, heq⟩
    by_cases hci : c i = true
    · have hcj : c j = true := heq.symm.trans hci
      have hi_or : i ∈ W2 ∨ (i ∈ I ∧ ∃ y ∈ W1, T.Adj i y) := by simpa [c] using hci
      have hj_or : j ∈ W2 ∨ (j ∈ I ∧ ∃ y ∈ W1, T.Adj j y) := by simpa [c] using hcj
      rcases hi_or with hi2 | ⟨hiI, yi, hyi1, hiyi⟩
      · rcases hj_or with hj2 | ⟨hjI, yj, hyj1, hjyj⟩
        · exact hW2_ind i hi2 j hj2 hij
        · exact hno_tri i j yj hij ⟨(hcomplete yj hyj1 i hi2).symm, hjyj⟩
      · rcases hj_or with hj2 | ⟨hjI, _, _, _⟩
        · exact hno_tri i j yi hij ⟨hiyi, (hcomplete yi hyi1 j hj2).symm⟩
        · exact hind i hiI j hjI hij
    · have hci_f : c i = false := by cases h : c i <;> simp_all
      have hcj_f : c j = false := heq.symm.trans hci_f
      have hi_not : ¬(i ∈ W2 ∨ (i ∈ I ∧ ∃ y ∈ W1, T.Adj i y)) := by simpa [c] using hci_f
      have hj_not : ¬(j ∈ W2 ∨ (j ∈ I ∧ ∃ y ∈ W1, T.Adj j y)) := by simpa [c] using hcj_f
      push Not at hi_not hj_not
      by_cases hiI : i ∈ I
      · by_cases hjI : j ∈ I
        · exact hind i hiI j hjI hij
        · have hjS : j ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩
          have hj1 : j ∈ W1 := by
            by_contra hnj1; exact hj_not.1 (Finset.mem_sdiff.mpr ⟨hjS, hnj1⟩)
          exact hi_not.2 hiI j hj1 hij
      · have hiS : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiI⟩
        have hi1 : i ∈ W1 := by
          by_contra hni1; exact hi_not.1 (Finset.mem_sdiff.mpr ⟨hiS, hni1⟩)
        by_cases hjI : j ∈ I
        · exact hj_not.2 hjI i hi1 hij.symm
        · have hjS : j ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩
          have hj1 : j ∈ W1 := by
            by_contra hnj1; exact hj_not.1 (Finset.mem_sdiff.mpr ⟨hjS, hnj1⟩)
          exact hW1_ind i hi1 j hj1 hij
  omega

/-- Mantel rigidity on 9 vertices: if `T` is triangle-free and `S` has 9 vertices with 20 edges,
then `S` is a complete bipartite graph `K_{4,5}` (partitioned into two independent sets `W1, W2`
with every vertex of `W1` adjacent to every vertex of `W2`). -/
lemma mantel_9_rigidity {n : ℕ} (T : SimpleGraph (Fin n)) (htri : T.CliqueFree 3)
    (S : Finset (Fin n)) (hS_card : S.card = 9)
    (he20 : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = 20) :
    ∃ W1 W2 : Finset (Fin n),
      W1 ∪ W2 = S ∧ Disjoint W1 W2 ∧
      (∀ a ∈ W1, ∀ b ∈ W1, ¬ T.Adj a b) ∧
      (∀ a ∈ W2, ∀ b ∈ W2, ¬ T.Adj a b) ∧
      (∀ y ∈ W1, ∀ z ∈ W2, T.Adj y z) := by
  have hno_tri : ∀ a b c : Fin n, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin n)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {a, b, c} hclq
  let dS : Fin n → ℕ := fun i => ∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0
  have hhandshake : ∑ i ∈ S, dS i = 2 * 20 := by
    rw [← he20]; exact handshake_finset T S
  have hx0 : ∃ x0 ∈ S, 5 ≤ dS x0 := by
    by_contra h
    push Not at h
    have hle : ∑ i ∈ S, dS i ≤ ∑ _i ∈ S, (4 : ℕ) :=
      Finset.sum_le_sum fun i hi => by have := h i hi; omega
    simp only [Finset.sum_const, smul_eq_mul, hS_card] at hle
    omega
  obtain ⟨x0, hx0S, hx0_deg⟩ := hx0
  let W1 : Finset (Fin n) := S.filter (fun y => T.Adj x0 y)
  let W2 : Finset (Fin n) := S \ W1
  have hW1_card : W1.card = dS x0 := by simp [W1, dS]
  have hW1_sub : W1 ⊆ S := Finset.filter_subset _ _
  have hW12_card : W2.card + W1.card = 9 := by
    have h := Finset.card_sdiff_add_card_eq_card hW1_sub
    change W2.card + W1.card = S.card at h
    omega
  have hW1_ind : ∀ a ∈ W1, ∀ b ∈ W1, ¬ T.Adj a b := by
    intro a ha b hb hab
    simp only [W1, Finset.mem_filter] at ha hb
    exact hno_tri a b x0 hab ⟨ha.2.symm, hb.2.symm⟩
  have hW12_disj : Disjoint W2 W1 := Finset.sdiff_disjoint
  have hW12_union : W2 ∪ W1 = S := Finset.sdiff_union_of_subset hW1_sub
  have heS_eq : 20 = (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) +
      (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
    have hsplit : 20 =
        (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W2, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W1, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W1, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
      rw [← he20, ← hW12_union, Finset.sum_union hW12_disj]
      simp_rw [Finset.sum_union hW12_disj, Finset.sum_add_distrib]
      omega
    have hW1_zero : (∑ i ∈ W1, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]; intro h; exact hW1_ind i hi j hj h.2
    have hcross : (∑ i ∈ W2, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W1, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm (s := W1) (t := W2), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hadj : T.Adj y z
      · have hne : y ≠ z := T.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hadj.symm, hlt, not_lt_of_gt hlt]
        · simp [hadj, hadj.symm, hgt, not_lt_of_gt hgt]
      · have hadj' : ¬ T.Adj z y := fun h => hadj h.symm
        simp [hadj, hadj']
    omega
  have hW2_ind : ∀ a ∈ W2, ∀ b ∈ W2, ¬ T.Adj a b := by
    intro a ha b hb hab
    have hab_ne : a ≠ b := T.ne_of_adj hab
    have hpair_le : (∑ z ∈ W1, if T.Adj a z then (1 : ℕ) else 0) +
        (∑ z ∈ W1, if T.Adj b z then (1 : ℕ) else 0) ≤ W1.card := by
      rw [← Finset.sum_add_distrib]
      calc (∑ z ∈ W1, ((if T.Adj a z then (1 : ℕ) else 0) + (if T.Adj b z then (1 : ℕ) else 0)))
          ≤ ∑ _z ∈ W1, (1 : ℕ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases haz : T.Adj a z <;> by_cases hbz : T.Adj b z
            · exact absurd ⟨haz, hbz⟩ (hno_tri a b z hab)
            · simp [haz, hbz]
            · simp [haz, hbz]
            · simp [haz, hbz]
        _ = W1.card := by simp
    have hsub_ab : ({a, b} : Finset (Fin n)) ⊆ W2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_ab : ({a, b} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
    have hcross_le : (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤
        (W2.card - 1) * W1.card := by
      have hsplit_W2 : (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) =
          (∑ y ∈ W2 \ {a, b}, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) +
          (∑ y ∈ ({a, b} : Finset (Fin n)), ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) := by
        conv_lhs => rw [← Finset.sdiff_union_of_subset hsub_ab]
        exact Finset.sum_union Finset.sdiff_disjoint
      have h1 : (∑ y ∈ W2 \ {a, b}, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤
          (W2 \ {a, b}).card * W1.card := by
        calc (∑ y ∈ W2 \ {a, b}, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0)
            ≤ ∑ _y ∈ W2 \ {a, b}, W1.card := by
              refine Finset.sum_le_sum fun y _ => ?_
              calc (∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0)
                  ≤ ∑ _z ∈ W1, (1 : ℕ) := Finset.sum_le_sum fun z _ => by split_ifs <;> omega
                _ = W1.card := by simp
          _ = (W2 \ {a, b}).card * W1.card := by simp
      have h2 : (∑ y ∈ ({a, b} : Finset (Fin n)), ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤
          W1.card := by
        rw [Finset.sum_pair hab_ne]
        exact hpair_le
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub_ab
      have hW2_ge2 : 2 ≤ W2.card := by omega
      have hmul : (W2 \ {a, b}).card * W1.card + W1.card = (W2.card - 1) * W1.card := by
        have h' : (W2 \ {a, b}).card + 1 = W2.card - 1 := by omega
        rw [← h', add_mul, one_mul]
      omega
    have hmantel2 := mantel_finset T htri W2
    have hW1_ge5 : 5 ≤ W1.card := by omega
    have hW2_le4 : W2.card ≤ 4 := by omega
    have hW2_ge2 : 2 ≤ W2.card := by
      have := Finset.card_le_card hsub_ab; omega
    obtain ⟨k, hk⟩ : ∃ k, W2.card = k + 1 := ⟨W2.card - 1, by omega⟩
    have hcross_le' : (∑ y ∈ W2, ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0) ≤ k * W1.card := by
      simpa [hk] using hcross_le
    nlinarith
  have hcomplete : ∀ y ∈ W1, ∀ z ∈ W2, T.Adj y z := by
    intro y hy z hz
    by_contra hnadj
    have hW2_zero : (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]; intro h; exact hW2_ind i hi j hj h.2
    have hlt : (∑ a ∈ W2, ∑ b ∈ W1, if T.Adj a b then (1 : ℕ) else 0) < W2.card * W1.card := by
      have hlt_z : (∑ b ∈ W1, if T.Adj z b then (1 : ℕ) else 0) < W1.card := by
        calc (∑ b ∈ W1, if T.Adj z b then (1 : ℕ) else 0)
            < ∑ _b ∈ W1, (1 : ℕ) := by
              refine Finset.sum_lt_sum (fun b _ => by split_ifs <;> omega) ⟨y, hy, ?_⟩
              have hnadj' : ¬ T.Adj z y := fun h => hnadj h.symm
              simp [hnadj']
          _ = W1.card := by simp
      calc (∑ a ∈ W2, ∑ b ∈ W1, if T.Adj a b then (1 : ℕ) else 0)
          < ∑ _a ∈ W2, W1.card := by
            refine Finset.sum_lt_sum (fun a _ => ?_) ⟨z, hz, hlt_z⟩
            calc (∑ b ∈ W1, if T.Adj a b then (1 : ℕ) else 0)
                ≤ ∑ _b ∈ W1, (1 : ℕ) := Finset.sum_le_sum fun b _ => by split_ifs <;> omega
              _ = W1.card := by simp
        _ = W2.card * W1.card := by simp
    have hprod : W2.card * W1.card ≤ 20 := by nlinarith
    omega
  exact ⟨W1, W2, by rw [Finset.union_comm, hW12_union], hW12_disj.symm, hW1_ind, hW2_ind, hcomplete⟩

/-- High-degree regime sharpened to `Δ ≥ 13`: if `T` is triangle-free on `Fin 23` and has a vertex
`u` of degree at least 13, then `T` admits a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_degree_ge_13 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (u : Fin 23) (hu : 13 ≤ T.degree u) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  by_cases hu14 : 14 ≤ T.degree u
  · exact h1_of_degree_ge_14 T htri u hu14
  have hu13 : T.degree u = 13 := by omega
  let S : Finset (Fin 23) := Finset.univ.filter (fun x => x ≠ u ∧ ¬ T.Adj u x)
  have hS_card : S.card = 9 := by
    have hdisj1 : Disjoint S (T.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro x hx hnx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [SimpleGraph.mem_neighborFinset] at hnx
      exact hx.2 hnx
    have hunion : S ∪ T.neighborFinset u ∪ {u} = Finset.univ := by
      ext x
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, Finset.mem_singleton, iff_true]
      by_cases hxu : x = u
      · exact Or.inr hxu
      · by_cases hadj : T.Adj u x
        · exact Or.inl (Or.inr hadj)
        · exact Or.inl (Or.inl ⟨hxu, hadj⟩)
    have hnotmem : u ∉ S ∪ T.neighborFinset u := by
      simp [S, SimpleGraph.mem_neighborFinset]
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
      Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, ← SimpleGraph.degree] at h1
    omega
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {a, b, c} hclq
  let eS := ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0
  have hmono_u : monoCost T (fun x => decide (T.Adj u x)) = eS := by
    have hmemS : ∀ x : Fin 23, x ∈ S ↔ x ≠ u ∧ ¬ T.Adj u x := by intro x; simp [S]
    simp only [monoCost, eS]
    have hR : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin 23, ∑ j : Fin 23,
          if i ∈ S ∧ j ∈ S ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi; simp [hi]
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · have hi' := (hmemS i).mp hi
        have hj' := (hmemS j).mp hj
        simp [hlt, hij, hi, hj, hi'.2, hj'.2]
      · simp only [hlt, hij, hi, hj, true_and, false_and, if_false]
        rw [if_neg]
        intro heq
        have hi' := (hmemS i).mp hi
        have hnj : ¬ T.Adj u j := by intro huj; simp [hi'.2, huj] at heq
        have hju : j = u := by by_contra hne; exact hj ((hmemS j).mpr ⟨hne, hnj⟩)
        subst hju; exact hi'.2 hij.symm
      · simp only [hlt, hij, hi, hj, false_and, if_false]
        rw [if_neg]
        intro heq
        have hj' := (hmemS j).mp hj
        have hni : ¬ T.Adj u i := by intro hui; simp [hui, hj'.2] at heq
        have hiu : i = u := by by_contra hne; exact hi ((hmemS i).mpr ⟨hne, hni⟩)
        subst hiu; exact hj'.2 hij
      · simp only [hlt, hij, hi, hj, false_and, if_false]
        rw [if_neg]
        intro heq
        by_cases hiu : i = u
        · subst hiu; simp [hij] at heq
        · have hui : T.Adj u i := by by_contra hni; exact hi ((hmemS i).mpr ⟨hiu, hni⟩)
          have huj : T.Adj u j := by by_contra hnj; simp [hui, hnj] at heq
          exact hno_tri i j u hij ⟨hui.symm, huj.symm⟩
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt, hij]
  by_cases he19 : eS ≤ 19
  · exact ⟨fun x => decide (T.Adj u x), by rw [hmono_u]; exact he19⟩
  have hmantel : 4 * eS ≤ S.card ^ 2 := mantel_finset T htri S
  have he20 : eS = 20 := by rw [hS_card] at hmantel; omega
  obtain ⟨W1, W2, hW_union, _, hW1_ind, hW2_ind, hcomplete⟩ := mantel_9_rigidity T htri S hS_card he20
  let c : Fin 23 → Bool := fun x =>
    if x ∈ W2 ∨ (T.Adj u x ∧ ∃ y ∈ W1, T.Adj x y) then true else false
  refine ⟨c, ?_⟩
  -- Every monochromatic edge under `c` is incident to `u`, so `monoCost T c ≤ T.degree u = 13 ≤ 19`.
  have hle_deg : monoCost T c ≤ T.degree u := by
    have hdeg_eq : T.degree u = ∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ (i = u ∨ j = u) ∧ T.Adj i j then (1 : ℕ) else 0 := by
      have h1 : ∀ i j : Fin 23,
          (if i < j ∧ (i = u ∨ j = u) ∧ T.Adj i j then (1 : ℕ) else 0) =
          (if i = u ∧ u < j ∧ T.Adj u j then (1 : ℕ) else 0) +
          (if j = u ∧ i < u ∧ T.Adj i u then (1 : ℕ) else 0) := by
        intro i j
        by_cases hi : i = u <;> by_cases hj : j = u
        · subst hi hj; simp
        · subst hi; simp [hj]
        · subst hj; simp [hi]
        · simp [hi, hj]
      simp_rw [h1, Finset.sum_add_distrib]
      have s1 : (∑ i : Fin 23, ∑ j : Fin 23, if i = u ∧ u < j ∧ T.Adj u j then (1 : ℕ) else 0) =
          ∑ j : Fin 23, if u < j ∧ T.Adj u j then (1 : ℕ) else 0 := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ u) h
      have s2 : (∑ i : Fin 23, ∑ j : Fin 23, if j = u ∧ i < u ∧ T.Adj i u then (1 : ℕ) else 0) =
          ∑ i : Fin 23, if i < u ∧ T.Adj u i then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single u]
        · simp [T.adj_comm]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [s1, s2, ← Finset.sum_add_distrib]
      have hcard : (∑ j : Fin 23, ((if u < j ∧ T.Adj u j then (1 : ℕ) else 0) +
          (if j < u ∧ T.Adj u j then (1 : ℕ) else 0))) =
          ∑ j : Fin 23, if T.Adj u j then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hadj : T.Adj u j
        · have hne : j ≠ u := (T.ne_of_adj hadj).symm
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hadj, hlt, not_lt_of_gt hlt]
          · simp [hadj, hgt, not_lt_of_gt hgt]
        · simp [hadj]
      rw [hcard]
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
    rw [hdeg_eq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;> by_cases hceq : c i = c j
    · simp only [hlt, hij, hceq, and_self, if_true]
      have hor : i = u ∨ j = u := by
        by_contra hnu
        push Not at hnu
        obtain ⟨hiu, hju⟩ := hnu
        by_cases hci : c i = true
        · have hcj : c j = true := hceq.symm.trans hci
          have hi_or : i ∈ W2 ∨ (T.Adj u i ∧ ∃ y ∈ W1, T.Adj i y) := by simpa [c] using hci
          have hj_or : j ∈ W2 ∨ (T.Adj u j ∧ ∃ y ∈ W1, T.Adj j y) := by simpa [c] using hcj
          rcases hi_or with hi2 | ⟨hui, yi, hyi1, hiyi⟩
          · rcases hj_or with hj2 | ⟨huj, yj, hyj1, hjyj⟩
            · exact hW2_ind i hi2 j hj2 hij
            · exact hno_tri i j yj hij ⟨(hcomplete yj hyj1 i hi2).symm, hjyj⟩
          · rcases hj_or with hj2 | ⟨huj, _, _, _⟩
            · exact hno_tri i j yi hij ⟨hiyi, (hcomplete yi hyi1 j hj2).symm⟩
            · exact hno_tri i j u hij ⟨hui.symm, huj.symm⟩
        · have hci_f : c i = false := by cases h : c i <;> simp_all
          have hcj_f : c j = false := hceq.symm.trans hci_f
          have hi_not : ¬(i ∈ W2 ∨ (T.Adj u i ∧ ∃ y ∈ W1, T.Adj i y)) := by simpa [c] using hci_f
          have hj_not : ¬(j ∈ W2 ∨ (T.Adj u j ∧ ∃ y ∈ W1, T.Adj j y)) := by simpa [c] using hcj_f
          push Not at hi_not hj_not
          by_cases hui : T.Adj u i
          · by_cases huj : T.Adj u j
            · exact hno_tri i j u hij ⟨hui.symm, huj.symm⟩
            · have hjS : j ∈ S := by simp [S, hju, huj]
              rw [← hW_union, Finset.mem_union] at hjS
              have hj1 : j ∈ W1 := hjS.resolve_right hj_not.1
              exact hi_not.2 hui j hj1 hij
          · have hiS : i ∈ S := by simp [S, hiu, hui]
            rw [← hW_union, Finset.mem_union] at hiS
            have hi1 : i ∈ W1 := hiS.resolve_right hi_not.1
            by_cases huj : T.Adj u j
            · exact hj_not.2 huj i hi1 hij.symm
            · have hjS : j ∈ S := by simp [S, hju, huj]
              rw [← hW_union, Finset.mem_union] at hjS
              have hj1 : j ∈ W1 := hjS.resolve_right hj_not.1
              exact hW1_ind i hi1 j hj1 hij
      simp [hor]
    · simp [hlt, hij, hceq]
    · simp [hlt, hij]
    · simp [hlt, hij]
    · simp [hlt]
    · simp [hlt]
    · simp [hlt]
    · simp [hlt]
  omega

/-- Eight-colorable cut bound: averaging over all 70 balanced 4-subsets of `Fin 8` yields a
2-coloring with `7 * monoCost T c ≤ 3 * edgeCount T`. -/
theorem exists_monoCost_le_three_sevenths_of_eight_colorable {n : ℕ} (T : SimpleGraph (Fin n))
    (col : Fin n → Fin 8) (hcol : ∀ i j : Fin n, T.Adj i j → col i ≠ col j) :
    ∃ c : Fin n → Bool, 7 * monoCost T c ≤ 3 * edgeCount T := by
  let P : Finset (Finset (Fin 8)) := (Finset.univ : Finset (Fin 8)).powersetCard 4
  have hP_card : P.card = 70 := by decide
  have hpair : ∀ a b : Fin 8, a ≠ b →
      (∑ S ∈ P, if decide (a ∈ S) = decide (b ∈ S) then (1 : ℕ) else 0) = 30 := by
    decide
  have hsum : (∑ S ∈ P, monoCost T (fun x => decide (col x ∈ S))) = 30 * edgeCount T := by
    simp only [monoCost, edgeCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j ∧ T.Adj i j
    · simp only [hij, true_and, if_true, mul_one]
      exact hpair (col i) (col j) (hcol i j hij.2)
    · simp only [hij, if_false, mul_zero]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [if_neg]
      intro h; exact hij ⟨h.1, h.2.1⟩
  by_contra h
  push Not at h
  have hlt : 70 * (3 * edgeCount T) < ∑ S ∈ P, 7 * monoCost T (fun x => decide (col x ∈ S)) := by
    calc 70 * (3 * edgeCount T)
        = ∑ _S ∈ P, (3 * edgeCount T) := by simp [hP_card]
      _ < ∑ S ∈ P, 7 * monoCost T (fun x => decide (col x ∈ S)) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun S _ =>
            h (fun x => decide (col x ∈ S))
  rw [← Finset.mul_sum, hsum] at hlt
  omega

/-- Universal sparse regime for `H1`: any edge-maximal triangle-free graph on `Fin 23` with a
vertex of degree at most 7 is properly 8-colorable, hence admits a 2-coloring with at most 19
monochromatic edges whenever `edgeCount T ≤ 46`. -/
theorem h1_of_maximal_degree_le_7_edgeCount_le_46 (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (v : Fin 23) (hv : T.degree v ≤ 7) (he : edgeCount T ≤ 46) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact hmax.prop {a, b, c} hclq
  let e : T.neighborFinset v ≃ Fin (T.degree v) := (T.neighborFinset v).equivFin
  have hdom : ∀ x : Fin 23, x ≠ v → ¬ T.Adj v x → ∃ a : T.neighborFinset v, T.Adj a.1 x := by
    intro x hxv hnadj
    obtain ⟨z, hvz, hzx⟩ := maximal_cliqueFree3_common_neighbor T hmax v x (Ne.symm hxv) hnadj
    exact ⟨⟨z, (SimpleGraph.mem_neighborFinset T v z).mpr hvz⟩, hzx⟩
  let col : Fin 23 → Fin 8 := fun x =>
    if h1 : T.Adj v x then 0
    else if h2 : x = v then 1
    else ⟨(e (Classical.choose (hdom x h2 h1))).val + 1, by
      have := (e (Classical.choose (hdom x h2 h1))).isLt; omega⟩
  have hcol : ∀ i j : Fin 23, T.Adj i j → col i ≠ col j := by
    intro i j hij heq
    by_cases hvi : T.Adj v i
    · by_cases hvj : T.Adj v j
      · exact hno_tri i j v hij ⟨hvi.symm, hvj.symm⟩
      · have hci : col i = 0 := by simp [col, hvi]
        have hcj : col j ≠ 0 := by
          simp only [col, hvj, dite_false]
          split_ifs
          · decide
          · exact Fin.ne_of_val_ne (by simp)
        exact hcj (heq.symm.trans hci)
    · by_cases hvj : T.Adj v j
      · have hcj : col j = 0 := by simp [col, hvj]
        have hci : col i ≠ 0 := by
          simp only [col, hvi, dite_false]
          split_ifs
          · decide
          · exact Fin.ne_of_val_ne (by simp)
        exact hci (heq.trans hcj)
      · have hiv : i ≠ v := fun h => by subst h; exact hvj hij
        have hjv : j ≠ v := fun h => by subst h; exact hvi hij.symm
        have hci : col i = ⟨(e (Classical.choose (hdom i hiv hvi))).val + 1, by
            have := (e (Classical.choose (hdom i hiv hvi))).isLt; omega⟩ := by
          simp [col, hvi, hiv]
        have hcj : col j = ⟨(e (Classical.choose (hdom j hjv hvj))).val + 1, by
            have := (e (Classical.choose (hdom j hjv hvj))).isLt; omega⟩ := by
          simp [col, hvj, hjv]
        have hval : (e (Classical.choose (hdom i hiv hvi))).val =
            (e (Classical.choose (hdom j hjv hvj))).val := by
          have := congrArg Fin.val (hci.symm.trans (heq.trans hcj))
          dsimp at this
          omega
        have ha_eq : Classical.choose (hdom i hiv hvi) = Classical.choose (hdom j hjv hvj) :=
          e.injective (Fin.ext hval)
        have hai : T.Adj (Classical.choose (hdom i hiv hvi)).1 i :=
          Classical.choose_spec (hdom i hiv hvi)
        have haj : T.Adj (Classical.choose (hdom i hiv hvi)).1 j := by
          rw [ha_eq]
          exact Classical.choose_spec (hdom j hjv hvj)
        exact hno_tri i j (Classical.choose (hdom i hiv hvi)).1 hij ⟨hai.symm, haj.symm⟩
  obtain ⟨c, hc⟩ := exists_monoCost_le_three_sevenths_of_eight_colorable T col hcol
  exact ⟨c, by omega⟩

/-- Master reduction of `H1` combining all verified elementary regimes:
to prove `H1`, it suffices to handle edge-maximal triangle-free graphs on `Fin 23` with
`3 ≤ δ ≤ 7`, `Δ ≤ 12`, `α ≤ 13`, and `47 ≤ e ≤ 107` (with `50 ≤ e` when `δ ≤ 5` and
`60 ≤ e` when `δ = 3`). -/
theorem h1_of_middle_regime
    (hmid : ∀ T : SimpleGraph (Fin 23),
      Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
      (∃ v, 3 ≤ T.degree v ∧ T.degree v ≤ 7) →
      (∀ u, T.degree u ≤ 12) →
      (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → I.card ≤ 13) →
      47 ≤ edgeCount T → edgeCount T ≤ 107 →
      (∀ v, T.degree v ≤ 5 → 50 ≤ edgeCount T) →
      (∀ v, T.degree v = 3 → 60 ≤ edgeCount T) →
      ∃ c : Fin 23 → Bool, monoCost T c ≤ 19) :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1.H1 := by
  intro T hmax ⟨v, hv⟩
  by_cases hv2 : T.degree v ≤ 2
  · exact h1_of_maximal_degree_le_2 T hmax v hv2
  by_cases hdeg13 : ∃ u, 13 ≤ T.degree u
  · obtain ⟨u, hu⟩ := hdeg13
    exact h1_of_degree_ge_13 T hmax.prop u hu
  by_cases hind14 : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ 14 ≤ I.card
  · obtain ⟨I, hind, hI⟩ := hind14
    exact h1_of_indep_ge_14 T hmax.prop I hind hI
  by_cases he46 : edgeCount T ≤ 46
  · exact h1_of_maximal_degree_le_7_edgeCount_le_46 T hmax v hv he46
  by_cases he108 : 108 ≤ edgeCount T
  · exact h1_of_edgeCount_ge_108 T hmax.prop he108
  by_cases h5_49 : ∃ w, T.degree w ≤ 5 ∧ edgeCount T ≤ 49
  · obtain ⟨w, hw5, he49⟩ := h5_49
    exact h1_of_maximal_degree_le_5_edgeCount_le_49 T hmax w hw5 he49
  by_cases h3_59 : ∃ w, T.degree w = 3 ∧ edgeCount T ≤ 59
  · obtain ⟨w, hw3, he59⟩ := h3_59
    exact h1_of_maximal_degree_3_edgeCount_le_59 T hmax w hw3 he59
  push Not at hdeg13 hind14 h5_49 h3_59
  exact hmid T hmax ⟨v, by omega, hv⟩ (fun u => by have := hdeg13 u; omega)
    (fun I hind => by have := hind14 I hind; omega) (by omega) (by omega)
    (fun w hw5 => by have := h5_49 w hw5; omega)
    (fun w hw3 => by have := h3_59 w hw3; omega)

/-- Degree-aware dense regime: using Cauchy-Schwarz on `Finset.univ.erase v`, if `T` is
triangle-free on `Fin 23` with a vertex `v` of degree `d` satisfying
`22 * (23 * e - 460) < 22 * d^2 + (2 * e - d)^2`, then `T` admits a 2-coloring with at most
19 monochromatic edges. In particular, `d ≤ 6` and `e ≥ 107` (or `d ≤ 3` and `e ≥ 105`) suffice. -/
theorem h1_of_dense_with_low_degree (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (v : Fin 23) (hd : T.degree v ≤ 2 * edgeCount T)
    (hineq : 22 * (23 * edgeCount T - 460) <
      22 * (T.degree v) ^ 2 + (2 * edgeCount T - T.degree v) ^ 2) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hdouble : (∑ u : Fin 23, ∑ w : Fin 23, if T.Adj u w then T.degree w else 0) =
      ∑ w : Fin 23, (T.degree w) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hcard : (∑ u : Fin 23, if T.Adj u w then (1 : ℕ) else 0) = T.degree w := by
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, T.adj_comm]
    have hmul : (∑ u : Fin 23, if T.Adj u w then T.degree w else 0) =
        (∑ u : Fin 23, if T.Adj u w then (1 : ℕ) else 0) * T.degree w := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hmul, hcard, sq]
  have hsum_erase : (∑ w ∈ Finset.univ.erase v, T.degree w) + T.degree v = 2 * edgeCount T := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ v), sum_degree_eq_two_mul_edgeCount]
  have hsq_erase : (∑ w ∈ Finset.univ.erase v, (T.degree w) ^ 2) + (T.degree v) ^ 2 =
      ∑ w : Fin 23, (T.degree w) ^ 2 :=
    Finset.sum_erase_add _ (fun w => (T.degree w) ^ 2) (Finset.mem_univ v)
  have hcs : (2 * edgeCount T - T.degree v) ^ 2 ≤
      22 * ∑ w ∈ Finset.univ.erase v, (T.degree w) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ.erase v) (fun w => T.degree w)
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ w ∈ Finset.univ.erase v, T.degree w = 2 * edgeCount T - T.degree v := by omega
    rwa [heq] at h
  by_contra h
  push Not at h
  have hbound : ∀ u : Fin 23, 20 + (∑ w : Fin 23, if T.Adj u w then T.degree w else 0) ≤
      edgeCount T := by
    intro u
    have hid := neighborhood_cut_identity T htri u
    have hu := h (fun x => decide (T.Adj u x))
    omega
  have hsum_le : 23 * 20 + ∑ w : Fin 23, (T.degree w) ^ 2 ≤ 23 * edgeCount T := by
    rw [← hdouble]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 23))) fun u _ => hbound u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    exact hs
  omega

/-- Asymmetric degree-3 cut bound: for an edge-maximal triangle-free graph `T` on `Fin 23` with
`N(v) = {a₁, a₂, a₃}`, coloring `C₁ ∪ C₂` `true`, `C₃ ∪ {a₁, a₂}` `false`, and `a₃` with its
minority color gives `monoCost T c ≤ e(C₁, C₂) + T.degree a₃ / 2`. In particular, if
`T.degree a₃ ≤ 12` and `e(C₁, C₂) ≤ 13`, then `monoCost T c ≤ 19`. -/
theorem h1_of_maximal_degree_3_asym (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (v a1 a2 a3 : Fin 23)
    (hN : ∀ z : Fin 23, T.Adj v z ↔ z = a1 ∨ z = a2 ∨ z = a3)
    (hdeg3 : T.degree a3 ≤ 12)
    (he12 : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ T.Adj i j ∧ ¬ T.Adj v i ∧ ¬ T.Adj v j ∧
        ((T.Adj a1 i ∧ ¬ T.Adj a1 j ∧ T.Adj a2 j) ∨
         (T.Adj a1 j ∧ ¬ T.Adj a1 i ∧ T.Adj a2 i))
      then (1 : ℕ) else 0) ≤ 13) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact hmax.prop {a, b, c} hclq
  let c0 : Fin 23 → Bool := fun x =>
    if T.Adj v x then false
    else if x = v ∨ T.Adj a1 x ∨ T.Adj a2 x then true
    else false
  let cTrue : Fin 23 → Bool := fun x => if x = a3 then true else c0 x
  let cFalse : Fin 23 → Bool := fun x => if x = a3 then false else c0 x
  -- Every monochromatic edge under `c0` not incident to `a3` is between `C1` and `C2`.
  have hc0_le : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ i ≠ a3 ∧ j ≠ a3 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) ≤ 13 := by
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) he12
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;>
      by_cases hia3 : i = a3 <;> by_cases hja3 : j = a3
    all_goals try (simp [hlt, hij, hia3, hja3]; done)
    by_cases hceq : c0 i = c0 j
    · simp only [hlt, hij, hceq, true_and]
      -- Show `¬ T.Adj v i`, `¬ T.Adj v j`, and one is in `C1`, the other in `C2`.
      have hgoal : ¬ T.Adj v i ∧ ¬ T.Adj v j ∧
          ((T.Adj a1 i ∧ ¬ T.Adj a1 j ∧ T.Adj a2 j) ∨
           (T.Adj a1 j ∧ ¬ T.Adj a1 i ∧ T.Adj a2 i)) := by
        by_cases hci : c0 i = true
        · have hcj : c0 j = true := hceq.symm.trans hci
          have hnvi : ¬ T.Adj v i := by intro h; simp [c0, h] at hci
          have hnvj : ¬ T.Adj v j := by intro h; simp [c0, h] at hcj
          have hi_or : i = v ∨ T.Adj a1 i ∨ T.Adj a2 i := by simpa [c0, hnvi] using hci
          have hj_or : j = v ∨ T.Adj a1 j ∨ T.Adj a2 j := by simpa [c0, hnvj] using hcj
          refine ⟨hnvi, hnvj, ?_⟩
          rcases hi_or with rfl | ha1i | ha2i
          · exact absurd hij hnvj
          · rcases hj_or with rfl | ha1j | ha2j
            · exact absurd hij.symm hnvi
            · exact absurd ⟨ha1i.symm, ha1j.symm⟩ (hno_tri i j a1 hij)
            · exact Or.inl ⟨ha1i, fun ha1j => hno_tri i j a1 hij ⟨ha1i.symm, ha1j.symm⟩, ha2j⟩
          · rcases hj_or with rfl | ha1j | ha2j
            · exact absurd hij.symm hnvi
            · exact Or.inr ⟨ha1j, fun ha1i => hno_tri i j a1 hij ⟨ha1i.symm, ha1j.symm⟩, ha2i⟩
            · exact absurd ⟨ha2i.symm, ha2j.symm⟩ (hno_tri i j a2 hij)
        · -- Both `c0 i = false` and `c0 j = false` is impossible!
          exfalso
          have hci_f : c0 i = false := by cases h : c0 i <;> simp_all
          have hcj_f : c0 j = false := hceq.symm.trans hci_f
          by_cases hvi : T.Adj v i
          · by_cases hvj : T.Adj v j
            · exact hno_tri i j v hij ⟨hvi.symm, hvj.symm⟩
            · have hj_not : ¬(j = v ∨ T.Adj a1 j ∨ T.Adj a2 j) := by simpa [c0, hvj] using hcj_f
              push Not at hj_not
              rw [hN] at hvi
              rcases hvi with rfl | rfl | rfl
              · exact hj_not.2.1 hij
              · exact hj_not.2.2 hij
              · exact hia3 rfl
          · by_cases hvj : T.Adj v j
            · have hi_not : ¬(i = v ∨ T.Adj a1 i ∨ T.Adj a2 i) := by simpa [c0, hvi] using hci_f
              push Not at hi_not
              rw [hN] at hvj
              rcases hvj with rfl | rfl | rfl
              · exact hi_not.2.1 hij.symm
              · exact hi_not.2.2 hij.symm
              · exact hja3 rfl
            · have hi_not : ¬(i = v ∨ T.Adj a1 i ∨ T.Adj a2 i) := by simpa [c0, hvi] using hci_f
              have hj_not : ¬(j = v ∨ T.Adj a1 j ∨ T.Adj a2 j) := by simpa [c0, hvj] using hcj_f
              push Not at hi_not hj_not
              obtain ⟨zi, hvzi, hzii⟩ := maximal_cliqueFree3_common_neighbor T hmax v i (Ne.symm hi_not.1) hvi
              rw [hN] at hvzi
              have ha3i : T.Adj a3 i := by
                rcases hvzi with rfl | rfl | rfl
                · exact absurd hzii hi_not.2.1
                · exact absurd hzii hi_not.2.2
                · exact hzii
              obtain ⟨zj, hvzj, hzjj⟩ := maximal_cliqueFree3_common_neighbor T hmax v j (Ne.symm hj_not.1) hvj
              rw [hN] at hvzj
              have ha3j : T.Adj a3 j := by
                rcases hvzj with rfl | rfl | rfl
                · exact absurd hzjj hj_not.2.1
                · exact absurd hzjj hj_not.2.2
                · exact hzjj
              exact hno_tri i j a3 hij ⟨ha3i.symm, ha3j.symm⟩
      simp [hia3, hja3, hgoal]
    · simp [hlt, hij, hia3, hja3, hceq]
  -- Now choose the better of `cTrue` and `cFalse` for `a3` (just like `h1_of_delete_le_16`).
  have hdeg : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ (i = a3 ∨ j = a3) ∧ T.Adj i j then (1 : ℕ) else 0) = T.degree a3 := by
    have h1 : ∀ i j : Fin 23,
        (if i < j ∧ (i = a3 ∨ j = a3) ∧ T.Adj i j then (1 : ℕ) else 0) =
        (if i = a3 ∧ a3 < j ∧ T.Adj a3 j then (1 : ℕ) else 0) +
        (if j = a3 ∧ i < a3 ∧ T.Adj i a3 then (1 : ℕ) else 0) := by
      intro i j
      by_cases hi : i = a3 <;> by_cases hj : j = a3
      · subst hi hj; simp
      · subst hi; simp [hj]
      · subst hj; simp [hi]
      · simp [hi, hj]
    simp_rw [h1, Finset.sum_add_distrib]
    have s1 : (∑ i : Fin 23, ∑ j : Fin 23, if i = a3 ∧ a3 < j ∧ T.Adj a3 j then (1 : ℕ) else 0) =
        ∑ j : Fin 23, if a3 < j ∧ T.Adj a3 j then (1 : ℕ) else 0 := by
      rw [Finset.sum_eq_single a3]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a3) h
    have s2 : (∑ i : Fin 23, ∑ j : Fin 23, if j = a3 ∧ i < a3 ∧ T.Adj i a3 then (1 : ℕ) else 0) =
        ∑ i : Fin 23, if i < a3 ∧ T.Adj a3 i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single a3]
      · simp [T.adj_comm]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a3) h
    rw [s1, s2, ← Finset.sum_add_distrib]
    have hcard : (∑ j : Fin 23, ((if a3 < j ∧ T.Adj a3 j then (1 : ℕ) else 0) +
        (if j < a3 ∧ T.Adj a3 j then (1 : ℕ) else 0))) =
        ∑ j : Fin 23, if T.Adj a3 j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : T.Adj a3 j
      · have hne : j ≠ a3 := (T.ne_of_adj hadj).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hlt, not_lt_of_gt hlt]
        · simp [hadj, hgt, not_lt_of_gt hgt]
      · simp [hadj]
    rw [hcard]
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  have hsum : monoCost T cTrue + monoCost T cFalse ≤
      2 * (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ i ≠ a3 ∧ j ≠ a3 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
      T.degree a3 := by
    rw [← hdeg]
    simp only [monoCost, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hlt : i < j
    · by_cases hadj : T.Adj i j
      · by_cases hi : i = a3 <;> by_cases hj : j = a3
        · subst hi hj; simp
        · subst hi
          simp only [cTrue, cFalse, hlt, hadj, hj, if_true, if_false, true_and, true_or]
          cases c0 j <;> simp
        · subst hj
          simp only [cTrue, cFalse, hlt, hadj, hi, if_true, if_false, true_and, or_true]
          cases c0 i <;> simp
        · simp only [cTrue, cFalse, hlt, hadj, hi, hj, if_false, true_and, or_self, false_and,
            add_zero]
          by_cases hc : c0 i = c0 j <;> simp [hc, hi, hj]
      · simp [hadj]
    · simp [hlt]
  by_cases h : monoCost T cTrue ≤ 19
  · exact ⟨cTrue, h⟩
  · exact ⟨cFalse, by omega⟩

/-- Biased independent-set cut: for any independent set `I` in `T` and any rational bias `a / b`
(`b > 0`, `a ≤ b`), coloring `I` `true` and each vertex of `V \ I` independently `true` with
probability `a / b` yields a 2-coloring `c` with
`b^2 * monoCost T c ≤ a * b * e(I, V \ I) + (a^2 + (b - a)^2) * e(V \ I)`. -/
theorem exists_monoCost_biased_indep {n : ℕ} (T : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (a b : ℕ) (hb : 0 < b) (hab : a ≤ b) :
    ∃ c : Fin n → Bool,
      b ^ 2 * monoCost T c ≤
        a * b * (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∉ I) ∨ (i ∉ I ∧ j ∈ I)) then (1 : ℕ) else 0) +
        (a ^ 2 + (b - a) ^ 2) * (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ T.Adj i j ∧ i ∉ I ∧ j ∉ I then (1 : ℕ) else 0) := by
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  let cOf : (Fin n → Fin b) → Fin n → Bool :=
    fun f x => if x ∈ I then true else decide ((f x).val < a)
  let e1 := ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∉ I) ∨ (i ∉ I ∧ j ∈ I)) then (1 : ℕ) else 0
  let e2 := ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ T.Adj i j ∧ i ∉ I ∧ j ∉ I then (1 : ℕ) else 0
  have hcount_lt : (∑ k : Fin b, if k.val < a then (1 : ℕ) else 0) = a := by
    have h1 : (∑ k : Fin b, if k.val < a then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun k : Fin b => k.val < a)).card := by simp
    rw [h1]
    have hbij : (Finset.univ.filter (fun k : Fin b => k.val < a)).card = (Finset.range a).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k1 _ k2 _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, lt_of_lt_of_le hm hab⟩, by simp [hm], rfl⟩
    rw [hbij, Finset.card_range]
  have hcount_ge : (∑ k : Fin b, if ¬ k.val < a then (1 : ℕ) else 0) = b - a := by
    have htot : (∑ k : Fin b, ((if k.val < a then (1 : ℕ) else 0) +
        (if ¬ k.val < a then (1 : ℕ) else 0))) = b := by
      have h1 : ∀ k : Fin b, (if k.val < a then (1 : ℕ) else 0) +
          (if ¬ k.val < a then (1 : ℕ) else 0) = 1 := by intro k; split_ifs <;> rfl
      simp_rw [h1]
      simp
    rw [Finset.sum_add_distrib, hcount_lt] at htot
    omega
  -- For any `i : Fin n`, `b * ∑ f, [f i < a] = a * card (Fin n → Fin b)`.
  have hsingle : ∀ i : Fin n,
      b * (∑ f : Fin n → Fin b, if (f i).val < a then (1 : ℕ) else 0) =
      a * Fintype.card (Fin n → Fin b) := by
    intro i
    let e := Equiv.piSplitAt i (fun _ : Fin n => Fin b)
    have h1 : (∑ f : Fin n → Fin b, if (f i).val < a then (1 : ℕ) else 0) =
        ∑ p : Fin b × ({j : Fin n // j ≠ i} → Fin b), if p.1.val < a then (1 : ℕ) else 0 := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : e.symm p i = p.1 := by simp [e, Equiv.piSplitAt]
      rw [this]
    rw [h1, Fintype.sum_prod_type]
    have h2 : (∑ x : Fin b, ∑ _y : {j : Fin n // j ≠ i} → Fin b, if x.val < a then (1 : ℕ) else 0) =
        Fintype.card ({j : Fin n // j ≠ i} → Fin b) * a := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hcount_lt]
    rw [h2]
    have hcard : Fintype.card (Fin n → Fin b) = b * Fintype.card ({j : Fin n // j ≠ i} → Fin b) := by
      have := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_fin] at this
      exact this
    rw [hcard]
    ring
  -- For any `i ≠ j : Fin n`, `b^2 * ∑ f, [decide (f i < a) = decide (f j < a)] = (a^2 + (b - a)^2) * card`.
  have hdouble : ∀ i j : Fin n, i ≠ j →
      b ^ 2 * (∑ f : Fin n → Fin b, if decide ((f i).val < a) = decide ((f j).val < a) then (1 : ℕ) else 0) =
      (a ^ 2 + (b - a) ^ 2) * Fintype.card (Fin n → Fin b) := by
    intro i j hij
    let e1 := Equiv.piSplitAt i (fun _ : Fin n => Fin b)
    let j' : {k : Fin n // k ≠ i} := ⟨j, hij.symm⟩
    let e2 := Equiv.piSplitAt j' (fun _ : {k : Fin n // k ≠ i} => Fin b)
    let e := e1.trans (Equiv.prodCongr (Equiv.refl (Fin b)) e2)
    have h1 : (∑ f : Fin n → Fin b,
        if decide ((f i).val < a) = decide ((f j).val < a) then (1 : ℕ) else 0) =
        ∑ p : Fin b × (Fin b × ({k : {k : Fin n // k ≠ i} // k ≠ j'} → Fin b)),
          if decide (p.1.val < a) = decide (p.2.1.val < a) then (1 : ℕ) else 0 := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hi_eq : e.symm p i = p.1 := by simp [e, e1, Equiv.piSplitAt]
      have hj_eq : e.symm p j = p.2.1 := by
        have hne : j ≠ i := hij.symm
        simp [e, e1, e2, j', Equiv.piSplitAt, hne]
      rw [hi_eq, hj_eq]
    rw [h1, Fintype.sum_prod_type]
    have h2 : (∑ x : Fin b, ∑ q : Fin b × ({k : {k : Fin n // k ≠ i} // k ≠ j'} → Fin b),
        if decide (x.val < a) = decide (q.1.val < a) then (1 : ℕ) else 0) =
        Fintype.card ({k : {k : Fin n // k ≠ i} // k ≠ j'} → Fin b) *
          ∑ x : Fin b, ∑ y : Fin b,
            if decide (x.val < a) = decide (y.val < a) then (1 : ℕ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [Finset.sum_const, Finset.card_univ]
    rw [h2]
    have hpair_sum : (∑ x : Fin b, ∑ y : Fin b,
        if decide (x.val < a) = decide (y.val < a) then (1 : ℕ) else 0) = a ^ 2 + (b - a) ^ 2 := by
      have hsplit : ∀ x y : Fin b,
          (if decide (x.val < a) = decide (y.val < a) then (1 : ℕ) else 0) =
          (if x.val < a ∧ y.val < a then (1 : ℕ) else 0) +
          (if ¬ x.val < a ∧ ¬ y.val < a then (1 : ℕ) else 0) := by
        intro x y; by_cases hx : x.val < a <;> by_cases hy : y.val < a <;> simp [hx, hy]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · have : ∀ x : Fin b, (∑ y : Fin b, if x.val < a ∧ y.val < a then (1 : ℕ) else 0) =
            (if x.val < a then (1 : ℕ) else 0) * a := by
          intro x; by_cases hx : x.val < a
          · simp only [hx, true_and, if_true, one_mul, hcount_lt]
          · simp [hx]
        simp_rw [this, ← Finset.sum_mul, hcount_lt, sq]
      · have : ∀ x : Fin b, (∑ y : Fin b, if ¬ x.val < a ∧ ¬ y.val < a then (1 : ℕ) else 0) =
            (if ¬ x.val < a then (1 : ℕ) else 0) * (b - a) := by
          intro x; by_cases hx : x.val < a
          · simp [hx]
          · simp only [hx, not_false_eq_true, true_and, if_true, one_mul, hcount_ge]
        simp_rw [this, ← Finset.sum_mul, hcount_ge, sq]
    rw [hpair_sum]
    have hcard : Fintype.card (Fin n → Fin b) =
        b ^ 2 * Fintype.card ({k : {k : Fin n // k ≠ i} // k ≠ j'} → Fin b) := by
      have := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
      rw [this, sq]
      ring
    rw [hcard]
    ring
  have hsum : ∑ f : Fin n → Fin b, b ^ 2 * monoCost T (cOf f) =
      Fintype.card (Fin n → Fin b) * (a * b * e1 + (a ^ 2 + (b - a) ^ 2) * e2) := by
    simp only [monoCost, e1, e2, Finset.mul_sum, mul_add]
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j ∧ T.Adj i j
    · by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · exact absurd hij.2 (hind i hi j hj)
      · simp only [hij, hi, hj, true_and, not_true_eq_false, not_false_eq_true, and_self,
          or_false, if_true, mul_one]
        have hterm : ∀ f : Fin n → Fin b,
            (if cOf f i = cOf f j then (1 : ℕ) else 0) = if (f j).val < a then (1 : ℕ) else 0 := by
          intro f; simp [cOf, hi, hj]
        simp_rw [hterm, ← Finset.mul_sum]
        have hs := hsingle j
        calc b ^ 2 * ∑ f : Fin n → Fin b, (if (f j).val < a then (1 : ℕ) else 0)
            = b * (b * ∑ f : Fin n → Fin b, (if (f j).val < a then (1 : ℕ) else 0)) := by ring
          _ = b * (a * Fintype.card (Fin n → Fin b)) := by rw [hs]
          _ = Fintype.card (Fin n → Fin b) * (a * b) + 0 := by ring
      · simp only [hij, hi, hj, true_and, not_true_eq_false, not_false_eq_true, and_self,
          or_true, if_true, mul_one]
        have hterm : ∀ f : Fin n → Fin b,
            (if cOf f i = cOf f j then (1 : ℕ) else 0) = if (f i).val < a then (1 : ℕ) else 0 := by
          intro f; simp [cOf, hi, hj, eq_comm]
        simp_rw [hterm, ← Finset.mul_sum]
        have hs := hsingle i
        calc b ^ 2 * ∑ f : Fin n → Fin b, (if (f i).val < a then (1 : ℕ) else 0)
            = b * (b * ∑ f : Fin n → Fin b, (if (f i).val < a then (1 : ℕ) else 0)) := by ring
          _ = b * (a * Fintype.card (Fin n → Fin b)) := by rw [hs]
          _ = Fintype.card (Fin n → Fin b) * (a * b) + 0 := by ring
      · simp only [hij, hi, hj, true_and, not_false_eq_true, and_self, false_and, or_self,
          if_true, if_false, mul_one, mul_zero, zero_add]
        have hterm : ∀ f : Fin n → Fin b,
            (if cOf f i = cOf f j then (1 : ℕ) else 0) =
            if decide ((f i).val < a) = decide ((f j).val < a) then (1 : ℕ) else 0 := by
          intro f; simp [cOf, hi, hj]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hdouble i j (ne_of_lt hij.1)]
        ring
    · have hnot1 : ∀ f : Fin n → Fin b, ¬(i < j ∧ T.Adj i j ∧ cOf f i = cOf f j) :=
        fun _ h => hij ⟨h.1, h.2.1⟩
      have hnot2 : ¬(i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∉ I) ∨ (i ∉ I ∧ j ∈ I))) :=
        fun h => hij ⟨h.1, h.2.1⟩
      have hnot3 : ¬(i < j ∧ T.Adj i j ∧ i ∉ I ∧ j ∉ I) :=
        fun h => hij ⟨h.1, h.2.1⟩
      simp [hnot1, hnot2, hnot3]
  by_contra h
  push Not at h
  have hlt : Fintype.card (Fin n → Fin b) * (a * b * e1 + (a ^ 2 + (b - a) ^ 2) * e2) <
      ∑ f : Fin n → Fin b, b ^ 2 * monoCost T (cOf f) := by
    calc Fintype.card (Fin n → Fin b) * (a * b * e1 + (a ^ 2 + (b - a) ^ 2) * e2)
        = ∑ _f : Fin n → Fin b, (a * b * e1 + (a ^ 2 + (b - a) ^ 2) * e2) := by simp
      _ < ∑ f : Fin n → Fin b, b ^ 2 * monoCost T (cOf f) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => h (cOf f)
  omega

/-- Local max-cut (1-flip optimality): every graph `T` on `Fin n` admits a 2-coloring `c`
minimizing `monoCost T`, and at any such minimizer every vertex `u` has at most `T.degree u / 2`
monochromatic neighbors. -/
theorem exists_local_maxcut {n : ℕ} (T : SimpleGraph (Fin n)) :
    ∃ c : Fin n → Bool,
      ∀ u : Fin n, 2 * (∑ j : Fin n, if T.Adj u j ∧ c u = c j then (1 : ℕ) else 0) ≤ T.degree u := by
  obtain ⟨c, _, hcmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n → Bool))
    (fun c => monoCost T c) Finset.univ_nonempty
  refine ⟨c, fun u => ?_⟩
  let c' : Fin n → Bool := fun x => if x = u then !c x else c x
  have hle : monoCost T c ≤ monoCost T c' := hcmin c' (Finset.mem_univ c')
  -- Split `monoCost T c` and `monoCost T c'` into edges incident to `u` vs not incident to `u`.
  have hinc : ∀ f : Fin n → Bool,
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ (i = u ∨ j = u) ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
      ∑ j : Fin n, if T.Adj u j ∧ f u = f j then (1 : ℕ) else 0 := by
    intro f
    have h1 : ∀ i j : Fin n,
        (if i < j ∧ (i = u ∨ j = u) ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
        (if i = u ∧ u < j ∧ T.Adj u j ∧ f u = f j then (1 : ℕ) else 0) +
        (if j = u ∧ i < u ∧ T.Adj i u ∧ f i = f u then (1 : ℕ) else 0) := by
      intro i j
      by_cases hi : i = u <;> by_cases hj : j = u
      · subst hi hj; simp
      · subst hi; simp [hj]
      · subst hj; simp [hi]
      · simp [hi, hj]
    simp_rw [h1, Finset.sum_add_distrib]
    have s1 : (∑ i : Fin n, ∑ j : Fin n,
        if i = u ∧ u < j ∧ T.Adj u j ∧ f u = f j then (1 : ℕ) else 0) =
        ∑ j : Fin n, if u < j ∧ T.Adj u j ∧ f u = f j then (1 : ℕ) else 0 := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ u) h
    have s2 : (∑ i : Fin n, ∑ j : Fin n,
        if j = u ∧ i < u ∧ T.Adj i u ∧ f i = f u then (1 : ℕ) else 0) =
        ∑ i : Fin n, if i < u ∧ T.Adj u i ∧ f u = f i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single u]
      · simp [T.adj_comm, eq_comm]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [s1, s2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : T.Adj u j
    · have hne : j ≠ u := (T.ne_of_adj hadj).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hadj, hlt, not_lt_of_gt hlt]
      · simp [hadj, hgt, not_lt_of_gt hgt]
    · simp [hadj]
  have hsplit : ∀ f : Fin n → Bool,
      monoCost T f =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i ≠ u ∧ j ≠ u ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
      (∑ j : Fin n, if T.Adj u j ∧ f u = f j then (1 : ℕ) else 0) := by
    intro f
    rw [← hinc f]
    simp only [monoCost, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i = u <;> by_cases hj : j = u
    · subst hi hj; simp
    · subst hi; simp [hj]
    · subst hj; simp [hi]
    · simp [hi, hj]
  have hsame_noninc : (∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ i ≠ u ∧ j ≠ u ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i ≠ u ∧ j ≠ u ∧ T.Adj i j ∧ c' i = c' j then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i = u <;> by_cases hj : j = u
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [c', hi, hj]
  have hcomp : (∑ j : Fin n, if T.Adj u j ∧ c u = c j then (1 : ℕ) else 0) +
      (∑ j : Fin n, if T.Adj u j ∧ c' u = c' j then (1 : ℕ) else 0) = T.degree u := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin n,
        (if T.Adj u j ∧ c u = c j then (1 : ℕ) else 0) +
        (if T.Adj u j ∧ c' u = c' j then (1 : ℕ) else 0) =
        if T.Adj u j then (1 : ℕ) else 0 := by
      intro j
      by_cases hadj : T.Adj u j
      · have hne : j ≠ u := (T.ne_of_adj hadj).symm
        simp only [c', hadj, true_and, if_true, hne, if_false]
        cases c u <;> cases c j <;> decide
      · simp [hadj]
    simp_rw [h1]
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  rw [hsplit c, hsplit c', ← hsame_noninc] at hle
  omega

/-- Odd-degree surplus bound: every graph `T` on `Fin n` admits a 2-coloring `c` with
`4 * monoCost T c + #{u | Odd (T.degree u)} ≤ 2 * edgeCount T`. -/
theorem exists_monoCost_odd_surplus {n : ℕ} (T : SimpleGraph (Fin n)) :
    ∃ c : Fin n → Bool,
      4 * monoCost T c + (Finset.univ.filter (fun u : Fin n => Odd (T.degree u))).card ≤
      2 * edgeCount T := by
  obtain ⟨c, hc⟩ := exists_local_maxcut T
  refine ⟨c, ?_⟩
  have hsum_mono : (∑ u : Fin n, ∑ j : Fin n, if T.Adj u j ∧ c u = c j then (1 : ℕ) else 0) =
      2 * monoCost T c := by
    rw [two_mul]
    have hsplit : ∀ i j : Fin n,
        (if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        (if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (if j < i ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
      intro i j
      by_cases hadj : T.Adj i j
      · have hne : i ≠ j := T.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hlt, not_lt_of_gt hlt]
        · simp [hadj, hgt, not_lt_of_gt hgt]
      · simp [hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [T.adj_comm, eq_comm]
  have hpt : ∀ u : Fin n,
      2 * (∑ j : Fin n, if T.Adj u j ∧ c u = c j then (1 : ℕ) else 0) +
        (if Odd (T.degree u) then (1 : ℕ) else 0) ≤ T.degree u := by
    intro u
    have hu := hc u
    by_cases hodd : Odd (T.degree u)
    · simp only [hodd, if_true]
      obtain ⟨k, hk⟩ := hodd
      omega
    · simp only [hodd, if_false]
      omega
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun u _ => hpt u
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mono, sum_degree_eq_two_mul_edgeCount] at htot
  have hcard : (∑ u : Fin n, if Odd (T.degree u) then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun u : Fin n => Odd (T.degree u))).card := by simp
  rw [hcard] at htot
  omega

/-- Independent-set greedy extension: for any independent set `I` in `T` and any base 2-coloring
`c0`, recoloring each vertex `u ∈ I` independently to its minority color among its neighbors in
`V \ I` yields a 2-coloring `c` with
`monoCost T c ≤ monoCost(T - I, c0) + ∑ u ∈ I, T.degree u / 2`. -/
theorem exists_monoCost_indep_greedy {n : ℕ} (T : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) (c0 : Fin n → Bool) :
    ∃ c : Fin n → Bool,
      monoCost T c ≤
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
        ∑ u ∈ I, T.degree u / 2 := by
  let degT : Fin n → ℕ := fun u => ∑ j : Fin n, if T.Adj u j ∧ c0 j = true then (1 : ℕ) else 0
  let degF : Fin n → ℕ := fun u => ∑ j : Fin n, if T.Adj u j ∧ c0 j = false then (1 : ℕ) else 0
  have hdeg_split : ∀ u : Fin n, degT u + degF u = T.degree u := by
    intro u
    simp only [degT, degF, ← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin n,
        (if T.Adj u j ∧ c0 j = true then (1 : ℕ) else 0) +
        (if T.Adj u j ∧ c0 j = false then (1 : ℕ) else 0) =
        if T.Adj u j then (1 : ℕ) else 0 := by
      intro j
      by_cases hadj : T.Adj u j
      · cases c0 j <;> simp [hadj]
      · simp [hadj]
    simp_rw [h1]
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  let c : Fin n → Bool := fun x =>
    if x ∈ I then decide (degT x ≤ degF x) else c0 x
  refine ⟨c, ?_⟩
  -- Split `monoCost T c` into edges in `V \ I` and edges between `I` and `V \ I`.
  have hsplit : monoCost T c =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
      (∑ u ∈ I, ∑ j : Fin n, if T.Adj u j ∧ c u = c0 j then (1 : ℕ) else 0) := by
    have hcross : (∑ u ∈ I, ∑ j : Fin n, if T.Adj u j ∧ c u = c0 j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∉ I) ∨ (i ∉ I ∧ j ∈ I)) ∧ c i = c j
          then (1 : ℕ) else 0 := by
      have h1 : (∑ u ∈ I, ∑ j : Fin n, if T.Adj u j ∧ c u = c0 j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : T.Adj i j
          · have hj : j ∉ I := fun hjI => hind i hi j hjI hij
            simp [hi, hij, c, hj]
          · simp [hij]
        · intro i _ hi; simp [hi]
      rw [h1]
      have h2 : ∀ i j : Fin n,
          (if i ∈ I ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
          (if i < j ∧ i ∈ I ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
          (if j < i ∧ i ∈ I ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
        intro i j
        by_cases h : i ∈ I ∧ T.Adj i j ∧ c i = c j
        · have hne : i ≠ j := T.ne_of_adj h.2.1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [h, hlt, not_lt_of_gt hlt]
          · simp [h, hgt, not_lt_of_gt hgt]
        · simp only [h, if_false, and_false, add_zero]
      simp_rw [h2, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ i ∈ I ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ j ∈ I ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [T.adj_comm, eq_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;> by_cases hceq : c i = c j
      · by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · exact absurd hij (hind i hi j hj)
        · simp [hlt, hij, hceq, hi, hj]
        · simp [hlt, hij, hceq, hi, hj]
        · simp [hlt, hij, hceq, hi, hj]
      all_goals simp [hlt, hij, hceq]
    rw [hcross]
    simp only [monoCost, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j
    · by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · exact absurd hij (hind i hi j hj)
      · simp [hlt, hij, hi, hj]
      · simp [hlt, hij, hi, hj]
      · simp [hlt, hij, hi, hj, c]
    all_goals simp [hlt, hij]
  rw [hsplit]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun u hu => ?_) _
  have hdu := hdeg_split u
  by_cases hle : degT u ≤ degF u
  · have hcu : c u = true := by simp [c, hu, hle]
    have heq : (∑ j : Fin n, if T.Adj u j ∧ c u = c0 j then (1 : ℕ) else 0) = degT u := by
      simp only [degT, hcu]
      refine Finset.sum_congr rfl fun j _ => by cases c0 j <;> simp
    rw [heq]
    omega
  · have hcu : c u = false := by simp [c, hu, hle]
    have heq : (∑ j : Fin n, if T.Adj u j ∧ c u = c0 j then (1 : ℕ) else 0) = degF u := by
      simp only [degF, hcu]
      refine Finset.sum_congr rfl fun j _ => by cases c0 j <;> simp
    rw [heq]
    omega

/-- Degree-12 bipartite complement regime: if `T` is triangle-free on `Fin 23`, `u` has degree 12,
and `S = V \ (N(u) ∪ {u})` (10 vertices) is bipartite with parts `W1, W2` and at least 22 edges,
then `T` admits a 2-coloring with at most 18 (hence at most 19) monochromatic edges. -/
theorem h1_of_degree_12_bipartite_ge_22 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (u : Fin 23) (hu : T.degree u = 12)
    (W1 W2 : Finset (Fin 23))
    (hdisj : Disjoint W1 W2)
    (hpart : W1 ∪ W2 = Finset.univ.filter (fun x => x ≠ u ∧ ¬ T.Adj u x))
    (hW1_ind : ∀ a ∈ W1, ∀ b ∈ W1, ¬ T.Adj a b)
    (hW2_ind : ∀ a ∈ W2, ∀ b ∈ W2, ¬ T.Adj a b)
    (he22 : 22 ≤ ∑ y ∈ W1, ∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let S : Finset (Fin 23) := Finset.univ.filter (fun x => x ≠ u ∧ ¬ T.Adj u x)
  have hS_card : S.card = 10 := by
    have hdisj1 : Disjoint S (T.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro x hx hnx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [SimpleGraph.mem_neighborFinset] at hnx
      exact hx.2 hnx
    have hunion : S ∪ T.neighborFinset u ∪ {u} = Finset.univ := by
      ext x
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, Finset.mem_singleton, iff_true]
      by_cases hxu : x = u
      · exact Or.inr hxu
      · by_cases hadj : T.Adj u x
        · exact Or.inl (Or.inr hadj)
        · exact Or.inl (Or.inl ⟨hxu, hadj⟩)
    have hnotmem : u ∉ S ∪ T.neighborFinset u := by
      simp [S, SimpleGraph.mem_neighborFinset]
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
      Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, ← SimpleGraph.degree] at h1
    omega
  have hW_card : W1.card + W2.card = 10 := by
    have h := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj] at h
    change W1.card + W2.card = S.card at h
    omega
  have hprod_le : W1.card * W2.card ≤ 25 := by
    have : W1.card ≤ 10 := by omega
    interval_cases h1 : W1.card <;> omega
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {a, b, c} hclq
  -- For every `x ∈ N(u)`, `min (deg_{W1} x) (deg_{W2} x) ≤ 1` because every pair in
  -- `N_{W1}(x) × N_{W2}(x)` is a non-edge of `(W1, W2)`, and there are at most `25 - 22 = 3` non-edges.
  let d1 : Fin 23 → ℕ := fun x => ∑ y ∈ W1, if T.Adj x y then (1 : ℕ) else 0
  let d2 : Fin 23 → ℕ := fun x => ∑ z ∈ W2, if T.Adj x z then (1 : ℕ) else 0
  have hmin_le1 : ∀ x : Fin 23, min (d1 x) (d2 x) ≤ 1 := by
    intro x
    have hnonedge : d1 x * d2 x + (∑ y ∈ W1, ∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0) ≤
        W1.card * W2.card := by
      have hmul : d1 x * d2 x =
          ∑ y ∈ W1, ∑ z ∈ W2, if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0 := by
        simp only [d1, d2]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h1 : T.Adj x y <;> by_cases h2 : T.Adj x z <;> simp [h1, h2]
      rw [hmul, ← Finset.sum_add_distrib]
      calc (∑ y ∈ W1, ((∑ z ∈ W2, if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0) +
              (∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0)))
          ≤ ∑ _y ∈ W1, W2.card := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← Finset.sum_add_distrib]
            calc (∑ z ∈ W2, ((if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0) +
                    (if T.Adj y z then (1 : ℕ) else 0)))
                ≤ ∑ _z ∈ W2, (1 : ℕ) := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  by_cases hyz : T.Adj y z
                  · have hnot : ¬(T.Adj x y ∧ T.Adj x z) :=
                      fun ⟨hxy, hxz⟩ => hno_tri y z x hyz ⟨hxy.symm, hxz.symm⟩
                    simp [hyz, hnot]
                  · split_ifs <;> omega
              _ = W2.card := by simp
        _ = W1.card * W2.card := by simp
    by_contra h
    have h1 : 2 ≤ d1 x := by omega
    have h2 : 2 ≤ d2 x := by omega
    have : 4 ≤ d1 x * d2 x := by nlinarith
    omega
  -- Color `W1` `true`, `W2` `false`, each `x ∈ N(u)` to the side with fewer neighbors (`≤ 1`),
  -- and `u` to its minority color in `N(u)` (`≤ 6`).
  let c0 : Fin 23 → Bool := fun x =>
    if x ∈ W1 then true
    else if x ∈ W2 then false
    else decide (d1 x ≤ d2 x)
  have hc0_le12 : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ i ≠ u ∧ j ≠ u ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) ≤ 12 := by
    -- Every such edge has one endpoint in `N(u)` and the other in `W1 ∪ W2`.
    have hcross : (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ i ≠ u ∧ j ≠ u ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) =
        ∑ x ∈ T.neighborFinset u, ∑ y ∈ W1 ∪ W2,
          if T.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0 := by
      have h1 : (∑ x ∈ T.neighborFinset u, ∑ y ∈ W1 ∪ W2,
          if T.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if T.Adj u i ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (T.neighborFinset u))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [SimpleGraph.mem_neighborFinset] at hi
          rw [← Finset.sum_subset (Finset.subset_univ (W1 ∪ W2))]
          · refine Finset.sum_congr rfl fun j hj => by simp [hi, hj]
          · intro j _ hj; simp [hj]
        · intro i _ hi
          rw [SimpleGraph.mem_neighborFinset] at hi
          simp [hi]
      rw [h1]
      have h2 : ∀ i j : Fin 23,
          (if T.Adj u i ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) =
          (if i < j ∧ T.Adj u i ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
          (if j < i ∧ T.Adj u i ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) := by
        intro i j
        by_cases h : T.Adj u i ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c0 i = c0 j
        · have hne : i ≠ j := T.ne_of_adj h.2.2.1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [h, hlt, not_lt_of_gt hlt]
          · simp [h, hgt, not_lt_of_gt hgt]
        · simp only [h, if_false, and_false, add_zero]
      simp_rw [h2, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin 23, ∑ j : Fin 23,
          if j < i ∧ T.Adj u i ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if i < j ∧ T.Adj u j ∧ i ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [T.adj_comm, eq_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;> by_cases hceq : c0 i = c0 j
      all_goals try (simp [hlt, hij, hceq]; done)
      by_cases hiu : i = u
      · subst hiu
        have h2' : i ∉ W1 ∪ W2 := by rw [hpart]; simp
        simp [hlt, hij, hceq, h2']
      by_cases hju : j = u
      · subst hju
        have h2' : j ∉ W1 ∪ W2 := by rw [hpart]; simp
        simp [hlt, hij, hceq, h2']
      by_cases hui : T.Adj u i <;> by_cases huj : T.Adj u j
      · exact absurd ⟨hui.symm, huj.symm⟩ (hno_tri i j u hij)
      · have hjS : j ∈ W1 ∪ W2 := by rw [hpart]; simp [hju, huj]
        have hiS : i ∉ W1 ∪ W2 := by rw [hpart]; simp [hui]
        simp [hlt, hij, hceq, hiu, hju, hui, huj, hjS, hiS]
      · have hiS : i ∈ W1 ∪ W2 := by rw [hpart]; simp [hiu, hui]
        have hjS : j ∉ W1 ∪ W2 := by rw [hpart]; simp [huj]
        simp [hlt, hij, hceq, hiu, hju, hui, huj, hiS, hjS]
      · have hiS : i ∈ W1 ∪ W2 := by rw [hpart]; simp [hiu, hui]
        have hjS : j ∈ W1 ∪ W2 := by rw [hpart]; simp [hju, huj]
        rw [Finset.mem_union] at hiS hjS
        rcases hiS with hi1 | hi2 <;> rcases hjS with hj1 | hj2
        · exact absurd hij (hW1_ind i hi1 j hj1)
        · have hci : c0 i = true := by simp [c0, hi1]
          have hcj : c0 j = false := by
            have : j ∉ W1 := Finset.disjoint_right.mp hdisj hj2
            simp [c0, this, hj2]
          exact absurd (hci.symm.trans (hceq.trans hcj)) (by decide)
        · have hci : c0 i = false := by
            have : i ∉ W1 := Finset.disjoint_right.mp hdisj hi2
            simp [c0, this, hi2]
          have hcj : c0 j = true := by simp [c0, hj1]
          exact absurd (hci.symm.trans (hceq.trans hcj)) (by decide)
        · exact absurd hij (hW2_ind i hi2 j hj2)
    rw [hcross]
    calc (∑ x ∈ T.neighborFinset u, ∑ y ∈ W1 ∪ W2,
            if T.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0)
        ≤ ∑ _x ∈ T.neighborFinset u, (1 : ℕ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [SimpleGraph.mem_neighborFinset] at hx
          have hx1 : x ∉ W1 := by
            intro h; have : x ∈ W1 ∪ W2 := Finset.mem_union_left _ h
            rw [hpart] at this; simp [hx] at this
          have hx2 : x ∉ W2 := by
            intro h; have : x ∈ W1 ∪ W2 := Finset.mem_union_right _ h
            rw [hpart] at this; simp [hx] at this
          rw [Finset.sum_union hdisj]
          have hm := hmin_le1 x
          by_cases hle : d1 x ≤ d2 x
          · have hcx : c0 x = true := by simp [c0, hx1, hx2, hle]
            have s1 : (∑ y ∈ W1, if T.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = d1 x := by
              refine Finset.sum_congr rfl fun y hy => by rw [hcx]; simp [c0, hy]
            have s2 : (∑ y ∈ W2, if T.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun y hy => ?_
              have hy1 : y ∉ W1 := Finset.disjoint_right.mp hdisj hy
              rw [hcx]; simp [c0, hy1, hy]
            rw [s1, s2]; omega
          · have hcx : c0 x = false := by simp [c0, hx1, hx2, hle]
            have s1 : (∑ y ∈ W1, if T.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun y hy => by rw [hcx]; simp [c0, hy]
            have s2 : (∑ y ∈ W2, if T.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = d2 x := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hy1 : y ∉ W1 := Finset.disjoint_right.mp hdisj hy
              rw [hcx]; simp [c0, hy1, hy]
            rw [s1, s2]; omega
      _ = T.degree u := by simp
      _ = 12 := hu
  -- Now apply `exists_monoCost_indep_greedy` to the singleton independent set `{u}`!
  obtain ⟨c, hc⟩ := exists_monoCost_indep_greedy T {u}
    (fun x hx y hy => by simp only [Finset.mem_singleton] at hx hy; subst hx hy; exact T.loopless.irrefl _) c0
  refine ⟨c, ?_⟩
  have hc' : monoCost T c ≤
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ i ≠ u ∧ j ≠ u ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) + 6 := by
    simpa [Finset.mem_singleton, hu] using hc
  omega

/-- Erdős (1962) on 10 vertices: every triangle-free graph on a 10-vertex subset `S` with at least
22 edges is bipartite. -/
lemma bipartite_of_triangle_free_10_ge_22 {n : ℕ} (T : SimpleGraph (Fin n)) (htri : T.CliqueFree 3)
    (S : Finset (Fin n)) (hS_card : S.card = 10)
    (he22 : 22 ≤ ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) :
    ∃ W1 W2 : Finset (Fin n),
      Disjoint W1 W2 ∧ W1 ∪ W2 = S ∧
      (∀ a ∈ W1, ∀ b ∈ W1, ¬ T.Adj a b) ∧
      (∀ a ∈ W2, ∀ b ∈ W2, ¬ T.Adj a b) ∧
      22 ≤ ∑ y ∈ W1, ∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0 := by
  have hno_tri : ∀ a b c : Fin n, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin n)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {a, b, c} hclq
  -- Take a maximum-size independent set `W1 ⊆ S`.
  let Inds : Finset (Finset (Fin n)) :=
    S.powerset.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b)
  have hInds_ne : Inds.Nonempty := ⟨∅, by simp [Inds]⟩
  obtain ⟨W1, hW1_mem, hW1_max⟩ := Finset.exists_max_image Inds Finset.card hInds_ne
  simp only [Inds, Finset.mem_filter, Finset.mem_powerset] at hW1_mem
  obtain ⟨hW1_sub, hW1_ind⟩ := hW1_mem
  -- Since `2 * e(S) ≥ 44` and `S.card = 10`, some vertex `x0 ∈ S` has `dS x0 ≥ 5`, so `W1.card ≥ 5`.
  have hW1_ge5 : 5 ≤ W1.card := by
    let dS : Fin n → ℕ := fun i => ∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0
    have hhs : ∑ i ∈ S, dS i = 2 * ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0 :=
      handshake_finset T S
    have hx0 : ∃ x0 ∈ S, 5 ≤ dS x0 := by
      by_contra h; push Not at h
      have hle : ∑ i ∈ S, dS i ≤ ∑ _i ∈ S, (4 : ℕ) :=
        Finset.sum_le_sum fun i hi => by have := h i hi; omega
      simp only [Finset.sum_const, smul_eq_mul, hS_card] at hle
      omega
    obtain ⟨x0, _, hx0_deg⟩ := hx0
    let N0 : Finset (Fin n) := S.filter (fun y => T.Adj x0 y)
    have hN0_mem : N0 ∈ Inds := by
      simp only [Inds, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, fun a ha b hb hab => ?_⟩
      simp only [N0, Finset.mem_filter] at ha hb
      exact hno_tri a b x0 hab ⟨ha.2.symm, hb.2.symm⟩
    have hN0_card : N0.card = dS x0 := by simp [N0, dS]
    have := hW1_max N0 hN0_mem
    omega
  let W2 : Finset (Fin n) := S \ W1
  have hdisj : Disjoint W1 W2 := Finset.disjoint_sdiff
  have hunion : W1 ∪ W2 = S := Finset.union_sdiff_of_subset hW1_sub
  have hW12_card : W1.card + W2.card = 10 := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hS_card] at h
    exact h
  -- By maximality of `W1`, every `y ∈ W2` has at least one neighbor in `W1`.
  let d1 : Fin n → ℕ := fun y => ∑ z ∈ W1, if T.Adj y z then (1 : ℕ) else 0
  have hd1_pos : ∀ y ∈ W2, 1 ≤ d1 y := by
    intro y hy
    by_contra h0
    have hzero : ∀ z ∈ W1, ¬ T.Adj y z := by
      intro z hz hadj
      have hge : 1 ≤ d1 y := by
        calc 1 = if T.Adj y z then (1 : ℕ) else 0 := by simp [hadj]
          _ ≤ ∑ w ∈ W1, if T.Adj y w then (1 : ℕ) else 0 :=
              Finset.single_le_sum (f := fun w => if T.Adj y w then (1 : ℕ) else 0)
                (fun _ _ => Nat.zero_le _) hz
      omega
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hy_not : y ∉ W1 := (Finset.mem_sdiff.mp hy).2
    have hins_mem : insert y W1 ∈ Inds := by
      simp only [Inds, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hyS hW1_sub, fun a ha b hb hab => ?_⟩
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact T.loopless.irrefl _ hab
      · exact hzero b hb hab
      · exact hzero a ha hab.symm
      · exact hW1_ind a ha b hb hab
    have hcard := hW1_max (insert y W1) hins_mem
    rw [Finset.card_insert_of_notMem hy_not] at hcard
    omega
  -- Edge split: `e(S) = e(W2, W1) + e(W2)`.
  have heS_eq : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
      (∑ y ∈ W2, d1 y) + (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
    have hsplit : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
        (∑ i ∈ W1, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W1, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W2, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
      omega
    have hW1_zero : (∑ i ∈ W1, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]; intro h; exact hW1_ind i hi j hj h.2
    have hcross : (∑ i ∈ W1, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i ∈ W2, ∑ j ∈ W1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = ∑ y ∈ W2, d1 y := by
      rw [Finset.sum_comm (s := W1) (t := W2), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [d1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hadj : T.Adj y z
      · have hne : y ≠ z := T.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hadj.symm, hlt, not_lt_of_gt hlt]
        · simp [hadj, hadj.symm, hgt, not_lt_of_gt hgt]
      · have hadj' : ¬ T.Adj z y := fun h => hadj h.symm
        simp [hadj, hadj']
    omega
  have hd1_le : ∀ y : Fin n, d1 y ≤ W1.card := by
    intro y
    calc d1 y ≤ ∑ _z ∈ W1, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = W1.card := by simp
  have hpair_le : ∀ a b : Fin n, T.Adj a b → d1 a + d1 b ≤ W1.card := by
    intro a b hab
    simp only [d1, ← Finset.sum_add_distrib]
    calc (∑ z ∈ W1, ((if T.Adj a z then (1 : ℕ) else 0) + (if T.Adj b z then (1 : ℕ) else 0)))
        ≤ ∑ _z ∈ W1, (1 : ℕ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases haz : T.Adj a z <;> by_cases hbz : T.Adj b z
          · exact absurd ⟨haz, hbz⟩ (hno_tri a b z hab)
          all_goals simp [haz, hbz]
      _ = W1.card := by simp
  -- Show `W2` is independent!
  have hW2_ind : ∀ a ∈ W2, ∀ b ∈ W2, ¬ T.Adj a b := by
    intro a0 ha0 b0 hb0 hab0
    by_cases h2disj : ∃ a ∈ W2, ∃ b ∈ W2, ∃ c ∈ W2, ∃ d ∈ W2,
        T.Adj a b ∧ T.Adj c d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b
    · -- Two vertex-disjoint edges `{a, b}` and `{c, d}` in `W2`:
      -- `e(W2, W1) ≤ (W2.card - 2) * W1.card` and `4 * e(W2) ≤ W2.card ^ 2`, giving `e(S) ≤ 21 < 22`.
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hca, hcb, hda, hdb⟩ := h2disj
      have hab_ne : a ≠ b := T.ne_of_adj hab
      have hcd_ne : c ≠ d := T.ne_of_adj hcd
      let Q : Finset (Fin n) := {a, b, c, d}
      have hQ_sub : Q ⊆ W2 := by
        intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hQ_card : Q.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, Ne.symm hca, Ne.symm hda]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hcb, Ne.symm hdb]),
          Finset.card_insert_of_notMem (by simp [hcd_ne]), Finset.card_singleton]
      have hsumQ : ∑ y ∈ Q, d1 y ≤ 2 * W1.card := by
        have h1 : ∑ y ∈ Q, d1 y = d1 a + d1 b + (d1 c + d1 d) := by
          simp only [Q]
          rw [Finset.sum_insert (by simp [hab_ne, Ne.symm hca, Ne.symm hda]),
            Finset.sum_insert (by simp [Ne.symm hcb, Ne.symm hdb]),
            Finset.sum_insert (by simp [hcd_ne]), Finset.sum_singleton]
          omega
        have := hpair_le a b hab
        have := hpair_le c d hcd
        omega
      have hsum_rest : ∑ y ∈ W2 \ Q, d1 y ≤ (W2 \ Q).card * W1.card := by
        calc ∑ y ∈ W2 \ Q, d1 y ≤ ∑ _y ∈ W2 \ Q, W1.card := Finset.sum_le_sum fun y _ => hd1_le y
          _ = (W2 \ Q).card * W1.card := by simp
      have hsum_all : ∑ y ∈ W2, d1 y = (∑ y ∈ W2 \ Q, d1 y) + ∑ y ∈ Q, d1 y := by
        conv_lhs => rw [← Finset.sdiff_union_of_subset hQ_sub]
        exact Finset.sum_union Finset.sdiff_disjoint
      have hW2_ge4 : 4 ≤ W2.card := by have := Finset.card_le_card hQ_sub; omega
      have hsdiff_card := Finset.card_sdiff_add_card_eq_card hQ_sub
      have hW2_le5 : W2.card ≤ 5 := by omega
      have hmantel2 := mantel_finset T htri W2
      have hcross_le : ∑ y ∈ W2, d1 y ≤ (W2.card - 2) * W1.card := by
        have h' : (W2 \ Q).card + 2 = W2.card - 2 := by omega
        have hmul : (W2 \ Q).card * W1.card + 2 * W1.card = (W2.card - 2) * W1.card := by
          rw [← h', add_mul]
        omega
      interval_cases hW2c : W2.card <;> omega
    · -- No two vertex-disjoint edges in `W2`: `W2` is a star centered at `center ∈ {a0, b0}`!
      have hstar : ∃ center ∈ W2, ∀ x ∈ W2, ∀ y ∈ W2, T.Adj x y → x = center ∨ y = center := by
        by_cases ha_other : ∃ c ∈ W2, c ≠ b0 ∧ T.Adj a0 c
        · refine ⟨a0, ha0, fun x hx y hy hxy => ?_⟩
          by_contra hna; push Not at hna
          by_cases hxb : x = b0
          · subst hxb
            obtain ⟨c, hc, hcb, hac⟩ := ha_other
            have hcy : c ≠ y := fun h => by subst h; exact hno_tri a0 x c hab0 ⟨hac, hxy⟩
            have hca : c ≠ a0 := (T.ne_of_adj hac).symm
            have hxy_ne : x ≠ y := T.ne_of_adj hxy
            exact h2disj ⟨a0, ha0, c, hc, x, hx, y, hy, hac, hxy,
              (T.ne_of_adj hab0).symm, Ne.symm hcb, hna.2, Ne.symm hcy⟩
          · by_cases hyb : y = b0
            · subst hyb
              obtain ⟨c, hc, hcb, hac⟩ := ha_other
              have hcx : c ≠ x := fun h => by subst h; exact hno_tri a0 y c hab0 ⟨hac, hxy.symm⟩
              exact h2disj ⟨a0, ha0, c, hc, y, hy, x, hx, hac, hxy.symm,
                (T.ne_of_adj hab0).symm, Ne.symm hcb, hna.1, Ne.symm hcx⟩
            · exact h2disj ⟨a0, ha0, b0, hb0, x, hx, y, hy, hab0, hxy, hna.1, hxb, hna.2, hyb⟩
        · refine ⟨b0, hb0, fun x hx y hy hxy => ?_⟩
          by_contra hnb; push Not at hnb
          by_cases hxa : x = a0
          · subst hxa; exact ha_other ⟨y, hy, hnb.2, hxy⟩
          · by_cases hya : y = a0
            · subst hya; exact ha_other ⟨x, hx, hnb.1, hxy.symm⟩
            · exact h2disj ⟨a0, ha0, b0, hb0, x, hx, y, hy, hab0, hxy, hxa, hnb.1, hya, hnb.2⟩
      obtain ⟨center, hcenter, hstar_eq⟩ := hstar
      let L : Finset (Fin n) := W2.filter (fun y => T.Adj center y)
      have hL_sub : L ⊆ W2.erase center := by
        intro y hy
        simp only [L, Finset.mem_filter] at hy
        exact Finset.mem_erase.mpr ⟨(T.ne_of_adj hy.2).symm, hy.1⟩
      have heW2_eq : (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = L.card := by
        have h1 : (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
            ∑ y ∈ W2, if T.Adj center y then (1 : ℕ) else 0 := by
          have hpt : ∀ i ∈ W2, ∀ j ∈ W2,
              (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
              (if i = center ∧ center < j ∧ T.Adj center j then (1 : ℕ) else 0) +
              (if j = center ∧ i < center ∧ T.Adj center i then (1 : ℕ) else 0) := by
            intro i hi j hj
            by_cases hlt : i < j <;> by_cases hij : T.Adj i j
            · rcases hstar_eq i hi j hj hij with rfl | rfl
              · have hne : j ≠ i := (T.ne_of_adj hij).symm
                simp [hlt, hij, hne]
              · have hne : i ≠ j := T.ne_of_adj hij
                simp [hlt, hij, hij.symm, hne]
            · simp only [hlt, hij, and_false, if_false]
              by_cases hic : i = center
              · subst hic
                have : ¬ T.Adj i j := hij
                by_cases hjc : j = i
                · subst hjc; simp
                · simp [this, hjc]
              · by_cases hjc : j = center
                · subst hjc
                  have : ¬ T.Adj j i := fun h => hij h.symm
                  simp [hic, this]
                · simp [hic, hjc]
            · simp only [hlt, false_and, if_false]
              by_cases hic : i = center
              · subst hic; simp [hlt]
              · by_cases hjc : j = center
                · subst hjc; simp [hlt, hic]
                · simp [hic, hjc]
            · simp only [hlt, false_and, if_false]
              by_cases hic : i = center
              · subst hic; simp [hlt]
              · by_cases hjc : j = center
                · subst hjc; simp [hlt, hic]
                · simp [hic, hjc]
          have hsum_eq : (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
              (∑ i ∈ W2, ∑ j ∈ W2, if i = center ∧ center < j ∧ T.Adj center j then (1 : ℕ) else 0) +
              (∑ i ∈ W2, ∑ j ∈ W2, if j = center ∧ i < center ∧ T.Adj center i then (1 : ℕ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j hj => hpt i hi j hj
          rw [hsum_eq]
          have s1 : (∑ i ∈ W2, ∑ j ∈ W2, if i = center ∧ center < j ∧ T.Adj center j then (1 : ℕ) else 0) =
              ∑ j ∈ W2, if center < j ∧ T.Adj center j then (1 : ℕ) else 0 := by
            rw [Finset.sum_eq_single center]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd hcenter h
          have s2 : (∑ i ∈ W2, ∑ j ∈ W2, if j = center ∧ i < center ∧ T.Adj center i then (1 : ℕ) else 0) =
              ∑ i ∈ W2, if i < center ∧ T.Adj center i then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single center]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd hcenter h
          rw [s1, s2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hadj : T.Adj center y
          · have hne : y ≠ center := (T.ne_of_adj hadj).symm
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · simp [hadj, hlt, not_lt_of_gt hlt]
            · simp [hadj, hgt, not_lt_of_gt hgt]
          · simp [hadj]
        rw [h1]
        simp [L]
      have hd_center : 1 ≤ d1 center := hd1_pos center hcenter
      have hsum_W2 : ∑ y ∈ W2, d1 y + L.card ≤ (W2.card - 1) * W1.card + 1 := by
        have hsplit_c : ∑ y ∈ W2, d1 y = d1 center + ∑ y ∈ W2.erase center, d1 y := by
          rw [← Finset.add_sum_erase W2 d1 hcenter]
        have hsplit_L : ∑ y ∈ W2.erase center, d1 y =
            (∑ y ∈ L, d1 y) + ∑ y ∈ (W2.erase center) \ L, d1 y := by
          conv_lhs => rw [← Finset.union_sdiff_of_subset hL_sub]
          exact Finset.sum_union Finset.disjoint_sdiff
        have hL_le : ∑ y ∈ L, d1 y ≤ L.card * (W1.card - d1 center) := by
          calc ∑ y ∈ L, d1 y ≤ ∑ _y ∈ L, (W1.card - d1 center) := by
                refine Finset.sum_le_sum fun y hy => ?_
                simp only [L, Finset.mem_filter] at hy
                have := hpair_le center y hy.2
                omega
            _ = L.card * (W1.card - d1 center) := by simp
        have hrest_le : ∑ y ∈ (W2.erase center) \ L, d1 y ≤ ((W2.erase center) \ L).card * W1.card := by
          calc ∑ y ∈ (W2.erase center) \ L, d1 y ≤ ∑ _y ∈ (W2.erase center) \ L, W1.card :=
                Finset.sum_le_sum fun y _ => hd1_le y
            _ = ((W2.erase center) \ L).card * W1.card := by simp
        have hcard_er : (W2.erase center).card = W2.card - 1 := Finset.card_erase_of_mem hcenter
        have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hL_sub
        have hL_pos : 1 ≤ L.card := by
          have : a0 ∈ L ∨ b0 ∈ L := by
            rcases hstar_eq a0 ha0 b0 hb0 hab0 with rfl | rfl
            · exact Or.inr (by simp [L, hb0, hab0])
            · exact Or.inl (by simp [L, ha0, hab0.symm])
          rcases this with h | h <;> exact Finset.card_pos.mpr ⟨_, h⟩
        have hW1_ge_d : d1 center ≤ W1.card := hd1_le center
        have hW2_le5 : W2.card ≤ 5 := by omega
        -- `d1 center + L.card * (W1.card - d1 center) + (W2.card - 1 - L.card) * W1.card + L.card`
        -- `≤ (W2.card - 1) * W1.card + 1` since `L.card ≥ 1` and `d1 center ≥ 1`!
        have hkey : d1 center + L.card * (W1.card - d1 center) +
            ((W2.erase center) \ L).card * W1.card + L.card ≤ (W2.card - 1) * W1.card + 1 := by
          have h1 : L.card * (W1.card - d1 center) + L.card * d1 center = L.card * W1.card := by
            rw [← mul_add, Nat.sub_add_cancel hW1_ge_d]
          have h2 : L.card * W1.card + ((W2.erase center) \ L).card * W1.card =
              (W2.card - 1) * W1.card := by
            rw [← add_mul, add_comm, hcard_sdiff, hcard_er]
          have h3 : d1 center + L.card ≤ L.card * d1 center + 1 := by nlinarith
          omega
        omega
      have hW2_le5 : W2.card ≤ 5 := by omega
      have hW2_ge2 : 2 ≤ W2.card := by
        have hsub2 : ({a0, b0} : Finset (Fin n)) ⊆ W2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : ({a0, b0} : Finset (Fin n)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [T.ne_of_adj hab0]), Finset.card_singleton]
        have := Finset.card_le_card hsub2
        omega
      interval_cases hW2c : W2.card <;> omega
  refine ⟨W1, W2, hdisj, hunion, hW1_ind, hW2_ind, ?_⟩
  have hW2_zero : (∑ i ∈ W2, ∑ j ∈ W2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]; intro h; exact hW2_ind i hi j hj h.2
  have hsym : (∑ y ∈ W1, ∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0) = ∑ y ∈ W2, d1 y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by simp [T.adj_comm]
  omega

/-- Degree-12 complement reduction: if `T` is triangle-free on `Fin 23`, `T.degree u = 12`, and
`S = V \ (N(u) ∪ {u})` does not have 20 or 21 edges, then `T` admits a 2-coloring with at most
19 monochromatic edges. -/
theorem h1_of_degree_12_complement_ne_20_21 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (u : Fin 23) (hu : T.degree u = 12)
    (hne : let S := Finset.univ.filter (fun x => x ≠ u ∧ ¬ T.Adj u x)
      (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≠ 20 ∧
      (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≠ 21) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let S : Finset (Fin 23) := Finset.univ.filter (fun x => x ≠ u ∧ ¬ T.Adj u x)
  let eS := ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0
  have hS_card : S.card = 10 := by
    have hdisj1 : Disjoint S (T.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro x hx hnx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [SimpleGraph.mem_neighborFinset] at hnx
      exact hx.2 hnx
    have hunion : S ∪ T.neighborFinset u ∪ {u} = Finset.univ := by
      ext x
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, Finset.mem_singleton, iff_true]
      by_cases hxu : x = u
      · exact Or.inr hxu
      · by_cases hadj : T.Adj u x
        · exact Or.inl (Or.inr hadj)
        · exact Or.inl (Or.inl ⟨hxu, hadj⟩)
    have hnotmem : u ∉ S ∪ T.neighborFinset u := by
      simp [S, SimpleGraph.mem_neighborFinset]
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
      Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, ← SimpleGraph.degree] at h1
    omega
  by_cases he19 : eS ≤ 19
  · have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
      intro a b c hab ⟨hac, hbc⟩
      have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
        rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hab
          · exact hac
          · exact hab.symm
          · exact absurd rfl hxy
          · exact hbc
          · exact hac.symm
          · exact hbc.symm
          · exact absurd rfl hxy
        · have h1 : a ≠ b := T.ne_of_adj hab
          have h2 : a ≠ c := T.ne_of_adj hac
          have h3 : b ≠ c := T.ne_of_adj hbc
          rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
      exact htri {a, b, c} hclq
    have hmono_u : monoCost T (fun x => decide (T.Adj u x)) = eS := by
      have hmemS : ∀ x : Fin 23, x ∈ S ↔ x ≠ u ∧ ¬ T.Adj u x := by intro x; simp [S]
      simp only [monoCost, eS]
      have hR : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if i ∈ S ∧ j ∈ S ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun j hj => by simp [hi, hj]
          · intro j _ hj; simp [hj]
        · intro i _ hi; simp [hi]
      rw [hR]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i < j <;> by_cases hij : T.Adj i j
      · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · have hi' := (hmemS i).mp hi
          have hj' := (hmemS j).mp hj
          simp [hlt, hij, hi, hj, hi'.2, hj'.2]
        · simp only [hlt, hij, hi, hj, true_and, false_and, if_false]
          rw [if_neg]; intro heq
          have hi' := (hmemS i).mp hi
          have hnj : ¬ T.Adj u j := by intro huj; simp [hi'.2, huj] at heq
          have hju : j = u := by by_contra hne; exact hj ((hmemS j).mpr ⟨hne, hnj⟩)
          subst hju; exact hi'.2 hij.symm
        · simp only [hlt, hij, hi, hj, false_and, if_false]
          rw [if_neg]; intro heq
          have hj' := (hmemS j).mp hj
          have hni : ¬ T.Adj u i := by intro hui; simp [hui, hj'.2] at heq
          have hiu : i = u := by by_contra hne; exact hi ((hmemS i).mpr ⟨hne, hni⟩)
          subst hiu; exact hj'.2 hij
        · simp only [hlt, hij, hi, hj, false_and, if_false]
          rw [if_neg]; intro heq
          by_cases hiu : i = u
          · subst hiu; simp [hij] at heq
          · have hui : T.Adj u i := by by_contra hni; exact hi ((hmemS i).mpr ⟨hiu, hni⟩)
            have huj : T.Adj u j := by by_contra hnj; simp [hui, hnj] at heq
            exact hno_tri i j u hij ⟨hui.symm, huj.symm⟩
      · simp [hlt, hij]
      · simp [hlt, hij]
      · simp [hlt, hij]
    exact ⟨fun x => decide (T.Adj u x), by rw [hmono_u]; exact he19⟩
  · have he22 : 22 ≤ eS := by
      have hne1 : eS ≠ 20 := hne.1
      have hne2 : eS ≠ 21 := hne.2
      omega
    obtain ⟨W1, W2, hdisj, hpart, hW1_ind, hW2_ind, heW⟩ :=
      bipartite_of_triangle_free_10_ge_22 T htri S hS_card he22
    exact h1_of_degree_12_bipartite_ge_22 T htri u hu W1 W2 hdisj hpart hW1_ind hW2_ind heW

/-- Independent set of size 13 complement reduction: if `T` is triangle-free on `Fin 23` and `I`
is an independent set of size 13 such that `S = V \ I` (10 vertices) does not have 20 or 21 edges,
then `T` admits a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_indep_13_complement_ne_20_21 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (I : Finset (Fin 23)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) (hI : I.card = 13)
    (hne : let S := Finset.univ \ I
      (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≠ 20 ∧
      (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≠ 21) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let S : Finset (Fin 23) := Finset.univ \ I
  let eS := ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0
  have hS_card : S.card = 10 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    change S.card + I.card = 23 at h
    omega
  by_cases he19 : eS ≤ 19
  · have hmono_I : monoCost T (fun x => decide (x ∈ I)) = eS := by
      simp only [monoCost, eS]
      have hR : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if i ∈ S ∧ j ∈ S ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun j hj => by simp [hi, hj]
          · intro j _ hj; simp [hj]
        · intro i _ hi; simp [hi]
      rw [hR]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i < j <;> by_cases hij : T.Adj i j
      · by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · exact absurd hij (hind i hi j hj)
        · simp [S, hlt, hij, hi, hj]
        · simp [S, hlt, hij, hi, hj]
        · simp [S, hlt, hij, hi, hj]
      · simp [hlt, hij]
      · simp [hlt, hij]
      · simp [hlt, hij]
    exact ⟨fun x => decide (x ∈ I), by rw [hmono_I]; exact he19⟩
  · have he22 : 22 ≤ eS := by
      have hne1 : eS ≠ 20 := hne.1
      have hne2 : eS ≠ 21 := hne.2
      omega
    obtain ⟨W1, W2, hdisj, hpart, hW1_ind, hW2_ind, heW⟩ :=
      bipartite_of_triangle_free_10_ge_22 T htri S hS_card he22
    have hW_card : W1.card + W2.card = 10 := by
      have h := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdisj, hS_card] at h
      exact h
    have hprod_le : W1.card * W2.card ≤ 25 := by
      have : W1.card ≤ 10 := by omega
      interval_cases h1 : W1.card <;> omega
    have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
      intro a b c hab ⟨hac, hbc⟩
      have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
        rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hab
          · exact hac
          · exact hab.symm
          · exact absurd rfl hxy
          · exact hbc
          · exact hac.symm
          · exact hbc.symm
          · exact absurd rfl hxy
        · have h1 : a ≠ b := T.ne_of_adj hab
          have h2 : a ≠ c := T.ne_of_adj hac
          have h3 : b ≠ c := T.ne_of_adj hbc
          rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
      exact htri {a, b, c} hclq
    let d1 : Fin 23 → ℕ := fun x => ∑ y ∈ W1, if T.Adj x y then (1 : ℕ) else 0
    let d2 : Fin 23 → ℕ := fun x => ∑ z ∈ W2, if T.Adj x z then (1 : ℕ) else 0
    have hmin_le1 : ∀ x : Fin 23, min (d1 x) (d2 x) ≤ 1 := by
      intro x
      have hnonedge : d1 x * d2 x + (∑ y ∈ W1, ∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0) ≤
          W1.card * W2.card := by
        have hmul : d1 x * d2 x =
            ∑ y ∈ W1, ∑ z ∈ W2, if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0 := by
          simp only [d1, d2]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h1 : T.Adj x y <;> by_cases h2 : T.Adj x z <;> simp [h1, h2]
        rw [hmul, ← Finset.sum_add_distrib]
        calc (∑ y ∈ W1, ((∑ z ∈ W2, if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0) +
                (∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0)))
            ≤ ∑ _y ∈ W1, W2.card := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [← Finset.sum_add_distrib]
              calc (∑ z ∈ W2, ((if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0) +
                      (if T.Adj y z then (1 : ℕ) else 0)))
                  ≤ ∑ _z ∈ W2, (1 : ℕ) := by
                    refine Finset.sum_le_sum fun z _ => ?_
                    by_cases hyz : T.Adj y z
                    · have hnot : ¬(T.Adj x y ∧ T.Adj x z) :=
                        fun ⟨hxy, hxz⟩ => hno_tri y z x hyz ⟨hxy.symm, hxz.symm⟩
                      simp [hyz, hnot]
                    · split_ifs <;> omega
                _ = W2.card := by simp
          _ = W1.card * W2.card := by simp
      by_contra h
      have h1 : 2 ≤ d1 x := by omega
      have h2 : 2 ≤ d2 x := by omega
      have : 4 ≤ d1 x * d2 x := by nlinarith
      omega
    let c : Fin 23 → Bool := fun x =>
      if x ∈ W1 then true
      else if x ∈ W2 then false
      else decide (d1 x ≤ d2 x)
    refine ⟨c, ?_⟩
    have hcross : monoCost T c =
        ∑ x ∈ I, ∑ y ∈ W1 ∪ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
      have h1 : (∑ x ∈ I, ∑ y ∈ W1 ∪ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (W1 ∪ W2))]
          · refine Finset.sum_congr rfl fun j hj => by simp [hi, hj]
          · intro j _ hj; simp [hj]
        · intro i _ hi; simp [hi]
      rw [h1]
      have h2 : ∀ i j : Fin 23,
          (if i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
          (if i < j ∧ i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
          (if j < i ∧ i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
        intro i j
        by_cases h : i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j
        · have hne : i ≠ j := T.ne_of_adj h.2.2.1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [h, hlt, not_lt_of_gt hlt]
          · simp [h, hgt, not_lt_of_gt hgt]
        · simp only [h, if_false, and_false, add_zero]
      simp_rw [h2, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin 23, ∑ j : Fin 23,
          if j < i ∧ i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if i < j ∧ j ∈ I ∧ i ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [T.adj_comm, eq_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;> by_cases hceq : c i = c j
      all_goals try (simp [hlt, hij, hceq]; done)
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · exact absurd hij (hind i hi j hj)
      · have hjS : j ∈ W1 ∪ W2 := by rw [hpart]; simp [S, hj]
        have hiS : i ∉ W1 ∪ W2 := by rw [hpart]; simp [S, hi]
        simp [hlt, hij, hceq, hi, hj, hiS, hjS]
      · have hiS : i ∈ W1 ∪ W2 := by rw [hpart]; simp [S, hi]
        have hjS : j ∉ W1 ∪ W2 := by rw [hpart]; simp [S, hj]
        simp [hlt, hij, hceq, hi, hj, hiS, hjS]
      · have hiS : i ∈ W1 ∪ W2 := by rw [hpart]; simp [S, hi]
        have hjS : j ∈ W1 ∪ W2 := by rw [hpart]; simp [S, hj]
        rw [Finset.mem_union] at hiS hjS
        rcases hiS with hi1 | hi2 <;> rcases hjS with hj1 | hj2
        · exact absurd hij (hW1_ind i hi1 j hj1)
        · have hci : c i = true := by simp [c, hi1]
          have hcj : c j = false := by
            have : j ∉ W1 := Finset.disjoint_right.mp hdisj hj2
            simp [c, this, hj2]
          exact absurd (hci.symm.trans (hceq.trans hcj)) (by decide)
        · have hci : c i = false := by
            have : i ∉ W1 := Finset.disjoint_right.mp hdisj hi2
            simp [c, this, hi2]
          have hcj : c j = true := by simp [c, hj1]
          exact absurd (hci.symm.trans (hceq.trans hcj)) (by decide)
        · exact absurd hij (hW2_ind i hi2 j hj2)
    rw [hcross]
    calc (∑ x ∈ I, ∑ y ∈ W1 ∪ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
        ≤ ∑ _x ∈ I, (1 : ℕ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx1 : x ∉ W1 := by
            intro h; have : x ∈ W1 ∪ W2 := Finset.mem_union_left _ h
            rw [hpart] at this; simp [S, hx] at this
          have hx2 : x ∉ W2 := by
            intro h; have : x ∈ W1 ∪ W2 := Finset.mem_union_right _ h
            rw [hpart] at this; simp [S, hx] at this
          rw [Finset.sum_union hdisj]
          have hm := hmin_le1 x
          by_cases hle : d1 x ≤ d2 x
          · have hcx : c x = true := by simp [c, hx1, hx2, hle]
            have s1 : (∑ y ∈ W1, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = d1 x := by
              refine Finset.sum_congr rfl fun y hy => by rw [hcx]; simp [c, hy]
            have s2 : (∑ y ∈ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun y hy => ?_
              have hy1 : y ∉ W1 := Finset.disjoint_right.mp hdisj hy
              rw [hcx]; simp [c, hy1, hy]
            rw [s1, s2]; omega
          · have hcx : c x = false := by simp [c, hx1, hx2, hle]
            have s1 : (∑ y ∈ W1, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun y hy => by rw [hcx]; simp [c, hy]
            have s2 : (∑ y ∈ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = d2 x := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hy1 : y ∉ W1 := Finset.disjoint_right.mp hdisj hy
              rw [hcx]; simp [c, hy1, hy]
            rw [s1, s2]; omega
      _ = I.card := by simp
      _ ≤ 19 := by omega

/-- General bipartite-complement theorem: if `T` is triangle-free on `Fin 23` and `I` is an
independent set of size at most 19 whose complement `V \ I` is bipartite `(W1, W2)` missing at
most 3 edges from the complete bipartite graph on `(W1, W2)`, then `T` admits a 2-coloring with
at most `I.card ≤ 19` monochromatic edges. -/
theorem h1_of_bipartite_complement_missing_le_3 (T : SimpleGraph (Fin 23)) (htri : T.CliqueFree 3)
    (I W1 W2 : Finset (Fin 23))
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hI : I.card ≤ 19)
    (hdisj : Disjoint W1 W2)
    (hpart : W1 ∪ W2 = Finset.univ \ I)
    (hW1_ind : ∀ a ∈ W1, ∀ b ∈ W1, ¬ T.Adj a b)
    (hW2_ind : ∀ a ∈ W2, ∀ b ∈ W2, ¬ T.Adj a b)
    (hmiss : W1.card * W2.card ≤ (∑ y ∈ W1, ∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0) + 3) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hno_tri : ∀ a b c : Fin 23, T.Adj a b → ¬(T.Adj a c ∧ T.Adj b c) := by
    intro a b c hab ⟨hac, hbc⟩
    have hclq : T.IsNClique 3 ({a, b, c} : Finset (Fin 23)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · have h1 : a ≠ b := T.ne_of_adj hab
        have h2 : a ≠ c := T.ne_of_adj hac
        have h3 : b ≠ c := T.ne_of_adj hbc
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    exact htri {a, b, c} hclq
  let d1 : Fin 23 → ℕ := fun x => ∑ y ∈ W1, if T.Adj x y then (1 : ℕ) else 0
  let d2 : Fin 23 → ℕ := fun x => ∑ z ∈ W2, if T.Adj x z then (1 : ℕ) else 0
  have hmin_le1 : ∀ x : Fin 23, min (d1 x) (d2 x) ≤ 1 := by
    intro x
    have hnonedge : d1 x * d2 x + (∑ y ∈ W1, ∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0) ≤
        W1.card * W2.card := by
      have hmul : d1 x * d2 x =
          ∑ y ∈ W1, ∑ z ∈ W2, if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0 := by
        simp only [d1, d2]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h1 : T.Adj x y <;> by_cases h2 : T.Adj x z <;> simp [h1, h2]
      rw [hmul, ← Finset.sum_add_distrib]
      calc (∑ y ∈ W1, ((∑ z ∈ W2, if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0) +
              (∑ z ∈ W2, if T.Adj y z then (1 : ℕ) else 0)))
          ≤ ∑ _y ∈ W1, W2.card := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← Finset.sum_add_distrib]
            calc (∑ z ∈ W2, ((if T.Adj x y ∧ T.Adj x z then (1 : ℕ) else 0) +
                    (if T.Adj y z then (1 : ℕ) else 0)))
                ≤ ∑ _z ∈ W2, (1 : ℕ) := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  by_cases hyz : T.Adj y z
                  · have hnot : ¬(T.Adj x y ∧ T.Adj x z) :=
                      fun ⟨hxy, hxz⟩ => hno_tri y z x hyz ⟨hxy.symm, hxz.symm⟩
                    simp [hyz, hnot]
                  · split_ifs <;> omega
              _ = W2.card := by simp
        _ = W1.card * W2.card := by simp
    by_contra h
    have h1 : 2 ≤ d1 x := by omega
    have h2 : 2 ≤ d2 x := by omega
    have : 4 ≤ d1 x * d2 x := by nlinarith
    omega
  let c : Fin 23 → Bool := fun x =>
    if x ∈ W1 then true
    else if x ∈ W2 then false
    else decide (d1 x ≤ d2 x)
  refine ⟨c, ?_⟩
  have hcross : monoCost T c =
      ∑ x ∈ I, ∑ y ∈ W1 ∪ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
    have h1 : (∑ x ∈ I, ∑ y ∈ W1 ∪ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ i : Fin 23, ∑ j : Fin 23,
          if i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (W1 ∪ W2))]
        · refine Finset.sum_congr rfl fun j hj => by simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi; simp [hi]
    rw [h1]
    have h2 : ∀ i j : Fin 23,
        (if i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        (if i < j ∧ i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (if j < i ∧ i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
      intro i j
      by_cases h : i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j
      · have hne : i ≠ j := T.ne_of_adj h.2.2.1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [h, hlt, not_lt_of_gt hlt]
        · simp [h, hgt, not_lt_of_gt hgt]
      · simp only [h, if_false, and_false, add_zero]
    simp_rw [h2, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin 23, ∑ j : Fin 23,
        if j < i ∧ i ∈ I ∧ j ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        ∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ j ∈ I ∧ i ∈ W1 ∪ W2 ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [T.adj_comm, eq_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;> by_cases hceq : c i = c j
    all_goals try (simp [hlt, hij, hceq]; done)
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · exact absurd hij (hind i hi j hj)
    · have hjS : j ∈ W1 ∪ W2 := by rw [hpart]; simp [hj]
      have hiS : i ∉ W1 ∪ W2 := by rw [hpart]; simp [hi]
      simp [hlt, hij, hceq, hi, hj, hiS, hjS]
    · have hiS : i ∈ W1 ∪ W2 := by rw [hpart]; simp [hi]
      have hjS : j ∉ W1 ∪ W2 := by rw [hpart]; simp [hj]
      simp [hlt, hij, hceq, hi, hj, hiS, hjS]
    · have hiS : i ∈ W1 ∪ W2 := by rw [hpart]; simp [hi]
      have hjS : j ∈ W1 ∪ W2 := by rw [hpart]; simp [hj]
      rw [Finset.mem_union] at hiS hjS
      rcases hiS with hi1 | hi2 <;> rcases hjS with hj1 | hj2
      · exact absurd hij (hW1_ind i hi1 j hj1)
      · have hci : c i = true := by simp [c, hi1]
        have hcj : c j = false := by
          have : j ∉ W1 := Finset.disjoint_right.mp hdisj hj2
          simp [c, this, hj2]
        exact absurd (hci.symm.trans (hceq.trans hcj)) (by decide)
      · have hci : c i = false := by
          have : i ∉ W1 := Finset.disjoint_right.mp hdisj hi2
          simp [c, this, hi2]
        have hcj : c j = true := by simp [c, hj1]
        exact absurd (hci.symm.trans (hceq.trans hcj)) (by decide)
      · exact absurd hij (hW2_ind i hi2 j hj2)
  rw [hcross]
  calc (∑ x ∈ I, ∑ y ∈ W1 ∪ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
      ≤ ∑ _x ∈ I, (1 : ℕ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx1 : x ∉ W1 := by
          intro h; have : x ∈ W1 ∪ W2 := Finset.mem_union_left _ h
          rw [hpart] at this; simp [hx] at this
        have hx2 : x ∉ W2 := by
          intro h; have : x ∈ W1 ∪ W2 := Finset.mem_union_right _ h
          rw [hpart] at this; simp [hx] at this
        rw [Finset.sum_union hdisj]
        have hm := hmin_le1 x
        by_cases hle : d1 x ≤ d2 x
        · have hcx : c x = true := by simp [c, hx1, hx2, hle]
          have s1 : (∑ y ∈ W1, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = d1 x := by
            refine Finset.sum_congr rfl fun y hy => by rw [hcx]; simp [c, hy]
          have s2 : (∑ y ∈ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun y hy => ?_
            have hy1 : y ∉ W1 := Finset.disjoint_right.mp hdisj hy
            rw [hcx]; simp [c, hy1, hy]
          rw [s1, s2]; omega
        · have hcx : c x = false := by simp [c, hx1, hx2, hle]
          have s1 : (∑ y ∈ W1, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun y hy => by rw [hcx]; simp [c, hy]
          have s2 : (∑ y ∈ W2, if T.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = d2 x := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hy1 : y ∉ W1 := Finset.disjoint_right.mp hdisj hy
            rw [hcx]; simp [c, hy1, hy]
          rw [s1, s2]; omega
    _ = I.card := by simp
    _ ≤ 19 := hI

/-- `C₅`-homomorphic case: if `T` on `Fin 23` maps homomorphically to `C₅` via `φ : Fin 23 → Fin 5`
and two fibres at distance 2 in `C₅` (say fibres `1` and `4`) have total size at most 7, then `T`
admits a 2-coloring with at most 18 (hence at most 19) monochromatic edges. -/
theorem h1_of_hom_C5 (T : SimpleGraph (Fin 23))
    (φ : Fin 23 → Fin 5)
    (hhom : ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i)
    (hsmall : (Finset.univ.filter (fun x => φ x = 1)).card +
              (Finset.univ.filter (fun x => φ x = 4)).card ≤ 7) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let a : Fin 5 → ℕ := fun k => (Finset.univ.filter (fun x => φ x = k)).card
  have hsum : a 0 + a 1 + a 2 + a 3 + a 4 = 23 := by
    have h1 : ∑ k : Fin 5, a k = 23 := by
      simp only [a]
      rw [← Finset.card_biUnion]
      · have hunion : Finset.univ.biUnion (fun k : Fin 5 => Finset.univ.filter (fun x : Fin 23 => φ x = k)) =
            Finset.univ := by
          ext x; simp
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · intro k1 _ k2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.symm.trans hx2)
    rw [Fin.sum_univ_five] at h1
    exact h1
  -- For any `k : Fin 5`, coloring `{k, k+1, k+3}` `true` and `{k+2, k+4}` `false` has monochromatic
  -- edges only between fibre `k` and fibre `k+1`, so `monoCost ≤ a k * a (k + 1)`.
  have hcut : ∀ k : Fin 5, ∃ c : Fin 23 → Bool, monoCost T c ≤ a k * a (k + 1) := by
    intro k
    let c : Fin 23 → Bool := fun x => decide (φ x = k ∨ φ x = k + 1 ∨ φ x = k + 3)
    refine ⟨c, ?_⟩
    have hle : monoCost T c ≤
        ∑ i ∈ Finset.univ.filter (fun x => φ x = k),
          ∑ j ∈ Finset.univ.filter (fun x => φ x = k + 1), (1 : ℕ) := by
      have hR : (∑ i ∈ Finset.univ.filter (fun x => φ x = k),
            ∑ j ∈ Finset.univ.filter (fun x => φ x = k + 1), (1 : ℕ)) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if φ i = k ∧ φ j = k + 1 then (1 : ℕ) else 0 := by
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : φ i = k <;> simp [hi]
      rw [hR]
      have hsplit : (∑ i : Fin 23, ∑ j : Fin 23, if φ i = k ∧ φ j = k + 1 then (1 : ℕ) else 0) =
          ∑ i : Fin 23, ∑ j : Fin 23,
            if i < j ∧ ((φ i = k ∧ φ j = k + 1) ∨ (φ j = k ∧ φ i = k + 1)) then (1 : ℕ) else 0 := by
        have h1 : ∀ i j : Fin 23,
            (if φ i = k ∧ φ j = k + 1 then (1 : ℕ) else 0) =
            (if i < j ∧ φ i = k ∧ φ j = k + 1 then (1 : ℕ) else 0) +
            (if j < i ∧ φ i = k ∧ φ j = k + 1 then (1 : ℕ) else 0) := by
          intro i j
          by_cases h : φ i = k ∧ φ j = k + 1
          · have hne : i ≠ j := by
              intro heq; subst heq
              have : k = k + 1 := h.1.symm.trans h.2
              revert this; fin_cases k <;> decide
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · simp [h, hlt, not_lt_of_gt hlt]
            · simp [h, hgt, not_lt_of_gt hgt]
          · simp only [h, if_false, and_false, add_zero]
        simp_rw [h1, Finset.sum_add_distrib]
        have hswap : (∑ i : Fin 23, ∑ j : Fin 23, if j < i ∧ φ i = k ∧ φ j = k + 1 then (1 : ℕ) else 0) =
            ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ φ j = k ∧ φ i = k + 1 then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : i < j
        · by_cases h1' : φ i = k ∧ φ j = k + 1 <;> by_cases h2' : φ j = k ∧ φ i = k + 1
          · exfalso
            have : k = k + 1 := h1'.1.symm.trans h2'.2
            revert this; fin_cases k <;> decide
          · simp [hlt, h1']
          · simp [hlt, h2']
          · simp [hlt, h1', h2']
        · simp [hlt]
      rw [hsplit]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hlt : i < j <;> by_cases hij : T.Adj i j <;> by_cases hceq : c i = c j
      all_goals try (simp [hlt, hij, hceq]; done)
      simp only [hlt, hij, hceq, and_self, if_true]
      have hgoal : (φ i = k ∧ φ j = k + 1) ∨ (φ j = k ∧ φ i = k + 1) := by
        have hstep := hhom i j hij
        simp only [c] at hceq
        revert hstep hceq
        generalize φ i = x
        generalize φ j = y
        fin_cases k <;> fin_cases x <;> fin_cases y <;> decide
      simp [hgoal]
    simpa [a] using hle
  -- Now arithmetic: `a 1 + a 4 ≤ 7` and `a 0 + a 1 + a 2 + a 3 + a 4 = 23` force
  -- `min (a 0 * a 1, a 1 * a 2, a 2 * a 3, a 3 * a 4, a 4 * a 0) ≤ 18 ≤ 19`!
  have hmin : a 0 * a 1 ≤ 19 ∨ a 1 * a 2 ≤ 19 ∨ a 2 * a 3 ≤ 19 ∨ a 3 * a 4 ≤ 19 ∨ a 4 * a 0 ≤ 19 := by
    change a 1 + a 4 ≤ 7 at hsmall
    by_contra h
    push Not at h
    obtain ⟨h01, h12, h23, h34, h40⟩ := h
    have ha1_pos : 1 ≤ a 1 := by
      by_contra h0
      have h1 : a 1 = 0 := by omega
      rw [h1, mul_zero] at h01
      omega
    have ha4_pos : 1 ≤ a 4 := by
      by_contra h0
      have h4 : a 4 = 0 := by omega
      rw [h4, zero_mul] at h40
      omega
    by_cases ha1_le3 : a 1 ≤ 3
    · have ha0_ge7 : 7 ≤ a 0 := by nlinarith
      have ha2_ge7 : 7 ≤ a 2 := by nlinarith
      have : a 3 + a 4 ≤ 8 := by omega
      have : a 3 * a 4 ≤ 16 := by nlinarith
      omega
    · have ha4_le3 : a 4 ≤ 3 := by omega
      have ha0_ge7 : 7 ≤ a 0 := by nlinarith
      have ha3_ge7 : 7 ≤ a 3 := by nlinarith
      have : a 1 + a 2 ≤ 8 := by omega
      have : a 1 * a 2 ≤ 16 := by nlinarith
      omega
  rcases hmin with h01 | h12 | h23 | h34 | h40
  · obtain ⟨c, hc⟩ := hcut 0; exact ⟨c, le_trans hc h01⟩
  · obtain ⟨c, hc⟩ := hcut 1; exact ⟨c, le_trans hc h12⟩
  · obtain ⟨c, hc⟩ := hcut 2; exact ⟨c, le_trans hc h23⟩
  · obtain ⟨c, hc⟩ := hcut 3; exact ⟨c, le_trans hc h34⟩
  · obtain ⟨c, hc⟩ := hcut 4; exact ⟨c, le_trans hc h40⟩

/-- Edge-maximal `C₅`-homomorphic case: every edge-maximal triangle-free graph `T` on `Fin 23`
that maps homomorphically to `C₅` and has a vertex `v` of degree at most 7 admits a 2-coloring
with at most 19 monochromatic edges. -/
theorem h1_of_maximal_hom_C5 (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (v : Fin 23) (hv : T.degree v ≤ 7)
    (φ : Fin 23 → Fin 5)
    (hhom : ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  let ψ : Fin 23 → Fin 5 := fun x => φ x - φ v
  have hψ_hom : ∀ i j : Fin 23, T.Adj i j → ψ i + 1 = ψ j ∨ ψ j + 1 = ψ i := by
    intro i j hij
    rcases hhom i j hij with h | h
    · left; simp only [ψ]; rw [← h]; abel
    · right; simp only [ψ]; rw [← h]; abel
  have hψ_v : ψ v = 0 := sub_self (φ v)
  have hsub : (Finset.univ.filter (fun x => ψ x = 1)) ∪ (Finset.univ.filter (fun x => ψ x = 4)) ⊆
      T.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_contra hnadj
    have hne : v ≠ w := by
      intro heq; subst heq; rw [hψ_v] at hw; rcases hw with h | h <;> exact absurd h (by decide)
    obtain ⟨z, hvz, hzw⟩ := maximal_cliqueFree3_common_neighbor T hmax v w hne hnadj
    have hz1 := hψ_hom v z hvz
    have hz2 := hψ_hom z w hzw
    rw [hψ_v] at hz1
    rcases hw with hw1 | hw4
    · rw [hw1] at hz2
      revert hz1 hz2
      generalize ψ z = k
      fin_cases k <;> decide
    · rw [hw4] at hz2
      revert hz1 hz2
      generalize ψ z = k
      fin_cases k <;> decide
  have hdisj : Disjoint (Finset.univ.filter (fun x => ψ x = 1))
      (Finset.univ.filter (fun x => ψ x = 4)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx4
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx4
    exact absurd (hx1.symm.trans hx4) (by decide)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← SimpleGraph.degree] at hcard
  exact h1_of_hom_C5 T ψ hψ_hom (le_trans hcard hv)

/-- Two-vertex independent deletion extension: if `v ≠ w` are non-adjacent vertices of degree at
most 7 and `T - {v, w}` admits a 2-coloring with at most 13 monochromatic edges, then `T` admits
a 2-coloring with at most 19 monochromatic edges. -/
theorem h1_of_two_vertex_delete_le_13 (T : SimpleGraph (Fin 23))
    (v w : Fin 23) (hne : v ≠ w) (hnadj : ¬ T.Adj v w)
    (hv : T.degree v ≤ 7) (hw : T.degree w ≤ 7)
    (c0 : Fin 23 → Bool)
    (hc0 : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ i ≠ v ∧ i ≠ w ∧ j ≠ v ∧ j ≠ w ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) ≤ 13) :
    ∃ c : Fin 23 → Bool, monoCost T c ≤ 19 := by
  have hind : ∀ x ∈ ({v, w} : Finset (Fin 23)), ∀ y ∈ ({v, w} : Finset (Fin 23)), ¬ T.Adj x y := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact T.loopless.irrefl _
    · exact hnadj
    · exact fun h => hnadj h.symm
    · exact T.loopless.irrefl _
  obtain ⟨c, hc⟩ := exists_monoCost_indep_greedy T {v, w} hind c0
  refine ⟨c, ?_⟩
  rw [Finset.sum_pair hne] at hc
  have hbase : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ i ∉ ({v, w} : Finset (Fin 23)) ∧ j ∉ ({v, w} : Finset (Fin 23)) ∧
        T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) =
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ i ≠ v ∧ i ≠ w ∧ j ≠ v ∧ j ≠ w ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [not_or, and_assoc]
  rw [hbase] at hc
  omega

/-- Helper: sum over all 2-colorings `f : Fin n → Bool` of the minimum of true/false counts
on a subset `s`. -/
private def minColorSum {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ f : Fin n → Bool,
    min ((s.filter (fun w => f w = true)).card) ((s.filter (fun w => f w = false)).card)

private lemma minColorSum_insert_le {n : ℕ} (s : Finset (Fin n)) (a : Fin n) (ha : a ∉ s) :
    2 * minColorSum (insert a s) ≤ 2 * minColorSum s + Fintype.card (Fin n → Bool) := by
  unfold minColorSum
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun f => Function.update f a (!f a)
      invFun := fun f => Function.update f a (!f a)
      left_inv := fun f => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [Function.update, hx]
      right_inv := fun f => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [Function.update, hx] }
  have hre : (∑ f : Fin n → Bool,
      min (((insert a s).filter (fun w => f w = true)).card)
          (((insert a s).filter (fun w => f w = false)).card)) =
      (∑ f : Fin n → Bool,
      min (((insert a s).filter (fun w => flip f w = true)).card)
          (((insert a s).filter (fun w => flip f w = false)).card)) :=
    (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
  have h2 : 2 * (∑ f : Fin n → Bool,
      min (((insert a s).filter (fun w => f w = true)).card)
          (((insert a s).filter (fun w => f w = false)).card)) =
      ∑ f : Fin n → Bool,
        (min (((insert a s).filter (fun w => f w = true)).card)
             (((insert a s).filter (fun w => f w = false)).card) +
         min (((insert a s).filter (fun w => flip f w = true)).card)
             (((insert a s).filter (fun w => flip f w = false)).card)) := by
    rw [two_mul, Finset.sum_add_distrib]
    conv_lhs => rhs; rw [hre]
  rw [h2]
  have hbound : ∀ f : Fin n → Bool,
      min (((insert a s).filter (fun w => f w = true)).card)
          (((insert a s).filter (fun w => f w = false)).card) +
      min (((insert a s).filter (fun w => flip f w = true)).card)
          (((insert a s).filter (fun w => flip f w = false)).card) ≤
      2 * min ((s.filter (fun w => f w = true)).card)
              ((s.filter (fun w => f w = false)).card) + 1 := by
    intro f
    have hst : s.filter (fun w => flip f w = true) = s.filter (fun w => f w = true) := by
      refine Finset.filter_congr fun w hw => ?_
      have hne : w ≠ a := fun h => ha (h ▸ hw)
      simp [flip, Function.update, hne]
    have hsf : s.filter (fun w => flip f w = false) = s.filter (fun w => f w = false) := by
      refine Finset.filter_congr fun w hw => ?_
      have hne : w ≠ a := fun h => ha (h ▸ hw)
      simp [flip, Function.update, hne]
    set k := (s.filter (fun w => f w = true)).card
    set m := (s.filter (fun w => f w = false)).card
    cases hfa : f a
    · have h1t : ((insert a s).filter (fun w => f w = true)).card = k := by
        rw [Finset.filter_insert, if_neg (by simp [hfa])]
      have h1f : ((insert a s).filter (fun w => f w = false)).card = m + 1 := by
        rw [Finset.filter_insert, if_pos hfa, Finset.card_insert_of_notMem (by simp [ha])]
      have h2t : ((insert a s).filter (fun w => flip f w = true)).card = k + 1 := by
        rw [Finset.filter_insert, if_pos (by simp [flip, hfa]),
            Finset.card_insert_of_notMem (by simp [ha]), hst]
      have h2f : ((insert a s).filter (fun w => flip f w = false)).card = m := by
        rw [Finset.filter_insert, if_neg (by simp [flip, hfa]), hsf]
      rw [h1t, h1f, h2t, h2f]
      omega
    · have h1t : ((insert a s).filter (fun w => f w = true)).card = k + 1 := by
        rw [Finset.filter_insert, if_pos hfa, Finset.card_insert_of_notMem (by simp [ha])]
      have h1f : ((insert a s).filter (fun w => f w = false)).card = m := by
        rw [Finset.filter_insert, if_neg (by simp [hfa])]
      have h2t : ((insert a s).filter (fun w => flip f w = true)).card = k := by
        rw [Finset.filter_insert, if_neg (by simp [flip, hfa]), hst]
      have h2f : ((insert a s).filter (fun w => flip f w = false)).card = m + 1 := by
        rw [Finset.filter_insert, if_pos (by simp [flip, hfa]),
            Finset.card_insert_of_notMem (by simp [ha]), hsf]
      rw [h1t, h1f, h2t, h2f]
      omega
  calc
    ∑ f : Fin n → Bool,
        (min (((insert a s).filter (fun w => f w = true)).card)
             (((insert a s).filter (fun w => f w = false)).card) +
         min (((insert a s).filter (fun w => flip f w = true)).card)
             (((insert a s).filter (fun w => flip f w = false)).card))
      ≤ ∑ f : Fin n → Bool,
          (2 * min ((s.filter (fun w => f w = true)).card)
                   ((s.filter (fun w => f w = false)).card) + 1) :=
        Finset.sum_le_sum fun f _ => hbound f
    _ = 2 * (∑ f : Fin n → Bool,
          min ((s.filter (fun w => f w = true)).card)
              ((s.filter (fun w => f w = false)).card)) + Fintype.card (Fin n → Bool) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

private lemma minColorSum_card_three {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    4 * minColorSum ({a, b, c} : Finset (Fin n)) = 3 * Fintype.card (Fin n → Bool) := by
  unfold minColorSum
  have hpt : ∀ f : Fin n → Bool,
      min ((({a, b, c} : Finset (Fin n)).filter (fun w => f w = true)).card)
          ((({a, b, c} : Finset (Fin n)).filter (fun w => f w = false)).card) =
      if f a = f b ∧ f b = f c then 0 else 1 := by
    intro f
    have hta : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
    have htb : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
    have ht : (({a, b, c} : Finset (Fin n)).filter (fun w => f w = true)).card =
        (if f a = true then 1 else 0) + (if f b = true then 1 else 0) + (if f c = true then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_insert hta, Finset.sum_insert htb, Finset.sum_singleton, add_assoc]
    have hf : (({a, b, c} : Finset (Fin n)).filter (fun w => f w = false)).card =
        (if f a = false then 1 else 0) + (if f b = false then 1 else 0) + (if f c = false then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_insert hta, Finset.sum_insert htb, Finset.sum_singleton, add_assoc]
    rw [ht, hf]
    cases f a <;> cases f b <;> cases f c <;> decide
  simp_rw [hpt]
  have hsame : 4 * (∑ f : Fin n → Bool, if f a = f b ∧ f b = f c then (1 : ℕ) else 0) =
      Fintype.card (Fin n → Bool) := by
    let flipB : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun f => Function.update f b (!f b)
        invFun := fun f => Function.update f b (!f b)
        left_inv := fun f => by funext x; by_cases hx : x = b <;> simp [Function.update, hx]
        right_inv := fun f => by funext x; by_cases hx : x = b <;> simp [Function.update, hx] }
    let flipC : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun f => Function.update f c (!f c)
        invFun := fun f => Function.update f c (!f c)
        left_inv := fun f => by funext x; by_cases hx : x = c <;> simp [Function.update, hx]
        right_inv := fun f => by funext x; by_cases hx : x = c <;> simp [Function.update, hx] }
    let flipBC : (Fin n → Bool) ≃ (Fin n → Bool) := flipB.trans flipC
    have h1 : (∑ f : Fin n → Bool, if f a = f b ∧ f b = f c then (1 : ℕ) else 0) =
        ∑ f : Fin n → Bool, if flipB f a = flipB f b ∧ flipB f b = flipB f c then (1 : ℕ) else 0 :=
      (Fintype.sum_equiv flipB _ _ (fun _ => rfl)).symm
    have h2 : (∑ f : Fin n → Bool, if f a = f b ∧ f b = f c then (1 : ℕ) else 0) =
        ∑ f : Fin n → Bool, if flipC f a = flipC f b ∧ flipC f b = flipC f c then (1 : ℕ) else 0 :=
      (Fintype.sum_equiv flipC _ _ (fun _ => rfl)).symm
    have h3 : (∑ f : Fin n → Bool, if f a = f b ∧ f b = f c then (1 : ℕ) else 0) =
        ∑ f : Fin n → Bool, if flipBC f a = flipBC f b ∧ flipBC f b = flipBC f c then (1 : ℕ) else 0 :=
      (Fintype.sum_equiv flipBC _ _ (fun _ => rfl)).symm
    have h4 : 4 * (∑ f : Fin n → Bool, if f a = f b ∧ f b = f c then (1 : ℕ) else 0) =
        ∑ f : Fin n → Bool,
          ((if f a = f b ∧ f b = f c then (1 : ℕ) else 0) +
           (if flipB f a = flipB f b ∧ flipB f b = flipB f c then (1 : ℕ) else 0) +
           (if flipC f a = flipC f b ∧ flipC f b = flipC f c then (1 : ℕ) else 0) +
           (if flipBC f a = flipBC f b ∧ flipBC f b = flipBC f c then (1 : ℕ) else 0)) := by
      have : ∀ x : ℕ, 4 * x = x + x + x + x := fun x => by omega
      rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      conv_lhs => lhs; lhs; rhs; rw [h1]
      conv_lhs => lhs; rhs; rw [h2]
      conv_lhs => rhs; rw [h3]
    rw [h4]
    have hsum1 : ∀ f : Fin n → Bool,
        (if f a = f b ∧ f b = f c then (1 : ℕ) else 0) +
        (if flipB f a = flipB f b ∧ flipB f b = flipB f c then (1 : ℕ) else 0) +
        (if flipC f a = flipC f b ∧ flipC f b = flipC f c then (1 : ℕ) else 0) +
        (if flipBC f a = flipBC f b ∧ flipBC f b = flipBC f c then (1 : ℕ) else 0) = 1 := by
      intro f
      have hcb : c ≠ b := hbc.symm
      have hBa : flipB f a = f a := by simp only [flipB, Equiv.coe_fn_mk, Function.update_of_ne hab]
      have hBb : flipB f b = !f b := by simp only [flipB, Equiv.coe_fn_mk, Function.update_self]
      have hBc : flipB f c = f c := by simp only [flipB, Equiv.coe_fn_mk, Function.update_of_ne hcb]
      have hCa : flipC f a = f a := by simp only [flipC, Equiv.coe_fn_mk, Function.update_of_ne hac]
      have hCb : flipC f b = f b := by simp only [flipC, Equiv.coe_fn_mk, Function.update_of_ne hbc]
      have hCc : flipC f c = !f c := by simp only [flipC, Equiv.coe_fn_mk, Function.update_self]
      have hBCa : flipBC f a = f a := by
        simp only [flipBC, Equiv.trans_apply, flipC, flipB, Equiv.coe_fn_mk,
          Function.update_of_ne hac, Function.update_of_ne hab]
      have hBCb : flipBC f b = !f b := by
        simp only [flipBC, Equiv.trans_apply, flipC, flipB, Equiv.coe_fn_mk,
          Function.update_of_ne hbc, Function.update_self]
      have hBCc : flipBC f c = !f c := by
        simp only [flipBC, Equiv.trans_apply, flipC, flipB, Equiv.coe_fn_mk,
          Function.update_self, Function.update_of_ne hcb]
      rw [hBa, hBb, hBc, hCa, hCb, hCc, hBCa, hBCb, hBCc]
      cases f a <;> cases f b <;> cases f c <;> decide
    simp_rw [hsum1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hcomp : (∑ f : Fin n → Bool, if f a = f b ∧ f b = f c then (1 : ℕ) else 0) +
      (∑ f : Fin n → Bool, if f a = f b ∧ f b = f c then (0 : ℕ) else 1) =
      Fintype.card (Fin n → Bool) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ f : Fin n → Bool,
        (if f a = f b ∧ f b = f c then (1 : ℕ) else 0) +
        (if f a = f b ∧ f b = f c then (0 : ℕ) else 1) = 1 := by
      intro f; split_ifs <;> rfl
    simp_rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

private lemma four_mul_minColorSum_le {n : ℕ} (s : Finset (Fin n)) (hs : 3 ≤ s.card) :
    4 * minColorSum s ≤ (2 * s.card - 3) * Fintype.card (Fin n → Bool) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs ⊢
    by_cases ht : 3 ≤ t.card
    · have hih := ih ht
      have hstep := minColorSum_insert_le t a ha
      have h1 : 4 * minColorSum (insert a t) ≤ 4 * minColorSum t + 2 * Fintype.card (Fin n → Bool) := by
        omega
      have h2 : (2 * t.card - 3) + 2 = 2 * (t.card + 1) - 3 := by omega
      calc
        4 * minColorSum (insert a t) ≤ 4 * minColorSum t + 2 * Fintype.card (Fin n → Bool) := h1
        _ ≤ (2 * t.card - 3) * Fintype.card (Fin n → Bool) + 2 * Fintype.card (Fin n → Bool) := by omega
        _ = (2 * (t.card + 1) - 3) * Fintype.card (Fin n → Bool) := by rw [← add_mul, h2]
    · have ht2 : t.card = 2 := by omega
      obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp ht2
      have hab : a ≠ b := fun h => ha (by simp [h])
      have hac : a ≠ c := fun h => ha (by simp [h])
      have h3 := minColorSum_card_three a b c hab hac hbc
      have hcard : ({b, c} : Finset (Fin n)).card = 2 := Finset.card_pair hbc
      rw [hcard]
      omega

private lemma minColorSum_card_five {n : ℕ} (a b c d e : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    16 * minColorSum ({a, b, c, d, e} : Finset (Fin n)) = 25 * Fintype.card (Fin n → Bool) := by
  unfold minColorSum
  let S : Finset (Fin n) := {a, b, c, d, e}
  have hcost : ∀ f : Fin n → Bool,
      min ((S.filter (fun w => f w = true)).card) ((S.filter (fun w => f w = false)).card) =
      min ((if f a = true then 1 else 0) + (if f b = true then 1 else 0) +
           (if f c = true then 1 else 0) + (if f d = true then 1 else 0) +
           (if f e = true then 1 else 0))
          ((if f a = false then 1 else 0) + (if f b = false then 1 else 0) +
           (if f c = false then 1 else 0) + (if f d = false then 1 else 0) +
           (if f e = false then 1 else 0)) := by
    intro f
    have ha' : a ∉ ({b, c, d, e} : Finset (Fin n)) := by simp [hab, hac, had, hae]
    have hb' : b ∉ ({c, d, e} : Finset (Fin n)) := by simp [hbc, hbd, hbe]
    have hc' : c ∉ ({d, e} : Finset (Fin n)) := by simp [hcd, hce]
    have hd' : d ∉ ({e} : Finset (Fin n)) := by simp [hde]
    have ht : (S.filter (fun w => f w = true)).card =
        (if f a = true then 1 else 0) + (if f b = true then 1 else 0) +
        (if f c = true then 1 else 0) + (if f d = true then 1 else 0) +
        (if f e = true then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_insert ha', Finset.sum_insert hb',
          Finset.sum_insert hc', Finset.sum_insert hd', Finset.sum_singleton]
      omega
    have hf : (S.filter (fun w => f w = false)).card =
        (if f a = false then 1 else 0) + (if f b = false then 1 else 0) +
        (if f c = false then 1 else 0) + (if f d = false then 1 else 0) +
        (if f e = false then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_insert ha', Finset.sum_insert hb',
          Finset.sum_insert hc', Finset.sum_insert hd', Finset.sum_singleton]
      omega
    rw [ht, hf]
  let g : (Fin n → Bool) → ℕ := fun f =>
    min ((S.filter (fun w => f w = true)).card) ((S.filter (fun w => f w = false)).card)
  let flip4 : Bool × Bool × Bool × Bool → (Fin n → Bool) ≃ (Fin n → Bool) :=
    fun ⟨x1, x2, x3, x4⟩ =>
      { toFun := fun f u =>
          if u = b then xor (f u) x1
          else if u = c then xor (f u) x2
          else if u = d then xor (f u) x3
          else if u = e then xor (f u) x4
          else f u
        invFun := fun f u =>
          if u = b then xor (f u) x1
          else if u = c then xor (f u) x2
          else if u = d then xor (f u) x3
          else if u = e then xor (f u) x4
          else f u
        left_inv := fun f => by
          funext u
          by_cases h1 : u = b
          · subst h1; simp
          by_cases h2 : u = c
          · subst h2; simp [h1]
          by_cases h3 : u = d
          · subst h3; simp [h1, h2]
          by_cases h4 : u = e
          · subst h4; simp [h1, h2, h3]
          simp [h1, h2, h3, h4]
        right_inv := fun f => by
          funext u
          by_cases h1 : u = b
          · subst h1; simp
          by_cases h2 : u = c
          · subst h2; simp [h1]
          by_cases h3 : u = d
          · subst h3; simp [h1, h2]
          by_cases h4 : u = e
          · subst h4; simp [h1, h2, h3]
          simp [h1, h2, h3, h4] }
  have h16 : 16 * (∑ f : Fin n → Bool, g f) =
      ∑ p : Bool × Bool × Bool × Bool, ∑ f : Fin n → Bool, g (flip4 p f) := by
    have hconst : ∀ p : Bool × Bool × Bool × Bool,
        (∑ f : Fin n → Bool, g (flip4 p f)) = ∑ f : Fin n → Bool, g f :=
      fun p => Fintype.sum_equiv (flip4 p) _ _ (fun _ => rfl)
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  rw [show (∑ f : Fin n → Bool,
      min ((S.filter (fun w => f w = true)).card) ((S.filter (fun w => f w = false)).card)) =
      ∑ f : Fin n → Bool, g f from rfl, h16, Finset.sum_comm]
  have hinner : ∀ f : Fin n → Bool, (∑ p : Bool × Bool × Bool × Bool, g (flip4 p f)) = 25 := by
    intro f
    have heval : ∀ p : Bool × Bool × Bool × Bool,
        g (flip4 p f) =
        min ((if f a = true then 1 else 0) + (if xor (f b) p.1 = true then 1 else 0) +
             (if xor (f c) p.2.1 = true then 1 else 0) + (if xor (f d) p.2.2.1 = true then 1 else 0) +
             (if xor (f e) p.2.2.2 = true then 1 else 0))
            ((if f a = false then 1 else 0) + (if xor (f b) p.1 = false then 1 else 0) +
             (if xor (f c) p.2.1 = false then 1 else 0) + (if xor (f d) p.2.2.1 = false then 1 else 0) +
             (if xor (f e) p.2.2.2 = false then 1 else 0)) := by
      rintro ⟨x1, x2, x3, x4⟩
      change min _ _ = _
      rw [hcost]
      have hba : a ≠ b := hab
      have hca : a ≠ c := hac
      have hda : a ≠ d := had
      have hea : a ≠ e := hae
      have hcb : c ≠ b := hbc.symm
      have hdb : d ≠ b := hbd.symm
      have hdc : d ≠ c := hcd.symm
      have heb : e ≠ b := hbe.symm
      have hec : e ≠ c := hce.symm
      have hed : e ≠ d := hde.symm
      simp only [flip4, Equiv.coe_fn_mk, hba, hca, hda, hea, hcb, hdb, hdc, heb, hec, hed,
        ↓reduceIte]
    simp_rw [heval]
    cases f a <;> cases f b <;> cases f c <;> cases f d <;> cases f e <;> decide
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma sixteen_mul_minColorSum_le {n : ℕ} (s : Finset (Fin n)) (hs : 5 ≤ s.card) :
    16 * minColorSum s ≤ (8 * s.card - 15) * Fintype.card (Fin n → Bool) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs ⊢
    by_cases ht : 5 ≤ t.card
    · have hih := ih ht
      have hstep := minColorSum_insert_le t a ha
      have h1 : 16 * minColorSum (insert a t) ≤ 16 * minColorSum t + 8 * Fintype.card (Fin n → Bool) := by
        omega
      have h2 : (8 * t.card - 15) + 8 = 8 * (t.card + 1) - 15 := by omega
      calc
        16 * minColorSum (insert a t) ≤ 16 * minColorSum t + 8 * Fintype.card (Fin n → Bool) := h1
        _ ≤ (8 * t.card - 15) * Fintype.card (Fin n → Bool) + 8 * Fintype.card (Fin n → Bool) := by omega
        _ = (8 * (t.card + 1) - 15) * Fintype.card (Fin n → Bool) := by rw [← add_mul, h2]
    · have ht4 : t.card = 4 := by omega
      obtain ⟨b, s3, hbs3, rfl, hs3⟩ := Finset.card_eq_succ.mp ht4
      obtain ⟨c, s2, hcs2, rfl, hs2⟩ := Finset.card_eq_succ.mp hs3
      obtain ⟨d, e, hde, rfl⟩ := Finset.card_eq_two.mp hs2
      have hab : a ≠ b := fun h => ha (by simp [h])
      have hac : a ≠ c := fun h => ha (by simp [h])
      have had : a ≠ d := fun h => ha (by simp [h])
      have hae : a ≠ e := fun h => ha (by simp [h])
      have hbc : b ≠ c := fun h => hbs3 (by simp [h])
      have hbd : b ≠ d := fun h => hbs3 (by simp [h])
      have hbe : b ≠ e := fun h => hbs3 (by simp [h])
      have hcd : c ≠ d := fun h => hcs2 (by simp [h])
      have hce : c ≠ e := fun h => hcs2 (by simp [h])
      have h5 := minColorSum_card_five a b c d e hab hac had hae hbc hbd hbe hcd hce hde
      have hcard : (insert b (insert c ({d, e} : Finset (Fin n)))).card = 4 := by
        rw [Finset.card_insert_of_notMem hbs3, Finset.card_insert_of_notMem hcs2, Finset.card_pair hde]
      rw [hcard]
      omega

/-- Random-greedy independent-set cut: if `I` is an independent set of `T` in which every vertex
has degree at least 3, then coloring `V \ I` uniformly at random and greedily extending to `I`
yields a 2-coloring with `4 * monoCost T c + 3 * I.card ≤ 2 * edgeCount T`. -/
theorem exists_monoCost_indep_random_greedy {n : ℕ} (T : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hdeg : ∀ u ∈ I, 3 ≤ T.degree u) :
    ∃ c : Fin n → Bool, 4 * monoCost T c + 3 * I.card ≤ 2 * edgeCount T := by
  let N := Fintype.card (Fin n → Bool)
  have hN : 0 < N := Fintype.card_pos
  -- For each base coloring f, define the greedy extension ext f on I
  let ext : (Fin n → Bool) → (Fin n → Bool) := fun f u =>
    if u ∈ I then
      decide (((T.neighborFinset u).filter (fun w => f w = true)).card ≤
              ((T.neighborFinset u).filter (fun w => f w = false)).card)
    else f u
  -- Bound monoCost T (ext f) pointwise
  have hpt : ∀ f : Fin n → Bool,
      monoCost T (ext f) ≤
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
        ∑ u ∈ I, min (((T.neighborFinset u).filter (fun w => f w = true)).card)
                     (((T.neighborFinset u).filter (fun w => f w = false)).card) := by
    intro f
    have h2 : 2 * monoCost T (ext f) =
        ∑ i : Fin n, ∑ j : Fin n,
          if T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0 := by
      unfold monoCost
      have hlt : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
          (if j < i ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ T.Adj j i ∧ ext f j = ext f i
        · rw [if_pos h, if_pos ⟨h.1, h.2.1.symm, h.2.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩)]
      rw [two_mul]
      conv_lhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : T.Adj i j ∧ ext f i = ext f j
      · have hne : i ≠ j := T.ne_of_adj hadj.1
        rcases lt_or_gt_of_ne hne with h | h
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
      · simp [hadj]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n,
        (if T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
        2 * (∑ u ∈ I, ∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0) := by
      have h1 : ∀ i j : Fin n,
          (if T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
          (if i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
          (if i ∈ I ∧ T.Adj i j ∧ ext f i = f j then (1 : ℕ) else 0) +
          (if j ∈ I ∧ T.Adj j i ∧ ext f j = f i then (1 : ℕ) else 0) := by
        intro i j
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · have hn : ¬ T.Adj i j := hind i hi j hj
          have hn' : ¬ T.Adj j i := fun h => hn h.symm
          simp [hi, hj, hn, hn']
        · have hej : ext f j = f j := if_neg hj
          by_cases hadj : T.Adj i j
          · simp [hi, hj, hadj, hej]
          · simp [hi, hj, hadj]
        · have hei : ext f i = f i := if_neg hi
          by_cases hadj : T.Adj i j
          · by_cases heq : f i = ext f j
            · simp [hi, hj, hadj, hadj.symm, hei, heq]
            · have heq' : ext f j ≠ f i := fun h => heq h.symm
              simp [hi, hj, hadj, hadj.symm, hei, heq, heq']
          · have hn' : ¬ T.Adj j i := fun h => hadj h.symm
            simp [hi, hj, hadj, hn']
        · have hei : ext f i = f i := if_neg hi
          have hej : ext f j = f j := if_neg hj
          simp [hi, hj, hei, hej]
      simp_rw [h1, Finset.sum_add_distrib]
      have hsym : (∑ i : Fin n, ∑ j : Fin n, if j ∈ I ∧ T.Adj j i ∧ ext f j = f i then (1 : ℕ) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j ∧ ext f i = f j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
      rw [hsym]
      have hI : (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j ∧ ext f i = f j then (1 : ℕ) else 0) =
          ∑ u ∈ I, ∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0 := by
        have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ I) = I := by
          ext x; simp
        conv_rhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I <;> simp [hi]
      omega
    have hbase : ∑ i : Fin n, ∑ j : Fin n,
        (if i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
        2 * (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) := by
      have hlt : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
          (if j < i ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ j ∉ I ∧ i ∉ I ∧ T.Adj j i ∧ f j = f i
        · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, h.2.2.2.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.1.symm, h'.2.2.2.2.symm⟩)]
      rw [two_mul]
      conv_rhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j
      · have hne : i ≠ j := T.ne_of_adj h.2.2.1
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · simp [h, hlt', not_lt.mpr (le_of_lt hlt')]
        · simp [h, hgt', not_lt.mpr (le_of_lt hgt')]
      · simp [h]
    have hgreed : ∀ u ∈ I,
        (∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0) =
        min (((T.neighborFinset u).filter (fun w => f w = true)).card)
            (((T.neighborFinset u).filter (fun w => f w = false)).card) := by
      intro u hu
      have heu : ext f u = decide (((T.neighborFinset u).filter (fun w => f w = true)).card ≤
          ((T.neighborFinset u).filter (fun w => f w = false)).card) := if_pos hu
      rw [heu]
      by_cases hle : ((T.neighborFinset u).filter (fun w => f w = true)).card ≤
          ((T.neighborFinset u).filter (fun w => f w = false)).card
      · rw [decide_eq_true hle, min_eq_left hle, Finset.card_eq_sum_ones, Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun w : Fin n => T.Adj u w) = T.neighborFinset u := by
          ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : T.Adj u w <;> cases f w <;> simp [hw]
      · rw [decide_eq_false hle, min_eq_right (le_of_not_ge hle), Finset.card_eq_sum_ones,
            Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun w : Fin n => T.Adj u w) = T.neighborFinset u := by
          ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : T.Adj u w <;> cases f w <;> simp [hw]
    have hsum_greed : (∑ u ∈ I, ∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0) =
        ∑ u ∈ I, min (((T.neighborFinset u).filter (fun w => f w = true)).card)
                     (((T.neighborFinset u).filter (fun w => f w = false)).card) :=
      Finset.sum_congr rfl hgreed
    omega
  -- Now average over all f : Fin n → Bool
  have havg_base : 2 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) * N := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j
    · rw [if_pos hij, one_mul]
      have hne : i ≠ j := ne_of_lt hij.1
      let flipJ : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun f => Function.update f j (!f j)
          invFun := fun f => Function.update f j (!f j)
          left_inv := fun f => by funext x; by_cases hx : x = j <;> simp [Function.update, hx]
          right_inv := fun f => by funext x; by_cases hx : x = j <;> simp [Function.update, hx] }
      have hre : (∑ f : Fin n → Bool, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
          ∑ f : Fin n → Bool, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ flipJ f i = flipJ f j then (1 : ℕ) else 0 :=
        (Fintype.sum_equiv flipJ _ _ (fun _ => rfl)).symm
      rw [two_mul]
      conv_lhs => rhs; rw [hre]
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ f : Fin n → Bool,
          (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
          (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ flipJ f i = flipJ f j then (1 : ℕ) else 0) = 1 := by
        intro f
        cases hfi : f i <;> cases hfj : f j <;> simp [hij, flipJ, Function.update, hne, hfi, hfj]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      rfl
    · rw [if_neg hij, zero_mul]
      have hz : (∑ f : Fin n → Bool, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun f _ => if_neg (fun h => hij ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      rw [hz, mul_zero]
  have havg_I : 4 * (∑ f : Fin n → Bool, ∑ u ∈ I,
      min (((T.neighborFinset u).filter (fun w => f w = true)).card)
          (((T.neighborFinset u).filter (fun w => f w = false)).card)) ≤
      (2 * (∑ u ∈ I, T.degree u) - 3 * I.card) * N := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ u ∈ I, 4 * minColorSum (T.neighborFinset u) ≤ (2 * T.degree u - 3) * N := by
      intro u hu
      have hd : 3 ≤ (T.neighborFinset u).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u hu
      have h4 := four_mul_minColorSum_le (T.neighborFinset u) hd
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h4
      exact h4
    have hsum : ∑ u ∈ I, 4 * minColorSum (T.neighborFinset u) ≤ ∑ u ∈ I, (2 * T.degree u - 3) * N :=
      Finset.sum_le_sum hterm
    have hlin : ∑ u ∈ I, (2 * T.degree u - 3) = 2 * (∑ u ∈ I, T.degree u) - 3 * I.card := by
      have hadd : (∑ u ∈ I, (2 * T.degree u - 3)) + 3 * I.card = 2 * ∑ u ∈ I, T.degree u := by
        have h3 : 3 * I.card = ∑ _u ∈ I, 3 := by simp [mul_comm]
        rw [h3, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have := hdeg u hu; omega
      omega
    calc
      ∑ u ∈ I, 4 * ∑ f : Fin n → Bool,
          min (((T.neighborFinset u).filter (fun w => f w = true)).card)
              (((T.neighborFinset u).filter (fun w => f w = false)).card)
        = ∑ u ∈ I, 4 * minColorSum (T.neighborFinset u) := rfl
      _ ≤ ∑ u ∈ I, (2 * T.degree u - 3) * N := hsum
      _ = (∑ u ∈ I, (2 * T.degree u - 3)) * N := by rw [Finset.sum_mul]
      _ = (2 * (∑ u ∈ I, T.degree u) - 3 * I.card) * N := by rw [hlin]
  -- Relate edgeCount T to base edges + ∑ u ∈ I, T.degree u
  have hedge : (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (∑ u ∈ I, T.degree u) = edgeCount T := by
    have h2e : 2 * edgeCount T = ∑ i : Fin n, ∑ j : Fin n, if T.Adj i j then (1 : ℕ) else 0 := by
      unfold edgeCount
      have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if j < i ∧ T.Adj i j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ T.Adj j i
        · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩)]
      rw [two_mul]
      conv_lhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : T.Adj i j
      · have hne : i ≠ j := T.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with h | h
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
      · simp [hadj]
    have h2b : 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0 := by
      have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if j < i ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ j ∉ I ∧ i ∉ I ∧ T.Adj j i
        · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.symm⟩)]
      rw [two_mul]
      conv_lhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i ∉ I ∧ j ∉ I ∧ T.Adj i j
      · have hne : i ≠ j := T.ne_of_adj h.2.2
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · simp [h, hlt', not_lt.mpr (le_of_lt hlt')]
        · simp [h, hgt', not_lt.mpr (le_of_lt hgt')]
      · simp [h]
    have hpart : ∑ i : Fin n, ∑ j : Fin n, (if T.Adj i j then (1 : ℕ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
        2 * (∑ u ∈ I, T.degree u) := by
      have h1 : ∀ i j : Fin n,
          (if T.Adj i j then (1 : ℕ) else 0) =
          (if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
          (if i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) +
          (if j ∈ I ∧ T.Adj j i then (1 : ℕ) else 0) := by
        intro i j
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · have hn : ¬ T.Adj i j := hind i hi j hj
          have hn' : ¬ T.Adj j i := fun h => hn h.symm
          simp [hi, hj, hn, hn']
        · by_cases hadj : T.Adj i j <;> simp [hi, hj, hadj]
        · by_cases hadj : T.Adj i j
          · simp [hi, hj, hadj, hadj.symm]
          · have hn' : ¬ T.Adj j i := fun h => hadj h.symm
            simp [hi, hj, hadj, hn']
        · simp [hi, hj]
      simp_rw [h1, Finset.sum_add_distrib]
      have hsym : (∑ i : Fin n, ∑ j : Fin n, if j ∈ I ∧ T.Adj j i then (1 : ℕ) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
      rw [hsym]
      have hI : (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ u ∈ I, T.degree u := by
        have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ I) = I := by ext x; simp
        conv_rhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I
        · simp only [hi, true_and, if_pos]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
              show T.neighborFinset i = Finset.univ.filter (fun j => T.Adj i j) by
                ext j; simp [SimpleGraph.mem_neighborFinset],
              Finset.sum_filter]
        · simp [hi]
      omega
    omega
  -- Combine into total sum bound
  have hsum_total : ∑ f : Fin n → Bool, (4 * monoCost T (ext f) + 3 * I.card) ≤
      (2 * edgeCount T) * N := by
    have h1 : ∑ f : Fin n → Bool, 4 * monoCost T (ext f) ≤
        4 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
        4 * (∑ f : Fin n → Bool, ∑ u ∈ I,
          min (((T.neighborFinset u).filter (fun w => f w = true)).card)
              (((T.neighborFinset u).filter (fun w => f w = false)).card)) := by
      rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun f _ => hpt f)
    have hge : 3 * I.card ≤ 2 * ∑ u ∈ I, T.degree u := by
      calc 3 * I.card = ∑ _u ∈ I, 3 := by simp [mul_comm]
        _ ≤ ∑ u ∈ I, 2 * T.degree u := Finset.sum_le_sum fun u hu => by have := hdeg u hu; omega
        _ = 2 * ∑ u ∈ I, T.degree u := by rw [← Finset.mul_sum]
    have h2 : ∑ f : Fin n → Bool, (4 * monoCost T (ext f) + 3 * I.card) =
        (∑ f : Fin n → Bool, 4 * monoCost T (ext f)) + (3 * I.card) * N := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h2]
    have h3 : 4 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
        (2 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0)) * N := by
      have : 4 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
          2 * (2 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) := by ring
      rw [this, havg_base, mul_assoc]
    have h4 : (2 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0)) * N +
        (2 * (∑ u ∈ I, T.degree u) - 3 * I.card) * N + (3 * I.card) * N =
        (2 * edgeCount T) * N := by
      rw [← add_mul, ← add_mul]
      congr 1
      omega
    omega
  -- By pigeonhole, some f satisfies 4 * monoCost T (ext f) + 3 * I.card ≤ 2 * edgeCount T
  by_contra hcontra
  push Not at hcontra
  have hlt : (2 * edgeCount T) * N < ∑ f : Fin n → Bool, (4 * monoCost T (ext f) + 3 * I.card) := by
    calc (2 * edgeCount T) * N = ∑ _f : Fin n → Bool, (2 * edgeCount T) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ < ∑ f : Fin n → Bool, (4 * monoCost T (ext f) + 3 * I.card) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hcontra (ext f))
  omega

/-- Refined random-greedy independent-set cut: if `I` is an independent set of `T` in which every
vertex has degree at least 3, then coloring `V \ I` uniformly at random and greedily extending to
`I` yields a 2-coloring with
`16 * monoCost T c + 15 * #{u ∈ I | 5 ≤ T.degree u} + 12 * #{u ∈ I | T.degree u < 5} ≤ 8 * edgeCount T`. -/
theorem exists_monoCost_indep_random_greedy_deg5 {n : ℕ} (T : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hdeg : ∀ u ∈ I, 3 ≤ T.degree u) :
    ∃ c : Fin n → Bool,
      16 * monoCost T c +
        15 * (I.filter (fun u => 5 ≤ T.degree u)).card +
        12 * (I.filter (fun u => T.degree u < 5)).card ≤ 8 * edgeCount T := by
  let N := Fintype.card (Fin n → Bool)
  let I5 := I.filter (fun u => 5 ≤ T.degree u)
  let I3 := I.filter (fun u => T.degree u < 5)
  let wgt : Fin n → ℕ := fun u => if 5 ≤ T.degree u then 15 else 12
  have hwgt_sum : ∑ u ∈ I, wgt u = 15 * I5.card + 12 * I3.card := by
    have hsplit : ∑ u ∈ I, wgt u =
        (∑ u ∈ I, if 5 ≤ T.degree u then (15 : ℕ) else 0) +
        (∑ u ∈ I, if T.degree u < 5 then (12 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h5 : 5 ≤ T.degree u
      · have hlt : ¬ T.degree u < 5 := by omega
        simp [wgt, h5, hlt]
      · have hlt : T.degree u < 5 := by omega
        simp [wgt, h5, hlt]
    rw [hsplit]
    have h1 : (∑ u ∈ I, if 5 ≤ T.degree u then (15 : ℕ) else 0) = 15 * I5.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ u ∈ I, if T.degree u < 5 then (12 : ℕ) else 0) = 12 * I3.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2]
  let ext : (Fin n → Bool) → (Fin n → Bool) := fun f u =>
    if u ∈ I then
      decide (((T.neighborFinset u).filter (fun w => f w = true)).card ≤
              ((T.neighborFinset u).filter (fun w => f w = false)).card)
    else f u
  have hpt : ∀ f : Fin n → Bool,
      monoCost T (ext f) ≤
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
        ∑ u ∈ I, min (((T.neighborFinset u).filter (fun w => f w = true)).card)
                     (((T.neighborFinset u).filter (fun w => f w = false)).card) := by
    intro f
    have h2 : 2 * monoCost T (ext f) =
        ∑ i : Fin n, ∑ j : Fin n,
          if T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0 := by
      unfold monoCost
      have hlt : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
          (if j < i ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ T.Adj j i ∧ ext f j = ext f i
        · rw [if_pos h, if_pos ⟨h.1, h.2.1.symm, h.2.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩)]
      rw [two_mul]
      conv_lhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : T.Adj i j ∧ ext f i = ext f j
      · have hne : i ≠ j := T.ne_of_adj hadj.1
        rcases lt_or_gt_of_ne hne with h | h
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
      · simp [hadj]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n,
        (if T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
        2 * (∑ u ∈ I, ∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0) := by
      have h1 : ∀ i j : Fin n,
          (if T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
          (if i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
          (if i ∈ I ∧ T.Adj i j ∧ ext f i = f j then (1 : ℕ) else 0) +
          (if j ∈ I ∧ T.Adj j i ∧ ext f j = f i then (1 : ℕ) else 0) := by
        intro i j
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · have hn : ¬ T.Adj i j := hind i hi j hj
          have hn' : ¬ T.Adj j i := fun h => hn h.symm
          simp [hi, hj, hn, hn']
        · have hej : ext f j = f j := if_neg hj
          by_cases hadj : T.Adj i j
          · simp [hi, hj, hadj, hej]
          · simp [hi, hj, hadj]
        · have hei : ext f i = f i := if_neg hi
          by_cases hadj : T.Adj i j
          · by_cases heq : f i = ext f j
            · simp [hi, hj, hadj, hadj.symm, hei, heq]
            · have heq' : ext f j ≠ f i := fun h => heq h.symm
              simp [hi, hj, hadj, hadj.symm, hei, heq, heq']
          · have hn' : ¬ T.Adj j i := fun h => hadj h.symm
            simp [hi, hj, hadj, hn']
        · have hei : ext f i = f i := if_neg hi
          have hej : ext f j = f j := if_neg hj
          simp [hi, hj, hei, hej]
      simp_rw [h1, Finset.sum_add_distrib]
      have hsym : (∑ i : Fin n, ∑ j : Fin n, if j ∈ I ∧ T.Adj j i ∧ ext f j = f i then (1 : ℕ) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j ∧ ext f i = f j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
      rw [hsym]
      have hI : (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j ∧ ext f i = f j then (1 : ℕ) else 0) =
          ∑ u ∈ I, ∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0 := by
        have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ I) = I := by ext x; simp
        conv_rhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I <;> simp [hi]
      omega
    have hbase : ∑ i : Fin n, ∑ j : Fin n,
        (if i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
        2 * (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) := by
      have hlt : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
          (if j < i ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ j ∉ I ∧ i ∉ I ∧ T.Adj j i ∧ f j = f i
        · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, h.2.2.2.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.1.symm, h'.2.2.2.2.symm⟩)]
      rw [two_mul]
      conv_rhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j
      · have hne : i ≠ j := T.ne_of_adj h.2.2.1
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · simp [h, hlt', not_lt.mpr (le_of_lt hlt')]
        · simp [h, hgt', not_lt.mpr (le_of_lt hgt')]
      · simp [h]
    have hgreed : ∀ u ∈ I,
        (∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0) =
        min (((T.neighborFinset u).filter (fun w => f w = true)).card)
            (((T.neighborFinset u).filter (fun w => f w = false)).card) := by
      intro u hu
      have heu : ext f u = decide (((T.neighborFinset u).filter (fun w => f w = true)).card ≤
          ((T.neighborFinset u).filter (fun w => f w = false)).card) := if_pos hu
      rw [heu]
      by_cases hle : ((T.neighborFinset u).filter (fun w => f w = true)).card ≤
          ((T.neighborFinset u).filter (fun w => f w = false)).card
      · rw [decide_eq_true hle, min_eq_left hle, Finset.card_eq_sum_ones, Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun w : Fin n => T.Adj u w) = T.neighborFinset u := by
          ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : T.Adj u w <;> cases f w <;> simp [hw]
      · rw [decide_eq_false hle, min_eq_right (le_of_not_ge hle), Finset.card_eq_sum_ones,
            Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun w : Fin n => T.Adj u w) = T.neighborFinset u := by
          ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : T.Adj u w <;> cases f w <;> simp [hw]
    have hsum_greed : (∑ u ∈ I, ∑ w : Fin n, if T.Adj u w ∧ ext f u = f w then (1 : ℕ) else 0) =
        ∑ u ∈ I, min (((T.neighborFinset u).filter (fun w => f w = true)).card)
                     (((T.neighborFinset u).filter (fun w => f w = false)).card) :=
      Finset.sum_congr rfl hgreed
    omega
  have havg_base : 2 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) * N := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j
    · rw [if_pos hij, one_mul]
      have hne : i ≠ j := ne_of_lt hij.1
      let flipJ : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun f => Function.update f j (!f j)
          invFun := fun f => Function.update f j (!f j)
          left_inv := fun f => by funext x; by_cases hx : x = j <;> simp [Function.update, hx]
          right_inv := fun f => by funext x; by_cases hx : x = j <;> simp [Function.update, hx] }
      have hre : (∑ f : Fin n → Bool, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
          ∑ f : Fin n → Bool, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ flipJ f i = flipJ f j then (1 : ℕ) else 0 :=
        (Fintype.sum_equiv flipJ _ _ (fun _ => rfl)).symm
      rw [two_mul]
      conv_lhs => rhs; rw [hre]
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ f : Fin n → Bool,
          (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
          (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ flipJ f i = flipJ f j then (1 : ℕ) else 0) = 1 := by
        intro f
        cases hfi : f i <;> cases hfj : f j <;> simp [hij, flipJ, Function.update, hne, hfi, hfj]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      rfl
    · rw [if_neg hij, zero_mul]
      have hz : (∑ f : Fin n → Bool, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun f _ => if_neg (fun h => hij ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      rw [hz, mul_zero]
  have havg_I : 16 * (∑ f : Fin n → Bool, ∑ u ∈ I,
      min (((T.neighborFinset u).filter (fun w => f w = true)).card)
          (((T.neighborFinset u).filter (fun w => f w = false)).card)) ≤
      (8 * (∑ u ∈ I, T.degree u) - ∑ u ∈ I, wgt u) * N := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ u ∈ I, 16 * minColorSum (T.neighborFinset u) ≤ (8 * T.degree u - wgt u) * N := by
      intro u hu
      by_cases h5 : 5 ≤ T.degree u
      · have hd : 5 ≤ (T.neighborFinset u).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h5
        have h16 := sixteen_mul_minColorSum_le (T.neighborFinset u) hd
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h16
        simp only [wgt, h5, ↓reduceIte]
        exact h16
      · have hd : 3 ≤ (T.neighborFinset u).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u hu
        have h4 := four_mul_minColorSum_le (T.neighborFinset u) hd
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h4
        have h16 : 16 * minColorSum (T.neighborFinset u) ≤ (8 * T.degree u - 12) * N := by
          have : 4 * (2 * T.degree u - 3) = 8 * T.degree u - 12 := by have := hdeg u hu; omega
          calc 16 * minColorSum (T.neighborFinset u) = 4 * (4 * minColorSum (T.neighborFinset u)) := by ring
            _ ≤ 4 * ((2 * T.degree u - 3) * N) := Nat.mul_le_mul_left 4 h4
            _ = (4 * (2 * T.degree u - 3)) * N := by ring
            _ = (8 * T.degree u - 12) * N := by rw [this]
        simpa [wgt, h5] using h16
    have hsum : ∑ u ∈ I, 16 * minColorSum (T.neighborFinset u) ≤ ∑ u ∈ I, (8 * T.degree u - wgt u) * N :=
      Finset.sum_le_sum hterm
    have hlin : ∑ u ∈ I, (8 * T.degree u - wgt u) = 8 * (∑ u ∈ I, T.degree u) - ∑ u ∈ I, wgt u := by
      have hadd : (∑ u ∈ I, (8 * T.degree u - wgt u)) + ∑ u ∈ I, wgt u = 8 * ∑ u ∈ I, T.degree u := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have := hdeg u hu
        by_cases h5 : 5 ≤ T.degree u <;> simp [wgt, h5] <;> omega
      omega
    calc
      ∑ u ∈ I, 16 * ∑ f : Fin n → Bool,
          min (((T.neighborFinset u).filter (fun w => f w = true)).card)
              (((T.neighborFinset u).filter (fun w => f w = false)).card)
        = ∑ u ∈ I, 16 * minColorSum (T.neighborFinset u) := rfl
      _ ≤ ∑ u ∈ I, (8 * T.degree u - wgt u) * N := hsum
      _ = (∑ u ∈ I, (8 * T.degree u - wgt u)) * N := by rw [Finset.sum_mul]
      _ = (8 * (∑ u ∈ I, T.degree u) - ∑ u ∈ I, wgt u) * N := by rw [hlin]
  have hedge : (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (∑ u ∈ I, T.degree u) = edgeCount T := by
    have h2e : 2 * edgeCount T = ∑ i : Fin n, ∑ j : Fin n, if T.Adj i j then (1 : ℕ) else 0 := by
      unfold edgeCount
      have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if j < i ∧ T.Adj i j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ T.Adj j i
        · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩)]
      rw [two_mul]
      conv_lhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : T.Adj i j
      · have hne : i ≠ j := T.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with h | h
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
        · simp [hadj, h, not_lt.mpr (le_of_lt h)]
      · simp [hadj]
    have h2b : 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0 := by
      have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if j < i ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i ∧ j ∉ I ∧ i ∉ I ∧ T.Adj j i
        · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.symm⟩)]
      rw [two_mul]
      conv_lhs => rhs; rw [hlt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i ∉ I ∧ j ∉ I ∧ T.Adj i j
      · have hne : i ≠ j := T.ne_of_adj h.2.2
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · simp [h, hlt', not_lt.mpr (le_of_lt hlt')]
        · simp [h, hgt', not_lt.mpr (le_of_lt hgt')]
      · simp [h]
    have hpart : ∑ i : Fin n, ∑ j : Fin n, (if T.Adj i j then (1 : ℕ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
        2 * (∑ u ∈ I, T.degree u) := by
      have h1 : ∀ i j : Fin n,
          (if T.Adj i j then (1 : ℕ) else 0) =
          (if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
          (if i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) +
          (if j ∈ I ∧ T.Adj j i then (1 : ℕ) else 0) := by
        intro i j
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · have hn : ¬ T.Adj i j := hind i hi j hj
          have hn' : ¬ T.Adj j i := fun h => hn h.symm
          simp [hi, hj, hn, hn']
        · by_cases hadj : T.Adj i j <;> simp [hi, hj, hadj]
        · by_cases hadj : T.Adj i j
          · simp [hi, hj, hadj, hadj.symm]
          · have hn' : ¬ T.Adj j i := fun h => hadj h.symm
            simp [hi, hj, hadj, hn']
        · simp [hi, hj]
      simp_rw [h1, Finset.sum_add_distrib]
      have hsym : (∑ i : Fin n, ∑ j : Fin n, if j ∈ I ∧ T.Adj j i then (1 : ℕ) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
      rw [hsym]
      have hI : (∑ i : Fin n, ∑ j : Fin n, if i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) =
          ∑ u ∈ I, T.degree u := by
        have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ I) = I := by ext x; simp
        conv_rhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I
        · simp only [hi, true_and, if_pos]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
              show T.neighborFinset i = Finset.univ.filter (fun j => T.Adj i j) by
                ext j; simp [SimpleGraph.mem_neighborFinset],
              Finset.sum_filter]
        · simp [hi]
      omega
    omega
  have hge : ∑ u ∈ I, wgt u ≤ 8 * ∑ u ∈ I, T.degree u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have := hdeg u hu
    by_cases h5 : 5 ≤ T.degree u <;> simp [wgt, h5] <;> omega
  have hsum_total : ∑ f : Fin n → Bool, (16 * monoCost T (ext f) + ∑ u ∈ I, wgt u) ≤
      (8 * edgeCount T) * N := by
    have h1 : ∑ f : Fin n → Bool, 16 * monoCost T (ext f) ≤
        16 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) +
        16 * (∑ f : Fin n → Bool, ∑ u ∈ I,
          min (((T.neighborFinset u).filter (fun w => f w = true)).card)
              (((T.neighborFinset u).filter (fun w => f w = false)).card)) := by
      rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact Nat.mul_le_mul_left 16 (Finset.sum_le_sum fun f _ => hpt f)
    have h2 : ∑ f : Fin n → Bool, (16 * monoCost T (ext f) + ∑ u ∈ I, wgt u) =
        (∑ f : Fin n → Bool, 16 * monoCost T (ext f)) + (∑ u ∈ I, wgt u) * N := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h2]
    have h3 : 16 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
        (8 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0)) * N := by
      have : 16 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
          8 * (2 * (∑ f : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) := by ring
      rw [this, havg_base, mul_assoc]
    have h4 : (8 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0)) * N +
        (8 * (∑ u ∈ I, T.degree u) - ∑ u ∈ I, wgt u) * N + (∑ u ∈ I, wgt u) * N =
        (8 * edgeCount T) * N := by
      rw [← add_mul, ← add_mul]
      congr 1
      omega
    omega
  by_contra hcontra
  push Not at hcontra
  have hlt : (8 * edgeCount T) * N < ∑ f : Fin n → Bool, (16 * monoCost T (ext f) + ∑ u ∈ I, wgt u) := by
    calc (8 * edgeCount T) * N = ∑ _f : Fin n → Bool, (8 * edgeCount T) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ < ∑ f : Fin n → Bool, (16 * monoCost T (ext f) + ∑ u ∈ I, wgt u) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => by
            rw [hwgt_sum]
            have := hcontra (ext f)
            dsimp only [I5, I3]
            omega)
  omega

/-- Elementary triangle-free Ramsey bound: in any triangle-free graph `T` on `Fin n`, every vertex
subset `S` of size at least `k * (k + 1) / 2` contains an independent set of size `k`.
In particular, on `Fin 23` (`21 = 6 * 7 / 2 ≤ 23`), every triangle-free graph has `α(T) ≥ 6`. -/
theorem exists_indep_of_triangle_free {n : ℕ} (T : SimpleGraph (Fin n)) (htri : T.CliqueFree 3) :
    ∀ (k : ℕ) (S : Finset (Fin n)), k * (k + 1) / 2 ≤ S.card →
      ∃ I : Finset (Fin n), I ⊆ S ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ I.card = k := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨∅, Finset.empty_subset S, by simp, rfl⟩
  | succ k ih =>
    intro S hS
    have hpos : 0 < S.card := by
      have : 2 ≤ (k + 1) * (k + 1 + 1) := by nlinarith
      omega
    by_cases hdeg : ∃ u ∈ S, k + 1 ≤ (S.filter (fun w => T.Adj u w)).card
    · obtain ⟨u, _, hu⟩ := hdeg
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hu
      refine ⟨I, hIsub.trans (Finset.filter_subset _ S), ?_, hIcard⟩
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp (hIsub hx)).2
      have hy' := (Finset.mem_filter.mp (hIsub hy)).2
      exact htri {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx', hy', hxy⟩)
    · push Not at hdeg
      obtain ⟨u, huS⟩ := Finset.card_pos.mp hpos
      let S' := (S.erase u).filter (fun w => ¬ T.Adj u w)
      have hS'_card : k * (k + 1) / 2 ≤ S'.card := by
        have hpart : S'.card + ((S.erase u).filter (fun w => T.Adj u w)).card = (S.erase u).card := by
          rw [add_comm]
          exact Finset.card_filter_add_card_filter_not (s := S.erase u) (p := fun w => T.Adj u w)
        have hle : ((S.erase u).filter (fun w => T.Adj u w)).card ≤ (S.filter (fun w => T.Adj u w)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset u S))
        have hlt := hdeg u huS
        have herase : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem huS
        have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        have htri_num : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 1 + 1) / 2 := by
          rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
        omega
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih S' hS'_card
      have hu_not : u ∉ I' := fun huI => (Finset.mem_erase.mp (Finset.mem_filter.mp (hI'sub huI)).1).1 rfl
      refine ⟨insert u I', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huS
        · exact Finset.erase_subset u S (Finset.mem_filter.mp (hI'sub hx')).1
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact T.loopless.irrefl _
        · exact (Finset.mem_filter.mp (hI'sub hy')).2
        · exact fun h => (Finset.mem_filter.mp (hI'sub hx')).2 h.symm
        · exact hI'ind x hx' y hy'
      · rw [Finset.card_insert_of_notMem hu_not, hI'card]

/-- Single-vertex flip from an independent-set cut: if `I` is an independent set of `T` and
`w ∉ I`, then coloring `insert w I` `true` and its complement `false` yields a 2-coloring with
`monoCost T c + d_{V \ I}(w) = e(V \ I) + d_I(w)`. -/
theorem exists_monoCost_indep_flip {n : ℕ} (T : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (w : Fin n) (hw : w ∉ I) :
    ∃ c : Fin n → Bool,
      monoCost T c + ((T.neighborFinset w).filter (fun u => u ∉ I)).card =
        (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
        ((T.neighborFinset w).filter (fun u => u ∈ I)).card := by
  let c : Fin n → Bool := fun u => decide (u ∈ I ∨ u = w)
  refine ⟨c, ?_⟩
  have h2mono : 2 * monoCost T c =
      ∑ i : Fin n, ∑ j : Fin n, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
    unfold monoCost
    have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j < i ∧ T.Adj j i ∧ c j = c i
      · rw [if_pos h, if_pos ⟨h.1, h.2.1.symm, h.2.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩)]
    rw [two_mul]
    conv_lhs => rhs; rw [hlt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : T.Adj i j ∧ c i = c j
    · have hne : i ≠ j := T.ne_of_adj hadj.1
      rcases lt_or_gt_of_ne hne with h | h
      · simp [hadj, h, not_lt.mpr (le_of_lt h)]
      · simp [hadj, h, not_lt.mpr (le_of_lt h)]
    · simp [hadj]
  have h2comp : 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0 := by
    have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j < i ∧ j ∉ I ∧ i ∉ I ∧ T.Adj j i
      · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.symm⟩)]
    rw [two_mul]
    conv_lhs => rhs; rw [hlt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ∉ I ∧ j ∉ I ∧ T.Adj i j
    · have hne : i ≠ j := T.ne_of_adj h.2.2
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · simp [h, hlt', not_lt.mpr (le_of_lt hlt')]
      · simp [h, hgt', not_lt.mpr (le_of_lt hgt')]
    · simp [h]
  have hpt : ∀ i j : Fin n,
      (if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      (if i = w ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (if j = w ∧ i ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
      (if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (if i = w ∧ j ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (if j = w ∧ i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) := by
    intro i j
    by_cases hadj : T.Adj i j
    · have hne : i ≠ j := T.ne_of_adj hadj
      by_cases hiw : i = w
      · subst hiw
        have hjw : j ≠ i := hne.symm
        by_cases hjI : j ∈ I <;> simp [c, hadj, hw, hjw, hjI]
      · by_cases hjw : j = w
        · subst hjw
          by_cases hiI : i ∈ I <;> simp [c, hadj, hw, hiw, hiI]
        · by_cases hiI : i ∈ I <;> by_cases hjI : j ∈ I
          · exact absurd hadj (hind i hiI j hjI)
          · simp [c, hadj, hiw, hjw, hiI, hjI]
          · simp [c, hadj, hiw, hjw, hiI, hjI]
          · simp [c, hadj, hiw, hjw, hiI, hjI]
    · simp [hadj]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i = w ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j = w ∧ i ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i = w ∧ j ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j = w ∧ i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
  have hdn1 : (∑ i : Fin n, ∑ j : Fin n, if i = w ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
      ((T.neighborFinset w).filter (fun u => u ∉ I)).card := by
    rw [Finset.sum_eq_single w]
    · rw [Finset.card_filter,
          show T.neighborFinset w = Finset.univ.filter (fun u => T.Adj w u) by
            ext u; simp [SimpleGraph.mem_neighborFinset],
          Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : T.Adj w j <;> by_cases h2 : j ∉ I <;> simp [h1, h2]
    · intro i _ hiw; exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hiw h.1)
    · intro h; exact absurd (Finset.mem_univ w) h
  have hdn2 : (∑ i : Fin n, ∑ j : Fin n, if j = w ∧ i ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) =
      ((T.neighborFinset w).filter (fun u => u ∉ I)).card := by
    rw [Finset.sum_comm, ← hdn1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [T.adj_comm]
  have hdi1 : (∑ i : Fin n, ∑ j : Fin n, if i = w ∧ j ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) =
      ((T.neighborFinset w).filter (fun u => u ∈ I)).card := by
    rw [Finset.sum_eq_single w]
    · rw [Finset.card_filter,
          show T.neighborFinset w = Finset.univ.filter (fun u => T.Adj w u) by
            ext u; simp [SimpleGraph.mem_neighborFinset],
          Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : T.Adj w j <;> by_cases h2 : j ∈ I <;> simp [h1, h2]
    · intro i _ hiw; exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hiw h.1)
    · intro h; exact absurd (Finset.mem_univ w) h
  have hdi2 : (∑ i : Fin n, ∑ j : Fin n, if j = w ∧ i ∈ I ∧ T.Adj i j then (1 : ℕ) else 0) =
      ((T.neighborFinset w).filter (fun u => u ∈ I)).card := by
    rw [Finset.sum_comm, ← hdi1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [T.adj_comm]
  omega

/-- General two-independent-set cut: for any two disjoint independent sets `I, J` of `T`,
coloring `I` `true`, `J` `false`, and `V \ (I ∪ J)` uniformly at random yields a 2-coloring with
`2 * monoCost T c + e(I, J) ≤ edgeCount T`. -/
theorem exists_monoCost_two_indep_cut {n : ℕ} (T : SimpleGraph (Fin n))
    (I J : Finset (Fin n)) (hdisj : Disjoint I J)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ T.Adj x y) :
    ∃ c : Fin n → Bool,
      2 * monoCost T c +
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I)) then (1 : ℕ) else 0) ≤
        edgeCount T := by
  let N := Fintype.card (Fin n → Bool)
  let ext : (Fin n → Bool) → (Fin n → Bool) := fun f u =>
    if u ∈ I then true else if u ∈ J then false else f u
  have hsum : ∑ f : Fin n → Bool, 2 * monoCost T (ext f) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ T.Adj i j ∧ ¬ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I)) then (1 : ℕ) else 0) * N := by
    unfold monoCost
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j ∧ T.Adj i j
    · by_cases hcross : (i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I)
      · rw [if_neg (by tauto), zero_mul]
        refine Finset.sum_eq_zero fun f _ => ?_
        have hne : ext f i ≠ ext f j := by
          rcases hcross with ⟨hiI, hjJ⟩ | ⟨hiJ, hjI⟩
          · have hjI : j ∉ I := Finset.disjoint_right.mp hdisj hjJ
            simp [ext, hiI, hjI, hjJ]
          · have hiI : i ∉ I := Finset.disjoint_right.mp hdisj hiJ
            simp [ext, hiI, hiJ, hjI]
        simp [hij, hne]
      · rw [if_pos ⟨hij.1, hij.2, hcross⟩, one_mul]
        have hnotIJ : (i ∉ I ∧ i ∉ J) ∨ (j ∉ I ∧ j ∉ J) := by
          by_contra hno
          push Not at hno
          by_cases hiI : i ∈ I
          · by_cases hjI : j ∈ I
            · exact hI i hiI j hjI hij.2
            · exact hcross (Or.inl ⟨hiI, hno.2 hjI⟩)
          · have hiJ : i ∈ J := hno.1 hiI
            by_cases hjI : j ∈ I
            · exact hcross (Or.inr ⟨hiJ, hjI⟩)
            · exact hJ i hiJ j (hno.2 hjI) hij.2
        have hne_ij : i ≠ j := ne_of_lt hij.1
        rcases hnotIJ with ⟨hiI, hiJ⟩ | ⟨hjI, hjJ⟩
        · let flipI : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun f => Function.update f i (!f i)
              invFun := fun f => Function.update f i (!f i)
              left_inv := fun f => by funext x; by_cases hx : x = i <;> simp [Function.update, hx]
              right_inv := fun f => by funext x; by_cases hx : x = i <;> simp [Function.update, hx] }
          have hre : (∑ f : Fin n → Bool, if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
              ∑ f : Fin n → Bool, if i < j ∧ T.Adj i j ∧ ext (flipI f) i = ext (flipI f) j then (1 : ℕ) else 0 :=
            (Fintype.sum_equiv flipI _ _ (fun _ => rfl)).symm
          have h2 : ∑ f : Fin n → Bool, 2 * (if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
              ∑ f : Fin n → Bool,
                ((if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) +
                 (if i < j ∧ T.Adj i j ∧ ext (flipI f) i = ext (flipI f) j then (1 : ℕ) else 0)) := by
            rw [← Finset.mul_sum, two_mul, Finset.sum_add_distrib]
            conv_lhs => rhs; rw [hre]
          rw [h2]
          have h1 : ∀ f : Fin n → Bool,
              (if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) +
              (if i < j ∧ T.Adj i j ∧ ext (flipI f) i = ext (flipI f) j then (1 : ℕ) else 0) = 1 := by
            intro f
            have hei : ext f i = f i := by simp [ext, hiI, hiJ]
            have hei' : ext (flipI f) i = !f i := by simp [ext, hiI, hiJ, flipI]
            have hej' : ext (flipI f) j = ext f j := by
              simp only [ext, flipI, Equiv.coe_fn_mk, Function.update_of_ne hne_ij.symm]
            rw [hei, hei', hej']
            cases f i <;> cases ext f j <;> simp [hij]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          rfl
        · let flipJ : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun f => Function.update f j (!f j)
              invFun := fun f => Function.update f j (!f j)
              left_inv := fun f => by funext x; by_cases hx : x = j <;> simp [Function.update, hx]
              right_inv := fun f => by funext x; by_cases hx : x = j <;> simp [Function.update, hx] }
          have hre : (∑ f : Fin n → Bool, if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
              ∑ f : Fin n → Bool, if i < j ∧ T.Adj i j ∧ ext (flipJ f) i = ext (flipJ f) j then (1 : ℕ) else 0 :=
            (Fintype.sum_equiv flipJ _ _ (fun _ => rfl)).symm
          have h2 : ∑ f : Fin n → Bool, 2 * (if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) =
              ∑ f : Fin n → Bool,
                ((if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) +
                 (if i < j ∧ T.Adj i j ∧ ext (flipJ f) i = ext (flipJ f) j then (1 : ℕ) else 0)) := by
            rw [← Finset.mul_sum, two_mul, Finset.sum_add_distrib]
            conv_lhs => rhs; rw [hre]
          rw [h2]
          have h1 : ∀ f : Fin n → Bool,
              (if i < j ∧ T.Adj i j ∧ ext f i = ext f j then (1 : ℕ) else 0) +
              (if i < j ∧ T.Adj i j ∧ ext (flipJ f) i = ext (flipJ f) j then (1 : ℕ) else 0) = 1 := by
            intro f
            have hej : ext f j = f j := by simp [ext, hjI, hjJ]
            have hej' : ext (flipJ f) j = !f j := by simp [ext, hjI, hjJ, flipJ]
            have hei' : ext (flipJ f) i = ext f i := by
              simp only [ext, flipJ, Equiv.coe_fn_mk, Function.update_of_ne hne_ij]
            rw [hej, hej', hei']
            cases ext f i <;> cases f j <;> simp [hij]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          rfl
    · rw [if_neg (by tauto), zero_mul]
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [if_neg (by tauto), mul_zero]
  have hpart : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ T.Adj i j ∧ ¬ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I)) then (1 : ℕ) else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I)) then (1 : ℕ) else 0) =
      edgeCount T := by
    unfold edgeCount
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j ∧ T.Adj i j
    · by_cases h2 : (i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I) <;> simp [h1, h2]
    · rw [if_neg (by tauto), if_neg (by tauto), if_neg h1]
  by_contra hcontra
  push Not at hcontra
  have hlt : (edgeCount T) * N <
      ∑ f : Fin n → Bool, (2 * monoCost T (ext f) +
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I)) then (1 : ℕ) else 0)) := by
    calc (edgeCount T) * N = ∑ _f : Fin n → Bool, edgeCount T := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ < ∑ f : Fin n → Bool, (2 * monoCost T (ext f) +
            (∑ i : Fin n, ∑ j : Fin n,
              if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I)) then (1 : ℕ) else 0)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hcontra (ext f))
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm N,
      ← add_mul, hpart] at hlt
  omega

/-- Two-independent-set majority cut: for any two disjoint independent sets `I, J` of `T`,
coloring `I` `true`, `J` `false`, and every `w ∉ I ∪ J` with the minority color among its
neighbors in `I ∪ J` yields a 2-coloring with
`monoCost T c ≤ (∑ w ∉ I ∪ J, min(d_I(w), d_J(w))) + e(V \ (I ∪ J))`. -/
theorem exists_monoCost_two_indep_majority {n : ℕ} (T : SimpleGraph (Fin n))
    (I J : Finset (Fin n)) (hdisj : Disjoint I J)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ T.Adj x y) :
    ∃ c : Fin n → Bool,
      monoCost T c ≤
        (∑ w ∈ Finset.univ.filter (fun u : Fin n => u ∉ I ∧ u ∉ J),
          min ((T.neighborFinset w).filter (fun u => u ∈ I)).card
              ((T.neighborFinset w).filter (fun u => u ∈ J)).card) +
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) := by
  let c : Fin n → Bool := fun u =>
    if u ∈ I then true
    else if u ∈ J then false
    else decide (((T.neighborFinset u).filter (fun w => w ∈ I)).card ≤
                 ((T.neighborFinset u).filter (fun w => w ∈ J)).card)
  refine ⟨c, ?_⟩
  have h2mono : 2 * monoCost T c =
      ∑ i : Fin n, ∑ j : Fin n, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
    unfold monoCost
    have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j < i ∧ T.Adj j i ∧ c j = c i
      · rw [if_pos h, if_pos ⟨h.1, h.2.1.symm, h.2.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩)]
    rw [two_mul]
    conv_lhs => rhs; rw [hlt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : T.Adj i j ∧ c i = c j
    · have hne : i ≠ j := T.ne_of_adj hadj.1
      rcases lt_or_gt_of_ne hne with h | h
      · simp [hadj, h, not_lt.mpr (le_of_lt h)]
      · simp [hadj, h, not_lt.mpr (le_of_lt h)]
    · simp [hadj]
  have h2R : 2 * (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0 := by
    have hlt : ∑ i : Fin n, ∑ j : Fin n,
        (if i < j ∧ i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
        (if j < i ∧ i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j < i ∧ j ∉ I ∧ j ∉ J ∧ i ∉ I ∧ i ∉ J ∧ T.Adj j i
      · rw [if_pos h, if_pos ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.1, h'.2.2.1, h'.2.2.2.2.2.symm⟩)]
    rw [two_mul]
    conv_lhs => rhs; rw [hlt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j
    · have hne : i ≠ j := T.ne_of_adj h.2.2.2.2
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · simp [h, hlt', not_lt.mpr (le_of_lt hlt')]
      · simp [h, hgt', not_lt.mpr (le_of_lt hgt')]
    · simp [h]
  have hpt : ∀ i j : Fin n,
      (if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤
      (if i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) +
      (if i ∉ I ∧ i ∉ J ∧ (j ∈ I ∨ j ∈ J) ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      (if j ∉ I ∧ j ∉ J ∧ (i ∈ I ∨ i ∈ J) ∧ T.Adj j i ∧ c j = c i then (1 : ℕ) else 0) := by
    intro i j
    by_cases hadj : T.Adj i j
    · by_cases hiI : i ∈ I
      · by_cases hjI : j ∈ I
        · exact absurd hadj (hI i hiI j hjI)
        · by_cases hjJ : j ∈ J
          · have hci : c i = true := by simp [c, hiI]
            have hcj : c j = false := by simp [c, hjI, hjJ]
            simp [hadj, hci, hcj]
          · by_cases heq : c i = c j
            · simp [hadj, hadj.symm, hiI, hjI, hjJ, heq]
            · simp [hadj, heq]
      · by_cases hiJ : i ∈ J
        · by_cases hjI : j ∈ I
          · have hci : c i = false := by simp [c, hiI, hiJ]
            have hcj : c j = true := by simp [c, hjI]
            simp [hadj, hci, hcj]
          · by_cases hjJ : j ∈ J
            · exact absurd hadj (hJ i hiJ j hjJ)
            · by_cases heq : c i = c j
              · simp [hadj, hadj.symm, hiI, hiJ, hjI, hjJ, heq]
              · simp [hadj, heq]
        · by_cases hjI : j ∈ I
          · by_cases heq : c i = c j
            · simp [hadj, hiI, hiJ, hjI, heq]
            · simp [hadj, heq]
          · by_cases hjJ : j ∈ J
            · by_cases heq : c i = c j
              · simp [hadj, hiI, hiJ, hjI, hjJ, heq]
              · simp [hadj, heq]
            · by_cases heq : c i = c j <;> simp [hadj, hiI, hiJ, hjI, hjJ, heq]
    · simp [hadj]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) +
      2 * (∑ i : Fin n, ∑ j : Fin n,
        if i ∉ I ∧ i ∉ J ∧ (j ∈ I ∨ j ∈ J) ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤
        (∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) +
        (∑ i : Fin n, ∑ j : Fin n,
          if i ∉ I ∧ i ∉ J ∧ (j ∈ I ∨ j ∈ J) ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (∑ i : Fin n, ∑ j : Fin n,
          if j ∉ I ∧ j ∉ J ∧ (i ∈ I ∨ i ∈ J) ∧ T.Adj j i ∧ c j = c i then (1 : ℕ) else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    have hsym : (∑ i : Fin n, ∑ j : Fin n,
          if j ∉ I ∧ j ∉ J ∧ (i ∈ I ∨ i ∈ J) ∧ T.Adj j i ∧ c j = c i then (1 : ℕ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ∉ I ∧ i ∉ J ∧ (j ∈ I ∨ j ∈ J) ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
    omega
  have hcross : (∑ i : Fin n, ∑ j : Fin n,
        if i ∉ I ∧ i ∉ J ∧ (j ∈ I ∨ j ∈ J) ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      ∑ w ∈ Finset.univ.filter (fun u : Fin n => u ∉ I ∧ u ∉ J),
        min ((T.neighborFinset w).filter (fun u => u ∈ I)).card
            ((T.neighborFinset w).filter (fun u => u ∈ J)).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∉ I ∧ w ∉ J
    · rw [if_pos hw]
      have hcw : c w = decide (((T.neighborFinset w).filter (fun u => u ∈ I)).card ≤
          ((T.neighborFinset w).filter (fun u => u ∈ J)).card) := by
        simp [c, hw.1, hw.2]
      rw [hcw]
      by_cases hle : ((T.neighborFinset w).filter (fun u => u ∈ I)).card ≤
          ((T.neighborFinset w).filter (fun u => u ∈ J)).card
      · rw [decide_eq_true hle, min_eq_left hle, Finset.card_filter,
            show T.neighborFinset w = Finset.univ.filter (fun u => T.Adj w u) by
              ext u; simp [SimpleGraph.mem_neighborFinset],
            Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hadj : T.Adj w j
        · by_cases hjI : j ∈ I
          · have hcj : c j = true := by simp [c, hjI]
            simp [hw, hadj, hjI, hcj]
          · by_cases hjJ : j ∈ J
            · have hcj : c j = false := by simp [c, hjI, hjJ]
              simp [hw, hadj, hjI, hjJ, hcj]
            · simp [hw, hadj, hjI, hjJ]
        · simp [hadj]
      · rw [decide_eq_false hle, min_eq_right (le_of_not_ge hle), Finset.card_filter,
            show T.neighborFinset w = Finset.univ.filter (fun u => T.Adj w u) by
              ext u; simp [SimpleGraph.mem_neighborFinset],
            Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hadj : T.Adj w j
        · by_cases hjI : j ∈ I
          · have hjJ : j ∉ J := Finset.disjoint_left.mp hdisj hjI
            have hcj : c j = true := by simp [c, hjI]
            simp [hw, hadj, hjI, hjJ, hcj]
          · by_cases hjJ : j ∈ J
            · have hcj : c j = false := by simp [c, hjI, hjJ]
              simp [hw, hadj, hjI, hjJ, hcj]
            · simp [hw, hadj, hjI, hjJ]
        · simp [hadj]
    · rw [if_neg hw]
      exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hw ⟨h.1, h.2.1⟩)
  omega

/-- Induced-subgraph connectivity predicate on a finite vertex subset `S`. -/
private def IsConnectedOn {n : ℕ} (T : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ A B : Finset (Fin n), A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = S →
    ∃ a ∈ A, ∃ b ∈ B, T.Adj a b

/-- Edwards' theorem (1975) on induced subgraphs: for any nonempty connected induced subgraph
`T[S]`, there is a 2-coloring `c` such that
`4 * monoCost(T[S], c) + S.card - 1 + (if ∃ u ∈ S, Odd (d_S(u)) then 1 else 0) ≤ 2 * e(T[S])`. -/
private lemma exists_monoCost_edwards_on {n : ℕ} (T : SimpleGraph (Fin n)) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m → IsConnectedOn T S →
      ∃ c : Fin n → Bool,
        4 * (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
          (S.card - 1) +
          (if ∃ u ∈ S, Odd ((S.filter (fun w => T.Adj u w)).card) then (1 : ℕ) else 0) ≤
        2 * (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard hconn
    by_cases hm1 : m ≤ 1
    · have hS1 : S.card = 1 := by
        have := hconn.1.card_pos; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
      refine ⟨fun _ => true, ?_⟩
      have hno_odd : ¬ ∃ u ∈ ({v} : Finset (Fin n)),
          Odd ((({v} : Finset (Fin n)).filter (fun w => T.Adj u w)).card) := by
        rintro ⟨u, hu, hodd⟩
        rw [Finset.mem_singleton] at hu
        subst u
        have hempty : ({v} : Finset (Fin n)).filter (fun w => T.Adj v w) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl; exact T.loopless.irrefl w
        rw [hempty, Finset.card_empty] at hodd
        exact Nat.not_odd_zero hodd
      rw [if_neg hno_odd, Finset.sum_singleton, Finset.sum_singleton,
          Finset.sum_singleton, Finset.sum_singleton]
      simp
    · have hm2 : 2 ≤ m := by omega
      have hgreed_ext : ∀ (v : Fin n) (hv : v ∈ S) (c0 : Fin n → Bool),
          ∃ c : Fin n → Bool,
            (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤
            (∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if i < j ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
            ((S.filter (fun w => T.Adj v w)).card) / 2 := by
        intro v hv c0
        let Nt := (S.filter (fun w => T.Adj v w)).filter (fun w => c0 w = true)
        let Nf := (S.filter (fun w => T.Adj v w)).filter (fun w => c0 w = false)
        let bv : Bool := decide (Nt.card ≤ Nf.card)
        let c : Fin n → Bool := Function.update c0 v bv
        refine ⟨c, ?_⟩
        have hpart : Nt.card + Nf.card = (S.filter (fun w => T.Adj v w)).card := by
          have : Nf = (S.filter (fun w => T.Adj v w)).filter (fun w => ¬ (c0 w = true)) := by
            ext w; simp [Nf]
          rw [this]
          exact Finset.card_filter_add_card_filter_not (s := S.filter (fun w => T.Adj v w)) (p := fun w => c0 w = true)
        have hmin : min Nt.card Nf.card ≤ (S.filter (fun w => T.Adj v w)).card / 2 := by omega
        have h2S : 2 * (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
            ∑ i ∈ S, ∑ j ∈ S, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
          have hlt : ∑ i ∈ S, ∑ j ∈ S, (if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
              ∑ i ∈ S, ∑ j ∈ S, (if j < i ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : j < i ∧ T.Adj j i ∧ c j = c i
            · rw [if_pos h, if_pos ⟨h.1, h.2.1.symm, h.2.2.symm⟩]
            · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩)]
          rw [two_mul]
          conv_lhs => rhs; rw [hlt]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : T.Adj i j ∧ c i = c j
          · have hne : i ≠ j := T.ne_of_adj hadj.1
            rcases lt_or_gt_of_ne hne with h | h
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
          · simp [hadj]
        have h2E : 2 * (∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if i < j ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) =
            ∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0 := by
          have hlt : ∑ i ∈ S.erase v, ∑ j ∈ S.erase v, (if i < j ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) =
              ∑ i ∈ S.erase v, ∑ j ∈ S.erase v, (if j < i ∧ T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : j < i ∧ T.Adj j i ∧ c0 j = c0 i
            · rw [if_pos h, if_pos ⟨h.1, h.2.1.symm, h.2.2.symm⟩]
            · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩)]
          rw [two_mul]
          conv_lhs => rhs; rw [hlt]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : T.Adj i j ∧ c0 i = c0 j
          · have hne : i ≠ j := T.ne_of_adj hadj.1
            rcases lt_or_gt_of_ne hne with h | h
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
          · simp [hadj]
        have hsplit : (∑ i ∈ S, ∑ j ∈ S, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
            (∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
            2 * (∑ w ∈ S, if T.Adj v w ∧ bv = c0 w then (1 : ℕ) else 0) := by
          rw [← Finset.add_sum_erase S _ hv]
          have hinner : ∀ i ∈ S.erase v,
              (∑ j ∈ S, if T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
              (if T.Adj i v ∧ c0 i = bv then (1 : ℕ) else 0) +
              (∑ j ∈ S.erase v, if T.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) := by
            intro i hi
            have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
            rw [← Finset.add_sum_erase S _ hv]
            congr 1
            · simp [c, hiv]
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
              simp [c, hiv, hjv]
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
          have hv1 : (∑ j ∈ S, if T.Adj v j ∧ c v = c j then (1 : ℕ) else 0) =
              ∑ w ∈ S, if T.Adj v w ∧ bv = c0 w then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hwv : w = v
            · subst hwv; simp
            · simp [c, hwv]
          have hv2 : (∑ i ∈ S.erase v, if T.Adj i v ∧ c0 i = bv then (1 : ℕ) else 0) =
              ∑ w ∈ S, if T.Adj v w ∧ bv = c0 w then (1 : ℕ) else 0 := by
            rw [← Finset.add_sum_erase S _ hv]
            have h0 : (if T.Adj v v ∧ bv = c0 v then (1 : ℕ) else 0) = 0 := by simp
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hadj : T.Adj w v
            · by_cases heq : c0 w = bv
              · simp [hadj, hadj.symm, heq]
              · have heq' : bv ≠ c0 w := fun h => heq h.symm
                simp [hadj, hadj.symm, heq, heq']
            · have hn : ¬ T.Adj v w := fun h => hadj h.symm
              simp [hadj, hn]
          rw [hv1, hv2]
          omega
        have hbv : (∑ w ∈ S, if T.Adj v w ∧ bv = c0 w then (1 : ℕ) else 0) = min Nt.card Nf.card := by
          by_cases hle : Nt.card ≤ Nf.card
          · have hbt : bv = true := decide_eq_true hle
            rw [hbt, min_eq_left hle, Finset.card_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : T.Adj v w <;> cases c0 w <;> simp [hw]
          · have hbf : bv = false := decide_eq_false hle
            rw [hbf, min_eq_right (le_of_not_ge hle), Finset.card_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : T.Adj v w <;> cases c0 w <;> simp [hw]
        omega
      have hedge_erase : ∀ v ∈ S,
          (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
          (∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
          (S.filter (fun w => T.Adj v w)).card := by
        intro v hv
        have h2S : 2 * (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
            ∑ i ∈ S, ∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0 := by
          have hlt : ∑ i ∈ S, ∑ j ∈ S, (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
              ∑ i ∈ S, ∑ j ∈ S, (if j < i ∧ T.Adj i j then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : j < i ∧ T.Adj j i
            · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩]
            · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩)]
          rw [two_mul]
          conv_lhs => rhs; rw [hlt]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : T.Adj i j
          · have hne : i ≠ j := T.ne_of_adj hadj
            rcases lt_or_gt_of_ne hne with h | h
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
          · simp [hadj]
        have h2E : 2 * (∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
            ∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if T.Adj i j then (1 : ℕ) else 0 := by
          have hlt : ∑ i ∈ S.erase v, ∑ j ∈ S.erase v, (if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
              ∑ i ∈ S.erase v, ∑ j ∈ S.erase v, (if j < i ∧ T.Adj i j then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : j < i ∧ T.Adj j i
            · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩]
            · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩)]
          rw [two_mul]
          conv_lhs => rhs; rw [hlt]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : T.Adj i j
          · have hne : i ≠ j := T.ne_of_adj hadj
            rcases lt_or_gt_of_ne hne with h | h
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
            · simp [hadj, h, not_lt.mpr (le_of_lt h)]
          · simp [hadj]
        have hsplit : (∑ i ∈ S, ∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0) =
            (∑ i ∈ S.erase v, ∑ j ∈ S.erase v, if T.Adj i j then (1 : ℕ) else 0) +
            2 * (S.filter (fun w => T.Adj v w)).card := by
          rw [← Finset.add_sum_erase S _ hv]
          have hinner : ∀ i ∈ S.erase v,
              (∑ j ∈ S, if T.Adj i j then (1 : ℕ) else 0) =
              (if T.Adj i v then (1 : ℕ) else 0) +
              (∑ j ∈ S.erase v, if T.Adj i j then (1 : ℕ) else 0) := fun i _ =>
            (Finset.add_sum_erase S _ hv).symm
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
          have hv1 : (∑ j ∈ S, if T.Adj v j then (1 : ℕ) else 0) = (S.filter (fun w => T.Adj v w)).card := by
            rw [Finset.card_filter]
          have hv2 : (∑ i ∈ S.erase v, if T.Adj i v then (1 : ℕ) else 0) = (S.filter (fun w => T.Adj v w)).card := by
            rw [Finset.card_filter, ← Finset.add_sum_erase S _ hv]
            have h0 : (if T.Adj v v then (1 : ℕ) else 0) = 0 := by simp
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun w _ => by simp [T.adj_comm]
          rw [hv1, hv2]
          omega
        omega
      by_cases hcut : ∃ v ∈ S, ¬ IsConnectedOn T (S.erase v)
      · obtain ⟨v, hv, hnotconn⟩ := hcut
        have hne_er : (S.erase v).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
        unfold IsConnectedOn at hnotconn
        push Not at hnotconn
        obtain ⟨A, B, hAne, hBne, hABdisj, hABun, hno_edge⟩ := hnotconn hne_er
        have hvA : v ∉ A := fun h => by
          have : v ∈ A ∪ B := Finset.mem_union_left B h
          rw [hABun] at this; exact (Finset.mem_erase.mp this).1 rfl
        have hvB : v ∉ B := fun h => by
          have : v ∈ A ∪ B := Finset.mem_union_right A h
          rw [hABun] at this; exact (Finset.mem_erase.mp this).1 rfl
        let S1 := insert v A
        let S2 := insert v B
        have hS1_conn : IsConnectedOn T S1 := by
          refine ⟨⟨v, Finset.mem_insert_self v A⟩, fun X Y hXne hYne hXYdisj hXYun => ?_⟩
          have hvXY : v ∈ X ∪ Y := hXYun.symm ▸ Finset.mem_insert_self v A
          rcases Finset.mem_union.mp hvXY with hvX | hvY
          · have hYsub : Y ⊆ A := by
              intro y hy
              have hyS1 : y ∈ S1 := hXYun ▸ Finset.mem_union_right X hy
              rcases Finset.mem_insert.mp hyS1 with rfl | hyA
              · exact absurd hvX (Finset.disjoint_right.mp hXYdisj hy)
              · exact hyA
            have hYdisj : Disjoint Y (X ∪ B) := by
              rw [Finset.disjoint_union_right]
              exact ⟨hXYdisj.symm, Finset.disjoint_of_subset_left hYsub hABdisj⟩
            have hYun : Y ∪ (X ∪ B) = S := by
              ext u
              simp only [Finset.mem_union]
              constructor
              · rintro (hu | hu | hu)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_left B (hYsub hu))
                · have : u ∈ S1 := hXYun ▸ Finset.mem_union_left Y hu
                  rcases Finset.mem_insert.mp this with rfl | huA
                  · exact hv
                  · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_left B huA)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_right A hu)
              · intro huS
                by_cases huv : u = v
                · subst huv; exact Or.inr (Or.inl hvX)
                · have huEr : u ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨huv, huS⟩
                  rcases Finset.mem_union.mp huEr with huA | huB
                  · have : u ∈ X ∪ Y := hXYun.symm ▸ Finset.mem_insert_of_mem huA
                    rcases Finset.mem_union.mp this with huX | huY
                    · exact Or.inr (Or.inl huX)
                    · exact Or.inl huY
                  · exact Or.inr (Or.inr huB)
            obtain ⟨y, hyY, z, hzXB, hyz⟩ := hconn.2 Y (X ∪ B) hYne (hXne.mono Finset.subset_union_left) hYdisj hYun
            rcases Finset.mem_union.mp hzXB with hzX | hzB
            · exact ⟨z, hzX, y, hyY, hyz.symm⟩
            · exact absurd hyz (hno_edge y (hYsub hyY) z hzB)
          · have hXsub : X ⊆ A := by
              intro x hx
              have hxS1 : x ∈ S1 := hXYun ▸ Finset.mem_union_left Y hx
              rcases Finset.mem_insert.mp hxS1 with rfl | hxA
              · exact absurd hvY (Finset.disjoint_left.mp hXYdisj hx)
              · exact hxA
            have hXdisj : Disjoint X (Y ∪ B) := by
              rw [Finset.disjoint_union_right]
              exact ⟨hXYdisj, Finset.disjoint_of_subset_left hXsub hABdisj⟩
            have hXun : X ∪ (Y ∪ B) = S := by
              ext u
              simp only [Finset.mem_union]
              constructor
              · rintro (hu | hu | hu)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_left B (hXsub hu))
                · have : u ∈ S1 := hXYun ▸ Finset.mem_union_right X hu
                  rcases Finset.mem_insert.mp this with rfl | huA
                  · exact hv
                  · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_left B huA)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_right A hu)
              · intro huS
                by_cases huv : u = v
                · subst huv; exact Or.inr (Or.inl hvY)
                · have huEr : u ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨huv, huS⟩
                  rcases Finset.mem_union.mp huEr with huA | huB
                  · have : u ∈ X ∪ Y := hXYun.symm ▸ Finset.mem_insert_of_mem huA
                    rcases Finset.mem_union.mp this with huX | huY
                    · exact Or.inl huX
                    · exact Or.inr (Or.inl huY)
                  · exact Or.inr (Or.inr huB)
            obtain ⟨x, hxX, z, hzYB, hxz⟩ := hconn.2 X (Y ∪ B) hXne (hYne.mono Finset.subset_union_left) hXdisj hXun
            rcases Finset.mem_union.mp hzYB with hzY | hzB
            · exact ⟨x, hxX, z, hzY, hxz⟩
            · exact absurd hxz (hno_edge x (hXsub hxX) z hzB)
        have hS2_conn : IsConnectedOn T S2 := by
          refine ⟨⟨v, Finset.mem_insert_self v B⟩, fun X Y hXne hYne hXYdisj hXYun => ?_⟩
          have hvXY : v ∈ X ∪ Y := hXYun.symm ▸ Finset.mem_insert_self v B
          rcases Finset.mem_union.mp hvXY with hvX | hvY
          · have hYsub : Y ⊆ B := by
              intro y hy
              have hyS2 : y ∈ S2 := hXYun ▸ Finset.mem_union_right X hy
              rcases Finset.mem_insert.mp hyS2 with rfl | hyB
              · exact absurd hvX (Finset.disjoint_right.mp hXYdisj hy)
              · exact hyB
            have hYdisj : Disjoint Y (X ∪ A) := by
              rw [Finset.disjoint_union_right]
              exact ⟨hXYdisj.symm, Finset.disjoint_of_subset_left hYsub hABdisj.symm⟩
            have hYun : Y ∪ (X ∪ A) = S := by
              ext u
              simp only [Finset.mem_union]
              constructor
              · rintro (hu | hu | hu)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_right A (hYsub hu))
                · have : u ∈ S2 := hXYun ▸ Finset.mem_union_left Y hu
                  rcases Finset.mem_insert.mp this with rfl | huB
                  · exact hv
                  · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_right A huB)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_left B hu)
              · intro huS
                by_cases huv : u = v
                · subst huv; exact Or.inr (Or.inl hvX)
                · have huEr : u ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨huv, huS⟩
                  rcases Finset.mem_union.mp huEr with huA | huB
                  · exact Or.inr (Or.inr huA)
                  · have : u ∈ X ∪ Y := hXYun.symm ▸ Finset.mem_insert_of_mem huB
                    rcases Finset.mem_union.mp this with huX | huY
                    · exact Or.inr (Or.inl huX)
                    · exact Or.inl huY
            obtain ⟨y, hyY, z, hzXA, hyz⟩ := hconn.2 Y (X ∪ A) hYne (hXne.mono Finset.subset_union_left) hYdisj hYun
            rcases Finset.mem_union.mp hzXA with hzX | hzA
            · exact ⟨z, hzX, y, hyY, hyz.symm⟩
            · exact absurd hyz.symm (hno_edge z hzA y (hYsub hyY))
          · have hXsub : X ⊆ B := by
              intro x hx
              have hxS2 : x ∈ S2 := hXYun ▸ Finset.mem_union_left Y hx
              rcases Finset.mem_insert.mp hxS2 with rfl | hxB
              · exact absurd hvY (Finset.disjoint_left.mp hXYdisj hx)
              · exact hxB
            have hXdisj : Disjoint X (Y ∪ A) := by
              rw [Finset.disjoint_union_right]
              exact ⟨hXYdisj, Finset.disjoint_of_subset_left hXsub hABdisj.symm⟩
            have hXun : X ∪ (Y ∪ A) = S := by
              ext u
              simp only [Finset.mem_union]
              constructor
              · rintro (hu | hu | hu)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_right A (hXsub hu))
                · have : u ∈ S2 := hXYun ▸ Finset.mem_union_right X hu
                  rcases Finset.mem_insert.mp this with rfl | huB
                  · exact hv
                  · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_right A huB)
                · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_left B hu)
              · intro huS
                by_cases huv : u = v
                · subst huv; exact Or.inr (Or.inl hvY)
                · have huEr : u ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨huv, huS⟩
                  rcases Finset.mem_union.mp huEr with huA | huB
                  · exact Or.inr (Or.inr huA)
                  · have : u ∈ X ∪ Y := hXYun.symm ▸ Finset.mem_insert_of_mem huB
                    rcases Finset.mem_union.mp this with huX | huY
                    · exact Or.inl huX
                    · exact Or.inr (Or.inl huY)
            obtain ⟨x, hxX, z, hzYA, hxz⟩ := hconn.2 X (Y ∪ A) hXne (hYne.mono Finset.subset_union_left) hXdisj hXun
            rcases Finset.mem_union.mp hzYA with hzY | hzA
            · exact ⟨x, hxX, z, hzY, hxz⟩
            · exact absurd hxz.symm (hno_edge z hzA x (hXsub hxX))
        have hABcard : A.card + B.card = m - 1 := by
          have := Finset.card_union_of_disjoint hABdisj
          rw [hABun, Finset.card_erase_of_mem hv, hcard] at this
          omega
        have hS1card : S1.card = A.card + 1 := Finset.card_insert_of_notMem hvA
        have hS2card : S2.card = B.card + 1 := Finset.card_insert_of_notMem hvB
        have hS1lt : S1.card < m := by have := hBne.card_pos; omega
        have hS2lt : S2.card < m := by have := hAne.card_pos; omega
        obtain ⟨c1, hc1⟩ := ih S1.card hS1lt S1 rfl hS1_conn
        obtain ⟨c2, hc2⟩ := ih S2.card hS2lt S2 rfl hS2_conn
        let c2' : Fin n → Bool := if c1 v = c2 v then c2 else fun u => !c2 u
        have hc2'_eq : ∀ i j : Fin n, (c2' i = c2' j) ↔ (c2 i = c2 j) := by
          intro i j; by_cases h : c1 v = c2 v <;> simp [c2', h]
        have hc2'_v : c2' v = c1 v := by
          by_cases h : c1 v = c2 v
          · simp [c2', h]
          · simp only [c2', if_neg h]; cases h1 : c1 v <;> cases h2 : c2 v <;> simp_all
        let c : Fin n → Bool := fun u => if u ∈ S1 then c1 u else c2' u
        refine ⟨c, ?_⟩
        have hS1sub : S1 ⊆ S := by
          intro u hu; rcases Finset.mem_insert.mp hu with rfl | huA
          · exact hv
          · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_left B huA)
        have hS2sub : S2 ⊆ S := by
          intro u hu; rcases Finset.mem_insert.mp hu with rfl | huB
          · exact hv
          · exact Finset.erase_subset v S (hABun ▸ Finset.mem_union_right A huB)
        have hedge_split : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
            (∑ i ∈ S1, ∑ j ∈ S1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) +
            (∑ i ∈ S2, ∑ j ∈ S2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) := by
          have h1 : (∑ i ∈ S1, ∑ j ∈ S1, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
              ∑ i ∈ S, ∑ j ∈ S, if i ∈ S1 ∧ j ∈ S1 ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
            have hfilt : S.filter (fun i => i ∈ S1) = S1 := by ext u; simp [hS1sub]
            conv_lhs => rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S1
            · rw [if_pos hi]
              conv_lhs => rw [← hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hjS => by
                by_cases hj : j ∈ S1 <;> by_cases hlt : i < j ∧ T.Adj i j <;> simp [hi, hj, hjS, hlt]
            · rw [if_neg hi]; exact (Finset.sum_eq_zero fun j _ => if_neg (by tauto)).symm
          have h2 : (∑ i ∈ S2, ∑ j ∈ S2, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) =
              ∑ i ∈ S, ∑ j ∈ S, if i ∈ S2 ∧ j ∈ S2 ∧ i < j ∧ T.Adj i j then (1 : ℕ) else 0 := by
            have hfilt : S.filter (fun i => i ∈ S2) = S2 := by ext u; simp [hS2sub]
            conv_lhs => rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S2
            · rw [if_pos hi]
              conv_lhs => rw [← hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hjS => by
                by_cases hj : j ∈ S2 <;> by_cases hlt : i < j ∧ T.Adj i j <;> simp [hi, hj, hjS, hlt]
            · rw [if_neg hi]; exact (Finset.sum_eq_zero fun j _ => if_neg (by tauto)).symm
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hiS => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hjS => ?_
          by_cases hij : i < j ∧ T.Adj i j
          · have hne : i ≠ j := ne_of_lt hij.1
            by_cases hiv : i = v
            · subst hiv
              have hjEr : j ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hne.symm, hjS⟩
              rcases Finset.mem_union.mp hjEr with hjA | hjB
              · have hjB' : j ∉ B := Finset.disjoint_left.mp hABdisj hjA
                simp [hij, S1, S2, hjA, hjB', hne.symm]
              · have hjA' : j ∉ A := Finset.disjoint_right.mp hABdisj hjB
                simp [hij, S1, S2, hjA', hjB, hne.symm]
            · by_cases hjv : j = v
              · subst hjv
                have hiEr : i ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hiv, hiS⟩
                rcases Finset.mem_union.mp hiEr with hiA | hiB
                · have hiB' : i ∉ B := Finset.disjoint_left.mp hABdisj hiA
                  simp [hij, S1, S2, hiA, hiB', hiv]
                · have hiA' : i ∉ A := Finset.disjoint_right.mp hABdisj hiB
                  simp [hij, S1, S2, hiA', hiB, hiv]
              · have hiEr : i ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hiv, hiS⟩
                have hjEr : j ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hjv, hjS⟩
                rcases Finset.mem_union.mp hiEr with hiA | hiB <;>
                rcases Finset.mem_union.mp hjEr with hjA | hjB
                · have hiB' : i ∉ B := Finset.disjoint_left.mp hABdisj hiA
                  have hjB' : j ∉ B := Finset.disjoint_left.mp hABdisj hjA
                  simp [hij, S1, S2, hiA, hjA, hiB', hjB', hiv, hjv]
                · exact absurd hij.2 (hno_edge i hiA j hjB)
                · exact absurd hij.2.symm (hno_edge j hjA i hiB)
                · have hiA' : i ∉ A := Finset.disjoint_right.mp hABdisj hiB
                  have hjA' : j ∉ A := Finset.disjoint_right.mp hABdisj hjB
                  simp [hij, S1, S2, hiA', hjA', hiB, hjB, hiv, hjv]
          · rw [if_neg hij, if_neg (by tauto), if_neg (by tauto)]
        have hmono_split : (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
            (∑ i ∈ S1, ∑ j ∈ S1, if i < j ∧ T.Adj i j ∧ c1 i = c1 j then (1 : ℕ) else 0) +
            (∑ i ∈ S2, ∑ j ∈ S2, if i < j ∧ T.Adj i j ∧ c2 i = c2 j then (1 : ℕ) else 0) := by
          have h1 : (∑ i ∈ S1, ∑ j ∈ S1, if i < j ∧ T.Adj i j ∧ c1 i = c1 j then (1 : ℕ) else 0) =
              ∑ i ∈ S, ∑ j ∈ S, if i ∈ S1 ∧ j ∈ S1 ∧ i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
            have hfilt : S.filter (fun i => i ∈ S1) = S1 := by ext u; simp [hS1sub]
            conv_lhs => rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S1
            · rw [if_pos hi]
              conv_lhs => rw [← hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hjS => by
                by_cases hj : j ∈ S1 <;> by_cases hlt : i < j ∧ T.Adj i j ∧ c1 i = c1 j <;> simp [c, hi, hj, hjS, hlt]
            · rw [if_neg hi]; exact (Finset.sum_eq_zero fun j _ => if_neg (by tauto)).symm
          have h2 : (∑ i ∈ S2, ∑ j ∈ S2, if i < j ∧ T.Adj i j ∧ c2 i = c2 j then (1 : ℕ) else 0) =
              ∑ i ∈ S, ∑ j ∈ S, if i ∈ S2 ∧ j ∈ S2 ∧ i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
            have hfilt : S.filter (fun i => i ∈ S2) = S2 := by ext u; simp [hS2sub]
            conv_lhs => rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S2
            · rw [if_pos hi]
              conv_lhs => rw [← hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hjS => ?_
              by_cases hj : j ∈ S2
              · have hci : c i = c2' i := by
                  rcases Finset.mem_insert.mp hi with rfl | hiB
                  · simp [c, S1, hc2'_v]
                  · have hiv : i ≠ v := fun h => hvB (h ▸ hiB)
                    have hiS1 : i ∉ S1 := by
                      simp [S1, Finset.disjoint_right.mp hABdisj hiB, hiv]
                    simp [c, hiS1]
                have hcj : c j = c2' j := by
                  rcases Finset.mem_insert.mp hj with rfl | hjB
                  · simp [c, S1, hc2'_v]
                  · have hjv : j ≠ v := fun h => hvB (h ▸ hjB)
                    have hjS1 : j ∉ S1 := by
                      simp [S1, Finset.disjoint_right.mp hABdisj hjB, hjv]
                    simp [c, hjS1]
                by_cases hlt : i < j ∧ T.Adj i j ∧ c2 i = c2 j <;> simp [hi, hj, hjS, hci, hcj, hc2'_eq, hlt]
              · simp [hj]
            · rw [if_neg hi]; exact (Finset.sum_eq_zero fun j _ => if_neg (by tauto)).symm
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hiS => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hjS => ?_
          by_cases hij : i < j ∧ T.Adj i j ∧ c i = c j
          · have hne : i ≠ j := ne_of_lt hij.1
            by_cases hiv : i = v
            · subst hiv
              have hjEr : j ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hne.symm, hjS⟩
              rcases Finset.mem_union.mp hjEr with hjA | hjB
              · have hjB' : j ∉ B := Finset.disjoint_left.mp hABdisj hjA
                simp [hij, S1, S2, hjA, hjB', hne.symm]
              · have hjA' : j ∉ A := Finset.disjoint_right.mp hABdisj hjB
                simp [hij, S1, S2, hjA', hjB, hne.symm]
            · by_cases hjv : j = v
              · subst hjv
                have hiEr : i ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hiv, hiS⟩
                rcases Finset.mem_union.mp hiEr with hiA | hiB
                · have hiB' : i ∉ B := Finset.disjoint_left.mp hABdisj hiA
                  simp [hij, S1, S2, hiA, hiB', hiv]
                · have hiA' : i ∉ A := Finset.disjoint_right.mp hABdisj hiB
                  simp [hij, S1, S2, hiA', hiB, hiv]
              · have hiEr : i ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hiv, hiS⟩
                have hjEr : j ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hjv, hjS⟩
                rcases Finset.mem_union.mp hiEr with hiA | hiB <;>
                rcases Finset.mem_union.mp hjEr with hjA | hjB
                · have hiB' : i ∉ B := Finset.disjoint_left.mp hABdisj hiA
                  have hjB' : j ∉ B := Finset.disjoint_left.mp hABdisj hjA
                  simp [hij, S1, S2, hiA, hjA, hiB', hjB', hiv, hjv]
                · exact absurd hij.2.1 (hno_edge i hiA j hjB)
                · exact absurd hij.2.1.symm (hno_edge j hjA i hiB)
                · have hiA' : i ∉ A := Finset.disjoint_right.mp hABdisj hiB
                  have hjA' : j ∉ A := Finset.disjoint_right.mp hABdisj hjB
                  simp [hij, S1, S2, hiA', hjA', hiB, hjB, hiv, hjv]
          · rw [if_neg hij, if_neg (by tauto), if_neg (by tauto)]
        have hodd_prop : (if ∃ u ∈ S, Odd ((S.filter (fun w => T.Adj u w)).card) then (1 : ℕ) else 0) ≤
            (if ∃ u ∈ S1, Odd ((S1.filter (fun w => T.Adj u w)).card) then (1 : ℕ) else 0) +
            (if ∃ u ∈ S2, Odd ((S2.filter (fun w => T.Adj u w)).card) then (1 : ℕ) else 0) := by
          by_cases hS : ∃ u ∈ S, Odd ((S.filter (fun w => T.Adj u w)).card)
          · by_cases h1 : ∃ u ∈ S1, Odd ((S1.filter (fun w => T.Adj u w)).card)
            · rw [if_pos hS, if_pos h1]; omega
            · by_cases h2 : ∃ u ∈ S2, Odd ((S2.filter (fun w => T.Adj u w)).card)
              · rw [if_pos hS, if_neg h1, if_pos h2]
              · exfalso
                obtain ⟨u, huS, huodd⟩ := hS
                by_cases huv : u = v
                · subst u
                  have hdisj_v : Disjoint (S1.filter (fun w => T.Adj v w)) (S2.filter (fun w => T.Adj v w)) := by
                    rw [Finset.disjoint_left]
                    intro w hw1 hw2
                    have h1' := (Finset.mem_filter.mp hw1).1
                    have h2' := (Finset.mem_filter.mp hw2).1
                    have hwv : w ≠ v := T.ne_of_adj (Finset.mem_filter.mp hw1).2 |>.symm
                    have hwA : w ∈ A := by rcases Finset.mem_insert.mp h1' with rfl | h; exact absurd rfl hwv; exact h
                    have hwB : w ∈ B := by rcases Finset.mem_insert.mp h2' with rfl | h; exact absurd rfl hwv; exact h
                    exact Finset.disjoint_left.mp hABdisj hwA hwB
                  have hun_v : (S1.filter (fun w => T.Adj v w)) ∪ (S2.filter (fun w => T.Adj v w)) =
                      S.filter (fun w => T.Adj v w) := by
                    ext w
                    simp only [Finset.mem_union, Finset.mem_filter]
                    constructor
                    · rintro (⟨h1', h⟩ | ⟨h2', h⟩)
                      · exact ⟨hS1sub h1', h⟩
                      · exact ⟨hS2sub h2', h⟩
                    · rintro ⟨hwS, hadj⟩
                      have hwv : w ≠ v := (T.ne_of_adj hadj).symm
                      have hwEr : w ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hwv, hwS⟩
                      rcases Finset.mem_union.mp hwEr with hwA | hwB
                      · exact Or.inl ⟨Finset.mem_insert_of_mem hwA, hadj⟩
                      · exact Or.inr ⟨Finset.mem_insert_of_mem hwB, hadj⟩
                  have hcard_v : (S.filter (fun w => T.Adj v w)).card =
                      (S1.filter (fun w => T.Adj v w)).card + (S2.filter (fun w => T.Adj v w)).card := by
                    rw [← hun_v, Finset.card_union_of_disjoint hdisj_v]
                  have hnot1 : ¬ Odd ((S1.filter (fun w => T.Adj v w)).card) := fun h => h1 ⟨v, Finset.mem_insert_self v A, h⟩
                  have hnot2 : ¬ Odd ((S2.filter (fun w => T.Adj v w)).card) := fun h => h2 ⟨v, Finset.mem_insert_self v B, h⟩
                  rw [Nat.not_odd_iff_even] at hnot1 hnot2
                  rw [hcard_v] at huodd
                  exact (Nat.not_odd_iff_even.mpr (hnot1.add hnot2)) huodd
                · have huEr : u ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨huv, huS⟩
                  rcases Finset.mem_union.mp huEr with huA | huB
                  · have heq : S1.filter (fun w => T.Adj u w) = S.filter (fun w => T.Adj u w) := by
                      ext w
                      simp only [Finset.mem_filter]
                      constructor
                      · rintro ⟨hw1, hadj⟩; exact ⟨hS1sub hw1, hadj⟩
                      · rintro ⟨hwS, hadj⟩
                        by_cases hwv : w = v
                        · subst w; exact ⟨Finset.mem_insert_self v A, hadj⟩
                        · have hwEr : w ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hwv, hwS⟩
                          rcases Finset.mem_union.mp hwEr with hwA | hwB
                          · exact ⟨Finset.mem_insert_of_mem hwA, hadj⟩
                          · exact absurd hadj (hno_edge u huA w hwB)
                    exact h1 ⟨u, Finset.mem_insert_of_mem huA, heq ▸ huodd⟩
                  · have heq : S2.filter (fun w => T.Adj u w) = S.filter (fun w => T.Adj u w) := by
                      ext w
                      simp only [Finset.mem_filter]
                      constructor
                      · rintro ⟨hw2, hadj⟩; exact ⟨hS2sub hw2, hadj⟩
                      · rintro ⟨hwS, hadj⟩
                        by_cases hwv : w = v
                        · subst w; exact ⟨Finset.mem_insert_self v B, hadj⟩
                        · have hwEr : w ∈ A ∪ B := hABun ▸ Finset.mem_erase.mpr ⟨hwv, hwS⟩
                          rcases Finset.mem_union.mp hwEr with hwA | hwB
                          · exact absurd hadj.symm (hno_edge w hwA u huB)
                          · exact ⟨Finset.mem_insert_of_mem hwB, hadj⟩
                    exact h2 ⟨u, Finset.mem_insert_of_mem huB, heq ▸ huodd⟩
          · rw [if_neg hS]; omega
        rw [hmono_split, hedge_split]
        omega
      · push Not at hcut
        by_cases hodd : ∃ v ∈ S, Odd ((S.filter (fun w => T.Adj v w)).card)
        · obtain ⟨v, hv, hvodd⟩ := hodd
          have hcard_er : (S.erase v).card = m - 1 := by rw [Finset.card_erase_of_mem hv, hcard]
          obtain ⟨c0, hc0⟩ := ih (m - 1) (by omega) (S.erase v) hcard_er (hcut v hv)
          obtain ⟨c, hc⟩ := hgreed_ext v hv c0
          have hed := hedge_erase v hv
          have hdiv : 4 * ((S.filter (fun w => T.Adj v w)).card / 2) + 2 =
              2 * (S.filter (fun w => T.Adj v w)).card := by
            obtain ⟨k, hk⟩ := hvodd; omega
          refine ⟨c, ?_⟩
          rw [if_pos ⟨v, hv, hvodd⟩]
          omega
        · obtain ⟨v, hv⟩ := hconn.1
          have hex_nbr : ∃ w ∈ S, T.Adj v w := by
            have hne_er : (S.erase v).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
            have hdisj : Disjoint ({v} : Finset (Fin n)) (S.erase v) := by simp
            have hun : ({v} : Finset (Fin n)) ∪ S.erase v = S := by
              ext u; simp [hv]
            obtain ⟨a, ha, b, hb, hab⟩ := hconn.2 {v} (S.erase v) (Finset.singleton_nonempty v) hne_er hdisj hun
            rw [Finset.mem_singleton] at ha; subst a
            exact ⟨b, Finset.erase_subset v S hb, hab⟩
          obtain ⟨w, hwS, hvw⟩ := hex_nbr
          have hw_er : w ∈ S.erase v := Finset.mem_erase.mpr ⟨(T.ne_of_adj hvw).symm, hwS⟩
          have hw_odd_er : Odd (((S.erase v).filter (fun u => T.Adj w u)).card) := by
            have hnot_odd : ¬ Odd ((S.filter (fun u => T.Adj w u)).card) := fun h => hodd ⟨w, hwS, h⟩
            have hcard_w : ((S.erase v).filter (fun u => T.Adj w u)).card + 1 =
                (S.filter (fun u => T.Adj w u)).card := by
              have hfilt_er : (S.erase v).filter (fun u => T.Adj w u) =
                  (S.filter (fun u => T.Adj w u)).erase v := by
                ext u; by_cases hu : u = v <;> simp [hu]
              rw [hfilt_er]
              have hv_in : v ∈ S.filter (fun u => T.Adj w u) := Finset.mem_filter.mpr ⟨hv, hvw.symm⟩
              have := Finset.card_erase_of_mem hv_in
              have hpos : 0 < (S.filter (fun u => T.Adj w u)).card := Finset.card_pos.mpr ⟨v, hv_in⟩
              omega
            rw [Nat.not_odd_iff_even] at hnot_odd
            obtain ⟨k, hk⟩ := hnot_odd
            refine ⟨k - 1, ?_⟩
            omega
          have hcard_er : (S.erase v).card = m - 1 := by rw [Finset.card_erase_of_mem hv, hcard]
          obtain ⟨c0, hc0⟩ := ih (m - 1) (by omega) (S.erase v) hcard_er (hcut v hv)
          rw [if_pos ⟨w, hw_er, hw_odd_er⟩] at hc0
          obtain ⟨c, hc⟩ := hgreed_ext v hv c0
          have hed := hedge_erase v hv
          refine ⟨c, ?_⟩
          rw [if_neg hodd]
          omega

/-- Edwards' theorem (1975) for edge-maximal triangle-free graphs on `Fin 23`:
since `T` is connected (diameter `≤ 2`), `4 * monoCost T c + 22 ≤ 2 * edgeCount T`.
In particular, `edgeCount T ≤ 50` implies `monoCost T c ≤ 19`. -/
theorem exists_monoCost_edwards_maximal (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T) :
    ∃ c : Fin 23 → Bool, 4 * monoCost T c + 22 ≤ 2 * edgeCount T := by
  have hconn : IsConnectedOn T Finset.univ := by
    refine ⟨Finset.univ_nonempty, fun A B hAne hBne hdisj hun => ?_⟩
    obtain ⟨a, haA⟩ := hAne
    obtain ⟨b, hbB⟩ := hBne
    by_cases hab : T.Adj a b
    · exact ⟨a, haA, b, hbB, hab⟩
    · have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
      obtain ⟨w, haw, hwb⟩ := maximal_cliqueFree3_common_neighbor T hmax a b hne hab
      by_cases hwA : w ∈ A
      · exact ⟨w, hwA, b, hbB, hwb⟩
      · have hwB : w ∈ B := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ w)).resolve_left hwA
        exact ⟨a, haA, w, hwB, haw⟩
  obtain ⟨c, hc⟩ := exists_monoCost_edwards_on T 23 Finset.univ (by simp) hconn
  refine ⟨c, ?_⟩
  unfold monoCost edgeCount
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Edwards' theorem (1975) with odd-degree bonus: if an edge-maximal triangle-free graph `T` on
`Fin 23` has at least one vertex of odd degree, then `4 * monoCost T c + 23 ≤ 2 * edgeCount T`.
In particular, `edgeCount T ≤ 51` implies `monoCost T c ≤ 19`. -/
theorem exists_monoCost_edwards_maximal_odd (T : SimpleGraph (Fin 23))
    (hmax : Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T)
    (hodd : ∃ u : Fin 23, Odd (T.degree u)) :
    ∃ c : Fin 23 → Bool, 4 * monoCost T c + 23 ≤ 2 * edgeCount T := by
  have hconn : IsConnectedOn T Finset.univ := by
    refine ⟨Finset.univ_nonempty, fun A B hAne hBne hdisj hun => ?_⟩
    obtain ⟨a, haA⟩ := hAne
    obtain ⟨b, hbB⟩ := hBne
    by_cases hab : T.Adj a b
    · exact ⟨a, haA, b, hbB, hab⟩
    · have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
      obtain ⟨w, haw, hwb⟩ := maximal_cliqueFree3_common_neighbor T hmax a b hne hab
      by_cases hwA : w ∈ A
      · exact ⟨w, hwA, b, hbB, hwb⟩
      · have hwB : w ∈ B := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ w)).resolve_left hwA
        exact ⟨a, haA, w, hwB, haw⟩
  obtain ⟨c, hc⟩ := exists_monoCost_edwards_on T 23 Finset.univ (by simp) hconn
  obtain ⟨u, hu⟩ := hodd
  have hu' : ∃ u ∈ (Finset.univ : Finset (Fin 23)),
      Odd (((Finset.univ : Finset (Fin 23)).filter (fun w => T.Adj u w)).card) := by
    refine ⟨u, Finset.mem_univ u, ?_⟩
    have hfilt : (Finset.univ : Finset (Fin 23)).filter (fun w => T.Adj u w) = T.neighborFinset u := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
    exact hu
  rw [if_pos hu'] at hc
  refine ⟨c, ?_⟩
  unfold monoCost edgeCount
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Master core reduction of `H1`: to prove `H1`, it suffices to handle edge-maximal
triangle-free graphs `T` on `Fin 23` that:
1. have `3 ≤ T.degree u ≤ 12` for every vertex `u`, and some `v` with `T.degree v ≤ 7`,
2. have `α(T) ≤ 13`,
3. have `48 ≤ e(T) ≤ 107` (with `50 ≤ e(T)` if `δ ≤ 5`, `60 ≤ e(T)` if `δ = 3`,
   `80 + 3 * I.card ≤ 2 * e(T)` for every independent set `I`, and
   `22 * (T.degree w)^2 + (2 * e(T) - T.degree w)^2 ≤ 22 * (23 * e(T) - 460)` for all `w`),
4. do NOT admit a graph homomorphism to `C₅`. -/
theorem h1_of_core_regime
    (hcore : ∀ T : SimpleGraph (Fin 23),
      Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
      (∀ u, 3 ≤ T.degree u ∧ T.degree u ≤ 12) →
      (∃ v, T.degree v ≤ 7) →
      (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → I.card ≤ 13) →
      (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) →
        320 + 15 * (I.filter (fun u => 5 ≤ T.degree u)).card +
          12 * (I.filter (fun u => T.degree u < 5)).card ≤ 8 * edgeCount T) →
      (∀ I J : Finset (Fin 23), Disjoint I J →
        (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → (∀ x ∈ J, ∀ y ∈ J, ¬ T.Adj x y) →
        40 + (∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I))
          then (1 : ℕ) else 0) ≤ edgeCount T) →
      (∀ I J : Finset (Fin 23), Disjoint I J →
        (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → (∀ x ∈ J, ∀ y ∈ J, ¬ T.Adj x y) →
        20 ≤ (∑ w ∈ Finset.univ.filter (fun u : Fin 23 => u ∉ I ∧ u ∉ J),
          min ((T.neighborFinset w).filter (fun u => u ∈ I)).card
              ((T.neighborFinset w).filter (fun u => u ∈ J)).card) +
          (∑ i : Fin 23, ∑ j : Fin 23,
            if i < j ∧ i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0)) →
      (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → ∀ w : Fin 23, w ∉ I →
        20 + ((T.neighborFinset w).filter (fun u => u ∉ I)).card ≤
          (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
          ((T.neighborFinset w).filter (fun u => u ∈ I)).card) →
      80 + (Finset.univ.filter (fun u : Fin 23 => Odd (T.degree u))).card ≤ 2 * edgeCount T →
      54 ≤ edgeCount T → edgeCount T ≤ 106 →
      (∀ w, T.degree w = 3 → 60 ≤ edgeCount T) →
      (∀ w, 22 * (T.degree w) ^ 2 + (2 * edgeCount T - T.degree w) ^ 2 ≤
        22 * (23 * edgeCount T - 460)) →
      (¬ ∃ φ : Fin 23 → Fin 5, ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i) →
      ∃ c : Fin 23 → Bool, monoCost T c ≤ 19) :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1.H1 := by
  refine h1_of_middle_regime fun T hmax ⟨v, hv3, hv7⟩ hΔ hα he47 he107 h5 h3 => ?_
  by_cases hlow : ∃ u : Fin 23, T.degree u ≤ 2
  · obtain ⟨u, hu⟩ := hlow
    exact h1_of_maximal_degree_le_2 T hmax u hu
  push Not at hlow
  have hdeg : ∀ u : Fin 23, 3 ≤ T.degree u ∧ T.degree u ≤ 12 := fun u => ⟨by have := hlow u; omega, hΔ u⟩
  by_cases hrg : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧
      8 * edgeCount T < 320 + 15 * (I.filter (fun u => 5 ≤ T.degree u)).card +
        12 * (I.filter (fun u => T.degree u < 5)).card
  · obtain ⟨I, hind, hlt⟩ := hrg
    obtain ⟨c, hc⟩ := exists_monoCost_indep_random_greedy_deg5 T I hind (fun u _ => (hdeg u).1)
    exact ⟨c, by omega⟩
  push Not at hrg
  by_cases he50 : edgeCount T ≤ 50
  · obtain ⟨c, hc⟩ := exists_monoCost_edwards_maximal T hmax
    exact ⟨c, by omega⟩
  have he51 : 51 ≤ edgeCount T := by omega
  by_cases htwo_indep : ∃ I J : Finset (Fin 23), Disjoint I J ∧
      (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ (∀ x ∈ J, ∀ y ∈ J, ¬ T.Adj x y) ∧
      edgeCount T < 40 + (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ T.Adj i j ∧ ((i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I))
        then (1 : ℕ) else 0)
  · obtain ⟨I, J, hdisj, hI, hJ, hlt⟩ := htwo_indep
    obtain ⟨c, hc⟩ := exists_monoCost_two_indep_cut T I J hdisj hI hJ
    exact ⟨c, by omega⟩
  push Not at htwo_indep
  by_cases htwo_maj : ∃ I J : Finset (Fin 23), Disjoint I J ∧
      (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ (∀ x ∈ J, ∀ y ∈ J, ¬ T.Adj x y) ∧
      (∑ w ∈ Finset.univ.filter (fun u : Fin 23 => u ∉ I ∧ u ∉ J),
        min ((T.neighborFinset w).filter (fun u => u ∈ I)).card
            ((T.neighborFinset w).filter (fun u => u ∈ J)).card) +
        (∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ i ∉ I ∧ i ∉ J ∧ j ∉ I ∧ j ∉ J ∧ T.Adj i j then (1 : ℕ) else 0) < 20
  · obtain ⟨I, J, hdisj, hI, hJ, hlt⟩ := htwo_maj
    obtain ⟨c, hc⟩ := exists_monoCost_two_indep_majority T I J hdisj hI hJ
    exact ⟨c, by omega⟩
  push Not at htwo_maj
  by_cases hflip : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ ∃ w : Fin 23, w ∉ I ∧
      (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ i ∉ I ∧ j ∉ I ∧ T.Adj i j then (1 : ℕ) else 0) +
        ((T.neighborFinset w).filter (fun u => u ∈ I)).card <
      20 + ((T.neighborFinset w).filter (fun u => u ∉ I)).card
  · obtain ⟨I, hI, w, hw, hlt⟩ := hflip
    obtain ⟨c, hc⟩ := exists_monoCost_indep_flip T I hI w hw
    exact ⟨c, by omega⟩
  push Not at hflip
  by_cases hodd : 2 * edgeCount T < 80 + (Finset.univ.filter (fun u : Fin 23 => Odd (T.degree u))).card
  · obtain ⟨c, hc⟩ := exists_monoCost_odd_surplus T
    exact ⟨c, by omega⟩
  push Not at hodd
  by_cases he51_odd : edgeCount T = 51 ∧ ∃ u : Fin 23, Odd (T.degree u)
  · obtain ⟨c, hc⟩ := exists_monoCost_edwards_maximal_odd T hmax he51_odd.2
    exact ⟨c, by omega⟩
  have he51_even : edgeCount T = 51 → ∀ u : Fin 23, Even (T.degree u) := by
    intro h51 u
    rw [← Nat.not_odd_iff_even]
    intro hu
    exact he51_odd ⟨h51, u, hu⟩
  have he52 : 52 ≤ edgeCount T := by
    by_contra hlt
    have h51 : edgeCount T = 51 := by omega
    have heven : ∀ u : Fin 23, Even (T.degree u) := he51_even h51
    have h46 : ∀ u : Fin 23, T.degree u = 4 ∨ T.degree u = 6 := by
      intro u
      have h3u := (hdeg u).1
      have hind_u : ∀ x ∈ T.neighborFinset u, ∀ y ∈ T.neighborFinset u, ¬ T.Adj x y := by
        intro x hx y hy hxy
        rw [SimpleGraph.mem_neighborFinset] at hx hy
        exact hmax.prop {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)
      have hrg_u := hrg (T.neighborFinset u) hind_u
      have hcard_part : ((T.neighborFinset u).filter (fun w => 5 ≤ T.degree w)).card +
          ((T.neighborFinset u).filter (fun w => T.degree w < 5)).card = T.degree u := by
        have hnot : (T.neighborFinset u).filter (fun w => T.degree w < 5) =
            (T.neighborFinset u).filter (fun w => ¬ (5 ≤ T.degree w)) := by
          ext w; simp [not_le]
        rw [hnot, Finset.card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨k, hk⟩ := heven u
      omega
    let V4 := Finset.univ.filter (fun u : Fin 23 => T.degree u = 4)
    let V6 := Finset.univ.filter (fun u : Fin 23 => T.degree u = 6)
    have hpart_V : V4.card + V6.card = 23 := by
      have hV6 : V6 = Finset.univ.filter (fun u : Fin 23 => ¬ (T.degree u = 4)) := by
        ext u; simp only [V6, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases h46 u with h | h <;> simp [h]
      rw [hV6, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hsum_V : 4 * V4.card + 6 * V6.card = 102 := by
      have hhs := sum_degree_eq_two_mul_edgeCount T
      have hsplit : ∑ u : Fin 23, T.degree u =
          (∑ u ∈ V4, T.degree u) + (∑ u ∈ V6, T.degree u) := by
        have hdisj : Disjoint V4 V6 := by
          rw [Finset.disjoint_left]; intro u h4 h6
          simp only [V4, V6, Finset.mem_filter, Finset.mem_univ, true_and] at h4 h6; omega
        have hun : V4 ∪ V6 = Finset.univ := by
          ext u; simp only [V4, V6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact h46 u
        rw [← Finset.sum_union hdisj, hun]
      have h4s : ∑ u ∈ V4, T.degree u = 4 * V4.card := by
        have : ∑ u ∈ V4, T.degree u = ∑ _u ∈ V4, 4 :=
          Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
      have h6s : ∑ u ∈ V6, T.degree u = 6 * V6.card := by
        have : ∑ u ∈ V6, T.degree u = ∑ _u ∈ V6, 6 :=
          Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hV4_18 : V4.card = 18 := by omega
    have hV6_5 : V6.card = 5 := by omega
    have hdeg6_ge3 : ∀ u ∈ V4, 3 ≤ ((T.neighborFinset u).filter (fun w => w ∈ V6)).card := by
      intro u hu4
      have hdu : T.degree u = 4 := (Finset.mem_filter.mp hu4).2
      let R := (Finset.univ.erase u).filter (fun x => ¬ T.Adj u x)
      have hRcard : R.card = 18 := by
        have hpart : ((Finset.univ.erase u).filter (fun x => T.Adj u x)).card + R.card = 22 := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin]
        have hnbr : (Finset.univ.erase u).filter (fun x => T.Adj u x) = T.neighborFinset u := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨(T.ne_of_adj h).symm, h⟩⟩
        rw [hnbr, SimpleGraph.card_neighborFinset_eq_degree, hdu] at hpart
        omega
      have hRsub : R ⊆ (T.neighborFinset u).biUnion (fun w => (T.neighborFinset w).erase u) := by
        intro x hxR
        have hxne : x ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hxR).1).1
        have hxnadj : ¬ T.Adj u x := (Finset.mem_filter.mp hxR).2
        obtain ⟨w, huw, hwx⟩ := maximal_cliqueFree3_common_neighbor T hmax u x hxne.symm hxnadj
        rw [Finset.mem_biUnion]
        exact ⟨w, (SimpleGraph.mem_neighborFinset T u w).mpr huw,
          Finset.mem_erase.mpr ⟨hxne, (SimpleGraph.mem_neighborFinset T w x).mpr hwx⟩⟩
      have hsum_ge : 18 ≤ ∑ w ∈ T.neighborFinset u, (T.degree w - 1) := by
        calc 18 = R.card := hRcard.symm
          _ ≤ ((T.neighborFinset u).biUnion (fun w => (T.neighborFinset w).erase u)).card :=
              Finset.card_le_card hRsub
          _ ≤ ∑ w ∈ T.neighborFinset u, ((T.neighborFinset w).erase u).card := Finset.card_biUnion_le
          _ = ∑ w ∈ T.neighborFinset u, (T.degree w - 1) := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have huw : u ∈ T.neighborFinset w :=
                (SimpleGraph.mem_neighborFinset T w u).mpr ((SimpleGraph.mem_neighborFinset T u w).mp hw).symm
              rw [Finset.card_erase_of_mem huw, SimpleGraph.card_neighborFinset_eq_degree]
      have hsum_eq : ∑ w ∈ T.neighborFinset u, (T.degree w - 1) =
          12 + 2 * ((T.neighborFinset u).filter (fun w => w ∈ V6)).card := by
        have h1 : ∑ w ∈ T.neighborFinset u, (T.degree w - 1) =
            ∑ w ∈ T.neighborFinset u, (3 + if w ∈ V6 then 2 else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rcases h46 w with h | h <;> simp [V6, h]
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
            hdu, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        omega
      omega
    have hlower : 54 ≤ ∑ u ∈ V4, ((T.neighborFinset u).filter (fun w => w ∈ V6)).card := by
      calc 54 = ∑ _u ∈ V4, 3 := by rw [Finset.sum_const, hV4_18, smul_eq_mul]
        _ ≤ ∑ u ∈ V4, ((T.neighborFinset u).filter (fun w => w ∈ V6)).card := Finset.sum_le_sum hdeg6_ge3
    have hupper : ∑ u ∈ V4, ((T.neighborFinset u).filter (fun w => w ∈ V6)).card ≤ 30 := by
      have h1 : ∑ u ∈ V4, ((T.neighborFinset u).filter (fun w => w ∈ V6)).card =
          ∑ u ∈ V4, ∑ w ∈ V6, if T.Adj u w then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_filter,
            show T.neighborFinset u = Finset.univ.filter (fun w => T.Adj u w) by
              ext w; simp [SimpleGraph.mem_neighborFinset],
            Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun w => w ∈ V6) = V6 := by ext w; simp
        conv_rhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by by_cases h1 : T.Adj u w <;> by_cases h2 : w ∈ V6 <;> simp [h1, h2]
      rw [h1, Finset.sum_comm]
      calc ∑ w ∈ V6, ∑ u ∈ V4, (if T.Adj u w then (1 : ℕ) else 0)
        _ ≤ ∑ w ∈ V6, ∑ u : Fin 23, (if T.Adj w u then (1 : ℕ) else 0) := by
            refine Finset.sum_le_sum fun w _ => ?_
            calc ∑ u ∈ V4, (if T.Adj u w then (1 : ℕ) else 0)
              _ = ∑ u ∈ V4, (if T.Adj w u then (1 : ℕ) else 0) :=
                  Finset.sum_congr rfl fun u _ => by simp [T.adj_comm]
              _ ≤ ∑ u : Fin 23, (if T.Adj w u then (1 : ℕ) else 0) :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ V4)
        _ = ∑ w ∈ V6, T.degree w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
                show T.neighborFinset w = Finset.univ.filter (fun u => T.Adj w u) by
                  ext u; simp [SimpleGraph.mem_neighborFinset],
                Finset.sum_filter]
        _ = 30 := by
            have : ∑ w ∈ V6, T.degree w = ∑ _w ∈ V6, 6 :=
              Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
            rw [this, Finset.sum_const, hV6_5, smul_eq_mul]
    omega
  have he54 : 54 ≤ edgeCount T := by
    by_contra hlt
    have hle53 : edgeCount T ≤ 53 := by omega
    have hge4 : ∀ u : Fin 23, 4 ≤ T.degree u := by
      intro u
      have h3u := (hdeg u).1
      by_contra hlt4
      have h3eq : T.degree u = 3 := by omega
      have := h3 u h3eq
      omega
    have hle8 : ∀ u : Fin 23, T.degree u ≤ 8 := by
      intro u
      have hind_u : ∀ x ∈ T.neighborFinset u, ∀ y ∈ T.neighborFinset u, ¬ T.Adj x y := by
        intro x hx y hy hxy
        rw [SimpleGraph.mem_neighborFinset] at hx hy
        exact hmax.prop {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)
      have hrg_u := hrg (T.neighborFinset u) hind_u
      have hcard_part : ((T.neighborFinset u).filter (fun w => 5 ≤ T.degree w)).card +
          ((T.neighborFinset u).filter (fun w => T.degree w < 5)).card = T.degree u := by
        have hnot : (T.neighborFinset u).filter (fun w => T.degree w < 5) =
            (T.neighborFinset u).filter (fun w => ¬ (5 ≤ T.degree w)) := by
          ext w; simp [not_le]
        rw [hnot, Finset.card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    -- Domination bound for any vertex u: 22 - 4 * d(u) <= sum_{w in N(u)} (d(w) - 4)
    have hdom_gen : ∀ u : Fin 23, 22 ≤ 4 * T.degree u + ∑ w ∈ T.neighborFinset u, (T.degree w - 4) := by
      intro u
      let R := (Finset.univ.erase u).filter (fun x => ¬ T.Adj u x)
      have hRcard : R.card + T.degree u = 22 := by
        have hpart : ((Finset.univ.erase u).filter (fun x => T.Adj u x)).card + R.card = 22 := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin]
        have hnbr : (Finset.univ.erase u).filter (fun x => T.Adj u x) = T.neighborFinset u := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨(T.ne_of_adj h).symm, h⟩⟩
        rw [hnbr, SimpleGraph.card_neighborFinset_eq_degree] at hpart
        omega
      have hRsub : R ⊆ (T.neighborFinset u).biUnion (fun w => (T.neighborFinset w).erase u) := by
        intro x hxR
        have hxne : x ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hxR).1).1
        have hxnadj : ¬ T.Adj u x := (Finset.mem_filter.mp hxR).2
        obtain ⟨w, huw, hwx⟩ := maximal_cliqueFree3_common_neighbor T hmax u x hxne.symm hxnadj
        rw [Finset.mem_biUnion]
        exact ⟨w, (SimpleGraph.mem_neighborFinset T u w).mpr huw,
          Finset.mem_erase.mpr ⟨hxne, (SimpleGraph.mem_neighborFinset T w x).mpr hwx⟩⟩
      have hsum_ge : R.card ≤ ∑ w ∈ T.neighborFinset u, (T.degree w - 1) := by
        calc R.card ≤ ((T.neighborFinset u).biUnion (fun w => (T.neighborFinset w).erase u)).card :=
              Finset.card_le_card hRsub
          _ ≤ ∑ w ∈ T.neighborFinset u, ((T.neighborFinset w).erase u).card := Finset.card_biUnion_le
          _ = ∑ w ∈ T.neighborFinset u, (T.degree w - 1) := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have huw : u ∈ T.neighborFinset w :=
                (SimpleGraph.mem_neighborFinset T w u).mpr ((SimpleGraph.mem_neighborFinset T u w).mp hw).symm
              rw [Finset.card_erase_of_mem huw, SimpleGraph.card_neighborFinset_eq_degree]
      have hshift : ∑ w ∈ T.neighborFinset u, (T.degree w - 1) =
          3 * T.degree u + ∑ w ∈ T.neighborFinset u, (T.degree w - 4) := by
        have h1 : ∑ w ∈ T.neighborFinset u, (T.degree w - 1) =
            ∑ w ∈ T.neighborFinset u, (3 + (T.degree w - 4)) := by
          refine Finset.sum_congr rfl fun w _ => by have := hge4 w; omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
            smul_eq_mul, mul_comm]
      omega
    let V45 := Finset.univ.filter (fun u : Fin 23 => T.degree u ≤ 5)
    have hlower : ∑ u : Fin 23, (if T.degree u = 4 then (6 : ℕ) else if T.degree u = 5 then 2 else 0) ≤
        ∑ w : Fin 23, T.degree w * (T.degree w - 4) := by
      have h1 : ∑ u : Fin 23, (if T.degree u = 4 then (6 : ℕ) else if T.degree u = 5 then 2 else 0) ≤
          ∑ u : Fin 23, ∑ w ∈ T.neighborFinset u, (T.degree w - 4) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hd := hdom_gen u
        by_cases h4 : T.degree u = 4
        · rw [if_pos h4]; omega
        · rw [if_neg h4]
          by_cases h5' : T.degree u = 5
          · rw [if_pos h5']; omega
          · rw [if_neg h5']; exact Nat.zero_le _
      have h2 : ∑ u : Fin 23, ∑ w ∈ T.neighborFinset u, (T.degree w - 4) =
          ∑ w : Fin 23, T.degree w * (T.degree w - 4) := by
        have h2a : ∑ u : Fin 23, ∑ w ∈ T.neighborFinset u, (T.degree w - 4) =
            ∑ u : Fin 23, ∑ w : Fin 23, if T.Adj u w then (T.degree w - 4) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [show T.neighborFinset u = Finset.univ.filter (fun w => T.Adj u w) by
                ext w; simp [SimpleGraph.mem_neighborFinset],
              Finset.sum_filter]
        rw [h2a, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hsym : ∑ u : Fin 23, (if T.Adj u w then (T.degree w - 4) else 0) =
            ∑ u : Fin 23, (if T.Adj w u then (T.degree w - 4) else 0) :=
          Finset.sum_congr rfl fun u _ => by simp [T.adj_comm]
        rw [hsym, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
            show Finset.univ.filter (fun u => T.Adj w u) = T.neighborFinset w by
              ext u; simp [SimpleGraph.mem_neighborFinset],
            SimpleGraph.card_neighborFinset_eq_degree]
      omega
    have hpoint : ∑ w : Fin 23,
        2 * (T.degree w * (T.degree w - 4) +
          (if T.degree w = 4 then (0 : ℕ) else if T.degree w = 5 then 4 else 6)) ≤
        ∑ w : Fin 23, 19 * (T.degree w - 4) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have h4 := hge4 w
      have h8 := hle8 w
      interval_cases (T.degree w) <;> norm_num
    have hcompl : (∑ w : Fin 23, if T.degree w = 4 then (6 : ℕ) else if T.degree w = 5 then 2 else 0) +
        (∑ w : Fin 23, if T.degree w = 4 then (0 : ℕ) else if T.degree w = 5 then 4 else 6) = 138 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ w : Fin 23,
          (if T.degree w = 4 then (6 : ℕ) else if T.degree w = 5 then 2 else 0) +
          (if T.degree w = 4 then (0 : ℕ) else if T.degree w = 5 then 4 else 6) = 6 := by
        intro w; by_cases h4 : T.degree w = 4 <;> by_cases h5' : T.degree w = 5 <;> simp [h4, h5']
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hexc : ∑ w : Fin 23, (T.degree w - 4) ≤ 14 := by
      have hhs := sum_degree_eq_two_mul_edgeCount T
      have hadd : (∑ w : Fin 23, (T.degree w - 4)) + 92 = ∑ w : Fin 23, T.degree w := by
        have h92 : (92 : ℕ) = ∑ _w : Fin 23, 4 := by simp
        rw [h92, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => by have := hge4 w; omega
      omega
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hpoint
    omega
  by_cases hhom : ∃ φ : Fin 23 → Fin 5, ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i
  · obtain ⟨φ, hφ⟩ := hhom
    exact h1_of_maximal_hom_C5 T hmax v hv7 φ hφ
  by_cases hdense : ∃ w : Fin 23,
      22 * (23 * edgeCount T - 460) <
        22 * (T.degree w) ^ 2 + (2 * edgeCount T - T.degree w) ^ 2
  · obtain ⟨w, hw⟩ := hdense
    have hwd : T.degree w ≤ 2 * edgeCount T := by
      have := hΔ w; omega
    exact h1_of_dense_with_low_degree T hmax.prop w hwd hw
  push Not at hdense
  by_cases h107 : edgeCount T = 107
  · have hv7' : T.degree v = 7 := by
      have hdv := hdense v
      rw [h107] at hdv
      have : T.degree v ≤ 7 := hv7
      interval_cases (T.degree v) <;> omega
    -- Integer convexity: for every u ≠ v, d(u)^2 + 90 >= 19 * d(u) (since (d-9)(d-10) >= 0)
    have hconv : ∑ u ∈ Finset.univ.erase v, (T.degree u ^ 2 + 90) ≥
        ∑ u ∈ Finset.univ.erase v, 19 * T.degree u := by
      refine Finset.sum_le_sum fun u _ => ?_
      have : (T.degree u : ℤ) ^ 2 + 90 ≥ 19 * (T.degree u : ℤ) := by
        have hsq : ((T.degree u : ℤ) - 9) * ((T.degree u : ℤ) - 10) ≥ 0 := by
          by_cases h : (T.degree u : ℤ) ≤ 9
          · nlinarith
          · have : (10 : ℤ) ≤ T.degree u := by omega
            nlinarith
        linarith
      exact_mod_cast this
    have hsum_er : ∑ u ∈ Finset.univ.erase v, T.degree u = 207 := by
      have hhs := sum_degree_eq_two_mul_edgeCount T
      have hadd := Finset.add_sum_erase Finset.univ (fun u => T.degree u) (Finset.mem_univ v)
      omega
    have hsq_ge : 2002 ≤ ∑ u : Fin 23, T.degree u ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, hsum_er] at hconv
      have hadd := Finset.add_sum_erase Finset.univ (fun u => T.degree u ^ 2) (Finset.mem_univ v)
      rw [hv7'] at hadd
      omega
    -- Contradict neighborhood-cut sum: 23 * e - sum d(u)^2 <= 459 < 460
    have hsum_nb : ∑ u : Fin 23, monoCost T (fun w => decide (T.Adj u w)) +
        ∑ u : Fin 23, T.degree u ^ 2 = 23 * edgeCount T := by
      have hterm : ∀ u : Fin 23,
          monoCost T (fun w => decide (T.Adj u w)) + ∑ w ∈ T.neighborFinset u, T.degree w = edgeCount T := by
        intro u
        have h2m : 2 * monoCost T (fun w => decide (T.Adj u w)) =
            ∑ i : Fin 23, ∑ j : Fin 23,
              if T.Adj i j ∧ ¬ T.Adj u i ∧ ¬ T.Adj u j then (1 : ℕ) else 0 := by
          unfold monoCost
          have hlt' : ∑ i : Fin 23, ∑ j : Fin 23,
              (if i < j ∧ T.Adj i j ∧ decide (T.Adj u i) = decide (T.Adj u j) then (1 : ℕ) else 0) =
              ∑ i : Fin 23, ∑ j : Fin 23,
              (if j < i ∧ T.Adj i j ∧ decide (T.Adj u i) = decide (T.Adj u j) then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : j < i ∧ T.Adj j i ∧ decide (T.Adj u j) = decide (T.Adj u i)
            · rw [if_pos h, if_pos ⟨h.1, h.2.1.symm, h.2.2.symm⟩]
            · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩)]
          rw [two_mul]
          conv_lhs => rhs; rw [hlt']
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : T.Adj i j
          · have hne : i ≠ j := T.ne_of_adj hadj
            by_cases hui : T.Adj u i <;> by_cases huj : T.Adj u j
            · exact absurd (SimpleGraph.is3Clique_triple_iff.mpr ⟨hui, huj, hadj⟩) (hmax.prop {u, i, j})
            · simp [hadj, hui, huj]
            · simp [hadj, hui, huj]
            · rcases lt_or_gt_of_ne hne with h | h
              · simp [hadj, hui, huj, h, not_lt.mpr (le_of_lt h)]
              · simp [hadj, hui, huj, h, not_lt.mpr (le_of_lt h)]
          · simp [hadj]
        have h2e : 2 * edgeCount T = ∑ i : Fin 23, ∑ j : Fin 23, if T.Adj i j then (1 : ℕ) else 0 := by
          rw [← sum_degree_eq_two_mul_edgeCount T]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
              show T.neighborFinset i = Finset.univ.filter (fun j => T.Adj i j) by
                ext j; simp [SimpleGraph.mem_neighborFinset],
              Finset.sum_filter]
        have hpart : ∑ i : Fin 23, ∑ j : Fin 23, (if T.Adj i j then (1 : ℕ) else 0) =
            (∑ i : Fin 23, ∑ j : Fin 23, if T.Adj i j ∧ ¬ T.Adj u i ∧ ¬ T.Adj u j then (1 : ℕ) else 0) +
            2 * ∑ w ∈ T.neighborFinset u, T.degree w := by
          have h1 : ∀ i j : Fin 23,
              (if T.Adj i j then (1 : ℕ) else 0) =
              (if T.Adj i j ∧ ¬ T.Adj u i ∧ ¬ T.Adj u j then (1 : ℕ) else 0) +
              (if T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0) +
              (if T.Adj u j ∧ T.Adj j i then (1 : ℕ) else 0) := by
            intro i j
            by_cases hadj : T.Adj i j
            · by_cases hui : T.Adj u i <;> by_cases huj : T.Adj u j
              · exact absurd (SimpleGraph.is3Clique_triple_iff.mpr ⟨hui, huj, hadj⟩) (hmax.prop {u, i, j})
              · simp [hadj, hadj.symm, hui, huj]
              · simp [hadj, hadj.symm, hui, huj]
              · simp [hadj, hui, huj]
            · have hn' : ¬ T.Adj j i := fun h => hadj h.symm
              simp [hadj, hn']
          simp_rw [h1, Finset.sum_add_distrib]
          have hsym : (∑ i : Fin 23, ∑ j : Fin 23, if T.Adj u j ∧ T.Adj j i then (1 : ℕ) else 0) =
              (∑ i : Fin 23, ∑ j : Fin 23, if T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
          rw [hsym]
          have hN : (∑ i : Fin 23, ∑ j : Fin 23, if T.Adj u i ∧ T.Adj i j then (1 : ℕ) else 0) =
              ∑ w ∈ T.neighborFinset u, T.degree w := by
            rw [show T.neighborFinset u = Finset.univ.filter (fun w => T.Adj u w) by
                  ext w; simp [SimpleGraph.mem_neighborFinset],
                Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hui : T.Adj u i
            · simp only [hui, true_and, if_pos]
              rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
                  show T.neighborFinset i = Finset.univ.filter (fun j => T.Adj i j) by
                    ext j; simp [SimpleGraph.mem_neighborFinset],
                  Finset.sum_filter]
            · simp [hui]
          omega
        omega
      have hsum_all := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => hterm u
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_all
      have hsq_eq : ∑ u : Fin 23, ∑ w ∈ T.neighborFinset u, T.degree w = ∑ u : Fin 23, T.degree u ^ 2 := by
        have h1 : ∑ u : Fin 23, ∑ w ∈ T.neighborFinset u, T.degree w =
            ∑ u : Fin 23, ∑ w : Fin 23, if T.Adj u w then T.degree w else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [show T.neighborFinset u = Finset.univ.filter (fun w => T.Adj u w) by
                ext w; simp [SimpleGraph.mem_neighborFinset],
              Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hsym : ∑ u : Fin 23, (if T.Adj u w then T.degree w else 0) =
            ∑ u : Fin 23, (if T.Adj w u then T.degree w else 0) :=
          Finset.sum_congr rfl fun u _ => by simp [T.adj_comm]
        rw [hsym, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
            show Finset.univ.filter (fun u => T.Adj w u) = T.neighborFinset w by
              ext u; simp [SimpleGraph.mem_neighborFinset],
            SimpleGraph.card_neighborFinset_eq_degree, sq]
      rw [hsq_eq] at hsum_all
      exact hsum_all
    by_contra hno
    push Not at hno
    have hge : 460 ≤ ∑ u : Fin 23, monoCost T (fun w => decide (T.Adj u w)) := by
      calc 460 = ∑ _u : Fin 23, 20 := by simp
        _ ≤ ∑ u : Fin 23, monoCost T (fun w => decide (T.Adj u w)) :=
            Finset.sum_le_sum fun u _ => hno (fun w => decide (T.Adj u w))
    omega
  have he106 : edgeCount T ≤ 106 := by omega
  exact hcore T hmax hdeg ⟨v, hv7⟩ hα hrg htwo_indep htwo_maj hflip hodd he54 he106 h3 hdense hhom

/-- If `T` is edge-maximal triangle-free on `Fin 23` with `∃ v, T.degree v ≤ 7`, and `I` is an
independent set of size `≤ 19` whose complement `V \ I` is bipartite `(A, B)` missing at most `4`
edges between `A` and `B`, then `T` admits a 2-coloring with `monoCost T c ≤ 19`.
Proof: if every `u ∈ I` has `min(d_A(u), d_B(u)) ≤ 1`, coloring `A` `true`, `B` `false`, and `I`
greedily gives `monoCost ≤ |I| ≤ 19`. Otherwise some `u₀ ∈ I` has `d_A(u₀) = 2` and `d_B(u₀) = 2`,
accounting for all `4` missing edges between `A` and `B`, which forces `T` to be `C₅`-homomorphic
and closes the case via `h1_of_maximal_hom_C5`. -/

def H1 : Prop :=
  ∀ T : SimpleGraph (Fin 23),
  Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
  (∀ u, 3 ≤ T.degree u ∧ T.degree u ≤ 12) →
  (∃ v, T.degree v ≤ 7) →
  (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → I.card ≤ 13) →
  54 ≤ (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) →
  (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≤ 70 →
  (¬ ∃ φ : Fin 23 → Fin 5, ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i) →
  ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

def H2 : Prop :=
  ∀ T : SimpleGraph (Fin 23),
  Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
  (∀ u, 3 ≤ T.degree u ∧ T.degree u ≤ 12) →
  (∃ v, T.degree v ≤ 7) →
  (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → I.card ≤ 13) →
  71 ≤ (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) →
  (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≤ 88 →
  (¬ ∃ φ : Fin 23 → Fin 5, ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i) →
  ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

def H3 : Prop :=
  ∀ T : SimpleGraph (Fin 23),
  Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
  (∀ u, 3 ≤ T.degree u ∧ T.degree u ≤ 12) →
  (∃ v, T.degree v ≤ 7) →
  (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → I.card ≤ 13) →
  89 ≤ (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) →
  (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≤ 106 →
  (¬ ∃ φ : Fin 23 → Fin 5, ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i) →
  ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3
  refine h1_of_core_regime fun T hmax hdeg hv hα _ _ _ _ _ he54 he106 _ _ hC5 => ?_
  by_cases h70 : edgeCount T ≤ 70
  · exact h1 T hmax hdeg hv hα he54 h70 hC5
  · by_cases h88 : edgeCount T ≤ 88
    · exact h2 T hmax hdeg hv hα (show 71 ≤ edgeCount T by omega) h88 hC5
    · exact h3 T hmax hdeg hv hα (show 89 ≤ edgeCount T by omega) he106 hC5

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1_H1_R1
