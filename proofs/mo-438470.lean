import OMAStatements.S_mo_438470
import Mathlib

open Finset

namespace OMA.S_mo_438470

open scoped Classical



noncomputable section

section Basic
variable {K : Type} [Field K]

abbrev V3 (K : Type) := K × K × K

def det3 (a b c : V3 K) : K :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1)
    + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

def dot (a b : V3 K) : K := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def cross (a b : V3 K) : V3 K :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

lemma det3_eq_dot (v a b : V3 K) : det3 v a b = dot v (cross a b) := by
  simp only [det3, dot, cross]; ring

lemma det3_eq_dot' (a b c : V3 K) : det3 a b c = dot (cross a b) c := by
  simp only [det3, dot, cross]; ring

lemma det3_cyc (a b c : V3 K) : det3 a b c = det3 b c a := by
  simp only [det3]; ring

lemma det3_swap12 (a b c : V3 K) : det3 a b c = - det3 b a c := by
  simp only [det3]; ring

lemma det3_swap23 (a b c : V3 K) : det3 a b c = - det3 a c b := by
  simp only [det3]; ring

lemma det3_smul1 (s : K) (a b c : V3 K) : det3 (s • a) b c = s * det3 a b c := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma det3_smul2 (s : K) (a b c : V3 K) : det3 a (s • b) c = s * det3 a b c := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma det3_smul3 (s : K) (a b c : V3 K) : det3 a b (s • c) = s * det3 a b c := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma det3_zero1 (b c : V3 K) : det3 0 b c = 0 := by
  simp [det3]

lemma det3_self12 (a c : V3 K) : det3 a a c = 0 := by
  simp only [det3]; ring

lemma dot_comm (a b : V3 K) : dot a b = dot b a := by
  simp only [dot]; ring

lemma dot_add (n a b : V3 K) : dot n (a + b) = dot n a + dot n b := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

lemma dot_sub (n a b : V3 K) : dot n (a - b) = dot n a - dot n b := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

lemma dot_smul (n a : V3 K) (s : K) : dot n (s • a) = s * dot n a := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma dot_zero (n : V3 K) : dot n 0 = 0 := by simp [dot]

lemma cross_zero_left (a : V3 K) : cross 0 a = 0 := by
  simp [cross]

lemma cross_self (a : V3 K) : cross a a = 0 := by
  simp only [cross]; ext <;> simp <;> ring

lemma cross_anti (a b : V3 K) : cross a b = - cross b a := by
  simp only [cross]; ext <;> simp <;> ring

lemma cross_smul_left (s : K) (a b : V3 K) : cross (s • a) b = s • cross a b := by
  simp only [cross]; ext <;> simp <;> ring

lemma cross_smul_right (s : K) (a b : V3 K) : cross a (s • b) = s • cross a b := by
  simp only [cross]; ext <;> simp <;> ring

lemma dot_cross_left (a b : V3 K) : dot a (cross a b) = 0 := by
  simp only [dot, cross]; ring

lemma dot_cross_right (a b : V3 K) : dot b (cross a b) = 0 := by
  simp only [dot, cross]; ring

/-- `(a × b) × v = (a·v) b - (b·v) a`. -/
lemma cross_cross (a b v : V3 K) : cross (cross a b) v = dot a v • b - dot b v • a := by
  simp only [cross, dot]; ext <;> simp <;> ring

/-- `(a × b) × (a × c) = det(a,b,c) a`. -/
lemma cross_cross_cross (a b c : V3 K) : cross (cross a b) (cross a c) = det3 a b c • a := by
  simp only [cross, det3]; ext <;> simp <;> ring

/-- `(a × b) × (c × d) = det(a,b,d) c - det(a,b,c) d`. -/
lemma cross_cross_cross' (a b c d : V3 K) :
    cross (cross a b) (cross c d) = det3 a b d • c - det3 a b c • d := by
  simp only [cross, det3]; ext <;> simp <;> ring

lemma parallel {w v : V3 K} (h : cross w v = 0) (hw : w ≠ 0) : ∃ t : K, v = t • w := by
  obtain ⟨w1, w2, w3⟩ := w
  obtain ⟨v1, v2, v3⟩ := v
  simp only [cross, Prod.mk_eq_zero, sub_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  by_cases e1 : w1 = 0
  · subst e1
    by_cases e2 : w2 = 0
    · subst e2
      have e3 : w3 ≠ 0 := by rintro rfl; exact hw rfl
      refine ⟨v3 / w3, ?_, ?_, ?_⟩
      · have : w3 * v1 = w3 * 0 := by linear_combination h2
        simpa using mul_left_cancel₀ e3 this
      · have : w3 * v2 = w3 * 0 := by linear_combination -h1
        simpa using mul_left_cancel₀ e3 this
      · field_simp
    · refine ⟨v2 / w2, ?_, ?_, ?_⟩
      · have : w2 * v1 = w2 * 0 := by linear_combination -h3
        simpa using mul_left_cancel₀ e2 this
      · field_simp
      · rw [div_mul_eq_mul_div, eq_div_iff e2]; linear_combination h1
  · refine ⟨v1 / w1, ?_, ?_, ?_⟩
    · field_simp
    · rw [div_mul_eq_mul_div, eq_div_iff e1]; linear_combination h3
    · rw [div_mul_eq_mul_div, eq_div_iff e1]; linear_combination -h2

lemma parallel_iff {w v : V3 K} (hw : w ≠ 0) : cross w v = 0 ↔ ∃ t : K, v = t • w := by
  constructor
  · exact fun h => parallel h hw
  · rintro ⟨t, rfl⟩; rw [cross_smul_right, cross_self, smul_zero]

/-- Two planes through `0` with normals `a, b` (with `a × b ≠ 0`) meet in the line spanned by `a × b`. -/
lemma two_planes {a b : V3 K} (hab : cross a b ≠ 0) (v : V3 K) :
    (dot a v = 0 ∧ dot b v = 0) ↔ cross (cross a b) v = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; rw [cross_cross, h1, h2]; simp
  · intro h
    obtain ⟨t, rfl⟩ := parallel h hab
    rw [dot_smul, dot_smul, dot_cross_left, dot_cross_right]; simp

variable [Fintype K]

lemma card_V3 : Fintype.card (V3 K) = Fintype.card K ^ 3 := by
  simp [Fintype.card_prod]; ring

/-- A plane `{v | n·v = 0}` with `n ≠ 0` has `q^2` points. -/
lemma card_plane {n : V3 K} (hn : n ≠ 0) :
    (univ.filter (fun v : V3 K => dot n v = 0)).card = Fintype.card K ^ 2 := by
  obtain ⟨t0, ht0⟩ : ∃ t0 : V3 K, dot n t0 = 1 := by
    obtain ⟨n1, n2, n3⟩ := n
    by_cases e1 : n1 = 0
    · by_cases e2 : n2 = 0
      · have e3 : n3 ≠ 0 := by rintro rfl; exact hn (by simp [e1, e2])
        exact ⟨(0, 0, n3⁻¹), by simp [dot, e3]⟩
      · exact ⟨(0, n2⁻¹, 0), by simp [dot, e2]⟩
    · exact ⟨(n1⁻¹, 0, 0), by simp [dot, e1]⟩
  have hfib : ∀ c : K, (univ.filter (fun v : V3 K => dot n v = c)).card
      = (univ.filter (fun v : V3 K => dot n v = 0)).card := by
    intro c
    refine Finset.card_nbij' (fun v => v - c • t0) (fun v => v + c • t0) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rw [dot_sub, dot_smul, ht0, hv]; ring
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rw [dot_add, dot_smul, ht0, hv]; ring
    · intro v _; simp
    · intro v _; simp
  have htot : (univ : Finset (V3 K)).card
      = ∑ c : K, (univ.filter (fun v : V3 K => dot n v = c)).card :=
    card_eq_sum_card_fiberwise (by simp)
  simp only [hfib, sum_const, card_univ, smul_eq_mul, card_V3] at htot
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have : Fintype.card K * Fintype.card K ^ 2
      = Fintype.card K * (univ.filter (fun v : V3 K => dot n v = 0)).card := by
    rw [← htot]; ring
  exact (Nat.eq_of_mul_eq_mul_left hq this).symm

/-- A line `{v | w × v = 0}` with `w ≠ 0` has `q` points. -/
lemma card_line {w : V3 K} (hw : w ≠ 0) :
    (univ.filter (fun v : V3 K => cross w v = 0)).card = Fintype.card K := by
  have : univ.filter (fun v : V3 K => cross w v = 0) = univ.image (fun t : K => t • w) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_image, parallel_iff hw]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
  rw [this, card_image_of_injective, card_univ]
  intro s t hst
  exact smul_left_injective K hw hst

end Basic


section Arcs
variable {K : Type} [Field K]

def IsArc {n : ℕ} (u : Fin n → V3 K) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (u i) (u j) (u k) ≠ 0

def Good {n : ℕ} (v : V3 K) (u : Fin n → V3 K) : Prop :=
  ∀ j k, j ≠ k → det3 v (u j) (u k) ≠ 0

lemma isArc_cons {n : ℕ} (v : V3 K) (u : Fin n → V3 K) :
    IsArc (Fin.cons v u : Fin (n+1) → V3 K) ↔ IsArc u ∧ Good v u := by
  constructor
  · intro h
    refine ⟨fun i j k hij hik hjk => ?_, fun j k hjk => ?_⟩
    · have := h i.succ j.succ k.succ (by simpa using hij) (by simpa using hik) (by simpa using hjk)
      simpa using this
    · have := h 0 j.succ k.succ (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero k).symm
        (by simpa using hjk)
      simpa using this
  · rintro ⟨hu, hv⟩ i j k hij hik hjk
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        induction k using Fin.cases with
        | zero => exact absurd rfl hik
        | succ k => simpa using hv j k (fun h => hjk (by rw [h]))
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        induction k using Fin.cases with
        | zero => exact absurd rfl hjk
        | succ k =>
          simp only [Fin.cons_succ, Fin.cons_zero]
          rw [det3_swap12, neg_ne_zero]
          exact hv i k (fun h => hik (by rw [h]))
      | succ j =>
        induction k using Fin.cases with
        | zero =>
          simp only [Fin.cons_succ, Fin.cons_zero]
          rw [det3_cyc, det3_cyc]
          exact hv i j (fun h => hij (by rw [h]))
        | succ k =>
          simp only [Fin.cons_succ]
          exact hu i j k (fun h => hij (by rw [h])) (fun h => hik (by rw [h]))
            (fun h => hjk (by rw [h]))

variable [Fintype K]

def arcs (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset (Fin n → V3 K) := univ.filter IsArc

lemma card_arcs_succ (n : ℕ) :
    (arcs K (n+1)).card = ∑ u ∈ arcs K n, (univ.filter (fun v : V3 K => Good v u)).card := by
  unfold arcs
  rw [card_filter, ← (Fin.consEquiv (fun _ : Fin (n+1) => V3 K)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, sum_filter]
  refine sum_congr rfl (fun u _ => ?_)
  rw [card_filter]
  split_ifs with hu
  · refine sum_congr rfl (fun v _ => ?_)
    simp [Fin.consEquiv, isArc_cons, hu]
  · simp [Fin.consEquiv, isArc_cons, hu]

end Arcs

section IE

def trip {I : Type*} [DecidableEq I] (s : Finset I) : Finset (I × I × I) :=
  (s ×ˢ s ×ˢ s).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

lemma card_trip {I : Type*} [DecidableEq I] (s : Finset I) :
    (trip s).card = s.card * ((s.card - 1) * (s.card - 1) - (s.card - 1)) := by
  unfold trip
  rw [card_filter, sum_product]
  have : ∀ i ∈ s, (∑ b ∈ s ×ˢ s,
      if (i, b).1 ≠ (i, b).2.1 ∧ (i, b).1 ≠ (i, b).2.2 ∧ (i, b).2.1 ≠ (i, b).2.2 then 1 else 0)
      = (s.card - 1) * (s.card - 1) - (s.card - 1) := by
    intro i hi
    rw [← card_filter]
    have : (s ×ˢ s).filter (fun b => (i, b).1 ≠ (i, b).2.1 ∧ (i, b).1 ≠ (i, b).2.2 ∧
        (i, b).2.1 ≠ (i, b).2.2) = (s.erase i).offDiag := by
      ext ⟨j, k⟩
      simp only [mem_filter, mem_product, mem_offDiag, mem_erase]
      constructor
      · rintro ⟨⟨hj, hk⟩, h1, h2, h3⟩; exact ⟨⟨Ne.symm h1, hj⟩, ⟨Ne.symm h2, hk⟩, h3⟩
      · rintro ⟨⟨h1, hj⟩, ⟨h2, hk⟩, h3⟩; exact ⟨⟨hj, hk⟩, Ne.symm h1, Ne.symm h2, h3⟩
    rw [this, offDiag_card, card_erase_of_mem hi]
  rw [sum_congr rfl this, sum_const, smul_eq_mul]

lemma ie3 {X I : Type*} [DecidableEq I] (X0 : Finset X) (Is : Finset I) (P : I → X → Prop)
    (hle : ∀ x ∈ X0, (Is.filter (fun i => P i x)).card ≤ 3) :
    6 * ((X0.filter (fun x => ∃ i ∈ Is, P i x)).card : ℤ) =
      6 * ∑ i ∈ Is, ((X0.filter (fun x => P i x)).card : ℤ)
      - 3 * ∑ ij ∈ Is.offDiag, ((X0.filter (fun x => P ij.1 x ∧ P ij.2 x)).card : ℤ)
      + ∑ t ∈ trip Is, ((X0.filter (fun x => P t.1 x ∧ P t.2.1 x ∧ P t.2.2 x)).card : ℤ) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm (s := Is), sum_comm (s := Is.offDiag), sum_comm (s := trip Is), mul_sum, mul_sum,
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun x hx => ?_)
  set S := Is.filter (fun i => P i x) with hS
  have h1 : (∑ i ∈ Is, if P i x then (1 : ℤ) else 0) = S.card := by
    rw [sum_boole]
  have h2 : (∑ ij ∈ Is.offDiag, if P ij.1 x ∧ P ij.2 x then (1 : ℤ) else 0) = S.offDiag.card := by
    rw [sum_boole]
    congr 2
    ext ⟨i, j⟩
    simp only [mem_filter, mem_offDiag, hS]
    tauto
  have h3 : (∑ t ∈ trip Is, if P t.1 x ∧ P t.2.1 x ∧ P t.2.2 x then (1 : ℤ) else 0)
      = (trip S).card := by
    rw [sum_boole]
    congr 2
    ext ⟨i, j, k⟩
    simp only [trip, mem_filter, mem_product, hS]
    tauto
  have h0 : (if ∃ i ∈ Is, P i x then (1 : ℤ) else 0) = if 0 < S.card then 1 else 0 := by
    congr 1
    rw [card_pos]
    simp only [hS, Finset.Nonempty, mem_filter]
  rw [h0, h1, h2, h3, offDiag_card, card_trip]
  have hr := hle x hx
  rw [← hS] at hr
  interval_cases S.card <;> norm_num

end IE


section Ext
variable {K : Type} [Field K]

def prs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

def Van {n : ℕ} (u : Fin n → V3 K) (v : V3 K) (p : Fin n × Fin n) : Prop :=
  det3 v (u p.1) (u p.2) = 0

def Gen {n : ℕ} (u : Fin n → V3 K) (v : V3 K) : Prop := ∀ i, cross v (u i) ≠ 0

abbrev Disj {n : ℕ} (p p' : Fin n × Fin n) : Prop :=
  p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2

abbrev PDisj {n : ℕ} (t : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) : Prop :=
  Disj t.1 t.2.1 ∧ Disj t.1 t.2.2 ∧ Disj t.2.1 t.2.2

def Conc {n : ℕ} (u : Fin n → V3 K)
    (t : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) : Prop :=
  ∃ v : V3 K, v ≠ 0 ∧ Van u v t.1 ∧ Van u v t.2.1 ∧ Van u v t.2.2

lemma exists_third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra h
  push_neg at h
  have key : ∀ k : Fin n, k = i ∨ k = j := fun k => by
    by_cases hk : k = i
    · exact Or.inl hk
    · exact Or.inr (h k hk)
  rcases key ⟨0, by omega⟩ with h0 | h0 <;> rcases key ⟨1, by omega⟩ with h1 | h1 <;>
    rcases key ⟨2, by omega⟩ with h2 | h2 <;> simp only [Fin.ext_iff] at h0 h1 h2 <;> omega

lemma arc_cross_ne {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) {i j : Fin n}
    (hij : i ≠ j) : cross (u i) (u j) ≠ 0 := by
  obtain ⟨k, hki, hkj⟩ := exists_third hn i j
  intro h
  apply hu i j k hij (Ne.symm hki) (Ne.symm hkj)
  rw [det3_eq_dot', h]; simp [dot]

lemma arc_ne_zero {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) (i : Fin n) :
    u i ≠ 0 := by
  obtain ⟨j, hji, -⟩ := exists_third hn i i
  intro h
  apply arc_cross_ne hn hu (Ne.symm hji)
  rw [h, cross_zero_left]

lemma det3_of_cross_zero {v a : V3 K} (h : cross v a = 0) (w : V3 K) : det3 v a w = 0 := by
  rw [det3_eq_dot', h]; simp [dot]

/-- if `v ≠ 0` is parallel to `a` and lies on the plane spanned by `b, c`, then `det(a,b,c) = 0`. -/
lemma det3_of_parallel {v a b c : V3 K} (hv : v ≠ 0) (h : cross v a = 0) (hvbc : det3 v b c = 0) :
    det3 a b c = 0 := by
  obtain ⟨s, rfl⟩ := parallel h hv
  rw [det3_smul1, hvbc, mul_zero]

lemma cross_zero_of_two {v x y z : V3 K} (h1 : det3 v x y = 0) (h2 : det3 v x z = 0)
    (h : det3 x y z ≠ 0) : cross v x = 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact h (det3_zero1 _ _)
  have hne : cross (cross x y) (cross x z) ≠ 0 := by
    rw [cross_cross_cross]; exact smul_ne_zero h hx
  rw [det3_eq_dot, dot_comm] at h1 h2
  have := (two_planes hne v).1 ⟨h1, h2⟩
  rw [cross_cross_cross, cross_smul_left] at this
  have hc : cross x v = 0 := (smul_eq_zero.mp this).resolve_left h
  rw [cross_anti, hc, neg_zero]

lemma not_parallel_two {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) {v : V3 K}
    (hv : v ≠ 0) {i j : Fin n} (hij : i ≠ j) (hi : cross v (u i) = 0) (hj : cross v (u j) = 0) :
    False := by
  obtain ⟨s, hs⟩ := parallel hi hv
  obtain ⟨t, ht⟩ := parallel hj hv
  apply arc_cross_ne hn hu hij
  rw [hs, ht, cross_smul_left, cross_smul_right, cross_self, smul_zero, smul_zero]

lemma good_iff {n : ℕ} (hn : 2 ≤ n) (u : Fin n → V3 K) (v : V3 K) :
    Good v u ↔ Gen u v ∧ ¬ ∃ p ∈ prs n, Van u v p := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      exact h i j (Ne.symm hj) (det3_of_cross_zero hi _)
    · rintro ⟨p, hp, hvp⟩
      simp only [prs, mem_filter, mem_univ, true_and] at hp
      exact h p.1 p.2 (ne_of_lt hp) hvp
  · rintro ⟨-, h⟩ j k hjk hv
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact h ⟨(j, k), by simp [prs, hlt], hv⟩
    · refine h ⟨(k, j), by simp [prs, hlt], ?_⟩
      simp only [Van]; rw [det3_swap23, hv, neg_zero]

variable [Fintype K]


def gens {n : ℕ} (u : Fin n → V3 K) : Finset (V3 K) := univ.filter (Gen u)

lemma line_eq {a : V3 K} (ha : a ≠ 0) :
    (univ.filter (fun v : V3 K => cross v a = 0)).card = Fintype.card K := by
  rw [← card_line ha]
  congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
  rw [cross_anti]; exact neg_eq_zero

lemma card_line_erase {a : V3 K} (ha : a ≠ 0) :
    (((univ.filter (fun v : V3 K => cross v a = 0)).erase 0).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
  rw [card_erase_of_mem (by simp [cross_zero_left]), line_eq ha]
  have : 1 ≤ Fintype.card K := Fintype.card_pos
  push_cast [this]; ring

lemma card_gens {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) :
    ((gens u).card : ℤ) = (Fintype.card K : ℤ) ^ 3 - 1 - n * ((Fintype.card K : ℤ) - 1) := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (V3 K))) (p := Gen u)
  rw [card_univ, card_V3] at hsplit
  have hng : univ.filter (fun v => ¬ Gen u v) =
      insert 0 (univ.biUnion (fun i => (univ.filter (fun v : V3 K => cross v (u i) = 0)).erase 0)) := by
    ext v
    simp only [Gen, not_forall, not_not, mem_filter, mem_univ, true_and, mem_insert, mem_biUnion,
      mem_erase]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hv : v = 0
      · exact Or.inl hv
      · exact Or.inr ⟨i, hv, hi⟩
    · rintro (rfl | ⟨i, -, hi⟩)
      · exact ⟨⟨0, by omega⟩, cross_zero_left _⟩
      · exact ⟨i, hi⟩
  have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => (univ.filter (fun v : V3 K => cross v (u i) = 0)).erase 0) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hvi hvj
    exact not_parallel_two hn hu hvi.1 hij hvi.2 hvj.2
  have hcard : ((univ.filter (fun v => ¬ Gen u v)).card : ℤ) = 1 + n * ((Fintype.card K : ℤ) - 1) := by
    rw [hng, card_insert_of_notMem, card_biUnion hdisj]
    · push_cast
      rw [sum_congr rfl (fun i _ => card_line_erase (arc_ne_zero (by omega) hu i))]
      simp; ring
    · simp
  unfold gens
  have : ((univ.filter (Gen u)).card : ℤ) + (univ.filter (fun v => ¬ Gen u v)).card
      = (Fintype.card K : ℤ) ^ 3 := by exact_mod_cast hsplit
  linarith

/-- Two planes `P_p`, `P_p'` with a common index meet only in multiples of the common vertex. -/
lemma disj_of_gen {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) {v : V3 K}
    (hg : Gen u v) {p p' : Fin n × Fin n} (hp : p ∈ prs n) (hp' : p' ∈ prs n) (hne : p ≠ p')
    (h1 : Van u v p) (h2 : Van u v p') : Disj p p' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := p'
  simp only [prs, mem_filter, mem_univ, true_and] at hp hp'
  simp only [Van] at h1 h2
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  have hab : a ≠ b := ne_of_lt hp
  have hcd : c ≠ d := ne_of_lt hp'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hbd : b ≠ d := fun h => hne rfl h
    exact hg a (cross_zero_of_two h1 h2 (hu a b d hab hcd hbd))
  · rintro rfl
    -- c < a < b
    rw [det3_swap23, neg_eq_zero] at h2
    exact hg a (cross_zero_of_two h1 h2 (hu a b c hab (Ne.symm (ne_of_lt hp')) (by
      intro h; subst h; exact absurd (lt_trans hp' hp) (lt_irrefl _))))
  · rintro rfl
    -- a < b < d
    rw [det3_swap23, neg_eq_zero] at h1
    exact hg b (cross_zero_of_two h1 h2 (hu b a d (Ne.symm hab) hcd (by
      intro h; subst h; exact absurd (lt_trans hp hp') (lt_irrefl _))))
  · rintro rfl
    have hac : a ≠ c := fun h => hne h rfl
    rw [det3_swap23, neg_eq_zero] at h1 h2
    exact hg b (cross_zero_of_two h1 h2 (hu b a c (Ne.symm hab) (Ne.symm hcd) hac))

lemma card_van_le {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≤ 6) {u : Fin n → V3 K} (hu : IsArc u)
    {v : V3 K} (hg : Gen u v) : ((prs n).filter (fun p => Van u v p)).card ≤ 3 := by
  set S := (prs n).filter (fun p => Van u v p) with hS
  have hpd : (S : Set (Fin n × Fin n)).PairwiseDisjoint (fun p => ({p.1, p.2} : Finset (Fin n))) := by
    intro p hp p' hp' hne
    simp only [hS, coe_filter, Set.mem_ofPred_eq] at hp hp'
    have hd := disj_of_gen hn hu hg hp.1 hp'.1 hne hp.2 hp'.2
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    obtain ⟨d1, d2, d3, d4⟩ := hd
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hle := card_le_univ (S.biUnion (fun p => ({p.1, p.2} : Finset (Fin n))))
  rw [card_biUnion hpd, Fintype.card_fin] at hle
  have h2 : ∀ p ∈ S, ({p.1, p.2} : Finset (Fin n)).card = 2 := by
    intro p hp
    simp only [hS, prs, mem_filter, mem_univ, true_and] at hp
    exact card_pair (ne_of_lt hp.1)
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at hle
  omega

end Ext


section Ext2
variable {K : Type} [Field K] [Fintype K]


lemma van_iff {n : ℕ} (u : Fin n → V3 K) (v : V3 K) (p : Fin n × Fin n) :
    Van u v p ↔ dot (cross (u p.1) (u p.2)) v = 0 := by
  rw [Van, det3_eq_dot, dot_comm]

/-- (E1) generic points on one plane `P_p`. -/
lemma card_E1 {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) {p : Fin n × Fin n}
    (hp : p ∈ prs n) : (((gens u).filter (fun v => Van u v p)).card : ℤ) = ((Fintype.card K : ℤ) - 1) ^ 2 := by
  obtain ⟨a, b⟩ := p
  simp only [prs, mem_filter, mem_univ, true_and] at hp
  have hab : a ≠ b := ne_of_lt hp
  set P := univ.filter (fun v : V3 K => Van u v (a, b)) with hP
  have hPc : (P.card : ℤ) = (Fintype.card K : ℤ) ^ 2 := by
    have : P = univ.filter (fun v : V3 K => dot (cross (u a) (u b)) v = 0) := by
      ext v; simp [hP, van_iff]
    rw [this, card_plane (arc_cross_ne hn hu hab)]; push_cast; ring
  have heq : (gens u).filter (fun v => Van u v (a, b)) = P.filter (Gen u) := by
    ext v; simp [gens, hP, and_comm]
  set La := univ.filter (fun v : V3 K => cross v (u a) = 0)
  set Lb := univ.filter (fun v : V3 K => cross v (u b) = 0)
  have hng : P.filter (fun v => ¬ Gen u v) = La ∪ Lb := by
    ext v
    simp only [hP, Gen, not_forall, not_not, mem_filter, mem_univ, true_and, mem_union, La, Lb]
    constructor
    · rintro ⟨hv, m, hm⟩
      by_cases hma : m = a
      · subst hma; exact Or.inl hm
      by_cases hmb : m = b
      · subst hmb; exact Or.inr hm
      by_cases hv0 : v = 0
      · subst hv0; exact Or.inl (cross_zero_left _)
      exact absurd (det3_of_parallel hv0 hm hv) (hu m a b hma hmb hab)
    · rintro (h | h)
      · exact ⟨det3_of_cross_zero h _, a, h⟩
      · refine ⟨?_, b, h⟩
        simp only [Van]; rw [det3_swap23, det3_of_cross_zero h, neg_zero]
  have hint : La ∩ Lb = {0} := by
    ext v
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton, La, Lb]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hv0
      exact not_parallel_two hn hu hv0 hab h1 h2
    · rintro rfl; exact ⟨cross_zero_left _, cross_zero_left _⟩
  have hLa : (La.card : ℤ) = (Fintype.card K : ℤ) := by exact_mod_cast line_eq (arc_ne_zero hn hu a)
  have hLb : (Lb.card : ℤ) = (Fintype.card K : ℤ) := by exact_mod_cast line_eq (arc_ne_zero hn hu b)
  have hU : ((La ∪ Lb).card : ℤ) = 2 * (Fintype.card K : ℤ) - 1 := by
    have := card_union_add_card_inter La Lb
    rw [hint, card_singleton] at this
    have : ((La ∪ Lb).card : ℤ) + 1 = La.card + Lb.card := by exact_mod_cast this
    linarith
  have hsplit := card_filter_add_card_filter_not (s := P) (p := Gen u)
  rw [hng] at hsplit
  have : ((P.filter (Gen u)).card : ℤ) + (La ∪ Lb).card = P.card := by exact_mod_cast hsplit
  rw [heq]
  nlinarith

/-- the line where two planes with disjoint index pairs meet. -/
def wv {n : ℕ} (u : Fin n → V3 K) (p p' : Fin n × Fin n) : V3 K :=
  cross (cross (u p.1) (u p.2)) (cross (u p'.1) (u p'.2))

omit [Fintype K] in
lemma wv_ne {n : ℕ} {u : Fin n → V3 K} (hu : IsArc u) {p p' : Fin n × Fin n}
    (hp : p ∈ prs n) (hp' : p' ∈ prs n) (hd : Disj p p') : wv u p p' ≠ 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := p'
  simp only [prs, mem_filter, mem_univ, true_and] at hp hp'
  obtain ⟨d1, d2, d3, d4⟩ := hd
  simp only at d1 d2 d3 d4
  intro h
  have key : det3 (wv u (a, b) (c, d)) (u d) (u a) = det3 (u a) (u b) (u d) * det3 (u c) (u d) (u a) := by
    simp only [wv, cross_cross_cross']
    simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h, det3_zero1] at key
  have h1 := hu a b d (ne_of_lt hp) d2 d4
  have h2 := hu c d a (ne_of_lt hp') (Ne.symm d1) (Ne.symm d2)
  exact mul_ne_zero h1 h2 key.symm

lemma gens_two_eq {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) {p p' : Fin n × Fin n}
    (hp : p ∈ prs n) (hp' : p' ∈ prs n) (hd : Disj p p') :
    (gens u).filter (fun v => Van u v p ∧ Van u v p') =
      (univ.filter (fun v : V3 K => cross (wv u p p') v = 0)).erase 0 := by
  have hw := wv_ne hu hp hp' hd
  ext v
  simp only [gens, mem_filter, mem_univ, true_and, mem_erase, van_iff]
  have key := two_planes (K := K) (a := cross (u p.1) (u p.2)) (b := cross (u p'.1) (u p'.2)) hw v
  change _ ↔ v ≠ 0 ∧ cross (cross (cross (u p.1) (u p.2)) (cross (u p'.1) (u p'.2))) v = 0
  rw [← key]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨?_, h⟩
    rintro rfl
    exact hg ⟨0, by omega⟩ (cross_zero_left _)
  · rintro ⟨hv0, h⟩
    refine ⟨fun m hm => ?_, h⟩
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := p'
    simp only [prs, mem_filter, mem_univ, true_and] at hp hp'
    obtain ⟨d1, d2, d3, d4⟩ := hd
    simp only at d1 d2 d3 d4 h
    have e1 : det3 (u m) (u a) (u b) = 0 :=
      det3_of_parallel hv0 hm (by rw [det3_eq_dot, dot_comm]; exact h.1)
    have e2 : det3 (u m) (u c) (u d) = 0 :=
      det3_of_parallel hv0 hm (by rw [det3_eq_dot, dot_comm]; exact h.2)
    have hma : m = a ∨ m = b := by
      by_contra hc; push_neg at hc
      exact hu m a b hc.1 hc.2 (ne_of_lt hp) e1
    have hmc : m = c ∨ m = d := by
      by_contra hc; push_neg at hc
      exact hu m c d hc.1 hc.2 (ne_of_lt hp') e2
    rcases hma with rfl | rfl <;> rcases hmc with h' | h' <;> simp_all

/-- (E2) generic points on two planes. -/
lemma card_E2 {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) {p p' : Fin n × Fin n}
    (hp : p ∈ prs n) (hp' : p' ∈ prs n) (hne : p ≠ p') :
    (((gens u).filter (fun v => Van u v p ∧ Van u v p')).card : ℤ) =
      if Disj p p' then (Fintype.card K : ℤ) - 1 else 0 := by
  split_ifs with hd
  · rw [gens_two_eq hn hu hp hp' hd]
    have := card_line_erase (K := K) (wv_ne hu hp hp' hd)
    rw [← this]
    congr 3; ext v; simp only [mem_filter, mem_univ, true_and]
    rw [cross_anti]; exact neg_eq_zero
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro v hv ⟨h1, h2⟩
    simp only [gens, mem_filter, mem_univ, true_and] at hv
    exact hd (disj_of_gen hn hu hv hp hp' hne h1 h2)

/-- (E3) generic points on three planes. -/
lemma card_E3 {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u)
    {t : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)} (ht : t ∈ trip (prs n)) :
    (((gens u).filter (fun v => Van u v t.1 ∧ Van u v t.2.1 ∧ Van u v t.2.2)).card : ℤ) =
      if PDisj t ∧ Conc u t then (Fintype.card K : ℤ) - 1 else 0 := by
  obtain ⟨p, p', p''⟩ := t
  simp only [trip, mem_filter, mem_product] at ht
  obtain ⟨⟨hp, hp', hp''⟩, h12, h13, h23⟩ := ht
  simp only at h12 h13 h23 ⊢
  by_cases hd : PDisj (p, p', p'')
  · obtain ⟨d12, d13, d23⟩ := hd
    have hfe : (gens u).filter (fun v => Van u v p ∧ Van u v p' ∧ Van u v p'') =
        ((gens u).filter (fun v => Van u v p ∧ Van u v p')).filter (fun v => Van u v p'') := by
      rw [filter_filter]; congr 1; ext v; tauto
    rw [hfe, gens_two_eq hn hu hp hp' d12]
    set L := (univ.filter (fun v : V3 K => cross (wv u p p') v = 0)).erase 0 with hL
    have hw := wv_ne hu hp hp' d12
    by_cases hc : Conc u (p, p', p'')
    · rw [if_pos ⟨⟨d12, d13, d23⟩, hc⟩]
      obtain ⟨v0, hv0, c1, c2, c3⟩ := hc
      simp only at c1 c2 c3
      have hv0L : cross (wv u p p') v0 = 0 :=
        (two_planes (K := K) (a := cross (u p.1) (u p.2)) (b := cross (u p'.1) (u p'.2)) hw v0).1
          (by rw [← van_iff, ← van_iff]; exact ⟨c1, c2⟩)
      obtain ⟨s, hs⟩ := parallel hv0L hw
      have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hv0 hs
      have hwv : Van u (wv u p p') p'' := by
        simp only [Van] at c3 ⊢
        rw [hs, det3_smul1] at c3
        exact (mul_eq_zero.mp c3).resolve_left hs0
      have : L.filter (fun v => Van u v p'') = L := by
        rw [filter_eq_self]
        intro v hv
        simp only [hL, mem_erase, mem_filter, mem_univ, true_and] at hv
        obtain ⟨r, rfl⟩ := parallel hv.2 hw
        simp only [Van] at hwv ⊢
        rw [det3_smul1, hwv, mul_zero]
      rw [this, hL, ← card_line_erase (K := K) hw]
      congr 3; ext v; simp only [mem_filter, mem_univ, true_and]
      rw [cross_anti]; exact neg_eq_zero
    · rw [if_neg (fun h => hc h.2), Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro v hv h3
      simp only [hL, mem_erase, mem_filter, mem_univ, true_and] at hv
      apply hc
      refine ⟨v, hv.1, ?_⟩
      have := (two_planes (K := K) (a := cross (u p.1) (u p.2)) (b := cross (u p'.1) (u p'.2))
        hw v).2 hv.2
      rw [← van_iff, ← van_iff] at this
      exact ⟨this.1, this.2, h3⟩
  · rw [if_neg (fun h => hd h.1), Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro v hv ⟨c1, c2, c3⟩
    simp only [gens, mem_filter, mem_univ, true_and] at hv
    exact hd ⟨disj_of_gen hn hu hv hp hp' h12 c1 c2, disj_of_gen hn hu hv hp hp'' h13 c1 c3,
      disj_of_gen hn hu hv hp' hp'' h23 c2 c3⟩

/-- The extension count of an `n`-arc, `3 ≤ n ≤ 6`, times 6. -/
theorem six_G {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≤ 6) {u : Fin n → V3 K} (hu : IsArc u) :
    6 * ((univ.filter (fun v : V3 K => Good v u)).card : ℤ) =
      6 * ((Fintype.card K : ℤ) ^ 3 - 1 - n * ((Fintype.card K : ℤ) - 1)) - 6 * (prs n).card * ((Fintype.card K : ℤ) - 1) ^ 2
      + 3 * ((prs n).offDiag.filter (fun pp => Disj pp.1 pp.2)).card * ((Fintype.card K : ℤ) - 1)
      - ((Fintype.card K : ℤ) - 1) * ((trip (prs n)).filter (fun t => PDisj t ∧ Conc u t)).card := by
  have hG : univ.filter (fun v : V3 K => Good v u) =
      (gens u).filter (fun v => ¬ ∃ p ∈ prs n, Van u v p) := by
    ext v; simp [gens, good_iff (by omega : 2 ≤ n)]
  have hsplit := card_filter_add_card_filter_not (s := gens u) (p := fun v => ∃ p ∈ prs n, Van u v p)
  have hsplit' : (((gens u).filter (fun v => ∃ p ∈ prs n, Van u v p)).card : ℤ)
      + ((gens u).filter (fun v => ¬ ∃ p ∈ prs n, Van u v p)).card = (gens u).card := by
    exact_mod_cast hsplit
  have hie := ie3 (gens u) (prs n) (fun p v => Van u v p) (fun v hv => by
    simp only [gens, mem_filter, mem_univ, true_and] at hv
    exact card_van_le hn hn6 hu hv)
  have s1 : ∑ p ∈ prs n, (((gens u).filter (fun v => Van u v p)).card : ℤ)
      = (prs n).card * ((Fintype.card K : ℤ) - 1) ^ 2 := by
    rw [sum_congr rfl (fun p hp => card_E1 hn hu hp), sum_const, nsmul_eq_mul]
  have s2 : ∑ pp ∈ (prs n).offDiag, (((gens u).filter (fun v => Van u v pp.1 ∧ Van u v pp.2)).card : ℤ)
      = ((prs n).offDiag.filter (fun pp => Disj pp.1 pp.2)).card * ((Fintype.card K : ℤ) - 1) := by
    have h2 : ∀ pp ∈ (prs n).offDiag,
        (((gens u).filter (fun v => Van u v pp.1 ∧ Van u v pp.2)).card : ℤ) =
          if Disj pp.1 pp.2 then (Fintype.card K : ℤ) - 1 else 0 := by
      intro pp hpp
      rw [mem_offDiag] at hpp
      exact card_E2 hn hu hpp.1 hpp.2.1 hpp.2.2
    rw [sum_congr rfl h2, sum_ite, sum_const, sum_const_zero, nsmul_eq_mul, add_zero]
  have s3 : ∑ t ∈ trip (prs n),
      (((gens u).filter (fun v => Van u v t.1 ∧ Van u v t.2.1 ∧ Van u v t.2.2)).card : ℤ)
      = ((trip (prs n)).filter (fun t => PDisj t ∧ Conc u t)).card * ((Fintype.card K : ℤ) - 1) := by
    rw [sum_congr rfl (fun t ht => card_E3 hn hu ht), sum_ite, sum_const, sum_const_zero,
      nsmul_eq_mul, add_zero]
  rw [s1, s2, s3] at hie
  rw [hG]
  have hg := card_gens hn hu
  linear_combination (6 : ℤ) * hsplit' - hie + 6 * hg

end Ext2


section Counts
variable {K : Type} [Field K] [Fintype K]


lemma prs_card3 : (prs 3).card = 3 := by decide
lemma prs_card4 : (prs 4).card = 6 := by decide
lemma prs_card5 : (prs 5).card = 10 := by decide
lemma prs_card6 : (prs 6).card = 15 := by decide

lemma d2_3 : ((prs 3).offDiag.filter (fun pp => Disj pp.1 pp.2)).card = 0 := by decide
lemma d2_4 : ((prs 4).offDiag.filter (fun pp => Disj pp.1 pp.2)).card = 6 := by decide
lemma d2_5 : ((prs 5).offDiag.filter (fun pp => Disj pp.1 pp.2)).card = 30 := by decide
lemma d2_6 : ((prs 6).offDiag.filter (fun pp => Disj pp.1 pp.2)).card = 90 := by decide

lemma pd_3 : (trip (prs 3)).filter PDisj = ∅ := by decide
lemma pd_4 : (trip (prs 4)).filter PDisj = ∅ := by decide
lemma pd_5 : (trip (prs 5)).filter PDisj = ∅ := by decide +kernel
lemma pd_6 : ((trip (prs 6)).filter PDisj).card = 90 := by decide +kernel

lemma T_zero {n : ℕ} (h : (trip (prs n)).filter PDisj = ∅) (u : Fin n → V3 K) :
    ((trip (prs n)).filter (fun t => PDisj t ∧ Conc u t)).card = 0 := by
  rw [card_eq_zero, ← filter_filter, h, filter_empty]

lemma G3 {u : Fin 3 → V3 K} (hu : IsArc u) :
    ((univ.filter (fun v : V3 K => Good v u)).card : ℤ) = ((Fintype.card K : ℤ) - 1) ^ 3 := by
  have := six_G (by norm_num) (by norm_num) hu
  rw [prs_card3, d2_3, T_zero pd_3] at this
  push_cast at this
  linarith

lemma G4 {u : Fin 4 → V3 K} (hu : IsArc u) :
    ((univ.filter (fun v : V3 K => Good v u)).card : ℤ) = ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) := by
  have := six_G (by norm_num) (by norm_num) hu
  rw [prs_card4, d2_4, T_zero pd_4] at this
  push_cast at this
  linarith

lemma G5 {u : Fin 5 → V3 K} (hu : IsArc u) :
    ((univ.filter (fun v : V3 K => Good v u)).card : ℤ) = ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) ^ 2 - 9 * (Fintype.card K : ℤ) + 21) := by
  have := six_G (by norm_num) (by norm_num) hu
  rw [prs_card5, d2_5, T_zero pd_5] at this
  push_cast at this
  linarith

lemma G6 {u : Fin 6 → V3 K} (hu : IsArc u) :
    6 * ((univ.filter (fun v : V3 K => Good v u)).card : ℤ) =
      6 * (((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) ^ 2 - 14 * (Fintype.card K : ℤ) + 55))
      - ((Fintype.card K : ℤ) - 1) * ((trip (prs 6)).filter (fun t => PDisj t ∧ Conc u t)).card := by
  have := six_G (by norm_num) (by norm_num) hu
  rw [prs_card6, d2_6] at this
  push_cast at this
  linear_combination this

lemma arcs_mem {n : ℕ} {u : Fin n → V3 K} : u ∈ arcs K n ↔ IsArc u := by
  simp [arcs]

lemma V_step {n : ℕ} (g : ℤ) (hg : ∀ u : Fin n → V3 K, IsArc u →
    ((univ.filter (fun v : V3 K => Good v u)).card : ℤ) = g) :
    ((arcs K (n + 1)).card : ℤ) = (arcs K n).card * g := by
  rw [card_arcs_succ]; push_cast
  rw [sum_congr rfl (fun u hu => hg u (arcs_mem.mp hu)), sum_const, nsmul_eq_mul]

lemma V4 : ((arcs K 4).card : ℤ) = (arcs K 3).card * ((Fintype.card K : ℤ) - 1) ^ 3 :=
  V_step _ (fun _ hu => G3 hu)

lemma V5 : ((arcs K 5).card : ℤ) = (arcs K 4).card * (((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3)) :=
  V_step _ (fun _ hu => G4 hu)

lemma V6 : ((arcs K 6).card : ℤ) = (arcs K 5).card * (((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) ^ 2 - 9 * (Fintype.card K : ℤ) + 21)) :=
  V_step _ (fun _ hu => G5 hu)

lemma V7 : 6 * ((arcs K 7).card : ℤ) =
    (arcs K 6).card * (6 * (((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) ^ 2 - 14 * (Fintype.card K : ℤ) + 55)))
    - ((Fintype.card K : ℤ) - 1) * ∑ u ∈ arcs K 6, (((trip (prs 6)).filter (fun t => PDisj t ∧ Conc u t)).card : ℤ) := by
  rw [card_arcs_succ]; push_cast
  rw [mul_sum, sum_congr rfl (fun u hu => G6 (arcs_mem.mp hu)), sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_sum]

lemma arcs2_all (u : Fin 2 → V3 K) : IsArc u := by
  intro i j k hij hik hjk
  exfalso
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  simp only [ne_eq, Fin.mk.injEq] at hij hik hjk
  omega

lemma good2 (u : Fin 2 → V3 K) (v : V3 K) : Good v u ↔ dot (cross (u 0) (u 1)) v ≠ 0 := by
  rw [← det3_eq_dot', ← det3_cyc]
  constructor
  · intro h; exact h 0 1 (by decide)
  · intro h j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact h
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta]
      rw [det3_swap23, neg_ne_zero]; exact h
    · exact absurd rfl hjk

lemma V3_val : ((arcs K 3).card : ℤ) = ((Fintype.card K : ℤ) ^ 3 - 1) * ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ)) * ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ) ^ 2) := by
  rw [card_arcs_succ]; push_cast
  have harcs2 : arcs K 2 = univ := by
    ext u; simp [arcs_mem, arcs2_all]
  rw [harcs2]
  have hin : ∀ u : Fin 2 → V3 K, ((univ.filter (fun v : V3 K => Good v u)).card : ℤ) =
      if cross (u 0) (u 1) = 0 then 0 else (Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ) ^ 2 := by
    intro u
    have hs := card_filter_add_card_filter_not (s := (univ : Finset (V3 K)))
      (p := fun v => dot (cross (u 0) (u 1)) v = 0)
    rw [card_univ, card_V3] at hs
    have hfe : univ.filter (fun v : V3 K => Good v u) =
        univ.filter (fun v => ¬ dot (cross (u 0) (u 1)) v = 0) := by
      ext v; simp [good2]
    rw [hfe]
    split_ifs with h0
    · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro v _; rw [h0]; simp [dot]
    · rw [card_plane h0] at hs
      have : ((Fintype.card K ^ 2 : ℕ) : ℤ) + (univ.filter (fun v =>
          ¬ dot (cross (u 0) (u 1)) v = 0)).card = ((Fintype.card K ^ 3 : ℕ) : ℤ) := by
        exact_mod_cast hs
      push_cast at this; linarith
  rw [sum_congr rfl (fun u _ => hin u)]
  rw [← (piFinTwoEquiv (fun _ => V3 K)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.cons_zero, Fin.cons_one]
  have hb : ∀ a : V3 K, (∑ b : V3 K, if cross a b = 0 then (0 : ℤ) else (Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ) ^ 2) =
      if a = 0 then 0 else ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ)) * ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ) ^ 2) := by
    intro a
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
    split_ifs with ha
    · subst ha; simp [cross_zero_left]
    · have hs := card_filter_add_card_filter_not (s := (univ : Finset (V3 K)))
        (p := fun b => cross a b = 0)
      rw [card_univ, card_V3, card_line ha] at hs
      have : (Fintype.card K : ℤ) + (univ.filter (fun b => ¬ cross a b = 0)).card
          = ((Fintype.card K ^ 3 : ℕ) : ℤ) := by exact_mod_cast hs
      push_cast at this
      have h2 : ((univ.filter (fun b => ¬ cross a b = 0)).card : ℤ) = (Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ) := by linarith
      rw [h2]
  rw [sum_congr rfl (fun a _ => hb a), sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (V3 K))) (p := fun a => a = 0)
  rw [card_univ, card_V3, filter_eq' univ (0 : V3 K)] at hs
  simp only [mem_univ, if_true, card_singleton] at hs
  have : (1 : ℤ) + (univ.filter (fun a : V3 K => ¬ a = 0)).card = ((Fintype.card K ^ 3 : ℕ) : ℤ) := by
    exact_mod_cast hs
  push_cast at this
  have h3 : ((univ.filter (fun a : V3 K => ¬ a = 0)).card : ℤ) = (Fintype.card K : ℤ) ^ 3 - 1 := by linarith
  rw [h3]; ring

end Counts


section Sym
variable {K : Type} [Field K] [Fintype K]


omit [Fintype K] in
lemma isArc_comp {n : ℕ} {σ : Fin n → Fin n} (hσ : Function.Injective σ) {u : Fin n → V3 K}
    (hu : IsArc u) : IsArc (u ∘ σ) := by
  intro i j k hij hik hjk
  exact hu (σ i) (σ j) (σ k) (hσ.ne hij) (hσ.ne hik) (hσ.ne hjk)

lemma card_perm {n : ℕ} (σ : Fin n → Fin n) (hσ : Function.Injective σ)
    (Q : (Fin n → V3 K) → Prop) :
    ((arcs K n).filter (fun u => Q (u ∘ σ))).card = ((arcs K n).filter Q).card := by
  have hb : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ
  set e := Equiv.ofBijective σ hb with he
  have h1 : ∀ i, e.symm (σ i) = i := fun i => Equiv.ofBijective_symm_apply_apply σ hb i
  have h2 : ∀ i, σ (e.symm i) = i := fun i => Equiv.ofBijective_apply_symm_apply σ hb i
  refine card_nbij' (fun u => u ∘ σ) (fun u => u ∘ e.symm) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_coe, mem_filter, arcs_mem] at hu ⊢
    exact ⟨isArc_comp hσ hu.1, hu.2⟩
  · intro u hu
    simp only [mem_coe, mem_filter, arcs_mem] at hu ⊢
    refine ⟨isArc_comp e.symm.injective hu.1, ?_⟩
    have : (u ∘ e.symm) ∘ σ = u := by funext i; simp [h1]
    rw [this]; exact hu.2
  · intro u _; funext i; simp [h2]
  · intro u _; funext i; simp [h1]

def sig (t : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) : Fin 6 → Fin 6 :=
  ![t.1.1, t.1.2, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2]

def t0 : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6) := ((0, 1), (2, 3), (4, 5))

lemma sig_inj : ∀ t ∈ (trip (prs 6)).filter PDisj, Function.Injective (sig t) := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ ht
  simp only [trip, prs, mem_filter, mem_product, mem_univ, true_and] at ht
  obtain ⟨⟨⟨hab, hcd, hef⟩, -⟩, ⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, ⟨d9, d10, d11, d12⟩⟩ := ht
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at *
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [sig, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one] at h ⊢ <;> omega

omit [Fintype K] in
lemma conc_sig (u : Fin 6 → V3 K) (t : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :
    Conc u t ↔ Conc (u ∘ sig t) t0 := Iff.rfl

lemma sum_T6 :
    ∑ u ∈ arcs K 6, (((trip (prs 6)).filter (fun t => PDisj t ∧ Conc u t)).card : ℤ)
      = 90 * ((arcs K 6).filter (fun u => Conc u t0)).card := by
  set M := (trip (prs 6)).filter PDisj with hM
  have e1 : ∀ u : Fin 6 → V3 K, ((trip (prs 6)).filter (fun t => PDisj t ∧ Conc u t)).card
      = (M.filter (fun t => Conc u t)).card := by
    intro u; rw [hM, filter_filter]
  have e2 : ∑ u ∈ arcs K 6, (M.filter (fun t => Conc u t)).card
      = ∑ t ∈ M, ((arcs K 6).filter (fun u => Conc u t)).card := by
    simp only [card_filter]
    exact sum_comm
  have e3 : ∀ t ∈ M, ((arcs K 6).filter (fun u => Conc u t)).card
      = ((arcs K 6).filter (fun u => Conc u t0)).card := by
    intro t ht
    simp only [conc_sig _ t]
    exact card_perm (sig t) (sig_inj t ht) (fun u => Conc u t0)
  have : ∑ u ∈ arcs K 6, ((trip (prs 6)).filter (fun t => PDisj t ∧ Conc u t)).card
      = 90 * ((arcs K 6).filter (fun u => Conc u t0)).card := by
    rw [sum_congr rfl (fun u _ => e1 u), e2, sum_congr rfl e3, sum_const, hM, pd_6, smul_eq_mul]
  exact_mod_cast this

/-! normalizing a 4-arc to the standard frame -/

def bmap (A B C : V3 K) (x : V3 K) : V3 K := x.1 • A + x.2.1 • B + x.2.2 • C

def binv (A B C : V3 K) (y : V3 K) : V3 K :=
  (det3 y B C / det3 A B C, det3 A y C / det3 A B C, det3 A B y / det3 A B C)

omit [Fintype K] in
lemma det3_bmap (A B C x y z : V3 K) :
    det3 (bmap A B C x) (bmap A B C y) (bmap A B C z) = det3 A B C * det3 x y z := by
  simp only [bmap, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

omit [Fintype K] in
lemma cramer (A B C y : V3 K) :
    det3 y B C • A + det3 A y C • B + det3 A B y • C = det3 A B C • y := by
  simp only [det3]
  ext <;> simp <;> ring

omit [Fintype K] in
lemma bmap_binv {A B C : V3 K} (h : det3 A B C ≠ 0) (y : V3 K) :
    bmap A B C (binv A B C y) = y := by
  have key := cramer A B C y
  have : bmap A B C (binv A B C y) =
      (det3 A B C)⁻¹ • (det3 y B C • A + det3 A y C • B + det3 A B y • C) := by
    simp only [bmap, binv, smul_add, smul_smul, div_eq_inv_mul]
  rw [this, key, smul_smul, inv_mul_cancel₀ h, one_smul]

omit [Fintype K] in
lemma binv_bmap {A B C : V3 K} (h : det3 A B C ≠ 0) (x : V3 K) :
    binv A B C (bmap A B C x) = x := by
  have e1 : det3 (bmap A B C x) B C = x.1 * det3 A B C := by
    simp only [bmap, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have e2 : det3 A (bmap A B C x) C = x.2.1 * det3 A B C := by
    simp only [bmap, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have e3 : det3 A B (bmap A B C x) = x.2.2 * det3 A B C := by
    simp only [bmap, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [binv, e1, e2, e3, mul_div_assoc, div_self h, mul_one]

omit [Fintype K] in
lemma bmap_zero (A B C : V3 K) : bmap A B C 0 = 0 := by
  simp [bmap]

omit [Fintype K] in
lemma binv_zero (A B C : V3 K) : binv A B C 0 = 0 := by
  simp [binv, det3]

omit [Fintype K] in
lemma isArc_bmap {n : ℕ} {A B C : V3 K} (hD : det3 A B C ≠ 0) (μ : Fin n → K)
    (hμ : ∀ i, μ i ≠ 0) (s : Fin n → V3 K) :
    IsArc (fun i => μ i • bmap A B C (s i)) ↔ IsArc s := by
  have key : ∀ i j k, det3 (μ i • bmap A B C (s i)) (μ j • bmap A B C (s j))
      (μ k • bmap A B C (s k)) = (μ i * μ j * μ k * det3 A B C) * det3 (s i) (s j) (s k) := by
    intro i j k; rw [det3_smul1, det3_smul2, det3_smul3, det3_bmap]; ring
  have hne : ∀ i j k, μ i * μ j * μ k * det3 A B C ≠ 0 := fun i j k =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hμ i) (hμ j)) (hμ k)) hD
  simp only [IsArc, key]
  constructor
  · intro h i j k hij hik hjk h0; exact h i j k hij hik hjk (by rw [h0, mul_zero])
  · intro h i j k hij hik hjk; exact mul_ne_zero (hne i j k) (h i j k hij hik hjk)

omit [Fintype K] in
lemma conc_bmap {n : ℕ} {A B C : V3 K} (hD : det3 A B C ≠ 0) (μ : Fin n → K)
    (hμ : ∀ i, μ i ≠ 0) (s : Fin n → V3 K)
    (t : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) :
    Conc (fun i => μ i • bmap A B C (s i)) t ↔ Conc s t := by
  have key : ∀ (y : V3 K) (p : Fin n × Fin n),
      Van (fun i => μ i • bmap A B C (s i)) (bmap A B C y) p ↔ Van s y p := by
    intro y p
    simp only [Van]
    rw [det3_smul2, det3_smul3, ← bmap_binv hD (bmap A B C y), binv_bmap hD, det3_bmap]
    simp [hμ, hD]
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    refine ⟨binv A B C v, ?_, ?_⟩
    · intro h0; apply hv; rw [← bmap_binv hD v, h0, bmap_zero]
    · rw [← key, ← key, ← key, bmap_binv hD]; exact ⟨h1, h2, h3⟩
  · rintro ⟨y, hy, h1, h2, h3⟩
    refine ⟨bmap A B C y, ?_, ?_⟩
    · intro h0; apply hy; rw [← binv_bmap hD y, h0, binv_zero]
    · rw [key, key, key]; exact ⟨h1, h2, h3⟩

def std : Fin 4 → V3 K := ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]

omit [Fintype K] in
lemma frame_exists {w : Fin 4 → V3 K} (hw : IsArc w) :
    ∃ A B C : V3 K, ∃ μ : Fin 4 → K, det3 A B C ≠ 0 ∧ (∀ k, μ k ≠ 0) ∧
      ∀ k, w k = μ k • bmap A B C (std k) := by
  set D := det3 (w 0) (w 1) (w 2) with hD
  have hD0 : D ≠ 0 := hw 0 1 2 (by decide) (by decide) (by decide)
  have h3 : det3 (w 3) (w 1) (w 2) ≠ 0 := hw 3 1 2 (by decide) (by decide) (by decide)
  have h4 : det3 (w 0) (w 3) (w 2) ≠ 0 := hw 0 3 2 (by decide) (by decide) (by decide)
  have h5 : det3 (w 0) (w 1) (w 3) ≠ 0 := hw 0 1 3 (by decide) (by decide) (by decide)
  set α := det3 (w 3) (w 1) (w 2) / D
  set β := det3 (w 0) (w 3) (w 2) / D
  set γ := det3 (w 0) (w 1) (w 3) / D
  have hα : α ≠ 0 := div_ne_zero h3 hD0
  have hβ : β ≠ 0 := div_ne_zero h4 hD0
  have hγ : γ ≠ 0 := div_ne_zero h5 hD0
  refine ⟨α • w 0, β • w 1, γ • w 2, ![α⁻¹, β⁻¹, γ⁻¹, 1], ?_, ?_, ?_⟩
  · rw [det3_smul1, det3_smul2, det3_smul3, ← hD]
    exact mul_ne_zero hα (mul_ne_zero hβ (mul_ne_zero hγ hD0))
  · intro k; fin_cases k <;> simp [hα, hβ, hγ]
  · intro k
    fin_cases k
    · simp [std, bmap, smul_smul, inv_mul_cancel₀ hα]
    · simp [std, bmap, smul_smul, inv_mul_cancel₀ hβ]
    · simp [std, bmap, smul_smul, inv_mul_cancel₀ hγ]
    · simp only [std, bmap]
      simp only [Fin.reduceFinMk, Matrix.cons_val, one_smul]
      have key := cramer (w 0) (w 1) (w 2) (w 3)
      rw [← hD] at key
      have : w 3 = D⁻¹ • (det3 (w 3) (w 1) (w 2) • w 0 + det3 (w 0) (w 3) (w 2) • w 1
          + det3 (w 0) (w 1) (w 3) • w 2) := by
        rw [key, smul_smul, inv_mul_cancel₀ hD0, one_smul]
      rw [this]
      simp only [smul_add, smul_smul, α, β, γ, div_eq_inv_mul]

end Sym


section Ynorm
variable {K : Type} [Field K] [Fintype K]


def Zset (w : Fin 4 → V3 K) : Finset (V3 K × V3 K) :=
  univ.filter (fun ba => IsArc (Fin.cons ba.1 (Fin.cons ba.2 w) : Fin 6 → V3 K) ∧
    Conc (Fin.cons ba.1 (Fin.cons ba.2 w) : Fin 6 → V3 K) t0)

lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → V3 K) → ℤ) :
    ∑ u, f u = ∑ b : V3 K, ∑ w : Fin n → V3 K, f (Fin.cons b w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => V3 K)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma Y_eq : (((arcs K 6).filter (fun u => Conc u t0)).card : ℤ)
    = ∑ w ∈ arcs K 4, ((Zset w).card : ℤ) := by
  have h1 : (arcs K 6).filter (fun u => Conc u t0)
      = univ.filter (fun u : Fin 6 → V3 K => IsArc u ∧ Conc u t0) := by
    rw [arcs, filter_filter]
  rw [h1, card_filter]; push_cast
  rw [sum_cons, sum_congr rfl (fun b _ => sum_cons (n := 4) _),
    sum_congr rfl (fun b _ => Finset.sum_comm), Finset.sum_comm]
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun w : Fin 4 → V3 K => IsArc w)]
  have hz : ∀ w ∈ univ.filter (fun w : Fin 4 → V3 K => ¬ IsArc w),
      (∑ b : V3 K, ∑ a : V3 K, if IsArc (Fin.cons b (Fin.cons a w) : Fin 6 → V3 K) ∧
        Conc (Fin.cons b (Fin.cons a w) : Fin 6 → V3 K) t0 then (1 : ℤ) else 0) = 0 := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine sum_eq_zero (fun b _ => sum_eq_zero (fun a _ => ?_))
    rw [if_neg]
    rintro ⟨h, -⟩
    rw [isArc_cons, isArc_cons] at h
    exact hw h.1.1
  rw [sum_congr rfl hz, sum_const_zero, add_zero]
  have : univ.filter (fun w : Fin 4 → V3 K => IsArc w) = arcs K 4 := rfl
  rw [this]
  refine sum_congr rfl (fun w _ => ?_)
  rw [Zset, card_filter, ← Fintype.sum_prod_type']
  push_cast
  rfl

lemma cons_bmap {A B C : V3 K} {μ : Fin 4 → K} {w : Fin 4 → V3 K}
    (hw : ∀ k, w k = μ k • bmap A B C (std k)) (b a : V3 K) :
    (Fin.cons (bmap A B C b) (Fin.cons (bmap A B C a) w) : Fin 6 → V3 K) =
      fun i => (Fin.cons 1 (Fin.cons 1 μ) : Fin 6 → K) i •
        bmap A B C ((Fin.cons b (Fin.cons a std) : Fin 6 → V3 K) i) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
  · simp
  · simp
  · simp [hw k]

lemma card_Zset {w : Fin 4 → V3 K} (hw : IsArc w) : (Zset w).card = (Zset (K := K) std).card := by
  obtain ⟨A, B, C, μ, hD, hμ, hwk⟩ := frame_exists hw
  have hμ' : ∀ i, (Fin.cons 1 (Fin.cons 1 μ) : Fin 6 → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
    · simp
    · simp
    · simpa using hμ k
  symm
  refine card_nbij' (fun ba => (bmap A B C ba.1, bmap A B C ba.2))
    (fun ba => (binv A B C ba.1, binv A B C ba.2)) ?_ ?_ ?_ ?_
  · rintro ⟨b, a⟩ h
    simp only [Zset, mem_coe, mem_filter, mem_univ, true_and] at h ⊢
    rw [cons_bmap hwk, isArc_bmap hD _ hμ', conc_bmap hD _ hμ']
    exact h
  · rintro ⟨b, a⟩ h
    simp only [Zset, mem_coe, mem_filter, mem_univ, true_and] at h ⊢
    rw [← isArc_bmap hD _ hμ', ← conc_bmap hD _ hμ', ← cons_bmap hwk, bmap_binv hD, bmap_binv hD]
    exact h
  · rintro ⟨b, a⟩ _
    simp [binv_bmap hD]
  · rintro ⟨b, a⟩ _
    simp [bmap_binv hD]

lemma Y_val : (((arcs K 6).filter (fun u => Conc u t0)).card : ℤ)
    = (arcs K 4).card * (Zset (K := K) std).card := by
  rw [Y_eq, sum_congr rfl (fun w hw => by rw [card_Zset (arcs_mem.mp hw)]), sum_const,
    nsmul_eq_mul]

end Ynorm


section Zstd
variable {K : Type} [Field K] [Fintype K]


omit [Fintype K] in
lemma good_prs {n : ℕ} (v : V3 K) (u : Fin n → V3 K) :
    Good v u ↔ ∀ p ∈ prs n, det3 v (u p.1) (u p.2) ≠ 0 := by
  constructor
  · intro h p hp
    simp only [prs, mem_filter, mem_univ, true_and] at hp
    exact h p.1 p.2 (ne_of_lt hp)
  · intro h j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact h (j, k) (by simp [prs, hlt])
    · rw [det3_swap23, neg_ne_zero]; exact h (k, j) (by simp [prs, hlt])

lemma prs4_eq : prs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
lemma prs5_eq : prs 5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
    (3, 4)} := by decide

omit [Fintype K] in
lemma std_arc : IsArc (std : Fin 4 → V3 K) := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [std, det3]

def Valid (a : V3 K) : Prop :=
  a.1 ≠ 0 ∧ a.2.1 ≠ 0 ∧ a.2.2 ≠ 0 ∧ a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2

omit [Fintype K] in
lemma good_std (x y z : K) : Good ((x, y, z) : V3 K) std ↔ Valid ((x, y, z) : V3 K) := by
  have e01 : det3 ((x, y, z) : V3 K) (std 0) (std 1) = z := by simp [std, det3]
  have e02 : det3 ((x, y, z) : V3 K) (std 0) (std 2) = -y := by simp [std, det3]
  have e03 : det3 ((x, y, z) : V3 K) (std 0) (std 3) = z - y := by simp [std, det3]; ring
  have e12 : det3 ((x, y, z) : V3 K) (std 1) (std 2) = x := by simp [std, det3]
  have e13 : det3 ((x, y, z) : V3 K) (std 1) (std 3) = x - z := by simp [std, det3]; ring
  have e23 : det3 ((x, y, z) : V3 K) (std 2) (std 3) = y - x := by simp [std, det3]; ring
  rw [good_prs, prs4_eq]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, e01, e02, e03, e12, e13,
    e23, Valid, ne_eq, neg_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h4, h2, h1, fun h => h6 h.symm, h5, fun h => h3 h.symm⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h3, h2, fun h => h6 h.symm, h1, h5, fun h => h4 h.symm⟩

def cc : V3 K := (1, 1, 0)

omit [Fintype K] in
lemma conc_std_iff (b a : V3 K) :
    Conc (Fin.cons b (Fin.cons a std) : Fin 6 → V3 K) t0 ↔ det3 cc b a = 0 := by
  have hv1 : ∀ v : V3 K, Van (Fin.cons b (Fin.cons a std) : Fin 6 → V3 K) v t0.1 ↔
      det3 v b a = 0 := fun v => Iff.rfl
  have hv2 : ∀ v : V3 K, Van (Fin.cons b (Fin.cons a std) : Fin 6 → V3 K) v t0.2.1 ↔
      v.2.2 = 0 := by
    intro v; simp [Van, t0, std, det3]
  have hv3 : ∀ v : V3 K, Van (Fin.cons b (Fin.cons a std) : Fin 6 → V3 K) v t0.2.2 ↔
      v.2.1 = v.1 := by
    intro v; simp [Van, t0, std, det3]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3
    obtain ⟨v1, v2, v3⟩ := v
    simp only at h2 h3
    have hv0 : v1 ≠ 0 := by
      rintro rfl; apply hv; simp [h2, h3]
    have : ((v1, v2, v3) : V3 K) = v1 • cc := by simp [cc, h2, h3]
    rw [this, det3_smul1] at h1
    exact (mul_eq_zero.mp h1).resolve_left hv0
  · intro h
    refine ⟨cc, by simp [cc], ?_, ?_, ?_⟩
    · rw [hv1]; exact h
    · rw [hv2]; simp [cc]
    · rw [hv3]; simp [cc]

omit [Fintype K] in
lemma cons_std_eq (a : V3 K) :
    (Fin.cons a std : Fin 5 → V3 K) = ![a, (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)] := by
  funext i; fin_cases i <;> rfl

def Fset (a : V3 K) : Finset K := {0, -a.2.1, -a.1, a.2.2 - a.2.1, a.2.2 - a.1}

def Bset (a : V3 K) : Finset (V3 K) :=
  univ.filter (fun b => Good b (Fin.cons a std : Fin 5 → V3 K) ∧ det3 cc b a = 0)

lemma card_Bset {x y z : K} (hv : Valid ((x, y, z) : V3 K)) :
    (Bset ((x, y, z) : V3 K)).card =
      ((univ.filter (fun s => s ∉ Fset ((x, y, z) : V3 K))) ×ˢ
        (univ.filter (fun t : K => t ≠ 0))).card := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hv
  simp only at hx hy hz hxy hxz hyz
  symm
  refine card_nbij' (fun st => (st.2 * (st.1 + x), st.2 * (st.1 + y), st.2 * z))
    (fun b => (b.1 * z / b.2.2 - x, b.2.2 / z)) ?_ ?_ ?_ ?_
  · rintro ⟨s, t⟩ hst
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, Fset, mem_insert,
      mem_singleton, not_or] at hst
    obtain ⟨⟨h0, hny, hnx, hzy, hzx⟩, ht⟩ := hst
    simp only [Bset, mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [good_prs, prs5_eq, cons_std_eq]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      simp only [det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Fin.isValue]
      have hsy : s + y ≠ 0 := fun h => hny (by linear_combination h)
      have hsx : s + x ≠ 0 := fun h => hnx (by linear_combination h)
      have hszy : s + y - z ≠ 0 := fun h => hzy (by linear_combination h)
      have hszx : s + x - z ≠ 0 := fun h => hzx (by linear_combination h)
      have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : ∀ w : K, w = t * s * z → w ≠ 0 := fun w hw => by
          rw [hw]; exact mul_ne_zero (mul_ne_zero ht h0) hz
        apply this; ring
      · have : ∀ w : K, w = -(t * s * z) → w ≠ 0 := fun w hw => by
          rw [hw]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht h0) hz)
        apply this; ring
      · have : ∀ w : K, w = t * s * (y - x) → w ≠ 0 := fun w hw => by
          rw [hw]; exact mul_ne_zero (mul_ne_zero ht h0) hyx
        apply this; ring
      · have : ∀ w : K, w = t * s * (y - x) → w ≠ 0 := fun w hw => by
          rw [hw]; exact mul_ne_zero (mul_ne_zero ht h0) hyx
        apply this; ring
      · have : ∀ w : K, w = t * z → w ≠ 0 := fun w hw => by
          rw [hw]; exact mul_ne_zero ht hz
        apply this; ring
      · have : ∀ w : K, w = -(t * (s + y)) → w ≠ 0 := fun w hw => by
          rw [hw]; exact neg_ne_zero.mpr (mul_ne_zero ht hsy)
        apply this; ring
      · have : ∀ w : K, w = -(t * (s + y - z)) → w ≠ 0 := fun w hw => by
          rw [hw]; exact neg_ne_zero.mpr (mul_ne_zero ht hszy)
        apply this; ring
      · have : ∀ w : K, w = t * (s + x) → w ≠ 0 := fun w hw => by
          rw [hw]; exact mul_ne_zero ht hsx
        apply this; ring
      · have : ∀ w : K, w = t * (s + x - z) → w ≠ 0 := fun w hw => by
          rw [hw]; exact mul_ne_zero ht hszx
        apply this; ring
      · have : ∀ w : K, w = t * (y - x) → w ≠ 0 := fun w hw => by
          rw [hw]; exact mul_ne_zero ht hyx
        apply this; ring
    · simp only [det3, cc]; ring
  · rintro ⟨b1, b2, b3⟩ hb
    simp only [Bset, mem_coe, mem_filter, mem_univ, true_and] at hb
    obtain ⟨hg, hc⟩ := hb
    rw [good_prs, prs5_eq, cons_std_eq] at hg
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hg
    simp only [det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.isValue] at hg
    obtain ⟨g01, g02, g03, g04, g12, g13, g14, g23, g24, g34⟩ := hg
    simp only [det3, cc] at hc
    have hb3 : b3 ≠ 0 := fun h => g12 (by rw [h]; ring)
    have hb2 : b2 ≠ 0 := fun h => g13 (by rw [h]; ring)
    have hb1 : b1 ≠ 0 := fun h => g23 (by rw [h]; ring)
    have hb32 : b3 - b2 ≠ 0 := fun h => g14 (by linear_combination h)
    have hb13 : b1 - b3 ≠ 0 := fun h => g24 (by linear_combination h)
    have hxz' : b3 * x - b1 * z ≠ 0 := fun h => g02 (by linear_combination h)
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, Fset, mem_insert,
      mem_singleton, not_or]
    have key : ∀ c : K, b1 * z / b3 - x = c → b1 * z = (c + x) * b3 := by
      intro c h; rw [sub_eq_iff_eq_add, div_eq_iff hb3] at h; exact h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, div_ne_zero hb3 hz⟩
    · intro h; have := key _ h; apply hxz'; linear_combination -this
    · intro h; have := key _ h; apply hb2
      have : z * b2 = 0 := by linear_combination hc + this
      exact (mul_eq_zero.mp this).resolve_left hz
    · intro h; have := key _ h; apply hb1
      have : b1 * z = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_right hz
    · intro h; have := key _ h; apply hb32
      have : z * (b3 - b2) = 0 := by linear_combination -hc - this
      exact (mul_eq_zero.mp this).resolve_left hz
    · intro h; have := key _ h; apply hb13
      have : z * (b1 - b3) = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_left hz
  · rintro ⟨s, t⟩ hst
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and] at hst
    have ht := hst.2
    simp only [Prod.mk.injEq]
    constructor
    · field_simp; ring
    · field_simp
  · rintro ⟨b1, b2, b3⟩ hb
    simp only [Bset, mem_coe, mem_filter, mem_univ, true_and] at hb
    obtain ⟨hg, hc⟩ := hb
    rw [good_prs, prs5_eq, cons_std_eq] at hg
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hg
    simp only [det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.isValue] at hg
    have hb3 : b3 ≠ 0 := fun h => hg.2.2.2.2.1 (by rw [h]; ring)
    simp only [det3, cc] at hc
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_add_cancel, div_mul_div_comm, div_eq_iff (mul_ne_zero hz hb3)]; ring
    · rw [div_mul_eq_mul_div, div_eq_iff hz]
      have e : b3 * (b1 * z / b3 - x + y) = b1 * z - b3 * x + b3 * y := by
        rw [mul_add, mul_sub, mul_div_cancel₀ _ hb3]
      rw [e]; linear_combination -hc
    · exact div_mul_cancel₀ b3 hz

end Zstd


section Zval
variable {K : Type} [Field K] [Fintype K]


/-- `e = 1` in characteristic 2, else `0`. -/
def ech (K : Type) [Field K] : ℤ := if (2 : K) = 0 then 1 else 0

lemma card_avoid (S : Finset K) : ((univ.filter (fun s => s ∉ S)).card : ℤ) = (Fintype.card K : ℤ) - S.card := by
  have : univ.filter (fun s => s ∉ S) = univ \ S := by ext s; simp
  rw [this, card_sdiff_of_subset (subset_univ _), card_univ]
  push_cast [card_le_univ S]; ring

omit [Fintype K] in
lemma card_Fset {x y z : K} (hv : Valid ((x, y, z) : V3 K)) :
    ((Fset ((x, y, z) : V3 K)).card : ℤ) =
      5 - (if y = x + z then 1 else 0) - (if x = y + z then 1 else 0) := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hv
  simp only at hx hy hz hxy hxz hyz
  simp only [Fset]
  have h1 : z - y ≠ z - x := fun h => hxy (by linear_combination h)
  have c2 : ({z - y, z - x} : Finset K).card = 2 := card_pair h1
  have m1 : -x ∈ ({z - y, z - x} : Finset K) ↔ y = x + z := by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (h | h)
      · linear_combination h
      · exfalso; apply hz; linear_combination -h
    · intro h; left; linear_combination h
  have m2 : -y ∈ (insert (-x) {z - y, z - x} : Finset K) ↔ x = y + z := by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h)
      · exfalso; apply hxy; linear_combination h
      · exfalso; apply hz; linear_combination -h
      · linear_combination h
    · intro h; right; right; linear_combination h
  have m3 : (0 : K) ∉ (insert (-y) (insert (-x) {z - y, z - x}) : Finset K) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => hy (by linear_combination h), fun h => hx (by linear_combination h),
      fun h => hyz (by linear_combination h), fun h => hxz (by linear_combination h)⟩
  rw [card_insert_of_notMem m3]
  push_cast
  by_cases hA : y = x + z <;> by_cases hB : x = y + z
  · rw [card_insert_of_mem (m2.mpr hB), card_insert_of_mem (m1.mpr hA), c2, if_pos hA, if_pos hB]
    norm_num
  · rw [card_insert_of_notMem (fun h => hB (m2.mp h)), card_insert_of_mem (m1.mpr hA), c2,
      if_pos hA, if_neg hB]
    norm_num
  · rw [card_insert_of_mem (m2.mpr hB), card_insert_of_notMem (fun h => hA (m1.mp h)), c2,
      if_neg hA, if_pos hB]
    norm_num
  · rw [card_insert_of_notMem (fun h => hB (m2.mp h)), card_insert_of_notMem (fun h => hA (m1.mp h)),
      c2, if_neg hA, if_neg hB]
    norm_num

omit [Fintype K] in
lemma good_std' (a : V3 K) : Good a std ↔ Valid a := by
  obtain ⟨x, y, z⟩ := a; exact good_std x y z

lemma card_Zstd_sum : ((Zset (K := K) std).card : ℤ) =
    ∑ a : V3 K, if Valid a then ((Bset a).card : ℤ) else 0 := by
  rw [Zset, card_filter]; push_cast
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  have : ∀ b : V3 K, (IsArc (Fin.cons b (Fin.cons a std) : Fin 6 → V3 K) ∧
      Conc (Fin.cons b (Fin.cons a std) : Fin 6 → V3 K) t0) ↔ Valid a ∧ b ∈ Bset a := by
    intro b
    rw [isArc_cons, isArc_cons, conc_std_iff, good_std']
    simp only [Bset, mem_filter, mem_univ, true_and, std_arc]
    tauto
  simp only [this]
  split_ifs with hv
  · simp only [hv, true_and]
    rw [sum_boole]
    congr 2; ext b; simp
  · simp [hv]

lemma Bset_val {a : V3 K} (hv : Valid a) : ((Bset a).card : ℤ) =
    ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) - 5 + (if a.2.1 = a.1 + a.2.2 then 1 else 0) + (if a.1 = a.2.1 + a.2.2 then 1 else 0)) := by
  obtain ⟨x, y, z⟩ := a
  rw [card_Bset hv, card_product]; push_cast
  rw [card_avoid, card_Fset hv]
  have : ((univ.filter (fun t : K => t ≠ 0)).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
    have := card_avoid (K := K) {0}
    simp only [mem_singleton, card_singleton, Nat.cast_one] at this
    exact this
  rw [this]; ring

lemma sum_valid :
    (∑ a : V3 K, if Valid a then (1 : ℤ) else 0) = ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have inner : ∀ x y : K, (∑ z : K, if Valid ((x, y, z) : V3 K) then (1 : ℤ) else 0) =
      if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then (Fintype.card K : ℤ) - 3 else 0 := by
    intro x y
    split_ifs with h
    · obtain ⟨hx, hy, hxy⟩ := h
      have : ∀ z : K, Valid ((x, y, z) : V3 K) ↔ z ∉ ({0, x, y} : Finset K) := by
        intro z; simp only [Valid, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨-, -, h3, -, h5, h6⟩; exact ⟨h3, Ne.symm h5, Ne.symm h6⟩
        · rintro ⟨h3, h5, h6⟩; exact ⟨hx, hy, h3, hxy, Ne.symm h5, Ne.symm h6⟩
      simp only [this]
      rw [sum_boole, card_avoid]
      have : ({0, x, y} : Finset K).card = 3 := by
        rw [card_insert_of_notMem, card_pair hxy]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm hx, Ne.symm hy⟩
      rw [this]; push_cast; ring
    · refine sum_eq_zero (fun z _ => ?_)
      rw [if_neg]
      rintro ⟨h1, h2, -, h4, -, -⟩
      exact h ⟨h1, h2, h4⟩
  simp_rw [inner]
  have mid : ∀ x : K, (∑ y : K, if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then (Fintype.card K : ℤ) - 3 else (0 : ℤ)) =
      if x ≠ 0 then ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) else 0 := by
    intro x
    split_ifs with hx
    · have : ∀ y : K, (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y) ↔ y ∉ ({0, x} : Finset K) := by
        intro y; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => ⟨h.2.1, Ne.symm h.2.2⟩, fun h => ⟨hx, h.1, Ne.symm h.2⟩⟩
      simp only [this]
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_avoid, card_pair (Ne.symm hx)]
      push_cast; ring
    · refine sum_eq_zero (fun y _ => ?_)
      rw [if_neg]; rintro ⟨h, -⟩; exact hx h
  simp_rw [mid]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have := card_avoid (K := K) {0}
  simp only [mem_singleton, card_singleton, Nat.cast_one] at this
  rw [this]; ring

omit [Fintype K] in
lemma neg_eq_self_iff {x : K} (hx : x ≠ 0) : -x = x ↔ (2 : K) = 0 := by
  constructor
  · intro h
    have : (2 : K) * x = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_right hx
  · intro h
    linear_combination (-x) * h

lemma sum_validA :
    (∑ a : V3 K, if Valid a ∧ a.2.1 = a.1 + a.2.2 then (1 : ℤ) else 0) =
      ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) - 3 + ech K) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have inner : ∀ x : K, (∑ y : K, ∑ z : K, if Valid ((x, y, z) : V3 K) ∧ y = x + z then (1 : ℤ)
      else 0) = if x ≠ 0 then (Fintype.card K : ℤ) - 3 + ech K else 0 := by
    intro x
    rw [Finset.sum_comm]
    have hy : ∀ z : K, (∑ y : K, if Valid ((x, y, z) : V3 K) ∧ y = x + z then (1 : ℤ) else 0) =
        if Valid ((x, x + z, z) : V3 K) then 1 else 0 := by
      intro z
      rw [Finset.sum_eq_single (x + z)]
      · simp
      · intro y _ hy; rw [if_neg]; rintro ⟨-, h⟩; exact hy h
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hy]
    split_ifs with hx
    · have : ∀ z : K, Valid ((x, x + z, z) : V3 K) ↔ z ∉ ({0, x, -x} : Finset K) := by
        intro z; simp only [Valid, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨-, h2, h3, -, h5, -⟩
          exact ⟨h3, Ne.symm h5, fun h => h2 (by rw [h]; ring)⟩
        · rintro ⟨h3, h5, h6⟩
          refine ⟨hx, fun h => h6 (by linear_combination h), h3,
            fun h => h3 (by linear_combination -h), Ne.symm h5, fun h => hx (by linear_combination h)⟩
      simp only [this]
      rw [sum_boole, card_avoid]
      unfold ech
      split_ifs with h2
      · have : ({0, x, -x} : Finset K).card = 2 := by
          rw [(neg_eq_self_iff hx).mpr h2, Finset.insert_eq_of_mem (mem_singleton_self x),
            card_pair (Ne.symm hx)]
        rw [this]; push_cast; ring
      · have : ({0, x, -x} : Finset K).card = 3 := by
          rw [card_insert_of_notMem, card_pair]
          · intro h; exact h2 ((neg_eq_self_iff hx).mp h.symm)
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨Ne.symm hx, fun h => hx (by linear_combination h)⟩
        rw [this]; push_cast; ring
    · refine sum_eq_zero (fun z _ => ?_)
      rw [if_neg]; rintro ⟨h, -⟩; exact hx h
  simp_rw [inner]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have := card_avoid (K := K) {0}
  simp only [mem_singleton, card_singleton, Nat.cast_one] at this
  rw [this]

end Zval


section Zval2
variable {K : Type} [Field K] [Fintype K]


def swapxy : V3 K ≃ V3 K where
  toFun a := (a.2.1, a.1, a.2.2)
  invFun a := (a.2.1, a.1, a.2.2)
  left_inv a := rfl
  right_inv a := rfl

lemma sum_validB :
    (∑ a : V3 K, if Valid a ∧ a.1 = a.2.1 + a.2.2 then (1 : ℤ) else 0) =
      ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) - 3 + ech K) := by
  rw [← sum_validA (K := K), ← (swapxy (K := K)).sum_comp]
  refine sum_congr rfl (fun a _ => ?_)
  obtain ⟨x, y, z⟩ := a
  simp only [swapxy, Equiv.coe_fn_mk, Valid]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩; exact ⟨⟨h2, h1, h3, Ne.symm h4, h6, h5⟩, h7⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩; exact ⟨⟨h2, h1, h3, Ne.symm h4, h6, h5⟩, h7⟩

lemma Zstd_val : ((Zset (K := K) std).card : ℤ) =
    ((Fintype.card K : ℤ) - 1) ^ 2 * (((Fintype.card K : ℤ) - 3) ^ 2 * ((Fintype.card K : ℤ) - 4) + 2 * ech K) := by
  rw [card_Zstd_sum]
  have : ∀ a : V3 K, (if Valid a then ((Bset a).card : ℤ) else 0) =
      ((Fintype.card K : ℤ) - 1) * (((Fintype.card K : ℤ) - 5) * (if Valid a then 1 else 0)
        + (if Valid a ∧ a.2.1 = a.1 + a.2.2 then 1 else 0)
        + (if Valid a ∧ a.1 = a.2.1 + a.2.2 then 1 else 0)) := by
    intro a
    by_cases h1 : Valid a
    · rw [if_pos h1, Bset_val h1, if_pos h1]; simp only [h1, true_and]; ring
    · rw [if_neg h1, if_neg h1]; simp only [h1, false_and, if_false]; ring
  rw [sum_congr rfl (fun a _ => this a), ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_valid, sum_validA, sum_validB]
  ring

lemma Y_full : (((arcs K 6).filter (fun u => Conc u t0)).card : ℤ)
    = (arcs K 4).card * (((Fintype.card K : ℤ) - 1) ^ 2 * (((Fintype.card K : ℤ) - 3) ^ 2 * ((Fintype.card K : ℤ) - 4) + 2 * ech K)) := by
  rw [Y_val, Zstd_val]

lemma V7_val : 6 * ((arcs K 7).card : ℤ) =
    (arcs K 6).card * (6 * (((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) ^ 2 - 14 * (Fintype.card K : ℤ) + 55)))
    - ((Fintype.card K : ℤ) - 1) * (90 * ((arcs K 4).card * (((Fintype.card K : ℤ) - 1) ^ 2 * (((Fintype.card K : ℤ) - 3) ^ 2 * ((Fintype.card K : ℤ) - 4) + 2 * ech K)))) := by
  rw [V7, sum_T6, Y_full]

end Zval2


section Transfer
variable {K : Type} [Field K] [Fintype K]


lemma card_X0 : (((univ : Finset (V3 K)).filter (fun φ => φ ≠ 0)).card : ℤ) = (Fintype.card K : ℤ) ^ 3 - 1 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (V3 K))) (p := fun φ => φ = 0)
  rw [card_univ, card_V3, filter_eq' univ (0 : V3 K)] at h
  simp only [mem_univ, if_true, card_singleton] at h
  have : (1 : ℤ) + ((univ : Finset (V3 K)).filter (fun φ => ¬ φ = 0)).card
      = ((Fintype.card K ^ 3 : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- The number of lines (nonzero functionals) missing every point of an `n`-arc. -/
lemma dual_count {n : ℕ} (hn : 3 ≤ n) {u : Fin n → V3 K} (hu : IsArc u) :
    6 * (((univ : Finset (V3 K)).filter (fun φ => ∀ i, dot φ (u i) ≠ 0)).card : ℤ) =
      6 * ((Fintype.card K : ℤ) ^ 3 - 1) - 6 * n * ((Fintype.card K : ℤ) ^ 2 - 1) + 3 * n * (n - 1) * ((Fintype.card K : ℤ) - 1) := by
  set X0 := (univ : Finset (V3 K)).filter (fun φ => φ ≠ 0) with hX0
  have hfe : (univ : Finset (V3 K)).filter (fun φ => ∀ i, dot φ (u i) ≠ 0) =
      X0.filter (fun φ => ¬ ∃ i ∈ (univ : Finset (Fin n)), dot φ (u i) = 0) := by
    ext φ
    simp only [hX0, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact h ⟨0, by omega⟩ (by simp [dot])
      · rintro ⟨i, hi⟩; exact h i hi
    · rintro ⟨-, h⟩ i hi; exact h ⟨i, hi⟩
  have hsplit := card_filter_add_card_filter_not (s := X0)
    (p := fun φ => ∃ i ∈ (univ : Finset (Fin n)), dot φ (u i) = 0)
  have hsplit' : ((X0.filter (fun φ => ∃ i ∈ (univ : Finset (Fin n)), dot φ (u i) = 0)).card : ℤ)
      + (X0.filter (fun φ => ¬ ∃ i ∈ (univ : Finset (Fin n)), dot φ (u i) = 0)).card
      = X0.card := by exact_mod_cast hsplit
  have hzero3 : ∀ φ : V3 K, ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      dot φ (u i) = 0 → dot φ (u j) = 0 → dot φ (u k) = 0 → φ = 0 := by
    intro φ i j k hij hik hjk h1 h2 h3
    have hc := arc_cross_ne hn hu hij
    have := (two_planes hc φ).1 ⟨by rw [dot_comm]; exact h1, by rw [dot_comm]; exact h2⟩
    obtain ⟨t, rfl⟩ := parallel this hc
    rw [dot_comm, dot_smul, ← det3_eq_dot] at h3
    have ht : t = 0 := (mul_eq_zero.mp h3).resolve_right (hu k i j (Ne.symm hik) (Ne.symm hjk) hij)
    rw [ht, zero_smul]
  have hie := ie3 X0 (univ : Finset (Fin n)) (fun i φ => dot φ (u i) = 0) (fun φ hφ => by
    simp only [hX0, mem_filter, mem_univ, true_and] at hφ
    by_contra hc
    push_neg at hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ :=
      (two_lt_card_iff (s := (univ : Finset (Fin n)).filter (fun i => dot φ (u i) = 0))).mp
        (by omega)
    simp only [mem_filter, mem_univ, true_and] at ha hb hc'
    exact hφ (hzero3 φ a b c hab hac hbc ha hb hc'))
  have s1 : ∀ i : Fin n, ((X0.filter (fun φ => dot φ (u i) = 0)).card : ℤ) = (Fintype.card K : ℤ) ^ 2 - 1 := by
    intro i
    have : X0.filter (fun φ => dot φ (u i) = 0) =
        ((univ : Finset (V3 K)).filter (fun φ => dot (u i) φ = 0)).erase 0 := by
      ext φ; simp only [hX0, mem_filter, mem_univ, true_and, mem_erase]
      rw [dot_comm φ (u i)]
    rw [this, card_erase_of_mem (by simp [dot_zero]), card_plane (arc_ne_zero hn hu i)]
    have : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
    push_cast [this] <;> ring
  have s2 : ∀ ij ∈ (univ : Finset (Fin n)).offDiag,
      ((X0.filter (fun φ => dot φ (u ij.1) = 0 ∧ dot φ (u ij.2) = 0)).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
    rintro ⟨i, j⟩ hij
    simp only [mem_offDiag, mem_univ, true_and] at hij
    have hc := arc_cross_ne hn hu hij
    have : X0.filter (fun φ => dot φ (u (i, j).1) = 0 ∧ dot φ (u (i, j).2) = 0) =
        ((univ : Finset (V3 K)).filter (fun φ => cross (cross (u i) (u j)) φ = 0)).erase 0 := by
      ext φ
      simp only [hX0, mem_filter, mem_univ, true_and, mem_erase, ← two_planes hc φ]
      rw [dot_comm φ (u i), dot_comm φ (u j)]
    rw [this, card_erase_of_mem (by simp [cross]), card_line hc]
    have : 1 ≤ Fintype.card K := Fintype.card_pos
    push_cast [this] <;> ring
  have s3 : ∀ t ∈ trip (univ : Finset (Fin n)),
      ((X0.filter (fun φ => dot φ (u t.1) = 0 ∧ dot φ (u t.2.1) = 0 ∧ dot φ (u t.2.2) = 0)).card
        : ℤ) = 0 := by
    rintro ⟨i, j, k⟩ ht
    simp only [trip, mem_filter, mem_product, mem_univ, true_and] at ht
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro φ hφ ⟨h1, h2, h3⟩
    simp only [hX0, mem_filter, mem_univ, true_and] at hφ
    exact hφ (hzero3 φ i j k ht.1 ht.2.1 ht.2.2 h1 h2 h3)
  rw [sum_congr rfl (fun i _ => s1 i), sum_congr rfl s2, sum_congr rfl s3, sum_const, sum_const,
    sum_const_zero, offDiag_card, card_univ, Fintype.card_fin] at hie
  have hX : (X0.card : ℤ) = (Fintype.card K : ℤ) ^ 3 - 1 := card_X0
  rw [hfe]
  have hnn : n ≤ n * n := Nat.le_mul_self n
  simp only [nsmul_eq_mul] at hie
  push_cast [hnn] at hie
  rw [filter_congr_decidable] at hie
  linear_combination 6 * hsplit' - hie + 6 * hX

lemma frame_for (φ : V3 K) (hφ : φ ≠ 0) :
    ∃ A B C : V3 K, dot φ A = 1 ∧ dot φ B = 0 ∧ dot φ C = 0 ∧ det3 A B C ≠ 0 := by
  obtain ⟨f1, f2, f3⟩ := φ
  by_cases e1 : f1 = 0
  · by_cases e2 : f2 = 0
    · have e3 : f3 ≠ 0 := by rintro rfl; exact hφ (by simp [e1, e2])
      refine ⟨(0, 0, f3⁻¹), (f3, 0, -f1), (0, f3, -f2), ?_, ?_, ?_, ?_⟩
      · simp [dot, e3]
      · simp only [dot]; ring
      · simp only [dot]; ring
      · have : det3 ((0, 0, f3⁻¹) : V3 K) (f3, 0, -f1) (0, f3, -f2) = f3 := by
          simp only [det3]; field_simp; ring
        rw [this]; exact e3
    · refine ⟨(0, f2⁻¹, 0), (f2, -f1, 0), (0, -f3, f2), ?_, ?_, ?_, ?_⟩
      · simp [dot, e2]
      · simp only [dot]; ring
      · simp only [dot]; ring
      · have : det3 ((0, f2⁻¹, 0) : V3 K) (f2, -f1, 0) (0, -f3, f2) = -f2 := by
          simp only [det3]; field_simp; ring
        rw [this]; exact neg_ne_zero.mpr e2
  · refine ⟨(f1⁻¹, 0, 0), (-f2, f1, 0), (-f3, 0, f1), ?_, ?_, ?_, ?_⟩
    · simp [dot, e1]
    · simp only [dot]; ring
    · simp only [dot]; ring
    · have : det3 ((f1⁻¹, 0, 0) : V3 K) (-f2, f1, 0) (-f3, 0, f1) = f1 := by
        simp only [det3]; field_simp; ring
      rw [this]; exact e1

def Wset (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset (Fin n → V3 K) :=
  (arcs K n).filter (fun u => ∀ i, (u i).1 ≠ 0)

omit [Fintype K] in
lemma isArc_bmap1 {n : ℕ} {A B C : V3 K} (hD : det3 A B C ≠ 0) (s : Fin n → V3 K) :
    IsArc (fun i => bmap A B C (s i)) ↔ IsArc s := by
  have := isArc_bmap hD (fun _ => (1 : K)) (fun _ => one_ne_zero) s
  simpa using this

lemma transitive_count {n : ℕ} (φ : V3 K) (hφ : φ ≠ 0) :
    ((arcs K n).filter (fun u => ∀ i, dot φ (u i) ≠ 0)).card = (Wset K n).card := by
  obtain ⟨A, B, C, hA, hB, hC, hD⟩ := frame_for φ hφ
  have hdot : ∀ x : V3 K, dot φ (bmap A B C x) = x.1 := by
    intro x
    simp only [bmap, dot_add, dot_smul, hA, hB, hC]; ring
  symm
  refine card_nbij' (fun u i => bmap A B C (u i)) (fun u i => binv A B C (u i)) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Wset, mem_coe, mem_filter, arcs_mem] at hu ⊢
    exact ⟨(isArc_bmap1 hD u).mpr hu.1, fun i => by rw [hdot]; exact hu.2 i⟩
  · intro u hu
    simp only [Wset, mem_coe, mem_filter, arcs_mem] at hu ⊢
    refine ⟨?_, fun i => ?_⟩
    · rw [← isArc_bmap1 hD]; simpa [bmap_binv hD] using hu.1
    · have := hu.2 i; rw [← bmap_binv hD (u i), hdot] at this; exact this
  · intro u _; funext i; simp [binv_bmap hD]
  · intro u _; funext i; simp [bmap_binv hD]

/-- `((Fintype.card K : ℤ)^3 - 1) W_n = ((Fintype.card K : ℤ) - 1) D_n V_n`, in the form multiplied by 6. -/
lemma transfer {n : ℕ} (hn : 3 ≤ n) :
    6 * ((Fintype.card K : ℤ) ^ 3 - 1) * ((Wset K n).card : ℤ) =
      (arcs K n).card * (6 * ((Fintype.card K : ℤ) ^ 3 - 1) - 6 * n * ((Fintype.card K : ℤ) ^ 2 - 1) + 3 * n * (n - 1) * ((Fintype.card K : ℤ) - 1)) := by
  set X0 := (univ : Finset (V3 K)).filter (fun φ => φ ≠ 0) with hX0
  have hdc : ∑ φ ∈ X0, ((arcs K n).filter (fun u => ∀ i, dot φ (u i) ≠ 0)).card
      = ∑ u ∈ arcs K n, (X0.filter (fun φ => ∀ i, dot φ (u i) ≠ 0)).card := by
    simp only [card_filter]
    exact sum_comm
  have hL : ∑ φ ∈ X0, ((arcs K n).filter (fun u => ∀ i, dot φ (u i) ≠ 0)).card
      = X0.card * (Wset K n).card := by
    rw [sum_congr rfl (fun φ hφ => transitive_count φ (by simpa [hX0] using hφ)), sum_const,
      smul_eq_mul]
  have hR : ∀ u ∈ arcs K n, X0.filter (fun φ => ∀ i, dot φ (u i) ≠ 0) =
      (univ : Finset (V3 K)).filter (fun φ => ∀ i, dot φ (u i) ≠ 0) := by
    intro u _
    ext φ; simp only [hX0, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rintro rfl; exact h ⟨0, by omega⟩ (by simp [dot])
  have key : ((X0.card * (Wset K n).card : ℕ) : ℤ) = ∑ u ∈ arcs K n,
      (((univ : Finset (V3 K)).filter (fun φ => ∀ i, dot φ (u i) ≠ 0)).card : ℤ) := by
    rw [← hL, hdc]; push_cast
    exact sum_congr rfl (fun u hu => by rw [hR u hu])
  push_cast at key
  rw [card_X0] at key
  have : 6 * ((Fintype.card K : ℤ) ^ 3 - 1) * ((Wset K n).card : ℤ) = ∑ u ∈ arcs K n,
      6 * (((univ : Finset (V3 K)).filter (fun φ => ∀ i, dot φ (u i) ≠ 0)).card : ℤ) := by
    rw [← mul_sum, ← key]; ring
  rw [this, sum_congr rfl (fun u hu => dual_count hn (arcs_mem.mp hu)), sum_const, nsmul_eq_mul]

end Transfer


section Affine

variable {K : Type} [Field K] [Fintype K]


lemma isArc_smul {n : ℕ} (μ : Fin n → K) (hμ : ∀ i, μ i ≠ 0) (s : Fin n → V3 K) :
    IsArc (fun i => μ i • s i) ↔ IsArc s := by
  have hD : det3 ((1, 0, 0) : V3 K) (0, 1, 0) (0, 0, 1) ≠ 0 := by simp [det3]
  have hb : ∀ x : V3 K, bmap (1, 0, 0) (0, 1, 0) (0, 0, 1) x = x := by
    rintro ⟨a, b, c⟩; simp [bmap]
  have := isArc_bmap hD μ hμ s
  simpa only [hb] using this

/-- The affine point `(x, y)` as the vector `(1, x, y)`. -/
def lift (a : K × K) : V3 K := (1, a.1, a.2)

def AffArc {n : ℕ} (p : Fin n → K × K) : Prop := IsArc (fun i => lift (p i))

def affs (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset (Fin n → K × K) := univ.filter AffArc

def lams (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset (Fin n → K) :=
  Fintype.piFinset (fun _ => (univ : Finset K).filter (fun x => x ≠ 0))

lemma card_units : (((univ : Finset K).filter (fun x => x ≠ 0)).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset K)) (p := fun x => x = 0)
  rw [card_univ, filter_eq' univ (0 : K)] at h
  simp only [mem_univ, if_true, card_singleton] at h
  have : (1 : ℤ) + ((univ : Finset K).filter (fun x => ¬ x = 0)).card
      = ((Fintype.card K : ℕ) : ℤ) := by exact_mod_cast h
  linarith

lemma card_lams (n : ℕ) : ((lams K n).card : ℤ) = ((Fintype.card K : ℤ) - 1) ^ n := by
  rw [lams, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
    card_units]

lemma Wset_card (n : ℕ) : ((Wset K n).card : ℤ) = ((Fintype.card K : ℤ) - 1) ^ n * (affs K n).card := by
  have : (Wset K n).card = (lams K n ×ˢ affs K n).card := by
    symm
    refine card_nbij' (fun x i => x.1 i • lift (x.2 i))
      (fun u => (fun i => (u i).1, fun i => ((u i).2.1 / (u i).1, (u i).2.2 / (u i).1)))
      ?_ ?_ ?_ ?_
    · rintro ⟨l, p⟩ h
      simp only [mem_coe, mem_product, lams, Fintype.mem_piFinset, mem_filter, mem_univ,
        true_and, affs, AffArc] at h
      simp only [Wset, mem_coe, mem_filter, arcs_mem]
      refine ⟨(isArc_smul l h.1 _).mpr h.2, fun i => ?_⟩
      simp [lift, h.1 i]
    · intro u hu
      simp only [Wset, mem_coe, mem_filter, arcs_mem] at hu
      simp only [mem_coe, mem_product, lams, Fintype.mem_piFinset, mem_filter, mem_univ,
        true_and, affs, AffArc]
      refine ⟨hu.2, ?_⟩
      have e : (fun i => lift ((u i).2.1 / (u i).1, (u i).2.2 / (u i).1)) =
          fun i => ((u i).1)⁻¹ • u i := by
        funext i
        have := hu.2 i
        ext <;> simp [lift, div_eq_inv_mul, this]
      rw [e, isArc_smul _ (fun i => inv_ne_zero (hu.2 i))]
      exact hu.1
    · rintro ⟨l, p⟩ h
      simp only [mem_coe, mem_product, lams, Fintype.mem_piFinset, mem_filter, mem_univ,
        true_and] at h
      simp only [lift, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
      refine ⟨trivial, ?_⟩
      funext i
      simp [mul_div_cancel_left₀ _ (h.1 i)]
    · intro u hu
      simp only [Wset, mem_coe, mem_filter] at hu
      funext i
      have := hu.2 i
      ext <;> simp [lift, this, mul_div_cancel₀]
  rw [this, card_product, Nat.cast_mul, card_lams]

end Affine

section Unordered

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma mdet (a b c : K × K) :
    Matrix.det !![(1 : K), 1, 1; a.1, b.1, c.1; a.2, b.2, c.2] = det3 (lift a) (lift b) (lift c) := by
  simp [Matrix.det_fin_three, det3, lift]; ring

def GoodSet (S : Finset (K × K)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    Matrix.det !![(1 : K), 1, 1; a.1, b.1, c.1; a.2, b.2, c.2] ≠ 0

lemma countArcs_eq (n : ℕ) :
    countArcs K n = (((univ : Finset (K × K)).powersetCard n).filter GoodSet).card := by
  unfold countArcs GoodSet
  convert rfl

omit [Fintype K] in
lemma affArc_iff {n : ℕ} {p : Fin n → K × K} :
    AffArc p ↔ ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Matrix.det !![(1 : K), 1, 1; (p i).1, (p j).1, (p k).1; (p i).2, (p j).2, (p k).2] ≠ 0 := by
  simp only [AffArc, IsArc, mdet]

omit [Fintype K] in
lemma affArc_inj {n : ℕ} (hn : 3 ≤ n) {p : Fin n → K × K} (hp : AffArc p) :
    Function.Injective p := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ := exists_third hn i j
  apply hp i j k hne (Ne.symm hki) (Ne.symm hkj)
  simp only [hij]
  exact det3_self12 _ _

lemma card_fiber {n : ℕ} (S : Finset (K × K)) (hS : S.card = n) :
    ((univ : Finset (Fin n → K × K)).filter
      (fun p => Function.Injective p ∧ ∀ i, p i ∈ S)).card = n.factorial := by
  have e : (univ : Finset (Fin n → K × K)).filter
      (fun p => Function.Injective p ∧ ∀ i, p i ∈ S) =
      (univ : Finset (Fin n ↪ S)).image (fun f i => (f i : K × K)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hinj, hmem⟩
      refine ⟨⟨fun i => ⟨p i, hmem i⟩, fun a b hab => hinj (congrArg Subtype.val hab)⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨fun a b hab => f.injective (Subtype.ext hab), fun i => (f i).2⟩
  rw [e, card_image_of_injective, card_univ, Fintype.card_embedding_eq, Fintype.card_coe, hS,
    Fintype.card_fin, Nat.descFactorial_self]
  intro f g hfg
  exact Function.Embedding.ext (fun i => Subtype.ext (congrFun hfg i))

lemma affs_card {n : ℕ} (hn : 3 ≤ n) : (affs K n).card = n.factorial * countArcs K n := by
  rw [countArcs_eq, card_eq_sum_card_fiberwise (f := fun p => univ.image p)
    (t := ((univ : Finset (K × K)).powersetCard n).filter GoodSet)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun S hS => ?_)
    rw [mem_filter, mem_powersetCard] at hS
    rw [← card_fiber S hS.1.2]
    congr 1
    ext p
    simp only [affs, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hp, rfl⟩
      exact ⟨affArc_inj hn hp, fun i => mem_image_of_mem p (mem_univ i)⟩
    · rintro ⟨hinj, hmem⟩
      have himg : univ.image p = S := by
        apply eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, -, rfl⟩ := mem_image.mp hx
          exact hmem i
        · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hS.1.2]
      refine ⟨?_, himg⟩
      rw [affArc_iff]
      intro i j k hij hik hjk
      exact hS.2 _ (hmem i) _ (hmem j) _ (hmem k) (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)
  · intro p hp
    simp only [affs, mem_coe, mem_filter, mem_univ, true_and] at hp
    have hinj := affArc_inj hn hp
    simp only [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩,
      ?_⟩
    intro a ha b hb c hc hab hac hbc
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    obtain ⟨k, -, rfl⟩ := mem_image.mp hc
    exact (affArc_iff.mp hp) i j k (fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl))
      (fun h => hbc (h ▸ rfl))

end Unordered

section Final

variable {K : Type} [Field K] [Fintype K]


lemma q_ge_two : 2 ≤ (Fintype.card K : ℤ) := by
  have : 1 < Fintype.card K := Fintype.one_lt_card
  exact_mod_cast this

/-- The count of 7-point arcs: `5040 f_7 = (Fintype.card K : ℤ)^3 ((Fintype.card K : ℤ)+1) ((Fintype.card K : ℤ)-1)^2 ((Fintype.card K : ℤ)^2-6q+15) (H((Fintype.card K : ℤ)) - 30 [char 2])`. -/
theorem f7_formula : 5040 * (countArcs K 7 : ℤ) =
    (Fintype.card K : ℤ) ^ 3 * ((Fintype.card K : ℤ) + 1) * ((Fintype.card K : ℤ) - 1) ^ 2 * ((Fintype.card K : ℤ) ^ 2 - 6 * (Fintype.card K : ℤ) + 15) *
      (((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) * ((Fintype.card K : ℤ) ^ 2 - 9 * (Fintype.card K : ℤ) + 21) * ((Fintype.card K : ℤ) ^ 2 - 14 * (Fintype.card K : ℤ) + 55)
        - 15 * ((Fintype.card K : ℤ) - 3) ^ 2 * ((Fintype.card K : ℤ) - 4) - 30 * ech K) := by
  have tr := transfer (K := K) (n := 7) (by norm_num)
  have hW := Wset_card (K := K) 7
  have hA : ((affs K 7).card : ℤ) = 5040 * countArcs K 7 := by
    rw [affs_card (by norm_num), show Nat.factorial 7 = 5040 from rfl]; push_cast; ring
  have h7 := V7_val (K := K)
  rw [V6, V5, V4, V3_val] at h7
  push_cast at tr
  have hq := q_ge_two (K := K)
  have key : ((Fintype.card K : ℤ) ^ 3 - 1) * ((Fintype.card K : ℤ) - 1) ^ 7 * (36 * (5040 * (countArcs K 7 : ℤ)) - 36 *
      ((Fintype.card K : ℤ) ^ 3 * ((Fintype.card K : ℤ) + 1) * ((Fintype.card K : ℤ) - 1) ^ 2 * ((Fintype.card K : ℤ) ^ 2 - 6 * (Fintype.card K : ℤ) + 15) *
      (((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) * ((Fintype.card K : ℤ) ^ 2 - 9 * (Fintype.card K : ℤ) + 21) * ((Fintype.card K : ℤ) ^ 2 - 14 * (Fintype.card K : ℤ) + 55)
        - 15 * ((Fintype.card K : ℤ) - 3) ^ 2 * ((Fintype.card K : ℤ) - 4) - 30 * ech K))) = 0 := by
    linear_combination 6 * tr - 36 * ((Fintype.card K : ℤ) ^ 3 - 1) * hW - 36 * ((Fintype.card K : ℤ) ^ 3 - 1) * ((Fintype.card K : ℤ) - 1) ^ 7 * hA
      + (6 * ((Fintype.card K : ℤ) ^ 3 - 1) - 6 * 7 * ((Fintype.card K : ℤ) ^ 2 - 1) + 3 * 7 * (7 - 1) * ((Fintype.card K : ℤ) - 1)) * h7
  have hc : ((Fintype.card K : ℤ) ^ 3 - 1) * ((Fintype.card K : ℤ) - 1) ^ 7 ≠ 0 := by
    have h1 : 0 < (Fintype.card K : ℤ) ^ 3 - 1 := by nlinarith
    have h2 : 0 < ((Fintype.card K : ℤ) - 1) ^ 7 := pow_pos (by linarith) 7
    positivity
  have := (mul_eq_zero.mp key).resolve_left hc
  linarith

/-- The count of 5-point arcs: `120 f_5 = ((Fintype.card K : ℤ)^2-4q+6)((Fintype.card K : ℤ)^3-(Fintype.card K : ℤ))((Fintype.card K : ℤ)^3-(Fintype.card K : ℤ)^2)((Fintype.card K : ℤ)-2)((Fintype.card K : ℤ)-3)`. -/
theorem f5_formula : 120 * (countArcs K 5 : ℤ) =
    ((Fintype.card K : ℤ) ^ 2 - 4 * (Fintype.card K : ℤ) + 6) * ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ)) * ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ) ^ 2) * ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) := by
  have tr := transfer (K := K) (n := 5) (by norm_num)
  have hW := Wset_card (K := K) 5
  have hA : ((affs K 5).card : ℤ) = 120 * countArcs K 5 := by
    rw [affs_card (by norm_num), show Nat.factorial 5 = 120 from rfl]; push_cast; ring
  have h5 := V5 (K := K)
  rw [V4, V3_val] at h5
  push_cast at tr
  have hq := q_ge_two (K := K)
  have key : ((Fintype.card K : ℤ) ^ 3 - 1) * ((Fintype.card K : ℤ) - 1) ^ 5 * (36 * (120 * (countArcs K 5 : ℤ)) - 36 *
      (((Fintype.card K : ℤ) ^ 2 - 4 * (Fintype.card K : ℤ) + 6) * ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ)) * ((Fintype.card K : ℤ) ^ 3 - (Fintype.card K : ℤ) ^ 2) * ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3))) = 0 := by
    linear_combination 6 * tr - 36 * ((Fintype.card K : ℤ) ^ 3 - 1) * hW - 36 * ((Fintype.card K : ℤ) ^ 3 - 1) * ((Fintype.card K : ℤ) - 1) ^ 5 * hA
      + 6 * (6 * ((Fintype.card K : ℤ) ^ 3 - 1) - 6 * 5 * ((Fintype.card K : ℤ) ^ 2 - 1) + 3 * 5 * (5 - 1) * ((Fintype.card K : ℤ) - 1)) * h5
  have hc : ((Fintype.card K : ℤ) ^ 3 - 1) * ((Fintype.card K : ℤ) - 1) ^ 5 ≠ 0 := by
    have h1 : 0 < (Fintype.card K : ℤ) ^ 3 - 1 := by nlinarith
    have h2 : 0 < ((Fintype.card K : ℤ) - 1) ^ 5 := pow_pos (by linarith) 5
    positivity
  have := (mul_eq_zero.mp key).resolve_left hc
  linarith

lemma two_eq_zero_iff : (2 : K) = 0 ↔ ¬ Odd (Fintype.card K) := by
  rw [Nat.not_odd_iff_even, Nat.even_iff, ← FiniteField.even_card_iff_char_two]
  constructor
  · intro h
    have h2 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [ringChar.spec] at h2
    exact ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left CharP.ringChar_ne_one
  · intro h
    have h2 : ((2 : ℕ) : K) = 0 := by rw [ringChar.spec, h]
    exact_mod_cast h2

lemma ech_odd (ho : Odd (Fintype.card K)) : ech K = 0 := by
  unfold ech
  rw [if_neg]
  exact fun h => (two_eq_zero_iff.mp h) ho

lemma ech_even (ho : ¬ Odd (Fintype.card K)) : ech K = 1 := by
  unfold ech
  rw [if_pos (two_eq_zero_iff.mpr ho)]

/-- The closed form, as a function of `x = (Fintype.card K : ℤ)` and `e = [char 2]`, divided by `7! = 5040`. -/
def fv {R : Type} [Field R] (x e : R) : R :=
  x ^ 3 * (x + 1) * (x - 1) ^ 2 * (x ^ 2 - 6 * x + 15) *
    ((x - 2) * (x - 3) * (x ^ 2 - 9 * x + 21) * (x ^ 2 - 14 * x + 55)
      - 15 * (x - 3) ^ 2 * (x - 4) - 30 * e) / 5040

lemma count7_cast {R : Type} [Field R] [CharZero R] :
    ((countArcs K 7 : ℕ) : R) = fv ((Fintype.card K : ℕ) : R) ((ech K : ℤ) : R) := by
  have h := congrArg (Int.cast : ℤ → R) (f7_formula (K := K))
  push_cast at h
  rw [fv, eq_div_iff (by norm_num : (5040 : R) ≠ 0)]
  linear_combination h

end Final

open Polynomial in
/-- The polynomial that the counts over fields of odd order follow. -/
def Podd (R : Type) [Field R] : Polynomial R :=
  C (1 / 5040) * (X ^ 3 * (X + 1) * (X - 1) ^ 2 * (X ^ 2 - 6 * X + 15) *
    ((X - 2) * (X - 3) * (X ^ 2 - 9 * X + 21) * (X ^ 2 - 14 * X + 55)
      - 15 * (X - 3) ^ 2 * (X - 4)))

lemma eval_Podd {R : Type} [Field R] (x : R) : (Podd R).eval x = fv x 0 := by
  simp [Podd, fv]
  ring

lemma fv_diff {R : Type} [Field R] (x : R) :
    fv x 0 - fv x 1 = x ^ 3 * (x + 1) * (x - 1) ^ 2 * (x ^ 2 - 6 * x + 15) * 30 / 5040 := by
  unfold fv; ring

theorem main_proof :
    (¬ ∃ P : Polynomial ℂ, ∀ (K : Type) [Field K] [Fintype K],
        P.eval (Fintype.card K : ℂ) = (countArcs K 7 : ℂ)) ∧
    (∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
        (P.eval (Fintype.card K : ℚ) = (countArcs K 7 : ℚ) ↔ Odd (Fintype.card K))) ∧
    (∀ (K : Type) [Field K] [Fintype K],
        Fintype.card K = 32 → countArcs K 5 = 6795662573568) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨P, hP⟩
    have hodd : ∀ p : ℕ, p.Prime → 2 < p → P.eval (p : ℂ) = (Podd ℂ).eval (p : ℂ) := by
      intro p hp h2
      haveI := Fact.mk hp
      have h := hP (ZMod p)
      rw [ZMod.card] at h
      have ho : Odd (Fintype.card (ZMod p)) := by
        rw [ZMod.card]; exact hp.odd_of_ne_two (by omega)
      rw [h, eval_Podd, count7_cast, ech_odd ho, ZMod.card]
      simp
    have hinf : Set.Infinite {x : ℂ | P.eval x = (Podd ℂ).eval x} := by
      have hS : Set.Infinite {p : ℕ | p.Prime ∧ 2 < p} := by
        apply Set.infinite_of_not_bddAbove
        rintro ⟨b, hb⟩
        obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (b + 3)
        have := hb ⟨hp2, by omega⟩
        omega
      have := (Set.infinite_image_iff
        ((Nat.cast_injective (R := ℂ)).injOn (s := {p : ℕ | p.Prime ∧ 2 < p}))).mpr hS
      refine this.mono ?_
      rintro x ⟨p, ⟨hp, h2⟩, rfl⟩
      exact hodd p hp h2
    have hPeq := Polynomial.eq_of_infinite_eval_eq P (Podd ℂ) hinf
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 := hP (ZMod 2)
    have he : ¬ Odd (Fintype.card (ZMod 2)) := by rw [ZMod.card]; decide
    rw [hPeq, eval_Podd, count7_cast, ech_even he, ZMod.card] at h2
    norm_num [fv] at h2
  · refine ⟨Podd ℚ, fun K _ _ => ?_⟩
    rw [eval_Podd, count7_cast]
    by_cases ho : Odd (Fintype.card K)
    · simp [ho, ech_odd ho]
    · rw [ech_even ho]
      simp only [ho, iff_false, Int.cast_one]
      intro h
      have hd := fv_diff ((Fintype.card K : ℕ) : ℚ)
      rw [h, sub_self] at hd
      have hq : (2 : ℚ) ≤ ((Fintype.card K : ℕ) : ℚ) := by
        have : 1 < Fintype.card K := Fintype.one_lt_card
        exact_mod_cast this
      set x : ℚ := ((Fintype.card K : ℕ) : ℚ)
      have h1 : 0 < x ^ 3 := by positivity
      have h2 : 0 < x + 1 := by linarith
      have h3 : 0 < (x - 1) ^ 2 := by nlinarith
      have h4 : 0 < x ^ 2 - 6 * x + 15 := by nlinarith [sq_nonneg (x - 3)]
      have : 0 < x ^ 3 * (x + 1) * (x - 1) ^ 2 * (x ^ 2 - 6 * x + 15) * 30 / 5040 := by
        positivity
      linarith
  · intro K _ _ hK
    have h := f5_formula (K := K)
    rw [hK] at h
    norm_num at h
    have : (countArcs K 5 : ℤ) = 6795662573568 := by linarith
    exact_mod_cast this
end

end OMA.S_mo_438470

theorem OMA.solution : type_of% @OMA.S_mo_438470.main := OMA.S_mo_438470.main_proof
