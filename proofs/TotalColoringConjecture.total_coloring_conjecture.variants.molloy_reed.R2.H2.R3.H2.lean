import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3
import Mathlib

namespace MolloyReedR2H2R3H2

section Haxell

variable {U L : Type*} [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L]

private def reached (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) : Finset U :=
  insert u₀ (T.filter fun u => ∃ a ∈ A, adj a (u, f u))

private def newNbrs (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (x : U × L) : Finset U :=
  (T \ reached adj T u₀ f A).filter fun u => adj x (u, f u)

private def IndepOn (adj : (U × L) → (U × L) → Prop) (T : Finset U) (f : U → L) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ adj (u, f u) (v, f v)

private structure Good (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) : Prop where
  mem_reached : ∀ (j : ℕ) (hj : j < A.length), A[j].1 ∈ reached adj T u₀ f (A.take j)
  indep : ∀ (i j : ℕ) (hi : i < A.length) (hj : j < A.length),
    i < j → A[i] ≠ A[j] ∧ ¬ adj A[i] A[j]
  no_old : ∀ (j : ℕ) (hj : j < A.length), ∀ u ∈ reached adj T u₀ f (A.take j),
    u ∈ T → A[j] ≠ (u, f u) ∧ ¬ adj A[j] (u, f u)
  new_pos : ∀ (j : ℕ) (hj : j < A.length),
    0 < (newNbrs adj T u₀ f (A.take j) A[j]).card

private lemma reached_nil (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) :
    reached adj T u₀ f [] = {u₀} := by
  ext u
  simp [reached]

private lemma reached_subset_insert (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) :
    reached adj T u₀ f A ⊆ insert u₀ T := by
  intro u hu
  simp only [reached, Finset.mem_insert, Finset.mem_filter] at hu ⊢
  rcases hu with rfl | ⟨huT, _⟩
  · left; rfl
  · right; exact huT

private lemma mem_reached_self (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) :
    u₀ ∈ reached adj T u₀ f A := by
  simp [reached]

private lemma reached_append_singleton (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (x : U × L) :
    reached adj T u₀ f (A ++ [x]) = reached adj T u₀ f A ∪ newNbrs adj T u₀ f A x := by
  ext u
  simp only [reached, newNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_sdiff, List.mem_append, List.mem_singleton]
  constructor
  · rintro (rfl | ⟨huT, a, ha | rfl, hadj⟩)
    · left; left; rfl
    · left; right; exact ⟨huT, a, ha, hadj⟩
    · by_cases h : u = u₀ ∨ (u ∈ T ∧ ∃ a ∈ A, adj a (u, f u))
      · left; exact h
      · right; exact ⟨⟨huT, h⟩, hadj⟩
  · rintro ((rfl | ⟨huT, a, ha, hadj⟩) | ⟨⟨huT, _⟩, hadj⟩)
    · left; rfl
    · right; exact ⟨huT, a, Or.inl ha, hadj⟩
    · right; exact ⟨huT, x, Or.inr rfl, hadj⟩

private lemma disjoint_reached_newNbrs (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (x : U × L) :
    Disjoint (reached adj T u₀ f A) (newNbrs adj T u₀ f A x) := by
  rw [Finset.disjoint_left]
  intro u hu hnu
  simp only [newNbrs, Finset.mem_filter, Finset.mem_sdiff] at hnu
  exact hnu.1.2 hu

private lemma card_reached_append_singleton (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (x : U × L) :
    (reached adj T u₀ f (A ++ [x])).card =
      (reached adj T u₀ f A).card + (newNbrs adj T u₀ f A x).card := by
  rw [reached_append_singleton, Finset.card_union_of_disjoint (disjoint_reached_newNbrs adj T u₀ f A x)]

private lemma newNbrs_card_le (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (Δ : ℕ) (hdeg : ∀ x : U × L, (Finset.univ.filter (fun y => adj x y)).card ≤ Δ)
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (x : U × L) :
    (newNbrs adj T u₀ f A x).card ≤ Δ := by
  have hinj : Function.Injective (fun u : U => (u, f u)) := fun _ _ h => congrArg Prod.fst h
  have hsub : (newNbrs adj T u₀ f A x).image (fun u => (u, f u)) ⊆
      Finset.univ.filter (fun y => adj x y) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    simp only [newNbrs, Finset.mem_filter] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu.2
  calc (newNbrs adj T u₀ f A x).card
      = ((newNbrs adj T u₀ f A x).image (fun u => (u, f u))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter (fun y => adj x y)).card := Finset.card_le_card hsub
    _ ≤ Δ := hdeg x

private lemma good_nil (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) : Good adj T u₀ f [] :=
  ⟨fun _ hj => by simp at hj, fun _ _ hi => by simp at hi,
    fun _ hj => by simp at hj, fun _ hj => by simp at hj⟩

private lemma good_take (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L))
    (hG : Good adj T u₀ f A) (k : ℕ) (hk : k ≤ A.length) :
    Good adj T u₀ f (A.take k) := by
  have hlen : (A.take k).length = k := List.length_take_of_le hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjk : j < k := hlen ▸ hj
    have hjA : j < A.length := lt_of_lt_of_le hjk hk
    have htake : (A.take k).take j = A.take j := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjk)]
    rw [htake, List.getElem_take]
    exact hG.mem_reached j hjA
  · intro i j hi hj hij
    have hik : i < k := hlen ▸ hi
    have hjk : j < k := hlen ▸ hj
    rw [List.getElem_take, List.getElem_take]
    exact hG.indep i j (lt_of_lt_of_le hik hk) (lt_of_lt_of_le hjk hk) hij
  · intro j hj u hu huT
    have hjk : j < k := hlen ▸ hj
    have hjA : j < A.length := lt_of_lt_of_le hjk hk
    have htake : (A.take k).take j = A.take j := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjk)]
    rw [htake] at hu
    rw [List.getElem_take]
    exact hG.no_old j hjA u hu huT
  · intro j hj
    have hjk : j < k := hlen ▸ hj
    have hjA : j < A.length := lt_of_lt_of_le hjk hk
    have htake : (A.take k).take j = A.take j := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjk)]
    rw [htake, List.getElem_take]
    exact hG.new_pos j hjA

private lemma length_add_one_le_card_reached (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L))
    (hG : Good adj T u₀ f A) :
    A.length + 1 ≤ (reached adj T u₀ f A).card := by
  suffices ∀ k ≤ A.length, k + 1 ≤ (reached adj T u₀ f (A.take k)).card by
    simpa [List.take_length] using this A.length le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp [reached_nil]
  | succ k ih =>
    intro hk
    have hklt : k < A.length := Nat.lt_of_succ_le hk
    have htake : A.take (k + 1) = A.take k ++ [A[k]] := List.take_succ_eq_append_getElem hklt
    rw [htake, card_reached_append_singleton]
    have h1 := ih (Nat.le_of_lt hklt)
    have h2 := hG.new_pos k hklt
    omega

private lemma good_length_le (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (hu₀ : u₀ ∉ T) (f : U → L) (A : List (U × L))
    (hG : Good adj T u₀ f A) :
    A.length ≤ T.card := by
  have h1 := length_add_one_le_card_reached adj T u₀ f A hG
  have h2 : (reached adj T u₀ f A).card ≤ (insert u₀ T).card :=
    Finset.card_le_card (reached_subset_insert adj T u₀ f A)
  rw [Finset.card_insert_of_notMem hu₀] at h2
  omega

private lemma good_append_singleton (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (x : U × L)
    (hG : Good adj T u₀ f A)
    (hx_mem : x.1 ∈ reached adj T u₀ f A)
    (hx_A : ∀ a ∈ A, a ≠ x ∧ ¬ adj a x)
    (hx_old : ∀ u ∈ reached adj T u₀ f A, u ∈ T → x ≠ (u, f u) ∧ ¬ adj x (u, f u))
    (hx_pos : 0 < (newNbrs adj T u₀ f A x).card) :
    Good adj T u₀ f (A ++ [x]) := by
  have hlen : (A ++ [x]).length = A.length + 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hlen] at hj
    by_cases hlt : j < A.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.getElem_append_left hlt]
      exact hG.mem_reached j hlt
    · have hjeq : j = A.length := by omega
      subst hjeq
      rw [List.take_left, List.getElem_append_right le_rfl]
      simpa using hx_mem
  · intro i j hi hj hij
    rw [hlen] at hi hj
    have hiA : i < A.length := by omega
    by_cases hjA : j < A.length
    · rw [List.getElem_append_left hiA, List.getElem_append_left hjA]
      exact hG.indep i j hiA hjA hij
    · have hjeq : j = A.length := by omega
      subst hjeq
      rw [List.getElem_append_left hiA, List.getElem_append_right le_rfl]
      simpa using hx_A A[i] (List.getElem_mem hiA)
  · intro j hj u hu huT
    rw [hlen] at hj
    by_cases hlt : j < A.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hu
      rw [List.getElem_append_left hlt]
      exact hG.no_old j hlt u hu huT
    · have hjeq : j = A.length := by omega
      subst hjeq
      rw [List.take_left] at hu
      rw [List.getElem_append_right le_rfl]
      simpa using hx_old u hu huT
  · intro j hj
    rw [hlen] at hj
    by_cases hlt : j < A.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.getElem_append_left hlt]
      exact hG.new_pos j hlt
    · have hjeq : j = A.length := by omega
      subst hjeq
      rw [List.take_left, List.getElem_append_right le_rfl]
      simpa using hx_pos

private lemma exists_free_vertex (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (Δ : ℕ) (hdeg : ∀ x : U × L, (Finset.univ.filter (fun y => adj x y)).card ≤ Δ)
    (hL : 2 * (Δ + 1) ≤ Fintype.card L)
    (T : Finset U) (u₀ : U) (hu₀ : u₀ ∉ T) (f : U → L) (A : List (U × L))
    (hG : Good adj T u₀ f A) :
    ∃ x : U × L,
      x.1 ∈ reached adj T u₀ f A ∧
      (∀ a ∈ A, a ≠ x ∧ ¬ adj a x) ∧
      (∀ u ∈ reached adj T u₀ f A, u ∈ T → x ≠ (u, f u) ∧ ¬ adj x (u, f u)) := by
  let S : Finset U := reached adj T u₀ f A
  let closedNbr (z : U × L) : Finset (U × L) := insert z (Finset.univ.filter (fun y => adj z y))
  have hcn : ∀ z : U × L, (closedNbr z).card ≤ Δ + 1 := fun z =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg z) 1)
  let F₁ : Finset (U × L) := A.toFinset.biUnion closedNbr
  let F₂ : Finset (U × L) := (S.erase u₀).biUnion (fun u => closedNbr (u, f u))
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u₀, mem_reached_self adj T u₀ f A⟩
  have hA_le : A.toFinset.card ≤ S.card - 1 := by
    have h1 := List.toFinset_card_le A
    have h2 : A.length + 1 ≤ S.card := length_add_one_le_card_reached adj T u₀ f A hG
    omega
  have hF₁ : F₁.card ≤ (S.card - 1) * (Δ + 1) := by
    calc F₁.card
        ≤ ∑ a ∈ A.toFinset, (closedNbr a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A.toFinset, (Δ + 1) := Finset.sum_le_sum (fun a _ => hcn a)
      _ = A.toFinset.card * (Δ + 1) := by simp
      _ ≤ (S.card - 1) * (Δ + 1) := Nat.mul_le_mul_right _ hA_le
  have hF₂ : F₂.card ≤ (S.card - 1) * (Δ + 1) := by
    calc F₂.card
        ≤ ∑ u ∈ S.erase u₀, (closedNbr (u, f u)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S.erase u₀, (Δ + 1) := Finset.sum_le_sum (fun u _ => hcn (u, f u))
      _ = (S.erase u₀).card * (Δ + 1) := by simp
      _ = (S.card - 1) * (Δ + 1) := by
        rw [Finset.card_erase_of_mem (mem_reached_self adj T u₀ f A)]
  have hbox : (S ×ˢ (Finset.univ : Finset L)).card = S.card * Fintype.card L := by
    rw [Finset.card_product, Finset.card_univ]
  have hlt : (F₁ ∪ F₂).card < (S ×ˢ (Finset.univ : Finset L)).card := by
    have hu : (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
    have hmul : 2 * S.card * (Δ + 1) ≤ S.card * Fintype.card L := by
      calc 2 * S.card * (Δ + 1) = S.card * (2 * (Δ + 1)) := by ring
        _ ≤ S.card * Fintype.card L := Nat.mul_le_mul_left _ hL
    have hstrict : 2 * (S.card - 1) * (Δ + 1) < 2 * S.card * (Δ + 1) := by
      have h1 : 2 * (S.card - 1) < 2 * S.card := by omega
      exact Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos Δ)
    rw [hbox]
    linarith
  have hne : ((S ×ˢ (Finset.univ : Finset L)) \ (F₁ ∪ F₂)).Nonempty :=
    Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter (S ×ˢ (Finset.univ : Finset L)) (F₁ ∪ F₂)
      have := Finset.card_le_card (Finset.inter_subset_right
        (s₁ := S ×ˢ (Finset.univ : Finset L)) (s₂ := F₁ ∪ F₂))
      omega)
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_union] at hx
  refine ⟨x, hx.1.1, ?_, ?_⟩
  · intro a ha
    have hnot : x ∉ closedNbr a := fun h =>
      hx.2 (Or.inl (Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha, h⟩))
    simp only [closedNbr, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hnot
    exact ⟨Ne.symm hnot.1, hnot.2⟩
  · intro u hu huT
    have hu0 : u ≠ u₀ := fun h => hu₀ (h ▸ huT)
    have hnot : x ∉ closedNbr (u, f u) := fun h =>
      hx.2 (Or.inr (Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, hu⟩, h⟩))
    simp only [closedNbr, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hnot
    exact ⟨hnot.1, fun h => hnot.2 (hadj_symm _ _ h)⟩

private def degAt (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (j : ℕ) : ℕ :=
  if h : j < A.length then (newNbrs adj T u₀ f (A.take j) A[j]).card else 0

private def prefixSum (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (Δ : ℕ) (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, degAt adj T u₀ f A j * (Δ + 2) ^ (T.card - 1 - j)

private def pot (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (Δ : ℕ) (T : Finset U) (u₀ : U) (f : U → L) (A : List (U × L)) : ℕ :=
  prefixSum adj Δ T u₀ f A A.length + (Δ + 2) ^ (T.card - A.length)

private lemma pot_append_lt (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (Δ : ℕ) (hdeg : ∀ x : U × L, (Finset.univ.filter (fun y => adj x y)).card ≤ Δ)
    (T : Finset U) (u₀ : U) (hu₀ : u₀ ∉ T) (f : U → L) (A : List (U × L)) (x : U × L)
    (hG' : Good adj T u₀ f (A ++ [x])) :
    pot adj Δ T u₀ f (A ++ [x]) < pot adj Δ T u₀ f A := by
  have hlen' : (A ++ [x]).length = A.length + 1 := by simp
  have hleM : A.length + 1 ≤ T.card := by
    simpa [hlen'] using good_length_le adj T u₀ hu₀ f (A ++ [x]) hG'
  have hsum : prefixSum adj Δ T u₀ f (A ++ [x]) (A.length + 1) =
      prefixSum adj Δ T u₀ f A A.length +
        (newNbrs adj T u₀ f A x).card * (Δ + 2) ^ (T.card - 1 - A.length) := by
    unfold prefixSum
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hjA : j < A.length := Finset.mem_range.mp hj
      have hjA' : j < (A ++ [x]).length := by omega
      unfold degAt
      rw [dif_pos hjA', dif_pos hjA, List.take_append_of_le_length (Nat.le_of_lt hjA),
        List.getElem_append_left hjA]
    · unfold degAt
      have hlt : A.length < (A ++ [x]).length := by omega
      rw [dif_pos hlt, List.take_left, List.getElem_append_right le_rfl]
      simp
  have hdle : (newNbrs adj T u₀ f A x).card ≤ Δ := newNbrs_card_le adj Δ hdeg T u₀ f A x
  have hpow : (Δ + 2) ^ (T.card - A.length) =
      (Δ + 2) * (Δ + 2) ^ (T.card - 1 - A.length) := by
    rw [show T.card - A.length = (T.card - 1 - A.length) + 1 by omega, pow_succ, mul_comm]
  have hpow_pos : 0 < (Δ + 2) ^ (T.card - 1 - A.length) := by positivity
  unfold pot
  rw [hlen', hsum, show T.card - (A.length + 1) = T.card - 1 - A.length by omega, hpow]
  have hmul : ((newNbrs adj T u₀ f A x).card + 1) * (Δ + 2) ^ (T.card - 1 - A.length) <
      (Δ + 2) * (Δ + 2) ^ (T.card - 1 - A.length) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
  linarith

private lemma indepOn_update (adj : (U × L) → (U × L) → Prop)
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (T : Finset U) (f : U → L) (hI : IndepOn adj T f)
    (u : U) (l : L) (hfree : ∀ w ∈ T, ¬ adj (u, l) (w, f w)) :
    IndepOn adj (insert u T) (Function.update f u l) := by
  intro a ha b hb hab
  simp only [Finset.mem_insert] at ha hb
  by_cases hau : a = u
  · subst hau
    have hbu : b ≠ a := Ne.symm hab
    have hbT : b ∈ T := hb.resolve_left hbu
    simpa [Function.update, hbu] using hfree b hbT
  · by_cases hbu : b = u
    · subst hbu
      have haT : a ∈ T := ha.resolve_left hau
      have := hfree a haT
      simpa [Function.update, hau] using fun h => this (hadj_symm _ _ h)
    · have haT : a ∈ T := ha.resolve_left hau
      have hbT : b ∈ T := hb.resolve_left hbu
      simpa [Function.update, hau, hbu] using hI a haT b hbT hab

private lemma extend_transversal (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (Δ : ℕ) (hdeg : ∀ x : U × L, (Finset.univ.filter (fun y => adj x y)).card ≤ Δ)
    (hL : 2 * (Δ + 1) ≤ Fintype.card L)
    (T : Finset U) (u₀ : U) (hu₀ : u₀ ∉ T) :
    (∃ f : U → L, IndepOn adj T f) → ∃ g : U → L, IndepOn adj (insert u₀ T) g := by
  rintro ⟨f₀, hf₀⟩
  suffices hmain : ∀ P : ℕ, ∀ (f : U → L) (A : List (U × L)),
      IndepOn adj T f → Good adj T u₀ f A → pot adj Δ T u₀ f A = P →
      ∃ g : U → L, IndepOn adj (insert u₀ T) g by
    exact hmain (pot adj Δ T u₀ f₀ []) f₀ [] hf₀ (good_nil adj T u₀ f₀) rfl
  intro P
  induction P using Nat.strong_induction_on with
  | h P ih =>
    -- Inner resolution lemma: given a vertex x in reached(f, A) with no neighbor in A or T
    have hresolve : ∀ k : ℕ, ∀ (f : U → L) (A : List (U × L)) (x : U × L),
        A.length = k →
        IndepOn adj T f → Good adj T u₀ f A →
        (∀ j < A.length, prefixSum adj Δ T u₀ f A (j + 1) < P) →
        x.1 ∈ reached adj T u₀ f A →
        (∀ a ∈ A, a ≠ x ∧ ¬ adj a x) →
        (∀ w ∈ T, ¬ adj x (w, f w)) →
        ∃ g : U → L, IndepOn adj (insert u₀ T) g := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro f A x hlen hI hG hbound hx_mem hx_A hx_T
        rcases x with ⟨u, l⟩
        by_cases hu0 : u = u₀
        · subst hu0
          exact ⟨Function.update f u l, indepOn_update adj hadj_symm T f hI u l hx_T⟩
        · have hu_reach : u ∈ T ∧ ∃ a ∈ A, adj a (u, f u) := by
            simp only [reached, Finset.mem_insert, Finset.mem_filter] at hx_mem
            exact hx_mem.resolve_left hu0
          have huT : u ∈ T := hu_reach.1
          have hex : ∃ j : ℕ, ∃ hj : j < A.length, adj A[j] (u, f u) := by
            obtain ⟨a, haA, hadj⟩ := hu_reach.2
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem haA
            exact ⟨j, hj, hadj⟩
          let j : ℕ := Nat.find hex
          have hj_spec : ∃ hj : j < A.length, adj A[j] (u, f u) := Nat.find_spec hex
          obtain ⟨hjA, hj_adj⟩ := hj_spec
          have hj_min : ∀ t < j, ∀ ht : t < A.length, ¬ adj A[t] (u, f u) := by
            intro t ht htA h
            exact Nat.find_min hex ht ⟨htA, h⟩
          let f' : U → L := Function.update f u l
          have hf'_ne : ∀ {w : U}, w ≠ u → f' w = f w := fun h => Function.update_of_ne h l f
          have hI' : IndepOn adj T f' := by
            have h1 := indepOn_update adj hadj_symm T f hI u l hx_T
            intro a ha b hb hab
            exact h1 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
          have hu_not_reach : ∀ t ≤ j, u ∉ reached adj T u₀ f (A.take t) := by
            intro t ht hu_in
            simp only [reached, Finset.mem_insert, Finset.mem_filter] at hu_in
            rcases hu_in with rfl | ⟨_, a, ha, hadj⟩
            · exact hu0 rfl
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
              have hit : i < t := by
                have := List.length_take_le t A
                omega
              have hiA : i < A.length := by omega
              rw [List.getElem_take] at hadj
              exact hj_min i (by omega) hiA hadj
          have hreach_eq : ∀ t ≤ j,
              reached adj T u₀ f' (A.take t) = reached adj T u₀ f (A.take t) := by
            intro t ht
            ext w
            simp only [reached, Finset.mem_insert, Finset.mem_filter]
            by_cases hwu : w = u
            · subst hwu
              constructor
              · rintro (rfl | ⟨_, a, ha, hadj⟩)
                · left; rfl
                · exfalso
                  have haA : a ∈ A := List.mem_of_mem_take ha
                  have : f' w = l := by simp [f']
                  rw [this] at hadj
                  exact (hx_A a haA).2 hadj
              · rintro (rfl | ⟨_, a, ha, hadj⟩)
                · left; rfl
                · exfalso
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
                  have hit : i < t := by
                    have := List.length_take_le t A
                    omega
                  have hiA : i < A.length := by omega
                  rw [List.getElem_take] at hadj
                  exact hj_min i (by omega) hiA hadj
            · have hfw : f' w = f w := Function.update_of_ne hwu l f
              rw [hfw]
          have hnew_lt : ∀ (t : ℕ) (ht : t < j),
              newNbrs adj T u₀ f' (A.take t) (A[t]'(by omega)) =
              newNbrs adj T u₀ f (A.take t) (A[t]'(by omega)) := by
            intro t ht
            ext w
            simp only [newNbrs, Finset.mem_filter, Finset.mem_sdiff, hreach_eq t (Nat.le_of_lt ht)]
            by_cases hwu : w = u
            · subst hwu
              have hf'w : f' w = l := by simp [f']
              rw [hf'w]
              have h1 : ¬ adj A[t] (w, l) := (hx_A A[t] (List.getElem_mem (by omega))).2
              have h2 : ¬ adj A[t] (w, f w) := hj_min t ht (by omega)
              simp [h1, h2]
            · rw [hf'_ne hwu]
          have hu_in_newj : u ∈ newNbrs adj T u₀ f (A.take j) A[j] := by
            simp only [newNbrs, Finset.mem_filter, Finset.mem_sdiff]
            exact ⟨⟨huT, hu_not_reach j le_rfl⟩, hj_adj⟩
          have hnew_j : newNbrs adj T u₀ f' (A.take j) A[j] =
              (newNbrs adj T u₀ f (A.take j) A[j]).erase u := by
            ext w
            simp only [newNbrs, Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff,
              hreach_eq j le_rfl]
            by_cases hwu : w = u
            · subst hwu
              have hf'w : f' w = l := by simp [f']
              rw [hf'w]
              have h1 : ¬ adj A[j] (w, l) := (hx_A A[j] (List.getElem_mem hjA)).2
              simp [h1]
            · rw [hf'_ne hwu]
              simp [hwu]
          have hcard_j : (newNbrs adj T u₀ f' (A.take j) A[j]).card =
              (newNbrs adj T u₀ f (A.take j) A[j]).card - 1 := by
            rw [hnew_j, Finset.card_erase_of_mem hu_in_newj]
          have hG_take_j : Good adj T u₀ f' (A.take j) := by
            have hGt := good_take adj T u₀ f A hG j (Nat.le_of_lt hjA)
            have hlenj : (A.take j).length = j := List.length_take_of_le (Nat.le_of_lt hjA)
            refine ⟨?_, hGt.indep, ?_, ?_⟩
            · intro t ht
              have htj : t < j := hlenj ▸ ht
              have htake : (A.take j).take t = A.take t := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt htj)]
              rw [htake, hreach_eq t (Nat.le_of_lt htj)]
              simpa [htake] using hGt.mem_reached t ht
            · intro t ht w hw hwT
              have htj : t < j := hlenj ▸ ht
              have htake : (A.take j).take t = A.take t := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt htj)]
              rw [htake, hreach_eq t (Nat.le_of_lt htj)] at hw
              have hwu : w ≠ u := fun h => hu_not_reach t (Nat.le_of_lt htj) (h ▸ hw)
              rw [hf'_ne hwu]
              simpa [htake] using hGt.no_old t ht w (by simpa [htake] using hw) hwT
            · intro t ht
              have htj : t < j := hlenj ▸ ht
              have htake : (A.take j).take t = A.take t := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt htj)]
              rw [htake, List.getElem_take, hnew_lt t htj]
              exact hG.new_pos t (by omega)
          by_cases hpos : 0 < (newNbrs adj T u₀ f' (A.take j) A[j]).card
          · -- Subcase A: A.take (j + 1) is Good for f' with strictly smaller potential < P
            let A' : List (U × L) := A.take (j + 1)
            have hA'eq : A' = A.take j ++ [A[j]] := List.take_succ_eq_append_getElem hjA
            have hG' : Good adj T u₀ f' A' := by
              rw [hA'eq]
              apply good_append_singleton adj T u₀ f' (A.take j) A[j] hG_take_j
              · rw [hreach_eq j le_rfl]
                exact hG.mem_reached j hjA
              · intro a ha
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
                have hij : i < j := by
                  have := List.length_take_le j A
                  omega
                rw [List.getElem_take]
                exact hG.indep i j (by omega) hjA hij
              · intro w hw hwT
                rw [hreach_eq j le_rfl] at hw
                have hwu : w ≠ u := fun h => hu_not_reach j le_rfl (h ▸ hw)
                rw [hf'_ne hwu]
                exact hG.no_old j hjA w hw hwT
              · exact hpos
            have hlenA' : A'.length = j + 1 := List.length_take_of_le hjA
            have hpot_eq : pot adj Δ T u₀ f' A' = prefixSum adj Δ T u₀ f A (j + 1) := by
              unfold pot prefixSum
              rw [hlenA', Finset.sum_range_succ, Finset.sum_range_succ]
              have hpref :
                  ∑ t ∈ Finset.range j, degAt adj T u₀ f' A' t * (Δ + 2) ^ (T.card - 1 - t) =
                  ∑ t ∈ Finset.range j, degAt adj T u₀ f A t * (Δ + 2) ^ (T.card - 1 - t) := by
                apply Finset.sum_congr rfl
                intro t ht
                have htj : t < j := Finset.mem_range.mp ht
                have htA' : t < A'.length := by omega
                have htA : t < A.length := by omega
                unfold degAt
                rw [dif_pos htA', dif_pos htA]
                have htake : A'.take t = A.take t := by
                  simp only [A', List.take_take, Nat.min_eq_left (by omega : t ≤ j + 1)]
                have hget : A'[t] = A[t] := by simp [A']
                rw [htake, hget, hnew_lt t htj]
              rw [hpref]
              have hdegj' : degAt adj T u₀ f' A' j = (newNbrs adj T u₀ f (A.take j) A[j]).card - 1 := by
                unfold degAt
                have hjA' : j < A'.length := by omega
                rw [dif_pos hjA']
                have htake : A'.take j = A.take j := by
                  simp only [A', List.take_take, Nat.min_eq_left (Nat.le_succ j)]
                have hget : A'[j] = A[j] := by simp [A']
                rw [htake, hget, hcard_j]
              have hdegj : degAt adj T u₀ f A j = (newNbrs adj T u₀ f (A.take j) A[j]).card := by
                unfold degAt
                rw [dif_pos hjA]
              have hdj1 : 1 ≤ (newNbrs adj T u₀ f (A.take j) A[j]).card :=
                Finset.card_pos.mpr ⟨u, hu_in_newj⟩
              rw [hdegj', hdegj, show T.card - (j + 1) = T.card - 1 - j by omega]
              have : ((newNbrs adj T u₀ f (A.take j) A[j]).card - 1) * (Δ + 2) ^ (T.card - 1 - j) +
                  (Δ + 2) ^ (T.card - 1 - j) =
                  (newNbrs adj T u₀ f (A.take j) A[j]).card * (Δ + 2) ^ (T.card - 1 - j) := by
                calc ((newNbrs adj T u₀ f (A.take j) A[j]).card - 1) * (Δ + 2) ^ (T.card - 1 - j) +
                      (Δ + 2) ^ (T.card - 1 - j)
                    = ((newNbrs adj T u₀ f (A.take j) A[j]).card - 1 + 1) *
                        (Δ + 2) ^ (T.card - 1 - j) := by ring
                  _ = (newNbrs adj T u₀ f (A.take j) A[j]).card *
                        (Δ + 2) ^ (T.card - 1 - j) := by rw [Nat.sub_add_cancel hdj1]
              linarith
            exact ih (pot adj Δ T u₀ f' A') (hpot_eq ▸ hbound j hjA) f' A' hI' hG' rfl
          · -- Subcase B: A[j] now has zero neighbors in all of T under f'; recurse on j < k
            have hzero : newNbrs adj T u₀ f' (A.take j) A[j] = ∅ :=
              Finset.card_eq_zero.mp (by omega)
            have hAj_T : ∀ w ∈ T, ¬ adj A[j] (w, f' w) := by
              intro w hwT hadj
              by_cases hwR : w ∈ reached adj T u₀ f' (A.take j)
              · rw [hreach_eq j le_rfl] at hwR
                have hwu : w ≠ u := fun h => hu_not_reach j le_rfl (h ▸ hwR)
                rw [hf'_ne hwu] at hadj
                exact (hG.no_old j hjA w hwR hwT).2 hadj
              · have hmem : w ∈ newNbrs adj T u₀ f' (A.take j) A[j] := by
                  simp only [newNbrs, Finset.mem_filter, Finset.mem_sdiff]
                  exact ⟨⟨hwT, hwR⟩, hadj⟩
                rw [hzero] at hmem
                exact Finset.notMem_empty w hmem
            have hlenj : (A.take j).length = j := List.length_take_of_le (Nat.le_of_lt hjA)
            have hbound' : ∀ i < (A.take j).length,
                prefixSum adj Δ T u₀ f' (A.take j) (i + 1) < P := by
              intro i hi
              have hij : i < j := hlenj ▸ hi
              have hpeq : prefixSum adj Δ T u₀ f' (A.take j) (i + 1) =
                  prefixSum adj Δ T u₀ f A (i + 1) := by
                unfold prefixSum
                apply Finset.sum_congr rfl
                intro t ht
                have hti : t < i + 1 := Finset.mem_range.mp ht
                have htj : t < j := by omega
                have ht1 : t < (A.take j).length := by omega
                have ht2 : t < A.length := by omega
                unfold degAt
                rw [dif_pos ht1, dif_pos ht2]
                have htake : (A.take j).take t = A.take t := by
                  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt htj)]
                rw [htake, List.getElem_take, hnew_lt t htj]
              rw [hpeq]
              exact hbound i (by omega)
            have hAj_mem : A[j].1 ∈ reached adj T u₀ f' (A.take j) := by
              rw [hreach_eq j le_rfl]
              exact hG.mem_reached j hjA
            have hAj_A : ∀ a ∈ A.take j, a ≠ A[j] ∧ ¬ adj a A[j] := by
              intro a ha
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
              have hij : i < j := by omega
              rw [List.getElem_take]
              exact hG.indep i j (by omega) hjA hij
            exact ihk j (by omega) f' (A.take j) A[j] hlenj hI' hG_take_j hbound'
              hAj_mem hAj_A hAj_T
    -- Outer step: find a free vertex x in reached(f, A) × L
    intro f A hI hG hpot
    obtain ⟨x, hx_mem, hx_A, hx_old⟩ := exists_free_vertex adj hadj_symm Δ hdeg hL T u₀ hu₀ f A hG
    by_cases hpos : 0 < (newNbrs adj T u₀ f A x).card
    · have hG' : Good adj T u₀ f (A ++ [x]) :=
        good_append_singleton adj T u₀ f A x hG hx_mem hx_A hx_old hpos
      have hlt : pot adj Δ T u₀ f (A ++ [x]) < P :=
        hpot ▸ pot_append_lt adj Δ hdeg T u₀ hu₀ f A x hG'
      exact ih (pot adj Δ T u₀ f (A ++ [x])) hlt f (A ++ [x]) hI hG' rfl
    · have hzero : newNbrs adj T u₀ f A x = ∅ := Finset.card_eq_zero.mp (by omega)
      have hx_T : ∀ w ∈ T, ¬ adj x (w, f w) := by
        intro w hwT hadj
        by_cases hwR : w ∈ reached adj T u₀ f A
        · exact (hx_old w hwR hwT).2 hadj
        · have hmem : w ∈ newNbrs adj T u₀ f A x := by
            simp only [newNbrs, Finset.mem_filter, Finset.mem_sdiff]
            exact ⟨⟨hwT, hwR⟩, hadj⟩
          rw [hzero] at hmem
          exact Finset.notMem_empty w hmem
      have hbound : ∀ j < A.length, prefixSum adj Δ T u₀ f A (j + 1) < P := by
        intro j hj
        have hsub : prefixSum adj Δ T u₀ f A (j + 1) ≤ prefixSum adj Δ T u₀ f A A.length := by
          unfold prefixSum
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hj))
        have hpow_pos : 0 < (Δ + 2) ^ (T.card - A.length) := by positivity
        unfold pot at hpot
        omega
      exact hresolve A.length f A x rfl hI hG hbound hx_mem hx_A hx_T

private lemma haxell_transversal (adj : (U × L) → (U × L) → Prop) [DecidableRel adj]
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (Δ : ℕ) (hdeg : ∀ x : U × L, (Finset.univ.filter (fun y => adj x y)).card ≤ Δ)
    (hL : 2 * (Δ + 1) ≤ Fintype.card L) :
    ∃ f : U → L, ∀ u v : U, u ≠ v → ¬ adj (u, f u) (v, f v) := by
  have hLpos : 0 < Fintype.card L := by omega
  obtain ⟨l₀⟩ := Fintype.card_pos_iff.mp hLpos
  have hind : ∀ T : Finset U, ∃ f : U → L, IndepOn adj T f := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => l₀, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | @insert u₀ T hu₀ ih =>
      exact extend_transversal adj hadj_symm Δ hdeg hL T u₀ hu₀ ih
  obtain ⟨f, hf⟩ := hind Finset.univ
  exact ⟨f, fun u v huv => hf u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

end Haxell

end MolloyReedR2H2R3H2

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3.H2 := by
  classical
  intro V _ _ G _ d e he label old r B lists hr hold_prop hold_rej hfresh hsparse
  let U := {v : V // old v = none}
  let L := Fin (8 * r)
  let adj : (U × L) → (U × L) → Prop := fun x y =>
    x.1 ≠ y.1 ∧
      ((G.Adj x.1.1 y.1.1 ∧ lists x.1 x.2 = lists y.1 y.2) ∨
        (∃ z : V, G.Adj z x.1.1 ∧ G.Adj z y.1.1 ∧
          lists x.1 x.2 = label z x.1.1 ∧ lists y.1 y.2 = label z y.1.1))
  have hadj_symm : ∀ x y, adj x y → adj y x := by
    rintro x y ⟨hne, hA | ⟨z, hzx, hzy, hlx, hly⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨hA.1.symm, hA.2.symm⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨z, hzy, hzx, hly, hlx⟩⟩
  have hlabel_inj : ∀ (u z₁ z₂ : V), G.Adj z₁ u → G.Adj z₂ u →
      label z₁ u = label z₂ u → z₁ = z₂ := by
    intro u z₁ z₂ h1 h2 hlab
    have hlab' : e ⟨s(z₁, u), G.mem_edgeSet.mpr h1⟩ = e ⟨s(z₂, u), G.mem_edgeSet.mpr h2⟩ := by
      simpa [label, h1, h2] using hlab
    by_contra hne
    have hedge_ne : (⟨s(z₁, u), G.mem_edgeSet.mpr h1⟩ : G.edgeSet) ≠
        ⟨s(z₂, u), G.mem_edgeSet.mpr h2⟩ := by
      intro hsub
      have hsym : s(z₁, u) = s(z₂, u) := congrArg Subtype.val hsub
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne rfl
      · exact G.ne_of_adj h1 rfl
    exact he _ _ hedge_ne ⟨u, by simp, by simp⟩ hlab'
  have hlabel_symm : ∀ (z w : V), label z w = label w z := by
    intro z w
    by_cases h : G.Adj z w
    · have h' : G.Adj w z := h.symm
      simp only [label, dif_pos h, dif_pos h']
      congr 1
      exact Subtype.ext Sym2.eq_swap
    · have h' : ¬ G.Adj w z := fun hw => h hw.symm
      simp [label, dif_neg h, dif_neg h']
  have hdeg : ∀ x : U × L, (Finset.univ.filter (fun y => adj x y)).card ≤ 2 * r := by
    intro x
    let S₁ : Finset (U × L) := Finset.univ.filter fun y =>
      x.1 ≠ y.1 ∧ G.Adj x.1.1 y.1.1 ∧ lists x.1 x.2 = lists y.1 y.2
    let S₂ : Finset (U × L) := Finset.univ.filter fun y =>
      x.1 ≠ y.1 ∧ ∃ z : V, G.Adj z x.1.1 ∧ G.Adj z y.1.1 ∧
        lists x.1 x.2 = label z x.1.1 ∧ lists y.1 y.2 = label z y.1.1
    have hsub : Finset.univ.filter (fun y => adj x y) ⊆ S₁ ∪ S₂ := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj] at hy
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy.2 with hA | hB
      · exact Or.inl ⟨hy.1, hA⟩
      · exact Or.inr ⟨hy.1, hB⟩
    have hS₁ : S₁.card ≤ r := by
      have hinj : Set.InjOn Prod.fst (S₁ : Set (U × L)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases a with ⟨u₁, i₁⟩
        rcases b with ⟨u₂, i₂⟩
        dsimp at hab
        subst hab
        have hi : i₁ = i₂ := (lists u₁).injective (ha.2.2.symm.trans hb.2.2)
        subst hi
        rfl
      have himg : S₁.image Prod.fst ⊆ Finset.univ.filter (fun u : U => G.Adj x.1.1 u.1) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hy.2.1
      calc S₁.card
          = (S₁.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (fun u : U => G.Adj x.1.1 u.1)).card := Finset.card_le_card himg
        _ ≤ r := hsparse x.1.1
    have hS₂ : S₂.card ≤ r := by
      by_cases hex : ∃ z : V, G.Adj z x.1.1 ∧ lists x.1 x.2 = label z x.1.1
      · obtain ⟨z₀, hz₀_adj, hz₀_lab⟩ := hex
        have hinj : Set.InjOn Prod.fst (S₂ : Set (U × L)) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          rcases a with ⟨u₁, i₁⟩
          rcases b with ⟨u₂, i₂⟩
          dsimp at hab
          subst hab
          obtain ⟨za, hza1, hza2, hza3, hza4⟩ := ha.2
          obtain ⟨zb, hzb1, hzb2, hzb3, hzb4⟩ := hb.2
          have hza_eq : za = z₀ := hlabel_inj x.1.1 za z₀ hza1 hz₀_adj (hza3.symm.trans hz₀_lab)
          have hzb_eq : zb = z₀ := hlabel_inj x.1.1 zb z₀ hzb1 hz₀_adj (hzb3.symm.trans hz₀_lab)
          subst hza_eq
          subst hzb_eq
          have hi : i₁ = i₂ := (lists u₁).injective (hza4.trans hzb4.symm)
          subst hi
          rfl
        have himg : S₂.image Prod.fst ⊆ Finset.univ.filter (fun u : U => G.Adj z₀ u.1) := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨z, hz1, hz2, hz3, _⟩ := hy.2
          have hzeq : z = z₀ := hlabel_inj x.1.1 z z₀ hz1 hz₀_adj (hz3.symm.trans hz₀_lab)
          subst hzeq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hz2
        calc S₂.card
            = (S₂.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter (fun u : U => G.Adj z₀ u.1)).card := Finset.card_le_card himg
          _ ≤ r := hsparse z₀
      · have hS₂_empty : S₂ = ∅ := by
          ext y
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨_, z, hz1, _, hz3, _⟩
          exact hex ⟨z, hz1, hz3⟩
        rw [hS₂_empty]
        simp
    calc (Finset.univ.filter (fun y => adj x y)).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ r + r := Nat.add_le_add hS₁ hS₂
      _ = 2 * r := by omega
  have hL : 2 * (2 * r + 1) ≤ Fintype.card L := by
    simp only [L, Fintype.card_fin]
    omega
  obtain ⟨pick, hpick⟩ := MolloyReedR2H2R3H2.haxell_transversal adj hadj_symm (2 * r) hdeg hL
  let full : V → Fin (d + 1) := fun v =>
    match h : old v with
    | some a => a
    | none => lists ⟨v, h⟩ (pick ⟨v, h⟩)
  have hfull_some : ∀ v a, old v = some a → full v = a := by
    intro v a hv
    dsimp [full]
    split
    · rename_i b hb
      rw [hv] at hb
      exact Option.some.inj hb.symm
    · rename_i hb
      rw [hv] at hb
      cases hb
  have hfull_none : ∀ (u : U), full u.1 = lists u (pick u) := by
    rintro ⟨v, hv⟩
    dsimp [full]
    split
    · rename_i b hb
      rw [hv] at hb
      cases hb
    · rfl
  refine ⟨full, hfull_some, ?_, ?_⟩
  · -- Proper vertex coloring
    intro u v huv
    cases hu : old u with
    | some a =>
      cases hv : old v with
      | some b =>
        rw [hfull_some u a hu, hfull_some v b hv]
        intro hab
        subst hab
        exact hold_prop u v a huv hu hv
      | none =>
        rw [hfull_some u a hu, hfull_none ⟨v, hv⟩]
        intro hab
        exact hfresh ⟨v, hv⟩ (pick ⟨v, hv⟩) u huv.symm (hab ▸ hu)
    | none =>
      cases hv : old v with
      | some b =>
        rw [hfull_none ⟨u, hu⟩, hfull_some v b hv]
        intro hab
        exact hfresh ⟨u, hu⟩ (pick ⟨u, hu⟩) v huv (hab.symm ▸ hv)
      | none =>
        rw [hfull_none ⟨u, hu⟩, hfull_none ⟨v, hv⟩]
        intro hab
        have hne : (⟨u, hu⟩ : U) ≠ ⟨v, hv⟩ := fun h => G.ne_of_adj huv (congrArg Subtype.val h)
        exact hpick ⟨u, hu⟩ ⟨v, hv⟩ hne ⟨hne, Or.inl ⟨huv, hab⟩⟩
  · -- Rejection bound <= B + 2 at every vertex z
    intro z
    let S : Set (Sym2 V) :=
      {a : Sym2 V | z ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, full v = e ⟨a, ha⟩}
    let W₀ : Finset V := (G.neighborFinset z).filter fun w => full z = label z w
    let W₁ : Finset V := (G.neighborFinset z).filter fun w => old w = some (label z w)
    let W₂ : Finset V := (G.neighborFinset z).filter fun w => old w = none ∧ full w = label z w
    have hS_sub : S ⊆ ((W₀ ∪ W₁ ∪ W₂).image (fun w => s(z, w)) : Set (Sym2 V)) := by
      rintro a ⟨hza, ha, v, hva, hfv⟩
      rw [Finset.coe_image]
      obtain ⟨w, hwa⟩ := Sym2.mem_iff_exists.mp hza
      subst hwa
      have hzw : G.Adj z w := G.mem_edgeSet.mp ha
      have hwN : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hzw
      refine ⟨w, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_union, W₀, W₁, W₂, Finset.mem_filter]
      have hlab : label z w = e ⟨s(z, w), ha⟩ := by simp [label, hzw]
      rw [Sym2.mem_iff] at hva
      rcases hva with hvz | hvw
      · rw [hvz] at hfv
        left; left; exact ⟨hwN, hfv.trans hlab.symm⟩
      · rw [hvw] at hfv
        cases hw : old w with
        | some c =>
          left; right
          have hfc : full w = c := hfull_some w c hw
          rw [hfc] at hfv
          exact ⟨hwN, by rw [hfv, hlab]⟩
        | none =>
          right
          exact ⟨hwN, rfl, hfv.trans hlab.symm⟩
    have hW₀ : W₀.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      simp only [W₀, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      exact hlabel_inj z w₁ w₂ hw₁.1.symm hw₂.1.symm
        ((hlabel_symm w₁ z).trans (hw₁.2.symm.trans (hw₂.2.trans (hlabel_symm z w₂))))
    have hW₁ : W₁.card ≤ B := hold_rej z
    have hW₂ : W₂.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      simp only [W₂, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      by_contra hne
      let u₁ : U := ⟨w₁, hw₁.2.1⟩
      let u₂ : U := ⟨w₂, hw₂.2.1⟩
      have hu_ne : u₁ ≠ u₂ := fun h => hne (congrArg Subtype.val h)
      have h1 : lists u₁ (pick u₁) = label z u₁.1 := (hfull_none u₁).symm.trans hw₁.2.2
      have h2 : lists u₂ (pick u₂) = label z u₂.1 := (hfull_none u₂).symm.trans hw₂.2.2
      exact hpick u₁ u₂ hu_ne ⟨hu_ne, Or.inr ⟨z, hw₁.1, hw₂.1, h1, h2⟩⟩
    calc S.ncard
        ≤ (((W₀ ∪ W₁ ∪ W₂).image (fun w => s(z, w)) : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hS_sub (Finset.finite_toSet _)
      _ = ((W₀ ∪ W₁ ∪ W₂).image (fun w => s(z, w))).card := Set.ncard_coe_finset _
      _ ≤ (W₀ ∪ W₁ ∪ W₂).card := Finset.card_image_le
      _ ≤ (W₀ ∪ W₁).card + W₂.card := Finset.card_union_le _ _
      _ ≤ W₀.card + W₁.card + W₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + B + 1 := by omega
      _ = B + 2 := by omega
