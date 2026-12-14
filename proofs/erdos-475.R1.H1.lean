import OMAReductions.R_erdos_475_R1
import Mathlib

/-!
# Graham orderings for sets of three through twelve residues

The cases up to eight follow by adding one step to a sequenceable set.
For sizes n = 9, 10, 11, 12 we use two independent bounds on the prime.

* A maximal system of zero-sum rows and Hadamard's inequality give
  4^(n-1) p^2 ≤ n^n in a counterexample. The lift uses the integer
  ordering argument of Kravitz (arXiv:2407.01835, Theorem 1.3).
* Put m = n-2. The polynomial argument of Costa and Pellegrini
  (arXiv:2003.05939, Section 4, also used in erdos-475.R1.H1.R1)
  forces p to divide an integer coefficient. In our normalization we
  leave out the unused first element and set the distinguished next
  variable to zero when taking the coefficient. The result is a product
  of two Vandermonde determinants and squared prefix sums.

Expanding both determinants on the last row gives a recurrence on pairs
of exponent lists. We prove that recurrence, check its values by kernel
reduction with base-16 indices, and exclude all primes in the interval
using a gcd with a factorial. No numerical table is assumed.

Credit for the original size split goes to @kaitsbox37-pixel.
-/

/-!
### Sequenceability through seven elements

The definition is from arxiv-2205.12017 (@jarrettbranch), the small case from
its R1 (@shunendo181-boop). The proof for 3 to 7 elements uses the diffuse-poset
method of Alspach and Liversidge (2020). It is adapted from @walterreade's
merged proof of arxiv-2203.16658.R1.H2 in LeftToSolve PR #163347, via Nine.lean.
Only the certificates through size seven are included.
-/

namespace AL2020

/-- `A` is sequenceable. -/
def Sequenceable {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j, i < j → j ≤ l.length →
    (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length

/-- A list of at most two nonzero entries has the partial-sum property. -/
lemma short_list {G : Type} [AddCommGroup G] (l : List G) (hl : l.length ≤ 2)
    (h0 : ∀ x ∈ l, x ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · intro i j hij hj _
    simp at hj
    omega
  · intro i j hij hj _
    simp only [List.length_cons, List.length_nil] at hj ⊢
    omega
  · intro i j hij hj hs
    simp only [List.length_cons, List.length_nil] at hj ⊢
    have ha : a ≠ 0 := h0 a (by simp)
    have hb : b ≠ 0 := h0 b (by simp)
    interval_cases j <;> interval_cases i
    · simp at hs; exact absurd hs.symm ha
    · simp
    · simp at hs; exact absurd hs hb
  · simp at hl

lemma small {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) (h0 : (0 : G) ∉ A)
    (hA : A.card ≤ 2) : Sequenceable A :=
  ⟨A.toList, A.nodup_toList, Finset.toList_toFinset A,
    short_list _ (by simpa using hA) (fun x hx hx0 => h0 (hx0 ▸ Finset.mem_toList.mp hx))⟩

/-! ## Section 1: Diffuse posets and reduction from abelian groups -/

structure IsDiffuse (n : ℕ) (P : Finset (Fin n) → Prop) : Prop where
  empty_mem : P ∅
  card_ge_two : ∀ A, P A → A.Nonempty → 2 ≤ A.card
  union_mem : ∀ A B, P A → P B → Disjoint A B → P (A ∪ B)
  sdiff_mem : ∀ A B, P A → P B → A ⊆ B → P (B \ A)
  symmDiff_ge_three : ∀ A B, P A → P B → ¬ A ⊆ B → ¬ B ⊆ A → 3 ≤ (symmDiff A B).card

def SegFinset {n : ℕ} (l : List (Fin n)) (i j : ℕ) : Finset (Fin n) :=
  ((l.take j).drop i).toFinset

def PosetSeq (n : ℕ) (P : Finset (Fin n) → Prop) : Prop :=
  ∃ l : List (Fin n), l.Nodup ∧ (∀ x : Fin n, x ∈ l) ∧
    ∀ i j : ℕ, i < j → j ≤ l.length → P (SegFinset l i j) → i = 0 ∧ j = l.length

def IsAtom {n : ℕ} (P : Finset (Fin n) → Prop) (A : Finset (Fin n)) : Prop :=
  P A ∧ A.Nonempty ∧ ∀ B, P B → B.Nonempty → B ⊆ A → B = A

lemma isDiffuse_of_finset {G : Type} [AddCommGroup G] {n : ℕ} (f : Fin n ↪ G)
    (hf0 : ∀ i, f i ≠ 0) : IsDiffuse n (fun A => A.sum f = 0) where
  empty_mem := Finset.sum_empty
  card_ge_two A hA hne := by
    by_contra hlt
    have h1 : A.card = 1 := by
      have := hne.card_pos
      omega
    rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    simp only [Finset.sum_singleton] at hA
    exact hf0 a hA
  union_mem A B hA hB hdisj := by
    rw [Finset.sum_union hdisj, hA, hB, add_zero]
  sdiff_mem A B hA hB hsub := by
    have h := Finset.sum_sdiff hsub (f := f)
    rw [hA, hB, add_zero] at h
    exact h
  symmDiff_ge_three A B hA hB hAB hBA := by
    have h1 : (A \ B).Nonempty := by
      rcases Finset.not_subset.mp hAB with ⟨a, haA, haB⟩
      exact ⟨a, Finset.mem_sdiff.mpr ⟨haA, haB⟩⟩
    have h2 : (B \ A).Nonempty := by
      rcases Finset.not_subset.mp hBA with ⟨b, hbB, hbA⟩
      exact ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩⟩
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
    have hcard : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
      rw [hsd, Finset.card_union_of_disjoint hdisj]
    by_contra hlt
    have hc1 : (A \ B).card = 1 := by
      have := h1.card_pos
      have := h2.card_pos
      omega
    have hc2 : (B \ A).card = 1 := by
      have := h1.card_pos
      have := h2.card_pos
      omega
    rcases Finset.card_eq_one.mp hc1 with ⟨a, ha⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨b, hb⟩
    have hab : a ≠ b := by
      intro heq
      have hmem1 : a ∈ A \ B := by rw [ha]; simp
      have hmem2 : a ∈ B \ A := by rw [heq, hb]; simp
      exact Finset.disjoint_left.mp hdisj hmem1 hmem2
    have hA_split : A.sum f = (A \ B).sum f + (A ∩ B).sum f := by
      have hsub : A ∩ B ⊆ A := Finset.inter_subset_left
      have hsd : A \ (A ∩ B) = A \ B := by ext x; simp
      have h := Finset.sum_sdiff hsub (f := f)
      rw [hsd] at h
      exact h.symm
    have hB_split : B.sum f = (B \ A).sum f + (B ∩ A).sum f := by
      have hsub : B ∩ A ⊆ B := Finset.inter_subset_left
      have hsd : B \ (B ∩ A) = B \ A := by ext x; simp
      have h := Finset.sum_sdiff hsub (f := f)
      rw [hsd] at h
      exact h.symm
    rw [hA, ha, Finset.sum_singleton] at hA_split
    rw [hB, hb, Finset.sum_singleton, Finset.inter_comm] at hB_split
    have hfeq : f a = f b := by
      have hfa : f a = -((A ∩ B).sum f) := eq_neg_of_add_eq_zero_left hA_split.symm
      have hfb : f b = -((A ∩ B).sum f) := eq_neg_of_add_eq_zero_left hB_split.symm
      rw [hfa, hfb]
    exact hab (f.injective hfeq)

lemma list_take_sum_eq_add_drop {G : Type} [AddCommGroup G] (l : List G) {i j : ℕ}
    (hij : i ≤ j) : (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
  have h1 : (l.take j).take i = l.take i := by
    rw [List.take_take, Nat.min_eq_left hij]
  conv_lhs => rw [← List.take_append_drop i (l.take j)]
  rw [List.sum_append, h1]

lemma list_map_sum_eq_toFinset_sum {α G : Type} [DecidableEq α] [AddCommMonoid G]
    (l : List α) (hl : l.Nodup) (f : α → G) : (l.map f).sum = l.toFinset.sum f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hl.1), ih hl.2]

lemma sequenceable_of_posetSeq {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) (h0 : (0 : G) ∉ S)
    (hseq : ∀ P, IsDiffuse S.card P → PosetSeq S.card P) : Sequenceable S := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin S.card ↪ G := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf0 : ∀ i, f i ≠ 0 := fun i hi => h0 (hi ▸ (e i).2)
  have hdiff : IsDiffuse S.card (fun A => A.sum f = 0) := isDiffuse_of_finset f hf0
  rcases hseq _ hdiff with ⟨l, hnodup, hmem, hseg⟩
  refine ⟨l.map f, hnodup.map f.injective, ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset]
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (e i).2
    · intro hx
      refine List.mem_map.mpr ⟨e.symm ⟨x, hx⟩, hmem _, ?_⟩
      simp [f]
  · intro i j hij hj hsum
    rw [List.length_map] at hj ⊢
    have hsplit := list_take_sum_eq_add_drop (l.map f) (Nat.le_of_lt hij)
    rw [hsum] at hsplit
    have hdrop0 : (((l.map f).take j).drop i).sum = 0 := by
      have := add_left_cancel (hsplit.symm.trans (add_zero _).symm)
      exact this
    have hsub : ((l.take j).drop i).Nodup := (hnodup.take).drop
    have hmap : ((l.map f).take j).drop i = ((l.take j).drop i).map f := by
      rw [← List.map_take, ← List.map_drop]
    rw [hmap] at hdrop0
    have hfin : (SegFinset l i j).sum f = 0 := by
      unfold SegFinset
      rw [← list_map_sum_eq_toFinset_sum _ hsub f]
      exact hdrop0
    exact hseg i j hij hj hfin

lemma disjoint_map_of_disjoint {α β : Type} {f : α ↪ β} {A B : Finset α}
    (h : Disjoint A B) : Disjoint (A.map f) (B.map f) := by
  rw [Finset.disjoint_left]
  intro y hyA hyB
  rcases Finset.mem_map.mp hyA with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hyB with ⟨b, hb, hab⟩
  exact Finset.disjoint_left.mp h ha (f.injective hab ▸ hb)

lemma isDiffuse_comap_equiv {n : ℕ} {P : Finset (Fin n) → Prop} (hP : IsDiffuse n P)
    (σ : Equiv.Perm (Fin n)) : IsDiffuse n (fun A => P (A.map σ.toEmbedding)) where
  empty_mem := by simpa using hP.empty_mem
  card_ge_two A hA hne := by
    have h := hP.card_ge_two (A.map σ.toEmbedding) hA hne.map
    simpa using h
  union_mem A B hA hB hdisj := by
    rw [Finset.map_union]
    exact hP.union_mem _ _ hA hB (disjoint_map_of_disjoint hdisj)
  sdiff_mem A B hA hB hsub := by
    have heq : (B \ A).map σ.toEmbedding = B.map σ.toEmbedding \ A.map σ.toEmbedding := by
      ext y
      simp only [Finset.mem_map, Finset.mem_sdiff, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨hxB, hxA⟩, rfl⟩
        exact ⟨⟨x, hxB, rfl⟩, fun ⟨z, hzA, hzeq⟩ => hxA (σ.injective hzeq ▸ hzA)⟩
      · rintro ⟨⟨x, hxB, rfl⟩, hxA⟩
        exact ⟨x, ⟨hxB, fun h => hxA ⟨x, h, rfl⟩⟩, rfl⟩
    rw [heq]
    exact hP.sdiff_mem _ _ hA hB (Finset.map_subset_map.mpr hsub)
  symmDiff_ge_three A B hA hB hAB hBA := by
    have h1 : ¬ A.map σ.toEmbedding ⊆ B.map σ.toEmbedding := fun h =>
      hAB (Finset.map_subset_map.mp h)
    have h2 : ¬ B.map σ.toEmbedding ⊆ A.map σ.toEmbedding := fun h =>
      hBA (Finset.map_subset_map.mp h)
    have hsd : (symmDiff A B).map σ.toEmbedding =
        symmDiff (A.map σ.toEmbedding) (B.map σ.toEmbedding) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_symmDiff, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx | hx, rfl⟩
        · exact Or.inl ⟨⟨x, hx.1, rfl⟩, fun ⟨z, hz, heq⟩ => hx.2 (σ.injective heq ▸ hz)⟩
        · exact Or.inr ⟨⟨x, hx.1, rfl⟩, fun ⟨z, hz, heq⟩ => hx.2 (σ.injective heq ▸ hz)⟩
      · rintro (⟨⟨x, hx, rfl⟩, hnb⟩ | ⟨⟨x, hx, rfl⟩, hna⟩)
        · exact ⟨x, Or.inl ⟨hx, fun h => hnb ⟨x, h, rfl⟩⟩, rfl⟩
        · exact ⟨x, Or.inr ⟨hx, fun h => hna ⟨x, h, rfl⟩⟩, rfl⟩
    have h := hP.symmDiff_ge_three _ _ hA hB h1 h2
    rw [← hsd, Finset.card_map] at h
    exact h

lemma posetSeq_of_equiv {n : ℕ} {P : Finset (Fin n) → Prop} (σ : Equiv.Perm (Fin n))
    (h : PosetSeq n (fun A => P (A.map σ.toEmbedding))) : PosetSeq n P := by
  rcases h with ⟨l, hnodup, hmem, hseg⟩
  refine ⟨l.map σ, hnodup.map σ.injective, ?_, ?_⟩
  · intro x
    exact List.mem_map.mpr ⟨σ.symm x, hmem _, σ.apply_symm_apply x⟩
  · intro i j hij hj hPseg
    rw [List.length_map] at hj ⊢
    have heq : SegFinset (l.map σ) i j = (SegFinset l i j).map σ.toEmbedding := by
      unfold SegFinset
      rw [← List.map_take, ← List.map_drop]
      ext y
      simp only [List.mem_toFinset, Finset.mem_map, Equiv.coe_toEmbedding, List.mem_map]
    rw [heq] at hPseg
    exact hseg i j hij hj hPseg

/-! ## Section 2: Lemma 4.1 (size-2 atoms), Lemma 4.2 (`P univ`), and base cases `n ≤ 3` -/

def succEmb (k : ℕ) : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective k⟩

lemma exists_atom_subset {n : ℕ} {P : Finset (Fin n) → Prop} {A : Finset (Fin n)}
    (hA : P A) (hne : A.Nonempty) : ∃ B, IsAtom P B ∧ B ⊆ A := by
  induction hk : A.card using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    by_cases hat : ∀ C, P C → C.Nonempty → C ⊆ A → C = A
    · exact ⟨A, ⟨hA, hne, hat⟩, Finset.Subset.refl _⟩
    · push Not at hat
      rcases hat with ⟨C, hPC, hCne, hCA, hCneq⟩
      have hlt : C.card < k := hk ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCA, hCneq⟩)
      rcases ih C.card hlt hPC hCne rfl with ⟨B, hBat, hBC⟩
      exact ⟨B, hBat, hBC.trans hCA⟩

lemma pair_atoms_disjoint {n : ℕ} {P : Finset (Fin n) → Prop} (hP : IsDiffuse n P)
    {A B : Finset (Fin n)} (hA : P A) (hB : P B) (hcA : A.card = 2) (hcB : B.card = 2)
    (hne : A ≠ B) : Disjoint A B := by
  by_contra hnd
  rw [Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨x, hxA, hxB⟩
  have hAB : ¬ A ⊆ B := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
  have hBA : ¬ B ⊆ A := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have h3 := hP.symmDiff_ge_three A B hA hB hAB hBA
  have hsub : symmDiff A B ⊆ (A.erase x) ∪ (B.erase x) := by
    intro y hy
    rcases Finset.mem_symmDiff.mp hy with ⟨hyA, hyB⟩ | ⟨hyB, hyA⟩
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hyB (h ▸ hxB), hyA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hyA (h ▸ hxA), hyB⟩)
  have hle : (symmDiff A B).card ≤ ((A.erase x) ∪ (B.erase x)).card := Finset.card_le_card hsub
  have hu : ((A.erase x) ∪ (B.erase x)).card ≤ (A.erase x).card + (B.erase x).card :=
    Finset.card_union_le _ _
  have he1 : (A.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxA, hcA]
  have he2 : (B.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxB, hcB]
  omega

lemma mem_of_all_atoms_two {n : ℕ} {P : Finset (Fin n) → Prop} (hP : IsDiffuse n P)
    (hat2 : ∀ A, IsAtom P A → A.card = 2) {B : Finset (Fin n)} (hB : P B) :
    ∀ x ∈ B, ∃ y ∈ B, y ≠ x ∧ P {x, y} := by
  induction hk : B.card using Nat.strong_induction_on generalizing B with
  | _ k ih =>
    intro x hx
    rcases exists_atom_subset hB ⟨x, hx⟩ with ⟨A, hAat, hAB⟩
    have hcA : A.card = 2 := hat2 A hAat
    rcases Finset.card_eq_two.mp hcA with ⟨a, b, hab, rfl⟩
    by_cases hxA : x ∈ ({a, b} : Finset (Fin n))
    · rcases Finset.mem_insert.mp hxA with rfl | hxb
      · exact ⟨b, hAB (by simp), hab.symm, hAat.1⟩
      · rw [Finset.mem_singleton] at hxb
        subst hxb
        refine ⟨a, hAB (by simp), hab, ?_⟩
        rw [Finset.pair_comm]
        exact hAat.1
    · have hB' : P (B \ {a, b}) := hP.sdiff_mem _ _ hAat.1 hB hAB
      have hlt : (B \ {a, b}).card < k := by
        rw [← hk]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hAB (by simp))
      have hx' : x ∈ B \ {a, b} := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
      rcases ih _ hlt hB' rfl x hx' with ⟨y, hy', hyx, hPxy⟩
      exact ⟨y, (Finset.mem_sdiff.mp hy').1, hyx, hPxy⟩

lemma posetSeq_of_all_atoms_two {n : ℕ} {P : Finset (Fin n) → Prop} (hP : IsDiffuse n P)
    (hat2 : ∀ A, IsAtom P A → A.card = 2) : PosetSeq n P := by
  classical
  -- Partition Fin n into:
  --   Alist = [x | ∃ y > x, P {x, y}]
  --   Blist = corresponding partners y
  --   Ulist = elements not in any size-2 element of P
  let isPartner (x y : Fin n) : Prop := x ≠ y ∧ P {x, y}
  have partner_uniq : ∀ x y z, isPartner x y → isPartner x z → y = z := by
    intro x y z ⟨hxy, hPxy⟩ ⟨hxz, hPxz⟩
    by_contra hyz
    have hne : ({x, y} : Finset (Fin n)) ≠ {x, z} := by
      intro h
      have : y ∈ ({x, z} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hxy.symm hyz
    have hdisj := pair_atoms_disjoint hP hPxy hPxz (Finset.card_pair hxy) (Finset.card_pair hxz) hne
    exact Finset.disjoint_left.mp hdisj (by simp : x ∈ ({x, y} : Finset (Fin n))) (by simp)
  let pairsSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ P {p.1, p.2})
  let plist : List (Fin n × Fin n) := pairsSet.toList
  have hplist_nodup : plist.Nodup := pairsSet.nodup_toList
  let Alist : List (Fin n) := plist.map Prod.fst
  let Blist : List (Fin n) := plist.map Prod.snd
  let paired : Finset (Fin n) := Alist.toFinset ∪ Blist.toFinset
  let Ulist : List (Fin n) := (Finset.univ \ paired).toList
  let l : List (Fin n) := Alist ++ Ulist ++ Blist
  have hmem_plist : ∀ p, p ∈ plist ↔ p.1 < p.2 ∧ P {p.1, p.2} := by
    intro p
    simp [plist, pairsSet]
  have hA_nodup : Alist.Nodup := by
    rw [List.nodup_map_iff_inj_on hplist_nodup]
    intro p hp q hq heq
    have hp' := (hmem_plist p).mp hp
    have hq' := (hmem_plist q).mp hq
    have hsnd : p.2 = q.2 := partner_uniq p.1 p.2 q.2
      ⟨ne_of_lt hp'.1, hp'.2⟩ ⟨heq ▸ ne_of_lt hq'.1, heq ▸ hq'.2⟩
    exact Prod.ext heq hsnd
  have hB_nodup : Blist.Nodup := by
    rw [List.nodup_map_iff_inj_on hplist_nodup]
    intro p hp q hq heq
    have hp' := (hmem_plist p).mp hp
    have hq' := (hmem_plist q).mp hq
    have hfst : p.1 = q.1 := partner_uniq p.2 p.1 q.1
      ⟨(ne_of_lt hp'.1).symm, by rw [Finset.pair_comm]; exact hp'.2⟩
      ⟨heq ▸ (ne_of_lt hq'.1).symm, by rw [Finset.pair_comm, heq]; exact hq'.2⟩
    exact Prod.ext hfst heq
  have hAB_disj : List.Disjoint Alist Blist := by
    intro x hxA hxB
    rcases List.mem_map.mp hxA with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hxB with ⟨q, hq, hqeq⟩
    have hp' := (hmem_plist p).mp hp
    have hq' := (hmem_plist q).mp hq
    have heq : p.2 = q.1 := partner_uniq p.1 p.2 q.1
      ⟨ne_of_lt hp'.1, hp'.2⟩
      ⟨hqeq ▸ (ne_of_lt hq'.1).symm, by rw [Finset.pair_comm, ← hqeq]; exact hq'.2⟩
    have : p.1 < q.1 := heq ▸ hp'.1
    have : q.1 < p.1 := hqeq ▸ hq'.1
    omega
  have hAU_disj : List.Disjoint Alist Ulist := by
    intro x hxA hxU
    have hxU' : x ∈ Finset.univ \ paired := Finset.mem_toList.mp hxU
    exact (Finset.mem_sdiff.mp hxU').2 (Finset.mem_union_left _ (List.mem_toFinset.mpr hxA))
  have hUB_disj : List.Disjoint Ulist Blist := by
    intro x hxU hxB
    have hxU' : x ∈ Finset.univ \ paired := Finset.mem_toList.mp hxU
    exact (Finset.mem_sdiff.mp hxU').2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hxB))
  have hl_nodup : l.Nodup := by
    refine List.Nodup.append (List.Nodup.append hA_nodup (Finset.nodup_toList _) hAU_disj) hB_nodup ?_
    intro x hxAU hxB
    rcases List.mem_append.mp hxAU with hxA | hxU
    · exact hAB_disj hxA hxB
    · exact hUB_disj hxU hxB
  have hl_mem : ∀ x : Fin n, x ∈ l := by
    intro x
    by_cases hx : x ∈ paired
    · rcases Finset.mem_union.mp hx with hxA | hxB
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_toFinset.mp hxA))
      · exact List.mem_append_right _ (List.mem_toFinset.mp hxB)
    · have : x ∈ Ulist := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
      exact List.mem_append_left _ (List.mem_append_right _ this)
  refine ⟨l, hl_nodup, hl_mem, ?_⟩
  intro i j hij hj hPseg
  -- Helper: element at index k in l lies in SegFinset l i j iff i ≤ k < j
  have mem_seg_of_idx : ∀ (k : ℕ) (hk : k < l.length),
      l[k] ∈ SegFinset l i j ↔ i ≤ k ∧ k < j := by
    intro k hk
    unfold SegFinset
    rw [List.mem_toFinset]
    constructor
    · intro hmem
      rcases List.getElem_of_mem hmem with ⟨m, hm, hget⟩
      have hm1 : i + m < (l.take j).length := by
        rw [List.length_drop] at hm
        omega
      have hm2 : i + m < j := by
        have := List.length_take_le j l
        omega
      have hm3 : i + m < l.length := Nat.lt_of_lt_of_le hm2 hj
      have hge : l[i + m] = l[k] := by
        rw [← hget, List.getElem_drop, List.getElem_take]
      have heq : i + m = k := (List.Nodup.getElem_inj_iff hl_nodup).mp hge
      omega
    · rintro ⟨hik, hkj⟩
      have h1 : k - i < ((l.take j).drop i).length := by
        rw [List.length_drop, List.length_take, Nat.min_eq_left hj]
        omega
      have h2 : ((l.take j).drop i)[k - i] = l[k] := by
        rw [List.getElem_drop, List.getElem_take]
        congr 1
        omega
      rw [← h2]
      exact List.getElem_mem h1
  set t := plist.length
  set u := Ulist.length
  have hAlen : Alist.length = t := List.length_map _
  have hBlen : Blist.length = t := List.length_map _
  have hllen : l.length = t + u + t := by simp [l, hAlen, hBlen, u]; omega
  have get_A : ∀ (k : ℕ) (hk : k < t), l[k]'(by omega) = (plist[k]'hk).1 := by
    intro k hk
    have hkA : k < Alist.length := by omega
    have hkAU : k < (Alist ++ Ulist).length := by simp [hAlen]; omega
    simp only [l, List.getElem_append_left hkAU, List.getElem_append_left hkA, Alist, List.getElem_map]
  have get_B : ∀ (k : ℕ) (hk : k < t), l[t + u + k]'(by omega) = (plist[k]'hk).2 := by
    intro k hk
    have hge : (Alist ++ Ulist).length ≤ t + u + k := by simp [hAlen, u]
    have hidx : t + u + k - (Alist ++ Ulist).length = k := by simp [hAlen, u]
    simp only [l, List.getElem_append_right hge, hidx, Blist, List.getElem_map]
  have hpair_mem : ∀ (k : ℕ) (hk : k < t),
      (plist[k]'hk).1 ∈ SegFinset l i j ↔ (plist[k]'hk).2 ∈ SegFinset l i j := by
    intro k hk
    have hp := (hmem_plist (plist[k]'hk)).mp (List.getElem_mem hk)
    constructor
    · intro h1
      rcases mem_of_all_atoms_two hP hat2 hPseg _ h1 with ⟨y, hy, hyne, hPy⟩
      have : y = (plist[k]'hk).2 := partner_uniq _ y _ ⟨hyne.symm, hPy⟩
        ⟨ne_of_lt hp.1, hp.2⟩
      exact this ▸ hy
    · intro h2
      rcases mem_of_all_atoms_two hP hat2 hPseg _ h2 with ⟨y, hy, hyne, hPy⟩
      have : y = (plist[k]'hk).1 := partner_uniq _ y _ ⟨hyne.symm, hPy⟩
        ⟨(ne_of_lt hp.1).symm, by rw [Finset.pair_comm]; exact hp.2⟩
      exact this ▸ hy
  -- SegFinset l i j is nonempty because i < j ≤ l.length
  have hseg_ne : (SegFinset l i j).Nonempty := by
    refine ⟨l[i]'(Nat.lt_of_lt_of_le hij hj), (mem_seg_of_idx i _).mpr ⟨le_refl i, hij⟩⟩
  rcases hseg_ne with ⟨x0, hx0⟩
  rcases mem_of_all_atoms_two hP hat2 hPseg x0 hx0 with ⟨y0, hy0, hy0ne, hP0⟩
  -- Find the pair {x0, y0} in plist
  have hex_k : ∃ (k : ℕ) (hk : k < t), (plist[k]'hk).1 ∈ SegFinset l i j := by
    rcases lt_or_gt_of_ne hy0ne with hlt | hgt
    · have hp : (y0, x0) ∈ plist := (hmem_plist _).mpr ⟨hlt, by rw [Finset.pair_comm]; exact hP0⟩
      rcases List.getElem_of_mem hp with ⟨k, hk, hget⟩
      exact ⟨k, hk, by rw [hget]; exact hy0⟩
    · have hp : (x0, y0) ∈ plist := (hmem_plist _).mpr ⟨hgt, hP0⟩
      rcases List.getElem_of_mem hp with ⟨k, hk, hget⟩
      exact ⟨k, hk, by rw [hget]; exact hx0⟩
  rcases hex_k with ⟨k0, hk0, hmemA0⟩
  have hmemB0 : (plist[k0]'hk0).2 ∈ SegFinset l i j := (hpair_mem k0 hk0).mp hmemA0
  have hik0 : i ≤ k0 ∧ k0 < j := by
    have := (mem_seg_of_idx k0 (by omega)).mp (by rw [get_A k0 hk0]; exact hmemA0)
    exact this
  have hkj0 : i ≤ t + u + k0 ∧ t + u + k0 < j := by
    have := (mem_seg_of_idx (t + u + k0) (by omega)).mp (by rw [get_B k0 hk0]; exact hmemB0)
    exact this
  -- Show u = 0!
  have hu0 : u = 0 := by
    by_contra hu_pos
    have hu_gt : 0 < u := Nat.pos_of_ne_zero hu_pos
    have hidx_lt : t < l.length := by omega
    have hlt_in : l[t]'hidx_lt ∈ SegFinset l i j :=
      (mem_seg_of_idx t hidx_lt).mpr ⟨by omega, by omega⟩
    have hlt_U : l[t]'hidx_lt ∈ Ulist := by
      have h1 : t < (Alist ++ Ulist).length := by simp [hAlen]; omega
      have h2 : Alist.length ≤ t := by simp [hAlen]
      have heq : l[t]'hidx_lt = Ulist[0]'hu_gt := by
        simp only [l, List.getElem_append_left h1, List.getElem_append_right h2, hAlen, Nat.sub_self]
      rw [heq]
      exact List.getElem_mem hu_gt
    rcases mem_of_all_atoms_two hP hat2 hPseg _ hlt_in with ⟨y, _, hyne, hPy⟩
    have hpaired : l[t]'hidx_lt ∈ paired := by
      rcases lt_or_gt_of_ne hyne with hlt | hgt
      · have hp : (y, l[t]'hidx_lt) ∈ plist :=
          (hmem_plist _).mpr ⟨hlt, by rw [Finset.pair_comm]; exact hPy⟩
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hp, rfl⟩))
      · have hp : (l[t]'hidx_lt, y) ∈ plist := (hmem_plist _).mpr ⟨hgt, hPy⟩
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hp, rfl⟩))
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hlt_U)).2 hpaired
  -- Show i = 0!
  have hi0 : i = 0 := by
    by_cases hk0z : k0 = 0
    · omega
    · have h0lt : 0 < t := by omega
      have hB0_in : (plist[0]'h0lt).2 ∈ SegFinset l i j := by
        rw [← get_B 0 h0lt]
        exact (mem_seg_of_idx (t + u + 0) (by omega)).mpr ⟨by omega, by omega⟩
      have hA0_in : (plist[0]'h0lt).1 ∈ SegFinset l i j := (hpair_mem 0 h0lt).mpr hB0_in
      have := (mem_seg_of_idx 0 (by omega)).mp (by rw [get_A 0 h0lt]; exact hA0_in)
      omega
  -- Show j = l.length!
  have hjlen : j = l.length := by
    have htpos : 0 < t := by omega
    have hlast_lt : t - 1 < t := by omega
    by_cases hkl : k0 = t - 1
    · omega
    · have hAl_in : (plist[t - 1]'hlast_lt).1 ∈ SegFinset l i j := by
        rw [← get_A (t - 1) hlast_lt]
        exact (mem_seg_of_idx (t - 1) (by omega)).mpr ⟨by omega, by omega⟩
      have hBl_in : (plist[t - 1]'hlast_lt).2 ∈ SegFinset l i j := (hpair_mem (t - 1) hlast_lt).mp hAl_in
      have := (mem_seg_of_idx (t + u + (t - 1)) (by omega)).mp (by rw [get_B (t - 1) hlast_lt]; exact hBl_in)
      omega
  exact ⟨hi0, hjlen⟩

lemma posetSeq_of_univ_mem {m : ℕ} {P : Finset (Fin (m + 1)) → Prop} (hP : IsDiffuse (m + 1) P)
    (huniv : P Finset.univ)
    (ih : ∀ Q, IsDiffuse m Q → PosetSeq m Q) : PosetSeq (m + 1) P := by
  let Q : Finset (Fin m) → Prop := fun A => P (A.map (succEmb m))
  have hQ : IsDiffuse m Q := {
    empty_mem := by simpa [Q] using hP.empty_mem
    card_ge_two := fun A hA hne => by
      have h := hP.card_ge_two (A.map (succEmb m)) hA hne.map
      simpa using h
    union_mem := fun A B hA hB hdisj => by
      change P ((A ∪ B).map (succEmb m))
      rw [Finset.map_union]
      exact hP.union_mem _ _ hA hB (disjoint_map_of_disjoint hdisj)
    sdiff_mem := fun A B hA hB hsub => by
      change P ((B \ A).map (succEmb m))
      have heq : (B \ A).map (succEmb m) = B.map (succEmb m) \ A.map (succEmb m) := by
        ext y
        simp only [Finset.mem_map, Finset.mem_sdiff, succEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, ⟨hxB, hxA⟩, rfl⟩
          exact ⟨⟨x, hxB, rfl⟩, fun ⟨z, hzA, hzeq⟩ => hxA (Fin.succ_injective _ hzeq ▸ hzA)⟩
        · rintro ⟨⟨x, hxB, rfl⟩, hxA⟩
          exact ⟨x, ⟨hxB, fun h => hxA ⟨x, h, rfl⟩⟩, rfl⟩
      rw [heq]
      exact hP.sdiff_mem _ _ hA hB (Finset.map_subset_map.mpr hsub)
    symmDiff_ge_three := fun A B hA hB hAB hBA => by
      have h1 : ¬ A.map (succEmb m) ⊆ B.map (succEmb m) := fun h => hAB (Finset.map_subset_map.mp h)
      have h2 : ¬ B.map (succEmb m) ⊆ A.map (succEmb m) := fun h => hBA (Finset.map_subset_map.mp h)
      have hsd : (symmDiff A B).map (succEmb m) =
          symmDiff (A.map (succEmb m)) (B.map (succEmb m)) := by
        ext y
        simp only [Finset.mem_map, Finset.mem_symmDiff, succEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, hx | hx, rfl⟩
          · exact Or.inl ⟨⟨x, hx.1, rfl⟩, fun ⟨z, hz, heq⟩ => hx.2 (Fin.succ_injective _ heq ▸ hz)⟩
          · exact Or.inr ⟨⟨x, hx.1, rfl⟩, fun ⟨z, hz, heq⟩ => hx.2 (Fin.succ_injective _ heq ▸ hz)⟩
        · rintro (⟨⟨x, hx, rfl⟩, hnb⟩ | ⟨⟨x, hx, rfl⟩, hna⟩)
          · exact ⟨x, Or.inl ⟨hx, fun h => hnb ⟨x, h, rfl⟩⟩, rfl⟩
          · exact ⟨x, Or.inr ⟨hx, fun h => hna ⟨x, h, rfl⟩⟩, rfl⟩
      have h := hP.symmDiff_ge_three _ _ hA hB h1 h2
      rw [← hsd, Finset.card_map] at h
      exact h
  }
  rcases ih Q hQ with ⟨l', hl'nodup, hl'mem, hl'seg⟩
  have hl'len : l'.length = m := by
    have h1 : l'.toFinset = Finset.univ := by
      ext x; simp [hl'mem x]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hl'nodup, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  let l : List (Fin (m + 1)) := 0 :: l'.map Fin.succ
  have h0not : (0 : Fin (m + 1)) ∉ l'.map Fin.succ := by
    intro h
    rcases List.mem_map.mp h with ⟨x, _, hx⟩
    exact Fin.succ_ne_zero x hx
  have hl_nodup : l.Nodup := List.nodup_cons.mpr ⟨h0not, hl'nodup.map (Fin.succ_injective _)⟩
  have hl_mem : ∀ x : Fin (m + 1), x ∈ l := by
    intro x
    refine Fin.cases ?_ ?_ x
    · exact List.mem_cons_self
    · intro y
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hl'mem y, rfl⟩)
  refine ⟨l, hl_nodup, hl_mem, ?_⟩
  intro i j hij hj hPseg
  have hllen : l.length = m + 1 := by simp [l, hl'len]
  rcases i with _ | i'
  · by_cases hjtop : j = m + 1
    · exact ⟨rfl, hjtop.trans hllen.symm⟩
    · rcases j with _ | j'
      · omega
      · have hcomp : Finset.univ \ SegFinset l 0 (j' + 1) =
            (SegFinset l' j' m).map (succEmb m) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, succEmb,
            Function.Embedding.coeFn_mk, SegFinset, List.drop_zero, List.mem_toFinset]
          refine Fin.cases ?_ ?_ x
          · simp [l, Fin.succ_ne_zero]
          · intro y
            simp only [l, List.take_succ_cons, List.mem_cons, Fin.succ_ne_zero, false_or,
              List.mem_map, Fin.succ_inj, exists_eq_right, ← List.map_take]
            have htk : l'.take m = l' := List.take_of_length_le (by omega)
            rw [htk]
            constructor
            · intro hy
              have hyall : y ∈ l'.take j' ++ l'.drop j' := by
                rw [List.take_append_drop]; exact hl'mem y
              rcases List.mem_append.mp hyall with h1 | h2
              · exact absurd h1 hy
              · exact h2
            · intro hy htk'
              have hdisj := (List.nodup_append.mp (by rw [List.take_append_drop j' l']; exact hl'nodup)).2.2
              exact hdisj y htk' y hy rfl
        have hPcomp : P (Finset.univ \ SegFinset l 0 (j' + 1)) :=
          hP.sdiff_mem _ _ hPseg huniv (Finset.subset_univ _)
        rw [hcomp] at hPcomp
        have hQseg : Q (SegFinset l' j' m) := hPcomp
        have hj'lt : j' < m := by omega
        have ⟨hj'0, _⟩ := hl'seg j' m hj'lt (by omega) hQseg
        subst hj'0
        have hsing : SegFinset l 0 1 = {0} := by
          ext x; simp [SegFinset, l]
        rw [hsing] at hPseg
        have h2 := hP.card_ge_two {0} hPseg (Finset.singleton_nonempty _)
        simp at h2
  · rcases j with _ | j'
    · omega
    · have hseg_eq : SegFinset l (i' + 1) (j' + 1) = (SegFinset l' i' j').map (succEmb m) := by
        unfold SegFinset
        simp only [l, List.take_succ_cons, List.drop_succ_cons]
        rw [← List.map_take, ← List.map_drop]
        ext y
        simp only [List.mem_toFinset, Finset.mem_map, succEmb, Function.Embedding.coeFn_mk,
          List.mem_map]
      rw [hseg_eq] at hPseg
      have ⟨hi'0, hj'm⟩ := hl'seg i' j' (by omega) (by omega) hPseg
      subst hi'0
      rw [hl'len] at hj'm
      rw [hj'm] at hPseg
      have hcomp : Finset.univ \ (SegFinset l' 0 m).map (succEmb m) = {0} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, succEmb,
          Function.Embedding.coeFn_mk, Finset.mem_singleton, SegFinset, List.drop_zero,
          List.mem_toFinset]
        have htk : l'.take m = l' := List.take_of_length_le (by omega)
        rw [htk]
        refine Fin.cases ?_ ?_ x
        · simp [Fin.succ_ne_zero]
        · intro y
          simp [hl'mem y, Fin.succ_ne_zero]
      have hP0 : P {0} := by
        rw [← hcomp]
        exact hP.sdiff_mem _ _ hPseg huniv (Finset.subset_univ _)
      have h2 := hP.card_ge_two {0} hP0 (Finset.singleton_nonempty _)
      simp at h2

lemma posetSeq_le_two {n : ℕ} (hn : n ≤ 2) (P : Finset (Fin n) → Prop) (hP : IsDiffuse n P) :
    PosetSeq n P := by
  refine ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange, ?_⟩
  intro i j hij hj hPseg
  rw [List.length_finRange] at hj ⊢
  have hsub : ((List.finRange n).take j).drop i |>.Nodup :=
    ((List.nodup_finRange n).take).drop
  have hcard : (SegFinset (List.finRange n) i j).card = j - i := by
    unfold SegFinset
    rw [List.toFinset_card_of_nodup hsub, List.length_drop, List.length_take,
      List.length_finRange, Nat.min_eq_left hj]
  have hne : (SegFinset (List.finRange n) i j).Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  have h2 := hP.card_ge_two _ hPseg hne
  omega

lemma posetSeq_three (P : Finset (Fin 3) → Prop) (hP : IsDiffuse 3 P) : PosetSeq 3 P := by
  by_cases hu : P Finset.univ
  · exact posetSeq_of_univ_mem hP hu (posetSeq_le_two (by omega))
  · refine posetSeq_of_all_atoms_two hP ?_
    intro A ⟨hPA, hAne, _⟩
    have hge := hP.card_ge_two A hPA hAne
    have hlt : A.card < 3 := by
      by_contra h
      have heq : A = Finset.univ := Finset.eq_univ_of_card A (by
        have := Finset.card_le_univ A
        rw [Fintype.card_fin] at this ⊢
        omega)
      exact hu (heq ▸ hPA)
    omega

/-! ## Section 3: Pure-arithmetic certificate checker and soundness -/

def bitAt (m i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 i)) 2) 1

def bitAt2 (lo hi b : ℕ) : Bool :=
  match Nat.ble 256 b with
  | false => bitAt lo b
  | true => bitAt hi (Nat.sub b 256)

def getNib (x i : ℕ) : ℕ := Nat.mod (Nat.div x (Nat.pow 16 i)) 16

def toFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => bitAt m i.1 = true)

def maskOf (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  S.sum (fun i => 2 ^ i.1)

def colSig : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, col, m =>
      match Nat.beq (Nat.mod m 2) 1 with
      | true => Nat.add (Nat.pow 16 (Nat.mod col 16)) (colSig k (Nat.div col 16) (Nat.div m 2))
      | false => colSig k (Nat.div col 16) (Nat.div m 2)

def disjN (n a b : ℕ) : Bool := Nat.beq (Nat.mod (Nat.land a b) (Nat.pow 2 n)) 0
def subN (n a b : ℕ) : Bool := Nat.beq (Nat.mod (Nat.land a b) (Nat.pow 2 n)) (Nat.mod a (Nat.pow 2 n))

def plainPop : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => Nat.add (Nat.mod m 2) (plainPop k (Nat.div m 2))

def tab : Nat := 19255054270729893008491005534149248252256602926781282732690012290033276866808550227997693622604181043369877307314662111123331664736047184874077759948250443227256975055791411108947596559321109802036954624006373818143946017559684403162578529602068048730946422771823999999239149825717005481632390412975320206440279958629013623038381969796702446623878923952740084796477918444418310443408990755144638227854376788458924235859745937832180260096754594561627738988715237553750525742696058226208231293151672720457407743312923599856247524705366024968272077418776390695019160354360691986468851967610039890687248939048398439391504

def popN (k a : Nat) : Nat := if Nat.ble k 9 then getNib tab (Nat.mod a (Nat.pow 2 k)) else plainPop k a

def symDiffPopN (n a b : ℕ) : ℕ := popN n (Nat.xor a b)

def conflicts (n a b : ℕ) : Bool :=
  let d := symDiffPopN n a b
  match Nat.beq d 1 with
  | true => true
  | false =>
      match Nat.beq d 2 with
      | true =>
          match subN n a b with
          | true => false
          | false =>
              match subN n b a with
              | true => false
              | false => true
      | false => false

def isDerived1Inner (n a x : ℕ) : List ℕ → Bool
  | [] => false
  | b :: bs =>
      match (disjN n a b && Nat.beq (Nat.add a b) x) || (subN n a b && Nat.beq (Nat.sub b a) x) with
      | true => true
      | false => isDerived1Inner n a x bs

def isDerived1Outer (n x : ℕ) (all : List ℕ) : List ℕ → Bool
  | [] => false
  | a :: as =>
      match isDerived1Inner n a x all with
      | true => true
      | false => isDerived1Outer n x all as

def runDer (n lim : ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], inc => some inc
  | x :: xs, inc =>
      match Nat.ble (Nat.add x 1) lim with
      | true =>
          match isDerived1Outer n x inc inc with
          | true => runDer n lim xs (x :: inc)
          | false => none
      | false => none

def findFirstCol (col cv : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | u, rem + 1 =>
      match Nat.beq (getNib col u) cv with
      | true => some u
      | false => findFirstCol col cv (Nat.add u 1) rem

def allBitEq (u v : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms =>
      match bitAt m u, bitAt m v with
      | true, true => allBitEq u v ms
      | false, false => allBitEq u v ms
      | _, _ => false

def allNibEq (u v : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | p :: ps =>
      match Nat.beq (getNib p.1 u) (getNib p.1 v) with
      | true => allNibEq u v ps
      | false => false

def validColGo (col : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) : ℕ → Bool
  | 0 => true
  | v + 1 =>
      match findFirstCol col (getNib col v) 0 v with
      | none => validColGo col inc excOrb v
      | some u =>
          match allBitEq u v inc with
          | true =>
              match allNibEq u v excOrb with
              | true => validColGo col inc excOrb v
              | false => false
          | false => false

def elemNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys =>
      match Nat.beq y x with
      | true => true
      | false => elemNat x ys

def anyConf (n b : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as =>
      match conflicts n a b with
      | true => true
      | false => anyConf n b as

def anyOrb (n b : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => false
  | p :: ps =>
      match elemNat (colSig n p.1 b) p.2 with
      | true => true
      | false => anyOrb n b ps

def isExc0 (n full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) (lo hi b : ℕ) : Bool :=
  match bitAt2 lo hi b with
  | true => true
  | false =>
      match Nat.beq b full with
      | true => true
      | false =>
          match Nat.beq (popN n b) 1 with
          | true => true
          | false =>
              match anyConf n b inc with
              | true => true
              | false => anyOrb n b excOrb

def checkBigSplitsGo (lo hi b pb : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, s, ps =>
      match Nat.ble 2 ps with
      | false => true
      | true =>
          match Nat.ble 2 (Nat.sub pb ps) with
          | false => true
          | true =>
              match Nat.ble (Nat.add s 1) (Nat.sub b s) with
              | false => true
              | true =>
                  match bitAt2 lo hi s with
                  | true => true
                  | false => bitAt2 lo hi (Nat.sub b s)
  | k + 1, rem, p, s, ps =>
      match Nat.beq (Nat.mod rem 2) 1 with
      | true =>
          match checkBigSplitsGo lo hi b pb k (Nat.div rem 2) (Nat.mul p 2) s ps with
          | false => false
          | true => checkBigSplitsGo lo hi b pb k (Nat.div rem 2) (Nat.mul p 2) (Nat.add s p) (Nat.add ps 1)
      | false =>
          checkBigSplitsGo lo hi b pb k (Nat.div rem 2) (Nat.mul p 2) s ps

def anyInc1 (n full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) (lo hi b : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as =>
      match (disjN n a b && isExc0 n full inc excOrb lo hi (Nat.add a b)) with
      | true => true
      | false =>
          match (subN n b a && !Nat.beq b a && isExc0 n full inc excOrb lo hi (Nat.sub a b)) with
          | true => true
          | false =>
              match (subN n a b && !Nat.beq a b && isExc0 n full inc excOrb lo hi (Nat.sub b a)) with
              | true => true
              | false => anyInc1 n full inc excOrb lo hi b as

def isExc1 (n r full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) (lo hi b : ℕ) : Bool :=
  match isExc0 n full inc excOrb lo hi b with
  | true => true
  | false =>
      match anyInc1 n full inc excOrb lo hi b inc with
      | true => true
      | false =>
          let pb := popN n b
          match Nat.ble (Nat.add r 1) pb with
          | false => false
          | true => checkBigSplitsGo lo hi b pb n b 1 0 0

def runAuxCheck (n r lim full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ))
    (lo hi code : ℕ) : Option ℕ :=
  match Nat.ble 1024 code with
  | true =>
      let b := Nat.sub code 1024
      match Nat.ble (Nat.add b 1) lim with
      | false => none
      | true =>
          let pb := popN n b
          match Nat.ble (Nat.add r 1) pb with
          | false => none
          | true =>
              match checkBigSplitsGo lo hi b pb n b 1 0 0 with
              | false => none
              | true => some b
  | false =>
      match Nat.ble 512 code with
      | true =>
          let b := Nat.sub code 512
          match Nat.ble (Nat.add b 1) lim with
          | false => none
          | true =>
              match anyInc1 n full inc excOrb lo hi b inc with
              | false => none
              | true => some b
      | false =>
          match Nat.ble (Nat.add code 1) lim with
          | false => none
          | true =>
              match isExc0 n full inc excOrb lo hi code with
              | false => none
              | true => some code

def runAux (n r lim full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) :
    List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], lo, hi => some (lo, hi)
  | code :: bs, lo, hi =>
      match runAuxCheck n r lim full inc excOrb lo hi code with
      | none => none
      | some b =>
          match Nat.ble 256 b with
          | false =>
              match bitAt lo b with
              | true => runAux n r lim full inc excOrb bs lo hi
              | false => runAux n r lim full inc excOrb bs (Nat.add lo (Nat.pow 2 b)) hi
          | true =>
              let b' := Nat.sub b 256
              match bitAt hi b' with
              | true => runAux n r lim full inc excOrb bs lo hi
              | false => runAux n r lim full inc excOrb bs lo (Nat.add hi (Nat.pow 2 b'))

def checkPermRange (n perm : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      match Nat.ble (Nat.add (getNib perm k) 1) n with
      | true => checkPermRange n perm k
      | false => false

def permHas (perm v : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
      match Nat.beq (getNib perm k) v with
      | true => true
      | false => permHas perm v k

def checkPermSurj (n perm : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      match permHas perm k n with
      | true => checkPermSurj n perm k
      | false => false

def checkSegsInner (n r full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) (lo hi : ℕ)
    (perm : ℕ) (j mask len : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
      let mask' := Nat.add mask (Nat.pow 2 (getNib perm j))
      let len' := Nat.add len 1
      match Nat.ble 2 len' && Nat.ble (Nat.add len' 1) n with
      | false => checkSegsInner n r full inc excOrb lo hi perm (Nat.add j 1) mask' len' rem
      | true =>
          match isExc1 n r full inc excOrb lo hi mask' with
          | false => false
          | true => checkSegsInner n r full inc excOrb lo hi perm (Nat.add j 1) mask' len' rem

def checkSegsOuter (n r full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) (lo hi : ℕ)
    (perm : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
      let i := Nat.sub n (Nat.add rem 1)
      match checkSegsInner n r full inc excOrb lo hi perm i 0 0 (Nat.add rem 1) with
      | false => false
      | true => checkSegsOuter n r full inc excOrb lo hi perm rem

inductive Cert where
  | C (aux : List ℕ) (x : ℕ) : Cert
  | S (aux : List ℕ) (perm : ℕ) : Cert
  | B (col s sig : ℕ) (der : List ℕ) (yes no : Cert) : Cert

def checkCert (n r lim full : ℕ) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) : Cert → Bool
  | .C aux x =>
      match elemNat x inc with
      | false => false
      | true =>
          match runAux n r lim full inc excOrb aux 0 0 with
          | none => false
          | some p => isExc1 n r full inc excOrb p.1 p.2 x
  | .S aux perm =>
      match checkPermRange n perm n with
      | false => false
      | true =>
          match checkPermSurj n perm n with
          | false => false
          | true =>
              match runAux n r lim full inc excOrb aux 0 0 with
              | none => false
              | some p => checkSegsOuter n r full inc excOrb p.1 p.2 perm n
  | .B col s sig der yes no =>
      match Nat.ble (Nat.add s 1) lim with
      | false => false
      | true =>
          match Nat.beq (colSig n col s) sig with
          | false => false
          | true =>
              match validColGo col inc excOrb n with
              | false => false
              | true =>
                  match runDer n lim der (s :: inc) with
                  | none => false
                  | some inc' =>
                      match checkCert n r lim full inc' excOrb yes with
                      | false => false
                      | true =>
                          match excOrb with
                          | (c, sigs) :: rest =>
                              match Nat.beq c col with
                              | true => checkCert n r lim full inc ((c, sig :: sigs) :: rest) no
                              | false => checkCert n r lim full inc ((col, [sig]) :: (c, sigs) :: rest) no
                          | [] => checkCert n r lim full inc [(col, [sig])] no

/-! ### Bitmask and arithmetic soundness lemmas -/

lemma nat_add_def (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_def (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_def (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_def (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_def (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_pow_def (a b : ℕ) : Nat.pow a b = a ^ b := rfl
lemma nat_beq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  simp [Nat.beq_eq]

lemma nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro hf heq; subst heq; exact absurd (nat_beq_true.mpr rfl) (by rw [hf]; exact Bool.false_ne_true)
  · intro hne; cases h : Nat.beq a b
    · rfl
    · exact absurd (nat_beq_true.mp h) hne

lemma bitAt_def (m i : ℕ) : bitAt m i = Nat.beq ((m / 2 ^ i) % 2) 1 := rfl
lemma getNib_def (x i : ℕ) : getNib x i = (x / 16 ^ i) % 16 := rfl

lemma bitAt_zero (m : ℕ) : bitAt m 0 = Nat.beq (m % 2) 1 := by
  simp [bitAt_def]

lemma bitAt_succ (m i : ℕ) : bitAt m (i + 1) = bitAt (m / 2) i := by
  simp only [bitAt, nat_pow_def, nat_div_def, nat_mod_def, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2,
    Nat.div_div_eq_div_mul]

lemma getNib_zero (x : ℕ) : getNib x 0 = x % 16 := by
  simp [getNib_def]

lemma getNib_succ (x i : ℕ) : getNib x (i + 1) = getNib (x / 16) i := by
  simp only [getNib, nat_pow_def, nat_div_def, nat_mod_def, Nat.pow_succ, Nat.mul_comm (16 ^ i) 16,
    Nat.div_div_eq_div_mul]

lemma mem_toFinset_iff {n m : ℕ} {i : Fin n} : i ∈ toFinset n m ↔ bitAt m i.1 = true := by
  simp [toFinset]

lemma bitAt_zero_nat (i : ℕ) : bitAt 0 i = false := by
  simp [bitAt_def, nat_beq_false]

lemma bitAt_add_pow_two {m b x : ℕ} (hb : bitAt m b = false)
    (hx : bitAt (Nat.add m (Nat.pow 2 b)) x = true) :
    x = b ∨ bitAt m x = true := by
  simp only [bitAt_def, nat_add_def, nat_pow_def, nat_beq_true, nat_beq_false] at hb hx ⊢
  rcases lt_trichotomy x b with hlt | rfl | hgt
  · right
    have hpow : 2 ^ b = 2 ^ x * 2 ^ (b - x) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    have heven : 2 ∣ 2 ^ (b - x) := by
      obtain ⟨t, ht⟩ : ∃ t, b - x = t + 1 := ⟨b - x - 1, by omega⟩
      rw [ht, Nat.pow_succ]
      exact dvd_mul_left 2 _
    have hdiv : (m + 2 ^ b) / 2 ^ x = m / 2 ^ x + 2 ^ (b - x) := by
      rw [hpow, Nat.mul_comm (2 ^ x), Nat.add_mul_div_right _ _ (by positivity)]
    rw [hdiv] at hx
    rcases heven with ⟨q, hq⟩
    rw [hq] at hx
    omega
  · exact Or.inl rfl
  · right
    have hbe : (m / 2 ^ b) % 2 = 0 := by omega
    set q := (m / 2 ^ b) / 2
    set r := m % 2 ^ b
    have hr : r < 2 ^ b := Nat.mod_lt m (by positivity)
    have hm : m = q * 2 ^ (b + 1) + r := by
      have h1 := Nat.div_add_mod m (2 ^ b)
      have h2 : m / 2 ^ b = 2 * q := by omega
      rw [h2] at h1
      calc m = 2 ^ b * (2 * q) + r := h1.symm
        _ = q * 2 ^ (b + 1) + r := by rw [Nat.pow_succ]; ring
    have hpow : 2 ^ x = 2 ^ (b + 1) * 2 ^ (x - (b + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv1 : m / 2 ^ (b + 1) = q := by
      rw [hm, Nat.mul_comm q, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega),
        Nat.add_zero]
    have hdiv2 : (m + 2 ^ b) / 2 ^ (b + 1) = q := by
      have hsum : m + 2 ^ b = q * 2 ^ (b + 1) + (r + 2 ^ b) := by omega
      rw [hsum, Nat.mul_comm q, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega), Nat.add_zero]
    have heq : (m + 2 ^ b) / 2 ^ x = m / 2 ^ x := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1, hdiv2]
    rwa [heq] at hx

lemma elemNat_iff {x : ℕ} : ∀ {l : List ℕ}, elemNat x l = true ↔ x ∈ l
  | [] => by simp [elemNat]
  | y :: ys => by
    unfold elemNat
    cases hy : Nat.beq y x
    · dsimp only; rw [nat_beq_false] at hy; simp [elemNat_iff, Ne.symm hy]
    · dsimp only; rw [nat_beq_true] at hy; subst hy; simp

lemma allBitEq_iff {u v : ℕ} : ∀ {l : List ℕ},
    allBitEq u v l = true ↔ ∀ m ∈ l, bitAt m u = bitAt m v
  | [] => by simp [allBitEq]
  | m :: ms => by
    unfold allBitEq
    cases h1 : bitAt m u <;> cases h2 : bitAt m v <;> simp [h1, h2, allBitEq_iff]

lemma allNibEq_iff {u v : ℕ} : ∀ {l : List (ℕ × List ℕ)},
    allNibEq u v l = true ↔ ∀ p ∈ l, getNib p.1 u = getNib p.1 v
  | [] => by simp [allNibEq]
  | p :: ps => by
    unfold allNibEq
    cases h : Nat.beq (getNib p.1 u) (getNib p.1 v)
    · dsimp only; simp only [nat_beq_false] at h; simp [h]
    · dsimp only; simp only [nat_beq_true] at h; simp [h, allNibEq_iff]

lemma anyConf_iff {n b : ℕ} : ∀ {l : List ℕ},
    anyConf n b l = true ↔ ∃ a ∈ l, conflicts n a b = true
  | [] => by simp [anyConf]
  | a :: as => by
    unfold anyConf
    cases h : conflicts n a b <;> simp [h, anyConf_iff]

lemma anyOrb_iff {n b : ℕ} : ∀ {l : List (ℕ × List ℕ)},
    anyOrb n b l = true ↔ ∃ p ∈ l, colSig n p.1 b ∈ p.2
  | [] => by simp [anyOrb]
  | p :: ps => by
    unfold anyOrb
    cases h : elemNat (colSig n p.1 b) p.2
    · have hnot : colSig n p.1 b ∉ p.2 := fun hm => by
        rw [← elemNat_iff] at hm; simp only [hm] at h; exact Bool.noConfusion h
      simp [hnot, anyOrb_iff]
    · have hmem : colSig n p.1 b ∈ p.2 := elemNat_iff.mp h
      simp [hmem]

lemma toFinset_succ (k m : ℕ) :
    toFinset (k + 1) m =
      (if Nat.beq (m % 2) 1 then {0} else ∅) ∪ (toFinset k (m / 2)).map (succEmb k) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [mem_toFinset_iff, Fin.val_zero, bitAt_zero, Finset.mem_union, Finset.mem_map,
      succEmb, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false, exists_false, or_false]
    split_ifs with h <;> simp [h]
  · intro j
    simp only [mem_toFinset_iff, Fin.val_succ, bitAt_succ, Finset.mem_union, Finset.mem_map,
      succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
    split_ifs <;> simp [Fin.succ_ne_zero]

lemma bitAt_test (a i : ℕ) : bitAt a i = a.testBit i := by
  apply Bool.eq_iff_iff.mpr
  simp only [bitAt_def, nat_beq_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

lemma disjN_iff (k a b : ℕ) : disjN k a b = true ↔
    ∀ i < k, ¬ (bitAt a i = true ∧ bitAt b i = true) := by
  rw [disjN, nat_beq_true]
  change (a &&& b) % 2^k = 0 ↔ _
  simp only [bitAt_test]
  constructor
  · intro e i hi h
    have := congrArg (fun z : ℕ => z.testBit i) e
    simp [Nat.testBit_mod_two_pow, Nat.testBit_and,hi,h.1,h.2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have hh := h i hi
      rw [Nat.testBit_mod_two_pow,Nat.testBit_and]
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
    · simp [Nat.testBit_mod_two_pow,hi]

lemma disjN_add_bit : ∀ k a b, disjN k a b = true →
    ∀ i < k, bitAt (a + b) i = (bitAt a i || bitAt b i)
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, a, b, h, i, hi => by
    have h0 := (disjN_iff (k + 1) a b).mp h 0 (Nat.zero_lt_succ k)
    simp only [bitAt_zero, nat_beq_true] at h0
    have hcarry : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
    have hk : disjN k (a / 2) (b / 2) = true := (disjN_iff k _ _).mpr fun j hj => by
      have := (disjN_iff (k + 1) a b).mp h (j + 1) (Nat.succ_lt_succ hj)
      rwa [bitAt_succ, bitAt_succ] at this
    rcases i with _ | j
    · simp only [bitAt_zero, hmod]
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all
    · rw [bitAt_succ, bitAt_succ, bitAt_succ, hcarry]
      exact disjN_add_bit k (a / 2) (b / 2) hk j (Nat.lt_of_succ_lt_succ hi)

lemma disjN_add_lt : ∀ k a b, a < 2 ^ k → b < 2 ^ k → disjN k a b = true → a + b < 2 ^ k
  | 0, a, b, ha, hb, _ => by omega
  | k + 1, a, b, ha, hb, h => by
    have h0 := (disjN_iff (k + 1) a b).mp h 0 (Nat.zero_lt_succ k)
    simp only [bitAt_zero, nat_beq_true] at h0
    have hk : disjN k (a / 2) (b / 2) = true := (disjN_iff k _ _).mpr fun j hj => by
      have := (disjN_iff (k + 1) a b).mp h (j + 1) (Nat.succ_lt_succ hj)
      rwa [bitAt_succ, bitAt_succ] at this
    have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
    have hih := disjN_add_lt k (a / 2) (b / 2) ha' hb' hk
    rw [Nat.pow_succ]
    omega

lemma disjN_sound {n a b : ℕ} (h : disjN n a b = true) :
    Disjoint (toFinset n a) (toFinset n b) ∧
    toFinset n (a + b) = toFinset n a ∪ toFinset n b := by
  constructor
  · rw [Finset.disjoint_left]
    intro i hia hib
    exact (disjN_iff n a b).mp h i.1 i.2 ⟨mem_toFinset_iff.mp hia, mem_toFinset_iff.mp hib⟩
  · ext i
    simp only [mem_toFinset_iff, Finset.mem_union, disjN_add_bit n a b h i.1 i.2, Bool.or_eq_true]

lemma subN_iff (k a b : ℕ) : subN k a b = true ↔
    ∀ i < k, bitAt a i = true → bitAt b i = true := by
  rw [subN,nat_beq_true]
  change (a &&& b) % 2^k = a % 2^k ↔ _
  simp only [bitAt_test]
  constructor
  · intro e i hi ha
    have := congrArg (fun z : ℕ => z.testBit i) e
    simpa [Nat.testBit_mod_two_pow,Nat.testBit_and,hi,ha] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_and]
    by_cases hi : i < k
    · by_cases ha : a.testBit i = true
      · simp [ha,h i hi ha]
      · simp [ha]
    · simp [hi]

lemma subN_le : ∀ k a b, a < 2 ^ k → b < 2 ^ k → subN k a b = true → a ≤ b
  | 0, a, b, ha, hb, _ => by omega
  | k + 1, a, b, ha, hb, h => by
    have h0 := (subN_iff (k + 1) a b).mp h 0 (Nat.zero_lt_succ k)
    simp only [bitAt_zero, nat_beq_true] at h0
    have hk : subN k (a / 2) (b / 2) = true := (subN_iff k _ _).mpr fun j hj => by
      have := (subN_iff (k + 1) a b).mp h (j + 1) (Nat.succ_lt_succ hj)
      rwa [bitAt_succ, bitAt_succ] at this
    have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
    have hih := subN_le k (a / 2) (b / 2) ha' hb' hk
    omega

lemma subN_sub_bit : ∀ k a b, a < 2 ^ k → b < 2 ^ k → subN k a b = true →
    ∀ i < k, bitAt (b - a) i = (bitAt b i && !bitAt a i)
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, a, b, ha, hb, h, i, hi => by
    have h0 := (subN_iff (k + 1) a b).mp h 0 (Nat.zero_lt_succ k)
    simp only [bitAt_zero, nat_beq_true] at h0
    have hk : subN k (a / 2) (b / 2) = true := (subN_iff k _ _).mpr fun j hj => by
      have := (subN_iff (k + 1) a b).mp h (j + 1) (Nat.succ_lt_succ hj)
      rwa [bitAt_succ, bitAt_succ] at this
    have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
    have hle := subN_le k (a / 2) (b / 2) ha' hb' hk
    have hdiv : (b - a) / 2 = b / 2 - a / 2 := by omega
    have hmod : (b - a) % 2 = b % 2 - a % 2 := by omega
    rcases i with _ | j
    · simp only [bitAt_zero, hmod]
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all <;> rfl
    · rw [bitAt_succ, bitAt_succ, bitAt_succ, hdiv]
      exact subN_sub_bit k (a / 2) (b / 2) ha' hb' hk j (Nat.lt_of_succ_lt_succ hi)

lemma subN_sound {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : subN n a b = true) :
    toFinset n a ⊆ toFinset n b ∧
    toFinset n (b - a) = toFinset n b \ toFinset n a ∧
    b - a < 2 ^ n := by
  refine ⟨?_, ?_, Nat.lt_of_le_of_lt (Nat.sub_le b a) hb⟩
  · intro i hi
    exact mem_toFinset_iff.mpr ((subN_iff n a b).mp h i.1 i.2 (mem_toFinset_iff.mp hi))
  · ext i
    simp only [mem_toFinset_iff, Finset.mem_sdiff, subN_sub_bit n a b ha hb h i.1 i.2,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]

lemma subN_eq_false_not_subset {n a b : ℕ} (h : subN n a b = false) :
    ¬ (toFinset n a ⊆ toFinset n b) := by
  intro hsub
  have ht : subN n a b = true := (subN_iff n a b).mpr fun i hi hbi =>
    mem_toFinset_iff.mp (hsub (mem_toFinset_iff.mpr hbi : (⟨i, hi⟩ : Fin n) ∈ toFinset n a))
  simp only [ht] at h
  exact Bool.noConfusion h

lemma plainPop_pad (k m u : ℕ) (h : k ≤ u) : plainPop u (m % 2^k) = plainPop k m := by
  induction k generalizing m u with
  | zero =>
    simp only [pow_zero,Nat.mod_one,plainPop]
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [plainPop]
      change 0 + plainPop u 0 = 0
      rw [ih (by omega),add_zero]
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      have d : m % 2^(k+1) / 2 = m / 2 % 2^k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have e : m % 2^(k+1) % 2 = m % 2 :=
        Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
      rw [plainPop,plainPop]
      change m % 2^(k+1) % 2 + plainPop u (m % 2^(k+1) / 2) =
        m % 2 + plainPop k (m / 2)
      rw [d,e,ih _ _ (by omega)]

set_option maxRecDepth 8192 in
lemma table_ok : (List.range 512).all (fun v => Nat.beq (getNib tab v) (plainPop 9 v)) = true := by
  decide +kernel

lemma pop_eq_plain (k m : ℕ) : popN k m = plainPop k m := by
  unfold popN
  split
  · rename_i h
    have hk : k ≤ 9 := Nat.le_of_ble_eq_true h
    have hlt : m % 2^k < 512 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hk)
    have e := (List.all_eq_true.mp table_ok) _ (List.mem_range.mpr hlt)
    exact (nat_beq_true.mp e).trans (plainPop_pad k m 9 hk)
  · rfl

lemma plainPop_eq_card : ∀ k m, plainPop k m = (toFinset k m).card
  | 0, _ => by simp [plainPop, toFinset]
  | k + 1, m => by
    rw [plainPop, toFinset_succ]
    simp only [nat_add_def, nat_mod_def, nat_div_def]
    have hdisj : Disjoint (if Nat.beq (m % 2) 1 then ({0} : Finset (Fin (k + 1))) else ∅)
        ((toFinset k (m / 2)).map (succEmb k)) := by
      split_ifs <;> simp [Finset.disjoint_left, succEmb]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← plainPop_eq_card k (m / 2)]
    split_ifs with h
    · simp only [nat_beq_true] at h; rw [h, Finset.card_singleton]
    · simp only [nat_beq_true] at h
      have : m % 2 = 0 := by omega
      rw [this, Finset.card_empty]

lemma popN_eq_card (k m : ℕ) : popN k m = (toFinset k m).card :=
  (pop_eq_plain k m).trans (plainPop_eq_card k m)

lemma symDiffPopN_eq_card (k a b : ℕ) :
    symDiffPopN k a b = (symmDiff (toFinset k a) (toFinset k b)).card := by
  rw [symDiffPopN,popN_eq_card]
  congr 1
  ext i
  simp only [Finset.mem_symmDiff,mem_toFinset_iff,bitAt_test]
  change (a ^^^ b).testBit i.val = true ↔ _
  rw [Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

lemma toFinset_full (n : ℕ) : toFinset n (2 ^ n - 1) = Finset.univ := by
  ext i
  simp only [mem_toFinset_iff, Finset.mem_univ, iff_true, bitAt, nat_beq_true,
    nat_pow_def, nat_div_def, nat_mod_def]
  have hi : i.1 < n := i.2
  have h1 : 2 ^ n = 2 ^ i.1 * 2 ^ (n - i.1) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have hpos : 0 < 2 ^ (n - i.1) := by positivity
  have heven : 2 ∣ 2 ^ (n - i.1) := by
    obtain ⟨t, ht⟩ : ∃ t, n - i.1 = t + 1 := ⟨n - i.1 - 1, by omega⟩
    rw [ht, Nat.pow_succ]
    exact dvd_mul_left 2 _
  have hdiv : (2 ^ n - 1) / 2 ^ i.1 = 2 ^ (n - i.1) - 1 := by
    have hp : 0 < 2 ^ i.1 := by positivity
    rw [h1]
    have hmul : 2 ^ i.1 * 2 ^ (n - i.1) - 1 = 2 ^ i.1 * (2 ^ (n - i.1) - 1) + (2 ^ i.1 - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : 2 ^ i.1 ≤ 2 ^ i.1 * 2 ^ (n - i.1) := Nat.le_mul_of_pos_right _ hpos
      omega
    rw [hmul, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [hdiv]
  rcases heven with ⟨q, hq⟩
  omega

lemma maskOf_toFinset : ∀ k m, m < 2 ^ k → maskOf k (toFinset k m) = m
  | 0, m, hm => by simp [maskOf, toFinset]; omega
  | k + 1, m, hm => by
    rw [maskOf, toFinset_succ]
    have hdisj : Disjoint (if Nat.beq (m % 2) 1 then ({0} : Finset (Fin (k + 1))) else ∅)
        ((toFinset k (m / 2)).map (succEmb k)) := by
      split_ifs <;> simp [Finset.disjoint_left, succEmb]
    rw [Finset.sum_union hdisj, Finset.sum_map]
    have hsum : (toFinset k (m / 2)).sum (fun x => 2 ^ (succEmb k x).1) =
        2 * maskOf k (toFinset k (m / 2)) := by
      unfold maskOf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [succEmb, Nat.pow_succ, Nat.mul_comm]
    rw [hsum, maskOf_toFinset k (m / 2) (by rw [Nat.pow_succ] at hm; omega)]
    split_ifs with h
    · simp only [nat_beq_true] at h
      simp only [Finset.sum_singleton, Fin.val_zero, pow_zero]
      omega
    · simp only [nat_beq_true] at h
      simp only [Finset.sum_empty]
      omega

lemma maskOf_lt (n : ℕ) (S : Finset (Fin n)) : maskOf n S < 2 ^ n := by
  induction n with
  | zero => simp [maskOf]
  | succ k ih =>
    let S' : Finset (Fin k) := Finset.univ.filter (fun j => j.succ ∈ S)
    have hS : S = (if (0 : Fin (k + 1)) ∈ S then {0} else ∅) ∪ S'.map (succEmb k) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · split_ifs with h <;> simp [h, succEmb]
      · intro j
        have h0 : Fin.succ j ∉ (if (0 : Fin (k + 1)) ∈ S then ({0} : Finset (Fin (k + 1))) else ∅) := by
          split_ifs <;> simp [Fin.succ_ne_zero]
        simp [S', h0, succEmb]
    have hdisj : Disjoint (if (0 : Fin (k + 1)) ∈ S then ({0} : Finset (Fin (k + 1))) else ∅)
        (S'.map (succEmb k)) := by
      split_ifs <;> simp [Finset.disjoint_left, succEmb]
    have hsum : S'.sum (fun x => 2 ^ (succEmb k x).1) = 2 * maskOf k S' := by
      unfold maskOf; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [succEmb, Nat.pow_succ, Nat.mul_comm]
    have hlt := ih S'
    have hmask : maskOf (k + 1) S = (if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * maskOf k S' := by
      conv_lhs => unfold maskOf; rw [hS]
      rw [Finset.sum_union hdisj, Finset.sum_map, hsum]
      by_cases h0 : (0 : Fin (k + 1)) ∈ S <;> simp [h0]
    rw [hmask, Nat.pow_succ]
    split_ifs <;> omega

lemma toFinset_maskOf (n : ℕ) (S : Finset (Fin n)) : toFinset n (maskOf n S) = S := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    let S' : Finset (Fin k) := Finset.univ.filter (fun j => j.succ ∈ S)
    have hS : S = (if (0 : Fin (k + 1)) ∈ S then {0} else ∅) ∪ S'.map (succEmb k) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · split_ifs with h <;> simp [h, succEmb]
      · intro j
        have h0 : Fin.succ j ∉ (if (0 : Fin (k + 1)) ∈ S then ({0} : Finset (Fin (k + 1))) else ∅) := by
          split_ifs <;> simp [Fin.succ_ne_zero]
        simp [S', h0, succEmb]
    have hdisj : Disjoint (if (0 : Fin (k + 1)) ∈ S then ({0} : Finset (Fin (k + 1))) else ∅)
        (S'.map (succEmb k)) := by
      split_ifs <;> simp [Finset.disjoint_left, succEmb]
    have hsum : S'.sum (fun x => 2 ^ (succEmb k x).1) = 2 * maskOf k S' := by
      unfold maskOf; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [succEmb, Nat.pow_succ, Nat.mul_comm]
    have hmask : maskOf (k + 1) S = (if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * maskOf k S' := by
      conv_lhs => unfold maskOf; rw [hS]
      rw [Finset.sum_union hdisj, Finset.sum_map, hsum]
      by_cases h0 : (0 : Fin (k + 1)) ∈ S <;> simp [h0]
    rw [toFinset_succ, hmask]
    have hdiv : ((if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * maskOf k S') / 2 = maskOf k S' := by
      split_ifs <;> omega
    have hmod : Nat.beq (((if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * maskOf k S') % 2) 1 =
        decide ((0 : Fin (k + 1)) ∈ S) := by
      by_cases h0 : (0 : Fin (k + 1)) ∈ S <;> simp [h0, nat_beq_false]
    rw [hdiv, ih S', hmod]
    conv_rhs => rw [hS]
    by_cases h0 : (0 : Fin (k + 1)) ∈ S <;> simp [h0]

/-! ### Color signatures and orbit permutations -/

def SameColOrbit (n col : ℕ) (A B : Finset (Fin n)) : Prop :=
  ∀ c : ℕ, (A.filter (fun i => getNib col i.1 = c)).card =
           (B.filter (fun i => getNib col i.1 = c)).card

lemma sum_ite_eq_nat {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) (f : ℕ → ℕ) :
    (∑ c ∈ S, if a = c then f c else 0) = f a := by
  rw [Finset.sum_ite_eq S a f, if_pos ha]

lemma colSig_eq_sum : ∀ k col m,
    colSig k col m =
      ∑ c ∈ Finset.range 16, ((toFinset k m).filter (fun i => getNib col i.1 = c)).card * 16 ^ c
  | 0, _, _ => by simp [colSig, toFinset]
  | k + 1, col, m => by
    have hfilt_tail : ∀ c,
        ((toFinset k (m / 2)).map (succEmb k)).filter (fun i => getNib col i.1 = c) =
        ((toFinset k (m / 2)).filter (fun j => getNib (col / 16) j.1 = c)).map (succEmb k) := by
      intro c
      ext i
      simp only [Finset.mem_filter, Finset.mem_map, succEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hc⟩
        exact ⟨a, ⟨ha, by simpa [Fin.val_succ, getNib_succ] using hc⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, by simpa [Fin.val_succ, getNib_succ] using hc⟩
    unfold colSig
    simp only [nat_add_def, nat_pow_def, nat_mod_def, nat_div_def]
    rw [colSig_eq_sum k (col / 16) (m / 2)]
    cases hm : Nat.beq (m % 2) 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [toFinset_succ, hm, if_neg Bool.false_ne_true, Finset.empty_union, hfilt_tail c, Finset.card_map]
    · have hterm : ∀ c,
          ((toFinset (k + 1) m).filter (fun i => getNib col i.1 = c)).card * 16 ^ c =
          (if col % 16 = c then 16 ^ c else 0) +
          ((toFinset k (m / 2)).filter (fun j => getNib (col / 16) j.1 = c)).card * 16 ^ c := by
        intro c
        rw [toFinset_succ, hm, if_pos rfl, Finset.filter_union]
        have hdisj : Disjoint
            (({0} : Finset (Fin (k + 1))).filter (fun i => getNib col i.1 = c))
            (((toFinset k (m / 2)).map (succEmb k)).filter (fun i => getNib col i.1 = c)) := by
          simp [Finset.disjoint_left, succEmb]
        rw [Finset.card_union_of_disjoint hdisj, hfilt_tail c, Finset.card_map, Nat.add_mul]
        congr 1
        rw [Finset.filter_singleton]
        by_cases hc0 : col % 16 = c
        · simp [getNib_zero, hc0]
        · simp [getNib_zero, hc0]
      rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib]
      have hlt : col % 16 ∈ Finset.range 16 := Finset.mem_range.mpr (Nat.mod_lt col (by omega))
      rw [sum_ite_eq_nat hlt (fun c => 16 ^ c)]

lemma base16_sum_inj {f g : ℕ → ℕ} : ∀ K,
    (∀ c < K, f c < 16) → (∀ c < K, g c < 16) →
    (∑ c ∈ Finset.range K, f c * 16 ^ c) = (∑ c ∈ Finset.range K, g c * 16 ^ c) →
    ∀ c < K, f c = g c
  | 0, _, _, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | K + 1, hf, hg, heq, c, hc => by
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % 16) heq
      have hsplit : ∀ h : ℕ → ℕ, (∑ x ∈ Finset.range (K + 1), h x * 16 ^ x) % 16 = h 0 % 16 := by
        intro h
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        have h16 : 16 ∣ ∑ x ∈ Finset.range K, h (x + 1) * 16 ^ (x + 1) := by
          refine Finset.dvd_sum fun x _ => ?_
          rw [Nat.pow_succ]
          exact dvd_mul_of_dvd_right (dvd_mul_left 16 _) _
        rcases h16 with ⟨q, hq⟩
        rw [hq, Nat.mul_add_mod]
      rw [hsplit f, hsplit g, Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ K)),
          Nat.mod_eq_of_lt (hg 0 (Nat.zero_lt_succ K))] at hmod
      exact hmod
    rcases c with _ | c'
    · exact h0
    · have hdiv : (∑ x ∈ Finset.range K, f (x + 1) * 16 ^ x) =
          (∑ x ∈ Finset.range K, g (x + 1) * 16 ^ x) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
        simp only [pow_zero, mul_one, h0] at heq
        have hcan := Nat.add_right_cancel heq
        have hmul : ∀ h : ℕ → ℕ,
            ∑ x ∈ Finset.range K, h (x + 1) * 16 ^ (x + 1) =
            (∑ x ∈ Finset.range K, h (x + 1) * 16 ^ x) * 16 := by
          intro h
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by rw [Nat.pow_succ, Nat.mul_assoc]
        rw [hmul f, hmul g] at hcan
        exact Nat.eq_of_mul_eq_mul_right (by omega) hcan
      exact base16_sum_inj K
        (fun x hx => hf (x + 1) (Nat.succ_lt_succ hx))
        (fun x hx => hg (x + 1) (Nat.succ_lt_succ hx))
        hdiv c' (Nat.lt_of_succ_lt_succ hc)

lemma colSig_eq_iff_sameColOrbit {n col a b : ℕ} (hn : n < 16) :
    colSig n col a = colSig n col b ↔ SameColOrbit n col (toFinset n a) (toFinset n b) := by
  constructor
  · intro heq c
    by_cases hc : c < 16
    · rw [colSig_eq_sum, colSig_eq_sum] at heq
      have hlt : ∀ m x, ((toFinset n m).filter (fun i => getNib col i.1 = x)).card < 16 := by
        intro m x
        calc ((toFinset n m).filter _).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_univ _
          _ = n := Fintype.card_fin n
          _ < 16 := hn
      exact base16_sum_inj 16 (fun x _ => hlt a x) (fun x _ => hlt b x) heq c hc
    · have hempty : ∀ m, (toFinset n m).filter (fun i => getNib col i.1 = c) = ∅ := by
        intro m
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have : getNib col i.1 < 16 := Nat.mod_lt _ (by omega)
        omega
      rw [hempty a, hempty b]
  · intro horb
    rw [colSig_eq_sum, colSig_eq_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [horb c]

lemma exists_col_perm_of_sameColOrbit {n col : ℕ} {A B : Finset (Fin n)}
    (h : SameColOrbit n col A B) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, getNib col (σ i).1 = getNib col i.1) ∧
      A.map σ.toEmbedding = B := by
  classical
  let C (c : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => getNib col i.1 = c)
  have hcard_in : ∀ c, (A ∩ C c).card = (B ∩ C c).card := by
    intro c
    have ha : A ∩ C c = A.filter (fun i => getNib col i.1 = c) := by ext i; simp [C]
    have hb : B ∩ C c = B.filter (fun i => getNib col i.1 = c) := by ext i; simp [C]
    rw [ha, hb, h c]
  have hcard_out : ∀ c, (C c \ A).card = (C c \ B).card := by
    intro c
    have h1 := Finset.card_sdiff_add_card_inter (C c) A
    have h2 := Finset.card_sdiff_add_card_inter (C c) B
    rw [Finset.inter_comm (C c) A, hcard_in c] at h1
    rw [Finset.inter_comm (C c) B] at h2
    omega
  let eIn (c : ℕ) : {x : Fin n // x ∈ A ∩ C c} ≃ {x : Fin n // x ∈ B ∩ C c} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_in c])
  let eOut (c : ℕ) : {x : Fin n // x ∈ C c \ A} ≃ {x : Fin n // x ∈ C c \ B} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_out c])
  let fwd (x : Fin n) : Fin n :=
    if hx : x ∈ A then
      (eIn (getNib col x.1) ⟨x, Finset.mem_inter.mpr ⟨hx, by simp [C]⟩⟩).1
    else
      (eOut (getNib col x.1) ⟨x, Finset.mem_sdiff.mpr ⟨by simp [C], hx⟩⟩).1
  let bwd (y : Fin n) : Fin n :=
    if hy : y ∈ B then
      ((eIn (getNib col y.1)).symm ⟨y, Finset.mem_inter.mpr ⟨hy, by simp [C]⟩⟩).1
    else
      ((eOut (getNib col y.1)).symm ⟨y, Finset.mem_sdiff.mpr ⟨by simp [C], hy⟩⟩).1
  have hfwd_col : ∀ x, getNib col (fwd x).1 = getNib col x.1 := by
    intro x; by_cases hx : x ∈ A
    · simp only [fwd, dif_pos hx]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (eIn _ _).2).2).2
    · simp only [fwd, dif_neg hx]
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eOut _ _).2).1).2
  have hfwd_mem : ∀ x, fwd x ∈ B ↔ x ∈ A := by
    intro x; by_cases hx : x ∈ A
    · simp only [fwd, dif_pos hx, hx, iff_true]; exact (Finset.mem_inter.mp (eIn _ _).2).1
    · simp only [fwd, dif_neg hx, hx, iff_false]; exact (Finset.mem_sdiff.mp (eOut _ _).2).2
  have hbwd_col : ∀ y, getNib col (bwd y).1 = getNib col y.1 := by
    intro y; by_cases hy : y ∈ B
    · simp only [bwd, dif_pos hy]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp ((eIn _).symm _).2).2).2
    · simp only [bwd, dif_neg hy]
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((eOut _).symm _).2).1).2
  have hbwd_mem : ∀ y, bwd y ∈ A ↔ y ∈ B := by
    intro y; by_cases hy : y ∈ B
    · simp only [bwd, dif_pos hy, hy, iff_true]; exact (Finset.mem_inter.mp ((eIn _).symm _).2).1
    · simp only [bwd, dif_neg hy, hy, iff_false]; exact (Finset.mem_sdiff.mp ((eOut _).symm _).2).2
  have hsymm_in : ∀ (c1 c2 : ℕ) (hc : c1 = c2) (u : {z // z ∈ A ∩ C c1}) (h2 : (eIn c1 u).1 ∈ B ∩ C c2),
      ((eIn c2).symm ⟨(eIn c1 u).1, h2⟩).1 = u.1 := by
    rintro c1 _ rfl u h2
    have heq : (⟨(eIn c1 u).1, h2⟩ : {z // z ∈ B ∩ C c1}) = eIn c1 u := Subtype.ext rfl
    rw [heq, Equiv.symm_apply_apply]
  have hsymm_out : ∀ (c1 c2 : ℕ) (hc : c1 = c2) (u : {z // z ∈ C c1 \ A}) (h2 : (eOut c1 u).1 ∈ C c2 \ B),
      ((eOut c2).symm ⟨(eOut c1 u).1, h2⟩).1 = u.1 := by
    rintro c1 _ rfl u h2
    have heq : (⟨(eOut c1 u).1, h2⟩ : {z // z ∈ C c1 \ B}) = eOut c1 u := Subtype.ext rfl
    rw [heq, Equiv.symm_apply_apply]
  have happ_in : ∀ (c1 c2 : ℕ) (hc : c1 = c2) (v : {z // z ∈ B ∩ C c1}) (h2 : ((eIn c1).symm v).1 ∈ A ∩ C c2),
      (eIn c2 ⟨((eIn c1).symm v).1, h2⟩).1 = v.1 := by
    rintro c1 _ rfl v h2
    have heq : (⟨((eIn c1).symm v).1, h2⟩ : {z // z ∈ A ∩ C c1}) = (eIn c1).symm v := Subtype.ext rfl
    rw [heq, Equiv.apply_symm_apply]
  have happ_out : ∀ (c1 c2 : ℕ) (hc : c1 = c2) (v : {z // z ∈ C c1 \ B}) (h2 : ((eOut c1).symm v).1 ∈ C c2 \ A),
      (eOut c2 ⟨((eOut c1).symm v).1, h2⟩).1 = v.1 := by
    rintro c1 _ rfl v h2
    have heq : (⟨((eOut c1).symm v).1, h2⟩ : {z // z ∈ C c1 \ A}) = (eOut c1).symm v := Subtype.ext rfl
    rw [heq, Equiv.apply_symm_apply]
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    have hc := (hfwd_col x).symm
    by_cases hx : x ∈ A
    · have hB : fwd x ∈ B := (hfwd_mem x).mpr hx
      simp only [bwd, dif_pos hB]
      have hfx : fwd x = (eIn (getNib col x.1) ⟨x, Finset.mem_inter.mpr ⟨hx, by simp [C]⟩⟩).1 := by
        simp [fwd, hx]
      exact hsymm_in (getNib col x.1) (getNib col (fwd x).1) hc
        ⟨x, Finset.mem_inter.mpr ⟨hx, by simp [C]⟩⟩
        (by rw [← hfx]; exact Finset.mem_inter.mpr ⟨hB, by simp [C]⟩) |>.trans rfl |> fun h => by
          simpa [hfx] using h
    · have hB : fwd x ∉ B := fun h => hx ((hfwd_mem x).mp h)
      simp only [bwd, dif_neg hB]
      have hfx : fwd x = (eOut (getNib col x.1) ⟨x, Finset.mem_sdiff.mpr ⟨by simp [C], hx⟩⟩).1 := by
        simp [fwd, hx]
      exact hsymm_out (getNib col x.1) (getNib col (fwd x).1) hc
        ⟨x, Finset.mem_sdiff.mpr ⟨by simp [C], hx⟩⟩
        (by rw [← hfx]; exact Finset.mem_sdiff.mpr ⟨by simp [C], hB⟩) |> fun h => by
          simpa [hfx] using h
  have hright : Function.RightInverse bwd fwd := by
    intro y
    have hc := (hbwd_col y).symm
    by_cases hy : y ∈ B
    · have hA : bwd y ∈ A := (hbwd_mem y).mpr hy
      simp only [fwd, dif_pos hA]
      have hby : bwd y = ((eIn (getNib col y.1)).symm ⟨y, Finset.mem_inter.mpr ⟨hy, by simp [C]⟩⟩).1 := by
        simp [bwd, hy]
      exact happ_in (getNib col y.1) (getNib col (bwd y).1) hc
        ⟨y, Finset.mem_inter.mpr ⟨hy, by simp [C]⟩⟩
        (by rw [← hby]; exact Finset.mem_inter.mpr ⟨hA, by simp [C]⟩) |> fun h => by
          simpa [hby] using h
    · have hA : bwd y ∉ A := fun h => hy ((hbwd_mem y).mp h)
      simp only [fwd, dif_neg hA]
      have hby : bwd y = ((eOut (getNib col y.1)).symm ⟨y, Finset.mem_sdiff.mpr ⟨by simp [C], hy⟩⟩).1 := by
        simp [bwd, hy]
      exact happ_out (getNib col y.1) (getNib col (bwd y).1) hc
        ⟨y, Finset.mem_sdiff.mpr ⟨by simp [C], hy⟩⟩
        (by rw [← hby]; exact Finset.mem_sdiff.mpr ⟨by simp [C], hA⟩) |> fun h => by
          simpa [hby] using h
  refine ⟨⟨fwd, bwd, hleft, hright⟩, hfwd_col, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (hfwd_mem x).mpr hx
  · intro hy; exact ⟨bwd y, (hbwd_mem y).mpr hy, hright y⟩

/-! ### Soundness of validCol, runDer, isExc0, isExc1, runAux, checkSegs, checkCert -/

lemma findFirstCol_spec (col cv : ℕ) : ∀ u rem,
    (match findFirstCol col cv u rem with
     | none => ∀ k, u ≤ k → k < u + rem → getNib col k ≠ cv
     | some w => u ≤ w ∧ w < u + rem ∧ getNib col w = cv ∧
                 ∀ k, u ≤ k → k < w → getNib col k ≠ cv)
  | _, 0 => fun _ h1 h2 => by omega
  | u, rem + 1 => by
    unfold findFirstCol
    simp only [nat_add_def]
    cases h : Nat.beq (getNib col u) cv
    · simp only [nat_beq_false] at h
      have ih := findFirstCol_spec col cv (u + 1) rem
      cases hfc : findFirstCol col cv (u + 1) rem with
      | none =>
        rw [hfc] at ih
        intro k h1 h2
        by_cases hku : k = u
        · exact hku ▸ h
        · exact ih k (by omega) (by omega)
      | some w =>
        rw [hfc] at ih
        rcases ih with ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_⟩
        by_cases hku : k = u
        · exact hku ▸ h
        · exact h4 k (by omega) hk2
    · simp only [nat_beq_true] at h
      exact ⟨le_refl u, by omega, h, fun k h1 h2 => by omega⟩

lemma validColGo_sound {col : ℕ} {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} {k : ℕ}
    (hv : validColGo col inc excOrb k = true) :
    ∀ u < k, ∀ v < k, getNib col u = getNib col v →
      (∀ m ∈ inc, bitAt m u = bitAt m v) ∧
      (∀ p ∈ excOrb, getNib p.1 u = getNib p.1 v) := by
  have hmin : ∀ m, validColGo col inc excOrb m = true →
      ∀ v < m, ∀ w, w < v → getNib col w = getNib col v →
      (∀ j < w, getNib col j ≠ getNib col v) →
      (∀ x ∈ inc, bitAt x w = bitAt x v) ∧
      (∀ p ∈ excOrb, getNib p.1 w = getNib p.1 v) := by
    intro m
    induction m with
    | zero => intro _ v hv0; omega
    | succ m' ih =>
      intro hvm
      unfold validColGo at hvm
      intro v hvk w hwv hcw hleast
      by_cases hvtop : v = m'
      · subst hvtop
        have hspec := findFirstCol_spec col (getNib col v) 0 v
        cases hfc : findFirstCol col (getNib col v) 0 v with
        | none =>
          rw [hfc] at hspec
          exact absurd hcw (hspec w (Nat.zero_le _) (by omega))
        | some u0 =>
          rw [hfc] at hspec hvm
          rcases hspec with ⟨_, hu0v, hu0c, hu0least⟩
          have hu0w : u0 = w := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hleast u0 hlt hu0c
            · exact hu0least w (Nat.zero_le _) hgt hcw
          simp only [hu0w] at hvm
          cases hb : allBitEq w v inc
          · simp only [hb] at hvm; exact Bool.noConfusion hvm
          · simp only [hb] at hvm
            cases hn_ : allNibEq w v excOrb
            · simp only [hn_] at hvm; exact Bool.noConfusion hvm
            · exact ⟨allBitEq_iff.mp hb, allNibEq_iff.mp hn_⟩
      · have hvm' : validColGo col inc excOrb m' = true := by
          cases hfc : findFirstCol col (getNib col m') 0 m' with
          | none => rwa [hfc] at hvm
          | some u0 =>
            simp only [hfc] at hvm
            cases hb : allBitEq u0 m' inc
            · simp only [hb] at hvm; exact Bool.noConfusion hvm
            · simp only [hb] at hvm
              cases hn_ : allNibEq u0 m' excOrb
              · simp only [hn_] at hvm; exact Bool.noConfusion hvm
              · rwa [hn_] at hvm
        exact ih hvm' v (by omega) w hwv hcw hleast
  intro u hu v hv' hcol
  have hex : ∃ w, w < k ∧ getNib col w = getNib col u := ⟨u, hu, rfl⟩
  classical
  let w := Nat.find hex
  have hw_spec : w < k ∧ getNib col w = getNib col u := Nat.find_spec hex
  have hw_le : ∀ j < w, getNib col j ≠ getNib col u := by
    intro j hj hcj
    exact Nat.find_min hex hj ⟨lt_trans hj hw_spec.1, hcj⟩
  have hwu : (∀ m ∈ inc, bitAt m w = bitAt m u) ∧ (∀ p ∈ excOrb, getNib p.1 w = getNib p.1 u) := by
    by_cases h1 : w = u
    · rw [h1]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · have hlt : w < u := lt_of_le_of_ne (Nat.find_min' hex ⟨hu, rfl⟩) h1
      exact hmin k hv u hu w hlt hw_spec.2 hw_le
  have hwv : (∀ m ∈ inc, bitAt m w = bitAt m v) ∧ (∀ p ∈ excOrb, getNib p.1 w = getNib p.1 v) := by
    by_cases h1 : w = v
    · rw [h1]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · have hlt : w < v := lt_of_le_of_ne (Nat.find_min' hex ⟨hv', hcol.symm⟩) h1
      exact hmin k hv v hv' w hlt (hw_spec.2.trans hcol) (fun j hj => hcol ▸ hw_le j hj)
  exact ⟨fun m hm => (hwu.1 m hm).symm.trans (hwv.1 m hm),
         fun p hp => (hwu.2 p hp).symm.trans (hwv.2 p hp)⟩

structure GoodPoset (n r : ℕ) (P : Finset (Fin n) → Prop) : Prop where
  diffuse : IsDiffuse n P
  not_univ : ¬ P Finset.univ
  atom_le : ∀ A, IsAtom P A → A.card ≤ r

structure StateHolds (n : ℕ) (P : Finset (Fin n) → Prop)
    (inc : List ℕ) (excOrb : List (ℕ × List ℕ)) : Prop where
  inc_lt : ∀ m ∈ inc, m < 2 ^ n
  inc_mem : ∀ m ∈ inc, P (toFinset n m)
  excOrb_not : ∀ p ∈ excOrb, ∀ sig ∈ p.2, ∀ b < 2 ^ n, colSig n p.1 b = sig → ¬ P (toFinset n b)

def ExcMaskSound (n : ℕ) (P : Finset (Fin n) → Prop) (lo hi : ℕ) : Prop :=
  ∀ b < 2 ^ n, bitAt2 lo hi b = true → ¬ P (toFinset n b)

lemma bitAt2_zero (b : ℕ) : bitAt2 0 0 b = false := by
  unfold bitAt2
  cases Nat.ble 256 b <;> exact bitAt_zero_nat _

lemma conflicts_sound {n a b : ℕ} {P : Finset (Fin n) → Prop} (hP : IsDiffuse n P)
    (ha : P (toFinset n a)) (hb : P (toFinset n b)) : conflicts n a b = false := by
  by_contra hc
  have hct : conflicts n a b = true := by cases h : conflicts n a b <;> simp_all
  unfold conflicts at hct
  dsimp only at hct
  simp only [symDiffPopN_eq_card] at hct
  cases h1 : Nat.beq (symmDiff (toFinset n a) (toFinset n b)).card 1
  · simp only [h1] at hct
    cases h2 : Nat.beq (symmDiff (toFinset n a) (toFinset n b)).card 2
    · simp only [h2] at hct; exact Bool.noConfusion hct
    · simp only [h2] at hct
      simp only [nat_beq_true] at h2
      cases hab : subN n a b
      · simp only [hab] at hct
        cases hba : subN n b a
        · have h3 := hP.symmDiff_ge_three _ _ ha hb
            (subN_eq_false_not_subset hab) (subN_eq_false_not_subset hba)
          omega
        · simp only [hba] at hct; exact Bool.noConfusion hct
      · simp only [hab] at hct; exact Bool.noConfusion hct
  · simp only [nat_beq_true] at h1
    by_cases hab : toFinset n a ⊆ toFinset n b
    · have hsd : symmDiff (toFinset n a) (toFinset n b) = toFinset n b \ toFinset n a := by
        rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hab, Finset.empty_union]
      rw [hsd] at h1
      have hne : (toFinset n b \ toFinset n a).Nonempty := Finset.card_pos.mp (by omega)
      have hge := hP.card_ge_two _ (hP.sdiff_mem _ _ ha hb hab) hne
      omega
    · by_cases hba : toFinset n b ⊆ toFinset n a
      · have hsd : symmDiff (toFinset n a) (toFinset n b) = toFinset n a \ toFinset n b := by
          rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hba, Finset.union_empty]
        rw [hsd] at h1
        have hne : (toFinset n a \ toFinset n b).Nonempty := Finset.card_pos.mp (by omega)
        have hge := hP.card_ge_two _ (hP.sdiff_mem _ _ hb ha hba) hne
        omega
      · have h3 := hP.symmDiff_ge_three _ _ ha hb hab hba
        omega

lemma isDerived1Inner_sound {n a x : ℕ} : ∀ {bs : List ℕ},
    isDerived1Inner n a x bs = true →
    ∃ b ∈ bs, (disjN n a b = true ∧ a + b = x) ∨ (subN n a b = true ∧ b - a = x)
  | [], h => by simp [isDerived1Inner] at h
  | b :: bs, h => by
    unfold isDerived1Inner at h
    cases hc : ((disjN n a b && Nat.beq (Nat.add a b) x) || (subN n a b && Nat.beq (Nat.sub b a) x))
    · simp only [hc] at h
      rcases isDerived1Inner_sound h with ⟨b', hb', hprop⟩
      exact ⟨b', List.mem_cons_of_mem _ hb', hprop⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_true, nat_add_def, nat_sub_def] at hc
      exact ⟨b, List.mem_cons_self, hc⟩

lemma isDerived1Outer_sound {n x : ℕ} {all : List ℕ} : ∀ {as : List ℕ},
    isDerived1Outer n x all as = true →
    ∃ a ∈ as, ∃ b ∈ all, (disjN n a b = true ∧ a + b = x) ∨ (subN n a b = true ∧ b - a = x)
  | [], h => by simp [isDerived1Outer] at h
  | a :: as, h => by
    unfold isDerived1Outer at h
    cases hc : isDerived1Inner n a x all
    · simp only [hc] at h
      rcases isDerived1Outer_sound h with ⟨a', ha', b, hb, hprop⟩
      exact ⟨a', List.mem_cons_of_mem _ ha', b, hb, hprop⟩
    · rcases isDerived1Inner_sound hc with ⟨b, hb, hprop⟩
      exact ⟨a, List.mem_cons_self, b, hb, hprop⟩

lemma runDer_sound {n : ℕ} {P : Finset (Fin n) → Prop} (hP : IsDiffuse n P) :
    ∀ der inc inc',
      (∀ m ∈ inc, m < 2 ^ n) → (∀ m ∈ inc, P (toFinset n m)) →
      runDer n (2 ^ n) der inc = some inc' →
      (∀ m ∈ inc', m < 2 ^ n) ∧ (∀ m ∈ inc', P (toFinset n m))
  | [], inc, inc', hlt, hmem, hrun => by
    simp only [runDer, Option.some.injEq] at hrun
    exact hrun ▸ ⟨hlt, hmem⟩
  | x :: xs, inc, inc', hlt, hmem, hrun => by
    unfold runDer at hrun
    cases hle : Nat.ble (Nat.add x 1) (2 ^ n)
    · simp only [hle] at hrun; exact nomatch hrun
    · simp only [hle] at hrun
      have hx_lt : x < 2 ^ n := by
        have := Nat.le_of_ble_eq_true hle
        simp only [nat_add_def] at this
        omega
      cases hder : isDerived1Outer n x inc inc
      · simp only [hder] at hrun; exact nomatch hrun
      · simp only [hder] at hrun
        rcases isDerived1Outer_sound hder with ⟨a, ha, b, hb, (⟨hdisj, rfl⟩ | ⟨hsub, rfl⟩)⟩
        · have ⟨hd, hu⟩ := disjN_sound hdisj
          have hPx : P (toFinset n (a + b)) := hu ▸ hP.union_mem _ _ (hmem a ha) (hmem b hb) hd
          refine runDer_sound hP xs ((a + b) :: inc) inc' ?_ ?_ hrun
          · intro m hm; rcases List.mem_cons.mp hm with rfl | hm'; exacts [hx_lt, hlt m hm']
          · intro m hm; rcases List.mem_cons.mp hm with rfl | hm'; exacts [hPx, hmem m hm']
        · have ⟨hs, hsd, _⟩ := subN_sound (hlt a ha) (hlt b hb) hsub
          have hPx : P (toFinset n (b - a)) := hsd ▸ hP.sdiff_mem _ _ (hmem a ha) (hmem b hb) hs
          refine runDer_sound hP xs ((b - a) :: inc) inc' ?_ ?_ hrun
          · intro m hm; rcases List.mem_cons.mp hm with rfl | hm'; exacts [hx_lt, hlt m hm']
          · intro m hm; rcases List.mem_cons.mp hm with rfl | hm'; exacts [hPx, hmem m hm']

lemma isExc0_sound {n r : ℕ} {P : Finset (Fin n) → Prop} (hG : GoodPoset n r P)
    {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} {lo hi : ℕ}
    (hS : StateHolds n P inc excOrb) (hexc : ExcMaskSound n P lo hi)
    {b : ℕ} (hb : b < 2 ^ n)
    (h : isExc0 n (2 ^ n - 1) inc excOrb lo hi b = true) : ¬ P (toFinset n b) := by
  intro hPb
  unfold isExc0 at h
  cases hbit : bitAt2 lo hi b
  · simp only [hbit] at h
    cases hfull : Nat.beq b (2 ^ n - 1)
    · simp only [hfull] at h
      cases hpop : Nat.beq (popN n b) 1
      · simp only [hpop] at h
        cases hconf : anyConf n b inc
        · simp only [hconf] at h
          rcases anyOrb_iff.mp h with ⟨p, hp, hsig⟩
          exact hS.excOrb_not p hp (colSig n p.1 b) hsig b hb rfl hPb
        · rcases anyConf_iff.mp hconf with ⟨a, ha, hc⟩
          have hf := conflicts_sound hG.diffuse (hS.inc_mem a ha) hPb
          rw [hf] at hc; exact Bool.noConfusion hc
      · simp only [nat_beq_true, popN_eq_card] at hpop
        have hne : (toFinset n b).Nonempty := Finset.card_pos.mp (by omega)
        have h2 := hG.diffuse.card_ge_two _ hPb hne
        omega
    · simp only [nat_beq_true] at hfull
      subst hfull; rw [toFinset_full] at hPb; exact hG.not_univ hPb
  · exact hexc b hb hbit hPb

lemma checkBigSplitsGo_sound {lo hi b pb : ℕ} :
    ∀ k rem p s ps,
      checkBigSplitsGo lo hi b pb k rem p s ps = true →
      ∀ t, t < 2 ^ k → subN k t rem = true →
        let s' := s + p * t
        let ps' := ps + popN k t
        2 ≤ ps' → 2 ≤ pb - ps' → s' < b - s' →
        bitAt2 lo hi s' = true ∨ bitAt2 lo hi (b - s') = true
  | 0, rem, p, s, ps, hchk, t, ht, _ => by
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [Nat.mul_zero, Nat.add_zero, pop_eq_plain, plainPop]
    intro h1 h2 h3
    unfold checkBigSplitsGo at hchk
    have hb1 : Nat.ble 2 ps = true := Nat.ble_eq_true_of_le h1
    have hb2 : Nat.ble 2 (Nat.sub pb ps) = true := Nat.ble_eq_true_of_le h2
    have hb3 : Nat.ble (Nat.add s 1) (Nat.sub b s) = true :=
      Nat.ble_eq_true_of_le (by simp only [nat_add_def, nat_sub_def]; omega)
    simp only [hb1, hb2, hb3] at hchk
    cases hs : bitAt2 lo hi s
    · simp only [hs] at hchk; exact Or.inr hchk
    · exact Or.inl rfl
  | k + 1, rem, p, s, ps, hchk, t, ht, hsub => by
    have h0 := (subN_iff (k + 1) t rem).mp hsub 0 (Nat.zero_lt_succ k)
    simp only [bitAt_zero, nat_beq_true] at h0
    have hsub' : subN k (t / 2) (rem / 2) = true := (subN_iff k _ _).mpr fun j hj => by
      have := (subN_iff (k + 1) t rem).mp hsub (j + 1) (Nat.succ_lt_succ hj)
      rwa [bitAt_succ, bitAt_succ] at this
    have ht' : t / 2 < 2 ^ k := by rw [Nat.pow_succ] at ht; omega
    have hdecomp : t = t % 2 + 2 * (t / 2) := (Nat.mod_add_div t 2).symm
    have hpop : popN (k + 1) t = t % 2 + popN k (t / 2) := by rw [pop_eq_plain, pop_eq_plain]; rfl
    unfold checkBigSplitsGo at hchk
    simp only [nat_mod_def, nat_div_def, nat_mul_def, nat_add_def] at hchk
    cases hrem : Nat.beq (rem % 2) 1
    · simp only [hrem] at hchk
      simp only [nat_beq_false] at hrem
      have ht0 : t % 2 = 0 := by omega
      have ih := checkBigSplitsGo_sound k (rem / 2) (p * 2) s ps hchk (t / 2) ht' hsub'
      have hs' : s + p * t = s + p * 2 * (t / 2) := by
        calc s + p * t = s + p * (0 + 2 * (t / 2)) := by rw [← ht0, ← hdecomp]
          _ = s + p * 2 * (t / 2) := by ring
      have hps' : ps + popN (k + 1) t = ps + popN k (t / 2) := by
        rw [hpop, ht0]; omega
      rw [hs', hps']; exact ih
    · simp only [hrem] at hchk
      cases hL : checkBigSplitsGo lo hi b pb k (rem / 2) (p * 2) s ps
      · simp only [hL] at hchk; exact Bool.noConfusion hchk
      · simp only [hL] at hchk
        by_cases ht0 : t % 2 = 0
        · have ih := checkBigSplitsGo_sound k (rem / 2) (p * 2) s ps hL (t / 2) ht' hsub'
          have hs' : s + p * t = s + p * 2 * (t / 2) := by
            calc s + p * t = s + p * (0 + 2 * (t / 2)) := by rw [← ht0, ← hdecomp]
              _ = s + p * 2 * (t / 2) := by ring
          have hps' : ps + popN (k + 1) t = ps + popN k (t / 2) := by
            rw [hpop, ht0]; omega
          rw [hs', hps']; exact ih
        · have ht1 : t % 2 = 1 := by omega
          have ih := checkBigSplitsGo_sound k (rem / 2) (p * 2) (s + p) (ps + 1) hchk (t / 2) ht' hsub'
          have hs' : s + p * t = s + p + p * 2 * (t / 2) := by
            calc s + p * t = s + p * (1 + 2 * (t / 2)) := by rw [← ht1, ← hdecomp]
              _ = s + p + p * 2 * (t / 2) := by ring
          have hps' : ps + popN (k + 1) t = ps + 1 + popN k (t / 2) := by
            rw [hpop, ht1]; omega
          rw [hs', hps']; exact ih

lemma checkBig_not_mem {n r : ℕ} {P : Finset (Fin n) → Prop} (hG : GoodPoset n r P)
    {lo hi b : ℕ} (hexc : ExcMaskSound n P lo hi) (hb : b < 2 ^ n)
    (hbig : r < popN n b) (hsplits : checkBigSplitsGo lo hi b (popN n b) n b 1 0 0 = true) :
    ¬ P (toFinset n b) := by
  intro hPb
  rw [popN_eq_card] at hbig
  have hne : (toFinset n b).Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_atom_subset hPb hne with ⟨A, hAat, hAb⟩
  have hAle : A.card ≤ r := hG.atom_le A hAat
  have hAne : A ≠ toFinset n b := fun heq => by rw [heq] at hAle; omega
  let B := toFinset n b \ A
  have hPB : P B := hG.diffuse.sdiff_mem _ _ hAat.1 hPb hAb
  have hBne : B.Nonempty := Finset.sdiff_nonempty.mpr fun h => hAne (Finset.Subset.antisymm hAb h)
  have hA2 : 2 ≤ A.card := hG.diffuse.card_ge_two A hAat.1 hAat.2.1
  have hB2 : 2 ≤ B.card := hG.diffuse.card_ge_two B hPB hBne
  have hABdisj : Disjoint A B := disjoint_sdiff_self_right
  have hABunion : A ∪ B = toFinset n b := Finset.union_sdiff_of_subset hAb
  have hABsum : maskOf n A + maskOf n B = b := by
    have : maskOf n (A ∪ B) = maskOf n A + maskOf n B := by
      unfold maskOf; exact Finset.sum_union hABdisj
    rw [← this, hABunion, maskOf_toFinset n b hb]
  have hABneq : maskOf n A ≠ maskOf n B := by
    intro heq
    have hEq : A = B := by rw [← toFinset_maskOf n A, ← toFinset_maskOf n B, heq]
    rcases hAat.2.1 with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hABdisj hx (hEq ▸ hx)
  have hpair : ∃ X Y : Finset (Fin n), P X ∧ P Y ∧ 2 ≤ X.card ∧ 2 ≤ Y.card ∧
      X ⊆ toFinset n b ∧ maskOf n X + maskOf n Y = b ∧ maskOf n X < maskOf n Y ∧
      X.card + Y.card = (toFinset n b).card := by
    have hcadd : A.card + B.card = (toFinset n b).card := by
      rw [← Finset.card_union_of_disjoint hABdisj, hABunion]
    rcases lt_or_gt_of_ne hABneq with hlt | hgt
    · exact ⟨A, B, hAat.1, hPB, hA2, hB2, hAb, hABsum, hlt, hcadd⟩
    · exact ⟨B, A, hPB, hAat.1, hB2, hA2, Finset.sdiff_subset, by omega, hgt, by omega⟩
  rcases hpair with ⟨X, Y, hPX, hPY, hX2, hY2, hXb, hXYsum, hXYlt, hXYcard⟩
  let t := maskOf n X
  have ht_lt : t < 2 ^ n := maskOf_lt n X
  have hsub : subN n t b = true := (subN_iff n t b).mpr fun i hi hbi => by
    have : (⟨i, hi⟩ : Fin n) ∈ toFinset n t := mem_toFinset_iff.mpr hbi
    rw [toFinset_maskOf] at this
    exact mem_toFinset_iff.mp (hXb this)
  have hpop_t : popN n t = X.card := by rw [popN_eq_card, toFinset_maskOf]
  have hbt : b - t = maskOf n Y := by omega
  have hres := checkBigSplitsGo_sound n b 1 0 0 hsplits t ht_lt hsub
  simp only [Nat.one_mul, Nat.zero_add, hpop_t, popN_eq_card] at hres
  rcases hres hX2 (by omega) (by omega) with hL | hR
  · exact hexc t ht_lt hL (by rw [toFinset_maskOf]; exact hPX)
  · rw [hbt] at hR
    exact hexc (maskOf n Y) (maskOf_lt n Y) hR (by rw [toFinset_maskOf]; exact hPY)

lemma anyInc1_sound {n r : ℕ} {P : Finset (Fin n) → Prop} (hG : GoodPoset n r P)
    {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} {lo hi : ℕ}
    (hS : StateHolds n P inc excOrb) (hexc : ExcMaskSound n P lo hi)
    {b : ℕ} (hb : b < 2 ^ n) :
    ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ inc) →
      anyInc1 n (2 ^ n - 1) inc excOrb lo hi b l = true → ¬ P (toFinset n b)
  | [], _, h => by simp [anyInc1] at h
  | a :: as, hsub_l, h => by
    unfold anyInc1 at h
    have ha : a ∈ inc := hsub_l a List.mem_cons_self
    have ha_lt := hS.inc_lt a ha
    have hPa := hS.inc_mem a ha
    cases h1 : (disjN n a b && isExc0 n (2 ^ n - 1) inc excOrb lo hi (Nat.add a b))
    · simp only [h1] at h
      cases h2 : (subN n b a && !Nat.beq b a && isExc0 n (2 ^ n - 1) inc excOrb lo hi (Nat.sub a b))
      · simp only [h2] at h
        cases h3 : (subN n a b && !Nat.beq a b && isExc0 n (2 ^ n - 1) inc excOrb lo hi (Nat.sub b a))
        · simp only [h3] at h
          exact anyInc1_sound hG hS hexc hb (fun x hx => hsub_l x (List.mem_cons_of_mem _ hx)) h
        · intro hPb
          simp only [Bool.and_eq_true, nat_sub_def] at h3
          have ⟨hs, hsd, hlt⟩ := subN_sound ha_lt hb h3.1.1
          exact isExc0_sound hG hS hexc hlt h3.2 (hsd ▸ hG.diffuse.sdiff_mem _ _ hPa hPb hs)
      · intro hPb
        simp only [Bool.and_eq_true, nat_sub_def] at h2
        have ⟨hs, hsd, hlt⟩ := subN_sound hb ha_lt h2.1.1
        exact isExc0_sound hG hS hexc hlt h2.2 (hsd ▸ hG.diffuse.sdiff_mem _ _ hPb hPa hs)
    · intro hPb
      simp only [Bool.and_eq_true, nat_add_def] at h1
      have ⟨hd, hu⟩ := disjN_sound h1.1
      have hlt := disjN_add_lt n a b ha_lt hb h1.1
      exact isExc0_sound hG hS hexc hlt h1.2 (hu ▸ hG.diffuse.union_mem _ _ hPa hPb hd)

lemma isExc1_sound {n r : ℕ} {P : Finset (Fin n) → Prop} (hG : GoodPoset n r P)
    {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} {lo hi : ℕ}
    (hS : StateHolds n P inc excOrb) (hexc : ExcMaskSound n P lo hi)
    {b : ℕ} (hb : b < 2 ^ n)
    (h : isExc1 n r (2 ^ n - 1) inc excOrb lo hi b = true) : ¬ P (toFinset n b) := by
  unfold isExc1 at h
  cases h0 : isExc0 n (2 ^ n - 1) inc excOrb lo hi b
  · simp only [h0] at h
    cases h1 : anyInc1 n (2 ^ n - 1) inc excOrb lo hi b inc
    · simp only [h1] at h
      cases hbig : Nat.ble (Nat.add r 1) (popN n b)
      · simp only [hbig] at h; exact Bool.noConfusion h
      · simp only [hbig] at h
        have hlt : r < popN n b := by
          have := Nat.le_of_ble_eq_true hbig; simp only [nat_add_def] at this; omega
        exact checkBig_not_mem hG hexc hb hlt h
    · exact anyInc1_sound hG hS hexc hb (fun _ hx => hx) h1
  · exact isExc0_sound hG hS hexc hb h0

lemma excMaskSound_addLo {n : ℕ} {P : Finset (Fin n) → Prop} {lo hi b : ℕ}
    (hexc : ExcMaskSound n P lo hi) (hnb : ¬ P (toFinset n b)) (hbit : bitAt lo b = false) :
    ExcMaskSound n P (Nat.add lo (Nat.pow 2 b)) hi := by
  intro x hx hbx
  unfold bitAt2 at hbx
  cases h256 : Nat.ble 256 x
  · simp only [h256] at hbx
    rcases bitAt_add_pow_two hbit hbx with rfl | hold
    · exact hnb
    · exact hexc x hx (by unfold bitAt2; simp only [h256]; exact hold)
  · simp only [h256] at hbx
    exact hexc x hx (by unfold bitAt2; simp only [h256]; exact hbx)

lemma excMaskSound_addHi {n : ℕ} {P : Finset (Fin n) → Prop} {lo hi b : ℕ}
    (hexc : ExcMaskSound n P lo hi) (hge : 256 ≤ b) (hnb : ¬ P (toFinset n b))
    (hbit : bitAt hi (Nat.sub b 256) = false) :
    ExcMaskSound n P lo (Nat.add hi (Nat.pow 2 (Nat.sub b 256))) := by
  intro x hx hbx
  unfold bitAt2 at hbx
  cases h256 : Nat.ble 256 x
  · simp only [h256] at hbx
    exact hexc x hx (by unfold bitAt2; simp only [h256]; exact hbx)
  · simp only [h256] at hbx
    have hxge : 256 ≤ x := Nat.le_of_ble_eq_true h256
    rcases bitAt_add_pow_two hbit hbx with heq | hold
    · have hxb : x = b := by simp only [nat_sub_def] at heq; omega
      exact hxb ▸ hnb
    · exact hexc x hx (by unfold bitAt2; simp only [h256]; exact hold)

lemma runAuxCheck_sound {n r : ℕ} {P : Finset (Fin n) → Prop} (hG : GoodPoset n r P)
    {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} (hS : StateHolds n P inc excOrb)
    {lo hi code b : ℕ} (hexc : ExcMaskSound n P lo hi)
    (hchk : runAuxCheck n r (2 ^ n) (2 ^ n - 1) inc excOrb lo hi code = some b) :
    ¬ P (toFinset n b) := by
  unfold runAuxCheck at hchk
  cases hc2 : Nat.ble 1024 code
  · simp only [hc2] at hchk
    cases hc1 : Nat.ble 512 code
    · simp only [hc1] at hchk
      cases hlt : Nat.ble (Nat.add code 1) (2 ^ n)
      · simp only [hlt] at hchk; nomatch hchk
      · simp only [hlt] at hchk
        have hblt : code < 2 ^ n := by
          have := Nat.le_of_ble_eq_true hlt; simp only [nat_add_def] at this; omega
        cases he : isExc0 n (2 ^ n - 1) inc excOrb lo hi code
        · simp only [he] at hchk; nomatch hchk
        · simp only [he, Option.some.injEq] at hchk
          subst hchk
          exact isExc0_sound hG hS hexc hblt he
    · simp only [hc1] at hchk
      cases hlt : Nat.ble (Nat.add (Nat.sub code 512) 1) (2 ^ n)
      · simp only [hlt] at hchk; nomatch hchk
      · simp only [hlt] at hchk
        have hblt : Nat.sub code 512 < 2 ^ n := by
          have := Nat.le_of_ble_eq_true hlt; simp only [nat_add_def] at this; omega
        cases he : anyInc1 n (2 ^ n - 1) inc excOrb lo hi (Nat.sub code 512) inc
        · simp only [he] at hchk; nomatch hchk
        · simp only [he, Option.some.injEq] at hchk
          subst hchk
          exact anyInc1_sound hG hS hexc hblt (fun _ hx => hx) he
  · simp only [hc2] at hchk
    cases hlt : Nat.ble (Nat.add (Nat.sub code 1024) 1) (2 ^ n)
    · simp only [hlt] at hchk; nomatch hchk
    · simp only [hlt] at hchk
      have hblt : Nat.sub code 1024 < 2 ^ n := by
        have := Nat.le_of_ble_eq_true hlt; simp only [nat_add_def] at this; omega
      cases hbig : Nat.ble (Nat.add r 1) (popN n (Nat.sub code 1024))
      · simp only [hbig] at hchk; nomatch hchk
      · simp only [hbig] at hchk
        have hrbig : r < popN n (Nat.sub code 1024) := by
          have := Nat.le_of_ble_eq_true hbig; simp only [nat_add_def] at this; omega
        cases hsp : checkBigSplitsGo lo hi (Nat.sub code 1024) (popN n (Nat.sub code 1024)) n
            (Nat.sub code 1024) 1 0 0
        · simp only [hsp] at hchk; nomatch hchk
        · simp only [hsp, Option.some.injEq] at hchk
          subst hchk
          exact checkBig_not_mem hG hexc hblt hrbig hsp

lemma runAux_sound {n r : ℕ} {P : Finset (Fin n) → Prop} (hG : GoodPoset n r P)
    {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} (hS : StateHolds n P inc excOrb)
    (aux : List ℕ) :
    ∀ lo hi p,
      ExcMaskSound n P lo hi →
      runAux n r (2 ^ n) (2 ^ n - 1) inc excOrb aux lo hi = some p →
      ExcMaskSound n P p.1 p.2 := by
  induction aux with
  | nil =>
    intro lo hi p hexc hrun
    simp only [runAux, Option.some.injEq] at hrun
    subst hrun; exact hexc
  | cons code bs ih =>
    intro lo hi p hexc hrun
    unfold runAux at hrun
    cases hchk : runAuxCheck n r (2 ^ n) (2 ^ n - 1) inc excOrb lo hi code with
    | none => simp only [hchk] at hrun; nomatch hrun
    | some b =>
      simp only [hchk] at hrun
      have hnb := runAuxCheck_sound hG hS hexc hchk
      cases h256 : Nat.ble 256 b
      · simp only [h256] at hrun
        cases hbit : bitAt lo b
        · simp only [hbit] at hrun
          exact ih _ _ p (excMaskSound_addLo hexc hnb hbit) hrun
        · simp only [hbit] at hrun
          exact ih _ _ p hexc hrun
      · simp only [h256] at hrun
        have hge : 256 ≤ b := Nat.le_of_ble_eq_true h256
        cases hbit : bitAt hi (Nat.sub b 256)
        · simp only [hbit] at hrun
          exact ih _ _ p (excMaskSound_addHi hexc hge hnb hbit) hrun
        · simp only [hbit] at hrun
          exact ih _ _ p hexc hrun

lemma checkPermRange_sound {n perm : ℕ} : ∀ k, checkPermRange n perm k = true →
    ∀ i < k, getNib perm i < n
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    unfold checkPermRange at h
    cases hle : Nat.ble (Nat.add (getNib perm k) 1) n
    · simp only [hle] at h; exact Bool.noConfusion h
    · simp only [hle] at h
      have hlt : getNib perm k < n := by
        have := Nat.le_of_ble_eq_true hle; simp only [nat_add_def] at this; omega
      by_cases hik : i = k
      · exact hik ▸ hlt
      · exact checkPermRange_sound k h i (by omega)

lemma permHas_sound {perm v : ℕ} : ∀ k, permHas perm v k = true →
    ∃ i < k, getNib perm i = v
  | 0, h => by simp [permHas] at h
  | k + 1, h => by
    unfold permHas at h
    cases heq : Nat.beq (getNib perm k) v
    · simp only [heq] at h
      rcases permHas_sound k h with ⟨i, hi, hget⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hget⟩
    · simp only [nat_beq_true] at heq
      exact ⟨k, Nat.lt_succ_self k, heq⟩

lemma checkPermSurj_sound {n perm : ℕ} : ∀ k, checkPermSurj n perm k = true →
    ∀ v < k, ∃ i < n, getNib perm i = v
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | k + 1, h, v, hv => by
    unfold checkPermSurj at h
    cases hh : permHas perm k n
    · simp only [hh] at h; exact Bool.noConfusion h
    · simp only [hh] at h
      by_cases hvk : v = k
      · exact hvk ▸ permHas_sound n hh
      · exact checkPermSurj_sound k h v (by omega)

lemma checkSegsInner_sound {n r full : ℕ} {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} {lo hi : ℕ}
    {perm : ℕ} (f : Fin n → Fin n) (hf : ∀ i : Fin n, (f i).1 = getNib perm i.1)
    (hinj : Function.Injective f) :
    ∀ rem j mask len,
      j + rem ≤ n →
      (∀ t, t < len → j - len + t < n) →
      len ≤ j →
      mask = (((List.finRange n).take j).drop (j - len)).toFinset.sum (fun i => 2 ^ (f i).1) →
      checkSegsInner n r full inc excOrb lo hi perm j mask len rem = true →
      ∀ k, 1 ≤ k → k ≤ rem → 2 ≤ len + k → len + k < n →
        isExc1 n r full inc excOrb lo hi
          ((((List.finRange n).take (j + k)).drop (j - len)).toFinset.sum (fun i => 2 ^ (f i).1)) = true
  | 0, _, _, _, _, _, _, _, _, k, hk1, hk2, _, _ => by omega
  | rem + 1, j, mask, len, hjrem, hbounds, hlenj, hmask, hchk, k, hk1, hk2, hlen2, hlenn => by
    unfold checkSegsInner at hchk
    simp only [nat_add_def, nat_pow_def] at hchk
    have hj_lt : j < n := by omega
    have hstep_set : (((List.finRange n).take (j + 1)).drop (j - len)).toFinset =
        insert ⟨j, hj_lt⟩ ((((List.finRange n).take j).drop (j - len)).toFinset) := by
      ext x
      simp only [Finset.mem_insert, List.mem_toFinset]
      have hmem_seg : ∀ m (hm : m ≤ n),
          x ∈ ((List.finRange n).take m).drop (j - len) ↔ j - len ≤ x.1 ∧ x.1 < m := by
        intro m hm
        constructor
        · intro hx
          rcases List.getElem_of_mem hx with ⟨t, ht, hget⟩
          rw [List.length_drop, List.length_take, List.length_finRange, Nat.min_eq_left hm] at ht
          rw [List.getElem_drop, List.getElem_take, List.getElem_finRange] at hget
          have hxval : x.1 = j - len + t := by simpa using congrArg Fin.val hget.symm
          omega
        · rintro ⟨h1, h2⟩
          have ht : x.1 - (j - len) < (((List.finRange n).take m).drop (j - len)).length := by
            rw [List.length_drop, List.length_take, List.length_finRange, Nat.min_eq_left hm]; omega
          have hget : (((List.finRange n).take m).drop (j - len))[x.1 - (j - len)]'ht = x := by
            rw [List.getElem_drop, List.getElem_take, List.getElem_finRange]
            apply Fin.ext; simp; omega
          rw [← hget]
          exact List.getElem_mem ht
      rw [hmem_seg (j + 1) (by omega), hmem_seg j (by omega)]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hxj : x.1 = j
        · exact Or.inl (Fin.ext hxj)
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.sub_le j len, Nat.lt_succ_self j⟩
        · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
    have hj_not : (⟨j, hj_lt⟩ : Fin n) ∉ (((List.finRange n).take j).drop (j - len)).toFinset := by
      intro hmem
      rw [List.mem_toFinset] at hmem
      rcases List.getElem_of_mem hmem with ⟨t, ht, hget⟩
      have ht' : t < j - (j - len) := by
        rwa [List.length_drop, List.length_take, List.length_finRange,
          Nat.min_eq_left (by omega)] at ht
      rw [List.getElem_drop, List.getElem_take, List.getElem_finRange] at hget
      have hval : j - len + t = j := congrArg Fin.val hget
      omega
    have hmask' : mask + 2 ^ getNib perm j =
        (((List.finRange n).take (j + 1)).drop (j - len)).toFinset.sum (fun i => 2 ^ (f i).1) := by
      rw [hstep_set, Finset.sum_insert hj_not, ← hmask, hf ⟨j, hj_lt⟩, Nat.add_comm]
    rcases eq_or_lt_of_le hk1 with rfl | hkgt
    · rw [← hmask']
      have hc : (Nat.ble 2 (len + 1) && Nat.ble (len + 1 + 1) n) = true := by
        simp only [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le hlen2, Nat.ble_eq_true_of_le (by omega)⟩
      simp only [hc] at hchk
      cases he : isExc1 n r full inc excOrb lo hi (mask + 2 ^ getNib perm j)
      · simp only [he] at hchk; exact Bool.noConfusion hchk
      · exact rfl
    · have hnext : checkSegsInner n r full inc excOrb lo hi perm (j + 1)
          (mask + 2 ^ getNib perm j) (len + 1) rem = true := by
        cases hc : (Nat.ble 2 (len + 1) && Nat.ble (len + 1 + 1) n)
        · rwa [hc] at hchk
        · simp only [hc] at hchk
          cases he : isExc1 n r full inc excOrb lo hi (mask + 2 ^ getNib perm j)
          · simp only [he] at hchk; exact Bool.noConfusion hchk
          · rwa [he] at hchk
      have hj1sub : j + 1 - (len + 1) = j - len := by omega
      have ih := checkSegsInner_sound f hf hinj rem (j + 1) (mask + 2 ^ getNib perm j) (len + 1)
        (by omega) (fun t ht => by omega) (by omega)
        (by rw [hj1sub]; exact hmask') hnext (k - 1) (by omega) (by omega) (by omega) (by omega)
      have heq1 : j + 1 + (k - 1) = j + k := by omega
      rw [heq1, hj1sub] at ih
      exact ih

lemma checkSegsOuter_sound {n r full : ℕ} {inc : List ℕ} {excOrb : List (ℕ × List ℕ)} {lo hiM : ℕ}
    {perm : ℕ} (f : Fin n → Fin n) (hf : ∀ i : Fin n, (f i).1 = getNib perm i.1)
    (hinj : Function.Injective f) :
    ∀ rem, rem ≤ n →
      checkSegsOuter n r full inc excOrb lo hiM perm rem = true →
      ∀ i j, n - rem ≤ i → i < j → j ≤ n → 2 ≤ j - i → j - i < n →
        isExc1 n r full inc excOrb lo hiM
          ((((List.finRange n).take j).drop i).toFinset.sum (fun t => 2 ^ (f t).1)) = true
  | 0, _, _, i, j, hli, hij, hj, _, _ => by omega
  | rem + 1, hrem, hchk, i, j, hli, hij, hj, h2, hlt => by
    unfold checkSegsOuter at hchk
    simp only [nat_sub_def, nat_add_def] at hchk
    cases hin : checkSegsInner n r full inc excOrb lo hiM perm (n - (rem + 1)) 0 0 (rem + 1)
    · simp only [hin] at hchk; exact Bool.noConfusion hchk
    · simp only [hin] at hchk
      by_cases hieq : i = n - (rem + 1)
      · subst hieq
        have h0 : (((List.finRange n).take (n - (rem + 1))).drop (n - (rem + 1))).toFinset = ∅ := by
          ext x
          simp only [List.mem_toFinset, Finset.notMem_empty, iff_false]
          intro hx
          rcases List.getElem_of_mem hx with ⟨t, ht, _⟩
          rw [List.length_drop, List.length_take, List.length_finRange, Nat.min_eq_left (by omega)] at ht
          omega
        have hres := checkSegsInner_sound f hf hinj (rem + 1) (n - (rem + 1)) 0 0
          (by omega) (fun _ ht => by omega) (Nat.zero_le _)
          (by rw [Nat.sub_zero, h0, Finset.sum_empty]) hin
          (j - (n - (rem + 1))) (by omega) (by omega) (by omega) (by omega)
        have hj_eq : n - (rem + 1) + (j - (n - (rem + 1))) = j := by omega
        rw [hj_eq, Nat.sub_zero] at hres
        exact hres
      · exact checkSegsOuter_sound f hf hinj rem (by omega) hchk i j (by omega) hij hj h2 hlt

lemma checkCert_sound {n r : ℕ} (hn : n < 16) :
    ∀ (cert : Cert) (P : Finset (Fin n) → Prop) (inc : List ℕ) (excOrb : List (ℕ × List ℕ)),
      GoodPoset n r P →
      StateHolds n P inc excOrb →
      checkCert n r (2 ^ n) (2 ^ n - 1) inc excOrb cert = true →
      PosetSeq n P
  | .C aux x, P, inc, excOrb, hG, hS, hchk => by
    unfold checkCert at hchk
    cases hx_el : elemNat x inc
    · simp only [hx_el] at hchk; exact Bool.noConfusion hchk
    · simp only [hx_el] at hchk
      have hx_mem : x ∈ inc := elemNat_iff.mp hx_el
      cases hrun : runAux n r (2 ^ n) (2 ^ n - 1) inc excOrb aux 0 0 with
      | none => simp only [hrun] at hchk; exact Bool.noConfusion hchk
      | some p =>
        simp only [hrun] at hchk
        have hexc := runAux_sound hG hS aux 0 0 p (fun _ _ hb => by rw [bitAt2_zero] at hb; exact Bool.noConfusion hb) hrun
        have hnot := isExc1_sound hG hS hexc (hS.inc_lt x hx_mem) hchk
        exact absurd (hS.inc_mem x hx_mem) hnot
  | .S aux perm, P, inc, excOrb, hG, hS, hchk => by
    unfold checkCert at hchk
    cases hrange : checkPermRange n perm n
    · simp only [hrange] at hchk; exact Bool.noConfusion hchk
    · simp only [hrange] at hchk
      cases hsurj : checkPermSurj n perm n
      · simp only [hsurj] at hchk; exact Bool.noConfusion hchk
      · simp only [hsurj] at hchk
        cases hrun : runAux n r (2 ^ n) (2 ^ n - 1) inc excOrb aux 0 0 with
        | none => simp only [hrun] at hchk; exact Bool.noConfusion hchk
        | some p =>
          simp only [hrun] at hchk
          have hexc := runAux_sound hG hS aux 0 0 p (fun _ _ hb => by rw [bitAt2_zero] at hb; exact Bool.noConfusion hb) hrun
          let f : Fin n → Fin n := fun i => ⟨getNib perm i.1, checkPermRange_sound n hrange i.1 i.2⟩
          have hf_surj : Function.Surjective f := fun v => by
            rcases checkPermSurj_sound n hsurj v.1 v.2 with ⟨i, hi, heq⟩
            exact ⟨⟨i, hi⟩, Fin.ext heq⟩
          have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
          refine ⟨(List.finRange n).map f, (List.nodup_finRange n).map hf_inj, ?_, ?_⟩
          · intro x
            rcases hf_surj x with ⟨i, rfl⟩
            exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
          · intro i j hij hj hPseg
            rw [List.length_map, List.length_finRange] at hj ⊢
            have hseg_eq : SegFinset ((List.finRange n).map f) i j =
                (((List.finRange n).take j).drop i).toFinset.map ⟨f, hf_inj⟩ := by
              unfold SegFinset
              rw [← List.map_take, ← List.map_drop]
              ext y
              simp only [List.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk, List.mem_map]
            have hcard : (SegFinset ((List.finRange n).map f) i j).card = j - i := by
              unfold SegFinset
              have hnd : ((((List.finRange n).map f).take j).drop i).Nodup :=
                (((List.nodup_finRange n).map hf_inj).take).drop
              rw [List.toFinset_card_of_nodup hnd, List.length_drop, List.length_take,
                List.length_map, List.length_finRange, Nat.min_eq_left hj]
            have hne : (SegFinset ((List.finRange n).map f) i j).Nonempty :=
              Finset.card_pos.mp (by omega)
            have h2 : 2 ≤ j - i := by
              have := hG.diffuse.card_ge_two _ hPseg hne
              omega
            by_cases hfull : j - i = n
            · omega
            · have hlt : j - i < n := by omega
              have he1 := checkSegsOuter_sound f (fun _ => rfl) hf_inj n (le_refl n) hchk
                i j (by omega) hij hj h2 hlt
              have hmask_eq : (((List.finRange n).take j).drop i).toFinset.sum (fun t => 2 ^ (f t).1) =
                  maskOf n (SegFinset ((List.finRange n).map f) i j) := by
                rw [hseg_eq, maskOf, Finset.sum_map]; rfl
              rw [hmask_eq] at he1
              have hnot := isExc1_sound hG hS hexc (maskOf_lt n _) he1
              rw [toFinset_maskOf] at hnot
              exact absurd hPseg hnot
  | .B col s sig der yes no, P, inc, excOrb, hG, hS, hchk => by
    unfold checkCert at hchk
    cases hs_ble : Nat.ble (Nat.add s 1) (2 ^ n)
    · simp only [hs_ble] at hchk; exact Bool.noConfusion hchk
    · simp only [hs_ble] at hchk
      have hs_lt : s < 2 ^ n := by
        have := Nat.le_of_ble_eq_true hs_ble; simp only [nat_add_def] at this; omega
      cases hsig_b : Nat.beq (colSig n col s) sig
      · simp only [hsig_b] at hchk; exact Bool.noConfusion hchk
      · simp only [hsig_b] at hchk
        have hsig_eq : colSig n col s = sig := nat_beq_true.mp hsig_b
        cases hval : validColGo col inc excOrb n
        · simp only [hval] at hchk; exact Bool.noConfusion hchk
        · simp only [hval] at hchk
          cases hder : runDer n (2 ^ n) der (s :: inc) with
          | none => simp only [hder] at hchk; exact Bool.noConfusion hchk
          | some inc' =>
            simp only [hder] at hchk
            cases hyes : checkCert n r (2 ^ n) (2 ^ n - 1) inc' excOrb yes
            · simp only [hyes] at hchk; exact Bool.noConfusion hchk
            · simp only [hyes] at hchk
              by_cases horb : ∃ b < 2 ^ n, colSig n col b = colSig n col s ∧ P (toFinset n b)
              · rcases horb with ⟨b, hb_lt, hsig, hPb⟩
                have hsame : SameColOrbit n col (toFinset n s) (toFinset n b) :=
                  (colSig_eq_iff_sameColOrbit hn).mp hsig.symm
                rcases exists_col_perm_of_sameColOrbit hsame with ⟨σ, hσ_col, hσ_map⟩
                let P' : Finset (Fin n) → Prop := fun A => P (A.map σ.toEmbedding)
                have hG' : GoodPoset n r P' := {
                  diffuse := isDiffuse_comap_equiv hG.diffuse σ
                  not_univ := by
                    intro h
                    have huniv : (Finset.univ : Finset (Fin n)).map σ.toEmbedding = Finset.univ := by
                      ext x; simp
                    exact hG.not_univ (huniv ▸ h)
                  atom_le := fun A ⟨hPA, hAne, hAmin⟩ => by
                    have hat : IsAtom P (A.map σ.toEmbedding) := by
                      refine ⟨hPA, hAne.map, fun B hPB hBne hBA => ?_⟩
                      let B' := B.map σ.symm.toEmbedding
                      have hB'map : B'.map σ.toEmbedding = B := by ext x; simp [B']
                      have hB'sub : B' ⊆ A := Finset.map_subset_map.mp (hB'map.symm ▸ hBA)
                      have hPB' : P' B' := by show P (B'.map σ.toEmbedding); rw [hB'map]; exact hPB
                      have hB'eq : B' = A := hAmin B' hPB' hBne.map hB'sub
                      rw [← hB'map, hB'eq]
                    have := hG.atom_le _ hat
                    simpa using this
                }
                have hvalid := validColGo_sound hval
                have hP'inc : ∀ m ∈ s :: inc, P' (toFinset n m) := by
                  intro m hm
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · show P ((toFinset n m).map σ.toEmbedding)
                    rw [hσ_map]; exact hPb
                  · have hfix : (toFinset n m).map σ.toEmbedding = toFinset n m := by
                      ext y
                      simp only [Finset.mem_map, mem_toFinset_iff, Equiv.coe_toEmbedding]
                      constructor
                      · rintro ⟨x, hx, rfl⟩
                        have heq := (hvalid x.1 x.2 (σ x).1 (σ x).2 (hσ_col x).symm).1 m hm'
                        exact heq ▸ hx
                      · intro hy
                        refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
                        have hcol_sym : getNib col (σ.symm y).1 = getNib col y.1 := by
                          have := hσ_col (σ.symm y); simpa using this.symm
                        have heq := (hvalid (σ.symm y).1 (σ.symm y).2 y.1 y.2 hcol_sym).1 m hm'
                        exact heq.symm ▸ hy
                    show P ((toFinset n m).map σ.toEmbedding)
                    rw [hfix]; exact hS.inc_mem m hm'
                have hlt_s : ∀ m ∈ s :: inc, m < 2 ^ n := by
                  intro m hm
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · exact hs_lt
                  · exact hS.inc_lt m hm'
                have hclose := runDer_sound hG'.diffuse der (s :: inc) inc' hlt_s hP'inc hder
                have hS' : StateHolds n P' inc' excOrb := {
                  inc_lt := hclose.1
                  inc_mem := hclose.2
                  excOrb_not := fun p hp sig' hsig' b' hb' hcs' hP'b' => by
                    let Bmap := (toFinset n b').map σ.toEmbedding
                    have hsame_p : SameColOrbit n p.1 (toFinset n b') Bmap := by
                      intro c
                      have hcol_p : ∀ i : Fin n, getNib p.1 (σ i).1 = getNib p.1 i.1 := fun i =>
                        (hvalid (σ i).1 (σ i).2 i.1 i.2 (hσ_col i)).2 p hp
                      have hfilt : Bmap.filter (fun i => getNib p.1 i.1 = c) =
                          ((toFinset n b').filter (fun i => getNib p.1 i.1 = c)).map σ.toEmbedding := by
                        ext y
                        simp only [Bmap, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
                        constructor
                        · rintro ⟨⟨x, hx, rfl⟩, hc⟩
                          exact ⟨x, ⟨hx, (hcol_p x).symm.trans hc⟩, rfl⟩
                        · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
                          exact ⟨⟨x, hx, rfl⟩, (hcol_p x).trans hc⟩
                      rw [hfilt, Finset.card_map]
                    have hsig_map : colSig n p.1 (maskOf n Bmap) = sig' := by
                      rw [← hcs']
                      exact ((colSig_eq_iff_sameColOrbit hn).mpr
                        (by rw [toFinset_maskOf]; exact hsame_p)).symm
                    exact hS.excOrb_not p hp sig' hsig' (maskOf n Bmap) (maskOf_lt n Bmap) hsig_map
                      (by rw [toFinset_maskOf]; exact hP'b')
                }
                exact posetSeq_of_equiv σ (checkCert_sound hn yes P' inc' excOrb hG' hS' hyes)
              · push Not at horb
                cases excOrb with
                | nil =>
                  have hS' : StateHolds n P inc [(col, [sig])] := {
                    inc_lt := hS.inc_lt
                    inc_mem := hS.inc_mem
                    excOrb_not := fun p hp sig' hsig' b hb hcs => by
                      simp only [List.mem_singleton] at hp
                      subst hp
                      simp only [List.mem_singleton] at hsig'
                      subst hsig'
                      exact horb b hb (hcs.trans hsig_eq.symm)
                  }
                  exact checkCert_sound hn no P inc _ hG hS' hchk
                | cons hd rest =>
                  rcases hd with ⟨c, sigs⟩
                  dsimp only at hchk
                  cases hcc : Nat.beq c col
                  · simp only [hcc] at hchk
                    have hS' : StateHolds n P inc ((col, [sig]) :: (c, sigs) :: rest) := {
                      inc_lt := hS.inc_lt
                      inc_mem := hS.inc_mem
                      excOrb_not := fun p hp sig' hsig' b hb hcs => by
                        rcases List.mem_cons.mp hp with rfl | hp'
                        · simp only [List.mem_singleton] at hsig'
                          subst hsig'
                          exact horb b hb (hcs.trans hsig_eq.symm)
                        · exact hS.excOrb_not p hp' sig' hsig' b hb hcs
                    }
                    exact checkCert_sound hn no P inc _ hG hS' hchk
                  · simp only [hcc] at hchk
                    have hceq : c = col := nat_beq_true.mp hcc
                    have hS' : StateHolds n P inc ((c, sig :: sigs) :: rest) := {
                      inc_lt := hS.inc_lt
                      inc_mem := hS.inc_mem
                      excOrb_not := fun p hp sig' hsig' b hb hcs => by
                        rcases List.mem_cons.mp hp with rfl | hp'
                        · rcases List.mem_cons.mp hsig' with rfl | hsig''
                          · exact horb b hb (by rw [hceq] at hcs; exact hcs.trans hsig_eq.symm)
                          · exact hS.excOrb_not (c, sigs) List.mem_cons_self sig' hsig'' b hb hcs
                        · exact hS.excOrb_not p (List.mem_cons_of_mem _ hp') sig' hsig' b hb hcs
                    }
                    exact checkCert_sound hn no P inc _ hG hS' hchk

/-! ### Initial state normalization for max atom size `r ∈ [3, n - 1]` -/

def initCol (n r : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i => acc + (if i < r then 0 else 1) * 16 ^ i) 0

def initExcOrb (n r : ℕ) : List (ℕ × List ℕ) :=
  [(initCol n r, ((List.range r).drop 2).map (fun k => colSig n (initCol n r) (2 ^ k - 1)))]

lemma initCol_getNib (n r : ℕ) (_hr : r ≤ n) (i : ℕ) (hi : i < n) :
    getNib (initCol n r) i = if i < r then 0 else 1 := by
  have hsum : ∀ m, (List.range m).foldl
      (fun acc j => acc + (if j < r then 0 else 1) * 16 ^ j) 0 =
      ∑ j ∈ Finset.range m, (if j < r then 0 else 1) * 16 ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]
  unfold initCol
  rw [hsum n]
  have hdig : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ j, f j < 16) → ∀ j < m,
      getNib (∑ t ∈ Finset.range m, f t * 16 ^ t) j = f j := by
    intro m f hf
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      by_cases hjm : j = m
      · subst hjm
        have hlt : ∑ t ∈ Finset.range j, f t * 16 ^ t < 16 ^ j := by
          clear ih
          induction j with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, Nat.pow_succ]
            have hfk : f k * 16 ^ k ≤ 15 * 16 ^ k := Nat.mul_le_mul_right _ (by have := hf k; omega)
            omega
        unfold getNib
        simp only [nat_mod_def, nat_div_def, nat_pow_def]
        rw [Finset.sum_range_succ, Nat.add_comm, Nat.mul_comm (f j) (16 ^ j),
          Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 16)),
          Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mod_eq_of_lt (hf j)]
      · have hjm' : j < m := by omega
        unfold getNib
        simp only [nat_mod_def, nat_div_def, nat_pow_def]
        rw [Finset.sum_range_succ]
        have hdvd : 16 ^ (j + 1) ∣ f m * 16 ^ m := by
          have : 16 ^ (j + 1) ∣ 16 ^ m := Nat.pow_dvd_pow 16 (by omega)
          exact dvd_mul_of_dvd_right this _
        rcases hdvd with ⟨q, hq⟩
        rw [hq]
        have hmul : 16 ^ (j + 1) * q = (16 * q) * 16 ^ j := by
          rw [Nat.pow_succ]; ring
        rw [hmul, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
        exact ih j hjm'
  exact hdig n (fun j => if j < r then 0 else 1) (fun j => by split_ifs <;> omega) i hi

lemma posetSeq_of_maxAtom_cert {n r : ℕ} (hn : n < 16) (hr3 : 3 ≤ r) (hrn : r < n)
    (cert : Cert)
    (hcert : checkCert n r (2 ^ n) (2 ^ n - 1) [2 ^ r - 1] (initExcOrb n r) cert = true)
    (P : Finset (Fin n) → Prop) (hG : GoodPoset n r P)
    (A : Finset (Fin n)) (hA : IsAtom P A) (hAc : A.card = r) :
    PosetSeq n P := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter (fun i => i.1 < r)
  have hRc : R.card = r := by
    have hbij : R = (Finset.range r).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hrn⟩) := by
      ext i
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, rfl⟩
      · rintro ⟨x, hx, hxi⟩; rw [← hxi]; exact Finset.mem_range.mp hx
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; apply Subtype.ext; simpa using congrArg Fin.val h
  have hcomp : (Finset.univ \ R).card = (Finset.univ \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) R
    have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) A
    simp only [Finset.univ_inter, hRc, hAc] at h1 h2
    omega
  let e1 : {x : Fin n // x ∈ R} ≃ {x : Fin n // x ∈ A} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hRc, hAc])
  let e2 : {x : Fin n // x ∈ Finset.univ \ R} ≃ {x : Fin n // x ∈ Finset.univ \ A} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcomp])
  let fwd (x : Fin n) : Fin n :=
    if hx : x ∈ R then (e1 ⟨x, hx⟩).1
    else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
  let bwd (y : Fin n) : Fin n :=
    if hy : y ∈ A then (e1.symm ⟨y, hy⟩).1
    else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
  have hfwd_mem : ∀ x, fwd x ∈ A ↔ x ∈ R := by
    intro x; by_cases hx : x ∈ R
    · simp [fwd, hx, (e1 ⟨x, hx⟩).2]
    · simp [fwd, hx, (Finset.mem_sdiff.mp (e2 _).2).2]
  have hbwd_mem : ∀ y, bwd y ∈ R ↔ y ∈ A := by
    intro y; by_cases hy : y ∈ A
    · simp [bwd, hy, (e1.symm ⟨y, hy⟩).2]
    · simp [bwd, hy, (Finset.mem_sdiff.mp (e2.symm _).2).2]
  let σ : Equiv.Perm (Fin n) := {
    toFun := fwd
    invFun := bwd
    left_inv := fun x => by
      by_cases hx : x ∈ R
      · simp only [bwd, fwd, dif_pos hx, dif_pos (e1 ⟨x, hx⟩).2]
        exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, hx⟩)
      · have hnotA : (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ A :=
          (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
        simp only [bwd, fwd, dif_neg hx, dif_neg hnotA]
        exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)
    right_inv := fun y => by
      by_cases hy : y ∈ A
      · simp only [fwd, bwd, dif_pos hy, dif_pos (e1.symm ⟨y, hy⟩).2]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
      · have hnotR : (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∉ R :=
          (Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
        simp only [fwd, bwd, dif_neg hy, dif_neg hnotR]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩)
  }
  have hRmap : R.map σ.toEmbedding = A := by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hfwd_mem x).mpr hx
    · intro hy; exact ⟨bwd y, (hbwd_mem y).mpr hy, σ.apply_symm_apply y⟩
  let P' : Finset (Fin n) → Prop := fun X => P (X.map σ.toEmbedding)
  have hG' : GoodPoset n r P' := {
    diffuse := isDiffuse_comap_equiv hG.diffuse σ
    not_univ := by
      intro h
      have hu : (Finset.univ : Finset (Fin n)).map σ.toEmbedding = Finset.univ := by ext x; simp
      exact hG.not_univ (hu ▸ h)
    atom_le := fun X ⟨hPX, hXne, hXmin⟩ => by
      have hat : IsAtom P (X.map σ.toEmbedding) := by
        refine ⟨hPX, hXne.map, fun B hPB hBne hBX => ?_⟩
        let B' := B.map σ.symm.toEmbedding
        have hB'map : B'.map σ.toEmbedding = B := by ext x; simp [B']
        have hB'sub : B' ⊆ X := Finset.map_subset_map.mp (hB'map.symm ▸ hBX)
        have hPB' : P' B' := by show P (B'.map σ.toEmbedding); rw [hB'map]; exact hPB
        have hB'eq : B' = X := hXmin B' hPB' hBne.map hB'sub
        rw [← hB'map, hB'eq]
      simpa using hG.atom_le _ hat
  }
  have hR_atom : IsAtom P' R := by
    refine ⟨by show P (R.map σ.toEmbedding); rw [hRmap]; exact hA.1, ?_, fun B hPB hBne hBR => ?_⟩
    · rw [← Finset.card_pos, hRc]; omega
    · have hBmap : B.map σ.toEmbedding = A := hA.2.2 _ hPB hBne.map (hRmap ▸ Finset.map_subset_map.mpr hBR)
      rw [← hRmap] at hBmap
      exact Finset.map_injective σ.toEmbedding hBmap
  have htoF : ∀ k ≤ n, toFinset n (2 ^ k - 1) = Finset.univ.filter (fun i : Fin n => i.1 < k) := by
    intro k hk
    ext i
    simp only [mem_toFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and, bitAt,
      nat_beq_true, nat_pow_def, nat_div_def, nat_mod_def]
    by_cases hik : i.1 < k
    · simp only [hik, iff_true]
      have h1 : (2 ^ k - 1) / 2 ^ i.1 = 2 ^ (k - i.1) - 1 := by
        have hpow : 2 ^ k = 2 ^ i.1 * 2 ^ (k - i.1) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hik)]
        have hp : 0 < 2 ^ i.1 := by positivity
        have hpos : 0 < 2 ^ (k - i.1) := by positivity
        rw [hpow]
        have hmul : 2 ^ i.1 * 2 ^ (k - i.1) - 1 = 2 ^ i.1 * (2 ^ (k - i.1) - 1) + (2 ^ i.1 - 1) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : 2 ^ i.1 ≤ 2 ^ i.1 * 2 ^ (k - i.1) := Nat.le_mul_of_pos_right _ hpos
          omega
        rw [hmul, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [h1]
      obtain ⟨t, ht⟩ : ∃ t, k - i.1 = t + 1 := ⟨k - i.1 - 1, by omega⟩
      rw [ht, Nat.pow_succ]
      have : 0 < 2 ^ t := by positivity
      omega
    · simp only [hik, iff_false]
      have hlt : 2 ^ k - 1 < 2 ^ i.1 := by
        calc 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (by positivity) (by omega)
          _ ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt hlt]
      simp
  have hS' : StateHolds n P' [2 ^ r - 1] (initExcOrb n r) := {
    inc_lt := fun m hm => by
      simp only [List.mem_singleton] at hm
      subst hm
      calc 2 ^ r - 1 < 2 ^ r := Nat.sub_lt (by positivity) (by omega)
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hrn)
    inc_mem := fun m hm => by
      simp only [List.mem_singleton] at hm
      subst hm
      rw [htoF r (Nat.le_of_lt hrn)]
      exact hR_atom.1
    excOrb_not := fun p hp sig hsig b hb hcs hPb => by
      simp only [initExcOrb, List.mem_singleton] at hp
      subst hp
      simp only [List.mem_map] at hsig
      rcases hsig with ⟨k, hk, rfl⟩
      have hk_range : 2 ≤ k ∧ k < r := by
        have h1 : k ∈ List.range r := List.mem_of_mem_drop hk
        have h2 := List.mem_range.mp h1
        rcases List.getElem_of_mem hk with ⟨t, ht, hget⟩
        rw [List.getElem_drop, List.getElem_range] at hget
        omega
      have hsame : SameColOrbit n (initCol n r) (toFinset n b) (toFinset n (2 ^ k - 1)) :=
        (colSig_eq_iff_sameColOrbit hn).mp hcs
      have hc1 : ((toFinset n b).filter (fun i => getNib (initCol n r) i.1 = 1)).card = 0 := by
        rw [hsame 1, htoF k (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [initCol_getNib n r (Nat.le_of_lt hrn) i.1 i.2]
        have : i.1 < r := by omega
        simp [this]
      have hb_sub : toFinset n b ⊆ R := by
        intro i hi
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hmem1 : i ∈ (toFinset n b).filter (fun j => getNib (initCol n r) j.1 = 1) := by
          rw [Finset.mem_filter]
          refine ⟨hi, ?_⟩
          rw [initCol_getNib n r (Nat.le_of_lt hrn) i.1 i.2]
          simp [hge]
        have := Finset.card_pos.mpr ⟨i, hmem1⟩
        omega
      have hc0 : ((toFinset n b).filter (fun i => getNib (initCol n r) i.1 = 0)).card = k := by
        rw [hsame 0, htoF k (by omega)]
        have hfilt : (Finset.univ.filter (fun i : Fin n => i.1 < k)).filter
            (fun i => getNib (initCol n r) i.1 = 0) =
            Finset.univ.filter (fun i : Fin n => i.1 < k) := by
          rw [Finset.filter_eq_self]
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [initCol_getNib n r (Nat.le_of_lt hrn) i.1 i.2]
          have : i.1 < r := by omega
          simp [this]
        rw [hfilt]
        have hbij : Finset.univ.filter (fun i : Fin n => i.1 < k) =
            (Finset.range k).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, rfl⟩
          · rintro ⟨x, hx, hxi⟩; rw [← hxi]; exact Finset.mem_range.mp hx
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro x y h; apply Subtype.ext; simpa using congrArg Fin.val h
      have hb_card : (toFinset n b).card = k := by
        have hfilt : (toFinset n b).filter (fun i => getNib (initCol n r) i.1 = 0) = toFinset n b := by
          rw [Finset.filter_eq_self]
          intro i hi
          have hir : i.1 < r := (Finset.mem_filter.mp (hb_sub hi)).2
          rw [initCol_getNib n r (Nat.le_of_lt hrn) i.1 i.2]
          simp [hir]
        rw [← hfilt, hc0]
      have hb_ne : (toFinset n b).Nonempty := Finset.card_pos.mp (by omega)
      have hb_eq : toFinset n b = R := hR_atom.2.2 _ hPb hb_ne hb_sub
      have := congrArg Finset.card hb_eq
      omega
  }
  exact posetSeq_of_equiv σ (checkCert_sound hn cert P' _ _ hG' hS' hcert)

/-! ## Section 4: Verified orbit-branching certificates for `n = 4..7`, `r = 3..n-1` -/

section Certs
open Cert

private def c_4_3_1 : Cert := (B 4096 10 17 [] (S [] 4656) (S [] 8976))
private lemma h_4_3_1 : checkCert 4 3 16 15 [7] [(4096,[2])] c_4_3_1 = true := by decide +kernel
private lemma hcert_4_3 : checkCert 4 3 (2 ^ 4) (2 ^ 4 - 1) [2 ^ 3 - 1] (initExcOrb 4 3) c_4_3_1 = true :=
  h_4_3_1

private def c_5_3_1 : Cert := (B 69632 9 17 [] (B 205072 29 4369 [20] (S [] 205120) (S [12,10,6] 205120)) (S [12,10,6] 270640))
private lemma h_5_3_1 : checkCert 5 3 32 31 [7] [(69632,[2])] c_5_3_1 = true := by decide +kernel
private lemma hcert_5_3 : checkCert 5 3 (2 ^ 5) (2 ^ 5 - 1) [2 ^ 3 - 1] (initExcOrb 5 3) c_5_3_1 = true :=
  h_5_3_1

private def c_5_4_1 : Cert := (B 65536 22 18 [] (B 131344 24 257 [] (S [] 143680) (S [] 148240)) (B 65536 20 17 [] (S [] 144400) (S [] 213520)))
private lemma h_5_4_1 : checkCert 5 4 32 31 [15] [(65536,[2,3])] c_5_4_1 = true := by decide +kernel
private lemma hcert_5_4 : checkCert 5 4 (2 ^ 5) (2 ^ 5 - 1) [2 ^ 4 - 1] (initExcOrb 5 4) c_5_4_1 = true :=
  h_5_4_1

private def c_6_3_1 : Cert := (B 1118208 9 17 [] (B 3350800 20 4112 [29] (B 5517840 62 1118480 [42] (S [] 2438145) (S [12,10,6] 4399440)) (B 3350800 44 4368 [] (S [24,18,10] 1389600) (S [12,10,6,24,20,28,18,26,22,14] 5448720))) (B 1118208 52 33 [] (S [18,17,3,12,10,6] 3297600) (B 1118208 31 35 [24] (S [12,10,6] 4530960) (S [12,10,6,38,20,28,18,26,22,14,36] 5514000))))
private lemma h_6_3_1 : checkCert 6 3 64 63 [7] [(1118208,[2])] c_6_3_1 = true := by decide +kernel
private lemma hcert_6_3 : checkCert 6 3 (2 ^ 6) (2 ^ 6 - 1) [2 ^ 3 - 1] (initExcOrb 6 3) c_6_3_1 = true :=
  h_6_3_1

private def c_6_4_1 : Cert := (B 1114112 22 18 [] (B 3277072 60 4369 [] (B 5517840 59 1118225 [] (B 5517840 17 65537 [42] (S [] 3428640) (S [] 3489825)) (S [] 2110785)) (B 3277072 36 4112 [] (S [] 5325600) (B 3277072 59 4370 [] (S [] 1393200) (B 3277072 62 4385 [40] (S [] 3155025) (S [] 2441520))))) (B 1114112 17 17 [] (S [] 5255745) (S [24,20,12,28,18,10,26,6,22,14] 5448000)))
private lemma h_6_4_1 : checkCert 6 4 64 63 [15] [(1114112,[2,3])] c_6_4_1 = true := by decide +kernel
private lemma hcert_6_4 : checkCert 6 4 (2 ^ 6) (2 ^ 6 - 1) [2 ^ 4 - 1] (initExcOrb 6 4) c_6_4_1 = true :=
  h_6_4_1

private def c_6_5_1 : Cert := (B 1048576 44 18 [] (B 2101504 58 274 [] (S [] 3490320) (B 2101504 48 257 [] (S [] 4411680) (S [] 3490320))) (B 1048576 46 19 [] (S [] 3482640) (B 1048576 40 17 [] (S [] 3428880) (S [] 4534800))))
private lemma h_6_5_1 : checkCert 6 5 64 63 [31] [(1048576,[2,3,4])] c_6_5_1 = true := by decide +kernel
private lemma hcert_6_5 : checkCert 6 5 (2 ^ 6) (2 ^ 6 - 1) [2 ^ 5 - 1] (initExcOrb 6 5) c_6_5_1 = true :=
  h_6_5_1

private def c_7_3_1 : Cert := (B 17895424 52 33 [] (B 36905216 42 4353 [] (B 106181136 12 4352 [] (B 106181136 80 16842752 [92,122,87] (S [10,9,3] 103101456) (B 106181136 96 17825792 [108,103] (S [65,66,3,72,10,638,1107,607] 104076576) (B 106181136 88 16846848 [95,83] (B 106181136 118 17891600 [66,17,29,78,59] (S [36,33,5] 20207136) (S [578,590,529] 40190736)) (S [36,34,6] 70657296)))) (B 106181136 80 16842752 [122,87] (S [10,18,3,6] 90325776) (B 106181136 96 17825792 [103] (S [12,10,6] 72556896) (B 106181136 110 17830160 [68] (B 106181136 115 17891345 [] (B 106181136 125 17895681 [57,73] (S [] 56955936) (S [] 19092576)) (B 106181136 92 16847104 [24,31] (S [34,66,3,18,1123] 37114896) (S [34,66,3,96] 52716816))) (B 106181136 124 17895680 [72,79] (S [12,9,5,48,34,96] 102056736) (S [40,36,12] 73736976)))))) (B 36905216 18 4097 [] (B 55849488 47 1052945 [40,58] (S [12,9,5,20,17,24,28,25,21,13,1101,1109] 90448641) (B 55849488 68 4352 [86] (S [10,34,552,570,1067] 73736976) (S [68,36,12,20,5,6,70,44,34,10,38,14,66,1132] 105984576))) (B 36905216 40 4352 [47] (S [20,18,6,48,34,1110] 106173216) (B 36905216 68 272 [] (S [17,18,3,33,34,48,20,6,1051,1067,1082,623] 90383376) (S [18,17,3,24,48,33,34,20,49,50,19,40,56,42,26,41,25,35,11,80,96,1075,1081,1082,1137,1138] 105972786))))) (B 17895424 10 17 [] (B 53682192 36 4097 [46] (S [20,68,5,24,72,9,6,12,28,76,13,40,1109,1113] 84107841) (S [20,17,5,68,36,24,12,28,9,21,13,6,70,52,34,18,38,22,542,558,590,1077,1140] 102048816)) (B 17895424 48 32 [55] (S [12,10,6,9,3,1102] 106054416) (S [10,9,3,24,18,26,17,25,19,11,48,40,67,34,50,42,65,33,49,41,66,35,72,80,96,70,36,20,52,12,44,28,68,6,38,22,14] 40178736))))
set_option maxHeartbeats 4000000 in
private lemma h_7_3_1 : checkCert 7 3 128 127 [7] [(17895424,[2])] c_7_3_1 = true := by decide +kernel
private lemma hcert_7_3 : checkCert 7 3 (2 ^ 7) (2 ^ 7 - 1) [2 ^ 3 - 1] (initExcOrb 7 3) c_7_3_1 = true :=
  h_7_3_1

private def c_7_4_1 : Cert := (B 17891328 22 18 [] (B 53608720 60 4369 [] (B 106181136 66 16777232 [126,104] (B 106181136 93 16847105 [] (S [] 73413906) (S [] 88236801)) (B 106181136 114 17891344 [] (B 106181136 24 69632 [36] (B 106181136 125 17895681 [89,101,65,87] (B 106181136 110 17830160 [74] (S [] 38163216) (S [] 72573216)) (S [577] 55861776)) (B 106181136 59 1118225 [] (B 106181136 65 16777217 [125,87] (C [24,18,10,26,17,9,3,19,11,546] 59) (S [631] 34817376)) (S [638] 106119426))) (B 106181136 59 1118225 [] (B 106181136 80 16842752 [95,73] (C [24,18,10,26,17,9,25,3,19,11] 59) (B 106181136 118 17891600 [96,111] (S [536,547] 21373776) (S [] 35013936))) (B 106181136 122 17895440 [] (B 106181136 68 16777472 [] (S [560] 69559056) (S [575,608] 72548706)) (B 106181136 123 17895441 [] (S [577,608] 55861536) (S [575] 101995266)))))) (B 53608720 36 4112 [] (B 88277520 98 1114128 [] (B 88277520 80 1052672 [116,95,73,109] (S [] 37114896) (S [536] 104944416)) (B 88277520 114 1118224 [] (B 88277520 42 65553 [] (S [529] 106119426) (S [] 105985056)) (B 88277520 122 1118225 [] (S [] 105988131) (S [] 105988896)))) (B 53608720 42 4113 [] (B 106181136 80 16842752 [122,95,73] (S [] 102974736) (B 106181136 114 17891344 [] (S [608] 73475376) (B 106181136 118 17891600 [96,111,69] (S [] 88236816) (S [] 104944176)))) (B 53608720 80 4352 [95,73] (B 70385936 100 69648 [] (S [] 72496656) (S [24,18,10,26,17,9,25,3,19,11] 40190256)) (B 53608720 116 8464 [] (B 71500304 62 69905 [40] (S [] 90321936) (S [] 103961616)) (B 53608720 62 4385 [40] (S [] 88236816) (B 53608720 126 8481 [104] (S [48,36,20,52,84,100,68,5,37,21] 56906241) (S [] 105001296)))))))) (B 17891328 60 34 [] (B 52564224 24 272 [36] (B 88285440 126 1118481 [90,102,66] (S [] 72573441) (S [] 90321216)) (B 52564224 34 257 [] (S [] 101909796) (B 52564224 104 4368 [] (S [] 105985056) (B 52564224 96 4352 [111] (S [20,18,6,22,17,5,21,3,19,7] 56906256) (B 52564224 126 4641 [66] (S [24,20,12,28,17,9,25,5,21,13] 90391041) (S [40,36,12,44,34,10,42,6,38,14] 106111296)))))) (B 17891328 20 17 [] (S [24,18,10,26,17,9,25,3,19,11] 102973701) (B 17891328 104 33 [] (S [36,34,6,38,33,5,37,3,35,7] 70657296) (S [20,18,6,22,17,5,21,3,19,7,71,36,52,34,50,38,54,33,49,37,53,35,51,39,23,70,78,40,24,12,44,28,60,10,42,26,58,14,46,30] 56774976)))))
set_option maxHeartbeats 4000000 in
private lemma h_7_4_1 : checkCert 7 4 128 127 [15] [(17891328,[2,3])] c_7_4_1 = true := by decide +kernel
private lemma hcert_7_4 : checkCert 7 4 (2 ^ 7) (2 ^ 7 - 1) [2 ^ 4 - 1] (initExcOrb 7 4) c_7_4_1 = true :=
  h_7_4_1

private def c_7_5_1 : Cert := (B 17825792 44 18 [] (B 52433152 54 274 [] (B 88158736 124 1118480 [80] (S [] 103093056) (B 88158736 68 1048832 [] (B 88158736 112 1114128 [] (S [] 87441936) (S [638] 88478256)) (B 88158736 126 1118496 [72,82] (S [546] 88482561) (S [] 103105296)))) (B 52433152 120 4369 [] (B 88285440 118 1118225 [] (S [637] 39206961) (S [638] 39207216)) (B 52433152 48 257 [] (B 70390016 122 69905 [74] (S [] 73736496) (B 70390016 126 69921 [78,82] (S [] 56960001) (S [] 104141856))) (B 52433152 124 4385 [80] (S [] 56959296) (B 52433152 72 4112 [] (S [] 103105296) (B 52433152 126 4386 [82] (S [] 104153601) (S [] 104153616))))))) (B 17825792 46 19 [] (B 52433168 124 4385 [] (S [] 104153376) (B 52433168 72 4112 [] (S [] 103036176) (B 52433168 104 4368 [] (S [] 103101456) (B 52433168 126 4401 [80] (S [546] 87434241) (S [] 104145936))))) (B 17825792 40 17 [] (S [] 104080656) (S [48,40,24,56,36,20,52,12,44,28,60,34,18,50,10,42,26,58,6,38,22,54,14,46,30] 105062736))))
private lemma h_7_5_1 : checkCert 7 5 128 127 [31] [(17825792,[2,3,4])] c_7_5_1 = true := by decide +kernel
private lemma hcert_7_5 : checkCert 7 5 (2 ^ 7) (2 ^ 7 - 1) [2 ^ 5 - 1] (initExcOrb 7 5) c_7_5_1 = true :=
  h_7_5_1

private def c_7_6_1 : Cert := (B 16777216 92 19 [] (B 33624320 104 273 [] (S [] 73736976) (B 33624320 110 290 [] (S [] 56967696) (S [] 73617936))) (B 16777216 88 18 [] (B 33624064 96 257 [] (S [] 73552656) (S [] 90448656)) (B 16777216 94 20 [] (S [] 73617936) (B 16777216 80 17 [] (S [] 72757776) (S [] 90452496)))))
private lemma h_7_6_1 : checkCert 7 6 128 127 [63] [(16777216,[2,3,4,5])] c_7_6_1 = true := by decide +kernel
private lemma hcert_7_6 : checkCert 7 6 (2 ^ 7) (2 ^ 7 - 1) [2 ^ 6 - 1] (initExcOrb 7 6) c_7_6_1 = true :=
  h_7_6_1

end Certs

lemma posetSeq_step {n : ℕ} (hn4 : 4 ≤ n)
    (ih : ∀ Q, IsDiffuse (n - 1) Q → PosetSeq (n - 1) Q)
    (hcases : ∀ r, 3 ≤ r → r < n →
      ∀ P, GoodPoset n r P → ∀ A, IsAtom P A → A.card = r → PosetSeq n P)
    (P : Finset (Fin n) → Prop) (hP : IsDiffuse n P) : PosetSeq n P := by
  classical
  by_cases hu : P Finset.univ
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact posetSeq_of_univ_mem hP hu (by simpa using ih)
  · by_cases hat2 : ∀ A, IsAtom P A → A.card = 2
    · exact posetSeq_of_all_atoms_two hP hat2
    · let atoms : Finset (Finset (Fin n)) := Finset.univ.filter (IsAtom P)
      have hatoms_ne : atoms.Nonempty := by
        push Not at hat2
        rcases hat2 with ⟨A, hA, _⟩
        exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩
      rcases Finset.exists_max_image atoms Finset.card hatoms_ne with ⟨Amax, hAmax_mem, hAmax_le⟩
      have hAmax : IsAtom P Amax := (Finset.mem_filter.mp hAmax_mem).2
      set r := Amax.card
      have hr3 : 3 ≤ r := by
        by_contra hlt
        apply hat2
        intro A hA
        have h1 := hP.card_ge_two A hA.1 hA.2.1
        have h2 := hAmax_le A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
        omega
      have hrn : r < n := by
        by_contra hge
        have heq : Amax = Finset.univ := Finset.eq_univ_of_card Amax (by
          have := Finset.card_le_univ Amax
          rw [Fintype.card_fin] at this ⊢
          omega)
        exact hu (heq ▸ hAmax.1)
      have hG : GoodPoset n r P := {
        diffuse := hP
        not_univ := hu
        atom_le := fun A hA => hAmax_le A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
      }
      exact hcases r hr3 hrn P hG Amax hAmax rfl

lemma posetSeq_four (P : Finset (Fin 4) → Prop) (hP : IsDiffuse 4 P) : PosetSeq 4 P := by
  refine posetSeq_step (by omega) posetSeq_three ?_ P hP
  intro r hr3 hrn
  interval_cases r
  exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_4_3_1 hcert_4_3

lemma posetSeq_five (P : Finset (Fin 5) → Prop) (hP : IsDiffuse 5 P) : PosetSeq 5 P := by
  refine posetSeq_step (by omega) posetSeq_four ?_ P hP
  intro r hr3 hrn
  interval_cases r
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_5_3_1 hcert_5_3
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_5_4_1 hcert_5_4

lemma posetSeq_six (P : Finset (Fin 6) → Prop) (hP : IsDiffuse 6 P) : PosetSeq 6 P := by
  refine posetSeq_step (by omega) posetSeq_five ?_ P hP
  intro r hr3 hrn
  interval_cases r
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_6_3_1 hcert_6_3
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_6_4_1 hcert_6_4
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_6_5_1 hcert_6_5

lemma posetSeq_seven (P : Finset (Fin 7) → Prop) (hP : IsDiffuse 7 P) : PosetSeq 7 P := by
  refine posetSeq_step (by omega) posetSeq_six ?_ P hP
  intro r hr3 hrn
  interval_cases r
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_7_3_1 hcert_7_3
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_7_4_1 hcert_7_4
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_7_5_1 hcert_7_5
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_7_6_1 hcert_7_6

end AL2020

namespace Graham
open OMA.S_erdos_475 Finset
variable {p : ℕ}

def Good (A : Finset (ZMod p)) : Prop :=
  ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

def Path (l : List (ZMod p)) : Prop :=
  ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
    (l.take i).sum = (l.take j).sum → i = j

theorem prepend {l : List (ZMod p)} (hl : Path l) (x : ZMod p) :
    IsValidOrdering (x :: l) := by
  rintro (_|i) (_|j) hi hi' hj hj' e <;> try omega
  simp only [List.take_succ_cons, List.sum_cons, add_right_inj] at e
  exact congrArg Nat.succ (hl i j (by simpa using hi') (by simpa using hj') e)

theorem sums {l : List (ZMod p)} (hl : l.Nodup) :
    ∑ a ∈ l.toFinset, a = l.sum := by
  simpa using List.sum_toFinset (fun a => a) hl

def OrderedPath (S : Finset (ZMod p)) (l : List (ZMod p)) :=
  l.Nodup ∧ l.toFinset = S ∧ Path l

open AL2020

theorem path_of_seq {A : Finset (ZMod p)} (hs : Sequenceable A)
    (ht : ∑ a ∈ A, a ≠ 0) : ∃ l, OrderedPath A l := by
  obtain ⟨l,hl,rfl,h⟩ := hs
  rw [sums hl] at ht
  have H (i j : ℕ) (hij : i < j) (hj : j ≤ l.length)
      (e : (l.take i).sum = (l.take j).sum) : False := by
    obtain ⟨rfl,rfl⟩ := h i j hij hj e
    exact ht (by simpa using e.symm)
  refine ⟨l,hl,rfl,?_⟩
  intro i j hi hj e
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (H i j hij hj e).elim
  · exact hij
  · exact (H j i hij hi e.symm).elim

theorem one_more {k : ℕ}
    (hseq : ∀ B : Finset (ZMod p), 0 ∉ B → B.card ≤ k → Sequenceable B)
    {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ A) (hn : A.card ≤ k+1) : Good A := by
  by_cases hc : A.card ≤ 1
  · obtain ⟨l,hl,he,h⟩ := AL2020.small A h0 (by omega)
    refine ⟨l,hl,he,?_⟩
    intro i j h1 hi h2 hj e
    rw [← he,List.toFinset_card_of_nodup hl] at hc
    omega
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (s := A) (by omega) (∑ a ∈ A, a)
  have hc' : (A.erase x).card ≤ k := by rw [card_erase_of_mem hx]; omega
  have hz : (∑ a ∈ A.erase x, a) ≠ 0 := by
    rw [sum_erase_eq_sub (f := fun x => x) hx]
    exact sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨l,hl,he,hp⟩ := path_of_seq
    (hseq _ (fun h => h0 (mem_of_mem_erase h)) hc') hz
  refine ⟨x :: l,List.nodup_cons.mpr ⟨?_,hl⟩,?_,prepend hp x⟩
  · rw [← List.mem_toFinset,he]
    exact notMem_erase x A
  · rw [List.toFinset_cons,he,insert_erase hx]

/-- Remove a first element distinct from the total so that the tail has nonzero sum.
Sequenceability of the tail then gives an ordering with distinct nonempty partial sums. -/
theorem through_eight {p : ℕ} (A : Finset (ZMod p)) (h0 : 0 ∉ A) (hn : A.card ≤ 8) :
    Good A := by
  apply one_more (k := 7) _ h0 hn
  intro B hB h7
  by_cases h2 : B.card ≤ 2
  · exact AL2020.small B hB h2
  refine AL2020.sequenceable_of_posetSeq B hB ?_
  have h3 : 3 ≤ B.card := by omega
  generalize B.card = n at h3 h7
  interval_cases n
  · exact AL2020.posetSeq_three
  · exact AL2020.posetSeq_four
  · exact AL2020.posetSeq_five
  · exact AL2020.posetSeq_six
  · exact AL2020.posetSeq_seven

end Graham

/-!
# Distinct partial sums over the integers

Adapted from Noah Kravitz, "Rearranging small sets for distinct partial sums",
Theorem 1.3, https://arxiv.org/abs/2407.01835. The induction below retains
a lower bound on prefixes instead of storing positive and negative lists.
-/

namespace Graham
open Finset

private theorem matching_step {S : Finset ℤ} (h0 : 0 ∉ S)
    (ht : (∑ z ∈ S, z) ≠ 0) (hn : 1 < S.card) :
    ∃ x ∈ S, 0 < x * (∑ z ∈ S, z) ∧ x ≠ ∑ z ∈ S, z := by
  let T := ∑ z ∈ S, z
  have he : (S.erase T).Nonempty := by
    obtain ⟨x,hx,hne⟩ := exists_mem_ne hn T
    exact ⟨x,mem_erase.mpr ⟨hne,hx⟩⟩
  have hsum : 0 ≤ ∑ z ∈ S.erase T, z * T := by
    rw [← sum_mul]
    by_cases h : T ∈ S
    · rw [sum_erase_eq_sub (f := fun z => z) h]
      change 0 ≤ (T - T) * T
      simp
    · rw [erase_eq_of_notMem h]
      exact mul_self_nonneg T
  by_contra! h
  apply not_lt_of_ge hsum
  apply sum_neg _ he
  intro z hz
  obtain ⟨hne,hzS⟩ := mem_erase.mp hz
  have hz0 : z ≠ 0 := fun e => h0 (e ▸ hzS)
  exact lt_of_le_of_ne (le_of_not_gt (fun hpos => hne (h z hzS hpos)))
    (mul_ne_zero hz0 ht)

/-- For nonzero total, all partial sums are distinct and no partial sum
falls below both endpoints. -/
theorem integer_bounded {S : Finset ℤ} (h0 : 0 ∉ S) (ht : (∑ z ∈ S, z) ≠ 0) :
    ∃ l : List ℤ, l.Nodup ∧ l.toFinset = S ∧
      (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j) ∧
      (∀ i : ℕ, i ≤ l.length → min 0 l.sum ≤ (l.take i).sum) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : 1 < S.card
    · obtain ⟨x,hx,hsgn,hne⟩ := matching_step h0 ht hn
      have hsum : (∑ z ∈ S.erase x, z) ≠ 0 := by
        rw [sum_erase_eq_sub (f := fun z => z) hx]
        exact sub_ne_zero.mpr hne.symm
      obtain ⟨l,hl,he,hp,hb⟩ := ih (S.erase x) (erase_ssubset hx)
        (fun h => h0 (mem_of_mem_erase h)) hsum
      have hx' : x ∉ l := by
        rw [← List.mem_toFinset,he]
        exact notMem_erase x S
      have H : l.sum + x = ∑ z ∈ S, z := by
        have h : (∑ z ∈ l.toFinset, z) = l.sum := by
          simpa using List.sum_toFinset (fun z => z) hl
        rw [← h,he,sum_erase_add S (fun z => z) hx]
      rcases mul_pos_iff.mp hsgn with ⟨hpos,hT⟩|⟨hneg,hT⟩
      · have hb' (i : ℕ) (hi : i ≤ l.length) : 0 < x + (l.take i).sum := by
          have := hb i hi
          omega
        refine ⟨x :: l,List.nodup_cons.mpr ⟨hx',hl⟩,?_,?_,?_⟩
        · rw [List.toFinset_cons,he,insert_erase hx]
        · rintro (_|i) (_|j) hi hj e
          · rfl
          · exact ((hb' j (by simpa using hj)).ne (by simpa using e)).elim
          · exact ((hb' i (by simpa using hi)).ne (by simpa using e.symm)).elim
          · simp only [List.take_succ_cons,List.sum_cons,add_right_inj] at e
            exact congrArg Nat.succ (hp _ _ (by simpa using hi) (by simpa using hj) e)
        · rintro (_|i) hi
          · simp
          · rw [List.take_succ_cons,List.sum_cons]
            exact (min_le_left _ _).trans (hb' i (by simpa using hi)).le
      · have hb' (i : ℕ) (hi : i ≤ l.length) : l.sum + x < (l.take i).sum := by
          have := hb i hi
          omega
        have hlen : (l ++ [x]).length = l.length + 1 := by simp
        have hlast (i : ℕ) (hi : l.length < i) :
            ((l ++ [x]).take i).sum = l.sum + x := by
          rw [List.take_of_length_le (by omega),List.sum_append,List.sum_singleton]
        refine ⟨l ++ [x],List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hx',hl⟩),?_,?_,?_⟩
        · rw [List.toFinset_append,he]
          simp [hx]
        · intro i j hi hj e
          rcases le_or_gt i l.length with a|a <;> rcases le_or_gt j l.length with b|b
          · rw [List.take_append_of_le_length a,List.take_append_of_le_length b] at e
            exact hp i j a b e
          · rw [List.take_append_of_le_length a,hlast j b] at e
            exact ((hb' i a).ne e.symm).elim
          · rw [hlast i a,List.take_append_of_le_length b] at e
            exact ((hb' j b).ne e).elim
          · omega
        · intro i _
          apply (min_le_right _ _).trans
          rw [List.sum_append,List.sum_singleton]
          rcases le_or_gt i l.length with a|a
          · rw [List.take_append_of_le_length a]
            exact (hb' i a).le
          · rw [hlast i a]
    · have hpos : 0 < S.card := by
        obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero ht
        exact card_pos.mpr ⟨x,hx⟩
      obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      have hx : x ≠ 0 := by simpa using ht
      refine ⟨[x],by simp,by simp,?_,?_⟩
      · intro i j hi hj e
        simp only [List.length_cons,List.length_nil] at hi hj
        interval_cases i <;> interval_cases j <;> simp_all
      · intro i hi
        simp only [List.length_cons,List.length_nil] at hi
        interval_cases i <;> simp

theorem integer_path {S : Finset ℤ} (h0 : 0 ∉ S) (ht : (∑ z ∈ S, z) ≠ 0) :
    ∃ l : List ℤ, l.Nodup ∧ l.toFinset = S ∧
      ∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j := by
  obtain ⟨l,hl,he,hp,_⟩ := integer_bounded h0 ht
  exact ⟨l,hl,he,hp⟩

end Graham

namespace Graham

/-- Starting with the identity, replace a row whenever this preserves
nonsingularity and adds another row satisfying the predicate. -/
theorem max_rows {ι : Type} [Fintype ι] [DecidableEq ι] (P : (ι → ℤ) → Prop) :
    ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      (∀ i, P (M i) ∨ ∀ j, M i j = if i = j then 1 else 0) ∧
      ∀ i, ¬ P (M i) → ∀ w, P w → (M.updateRow i w).det = 0 := by
  classical
  let bad (M : Matrix ι ι ℤ) := Finset.univ.filter (fun i => ¬ P (M i))
  have mem_bad (M : Matrix ι ι ℤ) (i : ι) : i ∈ bad M ↔ ¬ P (M i) := by
    simp [bad]
  let valid (M : Matrix ι ι ℤ) :=
    M.det ≠ 0 ∧ ∀ i, P (M i) ∨ ∀ j, M i j = if i = j then 1 else 0
  have H (M : Matrix ι ι ℤ) (hM : valid M) :
      ∃ N : Matrix ι ι ℤ, valid N ∧
        ∀ i, ¬ P (N i) → ∀ w, P w → (N.updateRow i w).det = 0 := by
    induction hn : (bad M).card using Nat.strong_induction_on generalizing M with
    | h n ih =>
      by_cases done : ∀ i, ¬ P (M i) → ∀ w, P w → (M.updateRow i w).det = 0
      · exact ⟨M,hM,done⟩
      push Not at done
      obtain ⟨i,hi,w,hw,hdet⟩ := done
      let U := M.updateRow i w
      have hui : P (U i) := by simpa only [U,Matrix.updateRow_self] using hw
      have hu (j : ι) (hji : j ≠ i) : U j = M j := Matrix.updateRow_ne hji
      have hv : valid U := by
        refine ⟨hdet,fun j => ?_⟩
        by_cases hji : j = i
        · exact .inl (hji.symm ▸ hui)
        · rw [hu j hji]
          exact hM.2 j
      have hsub : bad U ⊆ bad M := by
        intro j hj
        rw [mem_bad] at hj ⊢
        have hji : j ≠ i := fun e => hj (e.symm ▸ hui)
        rwa [hu j hji] at hj
      have hlt : (bad U).card < n := by
        rw [← hn]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
          ⟨i,(mem_bad M i).mpr hi,fun h => (mem_bad U i).mp h hui⟩)
      exact ih _ hlt U hv rfl
  have hone : valid 1 :=
    ⟨by rw [Matrix.det_one]; exact one_ne_zero,fun _ => .inr (fun _ => Matrix.one_apply)⟩
  obtain ⟨M,hM,hmax⟩ := H 1 hone
  exact ⟨M,hM.1,hM.2,hmax⟩

end Graham

/-!
# Lifting zero sums via a maximal system of equations

Choose a nonsingular integer matrix containing as many prescribed rows
as possible, filling the other rows with standard basis vectors. If the
determinant survives modulo p, the adjugate yields a simultaneous lift
of every prescribed equation, including the rows outside the matrix.
-/
namespace Graham
open Finset Matrix
variable {p : ℕ} [Fact p.Prime]

def BinaryRow {ι : Type} (w : ι → ℤ) := ∀ j, w j = 0 ∨ w j = 1

theorem matrix_lift {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧ (∀ i, BinaryRow (M i)) ∧
      (∀ i, ((M i ⬝ᵥ z : ℤ) : ZMod p) = 0 ∨ ∀ j, M i j = if i = j then 1 else 0) ∧
      ∃ v : ι → ℤ, (∀ j, (v j : ZMod p) = (M.det : ZMod p) * z j) ∧
      ∀ w, BinaryRow w → ((w ⬝ᵥ z : ℤ) : ZMod p) = 0 → w ⬝ᵥ v = 0 := by
  classical
  let P (w : ι → ℤ) := BinaryRow w ∧ ((w ⬝ᵥ z : ℤ) : ZMod p) = 0
  obtain ⟨M,hd,hr,hm⟩ := max_rows P
  let b (i : ι) := if P (M i) then (0 : ℤ) else (M *ᵥ z) i
  refine ⟨M,hd,?_,?_,M.adjugate *ᵥ b,?_,?_⟩
  · intro i
    rcases hr i with hi|hi
    · exact hi.1
    intro j
    rw [hi]
    split <;> simp
  · intro i
    exact (hr i).imp (fun h => h.2) id
  · have hb (i : ι) : (b i : ZMod p) = ((M *ᵥ z) i : ZMod p) := by
      unfold b
      split
      · next h => rw [Int.cast_zero]; exact h.2.symm
      · rfl
    intro j
    have e : M.adjugate *ᵥ (M *ᵥ z) = M.det • z := by
      rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    calc
      _ = ((M.adjugate *ᵥ (M *ᵥ z)) j : ZMod p) := by
        change ((∑ i, M.adjugate j i * b i : ℤ) : ZMod p) =
          ((∑ i, M.adjugate j i * (M *ᵥ z) i : ℤ) : ZMod p)
        simp only [Int.cast_sum, Int.cast_mul, hb]
      _ = _ := by rw [e]; simp
  · intro w hw he
    rw [dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : P (M i)
    · simp [b,h]
    have hdet := hm i h w ⟨hw,he⟩
    rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,
        ← adjugate_transpose,mulVec_transpose] at hdet
    rw [hdet,zero_mul]

end Graham

/-!
# Hadamard bounds for square integer matrices

Apply the Euclidean volume bound to the columns. For a binary matrix,
bordering with ones and applying the sign-matrix bound improves the estimate.
-/
namespace Graham
open Finset Matrix

private theorem unit_entry_det_real {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hx : ∀ i j, X i j ^ 2 ≤ 1) : X.det ^ 2 ≤ (n : ℝ) ^ n := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨by rw [finrank_euclideanSpace,Fintype.card_fin]⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j => WithLp.toLp 2 (fun i => X i j)
  have he : b.toBasis.toMatrix v = X := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp [b, v]
  have hv := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b,Module.Basis.det_apply,he] at hv
  have hn (j : Fin n) : ‖v j‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [Real.norm_eq_abs,sq_abs]
        exact hx i j
      _ = _ := by simp
  calc
    X.det ^ 2 = |X.det| ^ 2 := (sq_abs _).symm
    _ ≤ (∏ j, ‖v j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    _ = ∏ j, ‖v j‖ ^ 2 := (prod_pow ..).symm
    _ ≤ ∏ _j : Fin n, (n : ℝ) := prod_le_prod
      (fun _ _ => sq_nonneg _) (fun j _ => hn j)
    _ = _ := by simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unit_entry_det_bound (M : Matrix ι ι ℤ) (hb : ∀ i j, M i j ^ 2 ≤ 1) :
    M.det.natAbs ^ 2 ≤ Fintype.card ι ^ Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  let X : Matrix ι ι ℝ := M.map (fun x : ℤ => (x : ℝ))
  have h := unit_entry_det_real (X.submatrix e e) (by
    intro i j
    change (M (e i) (e j) : ℝ) ^ 2 ≤ 1
    exact_mod_cast hb (e i) (e j))
  rw [det_submatrix_equiv_self] at h
  unfold X at h
  rw [← Int.cast_det] at h
  have h' : M.det ^ 2 ≤ (Fintype.card ι : ℤ) ^ Fintype.card ι := by
    exact_mod_cast h
  rw [← sq_abs,← Int.natCast_natAbs] at h'
  exact_mod_cast h'

theorem binary_det_bound (M : Matrix ι ι ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.det.natAbs ^ 2 ≤ Fintype.card ι ^ Fintype.card ι := by
  apply unit_entry_det_bound
  intro i j
  rcases hb i j with h|h <;> simp [h]

theorem binary_det_bound_strong (M : Matrix ι ι ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (2 ^ Fintype.card ι * M.det.natAbs) ^ 2 ≤
      (Fintype.card ι + 1) ^ (Fintype.card ι + 1) := by
  let B : Matrix Unit ι ℤ := Matrix.of fun _ _ => 1
  let C : Matrix ι Unit ℤ := Matrix.of fun _ _ => 1
  let D := C * B - (2 : ℤ) • M
  let X : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ := Matrix.fromBlocks 1 B C D
  have hd : X.det = (-2 : ℤ) ^ Fintype.card ι * M.det := by
    unfold X D
    rw [det_fromBlocks_one₁₁,sub_right_comm, sub_self, zero_sub,← neg_smul,det_smul]
  have hx : ∀ i j, X i j ^ 2 ≤ 1 := by
    rintro (⟨⟩|i) (⟨⟩|j)
    · simp [X]
    · simp [X,B]
    · simp [X,C]
    · change ((C * B) i j - 2 * M i j) ^ 2 ≤ 1
      rcases hb i j with h|h <;> norm_num [B,C,Matrix.mul_apply,h]
  have h := unit_entry_det_bound X hx
  rw [hd,Int.natAbs_mul,Int.natAbs_pow,Fintype.card_sum,Fintype.card_unit,
    Nat.add_comm 1] at h
  exact h

theorem binary_det_sharp (M : Matrix ι ι ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) :
    4 ^ Fintype.card ι * M.det.natAbs ^ 2 ≤
      (Fintype.card ι + 1) ^ (Fintype.card ι + 1) := by
  have h := binary_det_bound_strong M hb
  rw [mul_pow,pow_right_comm] at h
  exact h

end Graham

namespace Graham
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem path_down {U : Finset ℤ} (hb : ∀ V ⊆ U, ((∑ v ∈ V, v : ℤ) : ZMod p) = 0 → ∑ v ∈ V, v = 0)
    {l : List ℤ} (hl : l.Nodup) (he : l.toFinset ⊆ U)
    (hpath : ∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j)
    {d : ZMod p} (hd : d ≠ 0) : Path (l.map (fun x : ℤ => (x : ZMod p) / d)) := by
  let g (x : ℤ) := (x : ZMod p) / d
  have cast (L : List ℤ) : (L.map g).sum = (L.sum : ZMod p) / d := by
    induction L with
    | nil => simp
    | cons a t ih => simp [ih,g,add_div]
  have H (i j : ℕ) (hij : i ≤ j) (hj : j ≤ l.length)
      (heq : ((l.take i).sum : ZMod p) = ((l.take j).sum : ZMod p)) : i = j := by
    let L := (l.take j).drop i
    have hu : L.Sublist l := (List.drop_sublist ..).trans (List.take_sublist ..)
    have hsum : (l.take i).sum + L.sum = (l.take j).sum := by
      have hh := List.sum_take_add_sum_drop (l.take j) i
      rw [List.take_take,min_eq_left hij] at hh
      exact hh
    have hv : L.toFinset ⊆ U := by
      intro a ha
      exact he (List.mem_toFinset.mpr (hu.subset (List.mem_toFinset.mp ha)))
    have hlt := hb L.toFinset hv
    rw [List.sum_toFinset (fun z => z) (hl.sublist hu)] at hlt
    change (((List.map id L).sum : ℤ) : ZMod p) = 0 → (List.map id L).sum = 0 at hlt
    rw [List.map_id] at hlt
    have hzero : (L.sum : ZMod p) = 0 := by
      rw [← hsum,Int.cast_add] at heq
      exact add_left_cancel ((heq.symm).trans (add_zero _).symm)
    have hL := hlt hzero
    rw [hL,add_zero] at hsum
    exact hpath i j (hij.trans hj) hj hsum
  intro i j hi hj e
  rw [List.length_map] at hi hj
  change ((l.map g).take i).sum = ((l.map g).take j).sum at e
  rw [← List.map_take,← List.map_take,cast,cast,div_left_inj' hd] at e
  rcases le_total i j with hij|hji
  · exact H i j hij hj e
  · exact (H j i hji hi e.symm).symm

end Graham

/-!
# A determinant obstruction for every first step

The tail after choosing a first step has to form a path including zero.
For an impossible tail of size k with nonzero total, the incidence vectors
of its zero-sum subsets, padded out by standard basis vectors, give a
nonsingular binary matrix of determinant divisible by p.
-/

namespace Graham
open Finset Matrix
variable {p : ℕ} [Fact p.Prime]

/-- Pull an ordering down along any scaled lift preserving zero subsets. -/
theorem path_of_lift {A : Finset (ZMod p)} (h0 : 0 ∉ A) (hz : (∑ a ∈ A, a) ≠ 0)
    {d : ZMod p} (hd : d ≠ 0) (f : ZMod p → ℤ)
    (hf : ∀ a ∈ A, (f a : ZMod p) = d*a)
    (hzero : ∀ B ⊆ A, ((∑ b ∈ B, f b : ℤ) : ZMod p) = 0 → ∑ b ∈ B, f b = 0) :
    ∃ l, OrderedPath A l := by
  let g (x : ℤ) : ZMod p := x / d
  have inv (a : ZMod p) (ha : a ∈ A) : g (f a) = a := by
    unfold g
    rw [hf a ha,mul_comm,mul_div_cancel_right₀ _ hd]
  have hinj : Set.InjOn f A := by
    intro a ha b hb' he
    exact (inv a ha).symm.trans ((congrArg g he).trans (inv b hb'))
  let U := A.image f
  have hu0 : 0 ∉ U := by
    intro hz'
    obtain ⟨a,ha,he⟩ := mem_image.mp hz'
    have hh := inv a ha
    rw [he] at hh
    exact h0 (by simpa [← hh,g] using ha)
  have ht : (∑ z ∈ U, z) ≠ 0 := by
    unfold U
    rw [sum_image hinj]
    intro h
    have e : ((∑ a ∈ A, f a : ℤ) : ZMod p) = 0 := by rw [h,Int.cast_zero]
    rw [Int.cast_sum,Finset.sum_congr rfl hf,← Finset.mul_sum A (fun x => x)] at e
    exact mul_ne_zero hd hz e
  have hdown : ∀ W ⊆ U, ((∑ w ∈ W, w : ℤ) : ZMod p) = 0 → ∑ w ∈ W, w = 0 := by
    intro W hW
    obtain ⟨B,hB,rfl⟩ := subset_image_iff.mp hW
    rw [sum_image (hinj.mono hB)]
    exact hzero B hB
  obtain ⟨l,hl,he,hpath⟩ := integer_path hu0 ht
  have he' : (l.map g).toFinset = A := by
    have hmap : (l.map g).toFinset = l.toFinset.image g := by
      ext; simp
    rw [hmap,he]
    unfold U
    rw [image_image]
    exact (image_congr (g := id) inv).trans image_id
  have hn' : (l.map g).Nodup := by
    refine List.Nodup.map_on ?_ hl
    intro i hi j hj hh'
    have hi' : i ∈ U := he ▸ List.mem_toFinset.mpr hi
    have hj' : j ∈ U := he ▸ List.mem_toFinset.mpr hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi'
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hj'
    rw [inv a ha,inv b hb'] at hh'
    exact congrArg f hh'
  exact ⟨l.map g,hn',he',path_down hdown hl he.subset hpath hd⟩

omit [Fact p.Prime] in
private theorem incidence {A B : Finset (ZMod p)} (hB : B ⊆ A)
    (f : ZMod p → ℤ) (v : ↥A → ℤ) (hv : ∀ i : ↥A, f i = v i) :
    (fun i : ↥A => if i.val ∈ B then (1 : ℤ) else 0) ⬝ᵥ v = ∑ b ∈ B, f b := by
  calc
    _ = ∑ i : ↥A, (if i.val ∈ B then f i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [ite_mul,hv]
    _ = ∑ a ∈ A, if a ∈ B then f a else 0 := sum_finset_coe (fun a => if a ∈ B then f a else 0) A
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hB]

def SingularWitness (A : Finset (ZMod p)) : Prop :=
  ∃ M : Matrix ↥A ↥A ℤ, M.det ≠ 0 ∧ p ∣ M.det.natAbs ∧ (∀ i, BinaryRow (M i)) ∧
    ∀ i, ∑ j : ↥A, (M i j : ZMod p) * j.val = 0 ∨ ∀ j, M i j = if i = j then 1 else 0

theorem bad_tail {A : Finset (ZMod p)} (h0 : 0 ∉ A) (hz : (∑ a ∈ A, a) ≠ 0)
    (hb : ¬ ∃ l, OrderedPath A l) : SingularWitness A := by
  let z (i : ↥A) := (i.val.val : ℤ)
  obtain ⟨M,hd,hbin,hr,v,hv,he⟩ := matrix_lift (p := p) z
  refine ⟨M,hd,?_,hbin,?_⟩
  · rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hn
    let f (a : ZMod p) := if ha : a ∈ A then v ⟨a,ha⟩ else 0
    have hf (i : ↥A) : f i = v i := by simp [f,i.property]
    apply hb
    apply path_of_lift h0 hz hn f
    · intro a ha
      rw [show f a = v ⟨a,ha⟩ from hf ⟨a,ha⟩,hv]
      simp [z]
    · intro B hB hsum
      let w (i : ↥A) : ℤ := if i.val ∈ B then 1 else 0
      have hw : BinaryRow w := by intro j; unfold w; split <;> simp
      have hvB : w ⬝ᵥ v = ∑ b ∈ B, f b := incidence hB f v hf
      rw [← hvB] at hsum ⊢
      apply he w hw
      have e : ((w ⬝ᵥ v : ℤ) : ZMod p) = (M.det : ZMod p) * ((w ⬝ᵥ z : ℤ) : ZMod p) := by
        simp only [dotProduct, Int.cast_sum,Int.cast_mul,hv,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      exact (mul_eq_zero.mp (e.symm.trans hsum)).resolve_left hn
  · intro i
    rcases hr i with hi|hi
    · left
      simpa [dotProduct,z] using hi
    exact .inr hi

theorem witness_bound {A : Finset (ZMod p)} (h : SingularWitness A) :
    4 ^ A.card * p ^ 2 ≤ (A.card+1) ^ (A.card+1) := by
  obtain ⟨M,hd,hp,hbin,_⟩ := h
  have hdet := binary_det_sharp M hbin
  rw [Fintype.card_coe] at hdet
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hp) 2)) hdet

theorem every_tail {A : Finset (ZMod p)} (h0 : 0 ∉ A) (hb : ¬ Good A)
    {x : ZMod p} (hx : x ∈ A) (hne : x ≠ ∑ a ∈ A, a) : SingularWitness (A.erase x) := by
  apply bad_tail (fun h => h0 (mem_of_mem_erase h))
  · rw [sum_erase_eq_sub (f := fun x => x) hx]
    exact sub_ne_zero.mpr (Ne.symm hne)
  rintro ⟨l,hl,he,hp⟩
  apply hb
  refine ⟨x :: l,List.nodup_cons.mpr ⟨?_,hl⟩,?_,prepend hp x⟩
  · rw [← List.mem_toFinset,he]
    exact notMem_erase x A
  · rw [List.toFinset_cons,he,insert_erase hx]

theorem rank_bound {A : Finset (ZMod p)} (h0 : 0 ∉ A) (hb : ¬ Good A) :
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card := by
  have h : 1 < A.card := by
    by_contra! h
    exact hb (through_eight A h0 (by omega))
  obtain ⟨x,hx,hne⟩ := exists_mem_ne h (∑ a ∈ A, a)
  have e := witness_bound (every_tail h0 hb hx hne)
  rwa [card_erase_of_mem hx, Nat.sub_add_cancel (by omega : 1 ≤ A.card)] at e

end Graham

namespace Graham.Calc
open MvPolynomial Finset

abbrev Pol (m : ℕ) := MvPolynomial (Fin (m+1)) ℤ

def slot (m i : ℕ) : Fin (m+1) := ⟨min i m,by omega⟩
noncomputable def w (m i : ℕ) : Pol m := X (slot m i)
noncomputable def pref (m k : ℕ) : Pol m := ∑ i ∈ range k, w m i
noncomputable def z (m i : ℕ) := pref m (i+1)
noncomputable def box (m k : ℕ) : Fin (m+1) →₀ ℕ := ∑ i ∈ range k, Finsupp.single (slot m i) (m+1)
def vdm {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :=
  ∏ j ∈ range k, ∏ i ∈ range j, (f j - f i)
noncomputable def core (m : ℕ) := vdm m (w m) * vdm m (z m) * ∏ i ∈ range m, z m i ^ 2
noncomputable def intervals (m : ℕ) := ∏ j ∈ range m, ∏ i ∈ range j, (z m j - pref m i)
noncomputable def testPoly (m : ℕ) := vdm m (w m) * intervals m *
  ∏ i ∈ range m, (w m i - w m m) * (z m i + w m m)

def D (m : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℤ
  | 0, _, _, u => if u = 0 then 1 else 0
  | k+1, s, t, u =>
    ∑ i ∈ range s.length, ∑ j ∈ range t.length,
      if s[i]! ≤ m+1 ∧ m+1 ≤ s[i]! + (t[j]!+2+u) then
        (-1 : ℤ)^(s.length-1-i) * (-1 : ℤ)^(t.length-1-j) *
        (Nat.choose (t[j]!+2+u) (m+1-s[i]!) : ℤ) *
        D m k (s.eraseIdx i) (t.eraseIdx j) (s[i]! + (t[j]!+2+u) - (m+1))
      else 0
end Graham.Calc

namespace Graham.Calc
open Finset

/-- Order a set using one unused step, followed by a distinguished step and
a prescribed tail. The conditions on the tail give a simple path after the
distinguished step is added. The unused step then translates the path. -/
theorem good_of_steps {p m : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = m+2) (t : ZMod p) (w : ℕ → ZMod p)
    (ht : t ∈ A) (ht0 : t ≠ 0) (hw : ∀ i < m, w i ∈ A)
    (hd : ∀ i < m, w i ≠ t)
    (hdw : ∀ j < m, ∀ i < j, w j ≠ w i)
    (hz : ∀ i < m, (∑ j ∈ Finset.range (i+1), w j) ≠ 0)
    (htz : ∀ i < m, (∑ j ∈ Finset.range (i+1), w j) + t ≠ 0)
    (hdz : ∀ j < m, ∀ i < j, (∑ a ∈ Finset.range (j+1), w a) ≠
      ∑ a ∈ Finset.range (i+1), w a) : Good A := by
  let l := (List.range m).map w
  have hlen : l.length = m := by simp [l]
  have hnodup : l.Nodup := by
    refine List.nodup_range.map_on ?_
    intro i hi j hj e
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hdw j (List.mem_range.mp hj) i hij e.symm).elim
    · exact hij
    · exact (hdw i (List.mem_range.mp hi) j hij e).elim
  have ht' : t ∉ l := by
    intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    exact hd i (List.mem_range.mp hi) he
  have hsum (i : ℕ) (hi : i ≤ l.length) :
      (l.take i).sum = ∑ j ∈ Finset.range i, w j := by
    rw [hlen] at hi
    unfold l
    rw [← List.map_take,List.take_range,min_eq_left hi,
      ← List.sum_toFinset w List.nodup_range,List.toFinset_range]
  have hpath : Path l := by
    intro i j hi hj e
    rw [hsum i hi,hsum j hj] at e
    rcases i with _|i <;> rcases j with _|j
    · rfl
    · exact (hz j (by omega) (by simpa using e.symm)).elim
    · exact (hz i (by omega) (by simpa using e)).elim
    · rcases lt_trichotomy i j with hij|hij|hij
      · exact (hdz j (by omega) i hij e.symm).elim
      · exact congrArg Nat.succ hij
      · exact (hdz i (by omega) j hij e).elim
  have hne (i : ℕ) (hi : i ≤ l.length) : t + (l.take i).sum ≠ 0 := by
    rw [hsum i hi,add_comm]
    cases i with
    | zero => simpa using ht0
    | succ k => exact htz k (by omega)
  have hp : Path (t :: l) := by
    rintro (_|i) (_|j) hi hj e
    · rfl
    · exact (hne j (by simpa using hj) (by simpa using e.symm)).elim
    · exact (hne i (by simpa using hi) (by simpa using e)).elim
    · exact prepend hpath t _ _ (by omega) hi (by omega) hj e
  have hnd := List.nodup_cons.mpr ⟨ht',hnodup⟩
  have hsub : (t :: l).toFinset ⊆ A := by
    rw [List.toFinset_cons]
    refine insert_subset ht ?_
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact hw i (List.mem_range.mp hi)
  have hcard : (t :: l).toFinset.card = m+1 := by
    rw [List.toFinset_card_of_nodup hnd,List.length_cons,hlen]
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (t :: l).toFinset.card < A.card by omega)
  refine ⟨x :: t :: l, List.nodup_cons.mpr ⟨?_,hnd⟩, ?_, prepend hp x⟩
  · exact fun h => hx' (List.mem_toFinset.mpr h)
  · rw [List.toFinset_cons]
    apply eq_of_subset_of_card_le (insert_subset hx hsub)
    rw [card_insert_of_notMem hx',hcard,hc]

end Graham.Calc

/-! Degree bounds and the missing adjacent factors of the interval product. -/
namespace Graham.Calc
open MvPolynomial Finset

private theorem lin_w (m i : ℕ) : (w m i).totalDegree ≤ 1 := by
  simp [w]

private theorem lin_pref (m i : ℕ) : (pref m i).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => lin_w m j

private theorem lin_tri (m : ℕ) (f : ℕ → ℕ → Pol m)
    (hf : ∀ i j, (f j i).totalDegree ≤ 1) :
    (∏ j ∈ range m, ∏ i ∈ range j, f j i).totalDegree ≤ ∑ j ∈ range m, j := by
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum ?_)
  intro j _
  apply (totalDegree_finsetProd _ _).trans
  simpa using sum_le_sum (s := range j) (f := fun i => (f j i).totalDegree) (g := fun _ => 1)
    (fun i _ => hf i j)

theorem test_degree (m : ℕ) : (testPoly m).totalDegree ≤ m*(m+1) := by
  have hw : (vdm m (w m)).totalDegree ≤ ∑ j ∈ range m, j :=
    lin_tri m (fun j i => w m j - w m i) (fun i j =>
      (totalDegree_sub _ _).trans (max_le (lin_w _ _) (lin_w _ _)))
  have hz : (intervals m).totalDegree ≤ ∑ j ∈ range m, j :=
    lin_tri m (fun j i => z m j - pref m i) (fun i j =>
      (totalDegree_sub _ _).trans (max_le (lin_pref _ _) (lin_pref _ _)))
  have ht : (∏ i ∈ range m, (w m i - w m m) * (z m i + w m m)).totalDegree ≤ m*2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have h (i : ℕ) : ((w m i - w m m) * (z m i + w m m)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_sub _ _).trans (max_le (lin_w _ _) (lin_w _ _)))
        ((totalDegree_add _ _).trans (max_le (lin_pref _ _) (lin_w _ _))))
    simpa using sum_le_sum (s := range m) (g := fun _ => 2) (fun i _ => h i)
  have he : (∑ j ∈ range m, j) + (∑ j ∈ range m, j) + m * 2 = m * (m+1) := by
    clear hw hz ht
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      nlinarith
  unfold testPoly
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add hw hz)) ht).trans_eq he)

theorem box_degree (m : ℕ) : (box m m).degree = m*(m+1) := by
  simp [box, map_sum, Finsupp.degree_single]

theorem box_le (m : ℕ) (i : Fin (m+1)) : box m m i ≤ m+1 := by
  rw [box,Finsupp.finsetSum_apply]
  by_cases hi : i.val < m
  · rw [sum_eq_single_of_mem i.val (mem_range.mpr hi)]
    · simp [slot, min_eq_left hi.le]
    · intro j hj hji
      have h := mem_range.mp hj
      simp [slot,Fin.ext_iff,min_eq_left h.le,hji]
  · suffices (∑ j ∈ range m, (Finsupp.single (slot m j) (m+1)) i) = 0 by omega
    apply sum_eq_zero
    intro j hj
    have h := mem_range.mp hj
    have hji : j ≠ i.val := by omega
    simp [slot,Fin.ext_iff,min_eq_left h.le,hji]

theorem complete_intervals (m : ℕ) :
    intervals m * (∏ i ∈ range m, w m i) = vdm m (z m) * ∏ i ∈ range m, z m i := by
  unfold intervals vdm
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hx : z m j - pref m j = w m j := by simp [z,pref,sum_range_succ]
  calc
    _ = ∏ i ∈ range (j+1), (z m j - pref m i) := by rw [prod_range_succ,hx]
    _ = _ := by
      rw [prod_range_succ']
      have h : pref m 0 = 0 := by simp [pref]
      rw [h,sub_zero]
      rfl

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem vdm_ne {p m : ℕ} [Fact p.Prime] (f : Pol m →+* ZMod p)
    (u : ℕ → Pol m) (h : f (vdm m u) ≠ 0) :
    ∀ j < m, ∀ i < j, f (u j) ≠ f (u i) := by
  intro j hj i hi
  rw [vdm, map_prod] at h
  have hj' := prod_ne_zero_iff.mp h j (mem_range.mpr hj)
  rw [map_prod] at hj'
  have hi' := prod_ne_zero_iff.mp hj' i (mem_range.mpr hi)
  rwa [map_sub, sub_ne_zero] at hi'

/-- Apply the combinatorial Nullstellensatz over the given residue field, then
read the step and partial sum conditions from the nonvanishing factors. -/
theorem good_of_coeff {p m : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = m+2) (h0 : 0 ∉ A)
    (hn : ¬ (p : ℤ) ∣ (testPoly m).coeff (box m m)) : Good A := by
  let ρ := Int.castRingHom (ZMod p)
  let P := MvPolynomial.map ρ (testPoly m)
  have ht : P.coeff (box m m) ≠ 0 := by
    unfold P
    rw [coeff_map]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hdeg : P.totalDegree = (box m m).degree := by
    apply le_antisymm
    · rw [box_degree]
      exact le_trans (Finset.sup_mono (support_map_subset ρ (testPoly m))) (test_degree m)
    · exact le_totalDegree (mem_support_iff.mpr ht)
  obtain ⟨s, hs, hval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    P (box m m) ht hdeg (fun _ => A) (by
      intro i
      rw [hc]
      exact Nat.lt_succ_of_le (box_le m i))
  let f : Pol m →+* ZMod p := (eval s).comp (MvPolynomial.map ρ)
  have hw (i : ℕ) : f (w m i) ∈ A := by
    simpa [f, w] using hs (slot m i)
  have hw0 (i : ℕ) : f (w m i) ≠ 0 := by
    intro he
    exact h0 (he ▸ hw i)
  have hf : f (testPoly m) ≠ 0 := hval
  rw [testPoly, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
    prod_ne_zero_iff] at hf
  obtain ⟨⟨hdw, hint⟩, ht⟩ := hf
  have hcross (i : ℕ) (hi : i < m) :
      f (w m i) ≠ f (w m m) ∧ f (z m i) + f (w m m) ≠ 0 := by
    have h := ht i (mem_range.mpr hi)
    rwa [map_mul, map_sub, map_add, mul_ne_zero_iff, sub_ne_zero] at h
  have hfull : f (intervals m * (∏ i ∈ range m, w m i)) ≠ 0 := by
    rw [map_mul, map_prod]
    exact mul_ne_zero hint (prod_ne_zero_iff.mpr fun i _ => hw0 i)
  rw [complete_intervals, map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hfull
  obtain ⟨hdz, hz⟩ := hfull
  refine good_of_steps hc (f (w m m)) (fun i => f (w m i)) (hw m) (hw0 m)
    (fun i _ => hw i) (fun i hi => (hcross i hi).1) (vdm_ne f (w m) hdw) ?_ ?_ ?_
  · intro i hi
    simpa only [z, pref, map_sum] using hz i (mem_range.mpr hi)
  · intro i hi
    simpa only [z, pref, map_sum] using (hcross i hi).2
  · intro j hj i hi
    simpa only [z, pref, map_sum] using vdm_ne f (z m) hdz j hj i hi

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem product_modulo {R : Type*} [CommRing R] (x : R) (u v : ℕ → R)
    (s : Finset ℕ) :
    x ∣ (∏ i ∈ s, (u i - x) * (v i + x)) - ∏ i ∈ s, u i * v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    obtain ⟨q,hq⟩ := ih
    refine ⟨(u i - x) * (v i + x) * q + (u i - v i - x) * ∏ j ∈ s, u j * v j, ?_⟩
    linear_combination ((u i - x) * (v i + x)) * hq

private theorem zero_last (m : ℕ) : slot m m ∉ (box m m).support := by
  rw [Finsupp.notMem_support_iff,box,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun i hi => Finsupp.single_eq_of_ne ?_
  rw [mem_range] at hi
  intro he
  have h := congrArg Fin.val he
  simp only [slot,min_self,min_eq_left hi.le] at h
  omega

/-- The box has exponent zero in the last variable, so all terms involving
that variable disappear when its coefficient is taken. -/
theorem specialize (m : ℕ) :
    (testPoly m).coeff (box m m) = (core m).coeff (box m m) := by
  have he : core m = vdm m (w m) * intervals m * (∏ i ∈ range m, w m i * z m i) := by
    rw [core,prod_mul_distrib,prod_pow,← mul_assoc, mul_assoc (vdm m (w m)) (intervals m),
      complete_intervals m]
    ring
  have hd : w m m ∣ testPoly m - core m := by
    rw [he,testPoly,← mul_sub]
    exact dvd_mul_of_dvd_right (product_modulo (w m m) (w m) (z m) (range m)) _
  obtain ⟨q,hq⟩ := hd
  apply sub_eq_zero.mp
  rw [← MvPolynomial.coeff_sub,hq,w,coeff_X_mul',if_neg (zero_last m)]

end Graham.Calc

namespace Graham.Calc

variable {R : Type*} [CommRing R]

def minor (w : ℕ → R) : ℕ → List ℕ → R
  | 0, _ => 1
  | k+1, s => ∑ i ∈ Finset.range s.length,
      (-1 : R)^(s.length-1-i) * (w k)^s[i]! * minor w k (s.eraseIdx i)

private theorem cofactor_sign {n i : ℕ} (h : i ≤ n) :
    (-1 : R)^(n-i) = (-1 : R)^(n+i) := by
  conv_rhs => rw [show n+i = (n-i) + 2*i by omega,pow_add,pow_mul]
  simp

private theorem erase_index {k : ℕ} {s : List ℕ} (hs : s.length = k+1)
    (i : Fin (k+1)) (j : Fin k) :
    (s.eraseIdx i.val)[j.val]! = s[(i.succAbove j).val]! := by
  have hi : i.val < s.length := hs.symm ▸ i.isLt
  have hj : j.val < (s.eraseIdx i.val).length := by
    rw [List.length_eraseIdx_of_lt hi,hs]
    exact j.isLt
  have hij : (i.succAbove j).val < s.length := hs.symm ▸ (i.succAbove j).isLt
  rw [getElem!_pos (s.eraseIdx i.val) j.val hj,getElem!_pos s (i.succAbove j).val hij]
  by_cases h : j.val < i.val
  · rw [List.getElem_eraseIdx_of_lt hj h]
    congr 1
    rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < i from h)]
    rfl
  · have h' := Nat.le_of_not_gt h
    rw [List.getElem_eraseIdx_of_ge hj h']
    congr 1
    rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ j.castSucc from h')]
    rfl

/-- Laplace expansion along the last row, allowing an arbitrary list of exponents. -/
theorem minor_det (w : ℕ → R) (k : ℕ) (s : List ℕ) (hs : s.length = k) :
    minor w k s = (Matrix.of fun i j : Fin k => (w i.val)^s[j.val]!).det := by
  induction k generalizing s with
  | zero => rw [minor,Matrix.det_fin_zero]
  | succ k ih =>
    rw [minor,hs,Finset.sum_range, Matrix.det_succ_row _ (Fin.last k)]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hi : i.val < s.length := hs.symm ▸ i.isLt
    have hu : (s.eraseIdx i.val).length = k := by
      rw [List.length_eraseIdx_of_lt hi,hs,Nat.add_sub_cancel]
    rw [Fin.val_last,Matrix.of_apply,Fin.val_last,Nat.add_sub_cancel,
      cofactor_sign (show i.val ≤ k by omega),ih _ hu]
    congr 2
    ext a b
    rw [Matrix.submatrix_apply,Matrix.of_apply,Matrix.of_apply,Fin.succAbove_last,
      Fin.val_castSucc,erase_index hs]

theorem minor_range (w : ℕ → R) (m : ℕ) :
    minor w m (List.range m) =
      ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (w j - w i) := by
  have he : (Matrix.of fun i j : Fin m => (w i.val)^(List.range m)[j.val]!) =
      Matrix.vandermonde (fun i : Fin m => w i.val) := by
    ext i j
    rw [Matrix.of_apply,Matrix.vandermonde_apply,
      getElem!_pos (List.range m) j.val (by simp),List.getElem_range]
  rw [minor_det _ _ _ List.length_range,he,Matrix.det_vandermonde]
  simp only [← Finset.filter_lt_eq_Ioi,Finset.prod_filter]
  rw [Finset.prod_comm,Finset.prod_range]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.lt_def]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < j.val then w j.val - w i else 1),
    ← Finset.prod_filter]
  have h : (Finset.range m).filter (fun i => i < j.val) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [h]

end Graham.Calc

/-! Extract the final coordinate of the two-minor product, retaining just a
power of the preceding partial sum. -/
namespace Graham.Calc
open MvPolynomial Finset

theorem slot_lt_ne {m k i : ℕ} (hk : k < m) (hi : i < k) : slot m i ≠ slot m k := by
  intro e
  have he : min i m = min k m := congrArg Fin.val e
  omega

theorem pref_notMem {m k : ℕ} (hk : k < m) : slot m k ∉ (pref m k).vars := by
  intro hi
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (vars_sum_subset (range k) (w m) hi)
  rw [w, vars_X, mem_singleton] at he
  exact slot_lt_ne hk (mem_range.mp hi) he.symm

private theorem peel_power {m k : ℕ} (hk : k < m) (n : ℕ) (F : Pol m)
    (hf : slot m k ∉ F.vars) :
    (F * w m k ^ n).coeff (box m (k+1)) =
      if n = m+1 then F.coeff (box m k) else 0 := by
  have hb : box m (k+1) = box m k + Finsupp.single (slot m k) (m+1) :=
    sum_range_succ _ _
  have hbox : box m k (slot m k) = 0 := by
    rw [box, Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro i hi
    exact Finsupp.single_eq_of_ne (slot_lt_ne hk (mem_range.mp hi)).symm
  rw [w, X_pow_eq_monomial, hb]
  by_cases hn : n = m+1
  · subst n
    rw [if_pos rfl, coeff_mul_monomial, mul_one]
  rw [if_neg hn, coeff_mul_monomial']
  split
  · next h =>
      rw [mul_one]
      by_contra he
      have he' := mem_support_notMem_vars_zero (mem_support_iff.mpr he) hf
      have hle := h (slot m k)
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, hbox] at he' hle
      omega
  · rfl

theorem peel {m k : ℕ} (hk : k < m) (a b : ℕ) (F : Pol m) (hf : slot m k ∉ F.vars) :
    (w m k ^ a * z m k ^ b * F).coeff (box m (k+1)) =
      if a ≤ m+1 ∧ m+1 ≤ a+b then
        (Nat.choose b (m+1-a) : ℤ) * (pref m k ^ (a+b-(m+1)) * F).coeff (box m k)
      else 0 := by
  have hz : z m k = w m k + pref m k := by
    unfold z pref
    rw [sum_range_succ,add_comm]
  have hfree (r : ℕ) : slot m k ∉ (pref m k ^ r * F).vars := by
    intro hm
    rcases mem_union.mp (vars_mul _ _ hm) with h|h
    · exact pref_notMem hk (vars_pow _ _ h)
    exact hf h
  have he (i : ℕ) :
      (w m k ^ a * (w m k ^ i * pref m k ^ (b-i) * (b.choose i : Pol m)) * F).coeff
        (box m (k+1)) =
      if a+i = m+1 then (b.choose i : ℤ) * (pref m k ^ (b-i) * F).coeff (box m k)
      else 0 := by
    have hpoly :
        w m k ^ a * (w m k ^ i * pref m k ^ (b-i) * (b.choose i : Pol m)) * F =
        C (b.choose i : ℤ) * (pref m k ^ (b-i) * F * w m k ^ (a+i)) := by
      rw [map_natCast, pow_add]
      ac_rfl
    rw [hpoly, coeff_C_mul, peel_power hk _ _ (hfree _), mul_ite, mul_zero]
  rw [hz, add_pow, Finset.mul_sum, Finset.sum_mul, coeff_sum]
  simp_rw [he]
  split
  · next h =>
      rw [sum_eq_single_of_mem (m+1-a) (mem_range.mpr (by omega))]
      · rw [if_pos (by omega), show b-(m+1-a) = a+b-(m+1) by omega]
      · intro i _ hi
        rw [if_neg (by omega)]
  · next h =>
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      rw [if_neg (by omega)]

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem absent_mul {m : ℕ} {a : Fin (m+1)} {f g : Pol m}
    (hf : a ∉ f.vars) (hg : a ∉ g.vars) : a ∉ (f*g).vars :=
  fun h => (mem_union.mp (vars_mul f g h)).elim hf hg

private theorem absent_minor {m : ℕ} {a : Fin (m+1)} {f : ℕ → Pol m}
    (k : ℕ) (s : List ℕ) (hf : ∀ i < k, a ∉ (f i).vars) :
    a ∉ (minor f k s).vars := by
  induction k generalizing s with
  | zero => simp [minor]
  | succ k ih =>
    rw [minor]
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (vars_sum_subset _ _ h)
    refine absent_mul (absent_mul ?_ ?_) (ih (s.eraseIdx i) (fun j hj => hf j (by omega))) hi
    · intro he
      have hh := vars_pow _ _ he
      simp [vars_neg] at hh
    · exact fun he => hf k (by omega) (vars_pow _ _ he)

noncomputable def tensor (m k : ℕ) (s t : List ℕ) :=
  minor (w m) k s * minor (z m) k t * ∏ i ∈ range k, z m i ^ 2

private theorem no_x {m k : ℕ} (hk : k < m) (i : ℕ) (hi : i < k) :
    slot m k ∉ (w m i).vars := by
  simp [w,slot,Fin.ext_iff]
  omega

private theorem absent_tensor {m k : ℕ} (hk : k < m) (s t : List ℕ) :
    slot m k ∉ (tensor m k s t).vars := by
  have hz (i : ℕ) (hi : i < k) : slot m k ∉ (z m i).vars := by
    intro h
    obtain ⟨j,hj,hmem⟩ := mem_biUnion.mp (vars_sum_subset _ _ h)
    exact no_x hk j (lt_of_lt_of_le (mem_range.mp hj) hi) hmem
  apply absent_mul (absent_mul (absent_minor k s (no_x hk)) (absent_minor k t hz))
  intro h
  obtain ⟨i,hi,hmem⟩ := mem_biUnion.mp (vars_prod _ h)
  exact hz i (mem_range.mp hi) (vars_pow _ _ hmem)

theorem tensor_succ (m k : ℕ) (s t : List ℕ) (u : ℕ) :
    tensor m (k+1) s t * pref m (k+1)^u =
    ∑ i ∈ range s.length, ∑ j ∈ range t.length,
      C ((-1 : ℤ)^(s.length-1-i) * (-1 : ℤ)^(t.length-1-j)) *
      (w m k ^ s[i]! * z m k ^ (t[j]!+2+u) *
        tensor m k (s.eraseIdx i) (t.eraseIdx j)) := by
  unfold tensor
  rw [minor,minor,prod_range_succ,sum_mul,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_pow,map_pow,map_neg,map_one, pow_add, pow_add]
  unfold z
  ring

theorem tensor_coeff {m k : ℕ} (hk : k ≤ m) (s t : List ℕ) (u : ℕ) :
    (tensor m k s t * pref m k ^ u).coeff (box m k) = D m k s t u := by
  induction k generalizing s t u with
  | zero =>
    cases u with
    | zero => simp [tensor,minor,box,D]
    | succ u => simp [tensor,minor,box,D,pref]
  | succ k ih =>
    rw [tensor_succ,D,coeff_sum]
    apply sum_congr rfl
    intro i _
    rw [coeff_sum]
    apply sum_congr rfl
    intro j _
    rw [coeff_C_mul,peel hk _ _ _ (absent_tensor hk _ _)]
    split
    · rw [mul_comm (pref m k ^ _) (tensor ..), ih (by omega)]
      ring
    simp

theorem core_eq (m : ℕ) :
    (core m).coeff (box m m) = D m m (List.range m) (List.range m) 0 := by
  have h := tensor_coeff (m := m) (le_refl m) (List.range m) (List.range m) 0
  rw [pow_zero,mul_one,tensor,minor_range,minor_range] at h
  exact h

end Graham.Calc

/-!
A uniform bound on the signed coefficient recurrence. At most ten terms
remain on either side of the double sum. Removing one from each side
increases the carried exponent by at most nine.
-/
namespace Graham.Calc
open Finset

private theorem abs_short_sum {n : ℕ} (hn : n ≤ 10) (f : ℕ → ℤ)
    {B : ℤ} (hb : 0 ≤ B) (hf : ∀ i < n, |f i| ≤ B) :
    |∑ i ∈ range n, f i| ≤ 10 * B := by
  refine (abs_sum_le_sum_abs f _).trans ?_
  have h := sum_le_card_nsmul (range n) (fun i => |f i|) B
    (fun i hi => hf i (mem_range.mp hi))
  rw [card_range, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb)

private theorem D_bound_aux (m : ℕ) (hm : m ≤ 10) (k : ℕ) (s t : List ℕ)
    (hs : s ⊆ List.range m) (ht : t ⊆ List.range m)
    (hsl : s.length ≤ 10) (htl : t.length ≤ 10)
    (u : ℕ) (hu : u + 9*k ≤ 90) :
    |D m k s t u| ≤ (2 : ℤ)^(99*k) := by
  induction k generalizing s t u with
  | zero =>
    rw [D]
    split <;> simp
  | succ k ih =>
    rw [D]
    let B : ℤ := 2^92 * 2^(99*k)
    have hB : 0 ≤ B := by unfold B; positivity
    have hcap : 10 * (10 * B) ≤ (2 : ℤ)^(99*(k+1)) := by
      rw [show 99*(k+1) = 7+(92+99*k) by omega, pow_add, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by decide : (10:ℤ)*10 ≤ 2^7) hB
    refine le_trans (abs_short_sum hsl _ (by positivity : 0 ≤ 10*B) ?_) hcap
    intro i hi
    apply abs_short_sum htl _ hB
    intro j hj
    have hsi : s[i]! < m := by
      rw [getElem!_pos s i hi]
      exact List.mem_range.mp (hs (List.getElem_mem hi))
    have htj : t[j]! < m := by
      rw [getElem!_pos t j hj]
      exact List.mem_range.mp (ht (List.getElem_mem hj))
    split
    · have hrec := ih (s.eraseIdx i) (t.eraseIdx j)
        (fun _ hx => hs (List.mem_of_mem_eraseIdx hx))
        (fun _ hx => ht (List.mem_of_mem_eraseIdx hx))
        (by rw [List.length_eraseIdx,if_pos hi]; omega)
        (by rw [List.length_eraseIdx,if_pos hj]; omega)
        (s[i]! + (t[j]!+2+u) - (m+1)) (by omega)
      have hch : (t[j]!+2+u).choose (m+1-s[i]!) ≤ 2^92 :=
        (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast hch) hrec (abs_nonneg _) (by positivity)
    · simpa only [abs_zero] using hB

theorem D_bound (m : ℕ) (hm : m ≤ 10) :
    |D m m (List.range m) (List.range m) 0| < (2:ℤ)^1022 := by
  have h := D_bound_aux m hm m (List.range m) (List.range m)
    (fun _ h => h) (fun _ h => h) (by simpa) (by simpa) 0 (by omega)
  exact lt_of_le_of_lt h (pow_lt_pow_right₀ (by decide) (by omega))

end Graham.Calc

namespace Graham.Calc

def can (x : Nat) (k : Nat → Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) (Nat.add x 1) 0 k
def modulus : Nat := Nat.pow 16 256
def subr (a b : Nat) := Nat.mod (Nat.sub (Nat.add a modulus) b) modulus

def removeDigit (a i : Nat) :=
   let p := Nat.pow 16 i
   Nat.add (Nat.mod a p) (Nat.mul p (Nat.div a (Nat.mul 16 p)))

def digit (a i : Nat) := Nat.mod (Nat.div a (Nat.pow 16 i)) 16

def choose : Nat → Nat → Nat
 | 0, _ => 1
 | k+1, n => Nat.div (Nat.mul (Nat.sub n k) (choose k n)) (k+1)

def inner (m : Nat) (f : Nat → Nat → Nat → Nat) (s t v : Nat) : Nat → Nat
 | 0 => 0
 | i+1 =>
   let r := Nat.sub (Nat.add m 1) (digit s i)
   match Nat.ble r v with
    | false => subr 0 (inner m f s t v i)
    | true => subr (Nat.mul (can r (fun x => choose x v))
                   (can (removeDigit s i) (fun u => can (Nat.sub v r) (f u t)))) (inner m f s t v i)

def outer (m k : Nat) (f : Nat → Nat → Nat → Nat) (s t u : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => subr (can (removeDigit t j) (fun t' =>
   can (Nat.add (digit t j) (Nat.add u 2)) (fun v => inner m f s t' v k))) (outer m k f s t u j)

def F (m : Nat) : Nat → Nat → Nat → Nat → Nat
 | 0,_,_,u => match Nat.beq u 0 with | true => 1 | false => 0
 | k+1,s,t,u => outer m (Nat.add k 1) (F m k) s t u (Nat.add k 1)
def start (m : Nat) := Nat.mod 654820258320 (Nat.pow 16 m)
def test (m : Nat) := can (start m) (fun s => F m m s s 0)
end Graham.Calc

/-! Arithmetic of the residue computation. -/
namespace Graham.Calc

theorem can_eq (x : ℕ) (k : ℕ → ℕ) : can x k = k x := rfl

theorem mod_pos : 0 < modulus := by
  decide +kernel

theorem subr_lt (a b : ℕ) : subr a b < modulus := Nat.mod_lt _ mod_pos

private theorem cast_sub_mod_aux (a b M : ℕ) (hb : b < M) :
    (((a + M - b) % M : ℕ) : ZMod M) = (a : ZMod M) - b := by
  rw [ZMod.natCast_mod, Nat.cast_sub (hb.le.trans (Nat.le_add_left _ _)),
    Nat.cast_add, ZMod.natCast_self, add_zero]

theorem subr_cast (a b : ℕ) (hb : b < modulus) :
    (subr a b : ZMod modulus) = (a : ZMod modulus) - b :=
  cast_sub_mod_aux a b modulus hb

theorem choose_eq (k n : ℕ) : choose k n = Nat.choose n k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    change ((n - k) * choose k n) / (k + 1) = Nat.choose n (k + 1)
    rw [ih, Nat.mul_comm, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem inner_lt (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (s t v i : ℕ) :
    inner m f s t v i < modulus := by
  cases i with
  | zero => exact mod_pos
  | succ i =>
    rw [inner]
    split <;> apply subr_lt

theorem outer_lt (m k : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (s t u j : ℕ) :
    outer m k f s t u j < modulus := by
  cases j with
  | zero => exact mod_pos
  | succ j => rw [outer]; apply subr_lt

end Graham.Calc

namespace Graham.Calc

/-- Pack the list from its least significant base-16 digit upwards. -/
def encode (s : List ℕ) := s.foldr (fun a z => a + 16*z) 0

private theorem div_hex {a : ℕ} (ha : a < 16) (z : ℕ) :
    (a + 16*z) / 16 = z := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem digit_encode {s : List ℕ} (hs : ∀ i ∈ s, i < 16) {i : ℕ} (hi : i < s.length) :
    digit (encode s) i = s[i]! := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    cases i with
    | zero =>
      change (a + 16 * encode s) / 1 % 16 = a
      rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [List.getElem!_cons_succ, ← ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
        (Nat.lt_of_succ_lt_succ hi)]
      change (a + 16 * encode s) / (16 ^ (i + 1)) % 16 = encode s / (16 ^ i) % 16
      rw [pow_succ', ← Nat.div_div_eq_div_mul, div_hex ha]

theorem remove_encode {s : List ℕ} (hs : ∀ i ∈ s, i < 16) {i : ℕ} (hi : i < s.length) :
    removeDigit (encode s) i = encode (s.eraseIdx i) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    cases i with
    | zero =>
      change (a + 16 * encode s) % 1 + 1 * ((a + 16 * encode s) / 16) = encode s
      rw [Nat.mod_one, one_mul, zero_add, div_hex ha]
    | succ i =>
      rw [List.eraseIdx_cons_succ]
      change (a + 16 * encode s) % (16 ^ (i + 1)) +
        16 ^ (i + 1) * ((a + 16 * encode s) / (16 * 16 ^ (i + 1))) =
        a + 16 * encode (s.eraseIdx i)
      rw [← ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) (Nat.lt_of_succ_lt_succ hi)]
      rw [pow_succ', Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        ← Nat.div_div_eq_div_mul, div_hex ha, add_assoc, mul_assoc, ← left_distrib]
      rfl

end Graham.Calc

/-! The two alternating sums for the determinant expansion. -/
namespace Graham.Calc
open Finset

private theorem alternating_succ {M : ℕ} (g : ℕ → ZMod M) (k : ℕ) :
    (∑ i ∈ range (k+1), (-1 : ZMod M)^(k+1-1-i) * g i) =
      g k - ∑ i ∈ range k, (-1 : ZMod M)^(k-1-i) * g i := by
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, sub_eq_neg_add,
    ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show k-i = k-1-i+1 by omega, pow_succ]
  ring

theorem inner_eq (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (s t v k : ℕ) :
    (inner m f s t v k : ZMod modulus) =
      ∑ i ∈ Finset.range k, (-1 : ZMod modulus)^(k-1-i) *
        (Nat.choose v (m+1-digit s i) : ZMod modulus) *
        (f (removeDigit s i) t (v - (m+1-digit s i)) : ZMod modulus) := by
  simp only [mul_assoc]
  induction k with
  | zero => simp [inner]
  | succ k ih =>
    rw [alternating_succ (fun i => (Nat.choose v (m+1-digit s i) : ZMod modulus) *
      (f (removeDigit s i) t (v - (m+1-digit s i)) : ZMod modulus)), inner]
    simp only [Nat.add_eq, Nat.sub_eq]
    by_cases h : m+1-digit s k ≤ v
    · simp only [Nat.ble_eq_true_of_le h, subr_cast _ _ (inner_lt ..), ih, can_eq,
        choose_eq, Nat.mul_eq, Nat.cast_mul]
    · have hble : (m+1-digit s k).ble v = false := by simp [← Bool.not_eq_true, Nat.ble_eq, h]
      simp only [hble, subr_cast _ _ (inner_lt ..), ih, Nat.choose_eq_zero_of_lt (lt_of_not_ge h),
        Nat.cast_zero, zero_mul]

theorem outer_eq (m k : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (s t u r : ℕ) :
    (outer m k f s t u r : ZMod modulus) =
      ∑ j ∈ Finset.range r, (-1 : ZMod modulus)^(r-1-j) *
        (inner m f s (removeDigit t j) (digit t j + (u+2)) k : ZMod modulus) := by
  induction r with
  | zero => simp [outer]
  | succ r ih =>
    rw [alternating_succ (fun j => (inner m f s (removeDigit t j) (digit t j + (u+2)) k :
      ZMod modulus)), outer, subr_cast _ _ (outer_lt ..), ih]
    simp only [can_eq,Nat.add_eq]

end Graham.Calc

namespace Graham.Calc
open Finset

theorem fast_eq {m : ℕ} (hm : m ≤ 10) (k : ℕ) (s t : List ℕ)
    (hs : s ⊆ List.range m) (ht : t ⊆ List.range m)
    (hsl : s.length = k) (htl : t.length = k) (u : ℕ) :
    (F m k (encode s) (encode t) u : ZMod modulus) = (D m k s t u : ZMod modulus) := by
  induction k generalizing s t u with
  | zero =>
    cases u with
    | zero => simp [F,D]
    | succ u =>
      have hn : Nat.beq (u+1) 0 = false := by simp [← Bool.not_eq_true,Nat.beq_eq]
      simp [F,D,hn]
  | succ k ih =>
    have hs' (i : ℕ) (hi : i ∈ s) : i < 16 := lt_of_lt_of_le (List.mem_range.mp (hs hi)) (by omega)
    have ht' (i : ℕ) (hi : i ∈ t) : i < 16 := lt_of_lt_of_le (List.mem_range.mp (ht hi)) (by omega)
    rw [F,D,outer_eq,Nat.add_eq,hsl,htl,Int.cast_sum]
    simp_rw [Int.cast_sum]
    rw [sum_comm (s := range (k+1)) (t := range (k+1))]
    apply sum_congr rfl
    intro j hj
    have hj' : j < t.length := by simpa [htl] using hj
    rw [inner_eq, Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i < s.length := by simpa [hsl] using hi
    have hsi : s[i]! < m := by
      rw [getElem!_pos s i hi']
      exact List.mem_range.mp (hs (List.getElem_mem hi'))
    rw [digit_encode hs' hi', digit_encode ht' hj', remove_encode hs' hi', remove_encode ht' hj',
      show t[j]! + (u+2) = t[j]!+2+u by omega]
    split
    · rw [show t[j]!+2+u-(m+1-s[i]!) = s[i]!+(t[j]!+2+u)-(m+1) by omega]
      rw [ih (s.eraseIdx i) (t.eraseIdx j)
        (fun _ hx => hs (List.mem_of_mem_eraseIdx hx))
        (fun _ hx => ht (List.mem_of_mem_eraseIdx hx))
        (by rw [List.length_eraseIdx,if_pos hi']; omega)
        (by rw [List.length_eraseIdx,if_pos hj']; omega)]
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
      ac_rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega : t[j]!+2+u < m+1-s[i]!)]
      simp

theorem test_eq (m : ℕ) (hm : m ≤ 10) :
    (test m : ZMod modulus) = (D m m (List.range m) (List.range m) 0 : ZMod modulus) := by
  have he : start m = encode (List.range m) := by interval_cases m <;> decide
  rw [test,can_eq,he]
  exact fast_eq hm m _ _ (fun _ h => h) (fun _ h => h) List.length_range List.length_range 0

theorem D_of_value {m : ℕ} (hm : m ≤ 10) {c : ℤ} (hc : |c| < (2:ℤ)^1022)
    (hv : (test m : ZMod modulus) = (c : ZMod modulus)) :
    D m m (List.range m) (List.range m) 0 = c := by
  rw [test_eq m hm] at hv
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := (modulus : ℤ))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hv,sub_self]
  · have hb := D_bound m hm
    have hm' : (2:ℤ)^1022 + 2^1022 < (modulus : ℤ) := by decide +kernel
    exact lt_trans (lt_of_le_of_lt (abs_sub _ _) (add_lt_add hb hc)) hm'

end Graham.Calc

namespace Graham.Calc
open Finset

/-- The arithmetic filter is a single gcd. Any prime producing a bad ordering
must divide both the computed coefficient and the factorial of the determinant
bound. All primes in this gcd are too small to contain the set. -/
theorem finish_size {m p B : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = m+2) (h0 : 0 ∉ A) (hm : m ≤ 10)
    (hB : (m+2)^(m+2) < 4^(m+1)*(B+1)^2) {c : ℤ} (hsmall : |c| < (2:ℤ)^1022)
    (ht : (test m : ZMod modulus) = (c : ZMod modulus))
    (hg : Nat.gcd c.natAbs B.factorial ∣ (m+2).factorial ^ 10) : Good A := by
  by_contra hb
  have hpB : p ≤ B := by
    have h := rank_bound h0 hb
    rw [hc,show m+2-1 = m+1 by omega] at h
    by_contra! hlt
    exact hB.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt 2)).trans h)
  have hc' : m+2 < p := by
    have h := card_le_univ (insert (0 : ZMod p) A)
    rw [card_insert_of_notMem h0,ZMod.card,hc] at h
    omega
  apply hb
  apply good_of_coeff hc h0
  rw [specialize, core_eq, D_of_value hm hsmall ht,Int.natCast_dvd]
  intro hd
  have hdiv := Nat.dvd_gcd hd (hp.out.dvd_factorial.mpr hpB)
  exact hc'.not_ge (hp.out.dvd_factorial.mp (hp.out.dvd_of_dvd_pow (hdiv.trans hg)))

set_option maxRecDepth 8192 in
theorem finish_all
    (small : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), 0 ∉ A → A.card ≤ 8 → Good A)
    (v7 : test 7 = 366468) (v8 : test 8 = Nat.sub modulus 359616276)
    (v9 : test 9 = 595372941856) (v10 : test 10 = 18128730243333160)
    {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (h0 : 0 ∉ A) (hn : A.card ≤ 12) : Good A := by
  by_cases hlo : A.card ≤ 8
  · exact small p A h0 hlo
  have cases' : A.card = 7+2 ∨ A.card = 8+2 ∨ A.card = 9+2 ∨ A.card = 10+2 := by omega
  rcases cases' with h|h|h|h
  · exact finish_size (B := 76) (c := 366468) h h0 (by decide)
      (by decide +kernel) (by decide +kernel) (by rw [v7]; decide +kernel) (by decide +kernel)
  · exact finish_size (B := 195) (c := -359616276) h h0 (by decide)
      (by decide +kernel) (by decide +kernel) (by rw [v8]; decide +kernel) (by decide +kernel)
  · exact finish_size (B := 521) (c := 595372941856) h h0 (by decide)
      (by decide +kernel) (by decide +kernel) (by rw [v9]; decide +kernel) (by decide +kernel)
  · exact finish_size (B := 1458) (c := 18128730243333160) h h0 (by decide)
      (by decide +kernel) (by decide +kernel) (by rw [v10]; decide +kernel) (by decide +kernel)

end Graham.Calc

namespace Graham.Calc

/-!
The terms in this file unroll the two finite sums in F at fixed lengths.
The computations are checked by reduction in the kernel. For length ten,
separately checked terms keep the temporary reduction cache small.
-/
namespace Unroll

def element (m : Nat) (f : Nat → Nat → Nat → Nat) (s t v i : Nat) : Nat :=
   let r := Nat.sub (Nat.add m 1) (digit s i)
   match Nat.ble r v with
    | false => 0
    | true => Nat.mul (can r (fun x => choose x v))
                   (can (removeDigit s i) (fun u => can (Nat.sub v r) (f u t)))

theorem inner_step (m : Nat) (f : Nat → Nat → Nat → Nat) (s t v i : Nat) :
    inner m f s t v (i+1) = subr (element m f s t v i) (inner m f s t v i) := by
  rw [inner]
  unfold element
  dsimp only
  cases Nat.ble (Nat.sub (Nat.add m 1) (digit s i)) v <;> rfl

theorem inner_zero (m : Nat) (f : Nat → Nat → Nat → Nat) (s t v : Nat) :
    inner m f s t v 0 = 0 := by rw [inner]

theorem can_eq (x : Nat) (f : Nat → Nat) : can x f = f x := by rfl

def g0 (_s _t u : Nat) := match Nat.beq u 0 with | true => 1 | false => 0

theorem eq_g0 (m : Nat) : F m 0 = g0 := by
  funext s t u
  rw [F]
  rfl

def h1 (m s t v : Nat) : Nat :=
    (subr (element m g0 s t v 0)
    0)

def g1 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h1 m s t')))
    0)

theorem eq_h1 (m s t v : Nat) : inner m g0 s t v 1 = h1 m s t v := by
  simp only [inner_step, inner_zero, h1]

theorem eq_g1 (m : Nat) : F m 1 = g1 m := by
  funext s t u
  rw [F,eq_g0]
  have hh (s t v : Nat) : inner m g0 s t v (Nat.add 0 1) = h1 m s t v := eq_h1 m s t v
  simp only [outer, hh, g1]

def h2 (m s t v : Nat) : Nat :=
    (subr (element m (g1 m) s t v 1)
    (subr (element m (g1 m) s t v 0)
    0))

def g2 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h2 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h2 m s t')))
    0))

theorem eq_h2 (m s t v : Nat) : inner m (g1 m) s t v 2 = h2 m s t v := by
  simp only [inner_step, inner_zero, h2]

theorem eq_g2 (m : Nat) : F m 2 = g2 m := by
  funext s t u
  rw [F,eq_g1]
  have hh (s t v : Nat) : inner m (g1 m) s t v (Nat.add 1 1) = h2 m s t v := eq_h2 m s t v
  simp only [outer, hh, g2]

def h3 (m s t v : Nat) : Nat :=
    (subr (element m (g2 m) s t v 2)
    (subr (element m (g2 m) s t v 1)
    (subr (element m (g2 m) s t v 0)
    0)))

def g3 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h3 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h3 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h3 m s t')))
    0)))

theorem eq_h3 (m s t v : Nat) : inner m (g2 m) s t v 3 = h3 m s t v := by
  simp only [inner_step, inner_zero, h3]

theorem eq_g3 (m : Nat) : F m 3 = g3 m := by
  funext s t u
  rw [F,eq_g2]
  have hh (s t v : Nat) : inner m (g2 m) s t v (Nat.add 2 1) = h3 m s t v := eq_h3 m s t v
  simp only [outer, hh, g3]

def h4 (m s t v : Nat) : Nat :=
    (subr (element m (g3 m) s t v 3)
    (subr (element m (g3 m) s t v 2)
    (subr (element m (g3 m) s t v 1)
    (subr (element m (g3 m) s t v 0)
    0))))

def g4 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 3) (fun t' => can (Nat.add (digit t 3) (Nat.add u 2)) (h4 m s t')))
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h4 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h4 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h4 m s t')))
    0))))

theorem eq_h4 (m s t v : Nat) : inner m (g3 m) s t v 4 = h4 m s t v := by
  simp only [inner_step, inner_zero, h4]

theorem eq_g4 (m : Nat) : F m 4 = g4 m := by
  funext s t u
  rw [F,eq_g3]
  have hh (s t v : Nat) : inner m (g3 m) s t v (Nat.add 3 1) = h4 m s t v := eq_h4 m s t v
  simp only [outer, hh, g4]

def h5 (m s t v : Nat) : Nat :=
    (subr (element m (g4 m) s t v 4)
    (subr (element m (g4 m) s t v 3)
    (subr (element m (g4 m) s t v 2)
    (subr (element m (g4 m) s t v 1)
    (subr (element m (g4 m) s t v 0)
    0)))))

def g5 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 4) (fun t' => can (Nat.add (digit t 4) (Nat.add u 2)) (h5 m s t')))
    (subr (can (removeDigit t 3) (fun t' => can (Nat.add (digit t 3) (Nat.add u 2)) (h5 m s t')))
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h5 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h5 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h5 m s t')))
    0)))))

theorem eq_h5 (m s t v : Nat) : inner m (g4 m) s t v 5 = h5 m s t v := by
  simp only [inner_step, inner_zero, h5]

theorem eq_g5 (m : Nat) : F m 5 = g5 m := by
  funext s t u
  rw [F,eq_g4]
  have hh (s t v : Nat) : inner m (g4 m) s t v (Nat.add 4 1) = h5 m s t v := eq_h5 m s t v
  simp only [outer, hh, g5]

def h6 (m s t v : Nat) : Nat :=
    (subr (element m (g5 m) s t v 5)
    (subr (element m (g5 m) s t v 4)
    (subr (element m (g5 m) s t v 3)
    (subr (element m (g5 m) s t v 2)
    (subr (element m (g5 m) s t v 1)
    (subr (element m (g5 m) s t v 0)
    0))))))

def g6 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 5) (fun t' => can (Nat.add (digit t 5) (Nat.add u 2)) (h6 m s t')))
    (subr (can (removeDigit t 4) (fun t' => can (Nat.add (digit t 4) (Nat.add u 2)) (h6 m s t')))
    (subr (can (removeDigit t 3) (fun t' => can (Nat.add (digit t 3) (Nat.add u 2)) (h6 m s t')))
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h6 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h6 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h6 m s t')))
    0))))))

theorem eq_h6 (m s t v : Nat) : inner m (g5 m) s t v 6 = h6 m s t v := by
  simp only [inner_step, inner_zero, h6]

theorem eq_g6 (m : Nat) : F m 6 = g6 m := by
  funext s t u
  rw [F,eq_g5]
  have hh (s t v : Nat) : inner m (g5 m) s t v (Nat.add 5 1) = h6 m s t v := eq_h6 m s t v
  simp only [outer, hh, g6]

def h7 (m s t v : Nat) : Nat :=
    (subr (element m (g6 m) s t v 6)
    (subr (element m (g6 m) s t v 5)
    (subr (element m (g6 m) s t v 4)
    (subr (element m (g6 m) s t v 3)
    (subr (element m (g6 m) s t v 2)
    (subr (element m (g6 m) s t v 1)
    (subr (element m (g6 m) s t v 0)
    0)))))))

def g7 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 6) (fun t' => can (Nat.add (digit t 6) (Nat.add u 2)) (h7 m s t')))
    (subr (can (removeDigit t 5) (fun t' => can (Nat.add (digit t 5) (Nat.add u 2)) (h7 m s t')))
    (subr (can (removeDigit t 4) (fun t' => can (Nat.add (digit t 4) (Nat.add u 2)) (h7 m s t')))
    (subr (can (removeDigit t 3) (fun t' => can (Nat.add (digit t 3) (Nat.add u 2)) (h7 m s t')))
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h7 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h7 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h7 m s t')))
    0)))))))

theorem eq_h7 (m s t v : Nat) : inner m (g6 m) s t v 7 = h7 m s t v := by
  simp only [inner_step, inner_zero, h7]

theorem eq_g7 (m : Nat) : F m 7 = g7 m := by
  funext s t u
  rw [F,eq_g6]
  have hh (s t v : Nat) : inner m (g6 m) s t v (Nat.add 6 1) = h7 m s t v := eq_h7 m s t v
  simp only [outer, hh, g7]

def h8 (m s t v : Nat) : Nat :=
    (subr (element m (g7 m) s t v 7)
    (subr (element m (g7 m) s t v 6)
    (subr (element m (g7 m) s t v 5)
    (subr (element m (g7 m) s t v 4)
    (subr (element m (g7 m) s t v 3)
    (subr (element m (g7 m) s t v 2)
    (subr (element m (g7 m) s t v 1)
    (subr (element m (g7 m) s t v 0)
    0))))))))

def g8 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 7) (fun t' => can (Nat.add (digit t 7) (Nat.add u 2)) (h8 m s t')))
    (subr (can (removeDigit t 6) (fun t' => can (Nat.add (digit t 6) (Nat.add u 2)) (h8 m s t')))
    (subr (can (removeDigit t 5) (fun t' => can (Nat.add (digit t 5) (Nat.add u 2)) (h8 m s t')))
    (subr (can (removeDigit t 4) (fun t' => can (Nat.add (digit t 4) (Nat.add u 2)) (h8 m s t')))
    (subr (can (removeDigit t 3) (fun t' => can (Nat.add (digit t 3) (Nat.add u 2)) (h8 m s t')))
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h8 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h8 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h8 m s t')))
    0))))))))

theorem eq_h8 (m s t v : Nat) : inner m (g7 m) s t v 8 = h8 m s t v := by
  simp only [inner_step, inner_zero, h8]

theorem eq_g8 (m : Nat) : F m 8 = g8 m := by
  funext s t u
  rw [F,eq_g7]
  have hh (s t v : Nat) : inner m (g7 m) s t v (Nat.add 7 1) = h8 m s t v := eq_h8 m s t v
  simp only [outer, hh, g8]

def h9 (m s t v : Nat) : Nat :=
    (subr (element m (g8 m) s t v 8)
    (subr (element m (g8 m) s t v 7)
    (subr (element m (g8 m) s t v 6)
    (subr (element m (g8 m) s t v 5)
    (subr (element m (g8 m) s t v 4)
    (subr (element m (g8 m) s t v 3)
    (subr (element m (g8 m) s t v 2)
    (subr (element m (g8 m) s t v 1)
    (subr (element m (g8 m) s t v 0)
    0)))))))))

def g9 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 8) (fun t' => can (Nat.add (digit t 8) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 7) (fun t' => can (Nat.add (digit t 7) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 6) (fun t' => can (Nat.add (digit t 6) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 5) (fun t' => can (Nat.add (digit t 5) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 4) (fun t' => can (Nat.add (digit t 4) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 3) (fun t' => can (Nat.add (digit t 3) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h9 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h9 m s t')))
    0)))))))))

theorem eq_h9 (m s t v : Nat) : inner m (g8 m) s t v 9 = h9 m s t v := by
  simp only [inner_step, inner_zero, h9]

theorem eq_g9 (m : Nat) : F m 9 = g9 m := by
  funext s t u
  rw [F,eq_g8]
  have hh (s t v : Nat) : inner m (g8 m) s t v (Nat.add 8 1) = h9 m s t v := eq_h9 m s t v
  simp only [outer, hh, g9]

def h10 (m s t v : Nat) : Nat :=
    (subr (element m (g9 m) s t v 9)
    (subr (element m (g9 m) s t v 8)
    (subr (element m (g9 m) s t v 7)
    (subr (element m (g9 m) s t v 6)
    (subr (element m (g9 m) s t v 5)
    (subr (element m (g9 m) s t v 4)
    (subr (element m (g9 m) s t v 3)
    (subr (element m (g9 m) s t v 2)
    (subr (element m (g9 m) s t v 1)
    (subr (element m (g9 m) s t v 0)
    0))))))))))

def g10 (m s t u : Nat) : Nat :=
    (subr (can (removeDigit t 9) (fun t' => can (Nat.add (digit t 9) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 8) (fun t' => can (Nat.add (digit t 8) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 7) (fun t' => can (Nat.add (digit t 7) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 6) (fun t' => can (Nat.add (digit t 6) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 5) (fun t' => can (Nat.add (digit t 5) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 4) (fun t' => can (Nat.add (digit t 4) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 3) (fun t' => can (Nat.add (digit t 3) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 2) (fun t' => can (Nat.add (digit t 2) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 1) (fun t' => can (Nat.add (digit t 1) (Nat.add u 2)) (h10 m s t')))
    (subr (can (removeDigit t 0) (fun t' => can (Nat.add (digit t 0) (Nat.add u 2)) (h10 m s t')))
    0))))))))))

theorem eq_h10 (m s t v : Nat) : inner m (g9 m) s t v 10 = h10 m s t v := by
  simp only [inner_step, inner_zero, h10]

theorem eq_g10 (m : Nat) : F m 10 = g10 m := by
  funext s t u
  rw [F,eq_g9]
  have hh (s t v : Nat) : inner m (g9 m) s t v (Nat.add 9 1) = h10 m s t v := eq_h10 m s t v
  simp only [outer, hh, g10]

set_option maxHeartbeats 1000000 in
theorem combine
    (q7 : g7 7 106181136 106181136 0 = 366468)
    (q8 : g8 8 1985229328 1985229328 0 = (Nat.sub modulus 359616276))
    (q9 : g9 9 36344967696 36344967696 0 = 595372941856)
    (q10_0 : can (removeDigit 654820258320 0) (fun t' =>
      can (Nat.add (digit 654820258320 0) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 25702341060975280))
    (q10_1 : can (removeDigit 654820258320 1) (fun t' =>
      can (Nat.add (digit 654820258320 1) (Nat.add 0 2)) (h10 10 654820258320 t')) = 435444215266846464)
    (q10_2 : can (removeDigit 654820258320 2) (fun t' =>
      can (Nat.add (digit 654820258320 2) (Nat.add 0 2)) (h10 10 654820258320 t')) = 1616038984003244196)
    (q10_3 : can (removeDigit 654820258320 3) (fun t' =>
      can (Nat.add (digit 654820258320 3) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 972265790488280024))
    (q10_4 : can (removeDigit 654820258320 4) (fun t' =>
      can (Nat.add (digit 654820258320 4) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 5357829905063503464))
    (q10_5 : can (removeDigit 654820258320 5) (fun t' =>
      can (Nat.add (digit 654820258320 5) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 3326529986190661680))
    (q10_6 : can (removeDigit 654820258320 6) (fun t' =>
      can (Nat.add (digit 654820258320 6) (Nat.add 0 2)) (h10 10 654820258320 t')) = 707202425961013804)
    (q10_7 : can (removeDigit 654820258320 7) (fun t' =>
      can (Nat.add (digit 654820258320 7) (Nat.add 0 2)) (h10 10 654820258320 t')) = 1019100355014551480)
    (q10_8 : can (removeDigit 654820258320 8) (fun t' =>
      can (Nat.add (digit 654820258320 8) (Nat.add 0 2)) (h10 10 654820258320 t')) = 199197507282358112)
    (q10_9 : can (removeDigit 654820258320 9) (fun t' =>
      can (Nat.add (digit 654820258320 9) (Nat.add 0 2)) (h10 10 654820258320 t')) = 1286607763014288)
    : test 7 = 366468 ∧
    test 8 = (Nat.sub modulus 359616276) ∧
    test 9 = 595372941856 ∧
    test 10 = 18128730243333160 := by
  have q10 : g10 10 654820258320 654820258320 0 = 18128730243333160 := by
    unfold g10
    exact Eq.trans (congrArg₂ subr q10_9
        (congrArg₂ subr q10_8
        (congrArg₂ subr q10_7
        (congrArg₂ subr q10_6
        (congrArg₂ subr q10_5
        (congrArg₂ subr q10_4
        (congrArg₂ subr q10_3
        (congrArg₂ subr q10_2
        (congrArg₂ subr q10_1
        (congrArg₂ subr q10_0
        (Eq.refl (0 : Nat)))))))))))) (by rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold test
    rw [can_eq, eq_g7, show start 7 = 106181136 by rfl]
    exact q7
  · unfold test
    rw [can_eq, eq_g8, show start 8 = 1985229328 by rfl]
    exact q8
  · unfold test
    rw [can_eq, eq_g9, show start 9 = 36344967696 by rfl]
    exact q9
  · unfold test
    rw [can_eq, eq_g10, show start 10 = 654820258320 by rfl]
    exact q10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem combined :
    test 7 = 366468 ∧
    test 8 = (Nat.sub modulus 359616276) ∧
    test 9 = 595372941856 ∧
    test 10 = 18128730243333160 := by
  have q7 : g7 7 106181136 106181136 0 = 366468 := by decide +kernel
  have q8 : g8 8 1985229328 1985229328 0 = (Nat.sub modulus 359616276) := by decide +kernel
  have q9 : g9 9 36344967696 36344967696 0 = 595372941856 := by decide +kernel
  have q10_0 : can (removeDigit 654820258320 0) (fun t' =>
      can (Nat.add (digit 654820258320 0) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 25702341060975280) := by decide +kernel
  have q10_1 : can (removeDigit 654820258320 1) (fun t' =>
      can (Nat.add (digit 654820258320 1) (Nat.add 0 2)) (h10 10 654820258320 t')) = 435444215266846464 := by decide +kernel
  have q10_2 : can (removeDigit 654820258320 2) (fun t' =>
      can (Nat.add (digit 654820258320 2) (Nat.add 0 2)) (h10 10 654820258320 t')) = 1616038984003244196 := by decide +kernel
  have q10_3 : can (removeDigit 654820258320 3) (fun t' =>
      can (Nat.add (digit 654820258320 3) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 972265790488280024) := by decide +kernel
  have q10_4 : can (removeDigit 654820258320 4) (fun t' =>
      can (Nat.add (digit 654820258320 4) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 5357829905063503464) := by decide +kernel
  have q10_5 : can (removeDigit 654820258320 5) (fun t' =>
      can (Nat.add (digit 654820258320 5) (Nat.add 0 2)) (h10 10 654820258320 t')) = (Nat.sub modulus 3326529986190661680) := by decide +kernel
  have q10_6 : can (removeDigit 654820258320 6) (fun t' =>
      can (Nat.add (digit 654820258320 6) (Nat.add 0 2)) (h10 10 654820258320 t')) = 707202425961013804 := by decide +kernel
  have q10_7 : can (removeDigit 654820258320 7) (fun t' =>
      can (Nat.add (digit 654820258320 7) (Nat.add 0 2)) (h10 10 654820258320 t')) = 1019100355014551480 := by decide +kernel
  have q10_8 : can (removeDigit 654820258320 8) (fun t' =>
      can (Nat.add (digit 654820258320 8) (Nat.add 0 2)) (h10 10 654820258320 t')) = 199197507282358112 := by decide +kernel
  have q10_9 : can (removeDigit 654820258320 9) (fun t' =>
      can (Nat.add (digit 654820258320 9) (Nat.add 0 2)) (h10 10 654820258320 t')) = 1286607763014288 := by decide +kernel
  exact combine q7 q8 q9 q10_0 q10_1 q10_2 q10_3 q10_4 q10_5 q10_6 q10_7 q10_8 q10_9

end Unroll

theorem test7 : test 7 = 366468 := Unroll.combined.1

theorem test8 : test 8 = (Nat.sub modulus 359616276) := Unroll.combined.2.1

theorem test9 : test 9 = 595372941856 := Unroll.combined.2.2.1

theorem test10 : test 10 = 18128730243333160 := Unroll.combined.2.2.2

end Graham.Calc

theorem OMA.solution : OMA.R_erdos_475_R1.H1 := by
  intro p hp A _ hn hA
  exact Graham.Calc.finish_all (fun _ _ B h0 hc => Graham.through_eight B h0 hc)
    Graham.Calc.test7 Graham.Calc.test8 Graham.Calc.test9 Graham.Calc.test10
    A (fun h => hA 0 h rfl) hn
