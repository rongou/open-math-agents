import OMAReductions.R_arxiv_2203_16658_R1_H3_R1
import Mathlib

-- Step arxiv-2203.16658.R1.H3.R1.H1
-- Credit: @lastguru-net for the reduction and adaptation.
-- The size-nine component comes from #261434 and @walterreade's #163347.
-- The zero-sum extension is the deletion argument of Lin, aiXiv 2611.03107v3,
-- Lemma 6.3. We use the parent reduction's append_or_hit lemma.

namespace SeqTransfer

def Sequenceable {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j, i < j → j ≤ l.length →
    (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length

end SeqTransfer

-- Credit: @walterreade, merged PR #163347, arxiv-2203.16658.R1.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/arxiv-2203.16658.R1.H2.lean (via LTS Wiki)
-- The diffuse-poset proof and all certificates below are from that merged file.
-- The adaptation uses the target's DecidableEq instance and converts pointwise
-- membership to List.toFinset equality by extensionality, then applies the size bounds.
-- For performance this adaptation proves bitwise tests for subset, disjointness
-- and symmetric difference and checks a small population-count table in the kernel.
-- The Boolean certificates themselves are unchanged and checked directly by the kernel.

/-!
We prove that every zero-free subset `S` of an abelian group `G` with `4 ≤ S.card ≤ 9` is
sequenceable, following the diffuse-poset reduction of Alspach and Liversidge (2020):
1. Relabel `S` by `Fin n` and pass to the zero-sum diffuse poset `P A ↔ A.sum f = 0`.
2. Prove the all-size-2-atoms case (Lemma 4.1), the `P univ` induction step (Lemma 4.2),
   and base cases `n ≤ 3`.
3. For `4 ≤ n ≤ 9`, `¬ P univ`, and maximum atom size `r ∈ [3, n - 1]`, normalize a largest
   atom to `{0, ..., r - 1}` and verify a finite orbit-branching certificate tree by kernel
   reduction (`rfl`) with a fully proved soundness theorem.
-/

namespace AL2020

open SeqTransfer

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


/-! ## Section 4: Verified orbit-branching certificates for `n = 4..9`, `r = 3..n-1` -/

lemma checkCert_B_same {n r lim full : ℕ} {inc inc' : List ℕ} {c : ℕ} {sigs : List ℕ}
    {rest : List (ℕ × List ℕ)} {col s sig : ℕ} {der : List ℕ} {yes no : Cert}
    (h1 : Nat.ble (Nat.add s 1) lim = true)
    (h2 : Nat.beq (colSig n col s) sig = true)
    (h3 : validColGo col inc ((c, sigs) :: rest) n = true)
    (h4 : runDer n lim der (s :: inc) = some inc')
    (h5 : Nat.beq c col = true)
    (hy : checkCert n r lim full inc' ((c, sigs) :: rest) yes = true)
    (hn : checkCert n r lim full inc ((c, sig :: sigs) :: rest) no = true) :
    checkCert n r lim full inc ((c, sigs) :: rest) (.B col s sig der yes no) = true := by
  simp only [checkCert, h1, h2, h3, h4, h5, hy, hn]

lemma checkCert_B_diff {n r lim full : ℕ} {inc inc' : List ℕ} {c : ℕ} {sigs : List ℕ}
    {rest : List (ℕ × List ℕ)} {col s sig : ℕ} {der : List ℕ} {yes no : Cert}
    (h1 : Nat.ble (Nat.add s 1) lim = true)
    (h2 : Nat.beq (colSig n col s) sig = true)
    (h3 : validColGo col inc ((c, sigs) :: rest) n = true)
    (h4 : runDer n lim der (s :: inc) = some inc')
    (h5 : Nat.beq c col = false)
    (hy : checkCert n r lim full inc' ((c, sigs) :: rest) yes = true)
    (hn : checkCert n r lim full inc ((col, [sig]) :: (c, sigs) :: rest) no = true) :
    checkCert n r lim full inc ((c, sigs) :: rest) (.B col s sig der yes no) = true := by
  simp only [checkCert, h1, h2, h3, h4, h5, hy, hn]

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

private def c_8_3_1 : Cert := (B 286330880 52 33 [] (B 573776128 42 4353 [] (B 1716793872 80 16842752 [122,87] (S [66,65,3,72,10,18,6,48,40,24,559,1219,1226,759] 1967329888) (B 1716793872 96 17825792 [103] (S [20,68,5,48,40,160,65,80,192,10,144,664,1109,1208,1221,1233,1236,639,703,751,536,648,651,1178,1180] 611661328) (B 1716793872 129 16777217 [171,181] (S [48,40,96,160,20,6,33,574,634,1144,1256,751,580,1110,727] 1732576018) (B 1716793872 136 16781312 [188,143] (S [48,34,96,80,144,20,132,629,1138,1236,766,578,1123,747,705] 325404448) (B 1716793872 130 16777232 [182] (S [40,72,96,20,132,5,80,65,192,636,1129,1144,1173,1233,703,521,1101,719,712] 611661328) (B 1716793872 152 16846848 [159] (S [34,66,3,6,72,10,40,24,1123,1126] 627323248) (B 1716793872 24 69632 [31] (S [34,66,3,80,65,17,96,48,112,98,18,160,50,615,1123,1233,1250] 1951798018) (B 1716793872 110 17830160 [68] (S [10,66,3,34,130,48,40,24,12,96,80,1099,1187,1208,743] 1969496848) (S [20,5,80,36,6,48,40,24,580,1109,1236] 1949639008))))))))) (B 573776128 40 4352 [47] (B 1430462720 140 1048848 [] (B 1698898176 158 16781585 [18,58] (S [12,9,5,20,17,34,33,3,72,136,24,80,144,96,160,1101,1109,1123,1225,1240,607,637,751,585,704] 1383482128) (S [10,6,34,3,33,48,36,72,136,134,146,20,84,148,82,70,22,24,26,138,25,11,96,160,530,636,698,700,1054,1075,1123,1138,1190,1226,1238,703,751,704] 1697071888)) (B 1430462720 118 1118225 [66,106] (S [12,9,5,36,33,80,68,20,6,96,48,1053,1189,1236,743] 1969496848) (B 1430462720 126 1118481 [86,74] (S [10,3,36,33,5,34,6,136,24,642,1163,1189,703,656] 1178015008) (S [12,10,6,3,72,136,48,33,96,34,97,50,98,35,24,76,26,14,134,28,82,70,22,578,586,642,650,1054,1099,1102,1114,1166,1178,1226,1228,639] 1931568208)))) (B 573776128 65 257 [117] (B 893661712 132 4352 [197] (S [17,9,3,33,24,41,49,25,19,11,48,40,129,72,66,192,145,56,26,136,144,176,570,669,685,1051,1067,1081,1083,1144,1163,1177,1193,1201,1208,1226,639,671,687,701,649,664,680] 1649885968) (S [33,17,3,48,40,24,129,9,20,12,25,5,21,13,36,132,6,37,96,80,1075,1144,1163,1181,1190,1197,1208,1264,639,743] 1733313043)) (B 573776128 34 4097 [] (B 861155856 192 8192 [226,244,199] (S [10,9,3,65,5,24,20,80,129,18,40,36,96,574,1099,1101,1116,1165,623,687] 1935025168) (S [10,9,3,24,18,20,80,72,66,144,40,82,26,6,134,84,146,28,148,70,22,136,14,192,130,1099,1114,1116,1178,1226,1234,1236,758] 1980908368)) (B 573776128 224 4608 [231] (S [10,9,3,18,6,17,34,33,48,50,49,35,19,40,24,56,42,26,130,66,65,41,25,11,80,144,20,614,630,678,694,754,1051,1054,1075,1123,1137,1138,1139,1146,1187,1201,1202,1203,1210,1226] 660886288) (S [18,17,3,24,9,10,26,25,19,11,48,33,34,50,49,35,40,56,42,41,80,96,112,104,88,66,98,82,145,161,129,65,97,81,146,162,130,67,152,168,208,144,224,160,176,567,1075,1081,1082,1083,1099,1137,1138,1139,1144,1201,1202,1203] 1969492738)))))) (B 286330880 10 17 [] (B 858988560 36 4097 [46] (S [18,66,3,48,33,96,130,131,82,146,194,67,19,160,40,34,50,98,35,6,134,70,22,567,603,615,630,679,694,742,1107,1137,1234,1235,1264] 1918977283) (S [12,9,5,20,17,18,6,36,34,68,69,52,33,37,21,72,40,24,66,132,148,164,196,100,84,13,44,28,65,49,76,134,70,38,542,543,558,559,574,590,591,606,622,654,670,686,718,1053,1069,1077,1078,1101,1110,1126,1140,1141,1144,1174,1190,1222,1252,1268,575] 1902269248)) (B 286330880 48 32 [55] (B 287444992 192 32 [247,240,199] (S [12,10,6,40,36,572,1102] 1931830288) (S [12,10,6,20,18,36,34,72,68,76,66,74,70,14,3,96,40,132,100,44,591,1054,1070,1102,1110,1126,1174,1190,1228,1230] 1982149648)) (S [12,10,6,20,18,36,34,48,40,24,68,66,26,17,9,3,67,50,42,65,33,49,41,25,35,19,72,11,80,96,70,52,44,28,38,22,14,100,84,138,76,146,162,194,130,98,82,140,74,148,164,196,132,136,144,160,192,134,1054,1070,1078,1102,1110,1126,1144,1166,1174,1190,1222] 1919226928))))
set_option maxHeartbeats 4000000 in
private lemma h_8_3_1 : checkCert 8 3 256 255 [7] [(286330880,[2])] c_8_3_1 = true := by decide +kernel
private lemma hcert_8_3 : checkCert 8 3 (2 ^ 8) (2 ^ 8 - 1) [2 ^ 3 - 1] (initExcOrb 8 3) c_8_3_1 = true :=
  h_8_3_1

private def c_8_4_2 : Cert := (B 857870592 26 273 [] (B 1716793872 66 16777232 [126,100] (B 1985229328 160 269484032 [226,186,175] (S [603] 610613008) (B 1985229328 176 269549568 [242,191,165,131,231] (B 1985229328 200 285216768 [] (S [134,36,12,44,34,10,42,6,38,14] 1192567648) (B 1985229328 216 285282304 [] (S [134,36,12,44,34,10,42,6,14,648,1198] 913645888) (S [35,18,6,22,38,5,34,3,19,7,1079] 929321488))) (B 1985229328 93 16847105 [] (B 1985229328 236 286265600 [136,202] (C [24,12,28,76,9,25,5,72,13,532] 93) (B 1985229328 237 286265601 [137,203] (C [24,73,12,28,76,9,25,5,72,13] 93) (S [751] 1733439553))) (B 1985229328 248 286330880 [] (B 1985229328 162 269484048 [] (S [] 1611814708) (B 1985229328 178 269549584 [] (B 1985229328 20 65792 [106,86,40,208,223,137,203,157,197,237] (S [] 1165124368) (C [96,80,112,72,104,24,88,56,552,560] 248)) (S [] 391406128))) (B 1985229328 253 286331137 [153,193,219] (S [80,72,24,88,68,200,84,12,76,28,621] 1464033808) (S [] 1967350273)))))) (B 1716793872 114 17891344 [] (B 1985229328 194 285212688 [254,140,228] (B 1985229328 216 285282304 [38] (B 1985229328 125 17895681 [65,103,205,91] (S [688] 878080033) (S [24,12,28,76,9,25,5,592,607,608,623,671,687,585,656,672,698,584] 1967350273)) (S [134,146,162,52,148,18,50,6,22,550,671,1206] 1416847618)) (B 1985229328 103 17826065 [] (B 1985229328 144 268500992 [247,159,133] (S [134,138,12,44,140,10,42,6,136,14,612] 1683125008) (B 1985229328 238 286265616 [] (S [] 1098273283) (B 1985229328 246 286327056 [132,158] (B 1985229328 80 16842752 [212,166,34,95,69] (S [] 1951556368) (B 1985229328 208 285278208 [38,223,65,91,197,125] (S [552] 591877648) (S [] 1952527648))) (B 1985229328 239 286265617 [136,224,250] (S [548] 1880319298) (S [] 1192645168))))) (B 1985229328 109 17830145 [] (B 1985229328 248 286330880 [] (B 1985229328 238 286265616 [] (S [575,616,656,671,645] 879846688) (S [616,639,766] 1194481168)) (B 1985229328 249 286330881 [] (S [66,74,9,3,98,194,130,548,575,577,585,608,639,648,688,703,704,705,549,579,584] 1163948338) (B 1985229328 251 286330897 [137,225] (S [131,66,18,82,194,130,3,19,138,200,98,10,74,42,6,7,575,577,579,580,603,1235,549,552,581,584,607,1258,529] 1966489888) (S [639,751,736,762] 1933926418)))) (B 1985229328 230 286261520 [] (B 1985229328 144 268500992 [159,133,247,103,17,142] (C [] 144) (S [608,639,671,736,762,766,645,759] 1931829508)) (B 1985229328 125 17895681 [65,91] (B 1985229328 136 268439552 [201,250,224,239,38,103,174] (C [] 103) (B 1985229328 216 285282304 [] (S [72,68,12,130,10,6,136,14,44,9,5,13,546,548,550,656,671,735,762,766,644,645,652,736] 1344501268) (B 1985229328 248 286330880 [] (S [672,676,688,736,751,763] 1683100528) (S [] 1933988368)))) (B 1985229328 231 286261521 [] (S [138,12,130,10,74,6,14,42,635,639,677,703,736,740,762,766,579,609,646,648,652] 1165111648) (B 1985229328 239 286265617 [224,250,136,103] (C [] 103) (S [575,608,638,639] 1902452788)))))))) (B 1716793872 136 16781312 [] (B 1985229328 176 269549568 [191,55,165,131] (B 1985229328 80 16842752 [211,245,216,95,69,205] (C [20,18,6,22,17,5,21,3,19,7] 55) (B 1985229328 210 285278224 [] (S [548,758,582] 907486288) (B 1985229328 232 286265344 [96,227,122,111] (S [532,731] 1965253648) (S [638,731,612] 592929808)))) (B 1985229328 210 285278224 [] (B 1985229328 182 269549840 [] (S [575,671,703,549] 1678799443) (S [548,575,702,549] 1631941168)) (B 1985229328 242 286326800 [] (S [624,638,703,766] 1985102083) (B 1985229328 254 286331152 [118,228,194] (S [131,6,129,134,5,3,132,7,575,671,549,645] 1627551028) (S [575,549] 1632064288))))) (B 1716793872 137 16781313 [] (B 1985229328 65 16777217 [91,125] (B 1985229328 244 286327040 [] (S [] 1931830288) (B 1985229328 254 286331152 [228,194] (S [70,74,12,44,10,42,6,72,14,588,672,687,1134,550] 927355393) (S [671,703,763] 1649701648))) (B 1985229328 67 16777233 [127,101,112,249] (B 1985229328 160 269484032 [89,227,186,175,38] (S [80,72,24,88,152,84,12,144,28,532] 359088928) (S [548] 1631941408)) (B 1985229328 96 17825792 [233,122,111] (S [18,6,22,5,34,3,19,7,532,550,669] 1982866753) (B 1985229328 109 17830145 [] (B 1985229328 186 269553680 [160,175,38] (C [40,36,12,44,33,9,41,5,37,13] 109) (S [703,765] 1611887698)) (B 1985229328 181 269549825 [] (S [575,638,639,549] 1696609393) (S [575,671,703] 1951531873)))))) (B 1716793872 194 33554448 [254,228] (B 1716793872 216 33624064 [38] (B 1716793872 104 17829888 [150] (S [72,137,12,76,9,73,5,136,13,592,607,652,687,672,698] 1165189633) (S [72,137,12,9,73,5,136,13,588,592,607,652,687,672,698] 1165189633)) (S [70,74,12,44,10,42,6,72,14,588,1134] 1416847618)) (B 1716793872 202 33558544 [] (B 1716793872 104 17829888 [] (B 1985229328 80 16842752 [95,69] (S [548,750,646] 1397186848) (B 1985229328 144 268500992 [248,159,133,237] (S [577,622] 1918133008) (B 1985229328 208 285278208 [223,21,197,125,65,132,158,91,236] (S [36,20,52,84,18,50,6,80,22,560] 928399888) (S [751] 1952527648)))) (B 1716793872 40 1052672 [20,222,196,236] (S [80,72,24,88,152,17,136,9,73,25,711,725,751] 1375958593) (B 1716793872 122 17895440 [96,111] (S [18,6,22,5,34,3,19,7,532,550] 1935954448) (B 1716793872 127 17895697 [101,67,112] (S [96,100,66,98,6,72,104,12,532,548,672,704,734,747,545,571,580,708] 1131766288) (B 1716793872 55 1114385 [] (B 1716793872 132 16777472 [158] (S [152,168,200,136,72,40,104,24,88,56] 1666662928) (B 1716793872 148 16843008 [] (S [152,168,136,72,40,104,24,88,56,560,762] 1702052368) (S [40,73,10,42,9,66,3,72,104,68,12,132,532,545,548,549,560,608,638,672,702,704,762,766,612,676] 1114989328))) (S [152,168,136,72,40,104,24,88,56,560] 1983201568)))))) (B 1716793872 109 17830145 [] (B 1985229328 80 16842752 [95,69,40,120,20,75] (C [] 80) (B 1985229328 218 285282320 [192,252,207] (S [581,609,639] 1912820833) (S [608,612,639,751,736] 1899382048))) (B 1716793872 111 17830161 [96,122] (B 1985229328 176 269549568 [191,165,131,227] (S [72,68,12,130,66,10,74,6,136,14,40,36,34,42] 1160188768) (S [48,36,52,34,18,50,6,22,532,550] 1967264608)) (B 1716793872 125 17895681 [65,91] (B 1985229328 118 17891600 [] (B 1985229328 176 269549568 [241,191,165,131] (S [] 879063568) (B 1985229328 250 286330896 [224,239,174] (S [532,617] 879044368) (S [672,703,737] 625357168))) (B 1985229328 250 286330896 [224,239,174] (S [] 1649678128) (S [] 1930839328))) (B 1716793872 144 16842752 [159,133] (B 1985229328 112 17891328 [245,127,101,67,211] (S [] 1634927188) (S [134,138,12,44,140,10,42,6,136,14,638,612] 1683125008)) (B 1716793872 176 17891328 [191,165,131] (B 1985229328 117 17891585 [] (S [638] 1882347073) (S [638] 1179779953)) (B 1716793872 181 17891585 [] (S [] 1683096433) (B 1716793872 253 34672897 [193,219] (S [73,81,24,56,88,72,9,80,529,601,608,1145] 1918133008) (S [575] 1951531873)))))))))))))) (B 857870592 104 4368 [] (B 1698898176 36 65552 [24] (B 1698898176 226 17891329 [250,146,182] (S [] 1917149488) (B 1698898176 192 17825792 [216,228,252,207,148] (S [579,603,643,667] 1947350278) (B 1698898176 234 17891585 [130,154,166,190] (B 1985229328 84 16843008 [214] (S [639] 1196631568) (B 1985229328 244 286327040 [208,223,69,93,199] (S [] 1196631568) (S [] 642085648))) (B 1698898176 238 17891601 [202,134,158] (S [703] 1416847888) (B 1698898176 254 17895697 [230,218,150,194] (S [] 609706753) (S [] 1985032768)))))) (B 1698898176 144 16781312 [248,159] (S [24,20,12,28,18,10,26,6,22,14,622,637] 1967264608) (B 1698898176 176 16846848 [191,131,235] (B 1698898176 158 16781585 [33,202] (S [644] 1197679888) (S [40,36,12,44,9,41,5,37,13,545,1197,530] 1985033248)) (B 1698898176 182 16846865 [] (B 1985229328 164 269484288 [18,122] (B 1985229328 226 286261264 [] (S [66,6,134,5,130,3,132,7,701,747,641,643] 878080528) (S [637,639,577,579,595] 879063328)) (S [560,637,638,639,646] 1196568928)) (B 1698898176 190 16847121 [130,234] (S [639] 1196570128) (B 1698898176 254 17895697 [150,194] (S [] 1951531873) (S [637] 1951535968))))))) (B 857870592 18 257 [] (B 1430462992 216 2101504 [] (B 1716793872 127 17895697 [109,67,112] (S [12,130,66,10,74,6,70,567,571,580,584,704,762] 1416828448) (B 1716793872 246 34668816 [228] (B 1716793872 96 17825792 [132,150,114,111] (S [582] 1668629008) (S [] 1936015888)) (S [148,80,48,208,100,20,84,52,624,688] 1984057648))) (B 1430462992 192 2097152 [210,252,207] (B 1430462992 106 1114384 [] (S [12,44,9,41,5,37,13,10,42,6,38,14,548,552,639,624,652,1197] 1685279008) (B 1430462992 127 1118737 [109,67,112,140,158] (C [69,73,12,44,76,9,41,5,37,13] 109) (S [12,44,34,10,42,6,38,14,548,552] 1952665888))) (B 1430462992 208 2101248 [223,205] (B 1430462992 72 1048832 [133,151,90] (S [687,672] 1702052368) (S [552] 1983140128)) (B 1430462992 248 2167040 [] (B 1716793872 127 17895697 [109,67,112,136,203,154] (S [] 1685213968) (C [152,80,48,208,104,24,88,56,624,688] 248)) (B 1430462992 250 2167056 [232] (B 1716793872 127 17895697 [109,67,112,138] (S [548,602,672] 1685279248) (S [] 1984057648)) (B 1430462992 127 1118737 [109,67,112] (S [96,194,100,66,34,98,6,70,38,571,580] 880169488) (B 1430462992 254 2167312 [236,194] (S [548,630] 1416847618) (S [] 1984123168)))))))) (B 857870592 24 272 [36] (B 1430462720 86 1052689 [] (B 1985229328 200 285216768 [236] (S [639,579] 1462002448) (B 1985229328 232 286265344 [] (B 1985229328 110 17830160 [74] (S [96,80,48,66,34,98,18,82,639,704,747,762,624,673] 927293728) (S [40,34,10,42,33,9,41,3,72,11,766] 1980977188)) (B 1985229328 55 1114385 [19] (B 1985229328 204 285217024 [223,137,199,208,244,173] (S [] 594888208) (S [40,34,10,42,33,9,41,3,35,11,639,735] 1929466978)) (B 1985229328 248 286330880 [224,239,203] (B 1985229328 189 269553921 [153,165,129,74,110,215] (S [] 827737888) (S [677] 1462002448)) (B 1985229328 252 286331136 [216,228,192,207] (B 1985229328 98 17825808 [122] (S [] 1969427008) (S [531,639,723] 1075930483)) (S [639] 1936015888)))))) (B 1430462720 232 2162944 [] (B 1430462720 196 2097168 [220] (B 1430462720 126 1118481 [90,102,66] (S [727,531] 658920208) (B 1430462720 138 1048833 [174] (S [703,762,624] 1951621648) (S [] 1465987648))) (B 1430462720 212 2101264 [] (B 1430462720 66 1048577 [102,90,126] (S [72,68,65,9,132,5,136,13,641,735,751,765,705] 1415802913) (B 1430462720 98 1114113 [122] (S [20,18,6,22,17,5,21,3,68,7] 1934909968) (S [96,66,34,98,65,33,97,3,160,40,72,80,48,130,18,704,766,1251] 1197560578))) (B 1430462720 110 1114385 [74] (S [704,762] 1416847888) (B 1430462720 244 2166800 [208,223,199] (B 1430462720 140 1048848 [83,119] (S [40,34,10,42,33,9,41,3,72,11] 1948661008) (S [] 355935808)) (S [40,34,10,42,33,9,41,3,72,11] 1193693968))))) (B 1430462720 94 1052945 [70] (B 1985229328 192 285212672 [228,216,252,207,137,173] (S [] 1447194928) (B 1985229328 224 286261248 [248,239,169,203] (B 1985229328 212 285278464 [] (S [] 1400247328) (S [] 1984042288)) (B 1985229328 106 17829904 [] (B 1985229328 119 17891601 [49,83] (S [96,80,48,112,66,34,98,18,82,50] 896930848) (S [639,740] 1935032848)) (S [96,72,40,104,66,34,98,10,74,42] 1985155648)))) (B 1430462720 126 1118481 [90,102,66] (B 1985229328 248 286330880 [224,239,173,137,203] (S [] 1698853648) (B 1985229328 253 286331137 [217,229,193] (S [] 1463173648) (S [] 1966490113))) (B 1430462720 127 1118482 [91,103,67,112] (S [20,18,6,22,17,5,21,3,19,7] 1697727088) (B 1430462720 254 2167057 [218,230,194] (S [20,18,6,22,17,5,21,3,68,7] 1966490113) (B 1430462720 252 2167056 [216,228,192,207] (S [645] 1463968048) (S [72,10,9,3,136,11,20,18,6,17,5,68,7,577,578,641,642,1227,751,736] 1966490128)))))))) (B 857870592 96 4352 [111] (B 1412567296 136 1048592 [232] (S [20,18,6,22,17,5,21,3,68,7,626,630,1111,735] 1984123168) (B 1412567296 200 1114128 [] (S [] 1933976848) (B 1412567296 216 1114384 [] (S [24,20,12,28,18,10,26,6,22,14] 1466057488) (S [24,20,12,28,18,10,26,6,22,14,17,5,21,3,36,7,1182] 1935954448)))) (B 857870592 72 4112 [] (B 1412636928 224 1118208 [239,167] (S [621,642] 1685279248) (B 1412636928 228 1118224 [] (S [20,18,6,22,17,5,21,3,36,7,1079] 1952600848) (B 1412636928 254 1122577 [182,194] (S [] 1969373953) (S [20,18,6,22,17,5,21,3,36,96,80,68,100,84,52,560,1079,639,624] 1969373968)))) (B 857870592 232 8464 [] (B 1430462720 196 2097168 [] (B 1430462720 176 1118208 [191,131] (S [48,36,20,52,34,18,50,6,38,22,54,33,17,49,5,37,21,53,3,35,19,68,7,39,23] 929321488) (S [24,20,12,28,18,10,26,6,22,14] 1464033808)) (B 1430462720 212 2101264 [] (B 1430462720 162 1114113 [] (S [] 1685279248) (B 1430462720 242 2166785 [] (S [24,20,12,28,18,10,26,6,22,14] 305428048) (S [24,20,12,28,17,9,25,5,21,13] 360071968))) (S [40,34,10,42,33,9,41,3,72,11,36,12,44,6,14,96,80,196,132,68,100,20,84,52] 1193693968))) (B 857870592 224 8448 [239] (S [40,36,12,44,33,9,41,5,37,13,34,10,42,6,38,14,1197,578] 1952666128) (B 857870592 126 4641 [66] (S [36,20,52,33,17,132,5,37,21,96,80,68,100,84,136,72,40,104,24,88,56,560,1205] 928399888) (B 857870592 127 4642 [67,112] (B 1126306048 252 70176 [140,192,207] (S [] 1463173408) (S [24,20,12,28,18,10,26,6,22,14] 1702052368)) (S [40,36,12,44,33,9,41,5,37,13,34,10,42,3,136,11] 1896043108)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_8_4_2 : checkCert 8 4 256 255 [60,15] [(286326784,[2,3])] c_8_4_2 = true := by decide +kernel
private def c_8_4_3 : Cert := (B 286326784 22 18 [] (B 858915088 36 4112 [] (B 1430454800 42 65553 [] (B 1716793872 144 16842752 [186,180,159,137,173] (S [68,133,6,70,134,5,130,3,132,7,12,140,10,14,622,750,766] 1161257488) (S [80,18,82,10,74,26,536,578,584,642,703,735,751,1242,720,736] 1967284528)) (B 1430454800 98 1114128 [] (B 1698890256 174 16843025 [138] (S [536,577,584,766,592] 1966171168) (S [641,648] 1666282048)) (B 1430454800 110 1114385 [74] (S [66,18,3,67,19,34,33,96,48,98,82,50,146,162,194,35,99,83,51,529,577,607,639,641,642,695,592,624,1235] 1963025443) (S [146,18,82,10,26,162,40,34,98,42,536,577,578,586,642,650,702,1242] 1934713408)))) (B 858915088 100 8208 [] (B 1413677584 80 69632 [95,73] (S [48,148,24,132,36,20,52,12,44,28,703,765] 1951544848) (B 1413677584 210 1118224 [] (S [703] 1951490608) (B 1413677584 144 1052672 [244,159,137,237] (S [134,36,12,44,34,10,132,6,38,14,584,622] 1181962768) (B 1413677584 114 135184 [] (B 1413677584 192 1114112 [214,207] (S [766] 1447195408) (B 1413677584 194 1114128 [] (S [703] 1196515888) (B 1413677584 238 1179921 [138] (S [552,735] 1732334368) (S [735] 1197560368)))) (S [96,80,48,112,66,34,98,18,82,50,735] 1952535088))))) (B 858915088 133 4113 [] (B 1700016656 80 1114112 [213,95,73] (S [134,36,12,130,34,10,132,6,38,14,70,66,68,1198] 1948668208) (B 1700016656 96 2097152 [229,118,111] (S [663] 1175614723) (B 1700016656 114 2162704 [247,225] (B 1700016656 136 16781312 [250,158] (S [48,40,24,68,36,20,52,12,80,28] 1983140368) (B 1700016656 138 16781328 [] (S [96,68,36,100,66,34,98,6,70,38,561,671,687,1254,529] 643252528) (S [96,68,36,100,66,34,98,6,70,38,166,198,134,12,162,194,108,10,164,196,106,102,14,78,46,130,132,1254] 1930585408))) (B 1700016656 226 18874384 [] (S [671,672,735] 1685148163) (B 1700016656 175 17830161 [42,160,182] (S [40,36,12,44,33,9,41,5,37,13,34,6,38,3,35,7] 1192583683) (B 1700016656 254 18944272 [232] (S [70,36,12,66,34,10,68,6,38,14,96,100,98,624,1134,1254] 880169473) (S [134,36,12,130,34,10,132,6,38,14,96,166,198,68,100,162,194,66,98,164,196,70,102,78,46,82,50,639,751,736] 1179742768))))))) (B 858915088 212 8464 [] (B 1430454800 48 69632 [63,41,253,205] (C [133,68,12,76,140,9,73,5,69,13] 205) (S [131,66,10,74,138,9,130,3,67,134,12,6,70,142,166,198,68,36,76,44,34,98,42,106,38,102,78,704,758,736] 1160208688)) (B 858915088 80 4352 [95,73] (S [134,36,12,44,34,10,42,6,38,14,70,703,1198] 1951556368) (B 858915088 126 8481 [104] (S [96,80,48,112,66,34,98,18,82,50,68,36,100,20,84,52,735] 658919728) (B 858915088 118 8480 [96,111] (S [133,20,12,28,140,9,132,5,21,13,37,44,36,735,740,741,748,1181] 1984058113) (B 858915088 136 4097 [158] (S [36,34,6,70,5,37,3,35,12,44,10,42,38,577,599,608,639,735,1127,624] 1197691408) (B 858915088 252 12561 [] (S [40,36,12,44,34,10,42,6,38,48,98,66,18,50,608] 1952665888) (B 858915088 254 12577 [232] (S [134,68,36,100,66,34,98,6,70,38,37,20,12,28,44,9,5,21,13,48,40,101,69,52,60,33,108,76,84,53,45,29,574,1254] 1984123393) (S [48,40,100,68,36,20,52,12,44,28,148,80,132,84,735] 1984058128))))))))))) (B 286326784 56 33 [] (B 857870336 100 4353 [] (B 1698898176 66 1048577 [122] (S [80,72,24,68,84,12,76,28,532,573,644,700] 1931887888) (B 1698898176 144 16781312 [244,159] (S [622] 1733440528) (B 1698898176 180 16846864 [] (S [40,73,10,42,74,9,41,3,35,11,36,12,44,140,6,38,14,24,138,28,26,22] 1193358688) (B 1698898176 188 16847120 [132] (S [40,73,10,42,74,9,41,3,35,11] 1948476688) (S [] 1951543648))))) (B 857870336 36 257 [] (S [20,69,6,22,70,5,21,3,19,7,96,162,40,104,168,34,98,10,74,42] 1934713408) (B 857870336 72 4112 [] (S [20,18,6,22,17,5,21,3,19,7,40,36,12,44,34,10,42,38,14] 1731350848) (B 857870336 192 8192 [248,207] (S [24,18,10,26,17,9,25,3,19,11,20,12,28,6,22,14,574] 1462125328) (B 857870336 200 8208 [] (B 857870336 96 4352 [111] (S [20,18,6,22,17,5,21,3,19,7,24,12,28,10,26,14] 1966490128) (S [40,36,12,44,34,10,42,6,38,14] 1985159488)) (S [20,18,6,22,17,5,21,3,19,7,40,36,12,44,34,10,42,38,14,142,72,104,170,100,76,108,172,98,74,106,70,102,78,46,140,168] 1983009088)))))) (B 286326784 20 17 [] (S [10,42,74,9,3,11,138,104,98,14,142,68,36,12,76,44,108,106,6,70,38,102,78,46,140,100,546,552,574,578,584,606,630,636,670,1131,1258] 1935823168) (B 286326784 232 49 [] (S [36,34,6,38,33,5,37,3,35,7,135,68,100,66,98,70,102,65,97,69,101,67,99,71,39,134,140,72,24,88,20,84,12,76,28] 1131816208) (B 286326784 96 32 [111] (S [24,20,12,28,18,10,26,6,22,14,17,5,21,3,19,7,1182] 1983201808) (S [20,18,6,22,17,5,21,3,19,7,48,36,52,34,50,38,54,33,49,37,53,35,51,39,23,96,80,135,68,100,84,116,66,98,82,114,70,102,86,129,65,97,81,113,69,101,85,130,67,99,83,132,71,144,160,192,134,142,72,40,104,24,88,56,12,76,44,108,28,92,60,10,74,42,106,26,90,58,136,14,78,46,30,140] 929190928))))))
set_option maxHeartbeats 4000000 in
private lemma h_8_4_3 : checkCert 8 4 256 255 [15] [(286326784,[34,2,3])] c_8_4_3 = true := by decide +kernel
private def c_8_4_1 : Cert := B 286326784 60 34 [] c_8_4_2 c_8_4_3
private lemma h_8_4_1 : checkCert 8 4 256 255 [15] [(286326784,[2,3])] c_8_4_1 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_8_4_2 h_8_4_3
private lemma hcert_8_4 : checkCert 8 4 (2 ^ 8) (2 ^ 8 - 1) [2 ^ 4 - 1] (initExcOrb 8 4) c_8_4_1 = true :=
  h_8_4_1

private def c_8_5_1 : Cert := (B 286261248 44 18 [] (B 857739520 120 4369 [] (B 1698898176 118 1118225 [] (B 1985229328 132 268435712 [252,208] (S [608] 1982141248) (B 1985229328 228 286261504 [] (B 1985229328 48 1114112 [70,72] (S [718,764] 1197806128) (B 1985229328 130 268435472 [250,174] (S [580,562] 1731543568) (S [750] 392512048))) (B 1985229328 245 286327041 [] (S [608,639] 1912870483) (B 1985229328 253 286331137 [133,209] (S [] 1444152178) (S [637] 1918255153))))) (B 1698898176 132 16777232 [252,208] (B 1698898176 110 1114385 [66,198] (S [587] 1165373728) (S [] 1697719408)) (B 1698898176 228 17891344 [] (B 1698898176 54 69649 [] (S [764] 1984241713) (B 1698898176 48 69632 [72] (S [590] 1981895488) (S [764] 1984241968))) (B 1698898176 244 17895440 [] (B 1698898176 68 1048592 [176] (B 1698898176 250 17895681 [74,130,198,174] (S [651] 1416049168) (S [638,691,698,703,766,659] 896942368)) (B 1698898176 72 1048832 [48,196] (B 1698898176 102 1114129 [] (S [] 1400259088) (S [566] 1965429568)) (B 1698898176 160 16842752 [84,191,147] (S [] 895959328) (S [] 1965437968)))) (B 1698898176 246 17895441 [] (B 1985229328 253 286331137 [133,209] (S [592,642] 1730483008) (S [637] 1918255153)) (B 1698898176 254 17895697 [134,210] (S [637] 1918255153) (S [638] 1918255408))))))) (B 857739520 54 274 [] (B 1430336016 124 1118480 [80] (B 1985229328 160 269484032 [240,191,137,147,217] (S [602] 627520528) (B 1985229328 232 286265344 [] (S [648,702,703,749,765,766,641,705] 1900029283) (B 1985229328 233 286265345 [] (B 1985229328 254 286331152 [174,130,200,210,33,243,163,113] (S [582] 880169473) (S [] 557078128)) (B 1985229328 253 286331137 [173,129,209,183] (S [] 928392208) (S [639] 1966474273))))) (B 1430336016 68 1048832 [] (B 1698771472 248 17895440 [] (B 1985229328 112 17891328 [136,204,190,146,214] (S [545,691] 911680528) (S [] 1984238368)) (B 1698771472 200 17829888 [254,186,210] (S [590] 1464218113) (B 1698771472 232 17895424 [] (S [638,648,672,702,703,749,764,766,658,659,705] 1983979603) (B 1698771472 125 1118481 [57,81] (B 1985229328 160 269484032 [241,228,191,134,137,147,215,205] (S [] 1951805968) (S [545] 1966490128)) (B 1698771472 214 17826080 [146,190,136,204] (S [545] 911680528) (B 1698771472 222 17830176 [154] (S [590] 1732464928) (S [656,764] 1984041808))))))) (B 1430336016 244 2162960 [] (B 1716793872 126 17895696 [72,82] (S [560,672] 660943888) (B 1716793872 127 17895697 [73,83,96,148,221] (S [648] 1400259088) (B 1716793872 238 34607376 [194] (S [672] 1951805968) (S [560] 1982141248)))) (B 1430336016 192 2097152 [246,236,223] (B 1430336016 112 1114128 [134,89] (S [] 1966490128) (S [] 1935032848)) (B 1430336016 196 2097408 [] (B 1430336016 176 1114128 [] (S [702] 1647792448) (B 1430336016 78 1052944 [] (S [560,638,656,750] 1462001968) (B 1430336016 160 1114112 [191,137,147] (S [592] 1447502608) (B 1430336016 240 2162704 [] (S [] 1366704688) (S [] 1464214288))))) (B 1430336016 228 2162944 [] (B 1430336016 72 1052672 [126,82] (S [672] 1197806128) (B 1430336016 248 2166800 [] (S [608] 1984238368) (B 1430336016 125 1118481 [81] (S [] 1935032848) (S [608,766] 1983201793)))) (B 1430336016 126 1118496 [72,82] (S [545] 925258768) (B 1430336016 252 2167056 [208] (B 1716793872 127 17895697 [73,83,96,156] (S [] 1463173408) (S [] 1982141248)) (B 1430336016 127 1118497 [73,83,96] (S [] 1730495248) (B 1430336016 254 2167072 [200,210] (S [40,24,56,18,50,10,42,26,58,90,17,74,9,41,25,3,88,19,51,11,27,546,560,578,592] 1966489858) (S [] 1982153488))))))))))) (B 857739520 124 4385 [80] (B 1412567296 136 1048592 [216] (S [598,750] 1729315408) (B 1412567296 200 1114128 [] (S [] 1980974368) (B 1412567296 232 1118224 [] (S [] 660947728) (B 1412567296 238 1118241 [194] (S [] 929375248) (B 1412567296 254 1118497 [174,130,210] (S [] 929382913) (S [] 1936007488)))))) (B 857739520 248 8465 [] (B 1430462720 96 1114112 [152,127,83] (S [582] 1462847008) (B 1430462720 132 1048592 [] (S [560] 1731531328) (B 1430462720 196 2097168 [] (B 1430462720 142 1048849 [] (S [560] 1697071888) (B 1430462720 190 1118481 [146] (S [648] 1180115728) (S [751] 1412568928))) (B 1430462720 228 2162704 [] (B 1430462720 190 1118481 [146] (S [] 911675968) (B 1430462720 98 1114113 [] (S [758,766] 1730426128) (S [750] 1902457888))) (B 1430462720 123 1118466 [] (B 1698898176 238 17891601 [194] (S [584] 1951802128) (S [] 645214528)) (B 1430462720 238 2162961 [194] (S [584,648] 1951802128) (S [] 660943168))))))) (B 857739520 72 4112 [] (B 1412440320 196 1114128 [] (S [751] 1412568688) (B 1412440320 228 1118224 [] (S [672,764,766] 1732583683) (B 1412440320 254 1118482 [182,210] (S [590] 1196827393) (S [] 1982153488)))) (B 857739520 48 257 [] (B 1144131840 232 135184 [] (B 1430462720 126 1118481 [78,82] (S [] 659964688) (S [] 1982141248)) (B 1144131840 192 131072 [240,236,223] (B 1144131840 74 65553 [149,122] (S [] 1193693488) (B 1144131840 162 69633 [] (S [695,762] 1681224208) (S [] 1125602848))) (B 1144131840 126 69921 [78,82] (S [] 928399888) (B 1144131840 238 135201 [194,242] (S [] 1952788768) (B 1144131840 254 135457 [206,210] (S [] 1983185473) (S [] 1983189568)))))) (B 857739520 200 8208 [] (B 1144004864 142 65809 [] (S [592,702,750,751] 343090768) (B 1144004864 176 69633 [] (S [] 1732464928) (B 1144004864 240 135169 [] (S [] 1366704928) (B 1144004864 160 69632 [191,147] (S [] 1447506448) (S [] 1464218128))))) (B 857739520 232 8464 [] (B 1144004864 126 69906 [82] (S [] 929321488) (S [608] 1982153488)) (B 857739520 192 8192 [236,223] (B 857739520 88 4113 [135] (S [] 1902335008) (B 857739520 186 4370 [] (S [48,36,20,52,34,18,133,6,38,22,54,33,17,134,5,37,21,53,3,148,19,132,7,39,23] 1668629008) (S [] 1161238048))) (B 857739520 126 4386 [82] (S [] 929375248) (B 857739520 252 8481 [208] (B 1144131840 127 69922 [83,96,156] (S [] 1463173408) (S [] 1983189568)) (B 857739520 254 8482 [210] (S [] 1983201793) (B 857739520 127 4387 [83,96] (S [] 1731543568) (S [] 1983201808)))))))))))))) (B 286261248 46 19 [] (B 857739536 124 4385 [] (B 1698898448 200 17826048 [] (B 1985229328 228 286261504 [] (S [580,765,641] 1180119568) (B 1985229328 246 286327056 [] (S [703] 1464218128) (S [] 1982153008))) (B 1698898448 232 17891584 [] (S [552] 1983140128) (B 1698898448 192 17825792 [238,223] (S [20,52,18,50,6,38,22,54,17,49,5,37,21,66,3,35,19,68,7,39,23,546,548,560,598] 928399888) (B 1698898448 250 17895696 [] (S [546,703] 1464218128) (B 1698898448 254 17895952 [130,208] (S [727] 809658193) (S [] 1983201568)))))) (B 857739536 72 4112 [] (B 1412440336 212 1114129 [] (S [656] 1731470608) (B 1412440336 196 1114128 [] (S [546,703] 1965429568) (B 1412440336 252 1118481 [180] (S [] 1981035808) (S [] 1982084368)))) (B 857739536 104 4368 [] (B 1412440336 190 1052961 [144,248] (S [661] 1883448673) (B 1412440336 254 1118497 [150,208] (S [] 809662033) (S [750] 1731535888))) (B 857739536 200 8208 [] (B 1144004880 228 135184 [] (B 1430270480 154 1052689 [] (S [548] 1698112528) (S [546] 1114977808)) (B 1144004880 126 69921 [80] (S [548,703,672] 1164387088) (S [548] 1982149648))) (B 857739536 232 8464 [] (B 1144004880 126 69921 [80] (S [] 1731482128) (S [] 1949717008)) (B 857739536 236 8480 [] (B 1144005136 126 70161 [80] (S [672] 929382928) (B 1144005136 250 135441 [] (S [546] 1949717008) (S [] 1983190048))) (B 857739536 192 8192 [238,223] (S [] 1966482448) (B 857739536 252 8481 [] (S [] 1983190048) (B 857739536 126 4401 [80] (S [703,672] 929382928) (B 857739536 254 8497 [208] (S [] 1983193108) (S [] 1983194128))))))))))) (B 286261248 120 34 [] (B 841027584 36 257 [] (S [] 1913933878) (B 841027584 212 4369 [] (S [] 1982021968) (B 841027584 196 4353 [] (B 1412571392 218 1114625 [] (S [] 1447506448) (S [] 1981035088)) (B 841027584 220 4385 [] (S [584] 1984242448) (B 841027584 192 4352 [223] (S [] 1965318928) (S [142,150,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30] 1982083408)))))) (B 286261248 124 35 [] (B 841027840 208 4368 [] (S [71,75,12,44,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,35,11,43,7,39,15] 1951805728) (B 841027840 240 4624 [] (S [150,24,56,154,20,52,12,44,28,60,156,18,50,10,42,26,58,6,38,22,54,14,46,560,592,608,672] 1732465168) (B 841027840 192 4352 [223] (S [71,75,12,44,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,35,11,43,7,39,15] 1196831248) (B 841027840 254 4657 [130] (S [141,149,24,56,153,20,52,12,44,28,60,156,17,49,9,41,25,57,5,37,21,53,13,45,29] 1732588033) (S [154,170,202,138,178,210,146,24,88,56,120,184,216,152,18,82,50,114,10,74,42,106,26,90,58] 1984246048))))) (B 286261248 40 17 [] (S [142,72,24,88,154,20,84,12,76,28,92,156,18,82,10,74,26,90,6,70,22,86,14,78,30] 1949704528) (B 286261248 208 33 [] (S [72,68,12,76,66,10,74,6,70,14,78,65,9,73,5,69,13,77,3,67,11,75,7,71,15] 1416847888) (S [40,36,12,44,34,10,42,6,38,14,46,33,9,41,5,37,13,45,3,35,11,43,7,39,15,143,72,104,68,100,76,108,66,98,74,106,70,102,78,110,65,97,73,105,69,101,77,109,67,99,75,107,71,103,79,47,142,158,80,48,24,88,56,120,20,84,52,116,28,92,60,124,18,82,50,114,26,90,58,122,22,86,54,118,30,94,62] 1194729808)))))))
set_option maxHeartbeats 4000000 in
private lemma h_8_5_1 : checkCert 8 5 256 255 [31] [(286261248,[2,3,4])] c_8_5_1 = true := by decide +kernel
private lemma hcert_8_5 : checkCert 8 5 (2 ^ 8) (2 ^ 8 - 1) [2 ^ 5 - 1] (initExcOrb 8 5) c_8_5_1 = true :=
  h_8_5_1

private def c_8_6_1 : Cert := (B 285212672 92 19 [] (B 838930688 104 273 [] (B 1412505856 144 1048592 [248] (S [621,622,765] 1663124848) (B 1412505856 208 1114128 [] (S [] 1919177488) (B 1412505856 244 1118240 [] (B 1412505856 136 1048832 [] (S [580] 1702113808) (S [] 1935954448)) (B 1412505856 252 1118496 [148,160] (S [580] 1685279008) (B 1412505856 254 1118497 [150,162] (S [] 1952785153) (S [] 1952600848)))))) (B 838930688 110 290 [] (B 1410540048 136 1048832 [] (S [766] 1964180068) (B 1410540048 200 1114368 [] (S [] 1933988368) (B 1410540048 252 1118736 [160] (S [580] 1685279008) (B 1410540048 254 1118752 [144,162] (S [578] 1702052353) (S [] 1935823888))))) (B 838930688 248 4385 [] (S [] 1952600848) (B 838930688 144 4112 [] (S [735] 1666335088) (B 838930688 208 4368 [] (S [] 1935954448) (B 838930688 252 4401 [160] (S [580] 1685279008) (B 838930688 254 4402 [162] (S [] 1952666113) (S [] 1952666128)))))))) (B 285212672 88 18 [] (B 838930432 244 4370 [] (B 1410539776 250 1118481 [162] (S [] 1685402128) (B 1410539776 136 1048832 [] (S [731] 1683171088) (S [] 929321248))) (B 838930432 240 4369 [] (B 1412567040 96 69632 [144] (S [670,735] 1967285008) (S [] 1969431568)) (B 838930432 252 4386 [164] (S [] 1182085408) (B 838930432 246 4371 [] (S [] 1969496848) (B 838930432 160 4097 [248] (S [606] 1680036208) (B 838930432 224 4353 [] (S [] 660886288) (S [] 1466180368))))))) (B 285212672 94 20 [] (B 838930704 248 4385 [] (S [] 1702109968) (B 838930704 252 4401 [] (S [] 1952788768) (B 838930704 144 4112 [] (S [] 1934909968) (B 838930704 254 4417 [160] (S [] 1417032193) (S [] 1951621648))))) (B 285212672 248 35 [] (S [] 1969496848) (B 285212672 240 34 [] (B 571539456 136 257 [] (S [] 1969439248) (S [] 1934894608)) (B 285212672 252 36 [] (S [] 1969500448) (B 285212672 80 17 [] (S [] 1951805968) (S [96,80,48,112,72,40,104,24,88,56,120,68,36,100,20,84,52,116,12,76,44,108,28,92,60,124,66,34,98,18,82,50,114,10,74,42,106,26,90,58,122,6,70,38,102,22,86,54,118,14,78,46,110,30,94,62] 1967534608))))))))
private lemma h_8_6_1 : checkCert 8 6 256 255 [63] [(285212672,[2,3,4,5])] c_8_6_1 = true := by decide +kernel
private lemma hcert_8_6 : checkCert 8 6 (2 ^ 8) (2 ^ 8 - 1) [2 ^ 6 - 1] (initExcOrb 8 6) c_8_6_1 = true :=
  h_8_6_1

private def c_8_7_1 : Cert := (B 268435456 184 19 [] (B 537989120 244 290 [] (S [] 1733501968) (B 537989120 224 273 [] (S [] 1197691408) (B 537989120 192 257 [] (S [] 1464218128) (S [] 1733567248)))) (B 268435456 188 20 [] (B 537989376 222 306 [] (S [] 1197691408) (S [] 1464033808)) (B 268435456 176 18 [] (B 537985024 192 257 [] (S [] 1463173648) (S [] 1733509648)) (B 268435456 190 21 [] (S [] 1464218128) (B 268435456 160 17 [] (S [] 1450455568) (S [] 1733571088))))))
private lemma h_8_7_1 : checkCert 8 7 256 255 [127] [(268435456,[2,3,4,5,6])] c_8_7_1 = true := by decide +kernel
private lemma hcert_8_7 : checkCert 8 7 (2 ^ 8) (2 ^ 8 - 1) [2 ^ 7 - 1] (initExcOrb 8 7) c_8_7_1 = true :=
  h_8_7_1

private def c_9_3_3 : Cert := (B 27486597648 80 16842752 [122,87] (B 32050000400 224 286261248 [231] (S [34,66,3,36,68,5,6,20,17,24,272,65,72,10,160,192,196,193,133,69,200,194,138,74,18,26,815,1123,1125,1126,1222,1301,1308,1318,1347,1354,545,641,642,644,886,887,894,1193,1441,1442,1477,761,772,800,834,1007,1009,1010,1324,1482,537,776,785,786] 31714722576) (B 32050000400 436 537985280 [384,471,506,464,426,391] (S [20,17,5,40,36,160,96,66,34,72,18,3,6,24,28,10,26,22,14,144,687,1173,1196,1378,1384,658,664] 36061725456) (S [36,34,6,66,65,3,72,10,68,192,96,320,224,352,40,168,104,296,100,896,1190,1219,1226,1228,1252,1256,1318,1347,1354,1356,1380,1384,1473,1476,1480,1504,758,759,766,886,887,894,644,672,706,772,800,834,1189,1196,1317,1324,1444,1512,757,764,885,892,1012,705,712,833,840,960,1475,1482,1015,1022,928] 17858650896))) (B 27486597648 96 17825792 [103] (B 32050000400 213 285278465 [255,152,159,203,248] (S [34,33,3,68,65,5,144,272,20,192,136,72,80,10,48,1315,1349,1428,1480,1488,983,989,770,776,1294,1306,878,890] 10339316496) (B 32050000400 444 537989376 [392,495,488,399,453] (C [48,40,160,288,6,192,68,65,5,133,69,1208,1336,1456,524,644,772,1166,1294,641,769] 453) (B 32050000400 509 554766593 [413,457] (S [20,68,5,48,40,160,65,80,144,272,56,33,296,304,288,36,164,292,37,72,28,663,1109,1208,1221,1236,639,703,751,536,648,661,757,776,1177,1178,1180,1305,1337,644,761,762,772,1174,1445,720] 35238913296) (S [20,68,5,48,40,160,65,72,192,320,10,144,80,176,168,288,56,663,1109,1208,1221,1225,1349,1480,639,703,751,879,536,648,661,1178,1180,762,720] 35256542721)))) (B 27486597648 129 16777217 [171,181] (S [36,34,6,96,160,40,48,257,65,3,130,132,136,144,192,384,272,80,288,176,20,148,38,290,164,100,292,162,98,134,70,1126,1190,1250,1252,1256,1264,1318,1347,1442,1444,1448,1456,1474,1476,1520,743,751,759,935,943,951,1015,578,580,736,770,772,1294,1350,1492,911,967,960] 14903501376) (B 27486597648 264 16781312 [316,271] (S [48,34,96,257,65,3,80,272,20,144,129,304,160,288,176,112,5,260,599,631,895,1138,1347,1364,1428,1473,1520,890,894,958,578,642,848,1123,1187,875,939,833,897] 31482578451) (B 27486597648 132 16777472 [174] (B 27755033104 255 286331153 [81,123,213,203,248] (S [257,17,3,5,48,40,288,96,36,160,192,144,80,826,1299,1301,1336,1392,919] 27724686096) (S [20,68,5,48,40,96,10,130,3,288,192,136,72,65,257,264,138,74,80,160,272,144,176,112,634,1109,1144,1163,1336,1392,1480,703,764,956,529,712,904,1107,1299,1482,727,919] 36312523536)) (B 27486597648 400 33619968 [442,407] (S [48,40,160,288,80,68,20,34,10,6,136,132,386,138,134,14,274,26,22,96,112,72,104,56,559,622,1208,1336,1364,1442,1448,530,536,642,770] 27187679856) (B 27486597648 236 34607360 [] (S [72,65,80,68,20,260,5,132,144,272,148,84,21,288,96,704,1225,1236,1301,1364,1476,1488,1492,765,766,1006,1022,529,770,1365] 31731226656) (B 27486597648 244 34668800 [192,234,199] (B 31781564944 444 286331136 [392,399] (S [20,68,5,129,132,80,130,6,160,144,48,72,66,10,74,65,3,67,11,96,1109,1165,1364,1414,1456,521,770,1355] 32285991696) (S [10,66,3,40,36,96,160,144,132,20] 35553359376)) (B 27486597648 238 34607376 [196] (S [20,68,5,80,132,144,96,160,34,48,112,72,40,224,56,288,36,192,136,176,636,700,996,1109,1116,1180,1250,1264,1272,1336,1380,1444,1480,1520] 36312523536) (B 27486597648 252 34672896 [200,207] (S [96,80,48,68,20,84,65,260,5,69,21,192,132,196,148,160,224,144,208,176,112,587,836,1264,1364,1365,1492] 32285991696) (B 27486597648 500 51446016 [448,490,455] (S [80,68,20,84,65,196,132,5,69,21,160,136,40,148,6,70,22,144,48,176,168,416,288,56,707,724,1237,1448] 35256542736) (S [20,68,5,80,132,144,84,65,260,272,36,48,136,72,148,164,100,160,96,208,176,112,636,700,704,708,836,900,1109,1116,1180,1221,1236,1237,1252,1264,1308,1380,1392,1444,1456,1480,1492,1508,1520,639] 35553370896))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_3_3 : checkCert 9 3 512 511 [42,52,7] [(4581298176,[2])] c_9_3_3 = true := by decide +kernel
private def c_9_3_4 : Cert := (B 9163710720 104 4608 [111] (B 22854967552 65 257 [46,117] (B 32050000400 189 269553921 [137] (C [48,33,17,36,6,1201,524] 46) (B 32050000400 34 1048592 [12,99,77] (S [20,18,6,17,3,5,48,40,24,68,66,80,96,36,132,130,260,262,148,134,22,192,136,72,320,160,224,352,288,112,70,274,84,276,146,82,711,748,839,876,1110,1171,1173,1174,1208,1222,1236,1252,1299,1301,1336,1350,1380,1414,1428,1430,1474,1480,1488,981,1520,727,758,967,988,1014,960] 14363682576) (C [34,36,6] 46))) (B 22854967552 80 4352 [87] (S [65,9,5,66,10,6,3,20,18,144,274,148,276,146,134,22,192,320,36,67,68,76,74,70,100,98,96,48,1101,1102,1123,1174,1219,1347,1430,1474,524,545,546,626,759,887,1189,1190,1317,1318,672,752,757,758,800,880,885,886,1442,705,706,833,834,1475,1015,928] 35525104176) (B 22854967552 160 1114112 [167] (S [10,9,3,24,40,72,80,20,82,28,76,26,6,34,33,48,96,132,136,192,66,74,65,73,67,11,88,84,70,22,14,558,590,614,698,748,754,1067,1082,1114,1116,1118,1123,1138,1174,1178,1226,1228,1234,1240,1354,1355,524,580,895,1054,1110,1356,1374,784] 35775521136) (B 22854967552 384 2097152 [495,488,436,391] (S [10,9,3,65,5,66,6,20,132,40,42,41,35,11,136,192,160,96,636,1067,1101,1102,1123,1174,545,546,1323] 35525108496) (B 22854967552 416 2162688 [423] (S [65,9,5,66,10,6,72,24,20,82,76,26,14,3,74,73,67,11,36,25,13,80,48,96,112,224,50,1101,1102,1114,1118,1123,1225,1226,1227,524,545,546,767,1189,1317,656] 34751267616) (S [10,9,3,65,5,66,6,80,96,48,145,161,50,146,162,49,35,19,72,74,73,67,11,273,289,274,290,304,160,224,352,288,176,112,98,97,24,81,76,259,82,131,416,384,912,1067,1101,1102,1123,1137,1138,1203,1219,1227,1331,1520,545,546,580,1075,1187,1201,1202,1249,1250,1251,1265,1266,1315,1329,1330,1377,1378,1379,1393,1394,1505,1506] 36323746851)))))) (B 9163710720 40 4352 [47] (B 22905299200 384 2097152 [431,424,436,391] (B 27468701952 510 34672913 [74,86,126,470,458] (S [48,96,24,136,9,12,72,145,20,84,148,81,5,69,21,28,76,25,88,92,132,13,144,192,592,697,708,748,1137,1177,1180,1225,1228,1237,1240] 35825918721) (S [20,132,6,72,136,10,144,34,33,3,12,24,28,160,48,636,727,1174,1226,1236,1315,652] 36061848336)) (B 22905299200 268 1048848 [] (S [10,9,3,12,6,24,72,136,96,161,34,98,162,33,97,67,35,160,48,112,176,224,50,20,28,76,26,88,84,82,148,70,22,14,192,152,208,727,1099,1102,1114,1116,1163,1166,1178,1180,1226,1228,1240,1251,1264,1266,639,703,1007,592,656,960,1236] 35825918736) (B 22905299200 500 3215376 [448,495,488,455] (S [72,136,10,134,146,20,84,148,196,82,6,70,22,96,288,36,160,289,164,292,33,161,5,37,48,88,12,76,28,24,264,634,636,698,700,1226,1238,1380,1444,1445,1456,580,586,592,599] 36309443856) (S [10,9,3,12,6,24,72,136,192,320,384,208,274,20,148,84,276,146,82,134,70,22,28,76,26,88,152,160,96,48,727,1099,1102,1114,1116,1163,1166,1178,1180,1226,1228,1240,1291,1476,1480,639,703,831,592,656,784,1234,1236,1362,1364,1426,1428,1494] 35825918736)))) (B 9163710720 10 257 [62] (S [18,34,3,24,40,9,66,72,48,80,96,50,82,98,56,88,104,130,136,144,160,146,162,152,168,20,6,22,36,38,112,176,208,224,49,272,288,274,290,280,296,304,161,97,145,81,5,602,618,666,682,730,746,794,810,1075,1081,1107,1113,1123,1129,1137,1138,1139,1144,1145,635,1171,1177,1187,1193,1201,1202,1203,1208,1209,699,1219,1225,1234,1238,1240,1250,1254,1256,1264,1265,1266,1272,762,1329,1330,1331,1336,1337,827,1392,1394,890,1456,1458,954,1488,986,1504,1002,1520,1521,639,703,831,641,769,1413,911] 35287995906) (B 9163710720 386 513 [438] (S [24,40,9,48,56,88,104,49,41,25,144,160,145,161,50,146,162,3,152,168,10,112,66,208,224,272,288,273,289,274,290,280,296,336,352,392,36,400,416,26,138,19,304,176,96,573,922,938,944,1081,1144,1145,1202,1203,1210,1266,1330,1331,1338,1394,1432,1433,1444,1449,1496,1512,530] 27253805826) (B 9163710720 384 512 [436,391] (B 18290516224 68 272 [452] (S [12,9,5,10,6,65,66,3,72,80,96,48,81,97,82,98,24,136,137,26,138,25,11,40,56,152,168,42,129,41,130,144,160,567,589,590,604,620,638,717,718,732,748,1053,1054,1069,1070,1107,1113,1114,1123,1129,1130,1137,1138,1139,1177,1178,1179,1193,1194,1208,1210,1211,1226,1227,1240,733,734,749,750,1272] 35825918736) (S [10,9,3,12,5,6,24,40,41,26,42,25,11,65,66,68,20,36,80,96,48,81,97,82,98,88,104,50,132,144,160,145,161,146,162,49,130,131,74,67,148,84,28,69,21,13,70,22,14,164,100,44,37,38,112,176,56,272,288,152,168,208,224,192,567,638,695,976,984,992,1000,1051,1053,1054,1067,1069,1070,1081,1082,1083,1101,1102,1107,1109,1110,1116,1123,1125,1126,1132,1137,1138,1139,1146,1163,1173,1174,1189,1190,1202,1203,1226,1227,1228,1240,1244,1245,1246,1256,1260,1261,1262,1272,1330] 35994813216)) (B 9163710720 388 528 [] (S [24,40,10,41,26,42,9,25,3,11,66,6,20,80,36,96,48,88,104,50,129,5,130,132,136,144,145,140,146,160,161,162,192,138,137,131,384,176,400,416,49,168,152,56,72,258,194,224,208,112,288,694,822,924,925,926,940,941,942,988,1004,1082,1083,1102,1116,1132,1144,1146,1163,1165,1166,1171,1173,1174,1177,1178,1180,1181,1182,1187,1189,1190,1193,1194,1196,1197,1198,1201,1202,1203,1208,1222,1228,1234,1236,1240,1250,1252,1256,1264,1418,1419,1425,1426,1432,1441,1442,1448,1456,1458,1459,1464,1466,1480,1482,1488,1504,1520,1522] 28003746576) (S [10,9,3,24,40,41,26,42,25,11,66,6,65,72,80,96,48,81,97,82,98,130,129,136,144,160,145,161,146,162,192,208,224,112,56,50,74,272,288,273,289,274,290,49,336,352,176,400,416,138,258,194,20,148,84,152,88,193,276,196,28,36,164,100,168,104,292,44,257,264,137,73,320,384,259,321,385,266,322,386,131,67,280,296,304,388,574,630,694,822,1051,1067,1081,1082,1083,1099,1102,1107,1113,1114,1116,1123,1129,1130,1132,1137,1138,1139,1144,1163,1166,1171,1177,1178,1180,1187,1193,1194,1196,1201,1202,1203,1208,1219,1222,1225,1226,1228,1233,1234,1236,1240,1249,1250,1252,1256,1264,1266,1274,1329,1330,1331,1368,1384,1394,1402,1432,1448,1458,1466,1474,1480,1482,1488,1492,1496,1497,1498,1500,1504,1508,1512,1513,1514,1516,1522] 9000273456)))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_3_4 : checkCert 9 3 512 511 [52,7] [(9163710720,[4353]),(4581298176,[2])] c_9_3_4 = true := by decide +kernel
private def c_9_3_2 : Cert := B 9163710720 42 4353 [] c_9_3_3 c_9_3_4
private lemma h_9_3_2 : checkCert 9 3 512 511 [52,7] [(4581298176,[2])] c_9_3_2 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_3_3 h_9_3_4
private def c_9_3_5 : Cert := (B 4581298176 112 48 [119] (B 4599189504 18 257 [101] (B 9198313488 40 65792 [58,47] (C [36,33,5] 101) (B 9198313488 448 66048 [466,455] (C [130,258,3,6,5,1411,1414,577,580] 101) (B 9198313488 468 70145 [] (C [5,192,144,80,196,20,148,84,644,772,1413,1013,545,563,580] 468) (B 9198313488 496 135680 [503,384,485,402,391] (S [40,34,10,130,6,136,160,137,161,44,140,164,41,5,104,168,200,224,17,20,24,49,28,52,25,13,48,96,72,42,667,670,691,694,698,730,1130,1166,1196,1197,1208,1260] 36089181216) (S [10,34,3,6,24,17,48,20,66,80,40,42,74,98,35,11,38,14,144,130,96,162,194,67,70,290,322,97,100,104,138,266,386,137,140,168,160,288,200,192,72,320,224,193,161,73,41,196,164,76,44,258,352,272,570,602,634,648,690,722,754,762,776,818,850,890,896,904,1010,1067,1070,1081,1084,1099,1102,1113,1116,1130,1131,1134,1177,1180,1187,1190,1194,1201,1204,1208,1219,1222,1226,1233,1236,1240,1250,1251,1254,744,1258,1378,1379,1382,872,1386,1418,1419,1420,1422,1448,1450,1464,954,1480,1482,1496,986,992,1506,1512,1513,1516] 9804665616))))) (B 4599189504 40 272 [47] (B 18290446336 384 131072 [431,424,503,496,391] (S [20,18,6,10,3,48,36,96,68,636,726,1174] 36093182736) (B 18290446336 416 135168 [423] (S [24,20,12,28,18,10,26,6,22,14,36,34,48,52,50,38,68,66,72,80,84,82,70,96,100,98,33,3,136,264,266,140,268,138,276,324,208,336,196,148,384,17,566,570,572,614,618,620,634,636,700,748,760,762,764,828,876,888,890,892,1116,1118,1166,1174,1178,1180,1190,1202,1204,1206,702,1222,1226,1228,722,724,1238,1240,1250,1252,1254,750,1302,1315,1332,1334,830,1350,850,852,1380,1382,878,1420,1422,1492,1494] 36277990416) (S [12,10,6,24,18,20,36,34,48,52,50,38,22,68,66,72,80,84,82,70,96,100,98,136,266,140,268,138,134,14,262,322,196,324,194,292,224,352,164,288,160,566,570,572,598,614,618,620,634,636,746,748,762,764,874,876,890,892,1054,1102,1114,1116,1166,1174,1178,1180,1190,1202,1204,1206,702,1222,1226,1228,722,724,1238,1240,1250,1252,1254,750,1302,1318,1334,830,1350,850,852,1378,1380,1382,878,1422,1478,1494] 36329100096))) (B 4599189504 132 17 [244] (S [12,20,5,6,36,24,17,48,18,49,26,50,25,3,19,80,40,34,96,129,130,144,33,160,56,304,42,41,35,272,288,66,65,136,384,176,52,274,290,162,146,224,543,559,563,565,566,661,662,663,668,677,678,679,684,791,807,890,916,932,1053,1054,1069,1070,1081,1082,1083,1084,1114,1130,1163,1171,1177,1178,1187,1193,1194,1201,1202,1208,701,702,1234,1250,1302,1315,1318,1329,1330,1338,1339,1347,1362,1378,1418,1456,949,950,1464,935,967] 28040053536) (S [10,9,3,12,5,6,24,17,18,20,28,26,22,14,40,34,36,44,42,38,33,48,52,50,68,66,72,80,84,82,70,96,100,98,260,132,262,140,130,134,160,144,176,304,272,288,56,49,41,25,35,19,164,148,258,162,146,276,292,543,559,563,565,566,598,614,636,663,679,756,791,807,884,1051,1053,1054,1067,1069,1070,1081,1082,1084,1086,1102,1114,1116,1118,1130,1132,1134,1163,1165,1166,1171,1173,1174,1177,1178,1180,1187,1189,1190,1193,1194,1196,1201,1202,1204,1206,1208,1222,1226,1228,1234,1236,1238,1240,1250,1252,1254,1256,1302,1318,1332,1334,1364,1366,1380,1382,1420,1422,1464] 27958526736)))) (B 4581298176 10 17 [] (B 13743890448 48 8192 [58,55] (S [12,9,5,20,17,24,36,33,40,72,136,137,76,140,73,13,80,144,145,84,148,81,21,96,160,264,265,268,200,133,69,18,28,25,44,41,168,37,296,603,606,633,636,667,670,697,700,719,825,828,1053,1069,1101,1109,1113,1116,1125,1129,1132,637,1165,1173,1177,1180,1189,1193,1196,701,1225,1228,1229,1233,1236,1237,1240,1249,1252,1256,761,764,1293,1321,1324,829,1353,1356,889,892,1417,1420,1421,953,956,1485] 35822634081) (S [18,34,3,6,24,40,9,12,66,72,130,136,96,80,48,98,82,50,104,88,56,112,160,144,176,162,146,168,152,192,208,194,200,224,193,161,97,272,145,81,288,49,320,384,196,164,100,148,84,52,274,290,322,386,258,280,296,328,392,264,140,76,44,570,602,618,666,682,714,794,810,842,906,1075,1078,1081,1084,1107,1110,1113,1116,1123,1126,1129,1132,1138,1144,1171,1174,1177,1180,1187,1190,1193,1196,1202,1208,1219,1222,1225,1228,1234,1240,1250,1256,1264,1266,1272,762,1384,1392,1394,1400,890,1448,1456,1458,1464,954,1480,1488,1490,1496,986,1504,1506,1512,1002,1520,1521,1524] 9537213456)) (B 4581298176 48 32 [55] (S [12,10,6,20,18,24,36,34,40,68,66,132,134,76,70,14,80,144,96,160,130,260,268,324,388,196,140,200,26,17,9,3,19,22,84,28,74,148,292,164,100,570,572,626,628,636,690,692,700,719,756,818,820,828,884,948,1054,1070,1102,1110,1114,1116,1126,1130,1132,638,1166,1174,1178,1180,1190,1194,1196,702,1222,1228,1230,1234,1236,1240,1250,1252,1256,758,1294,830,1350,886,1414,950,1476,1484,1486] 35821863696) (S [10,9,3,12,5,6,18,17,20,24,34,33,36,40,48,68,66,72,80,96,112,104,88,56,52,44,28,50,42,26,130,132,136,144,160,192,224,208,176,200,168,152,196,164,100,148,84,266,140,76,274,290,322,386,258,194,162,98,146,82,268,138,74,276,292,324,388,260,134,70,38,280,22,296,328,392,264,14,304,336,400,272,352,416,288,448,320,384,1051,1053,1054,1067,1069,1070,1075,1077,1078,1081,1082,1084,1099,1101,1102,1107,1109,1110,1113,1114,1116,1123,1125,1126,1129,1130,1132,1137,1138,1140,1144,1166,1174,1178,1180,1190,1194,1196,1202,1204,1208,1222,1226,1228,1234,1236,1240,1250,1252,1256,1264,1272] 36344963856))))
set_option maxHeartbeats 4000000 in
private lemma h_9_3_5 : checkCert 9 3 512 511 [7] [(4581298176,[33,2])] c_9_3_5 = true := by decide +kernel
private def c_9_3_1 : Cert := B 4581298176 52 33 [] c_9_3_2 c_9_3_5
private lemma h_9_3_1 : checkCert 9 3 512 511 [7] [(4581298176,[2])] c_9_3_1 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_3_2 h_9_3_5
private lemma hcert_9_3 : checkCert 9 3 (2 ^ 9) (2 ^ 9 - 1) [2 ^ 3 - 1] (initExcOrb 9 3) c_9_3_1 = true :=
  h_9_3_1

private def c_9_4_4 : Cert := (B 32050000400 176 269549568 [191,171,151,131] (B 36344967696 336 4311810048 [467,507,376,351,331,409] (B 36344967696 268 4294971648 [83,399,444,366,424,384,123,326,404,502,25,482,166] (C [72,66,10,74,266,9,73,3,67,11] 331) (C [144,136,24,152,129,17,145,9,137,595,896] 409)) (B 36344967696 166 269484304 [25,123,83] (B 36344967696 506 4581298192 [330,466,408,350] (S [136,132,12,138,6,134,652,780,896,900] 26936046096) (B 36344967696 510 4581298448 [344,334,392,490,470,412,450,475] (S [] 27250618401) (S [136,132,12,129,9,137,5,133,13,80,72,24,88,66,18,82,10,74,26,652,842,855,1014,1421,896,1007] 31547540256))) (B 36344967696 338 4311810064 [378,280,411] (S [266,136,72,130,66,194,10,138,74,12,6,134,14,770,1482,990] 27187573536) (B 36344967696 466 4580245520 [506,330,408,350] (S [] 26179994706) (B 36344967696 238 286265616 [198,140,51] (B 36344967696 508 4581298432 [368,332,488,468,448,499,463,383,323,265,363,343,285,401,441] (S [] 26981388576) (S [] 35204326416)) (B 36344967696 502 4581294352 [326,384,482,404,444,424,399,366,268] (S [855] 30945927696) (B 36344967696 510 4581298448 [334,392,490,470,412,450] (S [160,132,36,164,130,34,162,6,134,38,856,1446,600] 23724322866) (S [762] 35535671856)))))))) (B 32050000400 384 536870912 [502,404,424,482,444,399] (B 32050000400 152 268505088 [292,250,210] (S [72,68,12,130,66,10,74,6,70,14,607,751] 22686425376) (B 32050000400 336 285278208 [166,376,351,331] (S [72,68,12,130,66,10,74,6,70,14,623] 18642769536) (B 32050000400 76 16781568 [460] (S [48,34,18,50,33,17,130,3,35,160,258,288,1203,1331,895,777] 35523883536) (B 32050000400 88 16846848 [472] (S [36,34,6,38,33,5,130,3,35,7,258,68,12,66,10,74,70,14,1191,1319,895,777,646,734] 35776586016) (B 32050000400 302 269488400 [262,137,240,255,157,235,195,215] (S [80,72,24,88,66,18,82,10,74,192] 10825905936) (S [68,12,76,66,10,74,6,70,14,646,703,710,774,649,669] 35523862896)))))) (B 32050000400 76 16781568 [] (B 32050000400 208 285278208 [248,223,147,203,187] (B 36344967696 446 4564521232 [426,406,386,462] (C [72,66,10,74,138,9,73,3,67,11] 203) (S [160,144,48,176,304,34,162,18,146,50,192,132,68,196,324,66,194,6,70,892,916,919,1458,832,1022,1478,1006] 27970192656)) (B 32050000400 228 286261504 [] (B 36344967696 508 4581298432 [280,432,488,468,448,463,447,378,167,387,427,338,407] (S [24,18,10,26,17,9,25,3,11,531,1179,804] 35273330976) (S [607,639,735,751,766,767,863,892,916,531,659,675,787] 36011528451)) (B 32050000400 400 536936448 [476,440,498,415,395,456] (B 32050000400 190 269553936 [170,150,130,265,285,368,206,383,363,307,323,343] (C [48,34,18,50,33,17,258,3,35,288] 307) (S [34,18,50,33,17,3,35,80,66,82,274,67,531,642,643,770,1203,1363,891,793] 35775541776)) (B 32050000400 464 553713664 [504,479,403,459,443] (S [80,72,24,88,66,18,82,10,74,832,1370,645] 35491554576) (B 32050000400 255 286331153 [179,137,235,215,157,195,240] (S [144,80,208,336,66,194,18,82,132,68,196,324,6,70,72,200,24,88,575,621,658,704,892,916,988,1020,1490,832,1478,1006,930] 14637355296) (B 32050000400 468 553713920 [508,448,488,463,432,447,387,407,427] (B 32050000400 130 268435472 [297,277,257,317,333,206,150,170,190,375,355] (S [649] 18108388896) (S [24,18,10,17,9,130,136,11,641,661,664,1179,804] 35273330976)) (S [136,132,12,140,268,9,260,5,264,13,160,144,48,176,304,34,162,18,288,50,764,916,1421,1458,1007,992] 35557364016))))))) (B 32050000400 400 536936448 [440,498,415,395] (B 32050000400 192 285212672 [306,212,232,252,207] (S [80,66,18,82,65,17,3,67,320,770,797,830,1363] 30707843856) (B 32050000400 257 268435457 [138,158,375,277,297,355,317] (S [767] 15122854416) (B 32050000400 240 286326784 [258,255,137,157,278,298,318,235,215,195] (S [780,988] 14873285136) (C [136,10,257,129,9,3,264,11,642,770] 395)))) (B 32050000400 432 537985024 [447,427,407,387] (B 32050000400 493 554701057 [453] (B 32050000400 280 268505088 [167,378,338] (S [24,10,26,17,9,25,3,136,11,18,72,649,1179] 32298648336) (B 32050000400 231 286261521 [133,320,360,274,314,173,380,340,335] (S [24,18,10,26,17,9,3,19,11,160,132,36,164,34,162,6,134,38,642,1179,987] 18849681936) (S [144,136,24,152,280,264,10,272,384,72,773,777,813,904,1434] 14100615681))) (B 32050000400 505 554766337 [73,465,93] (B 32050000400 258 268435472 [351,331,129,149,169,189,278,298,318,336,247,376,227] (S [] 6280217136) (B 32050000400 146 268501008 [219,261,301,186,359] (C [273,144,80,208,65,193,17,145,81,641] 465) (S [36,34,6,38,33,5,258,3,35,7,1319,664] 36260111136))) (S [1020,960] 8649135681))) (B 32050000400 252 286331136 [232,212,192,207] (B 36344967696 436 4564517120 [416,431,391] (B 36344967696 280 4295036928 [472,378,338] (S [24,18,10,26,17,9,25,3,72,11] 23663429136) (B 36344967696 408 4563472384 [506,90,314,274,466] (S [] 18625298736) (S [] 15107187216))) (B 36344967696 383 4312862993 [265,363,343,285,323,368,477,457] (S [36,34,6,38,33,5,3,35,7,770,1319,600] 15105205776) (B 36344967696 510 4581298448 [318,298,278,258,392,490,470,412,450] (B 36344967696 37 1048833 [487,429,295,229,389] (S [72,68,12,76,65,9,260,5,69,13,160,144,48,176,129,33,161,17,288,49] 19151201841) (B 36344967696 181 269549825 [439,161,419] (S [] 15105205761) (B 36344967696 183 269549841 [163] (S [160,144,48,176,129,33,161,17,288,384,581,645] 35556172641) (S [643,663,673,931] 28005441651)))) (S [] 32284762896)))) (B 32050000400 255 286331153 [137,235,215,157,195,240] (B 36344967696 436 4564517120 [416,431,294,391] (S [72,68,12,76,66,10,74,6,70,832] 31230878256) (B 36344967696 508 4581298432 [268,488,468,448,463,366,326] (S [72,68,12,76,66,10,74,6,70,14,36,34,33,5,3,35,7,770,1230,769,789] 14837895456) (S [] 32284762896))) (B 32050000400 436 537985280 [416,431,391] (B 32050000400 268 268439808 [163,366,183,326] (S [136,72,66,194,10,74,144,80,18,82,24,642,704,770,832,1482,1490,990,1018,722] 35188397856) (B 32050000400 356 286261504 [] (S [66,10,74,9,3,67,18,82,17,643,650,704,998,1014,1015,1020,642,658,659,664,1227,1235,735,720] 35001824016) (B 32050000400 509 554766593 [93,73,489,469,449] (B 32050000400 344 285282304 [165,266,286] (S [803] 27707855376) (S [136,72,200,132,68,264,12,76,144,80,24,88,641,661,701,704,832] 18094695696)) (S [] 5475149616)))) (B 32050000400 500 554762496 [480,495,455,397] (B 32050000400 88 16846848 [] (S [136,72,200,328,66,194,10,74,80,18,82,17,81,3,67,68,76,704,832,1018,1482,549,637,577,1363,891,803] 22690357776) (B 32050000400 376 286330880 [336,164,351,331] (S [] 36327088656) (S [] 36327088656))) (B 32050000400 508 554766592 [488,468,448,463] (S [72,68,12,76,66,10,74,6,70,14,777,710] 19448340816) (B 32050000400 510 554766608 [392,490,470,412,450] (S [72,66,10,74,266,9,3,67,11,160,34,162,290,33,288,35,642,703,770,943,1355,1443,863,848,888] 27187638531) (S [] 36311294736))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_4 : checkCert 9 4 512 511 [118,20,40,98,60,15] [(4581294080,[2,3])] c_9_4_4 = true := by decide +kernel
private def c_9_4_6 : Cert := (B 32050000400 144 268500992 [216,242,159] (B 36344967696 84 16843008 [] (B 36344967696 392 4563406848 [476,490,260,332,418,404,502,358] (S [623,767,707] 18076951056) (S [40,36,12,44,34,10,42,6,38,14,68,66,70,65,5,69,3,67,7,160,136,130,162,48,20,52,18,50,622,650,764,766,988,1002,1326,1351,680,930,983,1450,899,959,1022,800,806] 27955369776)) (B 36344967696 448 4580179968 [508,463,292,364,391,436] (B 36344967696 338 4311810064 [] (S [24,20,12,18,10,260,6,264,14,48,40,34,42,288,770,771,890,982,986] 31767871776) (S [24,20,12,28,17,9,260,5,264,13,40,36,44,132,37,10,6,38,14,1309,895,531,652,750] 19429544496)) (B 36344967696 468 4580245760 [324] (B 36344967696 338 4311810064 [] (S [160,136,40,132,36,264,12,44,855,874,890,990,1014,1018,531,652,680,1004] 31449105936) (S [24,20,12,28,17,9,260,5,264,13,1309] 32317198896)) (B 36344967696 500 4581294336 [356] (S [48,36,20,52,17,5,272,24,18,10,9,3,40,772,788,800,894,1333,538,893,537] 32252376336) (B 36344967696 502 4581294352 [260,358,404,476,332] (B 36344967696 440 4564520960 [296] (S [623,639,829,830,533] 35289121296) (S [623,643,767,847,898,903,707] 22606799136)) (B 36344967696 510 4581298448 [268,294,366,438,412,450] (S [40,36,12,44,34,10,42,6,38,14,48,24,18,50,68,66,70,65,5,3,67,7,192,160,96,224,132,320,100,531,764,770,800,1198,1338,1351,848,863] 23663624451) (S [622,623] 36343796016))))))) (B 32050000400 152 268505088 [250,178] (B 36344967696 160 269484032 [18,90,232,175] (B 36344967696 376 4312862720 [304,319,301,259,491,419,411,331,393] (S [645] 32216667681) (S [24,20,12,28,17,9,25,5,264,13,68,66,6,70,65,130,3,67,7,549,567,607,1309] 35489456391)) (B 36344967696 384 4563402752 [456,482,444,399,292,364] (S [261,6,257,262,5,258,3,260,7,40,36,12,44,34,10,42,38,14,532,615,1303,863] 35541701136) (B 36344967696 436 4564517120 [508,356,448,463,391] (S [24,10,26,42,9,25,3,40,11,34,138,35,530,642,1083] 9804542256) (B 36344967696 500 4581294336 [] (S [192,144,80,208,66,194,146,82,530,532,615,642] 36343730736) (B 36344967696 502 4581294352 [324,404,476] (S [96,80,196,112,68,36,100,224,84,52,615] 36312339216) (B 36344967696 510 4581298448 [332,260,358,438,412,450] (S [40,34,10,42,138,9,3,35,11,12,6,38,14,160,162,290,386,258,288,642,1195,1198,1443,943,928] 19435573506) (S [96,80,112,68,36,100,160,52,532,560,615] 36311294256))))))) (B 32050000400 384 536870912 [456,482,444,399] (B 32050000400 168 269488128 [276,348,374] (S [771] 31767872016) (B 32050000400 248 286330880 [176,268,191,131,366,203,294] (S [40,36,12,44,34,10,42,6,38,14,259,261,257,262,5,258,3,19,7,1198,1303,529,823,863] 31751098896) (S [24,12,28,9,132,5,136,13,532,638,676,816,652,1181] 35554419216))) (B 32050000400 400 536936448 [472,498,415] (B 32050000400 255 286331153 [183,157,195,240,258,330,318] (S [532] 32267133456) (B 32050000400 119 17891601 [21,394,93] (B 32050000400 212 285278464 [] (S [770,894,1020] 27707916816) (S [96,80,112,68,36,100,20,84,52,560,622] 36343796016)) (S [532,622] 36293665296))) (B 32050000400 408 536940544 [506,434] (B 32050000400 148 268501248 [220,246] (S [619] 36312339216) (B 32050000400 190 269553936 [130,304,376,202,319,259,331] (B 36344967696 500 4581294336 [196,455,325] (S [160,132,36,164,129,388,5,133,384,532,752,772,1445,1005,680] 35810132496) (S [96,80,48,112,68,36,100,160,52,532] 36311294256)) (B 32050000400 468 553713920 [] (B 32050000400 255 286331153 [183,157,195,240,266] (S [607,772] 27954279696) (S [532,770,842] 36311294256)) (B 32050000400 500 554762496 [] (B 32050000400 255 286331153 [183,157,195,240,260,266,455,332,358] (C [40,34,10,42,138,9,3,35,11,274,144,386,176,162,288,50,637,642,1195,596,928] 434) (S [770,842,1015] 36311339616)) (S [770,842,688] 28039074096))))) (B 32050000400 248 286330880 [176,191,131,203] (B 36344967696 238 286265616 [166,140,51,25,123] (B 36344967696 508 4581298432 [368,332,260,436,448,473,499,463,383,285,311,391,358,323,401] (S [] 23693058336) (S [772,894,1018,770] 27707855376)) (S [144,136,24,152,280,148,12,272,28,40,36,44,34,10,42,6,14,532,1436] 35554402656)) (B 32050000400 255 286331153 [183,157,195,240] (S [144,176,36,272,52,40,24,152,56,532,560,607,619,660,672,816,1460] 32282862096) (B 32050000400 504 554766336 [432,447,387,459] (B 32050000400 257 268435457 [202,130,190,329,355,317] (S [36,52,33,17,132,5,144,160,96,80,112,68,100,288,532,560,634,649,822,1205] 30674420496) (B 32050000400 276 268501248 [171,348,374] (S [] 32285807376) (S [96,80,112,68,36,100,352,52,560,728,800] 13497624336))) (B 32050000400 508 554766592 [436,448,463,391] (B 32050000400 212 285278464 [296] (B 36344967696 374 4312858896 [276,160,232,348,175] (C [132,130,6,129,5,3,260,7,645,646] 391) (C [144,388,304,36,272,416,148,52,688,788] 436)) (B 32050000400 246 286327056 [148,288,360,220,303] (S [20,6,22,70,5,21,3,68,7,740,530] 36294770976) (C [144,388,36,272,416,52,644,660,688,788] 436))) (S [144,136,24,152,280,264,12,272,28,40,56,532,560,1436] 36309393936))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_6 : checkCert 9 4 512 511 [72,98,60,15] [(27468702224,[65792]),(4581294080,[2,3])] c_9_4_6 = true := by decide +kernel
private def c_9_4_7 : Cert := (B 27468702224 152 16781568 [250] (B 36344967696 80 16842752 [170,95] (B 36344967696 508 4581298432 [428,356,448,463] (S [68,66,6,70,65,5,3,67,7,581,602,642,672,752,1223] 17571414816) (B 36344967696 510 4581298448 [340,430,260,358,412,450] (S [48,36,20,52,34,18,50,6,38,192,96,224,136,72,200,40,168,104,672,1206] 23463150081) (S [68,66,6,70,65,5,3,67,7,96,72,40,104,36,100,12,44,581,602,672,687,1351,991,896] 35557429776))) (B 36344967696 384 4563402752 [482,444,399,292] (S [24,12,28,268,9,25,5,264,13,10,26,6,14,96,80,72,40,104,88,56,532,560,771,1309] 31763694096) (B 36344967696 464 4580245504 [479,327] (S [96,80,112,72,40,104,24,88,560,704,832] 32282923536) (B 36344967696 472 4580249600 [320,380,335] (S [40,36,12,34,10,42,6,38,14,72,66,74,65,9,3,67,11,560,615,642,767,1198,1006] 22590748176) (B 36344967696 508 4581298432 [356,448,463] (B 36344967696 432 4564516864 [76,447,387,295] (S [40,34,10,42,138,9,3,35,11,96,80,328,112,72,104,24,88,56,196,68,36,100,84,52,532,642,1195,1400,788,886] 36278976816) (S [72,68,12,66,10,74,6,70,14,588,752,780,835,1230] 31225620096)) (B 36344967696 510 4581298448 [260,358,412,450] (S [72,68,12,66,10,74,6,70,138,9,3,67,642,704,1230] 22690357506) (S [615] 36312404496))))))) (B 27468702224 144 16781312 [242,159] (B 31763669520 264 268435712 [506,408,362] (B 36344967696 76 16781568 [220] (S [160,130,34,162,129,258,3,288,35,18,10,17,9,40,11,639,847,898,1443,563,771,1007,645,538] 34411463286) (B 36344967696 324 4311744768 [468] (B 36344967696 416 4564451328 [90,431,167] (S [24,18,10,26,17,9,34,3,40,11,1083] 32285872656) (S [24,20,12,28,18,10,68,6,72,14,623] 36327023376)) (S [623] 35000762736))) (B 31763669520 328 269484288 [472] (S [24,20,12,28,17,9,260,5,264,13,1309] 32282862096) (B 31763669520 76 1049088 [220] (B 31763669520 448 286261248 [508,463,288,387,432,364,447,303] (S [24,18,10,257,17,9,258,3,264,11,1307,676] 32285872416) (B 31763669520 464 286265344 [479,320,380,335,259,403,319,304] (S [] 36342878496) (B 31763669520 504 286331136 [360] (S [619,751,894,534,649] 34967279376) (S [874] 36343861536)))) (B 31763669520 332 269484544 [476] (B 31763669520 88 1052928 [388,486] (S [24,18,10,26,17,9,25,3,40,11,20,12,28,5,264,13,192,160,96,136,72,104,643,832,909,1083,1309,895,959,800] 18631324176) (S [24,20,12,28,17,9,260,5,264,13,96,80,48,72,40,104,88,56,1309] 32282923536)) (B 31763669520 380 269554176 [320,479,464,335] (S [136,130,10,257,129,9,258,3,264,11,874,1419,596,808] 32284827936) (B 31763669520 510 286331408 [268,366,412,450] (S [40,36,12,44,76,9,68,5,72,13,34,10,42,6,38,14,80,20,66,18,82,70,192,160,96,224,132,100,140,136,48,112,104,24,764,770,800,832,1133,1198,1366,1508,538] 36042928641) (S [96,72,40,104,68,36,100,12,76,44,615,622,623] 35268149616))))))) (B 27468702224 408 33558784 [506] (B 32050000400 244 286327040 [] (B 36344967696 380 4312862976 [320,186,335] (C [12,257,9,260,5,264,13,96,80,68,36,100,224,52,560,644,648,780,1421,1007,672] 244) (B 36344967696 383 4312862993 [285,323,368,138] (S [536,560,770,830,577] 22087688976) (S [536] 32281813776))) (B 32050000400 252 286331136 [192,314,207] (B 36344967696 84 16843008 [168,338] (C [40,290,56,34,296,50,10,42,560,800] 314) (S [532] 36312338736)) (B 32050000400 255 286331153 [157,195,240,266] (B 36344967696 500 4581294336 [260,455,358] (S [265,40,56,280,296,264,9,272,288,536,708] 31694604336) (S [276,144,176,36,272,148,52,532,536,560,816] 32281813776)) (B 32050000400 436 537985280 [] (B 32050000400 212 285278464 [] (S [] 32281875216) (B 32050000400 84 16843008 [] (S [96,80,112,72,40,104,224,88,56,560] 36312404496) (S [] 36308407056))) (B 32050000400 500 554762496 [] (B 32050000400 208 285278208 [292,298,223] (S [96,80,112,72,40,104,352,88,56,560] 32285872656) (B 32050000400 236 286265600 [] (C [72,322,66,82,10,74,96,40,104,68,36,100,12,44,530,752,770,778,832,1370,672] 236) (B 32050000400 238 286265616 [140] (S [642] 32284828176) (S [880] 35553359376)))) (S [536] 36308345616)))))) (B 27468702224 384 33554432 [482,444,399] (B 27468702224 232 17891584 [] (S [96,112,68,36,100,224,160,52,560,638,676] 35553370896) (B 27468702224 238 17891856 [140,259,304,319] (S [96,72,40,104,68,36,100,12,76,44] 31276229136) (S [12,28,9,132,5,136,13,72,40,36,160,44,96,104,56,532,536,560,638,652,680,1181] 35554419216))) (B 27468702224 400 33558528 [498,415] (B 27468702224 136 16777472 [279,234] (B 36344967696 320 4311744512 [456,178,380,335] (S [24,12,28,10,68,6,72,14,530,532,533,630,631,702] 36329169936) (B 36344967696 340 4311810304 [476,76] (B 36344967696 376 4312862720 [] (B 36344967696 318 4296085776 [258,334,21,394,157,240,255,119,179,195] (C [131,34,18,50,146,17,49,3,35,19] 179) (S [] 27786498336)) (S [] 32316346656)) (S [560,895,1020,835] 22087627056))) (B 27468702224 248 17895680 [] (B 36344967696 123 17895441 [25,390] (C [96,112,72,40,104,24,88,56,560,592] 248) (S [622] 36276888336)) (B 27468702224 119 1118481 [21,394] (B 32050000400 380 286331136 [320,341,178,335] (S [20,12,28,10,260,6,22,14,136,132,257,9,5,133,13,536,642,780,1310,1421,530,641,1021] 27741340176) (S [536,622] 36276888336)) (B 27468702224 252 17895936 [192,306,207] (S [532,752,770,797] 32267133456) (B 27468702224 255 17895953 [157,195,240,258,318] (S [532] 32267133456) (S [532,622] 36293665296)))))) (B 27468702224 248 17895680 [] (B 36344967696 436 4564517120 [] (B 36344967696 76 16781568 [] (B 36344967696 442 4564520976 [] (C [144,152,280,9,272,384,276,36,148,532,536,560,648,688,766,904,690,776,1433,1019,771,831,816] 436) (S [] 36311340576)) (B 36344967696 476 4580249856 [] (B 36344967696 383 4312862993 [285,323,368] (C [276,144,304,36,272,148,52,532,560,688] 436) (S [] 32282862096)) (S [672] 36309443856))) (B 36344967696 500 4581294336 [] (B 36344967696 383 4312862993 [285,323,368,132,455,230] (S [575,638,688,763,769,1017] 35989571376) (S [] 32282862096)) (B 36344967696 508 4581298432 [260,448,463,358,203] (B 36344967696 432 4564516864 [76,447,387,187] (B 36344967696 18 65552 [169,429,94,466,278] (C [96,80,48,112,72,40,104,24,88,56] 248) (S [40,257,392,264,9,288,384,258,10,641,642,648,672,1449,1450,533] 32269222176)) (S [] 36311294256)) (S [144,276,152,280,148,12,272,28,532,536,1436] 36308345616)))) (B 27468702224 440 33624320 [] (B 32050000400 252 286331136 [192,207] (S [532,680] 36312338736) (B 32050000400 255 286331153 [157,195,240] (B 36344967696 500 4581294336 [260,455,358] (B 36344967696 298 4296019984 [] (S [536,634,638] 27170973441) (S [536,638,672,928,932,1018] 6498182256)) (S [] 32281813776)) (B 32050000400 500 554762496 [] (B 32050000400 216 285282304 [] (S [] 32282923536) (B 32050000400 88 16846848 [] (S [800,880,644] 36312331536) (S [] 36309455376))) (S [] 36308345616)))) (B 27468702224 252 17895936 [192,207] (B 31763669520 383 269554193 [285,323,368,477] (S [532,581,622] 14787171456) (S [144,136,152,132,148,12,272,28,532,536,1436] 32282862096)) (B 27468702224 504 34672896 [] (B 32050000400 255 286331153 [157,195,240,264,459,362] (S [] 32281813776) (S [] 36308345616)) (B 27468702224 255 17895953 [157,195,240] (B 31763669520 508 286331392 [268,448,463,366] (C [12,28,140,9,5,13,532,536,644,648] 157) (S [] 32282862096)) (B 27468702224 508 34673152 [448,463] (B 27468702224 216 17830144 [292] (S [536] 32285872416) (S [648,880,652] 35557429536)) (S [144,276,152,280,148,12,272,28,532,536,1436] 36309393936))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_7 : checkCert 9 4 512 511 [98,60,15] [(27468702224,[1048832,65792]),(4581294080,[2,3])] c_9_4_7 = true := by decide +kernel
private def c_9_4_5 : Cert := B 27468702224 72 1048832 [] c_9_4_6 c_9_4_7
private lemma h_9_4_5 : checkCert 9 4 512 511 [98,60,15] [(27468702224,[65792]),(4581294080,[2,3])] c_9_4_5 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_6 h_9_4_7
private def c_9_4_3 : Cert := B 27468702224 40 65792 [20,118] c_9_4_4 c_9_4_5
private lemma h_9_4_3 : checkCert 9 4 512 511 [98,60,15] [(4581294080,[2,3])] c_9_4_3 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_4 h_9_4_5
private def c_9_4_10 : Cert := (B 31781564944 134 16777488 [174,112,127,87,107,67] (B 36344967696 440 4564520960 [507,400,467,415,395,281] (B 36344967696 320 4311744512 [147,187,494,454,360,340,380,335,268] (C [136,130,10,138,266,9,258,3,131,11] 395) (S [48,34,18,50,33,17,49,3,35,19,1203] 14635450656)) (B 36344967696 442 4564520976 [402] (S [136,72,130,66,194,10,138,74,18,704,770,1482,990] 35776455456) (S [274,144,80,208,130,66,194,18,146,82,825,888,959,1490] 35524908576))) (B 31781564944 432 286326784 [447,407,427,387] (B 36344967696 38 1048848 [409,208,248,223,203] (S [48,34,18,50,33,17,3,35,160,588,642,1009,1203,577,780] 36309198096) (B 36344967696 376 4312862720 [336,351,331] (S [36,34,6,38,33,5,68,7,160,96,224,132,288,320,578,612,698,704,773] 14100615696) (S [36,34,6,38,33,5,3,132,7,68,70,134,80,18,82,146,17,144,578,642,704,1191,792] 15120888066))) (B 31781564944 208 33619968 [248,38,223,203] (B 31781564944 384 285212672 [422,424,404,444,399] (B 36344967696 344 4311814144 [382,342,362,322] (S [567,643] 14635266576) (S [] 35490440976)) (B 31781564944 388 285212928 [428] (S [] 19430592816) (B 31781564944 452 301990144 [492] (B 31781564944 304 269549568 [507,319,281,259,299,279,467] (S [72,68,12,258,10,260,6,70,14,578] 22674629136) (B 31781564944 506 303108112 [258,298,466,280,318,278] (C [72,66,10,9,130,3,136,11,586,650] 203) (S [68,6,70,262,5,3,260,7,132,134,578,642,770,904,1351,1415,879,943,864,928] 35553240336))) (S [192,132,68,196,324,388,194,6,134,70,224,36,164,100,814,1478] 19447304496)))) (B 31781564944 384 285212672 [424,404,444,399] (B 36344967696 324 4311744768 [364] (S [36,34,6,33,5,3,68,7,550,578,676,698,747] 35491504656) (B 36344967696 336 4311810048 [376,351,331] (S [36,34,6,33,5,68,7,130,3,132,550,578,612,622,623,686,1127] 18126164496) (S [550,612,622,623,688,703] 18927276336))) (B 31781564944 152 16846848 [] (B 36344967696 352 4312793088 [504,372,367,327,464,479,459] (S [24,18,10,26,17,9,25,3,264,11,136,72,200,132,68,12,140,384,704,1011,1307,1484,531,547] 36011590416) (S [96,80,48,34,98,18,82,320,578,624,747,1002] 35806868256)) (B 31781564944 392 285216768 [412] (S [274,144,80,208,194,18,146,82,550,578,598,624,639,642,942,1006,579,599] 22650782256) (B 31781564944 408 285282304 [] (S [36,34,6,33,5,3,132,7,550,612,642,688,747] 36025356816) (B 31781564944 440 286330880 [400,415,395] (S [36,34,6,33,5,3,132,7,550,642,747] 36025233936) (B 31781564944 504 303108096 [464,479,459] (S [80,18,82,146,17,81,3,144,24,88,10,9,264,11,36,34,6,33,5,68,7,160,96,224,132,288,320,384,136,72,260,12,550,578,704,769,1011,1235,1242,763,773,780,537,1307] 18127136016) (S [274,144,80,208,194,18,146,82,36,34,6,33,5,3,68,7,550,578,624,642,747,1002,1490] 36293665056))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_10 : checkCert 9 4 512 511 [40,246,20,226,60,15] [(13742772480,[4353]),(4581294080,[2,3])] c_9_4_10 = true := by decide +kernel
private def c_9_4_12 : Cert := (B 31763669520 42 65808 [133,84,244,199] (B 36344967696 368 4312858624 [501,383,257,299,417,341,317,323,483] (S [20,18,6,22,17,5,21,3,36,7,916,919,1079,840] 14368064016) (B 36344967696 508 4581298432 [264,424,348,448,490,463,397,330] (S [20,18,6,22,38,5,21,3,36,7,1079,831] 35523883296) (S [40,36,12,44,33,9,41,5,37,13,24,20,28,18,10,26,6,22,14,96,80,48,112,72,104,88,56,669,1325,879] 35806979856))) (B 31763669520 50 69648 [76,236] (B 31763669520 216 17830144 [] (B 36344967696 400 4563468288 [476,466,415,260,155,310,420,326,486] (S [96,80,48,112,72,40,104,24,88,56,845,895] 31010869776) (S [24,20,12,28,18,10,26,6,22,14,136,132,140,129,9,5,13,40,36,44,34,38,645,649,988,1022,1310,1421,772,959,975,784,960,1020] 26869048176)) (B 31763669520 400 285216768 [476,466,415] (S [40,36,12,44,33,9,5,13,24,20,28,18,10,26,6,22,14,772,776,1325,879] 35810132496) (B 31763669520 504 286331136 [344] (S [24,20,12,28,140,9,132,5,136,13,18,10,26,6,22,14,40,36,44,34,42,38,1181,1310,735,958] 18916517136) (B 31763669520 506 286331152 [456,346,440,280] (S [20,12,28,140,9,25,5,136,13,192,144,80,132,68,196,320,84,645,925,1181,735,720] 23746200336) (S [12,28,140,9,132,5,136,13,24,20,18,10,26,6,22,14,129,144,130,146,145,3,19,192,80,72,200,320,88,643,645,649,1181,1310,1421,735,958,959,720,898,1427,991] 35557429536))))) (B 31763669520 208 17829888 [223,157] (B 31763669520 104 1114368 [22,201,182] (B 36344967696 264 4294971392 [446,286,472,424,330,490,386] (S [48,36,20,52,33,100,68,5,80,21,597,816,895,1141] 30425891616) (S [645,1010,784] 35253528336)) (B 31763669520 402 285216784 [] (S [48,40,24,56,34,18,50,10,42,288,979,771] 27788395296) (B 31763669520 506 286331152 [298,346,440,280] (S [20,18,6,33,38,5,34,3,36,7] 35289121296) (S [24,20,12,28,18,10,6,14,40,36,44,33,9,68,5,72,13,534,538,956,1310,958] 34750161696)))) (B 31763669520 464 286265344 [479,413] (S [24,20,12,28,9,68,5,72,13,192,132,129,65,320,384,136,144,258,130,18,146,6,96,80,48,36,288,588,624,649,715,769,784,1117,765,705,1477,1481,534,538] 14330136336) (B 31763669520 186 16847120 [26,100] (B 36344967696 402 4563468304 [502,342,436,276] (S [] 35020624656) (B 36344967696 466 4580245520 [400,500,415,389,340,455] (S [48,36,20,33,292,5,37,288,96,80,112,72,40,104,24,56,769,772,829,1333] 30942978576) (B 36344967696 498 4581294096 [338,432,272,372,447,287,261,421,387,487,327] (S [20,18,6,22,17,5,21,3,19,7,960,1175] 31747965456) (S [24,20,12,28,76,9,25,5,72,13,1117] 34703037216)))) (B 31763669520 506 286331152 [346,440,280] (S [] 36092072496) (B 31763669520 466 286265360 [400,415] (S [24,20,12,28,18,10,132,6,14,48,40,56,34,50,42,288,96,80,72,534,616,624,1016,1182,769,829] 31814013216) (B 31763669520 498 286330896 [338,432,272,447,287,387] (B 31763669520 360 269549824 [] (S [20,18,6,33,17,5,34,3,36,7,40,12,44,9,68,72,13,596,960,1079,1133,893,533,693] 15156462096) (B 31763669520 488 286327040 [328] (S [533,596,693] 15156400656) (S [20,18,6,17,5,130,3,132,7,534,616,1175] 31815057696))) (S [80,72,24,68,20,12,28,588,596,600,956,1372,1020] 36092072736)))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_12 : checkCert 9 4 512 511 [175,126,160,66,226,60,15] [(27200266768,[4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_12 = true := by decide +kernel
private def c_9_4_14 : Cert := (B 36344967696 18 65552 [122] (B 36344967696 384 4563402752 [506,402,488,444,399,280,164,182] (S [24,20,12,28,17,9,25,5,136,13,575] 27247715376) (B 36344967696 400 4563468288 [504,415,397] (B 36344967696 164 269484288 [182] (S [] 36044886816) (B 36344967696 253 286331137 [149,193,211,266,459] (S [192,96,224,352,416,196,448,164,100,672,769,873,891,625,652] 36061725456) (S [96,80,48,112,176,208,100,20,52,621,672,766,767,832] 6516331056))) (B 36344967696 404 4563468544 [508,448,466,463] (S [750,767,772,773,877,895] 14049351456) (B 36344967696 500 4581294336 [] (B 36344967696 164 269484288 [336,182,351,333] (S [] 36312273456) (B 36344967696 432 4564516864 [68,447,86,429,387,455,491,265,164,351,182,333,283,336] (C [] 164) (S [621,639,747,766,643,703] 35556308496))) (B 36344967696 502 4581294352 [484,276,380,320,164,182,338,335] (S [24,20,12,28,17,9,68,5,21,13,898] 31542621216) (S [80,48,100,20,144,272,52,548,621,672,704,747,764,766,643,644,660,703,688] 36308345136)))))) (B 36344967696 144 268500992 [248,159] (B 36344967696 50 1114128 [] (B 36344967696 336 4311810048 [351] (S [20,18,6,22,17,5,66,3,19,7,136,132,12,129,9,13,24,10,26,14,645,649,652,1018,1111,1421,770,959] 31767872016) (B 36344967696 368 4312858624 [383,333,279,323,467,477] (S [192,160,96,224,132,100,548,571,619,716,758,773,788,800,832,999,1003,1014,777,827,580] 36011590416) (S [40,12,44,34,10,42,6,38,14,136,132,129,9,5,13,96,290,100,66,98,548,645,649,652,750,1010,1326,1421,959,960,800,1382,1014,788,892] 27989864976))) (B 36344967696 386 4563402768 [490,446,302,264,38,182,408] (S [72,66,10,74,138,9,73,3,136,11,623,639] 35472750096) (B 36344967696 125 17895681 [21,65,209,138,247,203,38,182,103] (B 36344967696 492 4581232896 [388,453] (S [24,18,10,26,17,9,25,3,19,11,72,68,12,76,66,74,6,70,14,847,1083,1358,959] 23746265616) (B 36344967696 508 4581298432 [260,364,404,448,486,469,463,398,325] (S [96,80,48,112,66,34,98,18,82,50] 31010930976) (S [40,36,12,44,33,9,41,5,37,13,160,136,168,132,164,140,878,1325,957] 36294517776))) (B 36344967696 506 4581298192 [258,362,402,280,318,38,182] (S [66,10,74,9,73,3,136,11,577,623,639,643] 35472750096) (S [24,20,12,28,17,9,5,72,13,619,622,623,763,537] 36261094176))))) (B 36344967696 384 4563402752 [488,444,399] (S [96,112,100,20,160,52,548,560,634,638,747,788,1018,643,703,792,676,688] 35553370416) (B 36344967696 400 4563468288 [504,415] (B 36344967696 80 16842752 [424,95] (B 36344967696 70 16777488 [25,494,470,390,251,268,348,147,171] (S [548] 26448577296) (S [6,65,70,5,66,3,68,7,20,18,17,72,12,76,10,74,14,531,533,534,546,548,672,687,942,1127,1303,648,728,1015,789,650] 35776455456)) (B 36344967696 268 4294971648 [147,494,251,390,25] (S [24,20,12,28,18,10,26,6,72,14,560,638,704] 23494599696) (S [80,66,18,82,146,194,81,3,72,24,88,280,20,12,76,28,622,639,672,704,776,579] 22070716176))) (B 36344967696 402 4563468304 [506,280] (B 36344967696 252 286331136 [148,192,472,314,34,207,182] (S [40,36,12,44,33,9,41,5,136,13] 35535660336) (S [96,290,112,66,336,98,18,82,24,20,12,28,10,26,6,14,560,638,747,892,534,643,832,1394] 36061790736)) (B 36344967696 118 17891600 [] (B 36344967696 456 4580184064 [] (B 36344967696 272 4295032832 [376,498,287] (C [48,82,20,52,18,6,80,96,546,562] 118) (B 36344967696 466 4580245520 [] (C [82,20,52,18,6,96,560,704,776,1002,1018,546,562,898,592] 118) (B 36344967696 470 4580245776 [] (B 36344967696 432 4564516864 [447,387,491,35,265,182,383,412,348,279,323,368,168] (C [] 432) (B 36344967696 436 4564517120 [] (S [24,20,12,28,18,10,6,14,534,560,772,958,1018,898,1002,546,704] 27238023696) (S [72,12,76,66,10,74,6,580,582,747,766,643,662,703,832] 22674563856))) (S [560,1018,562] 35552372016)))) (B 36344967696 183 269549841 [] (B 36344967696 260 4294967552 [364,486] (S [24,18,10,42,9,3,40,11,537,760,762,766,959,662,899,1003,545,777,895,1083,831] 30979473936) (S [20,18,6,5,3,260,7,529,533,534,637,766,1022,1303,895,777,1003,899,959,776,1002,898] 36307096326)) (B 36344967696 252 286331136 [148,192,34,207,182,84,168] (C [] 118) (B 36344967696 508 4581298432 [404,448,463] (S [40,12,44,10,42,6,546,548,648,672,747,750,760,772,998,550,643] 36044875056) (S [747,766,1014,643,703,788,892] 36028367376))))) (B 36344967696 466 4580245520 [] (B 36344967696 50 1114128 [] (B 36344967696 186 269553680 [136] (C [48,81,20,52,100,49,5,96,18,22,66,3,19,192,144,130,194,146,82,1002,1011,545,898,592,1141,765,705,755,529,1111,735,720] 466) (S [] 36093247776)) (B 36344967696 432 4564516864 [447,387,491,265,182] (C [146,20,52,18,50,6,144,560,672,704,546] 182) (S [704,747,643,703] 36311229216))) (B 36344967696 498 4581294096 [272,376,287] (B 36344967696 148 268501248 [252,192,479,464,306,34,207,182,331] (C [72,66,10,74,65,9,73,3,264,11] 331) (B 36344967696 404 4563468544 [508,132,236,448,50,463,182,331] (S [40,36,12,44,9,41,5,264,13,780] 26160216096) (B 36344967696 436 4564517120 [164] (S [48,40,24,56,18,10,42,160,638,702,764,1020,704,960,976,546,562] 36093247776) (S [96,80,48,112,100,20,52,548,672,790,894,834,688] 36308345136)))) (B 36344967696 502 4581294352 [276,380,320,182,335] (S [24,20,12,28,18,10,68,6,22,14,791] 31512011136) (S [] 36307358256))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_14 : checkCert 9 4 512 511 [104,226,60,15] [(27200266768,[1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_14 = true := by decide +kernel
private def c_9_4_16 : Cert := (B 31763669520 320 269484032 [479,464,380,335] (S [12,44,10,132,6,136,14,24,18,257,17,9,258,3,264,11,130,129,68,66,65,5,7,96,72,160,168,288,546,548,552,1198,1307,1419,596,1006,780] 19383088656) (B 31763669520 336 269488128 [351] (B 31763669520 257 268435457 [94,401,483,317] (S [6,65,33,5,66,3,10,9,129,130,7,546,547,548,552,608,623,1127,1131,763,537] 35238801936) (B 31763669520 258 268435472 [93,402,318] (S [164,104,168,100,12,160,44,48,24,56,34,10,80,548,552,608,623,760,764,1260,1006,780,562] 36343730976) (B 31763669520 140 16777728 [476,19,332] (S [131,66,6,129,134,5,130,3,67,7,546,552,608,627,882] 35489477136) (B 31763669520 253 17895937 [109,193] (S [24,18,10,65,17,9,3,11,131,133,6,129,5,130,132,7,20,257,258,192,160,224,136,200,448,168,104,531,537,601,608,646,774,1115,1191,1303,584,772] 14335623696) (S [12,44,140,9,132,5,136,13,546,548,552,608,623] 34733388576))))) (B 31763669520 338 269488144 [] (B 31763669520 257 268435457 [401,483,317] (S [12,44,10,132,6,136,14,546,548,552,608,623,705,765,1014,1198,788,943,553,891,928,579,639] 36260172576) (B 31763669520 19 4113 [140,478,334] (S [48,24,56,18,50,10,80,26,546,552] 32318243616) (B 31763669520 504 286331136 [360] (B 36344967696 494 4581232912 [134,268,412,25,251,107] (S [637,577,698,554] 23463084816) (S [12,44,10,132,6,136,14,164,168,160,546,548,552,608,623,894] 36093239616)) (B 31763669520 505 286331137 [361] (S [164,104,168,100,12,160,44,132,136,546,548,552,608] 5139555456) (B 31763669520 465 286265345 [321,381] (S [12,44,10,132,6,136,14,546,548,552,608,623,868,537] 36042928656) (B 31763669520 497 286330881 [353] (B 31763669520 38 65808 [182] (S [104,168,97,9,160,192,545,552,608,623,766,1014,1019,584] 35468497776) (B 31763669520 375 269553937 [22,37,181,137,475,331] (S [36,12,44,140,10,42,6,38,14,104,168,100,160,552,608,623,659,765,840,960,584] 35541701136) (S [12,44,9,5,161,100,164,97,160,42,6,38,24,20,18,10,14,534,538,545,546,548,549,552,553,608,623,770,1018,1133,765] 35485013616))) (B 31763669520 508 286331392 [364,448,463] (S [24,20,12,28,18,10,6,14,552,645,649,756,760,772,776] 31516213536) (B 31763669520 509 286331393 [365,449] (S [12,44,10,132,6,136,14,546,548,552,760,773,999] 13192619136) (S [164,104,168,100,12,160,44,132,136,546,548,552,608,864] 5139555456))))))))) (B 31763669520 186 16847120 [42] (B 36344967696 340 4311810304 [382,322,466] (S [24,18,10,26,17,9,258,3,11,192,160,224,132,448,164,100,580,608,750,843,1002,708,776] 22120252176) (B 36344967696 372 4312858880 [] (B 36344967696 452 4580180224 [494,268,412] (C [276,80,48,260,336,100,20,52,580,638,596] 372) (S [608,623,750,1020] 36090233136)) (B 36344967696 508 4581298432 [364,448,490,463,264,199,100,244,408] (C [] 100) (S [164,40,104,168,100,12,160,44,548,608,623,638,766] 35536582416)))) (B 31763669520 200 17826048 [] (B 36344967696 504 4581298176 [304,360,319,259,459,403] (S [20,18,6,17,5,3,19,7,160,136,168,132,392,164,12,140,44,533,534,552] 27975296016) (S [73,10,74,9,66,3,72,104,328,98,6,129,5,130,132,7,80,24,88,56,548,550,552,554,608,623,643,1002,1131,1386,763,776,1018,537,646] 35489477136)) (B 31763669520 216 17830144 [72] (B 36344967696 468 4580245760 [324] (S [6,70,5,66,3,68,7,40,12,44,10,14,546,548,550,554,1007,1127,759,533] 36039914256) (B 36344967696 500 4581294336 [356] (S [48,20,52,17,272,40,12,44,10,132,6,14,546,548,550,751,772,788,800,816,1333,893,537] 36040962576) (B 36344967696 508 4581298432 [436,292,364,448,463,391] (S [40,36,12,44,10,132,6,38,14,546] 35541635376) (S [40,12,44,10,132,6,14,546,548,550] 35541635856)))) (B 31763669520 472 286265600 [328] (S [10,74,9,66,3,72,12,44,6,14,546,548,550,552,554,608,623,1007,1131,763,537] 36040962576) (B 31763669520 504 286331136 [360] (S [12,44,10,132,6,136,14,164,168,160,546,548,552,608,623] 35541635856) (B 31763669520 508 286331392 [364,448,463] (S [12,44,10,132,6,136,14,546,548,552,608,623] 35541700896) (S [12,44,10,132,6,136,14,164,168,160,546,548,552,608,623] 35541701136))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_16 : checkCert 9 4 512 511 [159,144,226,60,15] [(27200266768,[1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_16 = true := by decide +kernel
private def c_9_4_18 : Cert := (B 31763669520 42 65808 [426] (B 36344967696 336 4311810048 [378,351] (S [40,12,44,9,41,5,136,13,24,10,26,266,258,3,264,11,80,112,100,20,84,52,548,560,575,608,652,773,789,999,1197,533,1021,577,961,1003,777,1307,580] 15107248656) (B 36344967696 191 269553937 [149,131,176,268,494,68,452,110,244,199] (S [96,80,48,112,72,40,104,24,288,56,853,895] 35539612176) (S [146,20,52,34,164,50,6,38,160,560,638,762,788] 36044886576))) (B 31763669520 208 17829888 [223] (S [12,44,10,42,6,38,14,24,56,168,136,160,546,548,552,560,575,638,792] 27991953696) (B 31763669520 336 269488128 [351] (S [12,44,9,132,5,136,13,546,548,552,638,652,1197,1021] 30473077536) (S [12,44,10,42,6,38,14,24,56,168,136,160,546,548,552,560,638,792,1134,1006,780,643] 36044886816))))
private lemma h_9_4_18 : checkCert 9 4 512 511 [399,444,384,226,60,15] [(27200266768,[1052672,1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_18 = true := by decide +kernel
private def c_9_4_20 : Cert := (B 31763669520 112 1118208 [127,67,467] (B 31763669520 438 285282576 [38,89] (S [24,20,12,28,10,6,22,14,9,25,5,13,48,146,56,34,168,50,42,529,533,567,584,659,672,772,780,906,1310,641] 27939783456) (S [24,20,12,28,9,5,13,44,10,6,48,56,168,50,529,533,537,548,550,552,554,672,906,910,1117,546] 36044886816)) (B 31763669520 257 268435457 [158,483,317] (S [12,44,33,9,5,66,6,129,65,130,3,386,258,194,320,384,80,112,304,104,24,288,548,549,552,553,560,579,608,638,643,758,834,895,1133,1021,704] 14051340576) (B 31763669520 258 268435472 [157,318] (S [164,104,168,100,12,24,56,34,10,80,548,552,560,608,672,704,764,1260,1006,780,562] 36343730976) (B 31763669520 503 286331153 [103,277,138] (S [548,560,672,893] 27919480116) (B 31763669520 252 17895936 [192,34,207,434] (S [72,68,12,257,65,9,5,13,80,24,20,272,28,581,585,596,600,1357,1372,879,894] 6045516576) (S [148,80,112,176,208,100,20,52,560,639,672,579] 13512241536))))))
private lemma h_9_4_20 : checkCert 9 4 512 511 [415,400,226,60,15] [(27200266768,[17825792,1052672,1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_20 = true := by decide +kernel
private def c_9_4_22 : Cert := (B 31763669520 186 16847120 [] (B 36344967696 340 4311810304 [] (B 36344967696 148 268501248 [] (S [164,196,104,168,100,12,44,546,548,608,672] 35541635856) (B 36344967696 352 4312793088 [367] (S [12,9,5,13,24,20,10,6,530,560,650,767,770,772,773,777,780,784,990,1002,1018,1019,581,588,617,776,1357,546,664] 31763694096) (B 36344967696 244 286327040 [] (S [24,10,9,3,12,6,530,552,554,560,650,672,688,770,772,784,990,1015,1018,1020,1022,538,776,778] 31509923856) (S [560,672] 36056625456)))) (B 36344967696 372 4312858880 [] (B 36344967696 467 4580245521 [65,251,125,25,100,272,502,230,337,195,130,498,287,276,11,406,471,341,96,4,368,155,255,121,56,190,262,318,383,358,209,144,240,327,134,199,69,159,379,258,283,29,107,111,244,148,354,314,213,323,42,46] (C [] 467) (B 36344967696 508 4581298432 [136,448,463,50,498,327,96,272,368,408,236,100,130,287,232,412,276,111,383,11,406,502,4,504,230,333,56,190,140,323,134,452,329,379,107,283,54,459] (C [] 508) (S [80,66,82,274,81,3,320,530,560,608,650,703,784,894,895,958,643,772,834,624,639] 13513295376))) (B 36344967696 436 4564517120 [] (B 36344967696 84 16843008 [] (S [560,608,650] 35823641136) (S [560,672] 36039913776)) (B 36344967696 500 4581294336 [] (B 36344967696 76 16781568 [478] (C [146,24,56,168,10,144,560,638,672,704,546,562] 186) (B 36344967696 84 16843008 [416,431] (S [68,66,6,70,5,69,3,7,164,196,104,100,12,76,44,548,553,608,637,639,1018,577,579] 35489538576) (S [164,104,100,12,44,80,24,20,84,76,28,548,552,580,608,672,703,772,788] 35536459536))) (S [548,560,672,1014] 27986850096))))) (B 31763669520 173 16843265 [] (B 31763669520 257 268435457 [483,317] (C [12,44,33,9,5,13,548,552,951,955,549,553] 173) (B 31763669520 152 16781568 [] (S [546,765,1007,834] 35453887776) (B 31763669520 34 65552 [192,252,207] (C [40,36,12,44,33,9,132,5,136,13] 173) (S [530,552,608,703,1007] 27939783456)))) (B 31763669520 174 16843280 [] (B 31763669520 176 16846848 [191,17,131,243,112,67,127,110] (C [] 176) (B 31763669520 322 269484048 [382] (S [552,995,1002,769] 26934870816) (B 31763669520 189 16847361 [129] (C [12,44,10,132,6,136,14,546,548,552] 174) (S [608] 35991802656)))) (B 31763669520 191 16847377 [131,176] (S [24,20,12,28,9,5,13,259,66,10,3,67,11,35,529,533,537,608,762,770,947,979,1181,545,546,577,586,1355] 35557279026) (S [608,672] 36038988576)))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_22 : checkCert 9 4 512 511 [402,226,60,15] [(27200266768,[17829888,17825792,1052672,1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_22 = true := by decide +kernel
private def c_9_4_23 : Cert := (B 27200266768 18 4112 [] (B 27200266768 42 65808 [] (B 31781564944 464 302055424 [506,479,461,488,280,199] (B 31781564944 132 16777472 [67,412,329,347,174,150,127,85,109,112,244,394] (S [] 35554419216) (S [80,48,68,100,20,52,548,579,608,638,639,643,662,672,702,703,841,596,624,660,688] 30690149136)) (B 31781564944 110 17830160 [68,86] (B 36344967696 404 4563468544 [446,428,386,454] (S [694,776,780,792,844] 23463084816) (B 36344967696 508 4581298432 [440,448,490,466,463,395,264,131,199,176,244,350,332,282,191,149,173,413] (C [40,36,12,44,9,41,5,136,13,652] 173) (S [144,48,260,132,36,164,20,52,639,672,702,830,660] 35474716176))) (B 31781564944 127 17895697 [85,109,67,112] (S [273,144,80,208,336,65,193,17,145,81,571,644,758,1007,1018,1489,940,1019] 35489518176) (B 31781564944 282 268505104 [264,490,448,466,508,463,199,244] (C [80,48,208,100,20,52,580,608,624,672] 244) (S [100,164,5,80,48,20,161,116,180,97,17,144,224,548,580,597,608,623,624,644,672,688,704,747,750,751,762,766,705,708,720,724] 34683057696))))) (B 27200266768 208 2101248 [223,205] (B 27200266768 488 18940160 [506,298,280] (B 31781564944 486 303038736 [260,468,278] (S [] 15120627216) (S [12,44,34,10,42,6,38,14,548,552] 36344828736)) (B 27200266768 490 18940176 [264,472,282] (S [40,12,44,34,10,42,6,38,14,548] 36344828736) (B 27200266768 494 18940432 [268,476,286] (C [262,290,100,66,34,98,6,38,266,104,10,42,164,130,162,168,12,76,140,9,5,13,548,552,800,1382,1386,1446,1450,580,584,644,648] 205) (S [12,44,34,10,42,6,38,14,548,552] 36344894016)))) (B 27200266768 464 18878464 [479,461] (B 27200266768 385 17825793 [76,94,403,445] (S [137,72,104,168,200,97,9,73,548,549,552,553,1018,1257,763,792,537,677,932] 14637416976) (B 27200266768 257 16777217 [204,222,275,483,317] (S [80,145,129,65,17,81,9,144,24,260,20,264,12,140,28,48,104,288,56,552,608,704,705,723,780,816,834,1014,1018,1241,788,792,1436,553,579,639,1017] 31763694096) (B 27200266768 132 1048832 [329,347,150] (S [36,12,44,9,68,5,104,66,34,98,10,42,100,290,97,3,552,584,586,588,608,1011,1018,1133,1386,1388,547,639,894,579,834,1379,999,773,791] 19431641616) (S [12,44,9,68,5,72,132,136,13,104,100,144,24,257,17,145,272,384,34,6,38,66,548,552,588,608,652,1011,1018,1133,1197,1388,639,703,792,1433,579,582,643] 32282666256)))) (B 27200266768 127 1118737 [109,67,112] (B 31763669520 506 286331152 [394,488,280,347,329] (S [138,12,44,34,10,42,6,38,552,672,704] 36045017616) (B 31763669520 466 286265360 [448,508,463,396,414] (S [34,6,38,5,130,3,35,12,10,42,290,168,162,548,552,672,762,998,1002,1011,545,650,772,884] 18928324896) (S [12,44,34,10,42,6,38,548,552,672] 36044886816))) (B 27200266768 506 18944272 [488,280] (S [12,44,34,10,42,6,38,548,552,608] 36312273456) (B 27200266768 466 18878480 [448,508,463] (B 27200266768 129 1048577 [334,147,189] (S [624,630,638,1002] 35199993696) (S [161,100,65,196,97,5,192,12,44,34,10,42,6,38,548,552,608,672,780,1002,776] 35485013856)) (S [12,44,34,10,42,6,38,548,552,608] 36312273696))))))) (B 27200266768 122 1118480 [] (B 36344967696 109 17830145 [] (B 36344967696 174 269488400 [] (B 36344967696 140 268439808 [34,88,192,252,207,164,67,112,10,127,231,117,197,202,5,39,93,18,23,215,182,210,158,104,148] (C [] 140) (B 36344967696 412 4563472640 [] (B 36344967696 258 4294967312 [367,318,352] (C [144,24,260,20,264,12,140,28,554,644,788] 412) (B 36344967696 282 4295036944 [] (S [144,80,258,130,66,18,146,82,546,608,639,704,784,879,1007,1020,579] 23227089696) (S [546,554,608,704] 34698589536))) (B 36344967696 508 4581298432 [448,463] (C [82,24,56,18,10,80,546,560,608,784,1010,562] 122) (S [546,554,577,639,704,1007,1018,898,958] 35486389761)))) (B 36344967696 466 4580245520 [] (B 36344967696 140 268439808 [] (C [82,24,56,18,10,80,546,560,608,702,562] 122) (B 36344967696 412 4563472640 [] (S [548,552,608,704,766,834,894,991,1011,1014,545,644,772,788,957,897,1019,553] 35491489281) (S [552,639,704,766,960,1018] 35486389761))) (B 36344967696 498 4581294096 [272,381,287,321] (C [24,20,12,28,18,10,6,14,48,82,56,80,534,538,562,1182,991,976,546] 122) (B 36344967696 191 269553937 [131,176] (C [24,20,12,28,9,5,13,48,82,56,18,50,10,80,529,533,537,608,1181,546] 122) (S [672] 36038988576))))) (B 36344967696 466 4580245520 [] (B 36344967696 140 268439808 [] (C [82,24,56,18,10,80,560,608,702,704,546,562] 122) (B 36344967696 148 268501248 [] (C [274,144,80,208,130,66,194,18,146,82] 466) (B 36344967696 404 4563468544 [] (B 36344967696 257 4294967297 [379,483,317] (C [274,144,80,258,130,66,194,18,146,82] 466) (B 36344967696 208 285278208 [258,223,318] (C [164,196,104,168,200,100,12,44,82,24,56,34,10,80,560,608,672,1260,1006,780,562] 122) (C [274,144,80,208,130,66,194,18,146,82] 466))) (S [164,168,100,12,144,24,20,148,140,28,548,552,608,639,672,704,766,834,894,960,1014,644,772,788] 35553236496)))) (B 36344967696 498 4581294096 [272,287] (B 36344967696 148 268501248 [] (C [164,196,104,168,100,12,44,48,82,24,56,10,80,548,608,672,764,1260,704,976,1020,546,960,562] 122) (S [80,48,100,20,52,548,608,624,672,766,894,644,834,688] 36308345136)) (B 36344967696 502 4581294352 [276] (B 36344967696 464 4580245504 [38,479,203] (C [82,24,56,34,18,50,10,42,560,608] 122) (B 36344967696 468 4580245760 [34,192,310,252,207,88,164,338] (C [] 164) (S [274,144,130,400,162,18,146,384,554,560,608,830,770,1458] 32285807376))) (S [608] 36307358256))))) (B 27200266768 109 1114625 [] (B 31763669520 506 286331152 [280] (B 36344967696 404 4563468544 [] (B 36344967696 352 4312793088 [154,367,258,248,318,38,329] (C [96,80,112,104,24,88,56,552,560,584] 248) (S [274,80,66,336,98,18,82,320,144,130,400,162,146,384,265,12,268,9,5,264,266,10,6,552,560,639,772,879,624,770,1394,1458,584,648,549,829,769] 23154098736)) (B 36344967696 412 4563472640 [132] (S [24,18,10,26,9,25,3,152,80,136,104,88,56,160,144,130,400,162,146,384,552,560,639,579,991,976,554,1083,703,688,1272,1458,770,830] 32285872656) (B 36344967696 489 4581232641 [] (S [80,146,24,88,66,18,82,10,144,26,152,56,20,534,548,552,560,585,639,769,829,1242,549,584,624,1272,770,879] 32302645776) (S [274,80,66,336,98,18,82,320,560,639,624,1394] 9805452801)))) (B 31763669520 174 16843280 [] (B 31763669520 257 268435457 [431,483,317,416,67,127,18,112,369,434,275] (C [] 18) (B 31763669520 385 285212673 [445] (S [80,66,18,82,274,81,3,320,529,608,639,784,792,624] 13513025601) (B 31763669520 507 286331153 [281] (B 36344967696 466 4580245520 [41,68,349] (C [96,80,72,40,104,24,56,36,12,44,10,42,6,546,560,639,672,624,1272,771,831,550] 174) (S [552,639] 13512218496)) (B 31763669520 466 286265360 [] (C [12,44,9,5,13,548,549,552,553,1011,545] 109) (B 31763669520 467 286265361 [] (S [529,641,703] 35991802656) (S [144,130,18,146,274,145,3,384,639,959,1007,898,958,784] 13512218496)))))) (B 31763669520 466 286265360 [] (B 31763669520 132 16777472 [] (S [24,18,10,9,3,11,546,552,554,1011,545,1083] 36038865696) (B 31763669520 140 16777728 [] (B 31763669520 248 17895680 [] (C [274,144,80,130,66,194,18,146,82,552,720] 466) (B 31763669520 376 269553920 [] (C [274,144,80,130,66,194,18,146,82,864,879,770] 466) (B 31763669520 504 286331136 [] (C [274,144,80,130,66,194,18,146,82,864,879,770] 466) (S [672,704,764,960,1020] 35539611936)))) (B 31763669520 412 285217280 [] (B 31763669520 26 4368 [] (S [575,639,898,958,1011,545,549] 36261094176) (B 31763669520 282 268439824 [] (C [274,144,80,130,66,194,18,146,82,770] 466) (S [898] 35453564256))) (S [639,704,960] 35486389761)))) (B 31763669520 498 286330896 [272,381,287,321] (S [24,20,12,28,18,10,6,14,80,48,104,224,352,288,168,534,538,552,608,624,672,688,928,1182,991,704] 36344906016) (B 31763669520 191 16847377 [131,176] (B 31763669520 248 17895680 [72,203,37,154] (S [24,18,10,26,9,3,19,11,144,274,20,148,130,146,6,134,384,529,537,895,1015,1083,1430,990,836] 35539546416) (C [24,20,12,28,9,5,13,44,529,533,537,548,552,580,584,1181,546,704,719,588] 109)) (S [672] 36038988576)))))) (B 27200266768 110 1114640 [] (B 31763669520 506 286331152 [280] (B 36344967696 191 269553937 [131,176,330,411] (S [24,20,12,28,9,25,5,13,80,146,88,66,18,82,10,74,26,274,48,112,336,98,50,6,14,3,19,529,533,1181,1242,1394,546,648,1182,545] 27788525586) (S [552,672] 36038988336)) (B 31763669520 466 286265360 [] (B 31763669520 257 268435457 [367,483,317,352,131,191,176,433] (C [274,144,80,208,130,66,194,18,146,82] 466) (B 31763669520 208 17829888 [258,223,318] (C [12,44,34,10,6,14,548,552,758,762,550,554] 110) (C [274,144,80,208,130,66,194,18,146,82] 466))) (B 31763669520 498 286330896 [272,382,287,322,176,191,131,403] (B 31763669520 248 17895680 [72,475,203,310,344,38,153] (S [192,160,96,224,352,68,288,36,164,100] 17807409456) (C [24,20,12,28,17,9,5,13,70,74,44,10,6,14,533,537,580,584,1181,546] 110)) (B 31763669520 191 16847377 [131,176] (B 31763669520 125 1118721 [65,241] (C [12,44,10,68,6,72,14,546,548,552] 110) (S [] 36260172576)) (S [672] 36038988576))))) (B 27200266768 127 1118737 [67,112] (B 31763669520 506 286331152 [394,280,347] (S [552,672] 36038988336) (B 31763669520 498 286330896 [386,272,339,287,446,174] (C [] 174) (S [274,144,80,208,130,66,194,18,146,82,672] 36038988576))) (B 27200266768 506 18944272 [280] (S [552,608] 36307358256) (B 27200266768 466 18878480 [] (B 27200266768 401 17829889 [] (B 31763669520 208 17829888 [258,223,318] (S [161,100,164,196,97,5,192,193,104,168,200,9,12,34,66,529,548,582,588,608,672,755,758,1253,1257,1260,547,550,999,1003,1006,773,777,780,981,985] 36309443856) (C [274,144,80,208,130,66,194,18,146,82] 466)) (B 27200266768 257 16777217 [483,317] (C [274,144,80,258,130,66,194,18,146,82] 466) (B 27200266768 208 2101248 [258,223,318] (B 27200266768 72 1048832 [151,330] (S [548,550,788] 35238598416) (S [24,20,12,28,18,10,132,6,136,14,72,68,130,66,196,200,44,608,672,762,879,1182,1230,1260,577,835] 32318239296)) (C [274,144,80,208,130,66,194,18,146,82] 466)))) (B 27200266768 498 18944016 [272,287] (B 27200266768 136 1048832 [408] (S [66,98,290,97,288,320,546,562,608,624,688,834,864,1379,1003,777] 36342939936) (B 27200266768 140 1049088 [412] (S [152,80,48,136,72,104,24,56,552,672] 36042928416) (B 27200266768 375 17895697 [103] (S [140,72,104,68,100,12,76,44,548,552,767,1260] 10523870736) (S [140,72,104,68,100,12,76,44,548,552,579,688,880,893,895,1260,1020,960] 14803015296)))) (S [608] 36307358496)))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_23 : checkCert 9 4 512 511 [226,60,15] [(27200266768,[17829904,17829888,17825792,1052672,1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_23 = true := by decide +kernel
private def c_9_4_21 : Cert := B 27200266768 402 17829904 [] c_9_4_22 c_9_4_23
private lemma h_9_4_21 : checkCert 9 4 512 511 [226,60,15] [(27200266768,[17829888,17825792,1052672,1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_21 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_22 h_9_4_23
private def c_9_4_19 : Cert := B 27200266768 400 17829888 [415] c_9_4_20 c_9_4_21
private lemma h_9_4_19 : checkCert 9 4 512 511 [226,60,15] [(27200266768,[17825792,1052672,1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_19 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_20 h_9_4_21
private def c_9_4_17 : Cert := B 27200266768 384 17825792 [444,399] c_9_4_18 c_9_4_19
private lemma h_9_4_17 : checkCert 9 4 512 511 [226,60,15] [(27200266768,[1052672,1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_17 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_18 h_9_4_19
private def c_9_4_15 : Cert := B 27200266768 144 1052672 [159] c_9_4_16 c_9_4_17
private lemma h_9_4_15 : checkCert 9 4 512 511 [226,60,15] [(27200266768,[1114368,1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_15 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_16 h_9_4_17
private def c_9_4_13 : Cert := B 27200266768 104 1114368 [] c_9_4_14 c_9_4_15
private lemma h_9_4_13 : checkCert 9 4 512 511 [226,60,15] [(27200266768,[1048592,4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_13 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_14 h_9_4_15
private def c_9_4_11 : Cert := B 27200266768 66 1048592 [160,126,175] c_9_4_12 c_9_4_13
private lemma h_9_4_11 : checkCert 9 4 512 511 [226,60,15] [(27200266768,[4352]),(13742772480,[4353]),(4581294080,[2,3])] c_9_4_11 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_12 h_9_4_13
private def c_9_4_9 : Cert := B 27200266768 20 4352 [246,40] c_9_4_10 c_9_4_11
private lemma h_9_4_9 : checkCert 9 4 512 511 [226,60,15] [(13742772480,[4353]),(4581294080,[2,3])] c_9_4_9 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_10 h_9_4_11
private def c_9_4_26 : Cert := (B 32050000400 178 269549584 [] (B 36344967696 400 4563468288 [500,466,415,389,455] (S [130,10,138,266,9,258,3,11,96,80,112,72,208,104,24,88,56,560,643,771,954,1419,532,776] 34952595216) (B 36344967696 174 269488400 [] (S [280,176,400,24,152,56,130,18,146,274,145,19,560,648,656,680,703,767,784,1464,529,1018,1427,992,1007,1015,833,837,863] 36038538531) (B 36344967696 438 4564517136 [260,326,286] (S [96,80,112,72,24,88,56,552,560,656,703,1272] 35203208976) (B 36344967696 446 4564521232 [268,420,386,486,334] (S [262,36,290,52,34,18,50,38,22,656,671,816,920,925,975,1334] 23154145056) (S [130,18,146,274,145,3,19,656,703,759,767,784,799,898,1014,1427,641,773,1015] 27956375571))))) (B 32050000400 400 536936448 [500,466,415,389,455] (S [130,10,138,266,9,258,3,11,36,34,18,50,6,38,22,560,643,771,1419,532] 28040053296) (B 32050000400 106 17829904 [20,40,86] (B 32050000400 242 286326800 [176,191,151,171,165,131,231] (S [144,136,24,152,129,17,145,9,137,25,192,132,68,196,65,193,5,133,69,949,950,1015,1433] 14049280641) (B 32050000400 446 537989392 [406,426,420,386,486] (S [192,132,68,196,324,65,260,5,320,69,136,12,9,264,13,652,751,780,920,1477] 23154145056) (B 32050000400 510 554766608 [424,470,490,404,410,384,444,484,450,399] (S [652,688,693,703,759,771,643] 27249411186) (S [160,130,34,162,290,33,161,3,288,132,36,164,292,5,48,18,688,703,751,896,1014,1443,1445,959] 26600560416)))) (B 32050000400 170 269488144 [] (B 36344967696 446 4564521232 [276,420,386,486,342] (S [24,20,12,28,9,5,36,52,34,18,192,96,72,168,104,224,80,112,304,232,152,88,56,184,120,552,560,644,648,652,656,670,672,688,800,941,1181,1206,735,776,720] 19450257936) (B 36344967696 383 4312862993 [283,257,317,357,323,368,427] (S [81,24,56,33,17,72,9,80,25,36,52,34,18,50,6,88,68,84,12,76,28,38,5,37,3,290,164,130,162,288,306,180,146,178,304,166,22,54,258,192,264,272,152,532,560,648,656,672,1145,1206,1372,547,774] 14571491616) (B 36344967696 510 4581298448 [340,410,384,444,484,450,399] (S [24,12,28,76,9,25,5,72,13,36,52,34,18,50,6,38,22,44,132,37,532,545,552,560,905,1117,1334,989,649] 19435573761) (S [36,12,44,34,10,42,6,38,274,290,258,130,18,50,552,560,784,800] 31274119776)))) (B 32050000400 255 286331153 [155,129,189,229,195,240] (S [80,72,24,88,68,84,12,76,28,36,44,34,10,42,6,38,14,33,9,258,3,11,160,136,130,162,138,144,146,50,192,208,132,196,320,532,552,560,1244,1326,547,943,928] 10275541296) (B 32050000400 442 537989136 [416,482,431] (S [34,10,42,266,9,258,3,11,12,130,138,6,14,18,146,274,386,19,36,52,164,5,160,96,80,72,24,56,532,552,560,643,648,656,776,1323,1422,1427,545,644,1015,1205,533] 35288015376) (B 32050000400 446 537989392 [420,386,486] (S [36,52,164,34,18,50,12,28,5,24,9,25,96,80,56,192,224,112,72,104,152,88,184,120,532,552,560,644,652,656,660,670,671,672,688,752,780,784,800,816,880,1205,1206,1334,645,648,776,1181,1309,735,863,720,848] 35237880336) (B 32050000400 510 554766608 [410,384,444,484,450,399] (S [24,12,28,9,25,5,136,13,96,80,72,104,88,56,264,68,76,65,132,260,529,532,552,560,905,1181,1272,1309,1400,646,774,777,863] 23725094676) (S [36,12,44,34,10,42,6,38,290,258,130,162,18,146,50,552,560,672] 35552309856)))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_26 : checkCert 9 4 512 511 [100,126,66,26,60,15] [(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_26 = true := by decide +kernel
private def c_9_4_28 : Cert := (B 31781564944 112 17891328 [140,127,67,101] (B 36344967696 324 4311744768 [350] (S [131,10,42,138,9,130,3,35,11,48,145,24,56,152,168,49,144,25,290,52,18,50,6,22,160,132,164,129,388,161,5,133,37,289,276,292,546,548,784,827,1019,1195,1209,1334,1445,959,1007,1021,800,1333,1013] 14839800336) (B 36344967696 446 4564521232 [306,420,386,487,498,295] (S [48,146,162,52,148,18,50,6,144,22,772,1206,776] 30942978576) (S [160,132,164,129,388,161,5,133,37,548,830,910,990,1015,1445,772] 27956376336))) (B 31781564944 272 268500992 [479,464,287,261,453] (S [74,12,44,42,6,72,14,136,130,10,138,129,9,258,3,264,11,545,546,552,612,1134,1419] 32252384016) (B 31781564944 414 285282576 [388] (S [81,24,56,72,9,80,25,290,52,276,18,50,6,272,22,160,176,130,400,146,529,545,548,560,959,1145,1334,1021,769] 26398196016) (B 31781564944 478 302059792 [260,286,452] (S [36,12,44,10,42,6,72,14,546,552,869,933,959] 32284762896) (S [12,44,9,68,5,72,13,545,548,575,581,639,830] 35457803856)))))
private lemma h_9_4_28 : checkCert 9 4 512 511 [207,252,218,192,26,60,15] [(27486597648,[16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_28 = true := by decide +kernel
private def c_9_4_30 : Cert := (B 31781564944 68 16777472 [160,186,94,175] (S [827,998,1010,816] 34985095431) (B 31781564944 387 285212689 [447,421,432] (B 36344967696 336 4311810048 [351,325] (S [67,18,6,22,70,5,66,3,19,7,259,10,74,266,9,258,11,69,81,84,100,68,80,608,1009,1111,1355,532,552,577] 30470858016) (S [259,273,18,50,274,290,258,3,19,322,66,336,82,606,641,672,687,784,979,1331] 6547665456)) (B 31781564944 121 17895425 [] (B 36344967696 41 1052673 [80,235,174,95,69] (S [48,273,20,52,33,17,49,5,37,21,280,144,40,168,24,152,56,688,895,959,1005,1007,1010,1333,816,936] 14051402256) (B 36344967696 416 4564451328 [442,431] (S [552,560,577,585,726] 36344705601) (B 36344967696 482 4581228560 [288,314,303] (S [48,36,162,52,34,18,50,6,22,68,12,9,132,5,13,577,592,607,641,959,581,645,656,1206,1229,1005,777,550,728] 36327088386) (B 36344967696 498 4581294096 [304,319,293,259,487] (S [68,12,9,132,5,13,577,581,584,690,588,1229,1021] 14570324496) (S [545,592,606,607,816,831,805] 34751250996))))) (B 31781564944 155 16846865 [129,189] (B 36344967696 400 4563468288 [415,286,260,389,454] (S [273,24,56,33,17,264,9,272,25,280,304,336,88,560,592,624,869,895,1337,1019,864] 30710977296) (B 36344967696 304 4296081408 [433,498,319,293,259,487,358] (S [] 26332320816) (S [289,52,33,17,5,160,144,258,130,400,18,50,97,68,44,9,548,549,560,592,607,608,784,800,927,959,961,581,772,1333] 12925093761))) (B 31781564944 326 285212944 [] (B 36344967696 482 4581228560 [288,314,303] (S [48,36,52,34,18,50,6,22,68,12,9,132,5,13,262,258,3,19,7,532,577,641,895,959,581,592,645,656,982,1142,1229,648,1005,777,550,728] 27736424976) (B 36344967696 378 4312862736 [352,367,41,235] (S [67,6,33,5,37,3,35,7,70,82,52,18,50,22,262,258,532,577,592,607,641,682,772,967,581,596,618,773,1127,1142,648] 31762956816) (S [192,132,68,196,5,320,384,274,290,322,258,98,18,82,577,606,641,772,863,967,999,1477,773,799,805,831,848,991,816] 31509201696))) (B 31781564944 262 268435728 [] (B 31781564944 436 286327040 [] (S [641] 14048986896) (S [145,161,193,208,97,224,81,192,577,606,624,799,1265,784] 14050035216)) (B 31781564944 118 17891600 [136] (B 36344967696 454 4580180240 [260,396,286] (B 36344967696 304 4296081408 [440,498,319,33,59,293,259,395,487,429,169,227] (C [48,36,20,52,34,18,50,6,22,592] 118) (S [192,160,224,129,193,448,161,97,66,18,82,322,81,67,19,577,608,688,831,837,863,869,895,927,933,959,991,1505,771,848,880,1363] 10008093456)) (B 36344967696 470 4580245776 [276,412] (C [70,82,20,52,84,18,50,6,22,592] 118) (S [192,132,68,196,129,193,5,320,384,72,12,258,66,10,74,6,70,577,895,1477] 22672447536))) (B 31781564944 358 286261520 [] (S [131,6,134,5,130,3,132,550,606,641,656,671,672,743,645] 36056340276) (B 31781564944 374 286327056 [] (B 36344967696 454 4580180240 [260,114,286,140] (S [137,10,138,9,130,3,136,11,280,392,168,152,56,552,641,671,688,816,831,901,927,933,959,1195,545,656,943,928] 26432787216) (S [606,641] 27936642096)) (B 31781564944 454 301990160 [260,286] (S [70,36,12,44,10,42,6,14,584,626,690,893,588,1134] 22669301856) (S [577] 32231543856)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_30 : checkCert 9 4 512 511 [228,254,194,26,60,15] [(27486597648,[33554432,16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_30 = true := by decide +kernel
private def c_9_4_32 : Cert := (B 31781564944 304 269549568 [319,55,293,259] (B 31781564944 80 16842752 [339,373,344,95,69,333] (C [20,18,6,22,17,5,21,3,19,7] 55) (B 31781564944 132 16777472 [391,436,396,158] (S [638,766,888,890,892,923,608,612,872] 26362803216) (B 31781564944 374 286327056 [70,334] (S [702,766,923,956,1015,641,676,740,756] 28003496976) (S [72,68,12,130,66,10,74,6,136,14,638,702,766,859,956,1015,1230,612,676,740,756] 30909424656)))) (B 31781564944 306 269549584 [] (B 31781564944 96 17825792 [360,122,111] (S [80,66,18,65,194,81,3,19,48,36,161,33,5,160,130,6,257,258,260,7,34,162,289,290,135,39,288,549,579,641,702,766,795,798,830,891,894,911,954,959,986,1235,585,588,644,676,804,899,928,987,1205,1415,547,550,957,897] 27783402036) (B 31781564944 202 33558544 [] (B 31781564944 400 285278208 [415,151,389] (S [72,24,88,152,136,12,28,532,560,652,762,767,890,894,1018,588,616,736] 23730536976) (S [40,12,44,10,42,6,72,14,192,160,96,258,130,66,194,162,98,546,548,575,830,831,894,954,549,804,805] 19450127136)) (B 31781564944 462 301994256 [198] (S [18,6,22,70,5,66,3,7,134,130,192,196,260,320,384,82,274,322,81,272,194,146,210,338,402,450,209,386,96,72,136,12,160,532,548,560,580,644,735,831,836,895,900,959,960,1111,1175,1477,720,771,835,863,899,927,991,848,912] 22321464336) (S [96,162,130,66,98,6,160,192,194,18,260,288,320,384,72,138,10,74,136,258,546,548,890,894,954,986,1254,1266,864,928,960,1018,1508,992,1022] 18663695136)))) (B 31781564944 370 286326800 [] (B 36344967696 250 286330896 [224,488,239] (S [72,138,12,130,66,10,74,6,136,14,160,289,164,161,5,288,548,575,830,1230,545,549,804,1445] 27670369056) (B 36344967696 381 4312862977 [117,321,347,83] (C [274,290,322,258,66,336,98,18,82,50] 370) (B 36344967696 510 4581298448 [140,246,484,450] (C [18,6,22,5,66,3,19,7,274,290,322,258,98,82,50,532,941,677,703,688,952,582,1111,863,848] 370) (S [575,799,830,831,549] 30438283296)))) (B 31781564944 378 286330896 [114,352,367,103] (B 36344967696 400 4563468288 [503,415,151,389] (S [548,1020] 36276888336) (B 36344967696 510 4581298448 [158,396,132,246,484,450] (S [66,18,82,274,322,81,3,19,72,10,74,138,9,130,11,579,763,771] 30871553106) (S [192,322,386,258,130,66,194,18,146,82] 36307350816))) (B 31781564944 383 286331153 [119,357,323,368] (S [192,322,386,258,130,66,194,18,146,82,577,581] 27670369056) (B 31781564944 498 303104016 [] (S [52,192,260,288,320,384,532,548,560,592,608,624,638,656,672,688,752,766,831,864,894,928] 36344840451) (B 31781564944 506 303108112 [242,480,495,231] (S [613,714,805,831] 36295754256) (B 31781564944 510 303108368 [246,484,450] (B 31781564944 144 16842752 [102,366,408,159,133,397] (C [192,160,388,260,132,196,448,164,100,580] 484) (B 31781564944 96 17825792 [388,150,414,360,122,111] (S [24,12,140,9,25,5,136,13,80,68,65,196,81,144,192,48,36,52,34,18,50,6,272,22,130,146,386,145,3,19,160,162,161,288,384,257,448,72,88,28,148,132,152,532,588,596,641,716,921,1181,1237,1334,1427,712,765,989] 9468672081) (C [192,160,96,260,288,448,320,384,580,644] 484))) (S [192,322,386,258,130,66,194,18,146,82,575,549] 31696900896)))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_32 : checkCert 9 4 512 511 [264,26,60,15] [(27486597648,[33554448,33554432,16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_32 = true := by decide +kernel
private def c_9_4_34 : Cert := (B 32050000400 34 1048592 [80,95,69,103] (S [24,20,12,17,9,25,5,21,13,160,144,48,264,136,40,272,152,56,641,699,763,830,856,890,894,1181,1464,703,804] 35804950641) (B 32050000400 202 285216784 [] (B 36344967696 462 4580184336 [260,374,286] (B 36344967696 336 4311810048 [38,351,65,91,325,103,125] (S [96,72,132,68,36,100,12,44,552,588,686,766,1022] 19451237136) (S [36,12,44,34,10,42,6,136,72,132,68,20,52,552,560,575,588,592,596,608,612,702,766,958,960,549,672] 35539546896)) (B 36344967696 490 4581232656 [288,314,303] (S [96,48,112,72,40,24,88,56,532,592,616,894,960,580] 36329177616) (B 36344967696 463 4580184337 [261,448,474,508,375,287,272,103,236] (S [72,66,10,74,266,9,258,3,264,11,1355,644,916] 36312404256) (B 36344967696 506 4581298192 [304,392,480,495,319,103,293,259,236] (C [192,322,386,258,130,66,194,18,146,82,140,72,168,200,136,12,616,672,1490,552] 236) (S [12,28,9,5,264,13,192,322,386,258,130,66,162,98,560,762,772,773,800,816,891,894,960,986,777,780] 31760859936))))) (B 32050000400 448 553648128 [474,508,463] (S [72,24,88,152,200,136,12,28,280,328,112,336,56,9,592,645,652,656,763,784,1244,1400,644,649] 35804103456) (B 32050000400 450 553648144 [510,396,484] (B 32050000400 160 269484032 [324,350,186,175] (B 36344967696 21 65793 [181,471,147] (B 36344967696 216 285282304 [294] (S [40,36,12,33,9,68,5,37,13,577,637,646,872] 32285872641) (S [40,36,12,33,9,68,5,37,13,192,144,392,264,136,72,24,152,88,577,637,678,744,784,856] 36312404481)) (B 36344967696 360 4312797184 [150] (B 36344967696 216 285282304 [294] (B 36344967696 413 4563472641 [17,311,377,341,177,501,467] (S [] 36295754241) (S [24,12,28,268,9,25,5,21,13,140,532,1309] 27253752321)) (S [40,36,12,44,34,10,42,6,264,14,48,52,18,50,22,24,28,76,9,25,5,21,13,141,72,88,68,84,92,156,204,81,148,132,69,136,77,29,192,144,392,152,532,784,1326,1334,720] 23746265601)) (S [144,132,258,130,18,146,6,22,24,12,76,9,25,5,21,96,48,112,72,40,88,56,532,577,592,678,784,856,1430] 32302645761))) (B 32050000400 232 286265344 [278] (S [138,12,44,34,10,42,6,136,14,72,266,258,66,74,264,9,130,3,11,280,24,88,56,552,560,592,750,784,1198,1358,688,703] 36042928386) (B 32050000400 20 65792 [490,470,40] (C [192,160,96,260,132,68,288,36,320,384] 484) (B 32050000400 21 65793 [471] (C [130,18,146,274,17,145,3,19,192,160,388,288,448,320,384,644,671,762,772,799,656,784,1427,580] 484) (B 32050000400 104 17829888 [406] (S [72,138,12,76,66,10,6,136,14,266,74,264,160,296,392,168,24,152,56,5,130,3,7,9,11,622,637,639,644,912,1230,1358,1464,577,582,688,703,643] 18659893506) (B 32050000400 416 537919488 [68,94,442,431,35,103] (S [24,56,33,168,49,9,41,25,36,20,52,34,18,50,6,38,22,96,112,72,104,88,552,560,1209,1334] 36295754241) (C [192,160,388,416,288,448,320,384,644,762,772] 484))))))) (B 32050000400 186 269553680 [160,175] (S [72,66,10,74,266,9,258,3,264,11,12,6,14,96,34,98,290,33,288,320,136,24,152,132,28,532,639,766,894,895,992,1018,1022,1355,1358,652,780,835] 17774956896) (B 32050000400 304 269549568 [319,293,259] (S [72,66,10,74,138,9,130,3,67,11,262,266,12,44,34,42,6,264,14,192,322,386,258,194,162,98,592,762,1018,1227,1326] 31516082226) (B 32050000400 462 553652496 [] (B 32050000400 431 537923857 [416,442] (S [72,168,136,12,160,44,545,548,552,560,608,644,652,906] 36011463696) (S [5,384,12,304,52,548,560,592,608,638,644,652,672,702,703,772,800,830,890,900,612,676,804,864,1445] 26935965456)) (B 32050000400 494 554701072 [] (S [72,194,130,66,34,98,42,322,258,289,161,384,136,386,162,176,304,192,240,368,52,180,112,548,560,592,608,638,672,676,736,740,800,804,864,868,900,928,992,1258,1386,1445,1450,580,612] 26935980816) (B 32050000400 506 554766352 [392,480,495,103] (S [138,72,194,130,66,34,98,10,42,266,322,258,176,304,416,52,306,418,290,162,18,146,50,178,6,400,54,192,386,82,548,549,560,672,702,730,800,1258,1386,656,676,784] 26114216496) (S [72,138,12,130,66,10,74,6,136,14,192,258,194,330,266,290,450,322,386,34,162,98,226,202,42,320,106,608,766,890,992] 18662650656))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_34 : checkCert 9 4 512 511 [114,26,60,15] [(27486597648,[16781312,33554448,33554432,16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_34 = true := by decide +kernel
private def c_9_4_35 : Cert := (B 27486597648 34 1048592 [] (B 27486597648 208 33619968 [242,223,197,231] (B 31781564944 499 303104017 [257,291,465,283,317] (S [96,72,40,36,136,12,160,44,224,196,320,384,48,176,272,148,532,579,580,644,804,1260,1508,1005,808,533] 35519947536) (B 31781564944 68 16777472 [163,129,155,102,94,189] (S [24,20,12,28,17,9,25,5,264,13,48,40,56,33,80,66,18,82,65,81,3,19,160,144,176,36,148,52,553,579,676,827,895,947,959,1309,1337,831,893,944,816,945] 13513295361) (S [72,68,12,130,66,10,74,6,136,14,96,36,33,97,5,69,320,192,160,224,132,196,384,24,9,25,264,48,112,84,532,577,638,769,784,830,1230,1381,1508,529,804,1309,831] 31714476816))) (B 27486597648 464 50397184 [498,479,453,487] (B 27486597648 296 17829888 [] (S [274,322,258,66,18,82,6,22,96,48,304,36,352,288,52,582,592,624,784,892,894] 14856634896) (S [72,66,10,74,266,9,258,3,264,11,130,18,146,274,386,19,6,22,96,48,36,160,52,288,532,592,605,624,638,646,656,688,784,816,1355,1427,1430,585,588] 36308345616)) (B 27486597648 110 17830160 [76] (B 32050000400 250 286330896 [216,224,239,163,129,205,155,189] (S [784] 23494607376) (S [192,208,136,72,200,24,152,88,160,289,36,33,161,5,288,384,12,140,9,25,130,66,194,146,532,592,656,702,736,751,1022,1496,641,676,1445,959,944,1020,960] 23645864736)) (B 27486597648 250 34672656 [216,224,239,205] (S [12,28,9,25,5,264,13,289,36,100,33,97,320,164,161,288,384,532,577,581,641,773,780,830,863,927,958,1309,1381,831,837,901] 32298243636) (B 27486597648 474 50401296 [448,482,508,463] (S [24,12,28,9,25,5,72,136,160,48,264,40,152,56,532,588,592,652,656,780,784,1117,1181,1464,580,703,707] 36326957856) (S [24,12,28,9,25,5,72,192,208,136,152,88,160,96,288,36,320,384,161,33,97,130,66,18,532,575,588,592,638,656,702,736,784,864,928,1117,1496,1508,612,676,1253] 36312266016)))))) (B 27486597648 448 50331648 [474,508,463] (B 27486597648 265 16781313 [198] (B 31781564944 486 303038736 [288,38,303,220,314] (S [96,66,34,98,162,33,97,3,160,35] 35486004576) (S [70,82,98,52,34,18,6,22,134,146,162,72,66,10,74,138,9,73,3,136,11,268,24,88,328,264,12,28,388,392,44,550,580,644,784,800,1142,1206,1227,1372,772,959,1452,592] 31545581856)) (B 27486597648 160 17825792 [348,186,175] (S [96,289,36,33,97,5,288,320,34,3,577,769,1381,895,547,835] 17774499936) (S [72,66,10,74,138,9,73,3,136,11,266,264,130,137,12,258,6,14,96,193,196,5,160,192,385,388,288,384,392,24,194,34,98,18,638,702,728,804,1227,1355,1419,1422,577,580,612,644,676,772,1253,1445,1452,592,959,944,588] 35820815136))) (B 27486597648 450 50331664 [510,484] (B 27486597648 129 16777217 [155,189] (S [98,52,34,18,50,6,162,144,22,258,66,82,548,560,592,608,634,1142,1206,1394,1011] 17266344801) (B 27486597648 272 16842752 [238,287,261] (S [266,12,44,34,10,42,6,264,14,136,258,130,138,552,1326,1422] 31747900161) (B 27486597648 96 17825792 [388,414,122,111] (B 32050000400 216 285282304 [294] (B 36344967696 21 65793 [117,471,83] (S [72,68,12,258,66,10,74,6,14,40,36,44,33,9,132,5,37,13,582,701,936,1358,688] 27991953921) (S [40,36,12,44,34,10,42,6,38,14,48,52,18,50,22,24,28,268,9,25,5,21,13,160,136,258,130,162,138,144,146,80,72,88,68,92,65,276,89,280,264,77,29,532,844,1198,1206,1309,1450,1458,588,596,848] 31547671041)) (B 32050000400 21 65793 [117,471,83] (S [72,68,12,258,66,10,74,6,264,14,40,36,44,33,9,132,5,37,13,192,144,80,136,272,24,152,88,614,701,744,920,1358,688] 36045017601) (S [24,12,28,140,9,25,5,21,13,40,36,44,34,10,42,6,264,14,48,52,18,50,272,22,160,136,258,130,138,144,146,80,72,88,68,92,65,148,132,152,29,532,614,716,920,1181,1326,1334,1450,1458,588,596,720] 35825861121))) (B 27486597648 224 34603008 [260,286,250,239] (B 31781564944 360 286265344 [150] (S [81,24,56,88,104,72,9,80,25,65,200,144,160,136,386,168,130,34,162,10,138,42,176,18,146,50,20,68,12,28,92,148,132,5,152,13,29,192,208,560,716,1145,1241,1450,1458,588,596,893] 23746265601) (S [24,56,88,104,72,9,80,25,66,18,82,65,194,81,3,144,19,160,176,130,34,162,146,50,20,96,112,552,560,1145,1235,1458,588,983] 32302645761)) (C [192,160,96,224,352,416,288,448,320,384] 484))))) (B 27486597648 122 17895440 [96,111] (B 32050000400 144 268500992 [255,240,159,133,229,195] (S [20,18,6,22,17,5,21,3,19,7,24,12,9,25,13,136,130,10,129,137,131,11,72,68,65,69,160,40,132,36,164,140,44,769,830,894,958,1111,1309,1419,680,772,893,1003,1357,833,989] 30694131216) (B 32050000400 208 285278208 [223,197] (S [160,36,33,161,5,133,384,40,12,44,34,10,6,136,48,272,148,532,641,644,702,769,830,894,1445,772,804,1012] 27991888656) (B 32050000400 507 554766353 [411,385,481,445] (S [80,66,18,82,65,322,81,3,19,160,144,48,258,130,34,162,146,50,40,36,10,42,6,136,192,208,72,272,24,152,88,579,611,1363,1458,585] 27991953936) (S [144,130,18,386,145,3,272,19,192,68,65,5,320,384,80,448,208,66,194,146,82,274,450,209,336,579,641,766,769,894,1427,644,772,1477,991] 9480602736)))) (B 27486597648 250 34672656 [224,239] (B 31781564944 80 16842752 [170,95,69] (S [34,10,42,74,9,66,3,72,11,68,12,76,6,70,14,160,164,161,5,133,37,144,48,176,136,168,24,152,56,548,552,641,1131,1230,545,644,1445] 28008727056) (S [12,44,34,10,42,6,136,14,72,138,130,66,74,96,289,100,97,5,320,80,322,112,98,18,192,208,194,82,548,552,800,1198,1230,545,577,1381] 32233640736)) (B 27486597648 127 17895697 [101,67,112] (B 32050000400 260 268435712 [372,327,286] (S [192,322,96,224,130,66,194,34,162,98,754] 31697945136) (B 32050000400 506 554766352 [394,480,495,428] (C [192,322,80,208,130,66,194,18,146,82,136,260,132,392,264,12,44,672,730,800,1490,552] 428) (S [192,96,224,352,65,193,448,161,97,672,847,1505] 10792277856))) (B 27486597648 260 16777472 [286] (S [146,162,194,130,66,34,98,18,82,50,274,290,322,258,192,338,402,354,418,450,386,226,210,178,114,635,1266] 31697945136) (B 27486597648 388 33554688 [414] (S [34,10,42,74,9,66,3,72,11,133,68,164,196,97,5,192,261,292,324,320,146,162,194,130,98,18,402,274,354,418,290,450,322,386,258,226,82,50,114,548,579,638,672,800,1131,612,1007,1253,1381,895,992] 36058526496) (B 27486597648 268 16781568 [] (S [66,34,98,162,194,97,192,18,50,146,130,3,292,324,388,260,132,68,196,52,180,116,548,560,579,608,638,672,702,736,766,800,815,864,894,928,958,990,1251,547,612,676,740,868,932,1007,1203,959,992] 18648032016) (B 27486597648 95 16847121 [69,80] (S [132,388,161,5,37,12,44,34,10,6,136,260,272,20,52,548,552,641,672,702,769,800,830,958,1445,804,932] 27989799696) (B 27486597648 506 51449872 [480,495] (S [192,322,386,258,130,66,194,18,146,82,136,161,9,384,672,680,730,800,808,904,1490,552,1449] 36327088656) (S [68,196,97,5,192,132,388,161,384,162,194,130,66,34,98,18,274,354,418,290,450,322,386,258,226,146,82,210,50,178,548,581,608,638,645,672,702,830,612,676,804,1253,1445,959] 36326957856))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_35 : checkCert 9 4 512 511 [26,60,15] [(27486597648,[17891344,16781312,33554448,33554432,16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_35 = true := by decide +kernel
private def c_9_4_33 : Cert := B 27486597648 114 17891344 [] c_9_4_34 c_9_4_35
private lemma h_9_4_33 : checkCert 9 4 512 511 [26,60,15] [(27486597648,[16781312,33554448,33554432,16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_33 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_34 h_9_4_35
private def c_9_4_31 : Cert := B 27486597648 264 16781312 [] c_9_4_32 c_9_4_33
private lemma h_9_4_31 : checkCert 9 4 512 511 [26,60,15] [(27486597648,[33554448,33554432,16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_31 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_32 h_9_4_33
private def c_9_4_29 : Cert := B 27486597648 194 33554448 [254,228] c_9_4_30 c_9_4_31
private lemma h_9_4_29 : checkCert 9 4 512 511 [26,60,15] [(27486597648,[33554432,16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_29 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_30 h_9_4_31
private def c_9_4_27 : Cert := B 27486597648 192 33554432 [218,252,207] c_9_4_28 c_9_4_29
private lemma h_9_4_27 : checkCert 9 4 512 511 [26,60,15] [(27486597648,[16777232]),(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_27 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_28 h_9_4_29
private def c_9_4_25 : Cert := B 27486597648 66 16777232 [126,100] c_9_4_26 c_9_4_27
private lemma h_9_4_25 : checkCert 9 4 512 511 [26,60,15] [(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_25 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_26 h_9_4_27
private def c_9_4_38 : Cert := (B 36344967696 264 4294971392 [414,458] (B 36344967696 432 4564516864 [447,33,183,297,387,491,227] (S [686,592] 23746265616) (S [37,6,22,38,5,21,3,24,12,28,76,10,26,14,130,146,274,386,145,131,384,272,148,532,548,560,656,688,752,788,1001,1079,1118,831,897,1427,816] 10810242576)) (B 36344967696 211 285278225 [17,121] (B 36344967696 456 4580184064 [473] (S [48,40,24,56,18,10,42,26,12,44,6,38,14,80,72,88,20,264,76,548,562,648,792,832,1002,546,1210,1326,831] 22686344976) (B 36344967696 500 4581294336 [] (S [24,20,12,28,18,10,6,22,14,548,644,752,772,880,895,912,976] 23211414576) (B 36344967696 504 4581298176 [400,415,398,265,459] (S [24,20,12,28,18,10,26,6,22,14,192,96,224,352,416,196,100,548,728,813,832,949,1015,1118,672] 17856684816) (S [24,20,12,28,18,10,26,6,22,14,40,44,33,9,41,5,37,13,548,896,1118,1325,1007] 15140733456)))) (B 36344967696 440 4564520960 [] (B 36344967696 260 4294967552 [454,364] (C [41,10,26,42,9,25,3,40,20,12,28,76,6,22,14,296,264,168,288,56,536,560,1083,1118,672,831,816] 440) (B 36344967696 276 4295033088 [470,380,320,335] (S [20,6,22,70,5,21,3,68,7,530,546,560,648,715] 23680401936) (B 36344967696 304 4296081408 [136,498,319,118,259,395,363] (C [24,265,12,28,9,25,5,21,13,48,82,98,52,100,50,6,38,22,529,1309,546] 118) (B 36344967696 500 4581294336 [] (B 36344967696 479 4580249873 [329,285,464,36,365,218,230,24,261,455,416,84,431,395,170] (S [80,66,18,82,274,17,81,3,67,96,34,98,290,33,97,192,136,72,200,132,68,196,12,76,671,832,1363,1379,1484,531,891,562,716,787] 30979473936) (C [70,74,12,28,76,10,26,6,22,14,296,264,304,40,168,56,560,800,976,1118,548,672,730,536] 440)) (S [70,74,12,28,76,10,26,6,22,14,1118] 10810254096))))) (B 36344967696 243 286326801 [49] (B 36344967696 288 4296015872 [438,482,303] (S [728,1017] 15140733456) (B 36344967696 376 4312862720 [272,466,287] (S [24,20,12,28,18,10,26,6,22,14,40,44,33,9,41,5,37,13,548,641,740,1017,1118,1325,1007] 15140733456) (B 36344967696 500 4581294336 [] (S [530,532,634,780,896,992,1017,1021] 18659832336) (B 36344967696 504 4581298176 [400,415,265,459] (S [70,74,12,28,76,10,26,6,22,14,82,98,52,100,50,38,40,138,44,42,162,56,168,268,296,392,264,288,546,789,893,1021,1118,1142,1198,1210,592,648] 26365875216) (S [40,138,12,44,10,42,6,38,14,22,17,5,21,3,19,7,530,532,546,634,1198,1303,895] 15120888336))))) (B 36344967696 504 4581298176 [400,415,265,459] (B 36344967696 36 1048832 [495,301,436,218,230,24,391,480] (S [96,66,34,98,290,33,97,3,67,832,906,1379] 26983212816) (S [74,12,28,76,10,26,6,22,14,137,9,25,5,21,13,266,268,529,536,728,800,1118,1181,1310,641,770] 9786908976)) (B 36344967696 260 4294967552 [454,364] (S [731,747,752,991] 19451237136) (B 36344967696 268 4294971648 [462] (S [265,40,289,56,280,296,264,9,41,25,96,161,193,112,208,224,81,192,622,637,656,688,1337] 35253608466) (B 36344967696 444 4564521216 [384,488,399] (S [40,138,12,44,10,42,6,38,14,289,56,296,264,9,41,25,96,161,112,97,224,81,192,545,546,560,688,917,979,1198,1337,1019] 34952668161) (B 36344967696 507 4581298193 [313,403] (S [96,161,193,208,81,192,12,268,10,26,6,22,529,532,536,622,641,656,688,731,747,760,761,770,771,784,1265] 31767737376) (S [96,161,193,112,208,224,81,192,622,637,656,688] 35253608466))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_38 : checkCert 9 4 512 511 [150,254,194,104,60,15] [(13742772480,[273,8449,4353]),(4581294080,[2,3])] c_9_4_38 = true := by decide +kernel
private def c_9_4_39 : Cert := (B 27468701952 34 65537 [] (B 32050000400 144 268500992 [178,248,159] (S [24,20,12,17,9,25,5,21,13,40,36,33,41,37,132,130,6,129,3,7,136,192,72,193,73,160,161,97,577,643,645,646,649,769,873,1309,1325,1415,1421,1481,831,943,957,771,875,897] 19450061586) (B 32050000400 176 269549568 [191,157,131,235,201] (S [144,386,148,130,18,146,6,134,22,274,208,66,194,82,571,644,1430] 35457028896) (B 32050000400 400 536936448 [434,504,415] (S [12,28,18,10,26,6,22,14,532,536,622,1310] 26594269296) (B 32050000400 255 286331153 [221,151,195,240] (S [72,321,88,328,81,9,73,66,82,322,3,67,274,208,130,194,18,577,592,831,832,1369,771] 31274173746) (B 32050000400 136 268439552 [170] (S [144,132,258,130,18,146,6,272,22,48,112,304,36,288,532,762,832,880,892,893,1430,592,788,789,1396] 31734448656) (B 32050000400 456 553652224 [490,386,446,412] (S [48,36,97,52,33,100,5,37,21,660,765,1017,561,661,1141] 14635450656) (B 32050000400 508 554766592 [404,448,482,463,438] (S [160,136,40,168,296,36,264,12,288,44,48,416,56,72,76,66,10,74,6,14,193,148,196,81,5,144,21,1452,1464,580,592,1358,641,1237] 35273392416) (S [144,274,258,130,18,146,6,272,532,704,764,765,896,1430,660,661] 36028367376)))))))) (B 27468701952 144 16781312 [248,159] (B 31763669248 510 286331153 [262,366,406,450] (S [40,12,44,34,10,42,6,38,14,72,76,74,70,33,9,41,5,37,13,96,80,48,112,98,18,82,548,578,650,832,1198,1230,1325,1394] 27989864961) (S [12,44,33,9,41,5,37,13,548,622,623,645,646,770,874] 35457028896)) (B 27468701952 192 17825792 [252,207,148] (B 31763669248 90 1052929 [] (S [10,26,9,25,3,11,529,530,536,575,635,890,1018,531,800,1307,987,897] 36328977426) (B 31763669248 24 4352 [228,216,36] (B 31763669248 474 286265601 [510,258,450,282,318,486,294,406,362] (B 36344967696 55 1114385 [247,19,211,123,99] (S [96,80,48,112,65,33,97,17,81,49,869,904] 30660707841) (B 36344967696 372 4312858880 [138,336,174,351,69,327,93] (S [531,993] 10608730881) (S [851,869] 30979473921))) (S [20,18,6,17,5,3,260,7,40,34,10,33,9,264,11,68,66,65,96,320,136,130,129,144,272,384,579,769,770,806,816,994,998,1303,1323,1351,1379,1419,1427,863,895,943,959,835] 10561544976)) (B 31763669248 474 286265601 [282] (S [132,130,6,134,129,5,133,3,7,530,548,643,776,1415,1007,800] 23227220496) (S [24,20,12,28,10,26,6,22,14,530,575,799,1310] 36307350021)))) (B 27468701952 208 17829888 [223] (B 31763669248 362 269549825 [258,466,318] (S [637,1020] 31274907141) (B 31763669248 366 269549841 [262,470] (S [72,12,76,10,74,6,70,14,144,273,276,388,145,5,272,21,80,321,33,81,320,532,578,580,637,769,1230,1429,529,577] 31279043361) (B 31763669248 510 286331153 [302,406,450] (S [96,80,321,33,97,352,81,320,577,769] 31279043361) (B 31763669248 383 269553938 [279,323,368] (S [606,637,638,641,769,829,578] 34734371616) (S [96,80,322,34,98,352,82,320,638,770,578] 31279108896))))) (B 27468701952 400 33558528 [504,415] (B 27468701952 260 16777232 [155,364] (S [96,162,194,176,34,98,224,82,192,322,416,642,950] 36055761696) (B 27468701952 452 34603024 [] (B 27468701952 234 17891585 [130,285,190] (S [72,196,88,152,200,136,12,76,28,96,112,176,208,100,224,160,52,592] 35810067216) (B 27468701952 288 16842752 [216,303] (S [6,5,3,132,7,22,21,260,12,257,9,264,13,258,10,14,48,40,56,34,42,26,33,41,25,168,11,43,27,96,36,100,160,52,532,536,577,578,580,641,642,663,734,773,774,893,894,1223,1303,1421,1422,529,530,648,789,790,880,999,547,592,649,650] 35002991376) (S [192,160,96,352,416,194,34,162,98,638,641,770] 26178175776))) (B 27468701952 234 17891585 [130,285,190] (S [40,12,44,33,9,41,5,37,13,767,894,790,649] 34733511456) (B 27468701952 122 1118465 [18,397] (B 32050000400 288 269484032 [306,216,303] (C [132,12,257,9,260,5,264,13,641,648] 397) (S [192,160,96,224,130,66,194,34,162,98,641] 27939783456)) (S [6,5,3,132,7,260,192,322,96,416,194,34,162,98,529,530,532,622,641,642,769,770,1175,1415,536] 36344771616))))) (B 27468701952 464 34607104 [479] (B 27468701952 130 16777217 [349,234,190] (S [274,322,258,66,18,82,6,272,22,40,12,44,33,9,41,5,37,13,592,888,1366,649] 34733511456) (B 27468701952 366 17891601 [262,217] (S [96,162,194,112,34,98,224,82,192,322,130,578,637,577] 35725460256) (B 27468701952 191 16847122 [131,176,348,235] (S [35,41,10,26,42,9,25,3,19,11,40,137,12,44,33,5,37,13,638,1083,1197,578,644] 35457028896) (S [764,765] 36055491696)))) (B 27468701952 234 17891585 [130,190] (B 36344967696 114 17891344 [] (S [592,637,639,735,927,962,991,1022] 35470205271) (B 36344967696 498 4581294096 [368,383,279,323] (S [] 26612958576) (S [962] 36312273696))) (B 27468701952 238 17891601 [134] (B 36344967696 466 4580245520 [] (B 36344967696 288 4296015872 [422,303] (S [536,592,607,670] 32284742496) (B 36344967696 416 4564451328 [431,297] (C [192,144,386,208,130,400,194,448,146,82] 466) (B 36344967696 432 4564516864 [447,313,387,491] (C [192,144,386,208,130,400,194,146,82,960] 466) (S [769] 19198468896)))) (B 36344967696 498 4581294096 [] (S [144,132,148,388,145,5,133,21,193,33,81,192,208,400,532,592,637,641,688,770,1429,752,767,529] 35557233441) (B 36344967696 383 4312862993 [279,323,368,502] (S [133,161,33,164,132,5,37,21,192,322,72,200,130,194,10,138,74,548,578,614,637,641] 34732463136) (S [96,290,322,112,34,98,352,82,320,578] 31279108896)))) (B 27468701952 466 34607105 [] (B 32050000400 255 286331153 [151,195,240] (S [12,9,25,5,21,13,529,530,532,637,769,773,927,960,975,987,1011] 30439408416) (B 32050000400 497 554762241 [] (S [6,5,3,7,161,34,162,33,192,12,9,25,21,13,532,641,642,645,646,672,688,703,752,769,773,816,831,892,643,771,1415,1007,992,529] 35470202481) (S [] 9417688176))) (B 27468701952 498 34672641 [] (S [6,5,3,7,161,34,162,33,192,12,10,26,22,14,532,641,642,645,646,672,688,703,770,774,816,831,892,643,752,771,1415,1007,992,530] 35470268016) (B 27468701952 255 17895698 [151,195,240] (S [96,290,322,112,34,98,352,82,320,638,641,701,578] 31279108896) (B 27468701952 510 34672913 [406,450] (S [96,161,193,112,33,97,224,81,192,637,577] 35557233441) (S [96,162,194,112,34,98,224,82,192,638,578] 35557298976)))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_39 : checkCert 9 4 512 511 [104,60,15] [(27468701952,[17825793]),(13742772480,[273,8449,4353]),(4581294080,[2,3])] c_9_4_39 = true := by decide +kernel
private def c_9_4_37 : Cert := B 27468701952 194 17825793 [254,150] c_9_4_38 c_9_4_39
private lemma h_9_4_37 : checkCert 9 4 512 511 [104,60,15] [(13742772480,[273,8449,4353]),(4581294080,[2,3])] c_9_4_37 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_38 h_9_4_39
private def c_9_4_42 : Cert := (B 31781564944 125 17895681 [65,99] (S [12,28,17,9,25,5,21,13,160,292,40,168,296,36,164,288,44,532,536,1020,1309,1452,831,771,1003] 36342616596) (B 31781564944 272 268500992 [306,504,287] (S [24,20,12,28,17,9,25,5,21,13,80,145,88,152,81,144,160,292,40,168,296,36,164,288,44,749,750,765,766,767,771,774,960,1021,1117,1241,639,705,763,961,531] 17775818256) (B 31781564944 282 268505104 [] (B 31781564944 352 286261248 [367,333] (S [66,9,130,3,139,88,18,82,10,145,202,146,25,200,11,160,48,40,168,152,536,577,579,584,641,648,656,704,765,766,767,776,896,1002,1018,650,705] 10070750736) (B 31781564944 383 286331153 [101,349,323,368] (S [160,296,48,304,40,168,416,152,577,631,776,896] 27741340176) (S [96,296,48,40,104,352,88,584,776,832] 31767872016))) (B 31781564944 174 17830160 [140] (B 36344967696 242 286326800 [208,223,83] (S [12,28,9,25,5,21,13,96,80,48,112,33,97,81,160,144,176,136,40,168,152,529,532,536,561,577,896,956,1018,1309,1393,1021,789] 27707916816) (S [66,18,81,88,82,10,145,26,202,9,146,130,3,200,136,75,40,36,12,44,33,41,5,37,13,536,577,584,641,704,719,720,765,766,767,579,592,706] 35738646036)) (B 31781564944 206 33558800 [] (B 31781564944 386 285212688 [446,412] (C [134,138,12,130,66,10,6,14,644,648] 206) (S [200,9,96,161,33,97,5,160,12,28,18,10,26,6,22,14,532,536,577,584,641,648,704,765,832,896,705,1481,1003,771,831,816] 35453556576)) (B 31781564944 492 303042816 [260,294] (S [96,68,36,100,164,33,97,5,160,37,765,924] 35453556576) (B 31781564944 494 303042832 [460,262] (S [12,9,25,5,21,13,48,40,33,41,96,161,97,81,145,66,130,3,160,296,168,152,529,532,536,577,641,648,704,765,831,832,847,896,911,1117,1181,1209,1265,585,639,649,703,705,959,1241,579,643,688,991,976] 14051402016) (B 31781564944 510 303108368 [476,278,450] (S [66,10,9,130,3,11,160,292,48,36,164,148,52,532,577,584,638,641,648,762,772,816,848,863,1003] 10008093441) (S [12,9,25,5,13,200,66,130,160,40,168,296,36,164,288,532,536,577,584,588,641,648,704,765,766,767,832,896,1117,639,705,1481,1003,771,831] 19413562896)))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_42 : checkCert 9 4 512 511 [34,232,60,15] [(13742772480,[4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_42 = true := by decide +kernel
private def c_9_4_43 : Cert := (B 27200266496 72 1048832 [160,175] (B 31763669248 386 285212673 [458,446,286] (S [131,6,22,134,5,21,3,132,7,36,34,38,33,37,605,645,662,698,772,916,944,1175,1319,879] 23730536976) (B 31763669248 250 17895681 [90,178,18] (S [40,36,12,33,9,41,5,37,13,68,66,6,129,65,130,3,7,567,639,767,769,1325,579,831,771,816,931] 19383326466) (B 31763669248 510 286331153 [350,438,278,450] (B 36344967696 221 285282561 [149] (B 36344967696 408 4563472384 [102] (S [12,28,10,26,6,22,14,48,36,33,37,21,24,9,5,13,529,530,532,646,718,769,772,816,1182,1333] 31767872001) (S [36,52,34,68,6,38,22,24,12,28,10,26,14,530,532,582,622,912,1142,1182] 27253752321)) (S [6,22,5,21,3,132,7,24,12,28,10,14,144,148,129,145,529,530,532,645,1175,1182,1429] 23730536961)) (S [6,22,5,21,3,36,7,132,192,144,80,130,66,146,82,529,530,532,693,694,766,770,946,1079,1175,639,706,735] 34750223136)))) (B 27200266496 384 17825792 [444,399] (B 31763669248 110 1114385 [494,262,137] (S [280,296,264,72,104,88,56,552,560,864,895] 35523864336) (B 31763669248 510 286331153 [66,126,278,450] (S [162,56,34,18,136,10,42,26,290,264,44,6,14,41,3,11,12,33,9,5,13,552,560,649,1005,1210,1338,773,650,1198] 19430593281) (S [34,10,42,33,9,41,3,72,11,273,289,52,292,260,5,37,21,290,56,264,26,162,136,530,552,560,575,766,1005,1131,773,1003,771,831] 27669121056))) (B 27200266496 50 69633 [] (B 31781564944 24 69632 [36] (B 31781564944 110 17830160 [74] (S [80,66,18,82,146,17,81,3,67,19,96,48,112,176,33,97,49,734,758,763,765,767,950,1235,900] 35184342276) (B 31781564944 126 17895696 [90,102,76,66] (S [144,130,18,146,274,17,145,3,272,19,160,48,176,304,33,49,954,962,1005,1020,1427,1457,773,839,863,960,1021,789] 23413014816) (S [136,72,200,264,10,132,68,12,204,202,6,14,142,78,578,586,588,642,650,652,704,758,766,890,954,1020,1482,706,708,840,904] 36342732036))) (B 31781564944 192 33554432 [242,40,252,207,212,20] (B 31781564944 344 285282304 [] (B 36344967696 356 4312793344 [] (B 36344967696 503 4581294353 [147,483,291,261,311,453,493,301,187,137,157,70,433,110] (C [160,144,48,176,129,33,161,17,145,49] 433) (S [24,18,10,26,17,9,25,3,19,11,588,639,643,773,863,879,893,895,950] 23396221236)) (B 36344967696 372 4312858880 [352,367,327] (S [24,18,10,26,17,9,25,3,19,11,571,575,1179,1019,777,797,989,645,586] 35819766546) (B 36344967696 510 4581298448 [166,490,298,258,470,268,318,460,278,450] (S [650,821,867,581] 14904742401) (S [24,18,10,26,17,9,25,3,19,11,822,886,894] 31447335216)))) (B 31781564944 376 286330880 [336,351,331] (B 36344967696 509 4581298433 [173,133,489,297,257,469,317,277,449,499,74,94,307,183,163] (S [629] 22674629136) (S [36,6,38,33,5,37,3,35,7,132,130,129,260,136,12,9,13,160,34,161,288,645,652,769,821,1191,1415,1421,1443,943,959,928] 14637355521)) (B 31781564944 119 17891601 [99,69,138,109,158] (S [132,130,6,134,129,5,133,3,131,7,160,34,162,33,161,35,821,890,912,939,959,981,1415,1443,943,928] 14637355521) (B 31781564944 382 286331152 [362,342,332,322] (S [954,995] 14904742416) (S [136,132,12,129,9,260,5,264,13,36,34,6,38,33,37,3,35,7,567,575,639,652,954,1421] 35287015686))))) (B 31781564944 126 17895696 [76,66] (S [24,12,28,140,9,25,5,21,532,656,1020,1181,735,960] 34718642976) (B 31781564944 490 303042576 [258,318,268] (S [12,44,33,9,41,5,37,66,18,82,146,81,3,19,24,28,140,25,21,34,10,42,6,38,192,264,136,72,200,152,88,548,552,592,608,656,706,972,1022,1133,1235,532,991,1181,927] 19199644176) (B 31781564944 510 303108368 [460,278,450] (S [24,12,28,10,26,6,22,14,44,42,38,34,276,292,48,176,304,164,148,52,33,9,41,3,35,532,548,552,588,608,750,1118,1134,1198,1460,848,863] 19450127106) (S [192,224,34,162,98,578,608,642,672,764,766,1020,706] 36344771616)))))) (B 27200266496 24 4352 [36] (B 27200266496 74 1048833 [110] (B 36344967696 490 4581232656 [416,258,294,282,318,440,431,137,173,395] (S [96,66,34,98,162,33,97,3,67,80,48,129,176,17,81,639,704,821,996,1251,1265,763,1011,531,595] 32269222416) (S [96,66,34,98,162,33,97,3,67,80,48,17,81,639,693,704,751,762,932,1003,1006,1018,1251,624,677,688,763,771,774,807,944] 34680866166)) (B 27200266496 126 1118481 [90,102,66] (S [723,765,767,851,979,1022] 34697793651) (B 27200266496 178 1118209 [] (S [72,10,74,9,73,3,264,11,136,138,137,160,34,162,33,161,288,384,96,224,289,98,226,290,97,225,163,18,6,17,5,132,7,577,578,641,642,703,704,763,1020,1355,1419,1443,643,879,943,960,928,1507] 28004794626) (B 27200266496 510 18944273 [474,486,278,450] (B 31781564944 119 17891601 [83] (B 36344967696 445 4564521217 [409,421,385] (S [68,133,6,129,5,3,67,7,577,581,694,1223,735,720] 15140733441) (S [72,68,12,10,74,6,14,578,582,694,764,770,1358,688] 27975303681)) (B 31781564944 381 286331137 [345,357,321] (S [68,6,65,5,69,3,67,80,18,17,81,96,34,33,97,578,630,641,704,1223,1235,1251,735,763,531,720] 15156462081) (S [96,34,98,33,3,160,72,10,74,9,264,11,136,132,12,138,6,14,577,578,630,642,694,704,764,770,1251,1355,1422,624,763,879,531,864] 32269222401))) (S [68,6,5,3,132,96,34,33,160,144,80,272,18,146,82,72,10,9,136,48,577,578,641,642,704,766,1223,1251,735,720,1490] 34969056816))))) (B 27200266496 192 2097152 [40,252,207,212,20] (B 27200266496 140 1048848 [67,112,127,87,107] (B 31763669248 510 286331153 [398,370,490,298,258,470,318,278,450] (S [614] 23744176641) (S [24,18,10,26,17,9,25,3,19,11,48,34,50,33,49,35,132,130,6,134,129,5,133,131,7,136,138,137,1307,1331,1415,1419,927,943,959,987,912] 23744176656)) (B 27200266496 114 1118209 [] (B 36344967696 400 4563468288 [440,415,395] (B 36344967696 510 4581298448 [70,110,396,490,298,258,470,318,278,450,137,157,19,59,211,251] (B 36344967696 344 4311814144 [166] (S [666,773,821] 14904742401) (B 36344967696 381 4312862977 [361,341,321] (S [] 14904742401) (S [694] 32269160961))) (S [68,66,6,65,5,3,7,579,582,619,649,763,770,777,1351,879] 10609836816)) (B 36344967696 408 4563472384 [] (S [80,66,18,82,65,17,81,3,272,320,136,132,12,140,130,10,260,6,264,14,160,144,48,34,146,50,688,958,1022,1363,891,777,797,989,581] 27187573536) (B 36344967696 110 17830160 [70,137,251,157,211,59,19] (S [816,822,823] 15154434576) (B 36344967696 510 4581298448 [396,490,298,258,470,318,278,450] (S [582,867,887,989] 27233845761) (S [36,34,6,38,33,5,37,3,68,7,826] 36309455136))))) (B 27200266496 352 17891328 [372,367,327] (S [643,663,841] 31428346371) (B 27200266496 382 17895697 [362,342,322] (S [36,34,6,38,33,5,37,3,260,7,815] 19116085776) (B 27200266496 498 18944001 [306] (S [144,130,18,146,129,17,145,272,384,160,34,162,33,161,3,288,579,848,912,1427,1443,951,955,645,649,586] 32300556816) (B 27200266496 383 17895698 [363,343,323,368] (S [136,130,10,129,9,3,264,11,160,34,162,33,161,288,384,144,18,146,17,145,272,48,50,178,49,177,304,416,581,582,585,649,650,688,822,1419,1443,927,912] 14534608656) (B 27200266496 510 18944273 [490,298,258,470,318,278,450] (S [96,80,48,257,65,33,97,17,81,49,586,819,821] 13543769601) (S [96,80,48,66,34,98,18,82,50,579,624,826] 32318243616)))))))) (B 27200266496 126 1118481 [66] (B 36344967696 383 4312862993 [317,257,323,368,489] (S [24,12,28,17,9,25,5,21,274,52,34,18,50,6,38,22,136,152,280,148,272,80,88,192,72,200,216,344,68,84,264,336,156,92,532,560,588,627,656,780,1181,1334,1436,585] 23746265616) (S [12,44,33,9,41,5,37,136,168,296,161,24,56,34,50,10,96,72,548,552,560,624,672,784,800,1020,1325,1449,879,1003,771] 31815057696)) (B 27200266496 250 2167041 [18] (B 31781564944 288 269484032 [306,303] (S [40,36,12,44,33,9,41,5,37,13,34,10,42,6,38,14,706,774,1020,1133] 36344771136) (B 31781564944 510 303108368 [492,260,278,450] (S [34,10,42,33,9,41,3,72,11,36,12,44,5,13,48,24,56,17,25,136,20,28,280,80,264,104,88,552,1131,1133,1145,1195,879,943] 32302645761) (S [12,33,9,41,5,37,13,44,72,66,10,130,3,136,11,80,24,88,152,20,144,28,276,48,164,148,52,548,552,577,641,720,772,1133,1197,1325,639,703,831,688,816] 35740136976))) (B 27200266496 490 18940161 [258,318] (S [12,33,9,41,5,37,13,97,100,49,21,38,3,276,292,260,84,52,280,296,264,104,24,88,56,548,552,560,577,790,816,835,895,1022,1133,1141,532,879] 30979473936) (B 27200266496 127 1118482 [67,112] (S [280,296,48,176,136,168,24,152,56,41,10,26,42,9,25,34,169,50,58,33,170,49,57,3,43,27,192,322,96,224,352,66,194,162,98,552,1020,1464] 36093113346) (B 27200266496 510 18944273 [278,450] (S [37,6,22,38,5,21,3,81,24,56,33,104,49,9,41,25,532,548,560] 36342878241) (S [82,24,34,104,50,10,42,192,224,162,98,560,578,608,642,672,764,766,1020,706] 36344771616)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_43 : checkCert 9 4 512 511 [232,60,15] [(27200266496,[65537]),(13742772480,[4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_43 = true := by decide +kernel
private def c_9_4_41 : Cert := B 27200266496 34 65537 [] c_9_4_42 c_9_4_43
private lemma h_9_4_41 : checkCert 9 4 512 511 [232,60,15] [(13742772480,[4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_41 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_42 h_9_4_43
private def c_9_4_45 : Cert := (B 22887403776 272 1048832 [383,368,287,323] (B 27182371072 176 1052928 [499,191,131,227,403] (S [80,68,20,84,66,18,6,144,22,72,24,88,12,146,28,92,82,10,26,152,14,30,586,644,648] 35758829856) (B 27182371072 502 17895697 [134,230,406] (S [24,18,10,26,17,9,25,3,40,11,72,68,12,257,65,260,5,264,13,48,56,34,42,58,33,138,41,57,152,168,43,27,648,1083,1357,562] 36011590416) (B 27182371072 508 17895712 [140,236,412,448,463] (S [581,641,778,906] 19151413536) (S [24,18,10,26,17,9,25,3,40,11,614,774,1083] 14836835856)))) (B 22887403776 200 1114128 [] (S [48,36,52,34,292,6,38,22,532,671,772,1016,1334] 35775476496) (B 22887403776 392 2097168 [488] (S [138,12,28,140,10,6,22,14,160,144,48,36,164,416,148,52,536,630,644,671,772,1182] 35474716176) (B 22887403776 456 2162704 [] (S [10,9,3,11,192,144,80,68,196,148,84,72,12,65,5,13,66,532,579,581,585,586,641,642,644,648,769,770,772,776,1419,1003] 21746844276) (B 22887403776 384 2097152 [495,480,444,399] (B 22887403776 474 2162961 [90] (S [12,28,9,25,5,21,13,80,72,88,68,84,145,92,65,81,148,89,152,136,77,29,144,529,532,536,582,614,630,1117] 21884249136) (S [12,28,9,25,5,21,13,10,26,6,22,14,40,36,44,33,41,37,80,72,88,68,84,145,92,65,81,148,132,152,136,77,29,144,529,530,532,536,586,618,634,1117,1118,1197] 21884253216)) (B 22887403776 254 1118497 [158,194] (S [37,6,22,38,5,21,3,36,7,192,144,80,208,72,200,448,152,88,532,630,648,799] 32269160976) (B 22887403776 510 2167073 [414,450] (S [40,36,12,44,34,10,42,6,38,14,72,68,66,33,9,41,5,37,13,582,586,641,764,770,1198,1326,1358,688] 36045017601) (S [144,152,280,12,272,28,37,6,22,38,5,21,3,36,7,80,72,88,532,536,648,671,776,1436] 36295692816))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_45 : checkCert 9 4 512 511 [111,96,60,15] [(13742772480,[8464,4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_45 = true := by decide +kernel
private def c_9_4_47 : Cert := (B 22887473408 224 1118208 [239,167] (B 31763669248 260 268435472 [484,332] (S [24,41,10,26,42,9,25,3,40,152,168,136,560,621,642,760,762,959] 36011528976) (B 31763669248 444 285282576 [384,456,399] (C [6,38,5,37,3,132,7,545,546,548] 167) (S [24,12,28,10,26,6,22,14,136,40,168,296,164,288,44,532,548,621,642,643,1004,780,1310] 17856427536))) (B 22887473408 416 2101248 [488,431] (B 27468701952 294 16842769 [137,366] (S [82,52,84,100,68,6,38,22,40,265,10,42,9,41,3,264,11,12,44,5,13,80,66,272,146,148,164,138,140,14,532,560,778,780,836,1142,1323,1325,1366,642,644,991,1206] 36045017616) (B 27468701952 330 17826049 [258,173,318] (S [18,6,22,38,5,21,3,52,34,532,548,560,644,767] 27975242256) (S [40,10,9,3,136,11,264,144,148,146,6,273,22,145,5,274,21,276,388,7,135,23,532,606,641,642,649,650,769,770,777,778,901,902,1195,1323,644,772,1431,991] 27991953936))) (B 22887473408 480 2166784 [495,423] (B 27468701952 254 17895697 [182,194,301] (S [6,38,70,5,37,3,68,7,160,136,40,168,130,162,10,138,42,22,21,71,52,54,53,84,100,39,23,530,532,546,548,598,614,748,771,831,1127,1450,581,816] 32268239376) (S [37,6,22,38,5,21,3,96,80,68,100,84,52,192,144,208,336,272,148,532,548,560,1079,639,624] 36312339216)) (B 22887473408 384 2097152 [456,444,399] (B 22887473408 486 2166801 [102] (S [6,22,70,5,21,3,68,7,66,65,130,132,80,84,82,86,198,81,146,148,71,23,530,532,606,607,708,1111] 22419038736) (S [82,52,84,100,68,6,38,22,145,148,132,5,37,21,274,276,292,260,24,28,13,80,208,529,532,560,637,638,1142,1205,1334,894] 6548825136)) (B 22887473408 254 1122577 [182,194] (S [548] 23730525216) (B 22887473408 255 1122578 [183,195,240] (B 27182440704 500 17899536 [260,455,332] (S [40,24,56,152,168,136,10,42,26,160,144,176,560,1210,581,898] 28008727056) (B 27182440704 508 17899792 [268,436,448,463,391] (S [81,97,52,84,100,68,5,37,21,40,24,56,152,168,136,10,42,26,560,637,1141,1210,581] 23155208496) (S [96,80,112,68,100,352,84,52,192,160,224,288,164,548,560] 32302580496))) (B 22887473408 510 2171153 [438,450] (S [37,6,22,38,5,21,3,96,80,68,100,84,52,532,548,560,1079,639,624] 36329112321) (B 22887473408 500 2170896 [] (B 22887473408 268 1048848 [] (S [24,12,28,140,10,26,6,22,14,532] 23227220496) (B 22887473408 222 1118481 [150] (C [37,6,22,38,5,21,3,192,160,96,224,144,80,208,68,164,100,228,148,84,212,52,180,116,532,548,560,703,708,752,880,1079,639,688,624] 500) (S [37,6,22,38,5,21,3,7,144,274,148,276,146,272,24,28,140,26,532,548,1079,639,624,900,1430] 23730536976))) (B 22887473408 508 2171152 [436,448,463,391] (B 22887473408 130 1048577 [261,333,202,190] (C [160,144,388,260,132,400,164,416,148,52] 436) (B 22887473408 482 2166785 [34,106] (C [24,12,28,9,25,5,21,13,130,6,257,129,258,3,7,532,752,780,880,1309,652,831,1181,703,771,643] 391) (B 22887473408 442 2105601 [] (S [24,12,28,9,25,5,21,13,10,26,6,22,14,529,530,532] 23221191456) (S [24,12,28,9,25,5,21,13,160,136,40,168,130,392,162,10,288,42,529,532] 26178171936)))) (S [37,6,22,38,5,21,3,96,80,68,100,84,52,192,160,224,352,288,164,532,548,560,1079,639,624] 36329112336))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_47 : checkCert 9 4 512 511 [72,60,15] [(13742772480,[4352,8464,4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_47 = true := by decide +kernel
private def c_9_4_49 : Cert := (B 22618968320 137 65553 [102] (B 36344967696 388 4563403008 [] (B 36344967696 248 286330880 [24,412,126,36,90,66,173,203,478,454] (S [192,144,80,208,129,65,193,17,145,81,1489,1013,789] 14353318416) (S [262,274,290,52,276,292,260,6,38,22,160,144,392,176,136,400,168,152,56,536,1334] 27186659856)) (B 36344967696 242 286326800 [18,155] (S [160,136,168,132,392,164,12,140,144,176,24,152,552,822,896,1452] 28008727056) (B 36344967696 244 286327040 [20,157,40,199] (B 36344967696 440 4564520960 [400,502,415,258,395,482,278,318,298] (S [80,72,24,88,66,18,82,10,144,26,579,986] 10825982736) (S [192,144,80,208,129,193,17,145,81,822,912,953,959,1489,1017] 14903697936)) (B 36344967696 248 286330880 [24,126,36,90,66,173,203] (S [80,68,20,84,65,17,81,5,144,21,854,896,962,966,1002,1022] 34680891141) (S [6,22,70,5,21,3,68,7,12,28,10,14,80,72,198,88,84,146,92,156,82,148,26,132,86,78,30,196,144,530,532] 35822912016))))) (B 22618968320 215 131346 [] (S [72,137,10,74,138,9,73,3,136,11,12,28,26,6,22,14,88,152,80,144,160,176,132,164,148,52,560,707,709,1227,530,532,548,536,1310] 35740148496) (B 22618968320 510 1184033 [286,450] (S [68,133,6,70,134,5,69,3,132,7,72,137,10,74,138,9,73,136,11,84,148,196,21,1223,1227,548,552,998,1002,532,536] 35253608961) (S [68,133,6,70,134,5,69,3,132,7,72,137,10,74,138,9,73,136,11,84,148,196,22,160,144,176,168,152,56,560,1223,1227,548,552,532,536] 35253608976))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_49 : checkCert 9 4 512 511 [239,224,60,15] [(13742772480,[4112,4352,8464,4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_49 = true := by decide +kernel
private def c_9_4_50 : Cert := (B 13742772480 258 4097 [318] (B 22619038224 278 1052944 [40,20,298] (B 31781564944 368 286326784 [383,85,363,343,105,65,125,323] (B 36344967696 508 4581298432 [140,488,468,448,463,205,398] (S [547] 36295692576) (S [192,160,96,224,132,68,288,36,164,100,144,80,208,136,72,272,24,152,88,741] 14082920976)) (B 31781564944 200 33558528 [220,478,458] (S [816] 31545582096) (B 31781564944 504 303108096 [464,479,459,201,221] (S [24,18,10,26,17,9,25,3,136,11,72,200,132,68,264,12,320,384,160,96,224,288,36,633,704,1179,1484,531] 30711038736) (S [72,68,12,9,132,5,136,13,280,144,80,208,200,152,88,895,959,577,641,1229,975,960] 30975480336)))) (B 22619038224 504 1188096 [] (S [80,72,88,68,84,12,272,28,96,260,336,52,132,208,100,532,536,560,880] 31510004496) (B 22619038224 383 1122833 [65,125,323,368] (S [80,72,88,68,84,12,144,28,96,112,56,33,17,264,9,41,25,192,136,272,152,160,532,536,552,560,1244,1272,1337] 23408959776) (B 22619038224 510 1188368 [192,252,450,207] (S [146,52,34,18,132,6,38,22,12,28,9,25,5,21,13,80,72,88,68,84,273,92,65,81,276,260,280,264,77,29,529,532,536,560,1206,1309] 23494607361) (S [72,68,12,9,132,5,136,13,80,88,84,272,28,96,264,336,56,208,104,532,536,560,577,641,1229,975,960] 31511052816))))) (B 13742772480 298 4369 [] (B 31781564944 24 69632 [36] (B 31781564944 383 286331153 [347,359,85,323,368] (S [132,68,257,129,65,260,5,69,144,80,208,130,66,272,18,82,96,48,160,224,136,72,288,40,104,575,704,832,1477,1490,989] 15155478816) (S [144,80,208,130,66,272,18,40,34,10,42,33,9,3,72,11,96,48,258,82,68,20,6,132,274,148,84,276,146,210,336,400,22,704,832,894,896,1490] 30677538096)) (B 31781564944 112 17891328 [127,67] (S [12,44,10,42,6,38,14,96,72,104,68,100,162,108,66,98,74,106,70,136,78,46,48,56,168,26,160,144,176,24,152,546,548,552] 35554398816) (B 31781564944 384 285212672 [444,399] (S [24,12,28,10,26,6,22,14,44,42,38,80,72,88,68,84,146,92,66,82,148,132,152,136,78,30,144,530,532,546,548,552,607,638,1118,1134,1006] 23730471696) (B 31781564944 252 34672896 [192,490,207] (S [24,12,28,10,26,6,22,14,80,72,88,68,84,274,92,66,82,276,260,280,264,78,30,272,530,532,976,1310] 23494607376) (B 31781564944 508 303108352 [448,463] (S [80,72,24,88,68,84,12,145,28,92,65,81,9,148,25,132,5,152,21,136,13,77,29,144,130,392,146,10,272,26,548,552,831,1000,532,816,716] 21881910816) (S [96,66,98,65,97,3,288,320,80,112,104,24,312,160,224,144,208,176,264,136,72,168,232,152,88,56,120,28,546,552,560,830,831,894,532,816,834] 10539653136)))))) (B 13742772480 266 4113 [] (B 27200336400 36 65792 [302,24] (S [290,160,96,224,130,66,288,34,98,832,847,858,859,890,986,1506,581,624] 32234497056) (B 27200336400 480 18939904 [495,229] (S [160,136,168,129,392,161,9,288,41,132,164,12,44,20,37,6,22,38,5,21,3,36,85,101,54,86,102,53,84,100,68,7,39,23,52,96,80,264,72,104,536,552,560,581,832,1449,1452,579,582,639] 32269222416) (B 27200336400 192 2097152 [458,252,207] (S [36,20,52,84,100,68,5,37,21,12,28,6,22,14,80,72,88,272,96,264,336,56,530,536,560,830,1141] 31547671056) (B 27200336400 240 2228224 [506,255,195] (S [74,98,56,88,104,72,10,42,26,138,162,152,168,136,192,160,96,224,288,552,1146,1210,832] 32302645776) (B 27200336400 508 19009792 [448,463,197] (S [36,20,52,148,164,132,5,37,21,69,12,28,9,25,13,96,80,138,72,210,104,226,88,56,120,66,216,98,232,82,200,136,10,74,42,106,26,90,58,194,560,1205,959,944,588] 34751079456) (S [96,80,132,68,36,100,20,84,52,72,88,12,272,28,192,144,208,136,276,152,216,280,148,212,336,400,156,92,160,328,392,240,464,56,184,120,536,560,831,1268,816] 23458972176)))))) (B 13742772480 176 4608 [191,131] (B 14011207936 394 69649 [] (S [72,66,10,74,65,9,73,3,67,11,133,137,12,28,25,5,21,13,44,41,37,69,80,194,88,82,26,96,104,98,42,923,939,1355,529,545,1181,1197,530,546] 35820626946) (B 14011207936 40 272 [171,151,20] (S [72,68,12,258,66,10,74,6,70,14,274,144,80,130,194,18,146,82,36,34,38,5,3,7,26,282,208,136,24,152,88,210,138,202,154,90,280,272,1358,1490] 36309439776) (B 14011207936 392 69648 [] (S [20,69,6,22,70,5,21,3,19,7,36,38,37,35,52,84,100,50,40,12,44,140,9,41,13,28,26,14,80,72,24,88,68,274,92,66,82,10,74,90,86,78,30,272,1111,1127,1142,1197,530,1007] 23494607376) (S [72,66,10,74,65,9,73,3,67,11,80,68,20,84,196,81,5,69,21,96,40,104,200,97,41,160,136,168,130,392,162,138,42,1355] 34684208706)))) (B 13742772480 432 8704 [447,387] (B 18306175232 247 70162 [] (S [37,6,22,38,5,21,3,96,66,98,65,97,160,136,132,12,257,129,9,137,133,13,82,88,104,10,42,80,112,72,210,226,120,216,232,74,106,26,58,208,224,56,531,547,560,705,706,1079,1251,1421,532,562] 36294648096) (S [136,132,12,257,129,9,137,5,133,13,258,130,10,138,6,134,14,81,97,52,84,100,37,21,96,80,68,209,225,65,212,228,69,101,85,53,208,224,210,226,66,98,82,70,102,86,54,560,1421,1422,561,562] 15056848416)) (B 13742772480 392 8208 [] (B 22887473408 412 2101520 [20,40] (S [36,34,6,38,33,5,37,3,68,7,96,66,98,65,97,160,224,130,288,289,162,226,129,290,161,225,352,416,448,384,100,164,132,704,832,959,1016,1127,1251,1506,1507,547,1007,992] 15107248656) (S [98,52,84,100,68,6,38,22,134,138,12,28,140,10,26,14,96,80,112,72,336,104,352,88,56,548,560,1142] 27250618896)) (B 13742772480 394 8209 [] (B 27468771856 36 65792 [430,24] (S [80,66,18,82,65,17,81,3,144,208,130,272,273,146,210,129,274,145,209,336,400,20,68,84,22,21,148,196,132,160,96,224,136,72,200,704,832,896,971,975,986,991,1007,1235,1490,960,976,984,992,1491] 15124021776) (S [132,130,6,134,129,5,133,3,260,144,136,20,148,12,272,160,392,176,152,312,96,224,80,208,456,240,72,200,168,104,88,216,184,328,112,56,536,552,896,975,960] 27182789136)) (B 13742772480 426 8465 [] (B 32050000400 254 286331152 [194] (C [160,136,386,168,130,392,162,10,138,42] 426) (S [6,38,70,5,37,3,68,7,74,12,44,10,14,96,72,198,104,202,100,162,108,66,98,42,106,102,78,46,80,112,210,226,56,120,232,82,200,136,26,90,58,546,639,579] 35554154016)) (B 13742772480 40 272 [20] (B 22905299200 510 3215633 [490,470,450] (B 27486597648 119 17891601 [99] (S [702] 36028305921) (B 27486597648 55 1114385 [35] (S [638] 36309455361) (S [638] 36295692801))) (S [267,136,72,200,130,66,265,10,138,74,202,129,65,266,9,137,73,201,3,328,392,264,11,139,75,274,144,80,208,272,18,146,82,36,34,6,33,5,68,7,280,24,152,88,1483,1490,991,976] 36309455136)) (B 13742772480 254 8737 [194] (S [36,20,52,276,292,260,5,37,21,69,6,22,70,3,68,7,192,160,96,144,80,176,112,132,196,164,100,228,148,84,212,180,116,224,208,240,136,72,200,40,168,104,232,24,152,88,216,56,184,120,560,1333] 15123898896) (B 13742772480 252 8736 [192,207] (S [24,20,12,28,10,26,6,22,14,96,80,328,112,72,40,104,88,56,530] 32302645776) (B 13742772480 510 12833 [450] (S [160,144,386,176,130,400,162,416,146,24,20,12,28,9,25,5,21,13,638,896,1458,588] 36329177601) (S [20,69,6,22,70,5,21,3,68,7,36,52,85,101,38,54,86,102,37,53,84,100,39,23,96,80,112,116,66,213,98,229,82,197,133,129,65,214,97,230,81,198,134,130,180,212,148,228,164,196,132,71,144,160,176,136,40,168,24,152,56,560,639,704] 35287998816)))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_50 : checkCert 9 4 512 511 [60,15] [(13742772480,[8448,4112,4352,8464,4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_50 = true := by decide +kernel
private def c_9_4_48 : Cert := B 13742772480 224 8448 [239] c_9_4_49 c_9_4_50
private lemma h_9_4_48 : checkCert 9 4 512 511 [60,15] [(13742772480,[4112,4352,8464,4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_48 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_49 h_9_4_50
private def c_9_4_46 : Cert := B 13742772480 72 4112 [] c_9_4_47 c_9_4_48
private lemma h_9_4_46 : checkCert 9 4 512 511 [60,15] [(13742772480,[4352,8464,4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_46 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_47 h_9_4_48
private def c_9_4_44 : Cert := B 13742772480 96 4352 [111] c_9_4_45 c_9_4_46
private lemma h_9_4_44 : checkCert 9 4 512 511 [60,15] [(13742772480,[8464,4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_44 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_45 h_9_4_46
private def c_9_4_40 : Cert := B 13742772480 232 8464 [] c_9_4_41 c_9_4_44
private lemma h_9_4_40 : checkCert 9 4 512 511 [60,15] [(13742772480,[4368,273,8449,4353]),(4581294080,[2,3])] c_9_4_40 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_41 h_9_4_44
private def c_9_4_36 : Cert := B 13742772480 104 4368 [] c_9_4_37 c_9_4_40
private lemma h_9_4_36 : checkCert 9 4 512 511 [60,15] [(13742772480,[273,8449,4353]),(4581294080,[2,3])] c_9_4_36 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_37 h_9_4_40
private def c_9_4_24 : Cert := B 13742772480 26 273 [] c_9_4_25 c_9_4_36
private lemma h_9_4_24 : checkCert 9 4 512 511 [60,15] [(13742772480,[8449,4353]),(4581294080,[2,3])] c_9_4_24 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_25 h_9_4_36
private def c_9_4_8 : Cert := B 13742772480 226 8449 [] c_9_4_9 c_9_4_24
private lemma h_9_4_8 : checkCert 9 4 512 511 [60,15] [(13742772480,[4353]),(4581294080,[2,3])] c_9_4_8 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_9 h_9_4_24
private def c_9_4_2 : Cert := B 13742772480 98 4353 [] c_9_4_3 c_9_4_8
private lemma h_9_4_2 : checkCert 9 4 512 511 [60,15] [(4581294080,[2,3])] c_9_4_2 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_3 h_9_4_8
private def c_9_4_53 : Cert := (B 27468701952 144 16781312 [244,159] (B 31763669248 72 1048832 [216] (S [20,18,6,17,5,3,7,132,130,129,36,12,10,38,14,545,546,643,645,646,769,770,772,950,1303,1415,863,959,800,944] 27988021776) (B 31763669248 360 269549824 [504,448,463] (S [24,20,12,28,18,10,26,6,72,14,622,623,891,894] 36329169936) (B 31763669248 376 269553920 [320,479,464,335] (S [136,132,12,257,129,9,260,5,264,13,886,998,1421] 32233633056) (B 31763669248 508 286331152 [264,364,408,452] (S [40,36,12,44,10,42,6,38,14,160,132,164,130,260,288,546,815,928] 26985255216) (S [132,130,6,129,5,3,7,192,68,196,70,622,623,643,645,646,762,956,1415,706,900,959,1478] 35758810896))))) (B 27468701952 208 17829888 [223] (S [69,6,70,5,3,7,10,26,9,25,11,12,28,76,13,14,144,24,152,146,148,156,154,150,142,30,531,533,534,579,585,586,643,645,646,649,650,652,1014,1111,1115,1117,1182,1227,1229,530,532,642,644,648,1434] 35552114016) (B 27468701952 216 17830144 [] (B 31763669248 20 4112 [] (B 31763669248 384 285212672 [404,484,440,399] (S [40,12,44,10,42,6,38,14,546,622,623,636,638,829,773,650] 19435573776) (B 31763669248 468 286265360 [448,504,463,288,308,303] (S [18,10,26,17,9,3,11,578,579,584] 35019703056) (S [10,9,3,11,641,642,648,763,769,770,776,1419,927] 36312331536))) (B 31763669248 80 1052672 [136,95,236] (S [20,18,6,17,5,3,7,24,10,9,11,132,130,129,144,272,160,36,38,68,66,531,546,702,769,770,772,928,942,1303,1307,1415,1427,646,895,927,959,1446,800,912,936] 15120949776) (B 31763669248 384 285212672 [484,440,399] (B 31763669248 274 268439553 [374] (S [636,951] 35289121296) (B 31763669248 342 269488145 [] (S [574,575,774,895] 27734934576) (B 31763669248 502 286330897 [18,118,402] (S [827,771,652] 36061790736) (S [24,10,26,9,25,3,11,20,12,28,5,13,40,44,42,6,38,14,529,530,584,622,623,636,638,1115,1117,987,989,771,773,650,652] 19435573776)))) (B 31763669248 448 286261248 [504,463,288,303] (S [10,9,3,11,12,257,260,5,264,13,26,574,579,584,585,586,648,777,778,780,1355,1421,578,644] 35019703056) (B 31763669248 468 286265360 [] (B 31763669248 376 269553920 [320,148,335] (S [6,22,5,21,3,260,7,771,778,989,990,1004,773,774] 23143662096) (C [144,80,208,336,68,196,20,84,704,832] 468)) (B 31763669248 500 286330896 [400,415] (S [20,6,5,3,7,37,38,48,36,52,277,293,50,54,278,294,53,276,39,23,292,531,533,534,645,646,704,772,774,1175] 27707855376) (S [] 36343796496))))))) (B 27468701952 72 1048832 [] (B 27468701952 452 34603024 [508,436,408] (S [144,3,272,136,10,264,192,66,320,529,530,546,641,642,750,769,770,896,998,1427,898] 22085660976) (B 27468701952 190 16847121 [134,206] (S [136,130,10,9,3,131,11,529,641,663,672,769,770,943,959,1006,1419,928,944,1007] 35810132496) (B 27468701952 160 16842752 [232,175] (S [24,10,26,9,25,3,264,11,12,28,6,14,529,530,532,766,772,862,1307] 31767872016) (S [24,10,9,3,136,11,6,5,7,264,36,12,14,192,68,66,70,529,530,546,641,642,644,645,646,769,770,772,1179,1415,1419,975] 36089967876)))) (B 27468701952 80 1052672 [95] (B 27468701952 400 33558528 [500,415,420] (S [24,18,10,26,17,9,25,3,11,20,12,28,6,14,192,96,224,352,72,40,168,104,531,534,622,646,1179,1307,644,724,767,800,672] 28008727056) (B 27468701952 432 33624064 [447,391,471] (B 27468701952 460 34603280 [] (S [40,168,296,9,41,24,20,28,26,6,14,144,152,282,12,156,284,18,10,154,280,142,30,648,652,658,660,672,776,788,800,904,1449] 23227220496) (B 27468701952 492 34668816 [392,55,472] (B 27468701952 260 16777232 [232,211,131,187,340,316,231] (C [20,18,6,17,5,3,19,7,545,546] 55) (S [24,20,12,28,18,10,26,6,136,14] 35810067216)) (S [48,36,20,52,17,49,5,37,40,168,296,10,648,672,776,788,800,896,904,1333,1450,533,586,650] 10073096976))) (B 27468701952 238 17891601 [138,218] (S [24,18,10,26,17,9,25,3,11,36,164,130,162,134,38,136,40,168,140,44,144,146,131,66,6,70,5,7,531,546,579,644,672,757,886,928,975,1307,1446,1452,657,786,895,960,1427,800] 15105159696) (B 27468701952 188 16847120 [132,212] (S [72,66,10,65,9,3,11,136,130,129,160,40,42,192,320,546,579,649,650,743,769,770,776,928,942,1355,1419,1450,1475,643,975,1007,960] 10843800336) (B 27468701952 440 33624320 [384,479,464,484,399] (S [758,765,766,777,886,646] 27985917216) (B 27468701952 444 33624336 [388,468] (S [68,66,6,70,65,5,69,3,132,7,910,911] 23677329936) (S [24,18,10,26,17,9,25,3,11,144,152,280,272,40,168,296,36,12,44,531,648,776,1179,1307,1434,767,895,672,800,1452] 35556369936))))))) (B 27468701952 384 33554432 [484,440,399] (B 27468701952 174 16843025 [] (B 36344967696 318 4296085776 [262,137,237] (C [40,36,12,44,140,10,42,6,38,14] 174) (S [68,6,70,5,69,3,260,7,636,650,773,774,1351] 31751098896)) (B 27468701952 190 16847121 [134,265,365] (S [24,266,12,28,10,26,6,22,14,530,636,795] 31767872016) (S [68,6,70,5,69,3,132,7,636,638,645,646,1223] 36045017616))) (B 27468701952 400 33558528 [500,415] (S [6,5,3,7,10,26,9,25,11,24,12,28,13,14,270,294,40,298,36,44,172,300,396,42,170,38,142,46,292,168,296,531,533,534,622,643,645,646,649,650,652,771,774,777,778,780,1175,1179,1309,1419,776] 18877679376) (B 27468701952 464 34607104 [479] (B 27468701952 258 16777217 [221,358,314] (S [18,6,5,66,3,68,7,130,72,12,76,9,260,69,13,257,264,320,384,34,96,288,40,529,532,545,577,641,644,648,704,756,1111,1175,1357,1481,1484,531,658,840] 15156462096) (B 27468701952 386 33554433 [93,486,442] (S [704] 35823772176) (B 27468701952 434 33624065 [] (B 32050000400 497 554762241 [33] (C [160,144,48,176,130,34,272,288,50,530] 434) (S [832] 4888807536)) (B 27468701952 498 34672641 [34] (S [18,6,70,5,66,3,68,7,72,257,129,9,384,258,130,10,160,96,288,40,532,577,648,690,704,706,776,832,1111,1481,1482,533] 15156462096) (S [704] 6564438816))))) (B 27468701952 248 17895680 [192,207] (B 31763669248 508 286331152 [316,260,408,452] (S [40,36,12,44,10,42,6,38,14,160,136,168,130,264,288,546,928] 18932257056) (S [68,66,6,70,65,5,69,3,7,144,136,24,152,130,10,272,26,758,772,1004,1351,658,904,1434] 32285872656)) (B 27468701952 255 17895698 [155,199,240] (B 31763669248 504 286331136 [264,448,463,364] (C [24,10,26,9,25,3,136,11,529,530] 155) (B 31763669248 508 286331152 [268,408,452] (B 31763669248 138 16777473 [17,117,238,469,285] (C [68,6,70,65,5,69,3,7,578,644] 199) (C [24,137,10,26,138,9,25,3,11,648] 155)) (S [280,144,80,208,336,72,272,24,152,88] 32285872656))) (B 27468701952 510 34672913 [410,454] (S [] 36312404481) (B 27468701952 504 34672896 [448,463] (S [72,10,9,3,11,12,5,13,24,28,76,26,6,14,80,88,68,202,84,92,156,204,70,200,86,78,30,579,585,586,645,649,652,773,777,778,780,1355,1421,644] 35823756816) (B 27468701952 508 34672912 [408,452] (B 27468701952 338 17829889 [] (B 36344967696 250 286330896 [194] (S [] 32285872416) (S [80,72,24,88,10,144,26,578,644,648,700,832,530] 36343723296)) (B 27468701952 18 4097 [470,118] (S [80,72,24,88,68,20,84,12,76,28,545,641,741,997,1244,1372] 15123898656) (B 27468701952 82 1052673 [] (B 32050000400 288 269484032 [370,220,303] (S [] 36312404256) (S [648,880,652] 35823771936)) (B 27468701952 34 65537 [486,442,386] (S [18,6,17,5,66,3,68,7,532,577] 35288015136) (B 27468701952 114 1118209 [] (S [648] 36312404256) (B 27468701952 474 34607361 [66,122] (S [72,24,88,68,12,76,28,40,44,10,42,6,168,298,36,172,130,34,170,296,38,142,46,532,648,650,752,776,778,780,880,928,1372,652,672] 18932257056) (S [12,9,5,13,144,80,208,336,400,272,18,82,338,96,224,48,176,112,432,304,34,352,210,50,114,644,648,700,704,752,756,772,776,780,832,880,652] 21817226016))))))) (S [280,144,80,208,336,72,272,24,152,88] 36312404496))))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_53 : checkCert 9 4 512 511 [100,56,15] [(4581294080,[34,2,3])] c_9_4_53 = true := by decide +kernel
private def c_9_4_55 : Cert := (B 27200266496 34 65537 [] (B 31781564944 22 65808 [] (B 31781564944 392 285216768 [414,426] (S [66,6,70,134,5,130,3,12,10,580,630,644,704] 19414868496) (B 31781564944 440 286330880 [384,406,418,399] (S [580,894] 35271242256) (B 31781564944 444 286331136 [388,422] (S [328,392,9,384,288,40,24,584,648,704,769,776,784,832,863,909,972,990,1014,1481,991] 18932257296) (S [96,289,40,104,296,33,9,288,41,24,18,10,26,25,3,19,11,292,36,12,44,529,580,776,1385] 32251458576)))) (B 31781564944 478 302059792 [] (S [24,12,28,18,10,6,14,9,5,13,258,130,160,96,288,168,104,532,580,584,641,644,648,704,769,772,776,960,1118,1421,1422,592,943] 36329177616) (S [66,6,5,258,3,7,24,12,18,10,22,14,270,278,88,84,274,28,82,276,26,86,78,30,142,150,146,92,148,90,532,577,580,638,702,769,772,1351,582,646] 31710263376))) (B 27200266496 68 1048592 [160,124,175] (S [40,34,10,42,33,9,41,3,11,132,130,6,129,5,260,7,24,136,20,12,14,529,530,645,646,776,952,954,1323,1415,879,959,944] 28003746576) (B 27200266496 384 17825792 [440,399] (B 31763669248 80 1052672 [479,464,95] (S [40,12,44,33,9,41,5,72,13,20,18,6,129,17,130,3,132,7,257,258,260,34,48,52,50,145,161,146,162,148,164,39,23,144,160,548,1014,1133,1175,1303,1005,777,646] 36028305936) (B 31763669248 208 17829888 [223] (S [6,5,130,3,7,10,129,9,136,11,12,132,13,14,34,48,83,52,50,81,54,33,82,98,53,84,51,39,23,80,531,534,582,638,643,645,646,649,650,652,1175,1227,1229,1230,529,530,532,584] 35289121296) (B 31763669248 404 285216784 [20] (S [36,34,6,33,5,3,68,7,257,258,260,10,9,264,11,40,12,44,42,136,14,577,578,584,702,1127,1351,1355,863,895,999,771] 35539612176) (S [40,34,10,42,33,9,41,3,264,11,12,44,6,14,548,574,575,636] 26963628816)))) (B 27200266496 20 4112 [] (B 27200266496 408 17830144 [] (S [10,9,3,40,36,12,34,42,6,577,578,584,608,641,642,648,704,958,1227,735] 36312404496) (B 27200266496 504 18944256 [448,468,463] (S [18,10,26,17,9,3,11,578,579,584,648,839] 32251462416) (S [10,9,3,11,36,34,6,33,5,68,40,12,577,578,584,608,638,641,642,648,704,769,770,776,1419,927] 35554419216))) (B 27200266496 192 2097152 [36,248,207] (B 27200266496 442 17895681 [386,422] (S [24,20,12,28,10,26,6,72,14,530,638,784,799,828] 23744176656) (S [132,130,6,129,5,3,260,7,136,10,9,11,24,20,12,28,26,72,14,530,574,575,637,638,701,769,770,776,826,830,1415,1419,645,943,959] 35823752736)) (B 27200266496 448 18874368 [504,463] (S [68,6,5,3,7,132,12,9,13,10,14,574,579,581,582,588,643,645,646,649,652,773,774,780,1351,1415,1421,584] 35524912656) (B 27200266496 118 1118225 [] (B 36344967696 468 4580245760 [] (B 36344967696 76 16781568 [] (S [40,34,10,42,33,9,41,3,72,608] 36308345616) (S [142,150,24,88,68,20,84,12,76,28,92,156,204,82,10,148,26,90,6,152,86,14,78,30,608,1015,534] 36341760336)) (B 36344967696 470 4580245776 [] (C [48,82,20,52,34,100,50,6,534,592] 118) (B 36344967696 478 4580249872 [] (B 36344967696 272 4295032832 [206,500,287] (C [48,82,20,52,34,18,50,6,80,608] 118) (S [162,104,168,34,98,10,42,582,608,672,706] 35491504416)) (S [142,150,24,88,68,20,84,12,146,28,92,156,204,82,10,148,26,90,6,152,86,14,78,30,608,534] 36341814096)))) (B 27200266496 126 1118481 [70] (B 36344967696 288 4296015872 [358,303] (S [6,134,262,5,258,3,260,7,720,727,771,773,956] 14065041936) (B 36344967696 416 4564451328 [486,431,258,173,314] (C [40,12,44,33,9,41,5,13,548,549] 173) (S [192,322,224,66,194,34,162,98,608,879,864] 36093109296))) (B 27200266496 246 2166801 [18] (S [192,144,80,132,68,196,20,148,84,772] 36341829681) (B 27200266496 468 18878480 [] (B 27200266496 352 17891328 [367] (S [40,34,10,42,33,9,41,3,11,6,5,7,132,12,44,14,547,548,549,550,645,646,773,774,1131,1319,772,1415,959] 35556385296) (B 27200266496 380 17895696 [324,144,159] (S [34,6,129,33,5,130,3,132,7,40,12,10,136,14,548,776,800,944] 27988021776) (B 27200266496 383 17895698 [327,368] (S [48,275,20,52,34,293,50,6,273,289,54,33,294,49,5,274,290,53,3,276,292,51,7,39,23,40,104,296,97,9,41,224,352,416,168,608,672,900,1335,592,607,800,1385] 36329177616) (S [] 32318309136)))) (B 27200266496 500 18944016 [272,287] (S [40,34,10,42,33,9,41,3,264,11,12,44,6,14,80,148,24,88,68,20,84,144,28,548,880] 31744808976) (S [] 36341829936))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_55 : checkCert 9 4 512 511 [228,56,15] [(13742772224,[4353]),(4581294080,[34,2,3])] c_9_4_55 = true := by decide +kernel
private def c_9_4_56 : Cert := (B 13742772224 116 4609 [] (B 22887473408 34 4097 [] (S [130,6,5,258,3,7,24,18,10,9,11,529,641,644,648,765,766,769,772,776,892,1415] 27956351856) (B 22887473408 224 1118208 [239] (S [40,12,44,34,10,42,6,14,33,5,3,7,9,41,13,11,24,28,17,25,18,26,290,168,296,162,532,547,549,550,579,585,586,643,649,650,894,1012,1134,1191,1197,1227,548,578,584,592,641,757,778] 36323943456) (B 22887473408 96 69632 [20,111] (S [144,24,152,280,18,146,10,272,26,40,36,12,44,33,9,41,5,13,34,42,6,14,192,80,208,336,66,82,648,671,762,766,926,1434,650] 35535672096) (B 22887473408 192 1114112 [248,207] (B 27182440704 288 16781312 [495,480,303] (S [18,6,129,17,5,130,3,132,7,36,34,33,48,52,50,145,161,49,146,162,148,164,39,23,144,160,532,773,774,817,818,954,1020,1175,1191,898,1014] 26717012496) (B 27182440704 508 17899792 [260,316,392,452] (S [24,20,12,28,18,10,26,6,72,14,80,88,66,82,272,799,926] 23494607136) (S [24,18,10,26,17,9,25,3,136,11,12,28,6,14,532,574,575] 35805152016))) (B 22887473408 480 2166784 [495] (B 27468701952 250 17895681 [194,301] (C [40,34,10,42,33,9,41,3,11,12,44,5,13,548,648,1195,836,892,776] 301) (S [269,293,40,168,297,393,164,12,289,44,172,300,33,161,9,292,41,169,5,296,165,13,141,45,96,80,112,34,98,18,82,50,192,208,336,146,706,834,1020,904,1453,578] 36343730976)) (B 22887473408 384 2097152 [500,440,399] (S [24,18,10,26,17,9,25,3,136,11,12,28,6,14,52,34,50,144,160,162,100,164,98,192,532,548,638,893,777,646] 36056798256) (B 22887473408 448 2162688 [504,463] (S [10,9,3,11,12,5,13,6,7,14,270,24,282,394,28,156,284,18,26,154,392,150,142,30,152,280,148,276,88,328,84,574,579,580,581,585,586,588,643,645,646,648,649,650,652,771,773,774,778,780,1227,1357] 23155869456) (B 22887473408 482 2166785 [] (B 32050000400 250 286330896 [194,288,303] (S [80,148,24,88,12,28,18,6,17,5,3,532,577,580,648,656,1015,1244,533] 35256558096) (B 32050000400 122 17895440 [66,416,431] (S [643,644,645,648,1015,533] 35256558096) (C [192,96,224,352,34,162,98,578,706,834] 482))) (B 22887473408 250 1122561 [194] (S [96,80,48,112,66,34,98,18,82,50] 32318243616) (B 22887473408 122 73985 [66] (S [130,6,5,258,3,7,24,12,18,10,532,641,644,648,656,769,772,1415,959,944] 35810001696) (B 22887473408 506 2171137 [450] (S [96,80,48,112,33,97,17,81,49,192,337,224,353,208,176,240,368,304,161,225,145,209,320,113,577] 36344709921) (S [96,80,48,112,34,98,18,82,50,192,338,224,354,208,176,240,368,304,162,226,146,210,320,114,578] 36344775456)))))))))))) (B 13742772224 20 257 [] (S [68,6,5,3,132,10,9,260,40,36,12,80,48,98,18,274,144,290,176,112,304,162,226,146,82,50,272,545,546,577,578,584,608,641,642,648,672,704,769,770,776,800,832,896,1223,1419,1478,1506,927] 36307358256) (B 13742772224 96 4352 [111] (B 22887403520 384 2097152 [495,480,440,399] (S [20,18,6,129,17,5,130,3,132,7,65,66,68,80,84,82,145,81,146,148,71,23,144,192,636,761,762,764,1175,705,706,708] 35256419856) (B 22887403520 416 2101248 [431] (S [12,28,10,26,6,72,14,36,34,5,3,7,20,18,160,33,48,288,68,66,65,270,278,24,152,148,146,392,150,142,30,192,547,549,550,579,581,582,586,588,641,642,644,646,650,652,698,700,754,756,758,760,762,764,770,772,814,826,828,886,1000,1118,1191,1198,1206,1319,1334,1351,1438,1478,648,895] 19383411216) (B 22887403520 484 2166785 [388,444] (S [68,66,6,65,5,3,132,7,581,582,648] 19383411216) (S [68,66,6,65,5,3,7,192,320,276,24,20,148,12,28,18,10,17,9,72,11,14,579,581,582,642,644,770,772,1223,1351,1478,767,895,656,784,1436] 36325180176)))) (B 13742772224 224 8448 [239] (S [40,34,10,42,33,9,41,3,11,36,12,44,5,13,6,14,7,192,196,194,20,18,80,24,84,146,82,148,200,86,78,144,160,48,176,164,52,547,549,550,582,643,645,646,1131,1133,1134,1191,1195,1197,578,580,584,641,642,644,1415,1478,959] 35823706896) (B 13742772224 192 8192 [248,207] (B 18037739520 508 74257 [260,316,452] (S [24,20,12,28,17,9,25,5,72,13,18,10,26,6,14,575] 35820815136) (B 18037739520 510 74258 [262,318,454] (B 22619037968 21 4113 [213] (S [40,36,12,44,33,9,41,5,37,13,872] 32285872641) (S [96,80,48,112,68,36,100,20,84,52,12,28,17,5,21,1396,650,581] 32302645761)) (S [24,18,10,26,17,9,25,3,72,11,20,12,28,6,14,574,575] 35821863696))) (B 13742772224 480 12544 [495] (B 18324000768 124 69905 [68,427] (S [36,34,6,33,5,3,132,7,260,96,72,40,65,97,9,288,41,160,144,48,162,18,50,20,17,52,145,161,146,148,164,641,642,749,750,769,770,1191,1319,1385,1458,646,1014] 36028367376) (B 18324000768 252 135441 [196,299] (S [36,34,6,33,5,3,132,7,20,18,17,48,52,50,273,289,49,274,290,276,292,39,23,96,80,112,68,100,84,116,98,82,114,70,337,353,54,97,81,113,69,338,354,53,308,340,356,51,71,272,288,320,336,352,577,578,641,642,769,770,772,1014,1191] 30979473936) (S [160,289,290,161,3,288,384,291,36,164,293,34,162,6,294,33,5,165,292,163,7,296,9,96,40,104,168,100,12,44,769,897,898,900,1443,1447,1449] 35556385296))) (B 13742772224 448 12288 [504,463] (S [6,5,3,7,10,9,11,20,12,28,18,14,96,80,48,112,36,100,84,52,574,579,581,582,643,645,646,649,650,771,773,774,777,778,1223,1415,1419,580,584] 36329112336) (B 13742772224 124 4625 [68] (B 22887473408 255 1122578 [187,131,199,240] (S [20,18,6,33,17,5,34,3,19,7,96,72,40,104,65,97,9,160,41,48,35,144,130,162,146,50,36,52,273,289,49,274,290,51,39,23,272,288,192,224,352,168,631,769,770,1079,1257,1331,1458] 14870397456) (S [48,34,18,50,33,17,49,3,80,96,144,160,65,66,272,288,132,6,5,7,192,384,72,24,152,40,168,20,12,9,10,98,82,97,81,176,208,224,112,305,162,226,146,210,178,114,306,161,225,145,209,177,113,195,464,163,99,480,147,83,51,304,641,642,643,648,697,698,752,769,770,776,825,826,952,1139,1203,1265,1266,1331,1393,1394,1415,1457,1458,1475,1496,1512,959,944] 36055760946)) (B 13742772224 126 4626 [70] (S [6,134,5,3,7,36,20,34,18,38,22,96,80,48,68,100,84,52,192,160,224,144,208,176,112,196,164,228,148,212,180,116,641,642,644,770,772,1415,959,944] 36093182256) (B 13742772224 444 8721 [388] (S [6,5,3,132,7,20,48,36,52,34,18,81,97,33,17,82,98,84,100,39,23,96,80,112,116,50,114,209,102,225,86,54,49,113,210,101,226,85,53,180,212,99,228,83,51,71,144,160,192,208,224,577,578,580,581,582,641,642,1223,767] 35288015376) (S [36,20,34,18,6,80,96,144,160,7,50,52,48,100,84,98,82,208,224,54,272,288,336,352,164,148,162,146,400,416,192,24,152,88,40,168,104,176,112,228,212,180,116,226,210,178,114,198,464,480,448,166,102,384,577,578,579,580,581,582,642,644,646,706,708,760,770,772,774,1142,1206,1223,1266,1268,1270,1334,1394,1396,1398,1458,1460,1462,1478,1496,1512] 35015451696)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_56 : checkCert 9 4 512 511 [56,15] [(13742772224,[8449,4353]),(4581294080,[34,2,3])] c_9_4_56 = true := by decide +kernel
private def c_9_4_54 : Cert := B 13742772224 228 8449 [] c_9_4_55 c_9_4_56
private lemma h_9_4_54 : checkCert 9 4 512 511 [56,15] [(13742772224,[4353]),(4581294080,[34,2,3])] c_9_4_54 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_55 h_9_4_56
private def c_9_4_52 : Cert := B 13742772224 100 4353 [] c_9_4_53 c_9_4_54
private lemma h_9_4_52 : checkCert 9 4 512 511 [56,15] [(4581294080,[34,2,3])] c_9_4_52 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_53 h_9_4_54
private def c_9_4_59 : Cert := (B 22888521984 70 65553 [] (B 32050000400 408 536940544 [478,458] (S [577,770] 9953491056) (B 32050000400 504 554766336 [384,454,404,399] (S [736] 35776520976) (S [10,9,3,11,280,144,80,200,24,152,88,545,552,584,608,641,642,648,766,769,770,776,1419,927] 35554480416))) (B 22888521984 140 1048848 [] (B 27183489280 408 17830144 [] (S [69,36,12,44,76,9,68,5,37,13,274,144,80,194,18,146,82,578,642,735,770] 6564491856) (B 27183489280 504 17961216 [384,404,399,259,279,379] (S [36,69,6,38,70,5,37,3,35,7,12,44,76,9,68,13,48,147,24,56,153,18,50,10,145,161,58,154,17,49,146,162,57,19,51,11,43,27,152,144,160,627,736,1127,1133,999,1005,865] 36011590416) (S [36,69,6,38,70,5,37,3,68,12,44,76,10,280,144,80,136,200,24,152,88,584,608,776,927] 35554480656))) (B 22888521984 384 2097152 [404,504,399] (S [162,104,168,200,98,160,192,289,296,328,97,288,320,36,130,140,10,132,38,552,608,638,688,736,864,1258,1385,893,773] 36042863376) (B 22888521984 254 1184017 [234,134] (S [48,81,18,50,82,17,49,3,80,294,326,104,68,36,100,12,290,322,300,332,98,10,292,324,106,6,70,38,14,78,46,262,268,260,608,770,776] 32264774976) (B 22888521984 494 2228497 [] (S [10,9,3,11,36,12,132,6,14,68,260,5,280,144,80,200,24,152,88,545,546,552,577,578,584,641,642,648,769,770,776,1195,1198,1355,1358,672,863] 36041085456) (S [48,18,50,82,17,3,80,70,36,12,10,68,6,198,100,162,194,98,164,196,106,38,14,78,46,132,270,200,140,386,204,324,388,202,142,260,546,578,584,608,642,646,648] 36291306816))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_59 : checkCert 9 4 512 511 [20,120,15] [(4581294080,[33,34,2,3])] c_9_4_59 = true := by decide +kernel
private def c_9_4_61 : Cert := (B 27183489280 80 69632 [40,95] (B 31763669248 266 268435713 [346,494,454] (S [36,34,6,33,5,3,7,641,642,644,815,831,1191,759,531] 30711038736) (B 31763669248 178 16846849 [] (S [36,34,6,33,5,3,7,20,18,17,72,68,12,65,9,136,13,66,10,14,192,160,96,194,162,98,641,642,644,769,770,772,1191,1303,759,831,531] 19412771376) (S [20,18,6,17,5,3,7,36,34,33,136,12,9,264,13,72,68,65,192,200,196,321,193,324,388,328,392,141,77,320,48,144,160,641,642,644,769,772,940,941,942,1175,1191,1421,703,759,531,588] 5711751216))) (B 27183489280 134 1048593 [254,26] (B 31764787728 320 269484032 [346,454,335] (S [48,36,20,52,34,18,50,6,38,22,671,943,1142,648] 23746265616) (B 31764787728 424 286265344 [] (S [132,68,196,324,65,193,5,133,332,80,200,24,88,216,20,148,84,212,12,140,204,28,156,328,152,552,584,648,704,720,896,927,975,1477,912] 23746265616) (B 31764787728 352 270532608 [378,486,367,258,109] (C [36,12,65,33,9,68,5,13,549,552] 109) (S [48,36,20,52,34,18,50,6,38,68,100,65,33,97,5,288,320,104,12,289,321,108,9,292,324,105,296,328,101,13,290,322,66,98,10,106,102,14,298,330,224,232,130,226,138,74,266,200,194,552,575,584,608,671,975,1142,648,960] 19079267616)))) (B 27183489280 22 4113 [] (B 31764787728 456 286265344 [478] (S [322,68,196,324,66,194,6,134,70,18,10,26,17,9,34,3,19,11,575,584,704,1478,536,608] 36278715696) (B 31764787728 136 16781312 [158] (S [68,66,6,70,65,5,3,36,100,33,48,40,24,20,52,12,608,770,772,800,832,863,1351,1381,848,975,1005,777,799,784] 31813030416) (B 31764787728 384 285212672 [406,504,399] (S [48,164,56,36,20,52,12,144,28,552,574,575,638] 28008661776) (B 31764787728 457 286265345 [479,464] (S [80,66,18,82,65,17,81,3,19,323,68,196,325,194,6,134,70,198,326,193,5,133,386,197,324,388,195,7,135,71,48,56,36,20,12,28,284,300,136,168,152,184,312,164,148,52,400,156,60,280,296,552,703,704,719,776,784,1363,1479,536,652,688] 27786498576) (B 31764787728 473 286330881 [] (S [48,36,20,52,33,17,49,5,80,21,145,161,56,9,575,656,672] 36294379041) (B 31764787728 249 18944001 [129,151] (S [192,144,80,136,200,152,88,536,575,584,608,776,553] 35289059856) (S [48,36,20,52,33,17,49,5,80,21,145,193,88,65,81,9,607,704,585] 36295427361))))))) (B 27183489280 74 65793 [] (B 36344967696 136 268439552 [] (S [36,34,6,33,5,3,7,24,20,12,18,10,22,14,769,770,772,879,975,1319,864,943,928] 36344894496) (B 36344967696 384 4563402752 [458,504,399] (S [20,12,34,18,10,26,6,14,17,9,3,11,48,56,50,42,58,33,49,146,162,57,152,168,51,43,27,36,52,60,54,46,30,144,160,536,552,575,638,688,1086] 27958526736) (B 36344967696 424 4564455424 [] (B 36344967696 500 4581294336 [272,346,287] (S [24,20,12,34,18,10,26,6,22,14,48,150,56,36,52,146,162,60,50,42,58,152,54,46,148,144,672,688,817,891,771] 36093248016) (B 36344967696 382 4312862992 [308,262] (S [38,20,12,34,18,10,26,6,14,261,273,148,276,17,145,5,133,21,284,332,80,268,136,72,452,152,88,216,344,68,196,84,76,204,156,92,280,328,200,552,622,672,776,848,975,1086,1429,960] 23411048976) (S [48,36,20,52,34,18,50,6,80,22,278,112,68,100,84,116,66,98,82,114,70,102,86,54,276,863,848] 32298647856))) (B 36344967696 490 4581232656 [416,431] (S [20,18,6,22,5,21,3,36,7,12,34,10,14,48,150,166,56,52,162,60,50,42,26,54,46,30,148,164,160,550,556,608,644] 36091281936) (S [20,18,6,22,17,5,21,3,68,7,48,36,52,34,50,81,54,33,49,82,53,84,100,39,23,80,136,386,168,296,162,10,138,42,672] 36294451776))))) (B 27183489280 132 1048592 [96,252,156,24,111] (C [] 156) (B 27183489280 384 17825792 [504,399] (S [20,12,34,18,10,36,6,14,33,17,9,3,11,48,56,50,42,161,58,49,41,162,57,152,168,51,43,27,160,52,146,60,164,54,46,144,536,552,575,638,688,766,1086] 27958526736) (B 27183489280 468 17895440 [] (S [34,10,42,33,9,41,3,36,12,66,6,552,584,608] 36308345616) (B 27183489280 500 17960976 [272,287] (S [34,10,42,33,9,41,3,11,24,12,18,36,6,14,48,56,20,52,146,162,60,50,164,58,152,22,54,46,144,296,392,224,200,168,104,552,584,672,688,864,1131,891,771] 36093248016) (S [18,10,33,17,9,34,3,11,48,36,20,52,50,6,80,22,552,764,536] 36278915376)))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_61 : checkCert 9 4 512 511 [228,120,15] [(13725995008,[257]),(4581294080,[33,34,2,3])] c_9_4_61 = true := by decide +kernel
private def c_9_4_62 : Cert := (B 13725995008 19 258 [] (B 22888521984 74 65793 [] (B 32050000400 384 536870912 [458,403,504,399] (S [36,12,130,34,10,42,6,136,14,150,166,20,52,146,162,18,50,26,58,152,22,46,30,148,164,56,144,160,112,68,560,575,607,638,766,592,646,936] 36044952336) (B 32050000400 174 269488400 [] (B 36344967696 320 4311744512 [494,339,335,261,420,439,381,178,61,498] (C [] 178) (S [644,652,671,703,766,1019,646] 36026401296)) (B 32050000400 494 554701072 [420,439] (S [72,324,104,68,36,100,12,76,322,196,66,194,6,70,67,323,198,326,65,5,386,197,3,195,7,71,338,20,212,18,82,210,22,86,84,280,296,392,168,416,152,56,646,688,704,735,774,780,799,816,832,863,912,917,991,1388,1478,552,592,642,720,848] 14303060496) (S [36,20,52,33,17,49,5,21,270,294,390,168,298,164,12,290,386,172,300,34,162,10,138,42,170,6,296,392,166,14,142,46,266,560,575,607,703,592,688,762] 36259046976)))) (B 22888521984 192 1114112 [211,207] (S [36,20,52,34,18,50,6,144,22,150,166,12,146,162,60,10,42,26,58,152,54,14,30,148,164,56,160,560,575,646,703] 36026401296) (B 22888521984 144 1052672 [159,140] (S [66,34,98,65,33,97,3,67,35,24,20,12,18,10,26,6,22,14,608,623,755,979,1019,1379,1011] 36093248016) (B 22888521984 182 1118225 [] (B 36344967696 264 4294971392 [446,283] (C [36,20,52,34,18,50,6,144,22,560] 182) (S [276,292,56,36,20,52,12,272,288,270,278,294,274,290,60,34,18,10,58,6,280,22,54,14,65,33,5,66,3,35,7,135,68,100,98,161,193,102,97,162,194,101,67,99,71,39,131,799,780] 31676769411)) (B 22888521984 264 1048832 [283] (S [68,66,6,65,5,3,67,7,24,20,12,34,18,10,26,22,40,56,36,52,146,162,50,42,58,152,54,46,30,144,160,560,641,642,695,703,1019,1223,688,736,975] 28038218256) (B 22888521984 186 1118465 [] (S [34,10,42,33,9,41,3,35,161,104,65,97,73,290,66,98,74,160,162,131,67,11,163,106,99,43,192,267,136,200,168,232,194,226,353,202,170,234,193,225,354,169,105,195,264,139,75,288,171,289,298,536,552,608,642,735,1131,1257,1386,1443] 35752343106) (B 22888521984 254 1184017 [134] (S [160,144,396,136,168,152,56,184,132,36,164,20,148,52,180,12,140,172,156,60,388,192,200,216,68,196,84,212,204,92,540,552,556,584,588,688,720,799,951,983,932,964] 27970192656) (B 22888521984 502 2232337 [] (S [274,290,322,112,66,34,98,18,82,50,276,292,324,68,36,100,20,84,52,144,148,146,6,22,142,150,166,12,162,10,26,152,54,14,30,164,160,196,646,671,1394,1396,1430,608,642,644,652] 36056810256) (B 22888521984 500 2232336 [] (S [160,144,385,33,161,17,145,49,273,289,321,112,97,81,688,816,864,992] 13262652786) (S [131,34,10,42,33,9,41,3,35,11,142,150,166,56,36,20,52,12,146,162,60,18,50,26,58,6,152,22,54,46,30,198,112,68,116,66,98,82,114,102,86,148,164,196,100,84,192,144,388,703,735,863,688,720,848] 36008579376)))))))))) (B 13725995008 76 273 [] (B 22887473408 136 1048832 [] (S [20,18,6,22,17,5,21,3,19,7,36,52,34,50,38,54,33,49,37,53,35,51,39,23,112,68,100,84,116,66,98,82,114,70,102,86,129,65,97,81,113,69,101,85,130,67,99,83,132,71,144,160,192,560,592,608,751,764,879,864] 35271426576) (B 22887473408 384 2097152 [460,504,399] (S [67,18,10,65,17,9,66,3,19,11,148,164,196,112,68,36,100,20,84,52,607,638] 35821740816) (B 22887473408 252 1122576 [176,132,191,59] (C [35,18,10,33,17,9,34,3,19,11] 59) (S [67,34,18,50,33,17,49,3,71,36,20,6,38,22,54,5,37,21,53,35,19,51,7,70,52,140,56,12,44,28,284,300,396,268,136,168,152,184,312,164,148,180,172,156,60,296,607,623,592,608,536,552] 36291560976)))) (B 13725995008 72 272 [48,63] (S [20,18,6,22,17,5,3,7,36,34,38,33,21,19,37,35,144,148,146,272,273,150,278,145,274,149,276,147,23,192,68,196,66,194,320,70,24,26,80,84,212,82,210,86,160,96,164,100,228,162,98,226,198,102,606,630,642,644,730,732,754,756,950,1175,1191,1303,1319,1430,1431,1478,735,751,863,879,720,736,848,864] 23662261296) (B 13725995008 452 8449 [] (B 22887473408 132 1048592 [320,252,335] (S [40,34,10,42,33,9,41,3,35,11,24,20,12,28,18,26,6,22,14,720,858,890,1323,943] 23746265616) (B 22887473408 254 1122577 [134] (S [24,20,12,28,18,10,26,6,22,70,36,52,34,50,72,88,68,84,76,92,66,82,74,90,86,78,30,280,328,200,152,296,392,40,168,592,720,736,896,943,982,1118,1142,648,848] 23494607376) (S [20,18,6,22,17,5,21,3,19,24,12,28,10,26,72,40,104,68,36,100,76,44,560,608] 36342748176))) (B 13725995008 192 4352 [207] (S [18,10,26,17,9,25,3,19,11,96,80,112,68,36,100,20,84,52,560,575,643,646] 34987078416) (B 13725995008 448 8448 [463] (S [72,66,10,74,65,9,73,3,67,11,24,12,18,26,6,68,20,84,76,28,92,82,70,22,86,14,78,30,592,646,1355,644] 35825861136) (B 13725995008 384 8192 [504,399] (S [24,20,12,28,18,10,26,6,22,14,40,56,36,52,44,60,34,50,42,58,38,54,46,30,560,575,608,638,688,1086] 28008661776) (B 13725995008 484 8705 [] (B 22888521984 254 1184017 [134] (C [192,160,388,132,68,196,36,164,100,736] 484) (S [24,18,10,26,17,9,25,3,19,20,12,28,6,22,36,52,34,50,38,150,166,112,68,100,84,116,66,98,82,114,70,102,86,54,560] 36341829936)) (B 13725995008 252 4881 [132] (S [34,18,50,33,17,49,3,112,97,81,98,82,72,40,104,66,10,74,42,106,65,9,73,41,67,35,99,11,75,43,114,19,83,51,68,36,100,20,84,52,192,160,136,200,168,560,592,608,663,679,688,711,720,736,770,1139,1265,1266,1387,1394,1395,1396,1007] 15138767376) (B 13725995008 254 4882 [134] (S [40,24,56,33,17,49,9,41,25,72,104,65,97,73,160,144,308,168,152,184,132,36,164,20,148,52,180,12,140,44,172,28,156,60,276,420,292,112,240,68,196,100,228,84,212,116,560,608,688,1337,1385,1007] 28040119056) (S [24,18,10,26,17,9,25,3,19,20,12,28,6,22,148,164,112,68,36,100,84,52,192,160,404,276,144,420,292,324,240,368,196,228,212,180,116,560] 36341891856)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_62 : checkCert 9 4 512 511 [120,15] [(13725995008,[4609,257]),(4581294080,[33,34,2,3])] c_9_4_62 = true := by decide +kernel
private def c_9_4_60 : Cert := B 13725995008 228 4609 [] c_9_4_61 c_9_4_62
private lemma h_9_4_60 : checkCert 9 4 512 511 [120,15] [(13725995008,[257]),(4581294080,[33,34,2,3])] c_9_4_60 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_61 h_9_4_62
private def c_9_4_58 : Cert := B 13725995008 20 257 [] c_9_4_59 c_9_4_60
private lemma h_9_4_58 : checkCert 9 4 512 511 [120,15] [(4581294080,[33,34,2,3])] c_9_4_58 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_4_59 h_9_4_60
private def c_9_4_63 : Cert := (B 4581294080 22 18 [] (B 13743816976 36 4112 [] (S [88,153,18,82,10,145,26,90,202,81,9,146,194,89,3,152,19,11,75,27,280,328,200,296,96,40,168,104,56,312,160,360,48,392,232,216,184,120,536,577,584,592,648,776,950,1243,1496,1512] 36326105616) (B 13743816976 72 4097 [94] (B 18341896464 510 1249568 [416,438,488,431] (S [36,20,49,5,21,9,529,545,549,553,560,567,621,641,814,1205] 36343861761) (S [132,130,6,134,262,5,258,3,260,136,40,168,296,161,9,36,164,20,545,560,656,672,694,695,703,800,896,927,1415,1449,1460,688,912,959,975,944] 36091220496)) (B 13743816976 96 8192 [118,111] (B 18307219728 188 69905 [] (S [192,136,72,200,129,65,193,9,320,68,66,5,130,3,132,332,80,152,88,216,196,20,148,84,212,12,204,28,92,328,536,585,652,735,912,1481,720] 23677268496) (S [10,26,9,34,3,19,11,40,129,33,136,257,264,160,288,48,56,18,50,145,49,162,57,152,43,168,184,130,146,178,305,401,170,154,58,161,177,306,169,418,153,258,312,408,163,147,51,27,298,529,536,553,703,798,831,912,926,1083,1195,1323,1449,688,816] 26442216816)) (B 13743816976 24 257 [] (B 18325119248 248 200960 [224,246,239] (S [96,68,36,100,66,34,98,6,70,38,102,65,33,97,5,290,322,101,3,292,324,99,7,71,39,192,132,196,130,194,134,198,129,193,386,197,388,195,135,863,927,1383,1479,991] 32285872656) (S [40,36,12,66,34,10,68,6,38,14,130,132,72,70,96,100,98,102,65,33,97,5,162,194,3,164,196,71,39,82,50,84,52,258,260,80,48,136,134,160,144,146,148,192,198,166,200,168,104,228,204,172,108,320,384,574,606,670,736,864,928,960,1134,1198,1230,1255,1266,1268,1326,1358,1394,1396,1422,1458,1460,1490,1492,1508,1510,1512] 35288929296)) (B 13743816976 144 4352 [159,137] (S [40,36,12,130,34,10,132,6,38,14,72,68,66,70,96,104,100,288,320,290,322,108,98,292,324,106,102,136,140,138,134,192,160,264,48,80,574,606,623,752,754,756,798,944,946,948,976,978,980,982,1198,1230,1388,1390,1422,1512] 36342878736) (S [40,36,12,66,34,10,68,6,38,14,130,132,72,70,96,104,65,33,97,9,160,192,80,48,98,18,100,20,258,260,288,320,136,134,168,129,161,384,144,162,164,200,193,194,196,264,24,28,284,232,152,88,216,56,184,120,228,148,84,212,52,180,116,204,172,108,272,156,92,60,280,574,606,639,670,703,735,798,1134,1198,1230,1257,1266,1268,1326,1358,1385,1394,1396,1422,1449,1458,1460,1481,1490,1492,1512,624,688,720,767,895,959,991,752,880,944,976] 36295692816)))))) (B 4581294080 20 17 [] (S [10,42,74,9,3,12,6,36,138,104,98,106,170,202,73,41,67,35,11,44,14,68,76,266,137,140,200,194,330,394,201,131,139,75,168,232,162,24,280,144,80,296,48,328,392,152,88,216,56,184,120,546,552,574,578,584,606,608,630,636,638,642,648,670,672,700,702,704,732,734,758,764,776,798,1131,1134,1198,1227,1230,1258,1259,1326,1358,1419,1422,1483,1512,1514,735,927,991] 36312404496) (B 4581294080 96 32 [111] (S [20,18,6,22,17,5,21,3,19,7,24,12,28,10,26,14,36,34,38,33,37,35,40,44,42,68,66,70,65,69,67,72,76,74,136,132,140,130,138,134,262,148,146,263,150,129,133,149,131,147,135,23,270,156,154,142,30,39,192,200,196,630,742,870,1079,1086,1111,1118,1175,1191,1198,1223,1230,1319,1326,1351,1358,1422,1430,1431,1438] 15135625536) (S [20,18,6,22,17,5,21,3,19,7,24,12,28,10,26,14,36,34,38,33,37,35,40,44,42,68,66,70,65,69,67,72,76,74,132,130,134,129,133,131,136,140,138,48,39,23,135,100,84,52,98,82,50,102,86,54,97,81,49,101,85,53,99,83,51,71,192,160,96,144,80,263,196,164,228,148,212,180,116,259,194,162,226,146,210,178,114,261,198,166,273,150,289,321,385,257,193,161,225,145,209,177,113,262,197,165,274,149,290,322,386,258,195,163,276,147,292,324,388,260,272,288,320,384,278,294,326,390,270,200,168,104,152,88,56,266,204,172,108,156,92,60,268,202,170,106,154,90,58,280,296,328,392,264,142,78,46,30,1079,1086,1111,1118,1127,1134,1175,1182,1191,1198,1223,1230,1303,1310,1319,1326,1351,1358,1415,1422] 15152337216))))
set_option maxHeartbeats 4000000 in
private lemma h_9_4_63 : checkCert 9 4 512 511 [15] [(4581294080,[49,33,34,2,3])] c_9_4_63 = true := by decide +kernel
private def c_9_4_57 : Cert := B 4581294080 120 49 [] c_9_4_58 c_9_4_63
private lemma h_9_4_57 : checkCert 9 4 512 511 [15] [(4581294080,[33,34,2,3])] c_9_4_57 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_58 h_9_4_63
private def c_9_4_51 : Cert := B 4581294080 56 33 [] c_9_4_52 c_9_4_57
private lemma h_9_4_51 : checkCert 9 4 512 511 [15] [(4581294080,[34,2,3])] c_9_4_51 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_52 h_9_4_57
private def c_9_4_1 : Cert := B 4581294080 60 34 [] c_9_4_2 c_9_4_51
private lemma h_9_4_1 : checkCert 9 4 512 511 [15] [(4581294080,[2,3])] c_9_4_1 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_4_2 h_9_4_51
private lemma hcert_9_4 : checkCert 9 4 (2 ^ 9) (2 ^ 9 - 1) [2 ^ 4 - 1] (initExcOrb 9 4) c_9_4_1 = true :=
  h_9_4_1

private def c_9_5_4 : Cert := (B 31763669008 118 1118225 [68,198] (B 36344967696 418 4564451344 [486,288,356,488,319,269,399] (S [] 36275578176) (B 36344967696 482 4581228560 [352,383,315,265,333,263,463,395] (S [597,1004] 15124021536) (B 36344967696 253 286331137 [185,53,133,183] (B 36344967696 264 4294971392 [447,397,317,462,332,382,394,314,262,416,484] (S [545] 35775783696) (B 36344967696 296 4296019968 [429,494,364,426,294] (S [] 28038218256) (S [800] 35255697936))) (S [] 34719810096)))) (B 31763669008 372 269553665 [502,452] (B 36344967696 80 16842752 [422,292,170,210,40,492] (S [991] 18631569696) (B 36344967696 288 4296015872 [214,84,488,418,319,269,399] (S [637] 35205248016) (S [637] 35775783696))) (B 31763669008 320 269484032 [450,370,351] (B 31763669008 416 285278208 [447,317,397] (S [662,694] 14351106336) (S [] 32297595936)) (B 31763669008 352 269549568 [482,383,333,263,463] (B 31763669008 388 285212673 [75,438,508,308,156] (S [] 18103014786) (B 31763669008 420 285278209 [] (S [772,780] 27784270896) (S [] 23742263616))) (B 31763669008 374 269553681 [324,454] (B 36344967696 496 4581294080 [] (S [608,719,861] 30168727941) (B 36344967696 487 4581228817 [33,163,357,233] (S [] 18663023376) (S [895] 14081753376))) (B 31763669008 382 269553937 [332,262,462] (B 36344967696 495 4581232913 [33,233,163,295,365] (S [557,848] 23489561376) (S [608] 19149194016)) (B 31763669008 510 286331153 [310,260,380,460,390] (S [] 36058436466) (S [637] 36058567536))))))))
private lemma h_9_5_4 : checkCert 9 5 512 511 [200,250,130,50,120,31] [(4581228544,[2,3,4])] c_9_5_4 = true := by decide +kernel
private def c_9_5_6 : Cert := (B 31763669008 132 16777217 [182,252] (B 36344967696 70 16777488 [] (B 36344967696 420 4564451584 [288,358,319,269,495,137,207,75,425,363,187] (S [] 26698088976) (B 36344967696 386 4563402768 [506,280,456,350,412] (S [] 22674809616) (B 36344967696 502 4581294352 [432,320,370,276,452,351,75,281,413,507,207,137,187,457,387] (S [] 23743316496) (B 36344967696 383 4312862993 [313,333,263,352,484,445] (S [631,759,1010,1018,577,627] 27737469456) (S [800,890] 32235660336))))) (B 36344967696 448 4580179968 [498,479,347,272,75,207,404] (S [577,584,588,709,716,787,794,826] 27164678016) (B 36344967696 454 4580180240 [322] (B 36344967696 152 268505088 [474,100] (S [615,751,763,784] 36058575216) (B 36344967696 472 4580249600 [] (S [635,763] 36025028871) (S [894,895,1018] 22669591056))) (B 36344967696 502 4581294352 [320,370,276,452,351,75,207] (S [] 23646839616) (S [635,890] 36340651056))))) (B 31763669008 260 268435457 [486,310,380] (B 36344967696 100 17826048 [280,386,506,456] (S [666] 27181267056) (B 36344967696 244 286327040 [] (S [704,755,759,761,762,765,792,705] 5173176096) (S [704,762] 36341891856))) (B 31763669008 388 285212673 [438,508] (B 36344967696 110 17830160 [] (B 36344967696 402 4563468304 [36,74,472,462] (S [557,776] 27787604256) (B 36344967696 244 286327040 [264,490,314] (S [612] 27186959136) (S [639] 34750161456))) (B 36344967696 362 4312797200 [] (B 36344967696 503 4581294353 [65,115,277,453] (S [672,763,863,586,648,800,865] 36026401056) (S [767,1007,781,831,800] 15138582816)) (B 36344967696 366 4312797456 [] (S [608,704,763,767,1007,781] 30083875926) (B 36344967696 490 4581232656 [264,244,314] (S [608,763,1019,643] 27181389936) (B 36344967696 383 4312862993 [333,263,352,156] (S [] 35271426336) (S [638] 32234680896)))))) (B 31763669008 452 286261249 [502,276] (B 36344967696 384 4563402752 [118,68,434,504,415,139,207] (S [552,635,637,585] 5675124336) (B 36344967696 458 4580184080 [] (S [584,638,763,1019] 22585706241) (B 36344967696 490 4581232656 [264,314] (B 36344967696 383 4312862993 [69,119,107,333,263,352,138,150,414,207] (S [720] 22674813456) (S [] 30979473936)) (S [584,635,638,890,585] 21869507136)))) (B 31763669008 236 17891585 [] (B 36344967696 420 4564451584 [] (B 36344967696 320 4311744512 [370,351] (S [548,652,694,702,765,773,1005,1014,585,645,695] 14618739216) (S [608,652,672,758,762,1020,708,712,784,1010,552,592] 36090233616)) (B 36344967696 500 4581294336 [] (B 36344967696 320 4311744512 [180,370,351] (S [635,652,702,755,1006,585,780] 34964985456) (B 36344967696 454 4580180240 [] (B 36344967696 348 4311814400 [] (B 36344967696 456 4580184064 [506,280,386,68,432,168,118,338,74] (S [765,959,1007,645,781,831,800,868] 36025356816) (S [704,762,1006,712] 32316400656)) (S [578,608,652,672,704,763,765,774,890,894,645] 36023064336)) (S [608,638,652,762,766,588,672,712] 36088992816))) (S [584,638,758,588,708,552] 35019702576))) (B 31763669008 484 286326785 [] (B 36344967696 384 4563402752 [100,434,504,415] (B 36344967696 332 4311748864 [382,282,262,153,133,183,253] (S [577,627,1011,785] 36058899216) (S [622,638,759,1006] 34953589776)) (B 36344967696 386 4563402768 [506,280,456] (S [580] 27149809776) (B 36344967696 416 4564451328 [68,447,118,397] (S [583,763,766,899,643] 14051340576) (B 36344967696 490 4581232656 [264,314] (S [580,864,895,960,581] 36295746576) (S [638,758,999,708,773] 6313882176))))) (B 31763669008 40 65792 [80] (B 31763669008 454 286261265 [494,268,348,318,278] (S [855,895] 30442603296) (B 31763669008 190 16847121 [150,140,220] (S [1003,1010,1014,1022,777,927,960,896] 27233100816) (B 31763669008 510 286331153 [430,470,284,460,390] (S [595,598,635,638,721,977] 10860507201) (S [766,1010] 36088992816)))) (B 31763669008 492 286327041 [] (B 36344967696 278 4295033104 [] (B 36344967696 506 4581298192 [280,456,386,36,422,316] (S [584,635,704,982,585] 31544721936) (S [635,638,766,784,950,585,588,672,716,863,832] 32297599776)) (B 36344967696 382 4312862992 [332,262,160,422,66,191,316,141,207] (S [] 6214407216) (S [755,780,1014] 34964985456))) (B 31763669008 494 286327057 [268,318] (B 36344967696 272 4295032832 [46,498,448,479,207,211] (S [548] 9756174096) (B 36344967696 160 269484032 [428,334,66,191,141,207] (S [] 26701283856) (B 36344967696 434 4564516880 [384,110,504,415,147] (S [577,845,895] 31244948256) (S [896] 34483810596)))) (B 31763669008 510 286331153 [284,460,390] (S [755] 34483810626) (S [758] 35020681536)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_6 : checkCert 9 5 512 511 [226,50,120,31] [(27468701712,[16777232]),(4581228544,[2,3,4])] c_9_5_6 = true := by decide +kernel
private def c_9_5_7 : Cert := (B 27468701712 110 1114385 [] (B 32050000400 384 536870912 [494,434,504,415] (B 32050000400 194 285212688 [300] (S [] 34953589776) (B 32050000400 170 269488144 [324,374] (S [785] 31545762576) (B 32050000400 40 1052672 [464,454,424,70,80] (B 32050000400 255 286331153 [175,185,215,145,205,135,224,280,270,350] (S [] 27954272016) (S [652,702,864] 36058894896)) (B 32050000400 450 553648144 [44,66,428] (B 32050000400 187 269553681 [137,203,278] (S [637,781,1021] 31231189776) (S [708,758] 27958526736)) (B 32050000400 255 286331153 [145,205,135,224,280,270] (S [556,580] 26444395536) (S [652] 36089181216)))))) (B 32050000400 84 16843008 [] (B 32050000400 144 268500992 [254,170,204,134] (B 36344967696 260 4294967552 [430,404,310,380,296,440] (S [1010,960] 23492702736) (B 36344967696 422 4564451600 [288,492,432,372,319,269,413] (S [578,840,847] 23161418256) (B 36344967696 482 4581228560 [] (S [800] 19433730576) (B 36344967696 486 4581228816 [352,496,383,299,273,333,263,407,477,443,393] (S [] 22404416016) (B 36344967696 454 4580180240 [320,490,464,370,351,267,411] (S [727,808] 31008842256) (S [635,864,895,950,1010,585,845,960] 21880071216)))))) (B 32050000400 244 286327040 [160,191,141] (B 36344967696 508 4581298432 [348,264,424,388,438,314,278] (S [578,1007] 31231193376) (S [578,762] 35776770561)) (B 32050000400 400 536936448 [510,426,460,390] (B 32050000400 192 285212672 [268,318,242,223,139] (S [] 31545766401) (B 32050000400 188 269553920 [322] (S [983] 23223288321) (B 32050000400 44 1052928 [466,444,66] (B 32050000400 221 285282561 [137,203,187] (B 36344967696 381 4312862977 [337,297,261,327,311,363] (S [] 35525112321) (S [] 31545766401)) (S [672,703] 23727649281)) (B 32050000400 45 1052929 [445] (B 32050000400 221 285282561 [137,308,187,202] (S [608,726,808] 31545766401) (S [608,680] 35823956481)) (B 32050000400 189 269553921 [] (S [608,641] 35541824001) (S [608,672,703] 28005839361)))))) (B 32050000400 432 537985024 [] (B 32050000400 132 268435712 [182,252,168] (S [578,890,953,1010,1014,785] 32317448976) (B 32050000400 242 286326800 [192,223,139] (S [589,892,947,1020,1021,1022,780] 26076207216) (B 32050000400 251 286330897 [201,131,215] (S [354,418,200,104,232,130,424,194,34,162,98,226,10,138,202,42,106,552,586,595,608,672,680,682,704,736,1022,548] 19351811616) (B 32050000400 255 286331153 [171,145,205,135,224] (S [950,1009,1011,1014,577,579] 27958526736) (S [639,950] 35018658096))))) (B 32050000400 496 554762240 [] (B 32050000400 66 16777232 [44] (S [639,672,700,736,758,764,956,1014] 36090172176) (S [736,1014] 36324131616)) (B 32050000400 252 286331136 [168,132,182] (B 36344967696 506 4581298192 [338,456,386,470] (S [578,653] 28039262736) (S [751] 36327069216)) (B 32050000400 253 286331137 [169,133,183] (B 36344967696 464 4580245504 [] (S [565,704,712] 35457950496) (B 36344967696 506 4581298192 [456,386,470] (S [586] 35525112336) (S [565,712] 35541823776))) (B 32050000400 255 286331153 [171,145,205,135,224] (B 36344967696 418 4564451344 [502,278,452] (S [773,997,545] 23697171216) (S [800] 19450102371)) (B 32050000400 500 554762496 [416,447,397] (S [552,584,608,645,695,890,894,1018,810] 23144637441) (B 32050000400 508 554766592 [424,388,438] (B 32050000400 320 285212672 [188,370,351,267] (S [909] 27787604256) (S [648,672,692,732,800] 36026401056)) (B 32050000400 509 554766593 [425,389,439] (B 32050000400 242 286326800 [192,317,223,139] (S [557,721,725,769] 31247905296) (S [552,553,693,840] 13244056176)) (S [639] 36311540481)))))))))))) (B 32050000400 386 536870928 [506,456] (B 32050000400 244 286327040 [] (B 36344967696 36 1048832 [208,492,422,74,432,298] (S [792,923] 27691139856) (S [736] 22120252176)) (B 32050000400 432 537985024 [74,36,492,422] (B 32050000400 320 285212672 [172,356,136,186,370,351,277,413] (S [] 27187638576) (B 32050000400 190 269553936 [154,140,352,383,347,309,273,333,263,413] (S [754] 23427822096) (S [664,794,736] 36092326416))) (B 32050000400 192 285212672 [264,314,242,223] (S [586,548,812] 19414787856) (B 32050000400 66 16777232 [440,44,430] (S [672,703] 23122703376) (B 32050000400 246 286327056 [196] (S [552,586] 36343980816) (B 32050000400 255 286331153 [145,205,135,224,282] (S [586,731] 22115993616) (S [586,608,612] 36340835376))))))) (B 32050000400 418 537919504 [] (B 32050000400 192 285212672 [242,223] (B 36344967696 500 4581294336 [308] (B 36344967696 352 4312793088 [148,383,75,273,333,263,455,465] (S [80,72,24,88,68,20,84,12,274,28,92,66,18,82,10,74,26,90,6,280,22,14,78,30,581,631,776] 23492702736) (S [635,645,724,890,585] 14635266336)) (S [950,900] 36327269136)) (B 32050000400 260 268435712 [310,380] (S [584,635,639,585,589] 30423921156) (B 32050000400 224 286261248 [255,145,205,135] (S [580,890,950,998,774,894,900,784] 9504638736) (B 32050000400 448 553648128 [498,479,80,399,40,488,70,409] (S [] 36262192176) (B 32050000400 484 554696960 [] (B 32050000400 254 286331152 [144,204,134] (S [548,584,586,890] 14637416976) (S [1010] 36327269136)) (B 32050000400 251 286330897 [201,131] (S [580,584,588,950,1014] 10609824576) (S [580,584,588,950,1014] 10861482816))))))) (B 32050000400 482 554696720 [] (B 32050000400 132 268435712 [182,252] (S [608,635,639] 34751013636) (B 32050000400 196 285212928 [246] (B 36344967696 432 4564516864 [] (S [552,578,1018,586] 36343980816) (S [] 35776770576)) (B 32050000400 228 286261504 [] (B 36344967696 402 4563468304 [] (S [580,588,704,766,960,548,950] 23222228016) (S [580,639,766] 34702975776)) (B 32050000400 388 536871168 [438,508] (B 32050000400 244 286327040 [264,314] (S [578,612,672,556] 28039262496) (B 32050000400 402 536936464 [36,472,74,462] (S [648,736] 36092326176) (S [639,736] 34750161456))) (B 32050000400 251 286330897 [201,131] (B 36344967696 382 4312862992 [272,332,262,463,403,473] (S [] 19149631776) (S [864,1014] 30742483776)) (B 32050000400 254 286331152 [144,204,134] (S [] 19418001696) (S [736,1014] 35020673856))))))) (B 32050000400 246 286327056 [196] (B 36344967696 160 269484032 [86,191,141] (B 36344967696 496 4581294080 [336,477,281,441] (S [657] 35759014416) (B 36344967696 510 4581298448 [424,350,314,264,400,460,390] (S [] 35776770561) (S [] 35775787536))) (B 36344967696 510 4581298448 [314,264,400,460,390] (S [639] 35823956481) (S [552] 34719810336))) (B 32050000400 254 286331152 [144,204,134] (B 36344967696 486 4581228816 [352,496,383,273,333,263,407,477] (S [772] 14618727456) (S [864] 32234677296)) (B 32050000400 255 286331153 [145,205,135,224] (B 36344967696 502 4581294352 [278,452] (B 36344967696 40 1052672 [492,318,175,185,215,70,80,422,432,268,348,413] (S [] 22689559056) (S [635,644,694,754,772] 5190993696)) (S [774] 32234677296)) (B 32050000400 486 554696976 [] (B 32050000400 160 269484032 [326,191,141] (S [578,646,762,847,862,890,900,840] 19417756176) (B 32050000400 253 286331137 [133,183] (S [565] 19349857056) (S [644] 34751263296))) (B 32050000400 502 554762512 [452] (B 32050000400 432 537985024 [70,40,492,80,422] (S [762] 35289121296) (B 32050000400 252 286331136 [132,320,370,182,351] (S [556,612,664,788,587] 23697175056) (B 32050000400 472 553717760 [] (B 32050000400 490 554700816 [] (S [20,130,18,146,6,22,17,5,274,21,258,3,19,7,23,24,12,28,10,26,14,30,608,644,646,647,648,656,657,660,712,736,772,774,776,784,788,790,864,662] 23144637456) (S [20,130,18,146,6,22,17,5,274,21,258,3,19,7,23,582,608,612,644,646,647,656,657,660,694,736,772,788,790,864,662] 22389658656)) (B 32050000400 488 554700800 [] (S [552,584,890,840] 36327269136) (S [20,130,18,146,6,22,17,5,274,21,258,3,19,7,23,582,608,644,646,647,656,657,660,694,736,772,788,790,864,890,662] 22389670416))))) (B 32050000400 510 554766608 [400,460,390] (B 32050000400 192 285212672 [268,318,242,223] (S [593] 31545766401) (B 32050000400 188 269553920 [322] (S [24,88,20,84,12,146,28,92,66,18,10,74,26,90,6,70,22,14,78,30,145,156,17,9,148,25,89,5,152,21,13,144,29,552,580,584,592,648,652,703,1246] 23727649281) (B 32050000400 40 1052672 [430,440,470,70,80] (S [595,635,863,977,585] 8660743761) (S [24,88,20,84,12,146,28,92,18,10,148,26,90,6,152,22,14,78,30,274,82,276,280,145,17,9,25,89,5,21,13,144,29,580,584,592,648,652,668,776,796,1246,1374,672,703] 23727649281)))) (S [] 36261209136)))))))))))) (B 27468701712 234 17891600 [] (B 31763669008 384 285212672 [434,504,415] (B 31763669008 80 1052672 [424,464,40,194] (B 31763669008 100 1114113 [484] (S [734] 35524124976) (B 31763669008 372 269553665 [292,486,102] (S [638] 35556565776) (S [558,638,731,766,942,1014] 35519870736))) (B 31763669008 336 269488128 [168,66,450] (S [630,763] 9689196336) (B 31763669008 190 16847121 [140,275] (S [80,277,24,88,281,20,12,76,28,92,17,268,9,25,89,5,21,264,13,272,29,552,635,637,662,736,763,767,777,792,891,895,1022,577,585,643] 25828673361) (S [12,34,10,42,6,38,14,129,9,5,13,130,3,35,11,132,7,136,15,552,608,635,638,650,763,766,1019,1022,643,646,785,788,651,654] 36043166496)))) (B 31763669008 386 285212688 [506,272,456] (B 31763669008 118 1118225 [68,340,454] (S [767,923,649] 27179169666) (B 31763669008 190 16847121 [140,412] (S [80,24,88,18,82,10,26,90,17,138,9,146,25,89,3,152,19,136,11,144,577,578,584,672,704,735,923,586] 23153620866) (S [926] 27181266816))) (B 31763669008 418 285278224 [] (B 31763669008 278 268439569 [] (S [584,635,639,763,800,831,585,589,713,991,1003,1007,960,1010,592,552,830] 31511884416) (B 31763669008 168 16843008 [66] (S [638,639,942,943,950,951,1010,588,589,774,775,894,895,900,901,1006,1007,772,773] 6283408416) (B 31763669008 440 285282560 [] (B 31763669008 484 286326785 [] (B 36344967696 498 4581294096 [80,448,36,479,40,488,400,194,116,399,285,230,304,79,436,98,132,383,136,263,252,352,343,172,216,186,267,347,212,182,303,333,146] (C [] 484) (S [578,736,772,1007,773] 14618738976)) (B 31763669008 502 286330897 [84,452] (S [] 35289121296) (B 31763669008 498 286330896 [80,448,479,40,488,400,194,399,285,304,79,98,383,136,263,352,343,216,186,303,333,146] (C [] 440) (S [578,638,950,588,900,1006,1020,580] 10860500016)))) (S [638,639,1018,588,589,1006,1007,772,773] 26698334496)))) (B 31763669008 366 269549841 [] (B 36344967696 66 16777232 [300,168] (B 36344967696 498 4581294096 [432,448,479,413] (S [656,685,700,703,722,766,1017,653,849] 19418001936) (B 36344967696 510 4581298448 [342,210,444,144,276,460,390] (S [] 31814136321) (S [] 27941749536))) (B 36344967696 288 4296015872 [78,319,269] (S [635,785] 32234680386) (B 36344967696 74 16781328 [292,160,191,141] (S [821,948,950,1018] 31731499536) (B 36344967696 416 4564451328 [447,397] (B 36344967696 496 4581294080 [80,477,40,407,326,194] (S [731,772,651] 31734448656) (S [] 36311536416)) (B 36344967696 510 4581298448 [144,276,460,390] (S [] 36324131586) (S [] 32297595936)))))) (B 31763669008 382 269553937 [332,262] (B 36344967696 498 4581294096 [448,479,217,147] (S [608,784] 35775787266) (B 36344967696 503 4581294353 [241,453] (B 36344967696 450 4580179984 [53] (S [545,548,578,586,672,884] 18027472656) (S [] 6314869296)) (S [584] 14870385696))) (B 31763669008 494 286327057 [260,310,380] (B 36344967696 496 4581294080 [] (S [635,775] 32234680386) (B 36344967696 207 285217041 [] (S [584,705,706,965,991] 14051340816) (S [864] 35524129296))) (B 31763669008 510 286331153 [276,460,390] (S [635] 32234680386) (B 31763669008 383 269553938 [333,263,352] (B 31763669008 144 16781312 [496,407,477] (S [638,769,819,588] 34719810336) (B 31763669008 400 285216768 [] (S [638,769,819] 23138142321) (B 31763669008 402 285216784 [] (B 31763669008 462 286261521 [] (S [588,638] 23206171776) (B 31763669008 476 286265601 [] (S [588,784] 9519319056) (S [638,769,819,1018,588] 21869507136))) (S [638,769,819,1018,784] 19194536736)))) (S [638] 32234680896))))))))) (B 27468701712 384 33554432 [434,504,415] (B 27468701712 236 17891585 [] (B 36344967696 221 285282561 [] (S [608,653,1021,785] 35775783696) (S [] 34719806496)) (B 27468701712 224 17891328 [280,255,135,205] (B 31763669008 502 286330897 [278,68,118,452,137,187,348] (S [590] 18631243536) (S [] 15138386976)) (B 27468701712 238 17891601 [] (S [584,588,608,767] 23726596356) (B 27468701712 254 17895697 [204,134,281] (S [608] 19417994016) (B 27468701712 253 17895682 [133,282,183] (S [609,638] 36055761696) (S [638] 34751263296)))))) (B 27468701712 386 33554448 [506,456] (B 27468701712 142 16777489 [] (B 36344967696 188 269553920 [] (B 36344967696 432 4564516864 [74] (S [608,656,672,927,957] 26614002816) (S [608,832,974] 36324127296)) (S [644,703,767,784,864,895,911] 27233821056)) (B 27468701712 150 16781329 [] (B 36344967696 160 269484032 [346,191,41,141,427,267] (C [] 267) (B 36344967696 432 4564516864 [74] (S [545,656,695,767,800,864,926,927,736,776,777] 30602921046) (S [767] 27234144816))) (B 27468701712 288 16842752 [218,319,269] (B 31763669008 412 285217025 [] (S [656,720] 26935308816) (S [720] 23160435216)) (B 27468701712 352 17891328 [154,383,333,263] (B 31763669008 432 285282304 [74,309] (S [545,1001] 27187615536) (S [656] 27234144816)) (B 27468701712 432 33624064 [74] (B 27468701712 132 16777217 [206,182,252] (S [792,794,998] 27150222096) (B 27468701712 276 16781313 [350] (S [592,715] 23224324656) (S [] 23137962096))) (S [] 27250856496)))))) (B 27468701712 418 33619984 [] (B 27468701712 260 16777217 [310,380] (S [584,635,639,585,589] 30423921156) (B 27468701712 224 17891328 [255,205,135] (B 31763669008 428 285278465 [] (S [780,800,950,954,1010,1018,592,900] 27786560016) (B 31763669008 264 268435712 [399,488,314] (B 31763669008 36 65537 [300,219] (S [691,897] 26643289986) (B 31763669008 454 286261265 [] (S [580,588,630,754,900] 32314307616) (B 31763669008 486 286326801 [262,68,382,332,137,187,118] (S [] 18663023376) (S [742,756] 18562119696)))) (B 31763669008 492 286327041 [268,318] (S [1010] 18875647776) (S [588,890,943] 26715038016)))) (B 27468701712 484 34668545 [] (B 32050000400 382 286331152 [332,262] (B 36344967696 144 268500992 [406,476] (S [580,596,999,581] 14904803856) (S [580,584,630] 19149631776)) (B 32050000400 489 554700801 [] (S [585,649,800,890,1006,1018,713,840,968] 36322755426) (S [947,1006] 5405825136))) (B 27468701712 74 1048848 [] (B 27468701712 192 17825792 [242,223,149] (S [822] 14635266336) (B 27468701712 251 17895697 [177,201,131] (S [951,901] 9462834561) (B 27468701712 486 34668561 [68,118] (S [589] 36340839456) (B 27468701712 502 34672657 [84,452] (S [] 36340839456) (B 27468701712 498 34672656 [80,448,479,40,488,399,405,445] (C [136,132,12,130,10,138,6,14,257,129,9,5,266,13,258,3,11,260,7,264,15,643,646,771,774] 399) (S [592] 36340839456)))))) (B 27468701712 488 34668800 [] (B 27468701712 66 1048592 [] (B 27468701712 84 1052673 [502,436,452] (S [981] 9715411056) (B 27468701712 251 17895697 [185,201,131] (S [595,950,1014,1021,1022] 26448573456) (S [552,947,897] 9468143376))) (B 27468701712 251 17895697 [201,131] (S [] 9715472256) (B 27468701712 486 34668561 [68,118] (S [648,767,649] 10845766416) (S [950] 10860499776)))) (B 27468701712 251 17895697 [201,131] (S [584,800] 9684014976) (B 27468701712 492 34668801 [] (S [588,635,716,947,585] 9684015216) (S [584,638,950,588] 10860507456)))))))) (B 27468701712 482 34668560 [] (B 27468701712 46 65809 [] (B 32050000400 260 268435712 [310,380] (S [736,762,1007,1018] 36342927426) (B 32050000400 388 536871168 [438,508] (S [548,552] 23161410096) (B 32050000400 251 286330897 [201,131] (B 36344967696 492 4581232896 [] (S [548,552,584,592,638,672,804,844,890,894,588,840] 14068052496) (S [960,1014] 10609832256)) (B 32050000400 492 554701056 [] (B 32050000400 160 269484032 [332,322,191,382,145,141,463,467,477,60,336,262,201,407,422,131,496,276,251,106,436,91] (C [] 46) (S [552,584,592,638,588] 10860511536)) (S [960,1014] 10861490496))))) (B 27468701712 40 65792 [80] (B 27468701712 198 17825809 [238] (S [976] 15123038496) (B 27468701712 102 1114129 [] (B 32050000400 239 286265617 [137,199,217,187,147] (S [644,850,890,976] 35271426336) (S [722,762,976,1006,1014,1018,1022,904] 19448353026)) (B 27468701712 246 17895441 [166,196,236] (S [850,890,976,980,1018] 36028367376) (B 27468701712 254 17895697 [174,214,204,134] (S [833,967,976] 19418001696) (S [598,736] 36340651056))))) (B 27468701712 238 17891601 [] (B 36344967696 382 4312862992 [332,262] (S [584,608,644,672] 36043166256) (S [864,890,1018] 32316396096)) (B 27468701712 254 17895697 [204,134] (S [864,890] 32316396096) (S [736,762,1018] 36342927936))))) (B 27468701712 238 17891601 [] (B 36344967696 382 4312862992 [332,262] (B 36344967696 192 285212672 [454,46,242,223,336] (S [643,979] 23410657296) (B 36344967696 498 4581294096 [448,479,217,147] (S [592,854,552] 6266696736) (B 36344967696 447 4564521233 [185,397,416] (S [578,584,608] 18662781456) (S [584] 27734327856)))) (B 36344967696 383 4312862993 [333,263,352] (B 36344967696 144 268500992 [496,407,477] (S [588] 23695946256) (B 36344967696 400 4563468288 [] (S [] 23138142321) (B 36344967696 402 4563468304 [] (B 36344967696 136 268439552 [488,399,102,186,281] (S [581,635,772,822,884,958,983] 36092326416) (B 36344967696 192 285212672 [455,46,242,223,337] (S [548,581,631,776,950,900] 18648281616) (S [584,635,772] 14869955616))) (S [] 19194536736)))) (B 36344967696 510 4581298448 [272,460,390] (B 36344967696 192 285212672 [268,464,318,46,242,223] (S [] 32298460161) (B 36344967696 44 1052928 [316,466,194] (S [644] 32297599746) (B 36344967696 208 285278208 [302] (S [891] 34380871221) (B 36344967696 45 1052929 [317] (S [703,754] 23458972161) (B 36344967696 188 269553920 [322] (S [558,639,754,831,589] 23427822081) (B 36344967696 189 269553921 [] (S [639,672] 35823956481) (B 36344967696 191 269553937 [141,160,432,350,78,413] (S [553,660,777,897] 10578379521) (S [558,653,754,831] 23160431361)))))))) (S [] 32234680896)))) (B 27468701712 254 17895697 [204,134] (B 36344967696 490 4581232656 [] (B 36344967696 320 4311744512 [170,454,370,351,84,267] (S [635,656,695,585] 14351106336) (B 36344967696 447 4564521233 [313,397,416,74,180,267] (S [545,648,679,695,698,580] 10575426576) (S [584] 28002697776))) (B 36344967696 383 4312862993 [333,263,352,486] (S [580,584,630,635,648,772] 14618727456) (S [] 32234680896))) (B 27468701712 494 34668817 [] (B 32050000400 160 269484032 [334,191,141] (S [588,678,840] 32297595936) (B 32050000400 66 16777232 [428] (B 32050000400 255 286331153 [189,205,135,224,270] (S [772] 31813091856) (S [635,644,652,890,900,840] 36323869536)) (B 32050000400 74 16781328 [420] (B 32050000400 320 285212672 [174,370,351,277] (S [648,680] 14621688336) (B 32050000400 448 553648128 [46,498,479,405] (S [270,24,20,266,12,274,28,258,130,18,146,10,138,26,6,22,14,142,30,644,646,713,772,774,790,841,662,1438,577] 35556569616) (B 32050000400 450 553648144 [44] (B 32050000400 255 286331153 [211,181,205,135,224,270] (S [577,635,742] 27973329936) (S [] 36324131616)) (S [644,652] 28036113456)))) (B 32050000400 416 537919488 [78,447,397] (S [635] 36261212226) (B 32050000400 255 286331153 [205,135,224,270] (S [588,840] 32297595936) (S [588] 36324127776)))))) (B 27468701712 255 17895698 [205,135,224] (B 31763669008 490 286327056 [266] (B 31763669008 36 65537 [302,219] (S [641] 18523579266) (B 31763669008 68 1048577 [334,137,187,118] (S [552,907,946] 18631193136) (B 31763669008 508 286331137 [284,388,438] (S [648,698,944] 30425757216) (S [638,641,691] 18562119696)))) (S [638,641,691] 32234680896)) (B 27468701712 510 34672913 [460,390] (S [635] 36261212226) (B 27468701712 490 34668816 [] (B 27468701712 160 16842752 [330,191,141] (S [682,832] 32297599776) (B 27468701712 194 17825808 [296] (S [] 35822911776) (B 27468701712 118 1118225 [68] (B 32050000400 416 537919488 [484,74,447,397] (S [643,820,651] 18659832336) (C [192,160,96,354,72,290,322,104,232,130,66,194,34,162,98,226,10,416,288,42,320,106,552,736,864] 490)) (B 27468701712 230 17891345 [] (S [638] 32234677056) (B 27468701712 100 1114113 [] (B 32050000400 242 286326800 [192,298,223] (S [764] 34719675936) (B 32050000400 66 16777232 [424] (B 32050000400 502 554762512 [436,402,452] (S [644] 35289121296) (S [] 36261216816)) (B 32050000400 450 553648144 [40,80] (B 32050000400 400 536936448 [440,500,420] (S [987,990] 36327011856) (B 32050000400 239 286265617 [199,139,219] (S [904] 22689313056) (S [639] 35552322336))) (B 32050000400 416 537919488 [74,447,397] (S [776,817,820,826,899,999,645,651] 36290299476) (C [160,96,224,354,418,290,450,322,104,232,130,66,194,34,162,98,226,10,352,416,288,42,106,704,832] 490))))) (B 27468701712 102 1114129 [] (S [635] 36261200706) (S [638] 36261208896))))))) (S [638] 36261212736)))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_7 : checkCert 9 5 512 511 [50,120,31] [(27468701712,[17891344,16777232]),(4581228544,[2,3,4])] c_9_5_7 = true := by decide +kernel
private def c_9_5_5 : Cert := B 27468701712 226 17891344 [] c_9_5_6 c_9_5_7
private lemma h_9_5_5 : checkCert 9 5 512 511 [50,120,31] [(27468701712,[16777232]),(4581228544,[2,3,4])] c_9_5_5 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_6 h_9_5_7
private def c_9_5_3 : Cert := B 27468701712 130 16777232 [250,200] c_9_5_4 c_9_5_5
private lemma h_9_5_3 : checkCert 9 5 512 511 [50,120,31] [(4581228544,[2,3,4])] c_9_5_3 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_5_4 h_9_5_5
private def c_9_5_9 : Cert := (B 27182375168 80 65792 [40,236] (B 31763669248 78 1048849 [] (B 36344967696 180 269549824 [] (B 36344967696 152 268505088 [] (B 36344967696 456 4580184064 [] (S [702,767,974,975,1012,550,778,779,1006,928] 27990110736) (B 36344967696 504 4581298176 [352,464,424,384,462,415,383,263,305,343,303,266,37,117,149,446,346,501,189,421,62,22,294,321,406,9,473,361,89,374,393,205] (C [] 504) (S [1020] 23679418896))) (B 36344967696 352 4312793088 [383,305,343,303,263,501,149,321,421,22,62,361,189,374,9,294,89,205] (C [] 352) (B 36344967696 504 4581298176 [464,424,384,462,415,266,149,446,346,189,62,22,406,9,393,473,89,205] (C [] 504) (S [] 35806200336)))) (B 36344967696 464 4580245504 [504,384,462,424,415,266,149,346,189] (S [] 27990106896) (B 36344967696 496 4581294080 [416,494,447,258,407,454,298,149,378,189,338] (S [] 5206329216) (B 36344967696 190 269553936 [150] (B 36344967696 304 4296081408 [382,500,342,420,302,262] (S [] 19149632016) (S [863,896,936,1022,785,825] 35776770561)) (B 36344967696 500 4581294336 [420,304,382,342,302,262] (S [829] 30976517121) (B 36344967696 510 4581298448 [432,274,470,430,314,390] (B 36344967696 152 268505088 [358] (S [719,864,641,681] 8660612481) (B 36344967696 156 268505344 [354] (S [] 36092322561) (S [] 31542621186))) (S [766] 36092322576))))))) (B 31763669248 176 16846848 [] (B 31763669248 226 17891329 [] (B 36344967696 328 4311748608 [504,464,424,384,415] (S [694,743,759,781,1007,771] 27958396176) (B 36344967696 380 4312862976 [340,300,260,486,436,290,370] (S [642,759,583] 19198784016) (B 36344967696 510 4581298448 [284,334,274,470,430,314,390] (S [558,638,733,761,896,641] 27250864641) (S [699,702,763] 35271100176)))) (B 31763669248 498 286330881 [322,418,362] (S [] 10561664016) (B 31763669248 502 286330897 [326,422,306,366] (S [754,788,804] 31812043536) (B 31763669248 510 286331153 [334,274,470,430,314,390] (S [555,733,761] 35524117041) (S [555,734,762] 35524121136))))) (B 31763669248 304 268505088 [500,420] (S [557,890] 34716459111) (B 31763669248 432 285282304 [] (B 31763669248 258 268435457 [494,298,338,454,378] (S [951,959] 5241140256) (S [557,958,1018] 6564238896)) (B 31763669248 496 286330880 [416,447,407] (S [557,1002,1006] 6566519856) (B 31763669248 510 286331153 [274,470,430,314,390] (S [] 35776770561) (B 31763669248 504 286331136 [464,424,384,415] (S [734,973,777,662] 36088984656) (S [] 35776770576)))))))) (B 27182375168 36 4112 [] (B 27182375168 242 1118465 [] (B 36344967696 420 4564451584 [384,504,415] (S [750,899,1019,777] 35759002656) (B 36344967696 492 4581232896 [456,296] (S [767] 10829054736) (B 36344967696 494 4581232912 [458,298] (S [748] 23646847776) (B 36344967696 510 4581298448 [268,474,314,390] (S [566,638,759,975,707,743] 36342744321) (S [] 35019698496))))) (B 27182375168 464 17891584 [500,304] (B 31763669248 418 285278209 [] (S [642,947,1011,1019,643,707,715] 35490582816) (B 31763669248 482 286326785 [] (S [642] 36340781856) (S [557,558,890] 6534087456))) (B 27182375168 496 17895680 [] (B 31763669248 250 17895681 [130,166] (S [1004] 35759014416) (S [758] 36343730976)) (B 27182375168 384 17825792 [420,504,415] (B 27182375168 290 16781313 [486,66,102,450] (S [664,665,730,731,732] 35823952656) (S [758,766,998,578] 34752180741)) (B 27182375168 498 17895681 [] (S [] 36342928416) (B 27182375168 502 17895697 [466,306] (S [] 36342927936) (B 27182375168 510 17895953 [474,314,390] (S [] 36343972401) (S [] 36343976496)))))))) (B 27182375168 160 1052672 [191] (B 27182375168 304 16781568 [500,340] (S [718,890,894,770,774] 35726181936) (B 27182375168 496 17895680 [336] (S [] 35759014416) (B 27182375168 510 17895953 [350,314,390] (S [749,750,784] 35776770561) (S [] 35775787536)))) (B 27182375168 384 17825792 [504,415] (B 27182375168 242 1118465 [] (S [552,637,638,759,1022] 34954695681) (B 27182375168 502 17895697 [118,306] (S [552,637] 6534083136) (B 27182375168 251 1118722 [131,284] (B 27182375168 372 16847120 [503,119,307] (S [595,608] 17857729296) (S [552,560,638] 35472700176)) (S [560,638] 35019702576)))) (B 27182375168 416 17829888 [447] (B 27182375168 118 69905 [] (S [766] 35759997456) (B 27182375168 502 17895697 [86,306,141] (S [] 35775787536) (S [560] 36277993776))) (B 27182375168 420 17829904 [] (B 27182375168 258 16777217 [454,378] (S [552,733,757,1015] 34381116021) (B 27182375168 386 17825793 [506] (S [560,608] 6534087216) (B 27182375168 482 17895425 [] (B 31763673616 130 16777232 [352,250,383,263] (S [1013,817] 35823956496) (B 31763673616 162 16842768 [320,351] (S [844,845,860] 17504303136) (S [560] 34751013936))) (B 27182375168 486 17895441 [66,290] (S [552] 17501149056) (S [560] 6565536816))))) (B 27182375168 484 17895440 [288,319] (B 27182375168 144 1048832 [432] (S [806,874,1018] 6565283376) (B 27182375168 366 16847121 [78] (S [] 14869145616) (S [] 19163064336))) (B 27182375168 500 17895696 [304] (S [552] 36325176336) (B 27182375168 510 17895953 [314,390] (S [560] 36325180161) (S [560] 36325180176))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_9 : checkCert 9 5 512 511 [196,120,31] [(13725929472,[273]),(4581228544,[2,3,4])] c_9_5_9 = true := by decide +kernel
private def c_9_5_11 : Cert := (B 27183489280 36 65552 [208] (B 31763669248 416 285278208 [447,411] (B 31763669248 502 286330897 [86,294,466,258,153,189,378] (S [565,584,1004] 36091281936) (S [730,762,766,1017,642,809] 35726181936)) (B 31763669248 204 17826064 [] (B 31763669248 418 285278209 [] (S [731] 36260110896) (B 31763669248 422 285278225 [386,506,298] (S [] 18630582576) (B 31763669248 486 286326801 [450] (S [731,762,766] 34748121861) (B 31763669248 502 286330897 [294,466,258,462,378] (S [646,840,843] 31229227536) (B 31763669248 510 286331153 [306,302,474,266,390] (S [638,896,927] 35806200321) (S [731,762,766,642] 35726189616)))))) (B 31763669248 420 285278224 [384,504,415,296] (S [730,731,766] 35726181936) (B 31763669248 510 286331153 [302,474,266,390] (S [638,729,896,927] 35759006721) (B 31763669248 492 286327056 [456] (S [] 23742268176) (B 31763669248 508 286331152 [300,472,264,388] (S [731,762,926,950] 34749965136) (S [730,731] 35821859856))))))) (B 27183489280 448 17891328 [479] (B 31763669248 100 1114128 [144,335] (B 31763669248 378 269553921 [258,77,402,358,221,502,54] (S [] 30975480336) (S [552,659,666,770,914,1014,1020] 35289121056)) (B 31763669248 420 285278224 [] (B 31763669248 482 286326785 [34] (S [1013,769] 4902516096) (S [644,1014,770] 6534087456)) (S [560] 36325176336))) (B 27183489280 452 17891344 [] (B 31763669248 100 1114128 [144] (B 31763669248 288 268500992 [432,319] (S [666,730,1021] 36323997216) (B 31763669248 222 17830161 [78] (S [] 23742145281) (S [552,666] 35821859856))) (S [560,592,552] 36325176336)) (B 27183489280 384 17825792 [504,415] (B 27183489280 314 16847105 [] (S [24,88,18,82,10,74,26,90,282,17,81,9,73,25,89,3,19,264,11,272,27,560,584,592,688,736,766,792,646,793] 22135976976) (S [24,56,18,50,10,42,26,58,17,49,9,41,25,57,3,19,264,11,272,27,560,592,638,720,736,765,766,792,936,552,645,646,793,794] 26429895696)) (B 27183489280 100 131088 [144] (B 27183489280 320 16842752 [464,351] (B 31763669248 374 269553681 [54,274,77,221] (S [697,1017,897] 14618493456) (S [771,774,775,892,915,792] 32280544851)) (B 27183489280 362 16908545 [506,386,486] (B 31764787728 260 268435712 [226,404,380,280] (S [747,959] 17825288976) (S [48,24,56,18,50,10,42,26,58,17,49,9,41,25,57,3,19,11,272,27,546,552,578,738,776,792,794] 30711034896)) (B 27183489280 190 1118481 [46] (B 36344967696 336 4311810048 [382,282,262,406] (S [652] 23742268176) (B 36344967696 508 4581298432 [364,408,264,388] (S [895] 27737135136) (S [] 35539857936))) (B 27183489280 210 1118209 [66] (B 36344967696 510 4581298448 [444,300,366,410,266,390] (S [975] 18882245121) (S [552,557,808] 36343976736)) (B 27183489280 498 17960961 [354] (S [546,666] 36343723296) (B 27183489280 510 17961233 [366,410,266,390] (S [558,665] 36343972641) (S [666] 36343976736))))))) (B 27183489280 510 17961233 [266,390] (S [592,982] 36341888001) (B 27183489280 492 17957136 [] (B 27183489280 320 16842752 [172,351] (S [] 32298648336) (B 27183489280 190 1118481 [] (B 36344967696 506 4581298192 [386] (S [656,666,682,864] 32317448976) (S [552] 35271426336)) (B 27183489280 446 17895697 [] (S [704] 23742268176) (S [672] 28037169936)))) (B 27183489280 508 17961232 [264,388] (B 27183489280 434 17895425 [] (S [] 23160427056) (B 27183489280 402 17829889 [] (S [] 27234148656) (B 27183489280 498 17960961 [] (S [610,925,944,976,546] 26094367776) (S [] 27186958896)))) (S [592] 36341888016)))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_11 : checkCert 9 5 512 511 [244,120,31] [(13725929472,[4353,273]),(4581228544,[2,3,4])] c_9_5_11 = true := by decide +kernel
private def c_9_5_12 : Cert := (B 13725929472 68 257 [] (B 22887407872 160 1052672 [228,191] (B 27182375168 258 16777217 [486,418,326,378] (S [637,764,848] 32300732976) (B 27182375168 386 17825793 [454,506,346] (S [48,40,24,56,34,18,50,10,42,26,58,33,17,49,9,41,25,57,3,19,11,27,621,690,776,784,792,840,844,852,1339,895] 17807471376) (B 27182375168 450 17891329 [] (B 31763673616 98 1114128 [] (B 31763673616 336 269488128 [496] (S [598,682,686,762,1002,1018,664] 35287093776) (S [784,852,998] 10861494576)) (S [598] 36261216816)) (B 27182375168 498 17895681 [338] (S [] 34483814706) (B 27182375168 502 17895697 [274,342,434] (S [662,827] 30694327056) (B 27182375168 510 17895953 [282,350,442,390] (S [589,590,686,750] 19433484801) (S [598] 34752250416))))))) (B 22887407872 432 2101504 [500] (B 27468701952 238 17891601 [170] (S [784] 36092326176) (B 27468701952 254 17895697 [186,134] (S [630,719] 19433404176) (B 27468701952 494 34668817 [426] (B 32050000400 255 286331153 [187,135,224,270,276] (S [552,560] 31814136336) (S [622,642] 36326216736)) (B 27468701952 255 17895698 [187,135,224,276] (S [560,621,637,642,896,1018,898] 17568392496) (S [560,590] 36277989696))))) (B 22887407872 496 2167040 [] (B 27468701952 250 17895681 [130,198] (S [808,938] 36326216256) (B 27468701952 254 17895697 [186,134] (S [622,630,656,719,736] 19433419536) (B 27468701952 490 34668801 [] (B 32050000400 224 286261248 [266,272,255,340,334,187,135,407] (S [] 31544721936) (S [552] 6566519856)) (B 27468701952 255 17895698 [187,135,224,272,407,340] (S [794] 31544598816) (S [] 36326216736))))) (B 22887407872 384 2097152 [452,504,415] (B 22887407872 224 1118208 [280,255,135,348,187] (S [589,597,629] 27990102816) (B 22887407872 246 1118481 [178] (S [646,680,763,792,793,808,643] 21867299616) (B 22887407872 254 1118737 [186,134,281,349] (S [590,598,680,808,942] 27992072976) (B 22887407872 418 2101249 [486,34,102] (S [] 34752250416) (S [638,664,774,808,665] 34719687456))))) (B 22887407872 416 2101248 [484,447] (B 22887407872 258 1048577 [189,326,378] (S [597,1003] 36277870641) (B 22887407872 450 2162689 [] (B 27468706320 272 16781312 [175,340] (S [622] 32317448976) (B 27468706320 274 16781328 [173,342] (S [986] 18580144656) (B 27468706320 278 16781584 [169,237] (S [552,763,643] 31811982096) (S [552,560] 18631569696)))) (B 22887407872 253 1118737 [185,133,314,262,382] (S [583,899] 18077872416) (S [598] 6566527536)))) (B 22887407872 250 1118721 [130,198] (S [816,946] 36327264816) (B 22887407872 498 2167041 [] (B 32050000400 254 286331152 [186,134] (S [160,24,292,56,184,132,36,164,20,148,52,12,140,44,28,288,60,552,560,590,598,622,630,648,656,680,684,688,692,738] 27990110736) (B 32050000400 255 286331153 [187,135,224,274,342] (S [] 31545766176) (S [] 36326216736))) (B 22887407872 254 1118737 [186,134] (B 31763673616 420 285278464 [] (S [998,864] 32300733216) (S [] 10860511536)) (B 22887407872 506 2167297 [386,454] (B 27468706320 246 17895696 [178,328] (S [736,794] 31545766416) (B 27468706320 255 17899793 [187,135,224,282,350] (S [560,648,907] 18664010256) (S [] 35020685616))) (B 22887407872 255 1118738 [187,135,224] (S [] 32300733216) (B 22887407872 510 2167313 [442,390] (S [] 36327260961) (S [] 36327265056)))))))))))) (B 13725929472 228 4609 [] (B 22602195200 48 4352 [72] (B 31763669248 98 1114113 [] (B 36344967696 384 4563402752 [482,456,432,504,415] (S [615,622,623,630,638,750,999,1006,1007,1014,1022,771,778,779] 26427801936) (B 36344967696 416 4564451328 [488,447,399] (S [750,901,999,652] 35556369936) (B 36344967696 380 4312862976 [308,332,260,358] (B 36344967696 468 4580245760 [208] (S [734,766,767,646,647] 15138767376) (B 36344967696 503 4581294353 [145,243,195,405,455,275,347,477,217] (S [652,668,703] 35557552656) (B 36344967696 510 4581298448 [152,250,178,202,130,412,438,462,282,390] (S [751,765,933] 19418001921) (S [750,758,766,933,965,1005,1013,660,777,785,875] 14802126096)))) (B 36344967696 382 4312862992 [284,310,334,262] (S [750,751,758,652,653] 6045508656) (B 36344967696 508 4581298432 [436,460,280,388,486,378,306,330,258] (S [767] 19418977056) (B 36344967696 510 4581298448 [412,438,462,282,390] (S [623,642,714,743,751,762,772,831,870,645,653] 27972293121) (S [] 32298648336))))))) (B 31763669248 346 269488385 [274,502,454] (S [566,642,714,960,991] 35489146656) (B 31763669248 280 268439808 [508,436,460,388] (B 31763669248 110 1114385 [38,318,270] (S [895] 31247905056) (B 31763669248 250 17895681 [178,202,130,410] (S [] 23744353056) (S [550,642,911,954] 27786297936))) (B 31763669248 250 17895681 [178,202,130] (B 36344967696 220 285282560 [148] (S [1012] 36056560656) (B 36344967696 510 4581298448 [380,308,332,260,438,462,282,390] (S [686,751,765,869,965] 14068052481) (S [] 35742053136))) (B 31763669248 378 269553921 [306,330,258,486] (B 36344967696 416 4564451328 [70,488,447,118,189,141,399] (S [718,785] 35539857936) (S [644,900,972] 32298648336)) (B 31763669248 506 286331137 [434,458,386] (B 36344967696 260 4294967552 [332,308,380] (S [] 4955071536) (S [587] 35019383856)) (B 31763669248 510 286331153 [438,462,282,390] (S [751] 35238467361) (S [751,765] 35238532896)))))))) (B 22602195200 450 1118209 [] (B 31763673616 130 16777232 [320,250,351] (S [680,779,844,892,1006] 18646008096) (S [704] 34751267376)) (B 22602195200 130 65537 [250] (B 27183493648 340 16847104 [470] (S [637,682,720] 34666403376) (B 27183493648 188 1122560 [] (S [80,72,24,88,68,20,84,12,76,28,92,65,17,81,9,73,25,89,5,21,136,13,144,29,637,664] 34719548976) (B 27183493648 500 17961216 [272,402] (S [610,637] 36009374736) (B 27183493648 508 17965312 [280,388,410] (S [911] 26126811936) (B 27183493648 510 17965328 [260,380,282,390] (S [] 27784463106) (S [637] 36008456976)))))) (B 22602195200 258 1048577 [486,378] (B 27183493648 308 16847104 [] (S [637,764] 31449301296) (S [637,764] 31717671216)) (B 22602195200 386 1114113 [506] (B 27183493648 210 1118224 [296] (S [784] 32298648336) (B 27183493648 214 1118480 [] (S [48,36,20,52,34,18,50,6,81,22,65,33,17,49,5,82,21,66,3,84,19,68,7,80,23,784] 15155479056) (B 27183493648 260 16777472 [380] (S [635] 31810798416) (S [608] 35020424496)))) (B 22602195200 482 1122305 [] (B 27183493648 214 1118480 [] (B 36344967696 438 4564517136 [] (S [672,765,767] 35452384851) (S [800] 34751006256)) (B 27183493648 470 17895696 [] (S [] 34751006256) (S [] 34752054576))) (B 22602195200 498 1122561 [] (B 31764787728 494 287314192 [266] (S [960] 36343980816) (S [] 34752246336)) (B 22602195200 502 1122577 [274] (S [] 34752246336) (B 22602195200 510 1122833 [282,390] (S [] 34483814961) (S [] 34752250416)))))))))) (B 13725929472 452 8449 [] (B 22887407872 80 65792 [40,492] (B 27468701952 258 16777217 [298,338,378] (B 36344967696 392 4563406848 [100,472,358] (S [621] 19199759136) (S [864,928,975,991] 5713064736)) (B 27468701952 224 17891328 [268,255,348,215,175,135] (S [814,910] 31810794576) (B 27468701952 386 33554433 [426,466,506] (B 32050000400 436 537985280 [] (B 32050000400 190 269553936 [150] (S [48,36,20,52,34,18,50,6,22,54,33,17,49,5,274,21,258,3,19,7,272,23,644,664,688,772,788,550] 31734448656) (S [772] 36092322576)) (S [] 27154399536)) (B 27468701952 482 34668545 [] (B 32050000400 251 286330897 [211,171,131] (S [652,780,896,927,928,959] 35470603536) (B 32050000400 254 286331152 [214,174,134] (S [712,780,999,1015] 32316212496) (S [555,682,896] 35019690816))) (B 27468701952 253 17895697 [213,173,133] (S [935,975,991] 13294203456) (B 27468701952 498 34672641 [418] (S [558] 9684015216) (S [557,928] 6566527536))))))) (B 22887407872 160 1052672 [191] (B 27182375168 98 69633 [] (B 31763673616 382 269558032 [284,262,422,444] (S [622,645,743,855,1015,563,652] 35554419216) (S [772] 32298648336)) (B 27182375168 498 17895681 [338] (S [] 36340839456) (B 27182375168 506 17895937 [346,386] (S [682,998] 22117118736) (S [] 36340843296)))) (B 22887407872 100 69648 [] (B 22887407872 214 1114385 [] (S [80,72,24,88,66,18,82,10,74,26,90,65,17,81,9,73,25,89,3,19,11,27,552,560,644,648,656,764,664] 35743220496) (B 22887407872 86 65809 [] (B 32050000400 192 285212672 [260,223,380,137,397,237,280,472,45] (S [814,815] 19199767056) (B 32050000400 482 554696720 [] (S [560,896,990] 15156462096) (B 32050000400 254 286331152 [168,154,134] (S [772,896,974] 31010931216) (S [192,160,96,224,354,80,290,450,322,112,240,368,66,194,34,162,98,226,18,352,82,210,50,320,114,552] 36340843056)))) (B 22887407872 208 1114368 [] (S [80,72,24,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,764,982,644,774] 32314114896) (B 22887407872 432 2101504 [] (B 27468701952 250 17895681 [130,230] (S [772] 35775783216) (B 27468701952 254 17895697 [154,134] (S [560,704,772] 32317448976) (S [560] 36324008736))) (B 22887407872 496 2167040 [] (B 27468701952 220 17830160 [] (S [80,72,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,552,644,832,1004] 23491658256) (B 27468701952 223 17830162 [192,304,260,380,76,280,472,147,407,247,55] (C [] 223) (S [80,72,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,552,1004] 23743316496))) (B 22887407872 416 2101248 [447] (B 22887407872 254 1118737 [154,134,313,293] (S [24,56,36,20,52,12,44,28,60,34,18,50,10,42,26,58,6,22,14,30,552,558,560,566,679,792] 31814136336) (S [24,56,34,18,50,10,42,26,58,33,17,49,9,41,25,57,3,19,11,27,552,555,560,563,899,999,1013,547,913,1211,1339,644,772] 36343980816)) (B 22887407872 223 1114642 [192,260,380,280,472] (S [] 23492698896) (S [80,72,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,560,1012] 23744356656)))))))) (B 22887407872 416 2101248 [447] (B 22887407872 192 1114112 [260,223,187,380] (S [645,653,818,826] 36058895136) (B 22887407872 258 1048577 [189,378] (S [552] 17840833296) (B 22887407872 253 1118737 [133,314] (S [80,72,24,66,18,82,10,74,26,90,65,17,81,9,73,25,89,3,19,11,27,679,687,695,697,700,771,772,774,776,784,792,981] 30694327056) (S [644] 6566527536)))) (B 22887407872 254 1118737 [134] (S [560,704,772,998,864] 32298648336) (B 22887407872 252 1118736 [132,320,351] (S [] 32298648336) (B 22887407872 255 1118738 [135,224] (S [560] 32298648336) (S [560] 36325180176)))))))) (B 13725929472 48 272 [72] (B 22887403520 100 69633 [] (B 27468701952 482 34668545 [] (B 32050000400 260 268435712 [332,308,380,280] (B 36344967696 367 4312797457 [35,107,267,295,315] (S [642,714,762] 14081876496) (S [587,642,714,762] 19149631776)) (B 32050000400 388 536871168 [460,436,508,408] (B 32050000400 238 286265616 [138,166,186] (S [] 15138767136) (S [] 9684153936)) (B 32050000400 251 286330897 [179,203,131,231] (S [896,972] 19418981136) (S [587,642,714] 10860511536)))) (B 27468701952 384 33554432 [484,456,432,504,415] (B 27468701952 246 17895441 [146,198,269,218,317] (S [979] 22416942096) (B 27468701952 253 17895697 [153,181,205,133,282,262,334,310,382] (S [785,654] 28003496976) (S [630,638] 34751267376))) (B 27468701952 416 33619968 [488,447,399] (B 27468701952 250 17895681 [178,202,130,269,317,230] (S [963,995,1011,579] 15073633296) (B 27468701952 254 17895697 [154,182,206,134,265,313,293,365] (S [641,689] 19149628176) (S [] 36340839456))) (B 27468701952 250 17895681 [178,202,130,230] (B 36344967696 382 4312862992 [282,310,334,262] (S [931,935] 17857606416) (B 36344967696 510 4581298448 [280,380,308,332,260,410,438,462,390] (S [] 32296551201) (S [] 32297599776))) (B 27468701952 254 17895697 [154,182,206,134] (S [] 32297599776) (B 27468701952 506 34672897 [434,458,386,486] (S [587] 35019702576) (B 27468701952 510 34672913 [410,438,462,390] (S [] 36323083041) (S [] 36324131616)))))))) (B 22887403520 484 2166785 [] (B 27468701952 250 17895681 [178,202,130] (B 36344967696 382 4312862992 [310,334,262] (S [] 19165352736) (S [736,772,864] 32297599776)) (B 27468701952 254 17895697 [182,206,134] (S [864] 32297599776) (B 27468701952 506 34672897 [434,458,386] (B 32050000400 338 285278224 [168] (S [764,772,844,982,1007,549,644,864] 30910284816) (B 32050000400 342 285278480 [] (S [772,895,775] 14870397456) (B 32050000400 86 16843024 [] (S [] 18020206416) (B 32050000400 350 285282576 [278] (S [895] 30962762256) (S [] 13490358096))))) (B 27468701952 255 17895698 [183,207,135,224,260,332,308,380] (S [] 32297599776) (S [590] 36324131616))))) (B 22887403520 384 2097152 [456,432,504,415] (B 22887403520 224 1118208 [280,255,135,183,207] (B 27182370816 340 16843009 [] (S [650,893,613] 26446607376) (B 27182370816 350 16843026 [70,278,502,137,185,454,118] (S [658,660] 23663624976) (S [] 23396238096))) (B 22887403520 246 1118466 [198] (S [660] 35821863696) (B 22887403520 251 1118482 [179,203,131,284] (S [590,638,664,665,774,775,846,847] 31543673616) (B 22887403520 502 2167042 [70,118,454] (S [660,662] 35821863696) (S [587,590,638] 35019702576))))) (B 22887403520 416 2101248 [488,447,399] (B 22887403520 252 1118481 [180,204,132,267,315] (S [] 36340839456) (B 22887403520 254 1118482 [182,206,134,265,313] (S [] 32315356176) (C [136,12,10,6,14,9,5,13,3,11,7,264,15,641,642,643,644,645,646,769,770,771,772,773,774] 399))) (B 22887403520 252 1118481 [180,204,132] (B 31763669248 510 286331153 [378,306,330,258,438,462,390] (S [933,965] 17286267441) (S [966] 35726435376)) (B 22887403520 254 1118482 [182,206,134] (B 31763669264 383 269553953 [311,335,263,352,486] (S [587,635] 10860511536) (S [] 32298648336)) (B 22887403520 508 2167057 [436,460,388] (B 27468701952 255 17895698 [183,207,135,224,284] (S [590] 32297599776) (S [590] 36324131616)) (B 22887403520 510 2167058 [438,462,390] (S [589] 36325180161) (B 22887403520 255 1118483 [183,207,135,224] (S [590] 32298648336) (S [590] 36325180176)))))))))) (B 13725929472 192 4352 [223] (B 22601076736 388 1114113 [508,316] (S [48,40,24,56,36,20,52,12,44,28,60,34,18,50,10,42,26,58,6,22,136,14,144,30,664] 28035924816) (B 22601076736 246 69906 [54] (B 31763669264 492 286327056 [300] (S [] 36326216736) (B 31763669264 494 286327072 [302] (S [654,772,864] 32315233296) (B 31763669264 510 286331168 [456,264,318,390] (S [] 36325180161) (S [] 35019698496)))) (B 22601076736 500 1118481 [308] (S [] 34751267376) (B 22601076736 502 1118482 [310] (S [662,772,864] 32315298576) (B 22601076736 510 1118498 [318,390] (S [718] 19417756161) (S [] 35019702576)))))) (B 13725929472 100 513 [] (B 18307227904 448 135168 [479] (B 22887407872 254 1118737 [154,134,345,325] (S [711,899,999] 19384455696) (S [80,72,24,88,68,20,84,12,76,28,92,65,17,81,9,73,25,89,5,69,21,13,29,776,784,1373,642] 36324131616)) (B 18307227904 482 139265 [] (B 22888526352 260 1048832 [380,280] (B 27183493648 306 16846864 [] (S [642,762,1018] 14870397456) (S [635,642,762] 31763993376)) (B 22888526352 388 2097408 [508,408] (B 22888526352 274 1052688 [374] (S [621,831] 32314250016) (S [192,160,96,224,353,72,289,40,321,104,232,360,65,193,33,161,97,225,9,352,73,288,41,320,105] 9684153936)) (B 22888526352 500 2232576 [400] (B 27469820432 251 18944017 [131,231] (S [] 35287093536) (S [642] 10861490496)) (B 22888526352 251 1187857 [131,231] (S [770] 10609836336) (S [642] 10861494576))))) (B 18307227904 384 131072 [484,504,415] (B 18307227904 246 74001 [146,269] (S [] 26715038736) (B 18307227904 253 74257 [153,133,282,262,382] (S [48,40,24,56,36,20,52,12,44,28,60,34,18,50,10,42,26,58,6,38,22,136,14,144,30,785] 36058592016) (S [630,638] 34752250416))) (B 18307227904 250 74241 [130,230] (B 27183493648 382 16916752 [282,262] (S [] 10609824816) (B 27183493648 510 17965328 [280,380,260,410,390] (S [192,160,96,224,144,80,289,48,321,112,240,129,65,193,33,161,97,225,17,352,81,288,49,320,113] 32313262881) (S [] 32314311456))) (B 18307227904 254 74257 [154,134] (S [192,160,96,224,354,80,290,48,322,112,240,130,66,194,34,162,98,226,18,146,82,210,50,178,114] 32314311456) (B 18307227904 506 139777 [386,486] (S [] 35020685616) (B 18307227904 510 139793 [410,390] (S [192,160,96,224,353,80,289,48,321,112,240,368,65,193,33,161,97,225,17,352,81,288,49,320,113] 36339794721) (S [192,160,96,224,354,80,290,48,322,112,240,368,66,194,34,162,98,226,18,352,82,288,50,320,114] 36340843296)))))))) (B 13725929472 484 8705 [] (B 18307227904 250 74241 [130] (B 27183493648 382 16916752 [262] (S [] 19165352736) (S [736,772,864] 32314311456)) (B 18307227904 498 139521 [] (B 27469820432 260 16777472 [224,380,274,255,135] (S [] 32314307616) (C [192,160,354,80,290,48,322,112,240,368,66,194,34,162,98,226,18,82,288,50,320,114,608,736,864] 498)) (B 18307227904 254 74257 [134] (S [864] 32314311456) (B 18307227904 506 139777 [386] (B 22888526352 198 1114384 [] (S [644,767,864,736,772] 32300737296) (B 22888526352 132 1048832 [352,252,154,383,263] (S [776,792] 27187950096) (S [] 5405825136))) (B 18307227904 255 74258 [135,224,260,380] (S [] 32314311456) (S [] 36340843296)))))) (B 13725929472 448 8448 [479] (B 18306109440 252 69921 [132,347] (S [] 36324131616) (B 18306109440 254 69922 [134,345] (S [711,719,727,999] 19384455696) (S [] 36325180176))) (B 13725929472 384 8192 [504,415] (B 13725929472 224 4608 [280,255,135] (B 18020896768 180 4369 [75,459] (S [] 26379564816) (B 18020896768 340 65809 [] (S [861,893,581,613] 26446611216) (S [558] 26980340496))) (B 13725929472 246 4626 [] (B 27183489296 328 16843008 [176,70,454] (S [] 36090233616) (C [80,48,112,68,36,100,20,84,52,116,66,34,98,18,82,50,114,6,144,22,160,192,608,688,720] 246)) (B 13725929472 251 4642 [131,284] (S [638,664,665,774,775] 31812043536) (B 13725929472 502 8722 [118] (S [] 35020681536) (S [638] 35020685616))))) (B 13725929472 252 4641 [132] (B 22602195200 510 1122833 [378,258,390] (S [192,160,144,80,289,48,321,112,240,129,65,193,33,161,97,225,17,81,288,49,320,113,608,736,864] 17286267441) (S [] 35994805296)) (B 13725929472 500 8721 [] (B 22888521984 254 1184017 [134] (C [192,160,356,80,292,48,324,112,240,132,68,196,36,164,100,228,20,148,84,288,52,320,116,608,736] 500) (B 22888521984 255 1184018 [135,224,276] (S [] 32315356176) (C [192,160,356,80,292,48,324,112,240,368,68,196,36,164,100,228,20,84,288,52,320,116,608,736,864] 500))) (B 13725929472 254 4642 [134] (B 22602195216 383 1057313 [263,352,486] (S [] 36341891841) (S [] 32315360016)) (B 13725929472 508 8737 [388] (B 18307227904 255 74258 [135,224,284] (S [] 32314311456) (S [] 36340843296)) (B 13725929472 510 8738 [390] (S [] 36341891841) (B 13725929472 255 4643 [135,224] (S [] 32315360016) (S [] 36341891856))))))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_12 : checkCert 9 5 512 511 [120,31] [(13725929472,[4625,4353,273]),(4581228544,[2,3,4])] c_9_5_12 = true := by decide +kernel
private def c_9_5_10 : Cert := B 13725929472 244 4625 [] c_9_5_11 c_9_5_12
private lemma h_9_5_10 : checkCert 9 5 512 511 [120,31] [(13725929472,[4353,273]),(4581228544,[2,3,4])] c_9_5_10 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_11 h_9_5_12
private def c_9_5_8 : Cert := B 13725929472 196 4353 [] c_9_5_9 c_9_5_10
private lemma h_9_5_8 : checkCert 9 5 512 511 [120,31] [(13725929472,[273]),(4581228544,[2,3,4])] c_9_5_8 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_9 h_9_5_10
private def c_9_5_2 : Cert := B 13725929472 50 273 [] c_9_5_3 c_9_5_8
private lemma h_9_5_2 : checkCert 9 5 512 511 [120,31] [(4581228544,[2,3,4])] c_9_5_2 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_5_3 h_9_5_8
private def c_9_5_16 : Cert := (B 36344967696 320 4311744512 [473,362,351] (B 36344967696 88 16846848 [263,385,36,421,509,356,189,427] (S [656,688] 35541824016) (B 36344967696 250 286330896 [208,265,86] (S [] 35806200336) (B 36344967696 510 4581298448 [148,190,468,386] (S [582,585,777,790,598] 27170193921) (S [641,656] 35001693456)))) (B 36344967696 324 4311744768 [477,366] (S [593,656,698,766,642] 32247272496) (B 36344967696 190 269553936 [148] (B 36344967696 260 4294967552 [413,302,265] (S [641,642,672,683,895,864] 26930021136) (B 36344967696 476 4580249856 [328] (B 36344967696 495 4581232913 [167,453] (S [896,927,779] 35536597776) (S [641,767,964] 19430332176)) (B 36344967696 508 4581298432 [360,384,426,415,267,262] (S [] 26666420256) (S [548,641] 35001693456)))) (B 36344967696 476 4580249856 [] (B 36344967696 276 4295033088 [200,318] (S [746,751] 36092203536) (B 36344967696 284 4295037184 [192,234,223,70] (S [] 27955377936) (S [641,656,703,766,767] 27955255056))) (B 36344967696 508 4581298432 [384,426,415,262] (S [] 34382230566) (B 36344967696 510 4581298448 [468,386] (B 36344967696 232 286265344 [278] (S [703,704,735,750,762,772,784,831,864,582,800] 10342446081) (B 36344967696 360 4312797184 [150] (B 36344967696 48 1114112 [434,462,76] (S [641,717,735,772,814,704] 35807244801) (S [644,656,686,943] 32317452321)) (B 36344967696 48 1114112 [434,462,76] (S [566,641,717,735,772,814,968,704] 35807244801) (B 36344967696 192 285212672 [276,318,234,223,70,440] (S [995,609] 30962754561) (B 36344967696 176 269549568 [334] (S [612,694,840] 36057858561) (B 36344967696 208 285278208 [260,302,250,413] (S [612] 36057858561) (S [608,703,762,864] 10845762561))))))) (S [641,656,703] 36008326416)))))))
private lemma h_9_5_16 : checkCert 9 5 512 511 [153,42,124,31] [(4581228544,[34,2,3,4])] c_9_5_16 = true := by decide +kernel
private def c_9_5_18 : Cert := (B 31763608080 148 16777728 [190,54] (B 31763608080 288 268500992 [436,424,319,265,277,413] (S [72,24,20,84,12,28,92,284,18,268,10,74,26,260,6,280,22,86,14,272,30,577,580,588,592,600,619,767] 31511298576) (B 31763608080 378 269553936 [336,472] (S [769,811,872,959] 31544721936) (B 31763608080 504 286331136 [368] (S [608,744,769,811] 27787600656) (B 31763608080 506 286331152 [370,464] (S [577,594,619,666,767,769,811,864,959] 15155479056) (B 31763608080 510 286331408 [456,320,362,374,468,386,351] (S [545,747,865,995,609] 22588885041) (S [548,577,639,784,939,585,897] 6529771296)))))) (B 31763608080 412 285217280 [276,318] (S [548,560,577,608,762,853,943] 31242487056) (B 31763608080 111 1118481 [69,205] (S [548,939,942,897] 35018466561) (B 31763608080 255 17895953 [119,213,131,224] (B 31763608080 464 286261504 [506,282,370] (S [580,832] 31464112656) (B 31763608080 472 286265600 [336,467,378] (S [548,602,800] 31813091856) (S [269,72,24,281,20,12,28,17,9,25,5,21,85,13,29,548,560,577,581,588,589,593,596,600,601,769,788,954] 32285798481))) (B 31763608080 510 286331408 [374,468,386] (S [593,608,750,923] 14335623426) (S [560,577,954] 35553240336))))))
private lemma h_9_5_18 : checkCert 9 5 512 511 [136,42,124,31] [(27468640784,[16781569]),(4581228544,[34,2,3,4])] c_9_5_18 = true := by decide +kernel
private def c_9_5_20 : Cert := (B 31763608080 272 268435712 [409,314] (B 36344967696 424 4564455424 [] (S [548,596,608,612,624,749] 34970236161) (B 36344967696 510 4581298448 [196,238,468,386] (S [598,608,654,717,1003,866] 23727649281) (S [584,644,683,686,687] 26379564816))) (B 31763608080 336 269484288 [473,378] (S [548,578,608,683,685,766,769] 10809991281) (B 31763608080 240 17891584 [] (B 36344967696 88 16846848 [36,173] (B 36344967696 510 4581298448 [474,422,270,468,386] (B 36344967696 440 4564520960 [70,207] (S [863] 31814136321) (S [566,578,863] 28039262721)) (S [750,1016,928,959] 34700748576)) (B 36344967696 476 4580249856 [] (B 36344967696 274 4295032848 [411] (S [588,592,708,560,704] 35473683216) (B 36344967696 370 4312858640 [507,267,465] (S [584,592,644,672,896,927,943,660] 36039914256) (S [548,612,894] 6516193056))) (B 36344967696 508 4581298432 [268,384,426,415,147,278] (S [] 27734328096) (B 36344967696 510 4581298448 [270,468,386] (S [548,612] 23161417986) (S [592,608,656] 35001693456))))) (B 31763608080 368 269549824 [505] (B 36344967696 424 4564455424 [81,123] (B 36344967696 274 4295032848 [411] (S [767,1022,598,644,735,704] 34970366736) (S [672,703,800] 32215668006)) (B 36344967696 119 17891601 [] (B 36344967696 144 268500992 [361,186] (S [12,269,10,74,6,265,14,9,73,5,266,13,3,11,260,264,15,192,160,396,136,200,40,168,104,132,296,392,140,204,44,172,108,545,548,577,580,584,588,736,769,770,840,878,564,579,1359,991] 30962754576) (B 36344967696 440 4564520960 [65,54,107,191,149,160,225,280,345] (S [596] 35759997441) (B 36344967696 510 4581298448 [142,468,386] (S [598,612,735,927,943,790] 35557552641) (S [592,769,894,895,896,912] 10275215376)))) (B 36344967696 492 4581232896 [] (S [644] 35541824016) (S [592,639] 31009940481)))) (B 31763608080 173 16847105 [36,88] (B 36344967696 508 4581298432 [420,472,384,426,415,278] (S [] 31764001056) (B 36344967696 510 4581298448 [422,474,468,386] (B 36344967696 176 269549568 [334] (S [769] 31814136321) (S [666,702] 36092326401)) (S [578,942,900] 35536467216))) (B 31763608080 496 286327040 [] (B 36344967696 320 4311744512 [176,457,362,351] (S [48,20,52,34,18,50,6,38,22,257,17,49,5,21,258,3,19,260,7,272,23,548,702,763,765,790,959,587,589,786,788] 31734448656) (S [548,624] 10842494721)) (B 31763608080 160 16842752 [191,54,149] (S [596,1001] 35806999041) (B 31763608080 232 17895424 [] (B 31763608080 222 17830416 [] (S [560,767,1021,789,831,800,1022,790,927,896] 35536467201) (B 31763608080 318 268505616 [276,508,413,384,29,426,415,386,2,139,278,40,510,424,316,234,126,194,192,86,84,470,468,223,221] (C [] 318) (S [560,580,596,704,750,788,1020,1021,789,831,896,927,790] 35723093616))) (B 31763608080 504 286331136 [] (S [766,894,896,770] 10273436016) (B 31763608080 508 286331392 [384,426,415,278] (S [] 31764001056) (S [612,767] 35539857921)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_20 : checkCert 9 5 512 511 [137,42,124,31] [(27468640784,[16781312,16781569]),(4581228544,[34,2,3,4])] c_9_5_20 = true := by decide +kernel
private def c_9_5_21 : Cert := (B 27468640784 409 33558785 [] (B 32050000400 276 268501248 [318] (B 36344967696 154 268505104 [] (B 36344967696 510 4581298448 [356,192,234,468,386,223,69,455,111,263] (B 36344967696 189 269553921 [] (S [545,590,594,598] 26985443841) (S [657,951,590] 28039262721)) (S [767,896] 27149223696)) (B 36344967696 250 286330896 [208] (S [578,744,927] 22117118736) (B 36344967696 506 4581298192 [464] (S [712,927,957,548,794,736,767] 22117103376) (B 36344967696 510 4581298448 [192,234,468,386,223] (S [581,893,957,967,548,769] 23156195841) (S [641,656,683,893,769] 27133179936))))) (B 32050000400 277 268501249 [319,288] (B 36344967696 52 1114368 [267,72,360,349] (S [644,657,750,904,708] 27956560641) (S [580,584,612,766,897,642] 26877331281)) (B 32050000400 360 286265344 [] (B 36344967696 156 268505344 [] (B 36344967696 484 4581228800 [] (S [644,656,703,767,831,890,1005,645,800,708] 19433730576) (S [644,656,657,703,831,878,959] 10340480001)) (B 36344967696 444 4564521216 [] (B 36344967696 506 4581298192 [146,464] (S [548,600,698,703,800,904] 27941749296) (B 36344967696 510 4581298448 [66,150,468,386,475,89] (B 36344967696 176 269549568 [242,334,268] (S [644,686,750,943] 31814136321) (B 36344967696 240 286326784 [270] (B 36344967696 304 4296081408 [370,206,140] (S [759,943,967,581,609] 19451425281) (C [284,300,396,176,136,40,168,24,56,184,312,408,20,148,392,180,12,304,44,172,28,156,60,641,664,792] 444)) (S [641,762,772,814,943] 36092326401))) (S [766,893,894,896,642,769] 27137373216))) (B 36344967696 510 4581298448 [150,468,386] (S [656,657,698,702,703,955] 10342446081) (S [831,893,894,895,896,897,912,769] 26381342736)))) (B 32050000400 424 537923584 [] (B 32050000400 328 285216768 [] (S [641,657,785] 31423940706) (B 32050000400 72 16781312 [52] (S [641,657,703,878,896,897,948,949,1002,960] 26445443841) (B 32050000400 407 536936721 [] (B 32050000400 362 286265360 [320,351] (S [582,785,1006,644,787] 32297591616) (B 32050000400 476 553718016 [] (S [608,612,772,957,960,1002,578] 9989288961) (B 32050000400 506 554766352 [82,464] (B 32050000400 278 268501264 [129,211,280,171,253,226] (S [772,773] 31748272656) (S [656,698,730,771,784,785,895] 28004589936)) (S [580,592,596,612,898,991,960] 5741507616)))) (B 32050000400 476 553718016 [] (B 32050000400 362 286265360 [320,156,351] (S [656,657,957,1017,1019,548,593,595,600,780,720] 10859271696) (B 32050000400 458 553652240 [] (B 32050000400 434 537985040 [] (S [564,770,898] 28039262736) (B 32050000400 498 554762256 [] (S [834] 28039262736) (S [564,656,976,1018] 28036121376))) (S [960,976,1002] 23105926176))) (B 32050000400 479 553718033 [70,448,490,494,4,46,66,452,27,428,413,475,120] (C [] 479) (S [580,592,596,612] 23144645121)))))) (B 32050000400 488 554700800 [] (B 32050000400 322 285212688 [] (B 36344967696 36 1048832 [358,445,88] (S [986,1018] 28039262736) (B 36344967696 132 268435712 [454,174] (S [584,657,784,785,826,827,831,890,912,800] 26448573456) (B 36344967696 196 285212928 [238] (S [784,826,983] 31459804176) (B 36344967696 356 4312793344 [] (S [608,656,1007,1018,1020,664] 10037523216) (S [784,785,831,1006] 30711034896))))) (B 32050000400 36 1048832 [445,88] (S [1018] 28039262736) (B 32050000400 366 286265616 [324] (S [656,736,766,767,897,912,1007,641] 10276263696) (B 32050000400 475 553717777 [66] (S [192,332,80,136,72,276,24,216,344,68,20,148,212,12,204,28,320,92,560,587,588,595,596,600,664,708,762,890,1022,720,848] 22421987856) (S [330,394,266,136,402,24,322,216,344,408,194,18,210,10,138,74,202,26,600,608,703,704,831,832,894,896,904,959,1022,672,800,840,928,712] 10036021056))))) (B 32050000400 407 536936721 [] (B 32050000400 48 1114112 [76] (S [641,642,643,657,718,719,769,896,898,912,972,974] 35001693456) (B 32050000400 398 536875280 [] (B 32050000400 88 16846848 [36,445] (C [132,20,148,277,18,6,22,17,5,21,149,3,276,19,260,7,23,641,645,646,656,657,769,773,784] 407) (B 32050000400 418 537919504 [] (B 32050000400 444 537989376 [] (S [608,612,642,772,904,564] 10256675841) (B 32050000400 504 554766336 [] (S [584,592,596,771,895,1022,864,664,769] 23224328496) (S [642,784,896] 26899673616))) (B 32050000400 504 554766336 [] (S [608,770,771,895,864,664,769] 28004786496) (B 32050000400 506 554766352 [464] (S [643,656,698,703,770,786,645] 36043174416) (S [624,784,831,912,959] 26899673376))))) (B 32050000400 504 554766336 [] (S [643,767,771,784,785,895,736,792,864,664,769] 28004589936) (B 32050000400 506 554766352 [464] (B 32050000400 278 268501264 [129,280,171,253,226] (S [658,772,773,831] 31748272656) (S [656,698,771,784,785,831,895] 28004589936)) (S [784,785,896,898,900,912] 26931130656))))) (B 32050000400 444 537989376 [] (B 32050000400 439 537985297 [] (B 32050000400 280 268505088 [164,129,310,171,253,275,89] (S [560,578,580,588,742,863,991,582] 31464112656) (S [560,608,612,804] 10256675841)) (S [608,612,831,904,564] 26667860001)) (B 32050000400 504 554766336 [] (B 32050000400 418 537919504 [] (B 32050000400 246 286327056 [] (S [584,960,991,582] 36092322576) (B 32050000400 255 286331153 [213,131,224,280,411,129,282,2,84,126,171,253,169,86,215,502,40,226,416,506,29,445,447,90,500,88,276,466,464,278,318,407,36,38,316,405,165,217,219,167] (C [] 255) (S [656,657,736,792,864,641,664] 34382230626))) (B 32050000400 482 554696720 [] (S [766,784,894,897,959,770,928,736,767,792] 10271347056) (B 32050000400 221 285282561 [] (S [641,657,704,705,708] 35473552656) (B 32050000400 502 554762512 [] (S [580,959,960,991,582,928,944,584,600,548,564] 21885240096) (S [580,959,1022] 5779112496))))) (B 32050000400 445 537989377 [36,88] (S [136,132,12,269,10,6,265,14,9,137,5,266,13,141,3,11,260,7,264,15,641,652,685,769,773,780,784,785,815,830] 27180367986) (S [612,896] 27171176961)))))))))) (B 27468640784 384 33554432 [426,508,415] (B 27468640784 276 16777728 [139,232,318] (B 31763608080 432 285278464 [76,48,270,187,460,145,221] (S [577,668] 28004794656) (S [] 26667675936)) (B 27468640784 154 16781584 [261,303] (S [592,767,848,853] 31762945056) (B 27468640784 352 17891328 [156,383,259,341] (S [720] 27736152096) (S [720] 36057846816)))) (B 27468640784 392 33558528 [] (B 27468640784 48 65792 [440,76] (S [769,845,907,911,973,989,1006] 26374002801) (B 27468640784 192 17825792 [234,223] (S [564,596,988,1006,1022] 26885707536) (B 27468640784 72 1052672 [52,444] (B 27468640784 191 16847377 [139,149,160,284,232,221] (S [770,822,890,1018] 31814013456) (S [639,641,661,693,973,1002] 6533891616)) (B 27468640784 250 17895696 [208] (S [608,612,958] 36342931776) (B 27468640784 255 17895953 [213,131,224] (S [1003] 32316408096) (S [592,624,943,958] 36342878496)))))) (B 27468640784 221 17830401 [] (B 31763608080 240 17891584 [] (B 36344967696 494 4581232912 [452] (B 36344967696 374 4312858896 [] (S [560,592,641,704,705,834,564] 35473552656) (S [704,746] 5710709616)) (B 36344967696 510 4581298448 [270,468,386] (S [580,608,612,704,974,560,588] 27133444866) (S [592,704,708,894,770,991,960] 34686198336))) (B 31763608080 160 16842752 [191,149,72,232,52,139] (B 31763608080 506 286331152 [274,434,346,464] (S [772,878,836] 35743220496) (B 31763608080 510 286331408 [458,278,438,350,468,386] (S [590,686,750,769] 31814136321) (S [784] 6498314016))) (B 31763608080 232 17895424 [] (B 31763608080 242 17891600 [] (B 36344967696 494 4581232912 [262,452] (S [706,560,588] 34751259651) (B 36344967696 510 4581298448 [268,278,468,386] (S [641,705,927] 22383456321) (S [624,894,770] 35189514816))) (B 31763608080 506 286331152 [274,464] (B 36344967696 247 286327057 [] (S [612,645,657,705,588,600,548] 34667259696) (S [198,178,210,146,20,162,116,180,34,98,18,82,50,114,6,38,102,22,160,592,608,624,688,704,706] 35189514816)) (B 31763608080 246 17891856 [] (B 31763608080 450 286261264 [] (B 31763608080 472 286265600 [] (S [548,584,642,832,664,581] 35557548816) (B 31763608080 504 286331136 [272,314] (S [548,600] 23743308816) (S [1022] 22422110736))) (B 31763608080 482 286326800 [] (S [584,597,642,864,1015,564,706,769,800] 32262858321) (S [584,597,894,564,770,1002] 36340843296))) (B 31763608080 247 17891857 [] (B 31763608080 472 286265600 [] (S [549,584,641,704,912,1021,897] 10276263696) (B 31763608080 504 286331136 [272,314] (C [80,24,153,20,137,12,28,92,17,9,25,5,21,136,13,144,29,548,577,581,584,588,593,600,644,660] 221) (B 31763608080 510 286331408 [278,468,386] (S [581,645,657,660,702,720,588,600,974,986] 36091220481) (S [645,657,705,720,894,588,770,1002] 36342878496)))) (B 31763608080 510 286331408 [278,468,386] (B 31763608080 48 65792 [434,462,76,145,187,139] (B 36344967696 365 4312797441 [289] (B 36344967696 173 269488385 [] (S [832] 31751221761) (S [644,686,832] 36045140481)) (S [644,686,769,832,845,943] 31279362561)) (S [580,588,612,750] 27230765826)) (S [766,894,770] 35189515296)))))) (B 31763608080 506 286331152 [464] (S [592,704,708,767] 34686198336) (B 31763608080 510 286331408 [468,386] (B 31763608080 456 286265344 [54] (S [560,705] 35256680961) (S [703,704,708,746,750,800,831,661] 23143662081)) (S [704,720,767,894,770,991,960] 34686198816)))))) (B 27468640784 253 17895937 [129,171] (B 31763608080 154 16781584 [] (B 36344967696 388 4563403008 [430] (S [580,608,624] 35821863696) (B 36344967696 412 4563472640 [] (S [564,578,580,593] 36276614736) (B 36344967696 510 4581298448 [356,468,386,485] (S [581,943] 19451425281) (S [192,144,396,136,404,24,152,388,216,132,408,20,392,212,12,204,28,156,92,564,588,593,608,652,660,780,792,959,788] 35018466576)))) (B 31763608080 410 285217040 [] (B 36344967696 288 4296015872 [417,319,277] (S [192,144,396,136,404,276,24,216,132,20,392,212,12,204,28,320,92,561,580,581,588,600,612,652,660,664,780,786,792,1018,557,720] 23207621136) (B 36344967696 418 4564451344 [] (S [160,144,396,136,40,24,56,184,132,408,20,392,180,12,44,172,28,288,60,192,404,216,212,204,92,585,588,600,652,660,664,780,792,959,1003,1022,788,832] 26381661441) (S [142,24,154,20,138,12,28,92,18,10,26,132,6,22,136,14,144,30,548,549,564,578,584,588,600,612,652,660,664,959] 35820618336))) (B 31763608080 250 17895696 [208,45] (S [581,772,780,959] 32281866321) (B 31763608080 442 285282576 [400] (S [580,608] 35541824016) (B 31763608080 506 286331152 [464] (S [660] 36043174416) (B 31763608080 510 286331408 [468,386] (S [581,720] 19451425281) (S [20,34,18,50,6,38,22,65,33,17,5,21,3,35,19,7,23,548,549,560,561,564,578,580,592] 36290450976))))))) (B 27468640784 242 17891600 [] (B 36344967696 119 17891601 [] (B 36344967696 160 269484032 [82,191,37,149,154] (S [566,577,580,859,895,987,1019,833,853] 34450391601) (B 36344967696 232 286265344 [] (B 36344967696 494 4581232912 [262,452] (S [706,720,560,588] 21885239856) (B 36344967696 510 4581298448 [278,268,468,386] (S [704,831] 23680401921) (S [624,894,770] 35189514816))) (B 36344967696 490 4581232656 [448,479] (S [560,608,769] 35754767376) (B 36344967696 510 4581298448 [268,468,386] (S [580,609,769] 13960046466) (S [894] 34686198816))))) (B 36344967696 238 286265616 [196] (B 36344967696 378 4312862736 [336] (S [578,672] 36092326416) (B 36344967696 510 4581298448 [314,272,268,468,386] (S [608,654] 35775787521) (S [548,894] 34716661536))) (B 36344967696 490 4581232656 [448,479] (S [560,608,769] 35754767376) (B 36344967696 494 4581232912 [452] (S [706,560,588] 21885239856) (B 36344967696 510 4581298448 [268,468,386] (S [639] 35169395991) (S [624,639] 35283886656)))))) (B 27468640784 226 17891344 [] (B 31763608080 160 16842752 [66,191,149,215] (B 31763608080 506 286331152 [440,346,280,464] (S [] 35289121296) (S [48,40,24,56,36,20,265,12,44,28,60,33,17,9,41,25,5,21,53,13,29,772,780,784,792,843,847,875,1003,1007,1021,1341,895,897,853] 14296768641)) (B 31763608080 506 286331152 [280,464] (B 36344967696 245 286327041 [] (S [560,641,747,705,564] 35473552656) (S [592,639] 34686198336)) (B 31763608080 245 17891841 [] (B 31763608080 458 286265360 [] (S [548,747,894,705,770,564] 34719622176) (B 31763608080 510 286331408 [284,468,386] (S [564,641,705,762,772,814] 23160435201) (S [597,704,747,705] 36290581536))) (B 31763608080 510 286331408 [284,468,386] (S [596,639,641,999] 26877638421) (S [639,894] 34686198816))))) (B 27468640784 234 17895440 [192,223] (B 31763608080 424 285282304 [] (B 31763608080 246 17891856 [54] (S [582,596,894] 36026401296) (B 31763608080 502 286327312 [310] (B 31763608080 352 269549568 [150,383,73,341,259,451] (S [583,664] 28039262736) (S [564,597,726,848,1021] 30442599456)) (S [598] 36324131376))) (B 31763608080 506 286331152 [314,272,464] (S [48,20,34,18,50,6,38,22,65,17,5,21,66,3,35,19,68,7,80,23,545,548,564,582,594] 36294762816) (B 31763608080 119 1114641 [] (S [] 34414420311) (B 31763608080 510 286331408 [318,276,468,386] (S [141,40,24,56,153,20,52,12,44,28,60,17,9,41,25,132,5,21,136,13,144,29,585,652,662,664,668] 36057858561) (S [] 36294770976))))) (B 27468640784 250 17895696 [208] (S [] 34414421781) (B 27468640784 246 17891856 [] (B 31763608080 160 16842752 [86,191,149] (S [624,862,1021] 35758830096) (B 31763608080 418 285278224 [] (B 31763608080 194 17825808 [52,72,490,296,448,500,479,407,285] (C [] 194) (S [548,564,584,600,1002] 36340843296)) (B 31763608080 482 286326800 [] (S [548,642,864,895] 34382242866) (B 31763608080 506 286331152 [464] (S [656,698,704,706,769,1015] 36091220496) (S [548,894] 34719810336))))) (B 27468640784 247 17891857 [] (B 31763608080 418 285278224 [] (B 31763608080 506 286331152 [88,464,36,500,211] (S [578,656,660,698] 28038218256) (B 31763608080 383 269554193 [341,259,352] (S [24,262,20,266,12,28,92,18,10,74,26,6,22,264,14,30,326,338,274,386,212,340,404,324,210,336,198,320,384,563,564,565,580,581,582,584,588,590,592,594,602,623,660,704,706,796,847,995,1374,545,560,577,619] 14365648656) (S [564,584,672] 31005697056))) (B 31763608080 482 286326800 [] (S [642,736,864] 31005697056) (B 31763608080 498 286327056 [] (S [658,752,864] 31005697056) (B 31763608080 510 286331408 [468,386] (S [644,660,686,702,832] 23459279361) (S [894] 34719810096))))) (B 27468640784 506 34672912 [464] (B 32050000400 36 1048832 [500,88,418] (S [656,698,985] 6047478336) (B 32050000400 509 554766593 [45,385,427] (S [153,169,201,137,177,40,104,24,161,56,120,184,216,17,168,113,9,41,25,57,656,664,672,688,712,864,1273] 35002991376) (S [] 5677286256))) (B 27468640784 255 17895953 [213,131,224] (S [894] 31005697056) (B 27468640784 119 1114641 [] (B 27468640784 272 16777472 [314] (S [577] 31760466816) (B 27468640784 240 17891584 [] (S [592,766] 35169396081) (B 27468640784 160 16842752 [191,149] (C [48,36,20,34,18,50,6,38,22,33,17,5,21,53,3,35,19,7,23,566,580,582,584,592,594,564] 119) (B 27468640784 490 34672656 [448,479] (S [583,770,560] 35557552656) (B 27468640784 510 34673168 [468,386] (S [704] 35807244801) (S [766] 35189515296)))))) (S [639,766] 35169395991)))))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_21 : checkCert 9 5 512 511 [42,124,31] [(27468640784,[16781313,16781312,16781569]),(4581228544,[34,2,3,4])] c_9_5_21 = true := by decide +kernel
private def c_9_5_19 : Cert := B 27468640784 137 16781313 [] c_9_5_20 c_9_5_21
private lemma h_9_5_19 : checkCert 9 5 512 511 [42,124,31] [(27468640784,[16781312,16781569]),(4581228544,[34,2,3,4])] c_9_5_19 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_20 h_9_5_21
private def c_9_5_17 : Cert := B 27468640784 136 16781312 [] c_9_5_18 c_9_5_19
private lemma h_9_5_17 : checkCert 9 5 512 511 [42,124,31] [(27468640784,[16781569]),(4581228544,[34,2,3,4])] c_9_5_17 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_18 h_9_5_19
private def c_9_5_15 : Cert := B 27468640784 153 16781569 [] c_9_5_16 c_9_5_17
private lemma h_9_5_15 : checkCert 9 5 512 511 [42,124,31] [(4581228544,[34,2,3,4])] c_9_5_15 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_5_16 h_9_5_17
private def c_9_5_23 : Cert := (B 27182371072 90 65809 [] (B 36344967696 288 4296015872 [378,496,319] (B 36344967696 262 4294967568 [57,470] (S [40,36,12,34,10,42,6,38,14,33,9,41,5,37,13,45,3,11,7,15,556,580,584,588,642,766,558] 31279174416) (B 36344967696 406 4563468560 [] (S [616,727,729,731,733,786,1015,557] 8680327041) (B 36344967696 438 4564517136 [150] (S [584,616,642,766,786] 32317198896) (S [616,726,733,734,782,786,990,557] 6483629616)))) (B 36344967696 296 4296019968 [504] (B 36344967696 436 4564517120 [] (B 36344967696 228 286261504 [] (S [578,765,766,894,1014,770] 31813874976) (S [578,731,641] 5408913456)) (B 36344967696 254 286331152 [164,46,130,426] (S [584,744,772,832] 31545762576) (S [584,726] 35823706416))) (B 36344967696 318 4296085776 [] (B 36344967696 46 1052944 [272,254,164,130,402,436] (C [] 402) (S [731] 35754435591)) (B 36344967696 254 286331152 [164,46,130] (B 36344967696 432 4564516864 [] (S [584,1011] 10825725456) (S [552,568,772,784] 23744110896)) (B 36344967696 382 4312862992 [292,258,466,500] (S [568,580] 23492702736) (B 36344967696 510 4581298448 [420,302,386] (S [758,762,772,862,987] 18882244866) (S [731] 35754612336))))))) (B 27182371072 138 1048593 [] (B 36344967696 232 286265344 [] (B 36344967696 272 4295032832 [504,410,296] (S [577,580,584,715,718,750,987,990] 31763628816) (B 36344967696 230 286261520 [] (B 36344967696 288 4296015872 [426,496,319] (S [719,734,759,766] 18932257296) (B 36344967696 416 4564451328 [447,309] (S [20,131,18,50,6,38,22,17,49,5,37,21,53,3,148,19,7,23,24,10,42,26,9,41,25,11,27,12,14,295,104,301,74,106,70,102,289,110,73,105,69,101,13,290,300,332,99,292,296,15,79,47,294,288,546,548,551,552,555,556,557,558,563,566,569,570,580,608,612,647,662,699,771,772,779,781,782,792,794,814,1002,1004,1018,1020,1207,1339,588,644,770,776,788,926,1006,545,610] 31278379536) (B 36344967696 472 4580249600 [264,494,262,356,470] (S [580,954,568] 31814136336) (S [672,1020] 23743316256)))) (B 36344967696 242 286326800 [34] (S [776,991,1002,1016,1018,853,864] 31009948176) (B 36344967696 466 4580245520 [258,490,382,352,30,383,353,1,125,259,491,467,233,139,209] (C [] 466) (B 36344967696 498 4581294096 [290] (S [672] 32299696416) (S [765,1018] 35458011696)))))) (B 36344967696 160 269484032 [191,53] (B 36344967696 432 4564516864 [272,410] (S [580,584,588,568] 35775541776) (S [40,36,12,34,10,42,6,38,14,33,9,41,5,37,13,45,3,7,39,15,555,556,558,588,612,750] 36311544096)) (B 36344967696 272 4295032832 [410] (S [548,580,584,612,686,687,750,766,564] 28039262736) (B 36344967696 496 4581294080 [288,426,319] (S [987,779,564] 36326228256) (B 36344967696 504 4581298176 [296] (B 36344967696 228 286261504 [] (S [548,608,644,766,987,779] 18932376336) (B 36344967696 484 4581228800 [] (S [548,612,832] 35539854096) (S [1006] 35742233616))) (S [548,612,1018] 35539857936)))))) (B 27182371072 154 1048849 [] (B 36344967696 288 4296015872 [442,496,319] (B 36344967696 274 4295032848 [45,168,253,85,129,403,417,373] (C [] 85) (S [612,734,766] 32317199136)) (B 36344967696 368 4312858624 [] (B 36344967696 168 269488128 [] (S [765,893,895,1011,641,769,771,1009,801] 35752711206) (B 36344967696 424 4564455424 [] (S [734,955,958,801,804,1009,641] 35804967681) (B 36344967696 426 4564455440 [] (S [548,612,648,703,734,766,580,672,778,986,832] 28039262496) (S [608,612,703,734,959,1020] 36325901856)))) (B 36344967696 374 4312858896 [] (S [580,608,648,731,772,804,836] 23641470816) (B 36344967696 510 4581298448 [356,302,386] (S [726,927,773] 14369039361) (S [612,1018] 35806910256))))) (B 27182371072 410 17826065 [] (B 36344967696 132 268435712 [] (S [36,12,10,42,6,38,14,9,41,5,37,13,3,68,7,545,546,552,556,560,577,578,584,588,608,612,765] 36307350816) (B 36344967696 388 4563403008 [] (B 36344967696 46 1052944 [254,130,280] (S [935,547] 31717610256) (B 36344967696 160 269484032 [191] (S [784,942,990,580,568] 27186967056) (B 36344967696 228 286261504 [] (S [766,1005] 23154751536) (S [608,990] 36325179696)))) (B 36344967696 123 17895441 [] (B 36344967696 362 4312797200 [] (B 36344967696 136 268439552 [274] (C [40,24,89,18,50,10,42,26,90,17,49,9,41,25,3,88,19,72,11,80,27,560,577,578,580,568] 123) (B 36344967696 254 286331152 [46,130,280] (C [24,56,34,18,50,10,42,26,58,90,17,49,9,41,25,66,3,88,19,11,43,27,552,560,564,584] 123) (S [] 36290520096))) (B 36344967696 490 4581232656 [] (B 36344967696 360 4312797184 [130,280,254,46] (C [24,56,34,18,50,10,42,26,58,90,17,49,9,41,25,66,3,88,19,11,43,27,552,560,564,584] 123) (B 36344967696 424 4564455424 [66,57] (S [24,56,154,20,138,12,146,28,60,34,18,50,10,42,26,58,6,38,22,14,144,552,560,648,672,766,800] 28039262736) (S [610,770,864] 32268239136))) (B 36344967696 383 4312862993 [260,259,352,467,468] (C [24,67,89,18,50,10,42,26,90,17,49,9,41,25,3,35,19,11,80,27,552,560,563,569,570] 123) (S [608,612,770] 32263988256)))) (B 36344967696 470 4580245776 [262] (B 36344967696 288 4296015872 [496,319,57] (S [642,648,731,1019,609,871] 23491535376) (B 36344967696 420 4564451584 [] (S [608,642,942] 35822585376) (B 36344967696 484 4581228800 [] (S [580,612,642,832] 36324860976) (S [552,959] 23742268176)))) (B 36344967696 254 286331152 [46,130,280] (S [577,676,979,987] 27737077776) (S [612] 36273677616)))))) (B 27182371072 136 1048592 [] (B 31763669248 510 286331153 [374,302,386] (S [608,726,734] 35759006721) (S [40,12,10,42,6,38,14,9,41,5,37,13,3,11,7,72,15,545,546,548,556,560,577,578,580,588,765,770] 36307350816)) (B 27182371072 392 17825808 [] (B 31763669248 470 286265361 [262] (B 36344967696 288 4296015872 [496,319,57] (S [975] 31465955856) (S [552,580,642,766,943,568] 31814013456)) (B 31763669248 254 17895697 [46,130] (S [548,560,564] 26981265936) (B 31763669248 72 1048832 [52,444] (S [769,770,821,1014] 6283343136) (B 31763669248 160 16842752 [191] (S [] 36342928416) (B 31763669248 232 17891584 [] (S [144,132,20,148,18,146,6,134,22,150,17,145,5,133,21,149,3,19,7,23,612,641,642,767,1004,1016,1020,1021,643,772,784] 23137306656) (S [608] 36326228256)))))) (B 27182371072 474 17891601 [266] (B 36344967696 288 4296015872 [496,319,53] (S [578,584] 31010931216) (B 36344967696 360 4312797184 [] (S [552,584,642,766,831] 32314184256) (S [548,608,642,895] 35805808416))) (B 27182371072 119 69906 [] (B 31763669248 254 17895697 [46,130] (C [20,34,18,50,6,38,22,54,86,17,49,5,37,21,66,3,84,19,7,39,23,548,560,564,568,580] 119) (B 31763669248 510 286331153 [302,386] (S [] 36272629041) (S [1020] 36273677616))) (B 27182371072 254 1118497 [46,130] (B 31763669520 440 285282560 [] (S [80,330,112,306,338,24,88,120,66,34,18,82,50,114,10,74,42,106,26,90,58,568,608,616,792] 32299370016) (B 31763669520 320 269484032 [450,366,351] (S [160,144,396,176,136,404,24,152,388,184,132,408,20,148,392,180,12,44,172,28,288,60,652,676,680] 27786498576) (B 31763669520 504 286331136 [296,426] (S [80,24,88,20,84,12,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,564,580,584,588,744] 31545762576) (S [568,580,776] 27988021536)))) (B 27182371072 510 17895713 [302,386] (S [] 36289406241) (S [1020] 36290454816)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_23 : checkCert 9 5 512 511 [208,124,31] [(13725929728,[273]),(4581228544,[34,2,3,4])] c_9_5_23 = true := by decide +kernel
private def c_9_5_25 : Cert := (B 27468702224 232 17891584 [] (B 36344967696 160 269484032 [72,191,52,145,217,139] (S [] 35255513601) (B 36344967696 272 4295032832 [504,318] (S [80,24,20,12,28,92,18,82,10,74,26,6,70,22,14,78,548,552,578,580,584,588,596,600,644,648,704,750] 35823952656) (B 36344967696 464 4580245504 [510,278,386] (B 36344967696 76 16781568 [462,434,48] (S [703,704,983,657] 23743316481) (B 36344967696 77 16781569 [463] (S [552,608,831,832,656] 35775787521) (S [548,552,987] 36327272481))) (B 36344967696 173 269488385 [] (B 36344967696 90 16846864 [] (B 36344967696 68 16777472 [56] (S [642,656,698,751,959] 34698581856) (B 36344967696 468 4580245760 [] (S [552,578,704,772] 35473405296) (B 36344967696 500 4581294336 [] (B 36344967696 452 4580180224 [48,76] (S [644,770,895,896] 18930414096) (S [552,560,596,644,772,832] 31545766416)) (B 36344967696 508 4581298432 [276,384,474,430,415,139] (S [578] 35537622816) (S [552,578] 35536720656))))) (B 36344967696 282 4295036944 [] (B 36344967696 492 4581232896 [260] (S [584,612] 31813091856) (S [548,552,584,612,645,863,927,991,896] 31813084176)) (B 36344967696 346 4311814160 [] (B 36344967696 384 4563402752 [430,508,415,276,139] (S [673,1019,880,652] 31744086816) (S [548,552,600,645,770,991] 32316396576)) (B 36344967696 378 4312862736 [] (B 36344967696 432 4564516864 [] (S [560,770,943] 26108647536) (B 36344967696 496 4581294080 [] (S [560,624] 36343730946) (B 36344967696 508 4581298432 [276,384,430,415,139] (S [548,624] 23459279136) (S [548,560,644,786,832,959] 31545766416)))) (S [552,959] 35453817456))))) (B 36344967696 496 4581294080 [] (B 36344967696 246 286327056 [] (S [560,580,584,800,1022] 31813091856) (S [894,1018] 34702053936)) (B 36344967696 500 4581294336 [] (B 36344967696 264 4294971392 [] (C [308,160,404,224,208,176,240,196,464,164,228,20,212,180,116,560,564,580,592,596,612,624,644,656,895,864] 500) (S [584,800,564] 31813084176)) (B 36344967696 508 4581298432 [276,384,430,415,139] (B 36344967696 242 286326800 [] (S [592,608] 27985924896) (S [166,198,178,210,20,84,52,116,180,212,148,18,82,50,114,6,70,38,102,22,160,54,608,612,624] 34702053936)) (B 36344967696 509 4581298433 [277,385,431] (S [293,325,104,297,265,12,289,44,108,300,332,9,73,41,105,5,69,37,101,13,45,548,608,648,761,780,800,863,1389,832] 31242682896) (S [552,765,641] 35541820161))))))))) (B 27468702224 234 17891600 [] (B 36344967696 322 4311744528 [] (B 36344967696 146 268501008 [] (S [548,584,612] 36089177136) (B 36344967696 466 4580245520 [144,190] (S [548,959,1019,785,831,800] 23492702736) (B 36344967696 237 286265601 [] (S [584,616,656,672] 36038988576) (S [166,198,178,210,146,20,194,116,66,212,98,18,82,50,114,6,70,38,102,22,54,552,596,608,616,624,672,1018] 35458011696)))) (B 36344967696 450 4580179984 [] (B 36344967696 72 16781312 [162,52,502,340] (C [] 340) (B 36344967696 378 4312862736 [] (S [578] 36342939936) (B 36344967696 506 4581298192 [56,272,318,68,340,262] (C [] 340) (S [578,616,642] 32316396576)))) (B 36344967696 189 269553921 [] (B 36344967696 272 4295032832 [506,318] (C [48,24,20,12,44,28,60,17,49,9,41,25,5,37,21,13,45,29,545,548,552,568,584,644,648,564] 189) (B 36344967696 274 4295032848 [] (B 36344967696 162 269484048 [72,346,52,137,411] (S [589,896,1006,960] 35536597776) (S [166,198,178,210,146,20,162,116,212,18,82,50,114,6,70,38,102,552,578,608,616,624,660,672,704,706,736] 35535671856)) (B 36344967696 466 4580245520 [] (B 36344967696 290 4296015888 [] (S [166,198,178,210,20,162,116,34,98,18,82,50,114,6,70,38,102,22,54,578,584,608,612,624,672,706] 36340835376) (B 36344967696 418 4564451344 [] (S [642,672,800,943,960,897,1021,832] 31700890176) (S [578,592,770,896,912,960,1019,785,831] 27674358336))) (B 36344967696 498 4581294096 [] (S [548,592,674,832,896,959] 6534083616) (B 36344967696 502 4581294352 [] (S [564,578,610,704,736] 35452707696) (B 36344967696 510 4581298448 [276,464,386] (S [552,831] 14635450881) (S [166,198,178,210,20,116,212,18,82,50,114,6,70,38,102,22,54,552,578,596,608,612,624,660,672,706] 35457028656))))))) (B 36344967696 486 4581228816 [] (B 36344967696 253 286331137 [129,175] (C [192,160,390,132,196,450,164,228,130,292,324,226,6,70,198,38,166,102,546,568,578,580,610,612,646,736] 486) (B 36344967696 509 4581298433 [385,431] (S [165,197,133,169,201,137,12,161,44,108,172,204,9,73,41,105,5,69,37,101,13,45,608,610,652,672,674,781,802,1261,653] 35539857936) (S [896] 6550794816))) (B 36344967696 253 286331137 [129,175] (B 36344967696 510 4581298448 [276,464,386,405] (S [142,24,134,20,84,12,146,28,92,18,82,10,74,26,132,6,70,22,136,14,78,30,568,578,580,584,832,1246] 31545766401) (S [192,160,408,144,208,176,136,200,168,232,24,216,184,120,552,560,564,568,584,592,600,616,624,664,736,752] 35520934416)) (B 36344967696 494 4581232912 [260,448,479,219] (S [36,20,18,50,6,38,22,17,49,5,37,3,68,116,82,114,70,102,54,118,81,113,69,101,21,194,117,180,212,99,19,164,196,132,7,176,39,23,87,55,545,546,552,560,568,577,578,584,592,596,597,598,608,610,612,624,656,662,564,1012] 35289121296) (B 36344967696 510 4581298448 [276,464,386] (S [163,195,131,177,209,18,82,50,178,210,146,17,81,49,113,3,176,208,99,19,608,641,672,703,704,927,657] 35539849266) (S [552,894] 34736513856)))))))) (B 27468702224 72 1048832 [52] (B 32050000400 448 553648128 [500,494,479,407,422] (S [641,656,672] 36040962576) (B 32050000400 452 553648384 [] (S [546,642,694,959] 36325167936) (B 32050000400 484 554696960 [] (B 32050000400 186 269553680 [] (S [641] 36040037136) (B 32050000400 504 554766336 [432] (S [48,40,24,56,18,50,10,42,26,58,17,49,9,41,25,3,19,136,11,545,546,642,644,656,672,694,864,664] 36011528976) (B 32050000400 506 554766352 [434] (S [136,24,18,10,26,17,9,25,3,19,264,11,27,546,641,642,656,658,672,702,703,767,769,770,784,786,895,959,643,650,657,771] 22117118736) (S [642,656,672,694,896] 36091281696)))) (B 32050000400 492 554701056 [420] (B 32050000400 368 286326784 [] (S [767,769,784,800,736] 27721736976) (S [641,656,672,702,703,767,895,864] 26983151376)) (B 32050000400 508 554766592 [456,436,384,430,415] (S [646,792,802,895,647,652] 18663022896) (B 32050000400 510 554766608 [458,438,464,386] (B 32050000400 140 268439808 [370] (B 36344967696 269 4294971649 [] (B 36344967696 424 4564455424 [86] (S [672,733] 36057858561) (B 36344967696 119 17891601 [67,207,135] (B 36344967696 213 285278465 [] (S [] 31466078721) (S [546] 35759997441)) (S [751,983,705] 35288138241))) (B 36344967696 284 4295037184 [226] (B 36344967696 301 4296020225 [] (B 36344967696 335 4311748881 [263] (S [641,656] 27186967041) (S [] 31480885761)) (S [545,734,769,800,821] 31748272641)) (B 36344967696 317 4296085761 [265] (S [] 31512343041) (S [734,750,769,800,821] 31764001281)))) (B 32050000400 141 268439809 [] (B 36344967696 284 4295037184 [226] (B 36344967696 301 4296020225 [] (B 36344967696 335 4311748881 [263] (S [641,656] 27186967041) (S [] 31480885761)) (S [545,662,734,769,800,821] 31748272641)) (B 36344967696 317 4296085761 [265] (S [] 31512343041) (S [662,734,750,769,800,821] 31764001281))) (B 32050000400 156 268505344 [354] (B 36344967696 173 269488385 [] (B 36344967696 207 285217041 [135] (S [769,784] 27187950081) (S [] 35775787521)) (S [545,641,672,693] 36043174401)) (B 32050000400 189 269553921 [137] (S [662,734] 35807244801) (S [641,672,693] 36058903041))))) (S [642,656,672,694] 36090229776))))))) (B 27468702224 192 17825792 [238,223] (B 31763669520 456 286261504 [264] (S [560,564,596,612] 18658768656) (B 31763669520 378 269553936 [] (S [548,552,596,612] 10825905936) (B 31763669520 506 286331152 [314] (S [80,72,24,68,20,12,28,92,66,18,82,10,74,26,6,70,22,14,78,30,548,552,596,600,612,650,674,730,754,772,776,786,959] 31545766416) (B 31763669520 510 286331408 [272,318,464,386] (S [546,589,738,754] 31511290881) (S [] 32316396576))))) (B 27468702224 456 34603264 [] (B 32050000400 484 554696960 [] (B 32050000400 274 268501008 [] (S [548,767,736] 31731491856) (B 32050000400 466 553713680 [] (B 32050000400 86 16843024 [] (B 32050000400 194 285212688 [272,318] (S [548,672,796] 23744360976) (B 32050000400 418 537919504 [] (S [546,548,578,642,648,1006,588,560] 23744360976) (S [546,548,552,592,648] 23741215776))) (B 32050000400 246 286327056 [] (S [548,552,560,776] 35822912016) (S [548,552] 36341814576))) (B 32050000400 237 286265601 [] (S [644,1021,784] 5405771376) (B 32050000400 498 554762256 [] (S [552] 36341829936) (S [546,612,767,894,1022] 17590276896))))) (B 32050000400 246 286327056 [] (S [776] 32315359536) (B 32050000400 486 554696976 [] (B 32050000400 466 553713680 [] (B 32050000400 132 268435712 [354] (S [552,560,890,1018] 36057858576) (S [564,672,834,656] 36090229776)) (B 32050000400 221 285282561 [] (S [548,612,770] 21869511456) (S [548,612] 21885240096))) (B 32050000400 502 554762512 [] (B 32050000400 221 285282561 [] (S [548,552,596,770] 21869511456) (S [548,552,596] 21885240096)) (S [] 36341879856))))) (B 27468702224 488 34668800 [] (B 32050000400 132 268435712 [] (S [552,784,800] 31812039696) (B 32050000400 190 269553936 [144] (S [552,800] 31812043536) (S [552,672] 36090229776))) (B 27468702224 384 33554432 [430,508,415] (B 27468702224 368 17895424 [140,275,290] (S [568,767] 27737469216) (B 27468702224 48 69632 [460,432,76] (S [767] 35539857696) (S [767,792,895] 28005572976))) (B 27468702224 448 34603008 [494,479] (S [291,168,297,393,10,42,170,298,394,9,41,169,3,296,392,163,11,43,548,552,568,592,596,600,650,651,674,778,779,802] 18878066946) (B 27468702224 250 17895696 [] (B 36344967696 510 4581298448 [260,464,386] (S [72,24,68,20,12,28,92,17,81,9,73,25,132,5,69,21,13,29,552,560,577,588,592,596,600,648,656,987,989] 8660613201) (S [] 32316408096)) (B 27468702224 490 34668816 [] (B 32050000400 502 554762512 [] (B 32050000400 136 268439552 [354,148] (S [548,560,578,726] 23744360976) (S [656,672] 36091274256)) (S [] 36341879856)) (B 27468702224 506 34672912 [] (S [] 36341879856) (B 27468702224 510 34673168 [464,386] (B 27468702224 160 16842752 [350,191,145] (B 31763669520 77 1049089 [237,463] (S [1011,547] 35807244801) (B 31763669520 111 1114641 [65,225,451] (C [80,72,24,262,68,20,266,12,274,28,92,66,18,82,10,74,26,6,70,22,14,78,30,598,602] 350) (B 31763669520 367 269550097 [321,481] (B 31763669520 205 17826305 [] (S [547] 35807244801) (S [72,68,12,10,74,6,70,14,78,65,9,73,5,69,13,77,3,67,11,132,7,136,15,588,653] 35776770561)) (B 31763669520 381 269554177 [257,417,303] (C [270,72,24,262,68,20,266,12,274,28,92,18,82,10,74,26,260,6,70,22,264,14,78,30,578] 350) (S [96,72,40,68,36,12,44,108,300,33,9,73,41,105,5,69,37,101,13,77,45,588,612,616,754,780] 31278379521))))) (B 27468702224 76 1049088 [462,434,48] (S [703,735,751,705] 13562639361) (B 27468702224 77 1049089 [463] (B 27468702224 156 16781824 [354] (B 31763669520 173 16843265 [] (S [577,592] 35775787521) (B 31763669520 189 16847361 [33,419,497] (S [565,750] 35539857921) (S [765,641] 36043174401))) (S [141,24,20,12,44,28,60,156,17,49,9,41,25,5,37,21,13,45,29,548,552,564,568,644,648] 36058903041)) (B 27468702224 221 17830401 [] (S [705,750] 35525112321) (B 27468702224 253 17895937 [129,175] (S [] 31545766401) (S [548] 35823956481)))))) (S [] 36342928416)))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_25 : checkCert 9 5 512 511 [46,124,31] [(13725929728,[4368,273]),(4581228544,[34,2,3,4])] c_9_5_25 = true := by decide +kernel
private def c_9_5_26 : Cert := (B 13725929728 40 272 [84] (B 22887342336 186 1052945 [146] (B 36344967696 320 4311744512 [466,506,360,351,267] (S [] 35823956496) (B 36344967696 456 4580184064 [] (S [] 36340712736) (B 36344967696 488 4581232640 [448,479,333,395] (S [] 35806016016) (B 36344967696 504 4581298176 [464] (S [577,704,735,1014] 34987078416) (B 36344967696 508 4581298432 [424,468,384,415,269] (S [] 35823956256) (S [735,704] 36028367376)))))) (B 22887342336 434 2101265 [] (B 32050000400 240 286326784 [] (S [577,770,854,896,980,1011,1018,1019,771,778,779,855] 31545766416) (B 32050000400 255 286331153 [171,215,131,224] (S [48,36,20,52,34,18,50,6,38,22,54,33,17,49,5,37,21,53,3,35,19,7,23,551,563,577,896,980,1011,1014] 26697943056) (S [642,726] 36327265056))) (B 22887342336 432 2101264 [] (B 27468701952 162 16842753 [246] (S [687,704,954] 35490460176) (B 27468701952 255 17895698 [171,215,131,224] (S [595,635,772,1011,1014,1016,1018,787,790] 27688190736) (S [642,726] 36323997216))) (B 22887342336 384 2097152 [468,424,508,415] (B 22887342336 346 1114385 [] (S [773] 26596562976) (S [645] 26596628256)) (B 22887342336 506 2167057 [466] (S [160,294,48,36,164,20,148,52,34,276,18,292,50,6,38,166,288,54,96,68,196,100,324,102,578,610,642,644,646,770,772,774,928] 26332320816) (B 22887342336 255 1118498 [171,215,131,224] (S [770,854] 32300414496) (B 22887342336 510 2167073 [426,470,386] (S [641,725] 36326880801) (S [20,148,18,6,22,17,5,21,3,276,19,7,23,641,642,644,645,646,656,657,658,726,769,770,772,784,1431,959] 36326946336)))))))) (B 13725929728 240 4624 [] (B 22602191104 456 1118224 [] (B 31763669248 416 285278208 [447] (S [48,40,24,89,18,50,10,42,26,58,90,17,49,9,41,25,57,3,19,72,11,80,27,568,588,596,600,1012] 10861491216) (S [] 36326228256)) (B 22602191104 448 1118208 [479] (S [48,36,20,85,18,50,6,38,22,54,86,17,49,5,37,21,53,3,19,68,7,80,23,556,564,568,596,1016] 15155471376) (B 22602191104 488 1122320 [] (B 27183489280 502 17960977 [262] (S [608,616,895] 31247905296) (B 27183489280 500 17960976 [260] (S [648,864] 31814136336) (S [616] 36341891376))) (B 22602191104 384 1114112 [508,415,268,147] (B 22602191104 66 4097 [334,450] (S [545,813,829,895,953,1019] 31279362336) (S [568,974] 26160419616)) (B 22602191104 506 1122577 [266] (S [612,863] 32316138816) (B 22602191104 504 1122576 [264] (S [48,36,20,85,18,50,6,38,22,54,86,17,49,5,37,21,53,3,19,68,7,80,23,564,596,1143] 31814132496) (B 22602191104 510 1122593 [270,386] (S [48,36,20,85,18,50,6,38,22,54,86,17,49,5,37,21,53,3,19,68,7,80,23,564,596,758] 15156454401) (S [] 36342939936)))))))) (B 13725929728 464 8464 [] (B 22887403776 144 1048832 [320,351] (S [40,36,12,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,11,68,7,72,15,556,588,874,878] 32285012256) (B 22887403776 250 1118481 [] (S [40,36,12,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,11,68,7,72,15,556,588] 36311540016) (B 22887403776 254 1118497 [130] (S [] 15137600016) (B 22887403776 255 1118498 [131,224] (S [] 32285012256) (S [40,36,12,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,11,68,7,72,15,556,588] 36311544096))))) (B 13725929728 192 4352 [223] (B 22601076992 400 1114128 [] (S [80,72,24,68,20,12,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,588,596,600,616] 23491658256) (B 22601076992 510 1118513 [318,386] (S [40,36,12,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,11,68,7,72,15,556,588,750] 35556569601) (S [40,36,12,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,11,68,7,72,15,556,588] 35556569616))) (B 13725929728 496 8720 [] (B 18307223808 250 74001 [] (S [] 36091281936) (B 18307223808 254 74017 [130] (S [48,40,24,36,20,12,28,60,34,18,50,10,42,26,58,6,38,22,54,14,46,30,556,564,568,864] 31813091856) (B 18307223808 255 74018 [131,224,272,403] (S [] 31813091856) (S [624] 36342939936)))) (B 13725929728 448 8448 [479] (B 18306109696 250 69921 [] (S [] 35823956496) (S [80,72,24,68,20,12,28,92,17,81,9,73,25,89,5,69,21,85,13,77,29,568,588,596,600,796,1373,642] 36327272736)) (B 13725929728 384 8192 [508,415] (B 13725929728 218 4385 [] (S [556,568,658,664] 26111064096) (B 13725929728 274 4113 [141] (S [48,40,24,36,20,12,146,28,60,156,18,50,10,42,26,58,6,22,54,14,46,30,80,72,120,184,216,82,114,74,106,90,564,568,600,608,624,664] 36092326176) (S [40,36,12,10,42,6,38,14,46,9,41,5,37,13,45,3,11,132,7,136,15,556,568,652,653,654] 26983477536))) (B 13725929728 250 4641 [] (B 27183493648 510 17965328 [260,386] (S [48,40,24,36,20,12,28,17,49,9,41,25,57,5,37,21,53,13,45,29,545,556,564,568,641] 36092326401) (S [] 36092326416)) (B 13725929728 506 8737 [] (B 22888526352 500 2232576 [] (B 27469820432 190 17895696 [] (S [660,864] 31814136336) (B 27469820432 255 18944273 [131,224,276,282,407] (S [48,40,24,133,36,20,52,12,145,28,60,17,49,9,41,25,57,5,37,21,53,13,45,29,545,1213,578] 28039262736) (C [192,160,404,356,80,208,48,176,240,368,68,196,36,164,228,20,416,212,448,180,116,612,624,736,864] 500))) (B 22888526352 255 1188113 [131,224,282] (S [40,36,12,77,10,42,6,38,14,46,78,9,41,5,37,13,45,3,35,11,68,7,72,15,48,24,20,28,60,17,49,25,57,21,53,29,18,50,26,58,22,54,30,160,300,176,308,168,292,184,312,164,296,180,304,172,556,564,568,668,1135,1213,578] 28039262736) (S [] 36343980336))) (B 13725929728 254 4657 [130] (S [192,160,396,136,72,200,40,168,232,132,68,196,36,164,228,12,416,204,448,172,108,408,144,80,208,48,176,240,24,216,184,120,612,616,624,652,664,736] 19435696656) (B 13725929728 504 8736 [] (B 18307227904 190 70161 [] (S [664,864] 31814132496) (B 18307227904 255 74258 [131,224,280,411] (S [] 31814132496) (C [192,160,408,360,80,208,48,176,240,368,72,200,40,168,232,24,416,216,448,184,120,616,624,736,864] 504))) (B 13725929728 255 4658 [131,224] (S [80,72,24,133,68,20,137,12,145,28,92,17,81,9,73,25,89,5,69,21,85,13,77,29,48,40,36,60,18,50,10,42,26,58,6,38,22,54,14,46,30,556,564,568,668,1245,546] 31814136336) (B 13725929728 510 8753 [386] (S [] 36343984161) (S [] 36343984416))))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_26 : checkCert 9 5 512 511 [124,31] [(13725929728,[289,4368,273]),(4581228544,[34,2,3,4])] c_9_5_26 = true := by decide +kernel
private def c_9_5_24 : Cert := B 13725929728 46 289 [] c_9_5_25 c_9_5_26
private lemma h_9_5_24 : checkCert 9 5 512 511 [124,31] [(13725929728,[4368,273]),(4581228544,[34,2,3,4])] c_9_5_24 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_25 h_9_5_26
private def c_9_5_22 : Cert := B 13725929728 208 4368 [] c_9_5_23 c_9_5_24
private lemma h_9_5_22 : checkCert 9 5 512 511 [124,31] [(13725929728,[273]),(4581228544,[34,2,3,4])] c_9_5_22 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_23 h_9_5_24
private def c_9_5_14 : Cert := B 13725929728 42 273 [] c_9_5_15 c_9_5_22
private lemma h_9_5_14 : checkCert 9 5 512 511 [124,31] [(4581228544,[34,2,3,4])] c_9_5_14 = true :=
  checkCert_B_diff rfl rfl rfl rfl rfl h_9_5_15 h_9_5_22
private def c_9_5_28 : Cert := (B 13742641408 248 8465 [] (B 27200266496 336 17829888 [380] (B 31763669248 375 269553682 [39] (S [12,76,10,6,14,9,5,13,3,268,11,7,71,15,577,578,580,581,582,584,769,770,772,773,774] 31477752096) (S [584,1019] 14852188176)) (B 27200266496 368 17895424 [] (B 31763669248 318 268505361 [274] (S [577,641,769,1017,1018,1019,649] 30887150886) (B 31763669248 442 285282561 [] (B 36344967696 502 4581294352 [134] (S [578,785] 26667860496) (B 36344967696 510 4581298448 [68,142,262,466] (C [298,394,266,306,40,168,24,290,56,184,312,408,18,296,178,10,138,42,170,26,154,561,562,674,703,785,927,672,896] 442) (S [577,592,784,800,1019,608,664,771] 27724681776))) (B 31763669248 510 286331153 [142,262,466] (S [592,706,734,750,769,785,800,831,927] 27787604001) (B 31763669248 303 268501266 [259,507,139] (S [147,163,112,177,209,18,114,178,210,17,113,3,67,35,99,19,560,584,609,610,644,673,674,703,704,705,706,832,975,672,1267] 31224922896) (S [592,770,800] 27724689696))))) (B 27200266496 288 16842752 [319,275] (B 27200266496 466 18878465 [510,222,262,57] (B 31781564944 77 16781569 [365,321] (B 36344967696 413 4563472641 [] (B 36344967696 175 269488401 [131,419] (C [24,134,20,138,12,76,28,92,18,140,10,26,6,70,22,14,78,30,578,580,584,592,644,648,660] 222) (S [584] 27990110721)) (S [578,624] 23224332801)) (S [325,389,261,337,401,273,20,212,340,404,276,17,324,388,209,5,336,400,197,21,320,384,704,877,941,833,897] 8665916721)) (B 27200266496 470 18878481 [] (S [704] 14351351841) (S [704,1004,1020] 8934352176))) (B 27200266496 304 16846848 [] (B 27200266496 88 1052928 [160,191,147] (S [769,770,772,929,930,932,1004,1010,1020,1021,706] 8914368576) (B 27200266496 92 1052944 [] (S [1019] 27703531536) (S [1019] 31730063376))) (B 27200266496 464 18878464 [508,260] (S [18,114,17,113,3,99,19,22,21,68,24,10,26,257,9,25,258,11,272,27,545,546,547,560,561,562,577,578,579,584,585,586,592,593,594,600,608,624,639,657,658,672,704,1267,595,1015] 31010852901) (B 27200266496 378 17895681 [] (B 36344967696 510 4581298448 [132,262,466] (S [706,750,769,785] 31751221281) (S [641,1019,771] 27724689696)) (B 27200266496 318 16847121 [274] (B 31781564944 509 303108353 [261,465] (S [609,624,648] 30702847251) (S [577,769] 31751221281)) (B 27200266496 510 18944273 [262,466] (S [706,750,769] 31751221281) (B 27200266496 303 16843026 [259,507] (B 27200266496 134 1048593 [] (S [308,340,404,292,132,432,196,36,164,100,20,148,212,52,180,116,555,560,584,592,624,656,688,736,772,784,928] 4940126256) (B 27200266496 196 2097168 [455] (B 27200266496 320 17825792 [135,187,364,351,92] (S [555,672] 19450442256) (S [624,927] 35771348496)) (S [555,624,705,772] 6515028576))) (S [770] 31751221536)))))))))) (B 13742641408 208 8193 [252] (B 22618968320 150 65809 [] (B 36344967696 138 268439568 [] (S [703] 35537645856) (B 36344967696 320 4311744512 [470,364,351,262,89] (S [959,1021] 32298648336) (B 36344967696 368 4312858624 [] (S [1019] 28003562256) (S [1014] 36058657056)))) (B 22618968320 58 4369 [] (B 31781564944 424 286265344 [] (S [648,895,1019,595,639] 35806200096) (B 31781564944 288 269484032 [496,319,261,275,469] (S [] 30960796176) (B 31781564944 488 303042560 [] (B 31781564944 138 16781328 [] (S [608,639,894,896,954,1018,581,836] 22689559056) (S [] 35759678496)) (B 31781564944 490 303042576 [] (S [608,672,959] 32299696656) (S [] 35759985696))))) (B 22618968320 424 1118224 [] (S [648,895,1019,595,639] 35806200096) (B 22618968320 488 1183760 [] (B 27200266496 486 18939921 [] (S [584,608,672] 32298648336) (S [] 35743208496)) (B 22618968320 288 1052672 [496,319,275] (S [] 36326228256) (B 22618968320 490 1183761 [] (S [608,672,959] 32299696656) (S [] 35759985696))))))) (B 13742641408 240 8449 [] (B 22618968320 450 1179649 [494] (B 27200266768 282 16781584 [] (B 31781564944 356 286261504 [138] (S [592,672,776,954] 27990110736) (S [642,770,772,1010] 31812043536)) (B 27200266768 190 1118736 [146] (S [577,578,608,648,704,770,776,1010] 36342940176) (B 27200266768 318 16847376 [274] (S [578,608,776,782] 36342940176) (S [592,704] 34682853216)))) (B 22618968320 482 1183745 [] (B 27200266768 360 17891584 [] (B 36344967696 442 4564520976 [] (S [546,672,832,960,1003,1004,1006,1007,643,674] 27987898896) (S [608,656,672,1003,1018,643,658] 27992076576)) (B 27200266768 320 17825792 [162,364,351] (S [702,758,762,766,943,1017,777,781,594] 36326228496) (B 27200266768 378 17895696 [] (S [546,560,608,1011,771] 19168309536) (B 27200266768 504 18944256 [264] (S [608,639,642,595] 30692360976) (S [608,642,1011,771] 31247905056))))) (B 22618968320 192 131072 [48,236,223] (S [80,68,20,66,18,6,22,65,17,5,21,3,19,7,272,23,72,12,10,14,9,13,11,15,579,581,582,585,586,595,650,769,770,771,772,773,774,776,815] 31458877956) (B 22618968320 125 69921 [81] (B 31763669520 392 285212928 [473] (S [608,642,958] 36342940176) (B 31763669520 428 285278720 [509,384,465,415,269,146,190] (S [545,546] 23727649296) (B 31763669520 510 286331408 [270,466,351,320,146,190,364] (S [545,546,560] 23744360961) (S [642,991,960] 35284935696)))) (B 22618968320 490 1183761 [] (S [] 34483810596) (B 22618968320 506 1184017 [266] (S [608] 36262199856) (B 22618968320 510 1184033 [270,466] (S [656,769,879,926,608] 36245422881) (S [656] 34752246816)))))))) (B 13742641408 232 8464 [] (B 22618841344 464 1179649 [508,276] (B 27200266496 482 18939905 [] (S [704,1003,1015,771] 19163271456) (B 27200266496 378 17895681 [] (S [584,608,656,832] 23456138016) (S [656,770,895] 30442599456))) (B 22618841344 496 1183745 [] (B 27200266496 74 1048833 [] (S [800,1003,1006,1007,1018,771,786] 31745999376) (B 27200266496 378 17895681 [] (S [800,1017,1020,1021,785] 27669136416) (S [704,770,800,1017,1018,1020,1021,785,786] 31695668256))) (B 22618841344 96 69632 [136,127,83,219] (B 27182244096 510 17895698 [374,414,278,466] (S [562,668] 35823956481) (S [561,772,855] 23697175056)) (B 22618841344 111 69906 [67] (B 31763669248 510 286331153 [278,466] (S [284,332,396,208,340,404,200,24,216,344,408,20,212,12,140,76,204,28,596,600,604,660,664,668,708,1500,546] 36327272961) (S [656,1020] 34969182576)) (B 22618841344 246 135186 [] (B 27200139792 112 1114128 [134] (S [784,896,959] 26983477776) (B 27200139792 506 18944032 [274,318] (C [96,166,198,112,178,36,100,20,162,52,116,180,212,98,18,82,50,114,6,176,38,102,22,160,704] 246) (B 27200139792 510 18944288 [264,278,466] (C [96,166,198,112,178,36,100,20,162,52,116,180,212,98,18,164,114,6,176,38,102,22,86,54,562] 246) (S [] 35557544736)))) (B 22618841344 500 1183761 [] (S [] 34752242736) (B 22618841344 502 1183762 [] (S [20,18,6,22,17,5,21,3,19,7,23,577,578,579,582,592,593,594,596,639,769,770,784,786,800,831,895,959,595,787,928] 30962762256) (B 22618841344 510 1184018 [278,466] (B 27200139792 77 1052929 [] (S [688] 36058903041) (S [270,326,390,200,330,394,12,140,76,204,332,396,194,10,202,6,198,14,582,586,590,646,650,654,708,1486] 36327272961)) (S [] 35557548336))))))))) (B 13742641408 96 4352 [127,83] (B 18306044160 378 69906 [282] (S [644,987,904] 27736424976) (S [24,20,12,140,28,18,268,10,26,6,22,14,30,642,644,646,648,650,656,660,662,664,666,770,784,1438] 15118661136)) (B 13742641408 192 8192 [236,223] (B 18037608704 496 73985 [304] (S [770,958,654,593] 6314865696) (B 18037608704 190 4386 [146,77] (S [546,895] 31278379536) (B 18037608704 510 74018 [274,318,466] (S [] 36327272961) (S [657,895] 31278379536)))) (B 13742641408 280 4113 [] (B 27200266496 146 1052673 [190] (S [767,831,876,736] 35270382096) (B 27200266496 154 1052929 [] (S [767,769,831,923,643,736] 36041085456) (S [959] 36324848736))) (B 13742641408 282 4114 [] (B 27200139792 190 1118496 [146] (S [12,76,10,74,6,70,14,270,9,73,5,69,13,3,268,11,7,15,578,580,584,769,770,772,776,895,927,864] 23427384096) (B 27200139792 488 18944000 [] (S [96,170,202,138,178,40,104,24,88,56,120,184,216,152,18,168,114,10,74,42,106,26,90,58,712,895,959,864,928] 35457819936) (B 27200139792 504 18944016 [] (S [24,88,18,137,10,74,26,90,154,17,138,9,73,25,3,152,19,11,27,20,12,76,28,140,6,22,14,30,578,584,592,642,648,656] 35739866976) (B 27200139792 508 18944272 [464] (S [20,84,18,261,6,70,22,278,17,262,5,69,21,3,276,19,7,23,578,580,592,748,769,770,772,784] 31464112416) (S [767] 31762956816))))) (B 13742641408 190 4386 [146] (S [278,24,88,282,20,84,12,76,28,18,82,10,74,26,90,6,70,22,86,14,30,330,266,306,40,104,56,344,280,50,114,42,320,578,592,769,770,784,959] 31544579616) (B 13742641408 250 8466 [] (B 27200139792 500 18940176 [] (S [135,20,84,149,18,133,6,70,22,86,150,17,134,5,69,21,85,3,148,19,7,71,23,580,644] 35759874576) (B 27200139792 508 18944272 [464] (C [96,170,202,138,178,40,104,24,88,56,120,184,216,152,18,168,114,10,74,42,106,26,90,192,712] 250) (B 27200139792 510 18944288 [260,466] (C [96,170,202,138,178,40,104,24,88,56,120,184,216,152,18,168,114,10,74,42,106,26,90,192,562] 250) (S [20,84,18,261,6,70,22,86,278,17,262,5,69,21,3,276,19,7,23,24,282,12,76,28,268,10,26,14,30,578,592,770,772,784,831,787] 31463866896)))) (B 13742641408 504 12561 [] (S [] 36308345616) (B 13742641408 506 12562 [] (S [] 36312523056) (B 13742641408 510 12578 [466] (B 18323939856 77 66049 [] (S [688] 36058903041) (S [192,326,390,262,330,394,266,12,140,76,204,332,396,194,10,138,74,202,6,134,70,198,14,320,384,1486] 36327272961)) (S [959] 36326105376))))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_28 : checkCert 9 5 512 511 [44,31] [(4581228544,[35,34,2,3,4])] c_9_5_28 = true := by decide +kernel
private def c_9_5_30 : Cert := (B 13742641424 248 8465 [] (B 27200266512 80 1052672 [168,126] (S [641,687,942] 35204974416) (B 27200266512 384 17825792 [430,415] (S [552,638] 27736424976) (B 27200266512 468 18878480 [] (B 31781564944 336 285278208 [132,382] (S [323,259,329,265,10,74,42,106,298,330,266,9,73,41,67,35,11,43,68,14,78,270,13,3,260,7,15,578,584,608,770,776,800,872,1387] 19149632016) (B 31781564944 125 17895681 [] (S [552,704,720,767,960] 35015317056) (B 31781564944 381 286331137 [] (S [] 31160754816) (S [80,332,268,308,276,24,88,56,120,312,344,280,20,84,52,116,12,76,44,108,28,60,552,608,831,800] 32317329921)))) (B 27200266512 448 18874368 [494,479] (S [20,84,18,82,6,70,22,17,81,5,69,21,3,67,19,7,23,80,144,148,146,134,145,133,131,24,152,10,138,26,9,137,25,11,27,12,140,28,13,29,54,268,308,340,276,88,56,120,280,52,116,76,44,108,60,546,548,560,583,595,597,598,604,608,647,651,653,659,661,662,665,666,668,787,789,790,793,794,796,1239,1367,1431,1435,1437,578,580,648] 32269222416) (B 27200266512 125 1118481 [] (B 36344967696 200 285216768 [48,77] (S [80,72,24,88,20,84,12,76,28,18,82,10,74,26,6,70,22,14,78,30,569,578,580,770,772,776,894,959] 31545766416) (B 36344967696 456 4580184064 [] (S [546,704,767,895,1017] 17807143296) (B 36344967696 490 4581232656 [] (S [552,1022] 36343976706) (S [624,895,770] 36091270176)))) (B 27200266512 500 18944016 [] (B 31781564944 336 285278208 [164,382] (S [12,76,10,74,6,70,14,78,142,9,73,5,69,13,3,67,11,132,7,24,88,20,84,28,18,82,26,22,560,578,580,584,642,648,704] 23697175056) (B 31781564944 381 286331137 [] (S [577] 32282923536) (S [548] 32317329921))) (B 27200266512 508 18944272 [260] (S [80,330,266,306,338,274,24,88,56,120,312,344,280,18,82,50,114,10,74,42,106,26,288,58,577,608] 32285012256) (S [552,1022] 36343796481)))))))) (B 13742641424 80 4097 [126] (B 22887403792 156 1048864 [] (S [641,703,769,802,815,831,895,927,800,864,896,942] 27987695376) (S [293,389,261,297,393,265,12,140,44,172,396,268,9,137,41,169,5,133,37,165,13,45,641,687,703,831,672,800,1453] 34416706161)) (B 13742641424 208 8193 [254] (B 22618968336 264 1048592 [472] (S [545,738,755] 10757825856) (B 22618968336 284 1048864 [] (S [282,80,330,112,306,338,274,24,88,56,120,312,280,18,82,50,114,10,74,42,106,26,58,546,831,800] 31763544096) (B 22618968336 500 1184016 [292] (S [644] 31764001296) (S [20,52,18,50,6,38,22,54,278,17,49,5,37,21,258,3,35,19,260,7,39,284,80,112,308,340,276,24,88,56,312,280,84,116,12,76,44,108,28,60,546,548,560,831,800] 31730443536)))) (B 13742641424 472 12305 [] (B 22905299216 236 2162960 [] (B 31781564944 486 303038736 [] (S [297,329,393,265,321,385,232,129,65,193,456,9,137,73,201,41,169,105,548,552,584,648,712,776,840,904] 5407991856) (B 31781564944 502 303104272 [] (S [80,332,268,308,340,276,24,88,56,120,312,344,280,20,84,52,116,12,76,44,108,28,608,800,832,895] 31278375696) (S [297,265,321,385,232,129,65,193,456,9,137,73,201,169,105,80,198,134,178,146,20,84,52,116,180,212,148,18,82,50,114,6,70,38,102,22,54,548,552,584,608,648,672,712,776,840,904,960] 17487587376))) (B 22905299216 104 1114368 [] (S [144,24,152,20,148,12,140,28,18,146,10,138,26,6,134,22,14,142,80,208,402,274,84,404,276,82,70,198,642,644,648,704,766,770,772,776,832,896,1017] 27986957136) (B 22905299216 232 2162944 [] (B 27200266512 492 18940176 [260] (S [] 32316408336) (S [80,332,268,308,340,104,24,88,56,120,312,344,280,20,84,52,116,12,76,44,108,28,60,648,831,608,800] 32316400656)) (S [80,204,140,104,24,88,56,120,184,152,20,84,12,76,44,108,28,60,300,268,168,232,360,424,296,172,548,552,584,639,648,703,712,776,840,904,608,672] 36342932496)))) (B 13742641424 192 8192 [238,223] (S [830] 36309455376) (B 13742641424 464 12289 [510] (B 18324001040 77 65569 [] (B 27468702224 156 16781824 [354] (B 31763669520 189 16847361 [33,497] (B 31763669520 232 17891584 [278,311] (S [] 26983477761) (S [565,674] 35539857921)) (S [192,326,390,262,330,394,266,12,140,76,204,332,396,268,10,138,74,202,6,134,70,198,14,142,78,552,639,688,703,1486,608] 36043174401)) (S [192,326,390,262,330,394,266,12,140,76,204,332,396,268,10,138,74,202,6,134,70,198,14,142,78,80,306,274,20,84,52,116,308,340,276,18,82,50,114,38,102,22,54,24,88,56,120,312,344,280,42,106,26,58,141,44,28,60,156,17,9,41,25,5,37,21,45,29,180,148,184,152,108,92,548,552,639,688,831,1486,608,800,1398,1402,644,648] 36058903041)) (B 18324001040 92 65824 [418] (B 27468702224 253 17895937 [161] (S [552,831,800] 32285012481) (B 27468702224 125 1118721 [33,497] (B 27468702224 232 17891584 [278,311] (S [] 31278379521) (S [565] 35556569601)) (S [192,326,390,262,330,394,266,12,140,76,204,332,396,268,10,138,74,202,6,134,70,198,14,142,78,552,639,703,1486,672] 36311544321))) (S [278,144,390,262,306,20,148,52,180,308,404,276,18,146,50,178,6,134,38,166,22,150,54,282,394,266,24,152,56,184,312,408,280,10,138,42,170,26,154,58,192,326,330,12,140,76,204,332,396,268,74,202,70,198,14,142,78,77,44,28,60,92,17,9,41,5,37,13,45,29,157,80,205,141,88,120,84,116,108,124,65,220,156,81,25,121,21,117,93,548,552,612,616,676,680,703,708,712,1462,1466,1486,580,584] 36327272961))) (B 13742641424 448 12288 [494,479] (S [144,20,148,18,146,6,134,22,257,129,17,145,5,133,21,3,131,19,7,272,23,80,204,140,180,24,88,56,120,184,216,152,84,52,116,12,76,44,28,60,552,604,608,659,661,787,789,1431] 36326228496) (B 13742641424 92 4129 [] (S [192,144,80,208,337,401,273,24,152,88,216,129,65,193,17,145,81,209,9,137,73,201,25,320,89] 36312384021) (B 13742641424 72 4112 [] (S [] 36091208976) (B 13742641424 432 8449 [] (S [80,72,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,192,144,208,136,278,152,216,132,282,148,212,140,204,156,220,130,284,146,210,138,202,154,218,134,198,150,214,142,206,158,94,276,280,895] 23727649296) (S [80,72,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,192,144,208,136,278,152,216,132,282,148,212,140,204,156,220,130,284,146,210,138,202,154,218,134,198,150,214,142,206,158,94,396,268,404,276,56,184,408,280,52,180,44,172,60,831,959] 23744160096)))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_30 : checkCert 9 5 512 511 [46,31] [(4581228544,[18,35,34,2,3,4])] c_9_5_30 = true := by decide +kernel
private def c_9_5_31 : Cert := (B 4581228544 248 50 [] (B 13457494016 36 257 [] (S [267,275,24,88,281,18,82,10,74,26,90,282,17,81,9,73,25,89,3,67,19,83,11,75,27,648,1371] 31763609616) (B 13457494016 80 272 [168] (S [772,940,942] 27988010256) (B 13457494016 336 4368 [] (S [48,40,24,56,36,20,52,12,44,28,60,34,18,50,10,42,26,58,6,38,22,54,14,46,672] 36092192016) (B 13457494016 464 4624 [] (S [80,68,20,84,66,18,82,6,70,22,86,65,17,81,5,69,21,85,3,67,19,83,7,71,72,24,88,12,76,28,92,10,74,26,90,14,78,704,832] 23411048976) (B 13457494016 384 4352 [415] (S [40,36,12,44,34,10,42,6,38,14,46,33,9,41,5,37,13,45,3,35,11,43,7,39,15,48,24,56,20,52,28,60,18,50,26,58,22,54,30] 27992076816) (S [40,36,12,44,34,10,42,6,38,14,46,33,9,41,5,37,13,45,3,35,11,43,7,39,48,24,56,20,52,28,60,18,50,26,58,22,54,80,72,88,68,84,76,92,66,82,74,90,70,86,78,30,286,144,270,136,278,152,216,132,282,148,212,140,204,156,220,130,284,146,210,138,202,154,218,134,198,150,214,142,206,158,94,268,276,280,608] 36312392016)))))) (B 4581228544 112 33 [] (B 13725925376 288 4352 [319] (S [284,332,80,208,340,404,276,24,152,88,216,408,280,20,148,84,212,12,140,76,204,28,156,92,644,1012,1016] 26901751056) (B 13725925376 447 8468 [416] (S [267,275,24,152,281,18,146,10,138,26,154,282,17,145,9,137,25,153,3,131,19,147,11,139,27,135,12,141,42,6,14,46,142,41,5,13,45,35,43,7,39,15,150,56,20,28,60,156,50,58,22,54,30,1435] 36041085456) (S [48,150,24,56,154,20,52,12,44,28,60,156,18,50,10,42,26,58,6,38,22,54,14,46,30,160,302,176,310,406,278,152,184,314,410,282,148,180,140,172,188,316,412,284,146,178,138,170,186,134,166,182,142,174,158,62,300,308,404,276,312,408,280] 28005574416))) (B 4581228544 40 17 [] (S [20,84,18,82,6,70,22,86,150,17,81,5,69,21,3,67,19,7,23,278,208,196,148,212,194,146,210,134,198,284,136,72,200,24,152,88,216,12,140,76,204,28,156,92,578,580,592,638,642,644,656,702,750,762,764,830,1239,1494] 35554469136) (S [40,36,12,44,34,10,42,6,38,14,46,33,9,41,5,37,13,45,3,35,11,43,7,39,15,48,24,56,20,52,28,60,18,50,26,58,22,54,30,72,68,76,66,74,70,78,65,73,69,77,67,75,71,80,88,84,92,82,90,86,136,132,140,130,138,134,142,129,137,133,141,131,139,135,144,152,148,156,146,154,150,143,79,47,271,200,168,104,263,196,164,100,267,204,172,108,236,194,162,98,269,202,170,106,234,198,166,102,230,206,174,110,257,193,161,97,270,201,169,105,233,197,165,101,229,205,173,109,258,195,163,99,227,203,171,107,260,199,167,103,264,302,334,398,262,266,268,286,278,216,184,120,282,212,180,116,220,188,124,284,210,178,114,218,186,122,214,182,118,272,158,94,62,1135,1150,1199,1214,1231,1246,1327,1342,1359,1374,1423,1438] 19385180496))))
set_option maxHeartbeats 4000000 in
private lemma h_9_5_31 : checkCert 9 5 512 511 [31] [(4581228544,[19,18,35,34,2,3,4])] c_9_5_31 = true := by decide +kernel
private def c_9_5_29 : Cert := B 4581228544 46 19 [] c_9_5_30 c_9_5_31
private lemma h_9_5_29 : checkCert 9 5 512 511 [31] [(4581228544,[18,35,34,2,3,4])] c_9_5_29 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_30 h_9_5_31
private def c_9_5_27 : Cert := B 4581228544 44 18 [] c_9_5_28 c_9_5_29
private lemma h_9_5_27 : checkCert 9 5 512 511 [31] [(4581228544,[35,34,2,3,4])] c_9_5_27 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_28 h_9_5_29
private def c_9_5_13 : Cert := B 4581228544 124 35 [] c_9_5_14 c_9_5_27
private lemma h_9_5_13 : checkCert 9 5 512 511 [31] [(4581228544,[34,2,3,4])] c_9_5_13 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_14 h_9_5_27
private def c_9_5_1 : Cert := B 4581228544 120 34 [] c_9_5_2 c_9_5_13
private lemma h_9_5_1 : checkCert 9 5 512 511 [31] [(4581228544,[2,3,4])] c_9_5_1 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_5_2 h_9_5_13
private lemma hcert_9_5 : checkCert 9 5 (2 ^ 9) (2 ^ 9 - 1) [2 ^ 5 - 1] (initExcOrb 9 5) c_9_5_1 = true :=
  h_9_5_1

private def c_9_6_2 : Cert := (B 13723832576 248 4385 [] (B 27182375168 112 69888 [136] (B 31763669248 320 269484032 [456,383,271,291,427] (S [654,686,766,898,674] 18916643616) (B 31763669248 148 16781328 [] (B 31763669248 464 286265344 [] (S [654,655,734,766,1014,1020,866] 36329165856) (B 31763669248 510 286331153 [362,374,398,262,418] (S [653] 36045136641) (B 31763669248 508 286331152 [360,372,396,260,416] (S [] 27992076576) (S [654,655] 36045136656)))) (B 31763669248 464 286265344 [] (B 31763669248 180 16846864 [] (S [654,1009,1013,1017,833] 22032902016) (S [654,655] 36061848336)) (B 31763669248 468 286265360 [] (B 31763669248 196 17825808 [272,408] (S [735,759,820,822,826] 28005574416) (S [651,654,655] 35020554576)) (B 31763669248 510 286331153 [374,398,262,418] (S [653] 36044944641) (B 31763669248 508 286331152 [372,396,260,416] (S [] 27992076576) (S [654,655] 36044944656))))))) (B 27182375168 468 17891600 [] (B 31763669248 132 16777232 [336] (S [765,890] 36024952176) (B 31763669248 196 17825808 [272] (B 31763669248 474 286265601 [202] (S [584,672,818,824,1019,1020,771,863] 35823952176) (B 31763669248 480 286326784 [] (S [998,802,894] 36312523536) (S [794,795,824,826,1020] 23746326816))) (B 31763669248 492 286327056 [] (B 31763669248 110 1114385 [] (S [580] 36312523521) (B 31763669248 239 17891602 [] (S [642] 35020554576) (S [580] 35557418256))) (S [592] 36278850576)))) (B 27182375168 500 17895696 [] (B 31763669248 132 16777232 [368] (B 31763669248 456 286261504 [] (S [990,1018,1019,770,771] 23494668576) (S [592,692,890] 36028359696)) (B 31763669248 196 17825808 [304] (B 31763669248 110 1114385 [] (S [656] 32252441616) (S [826] 35557418256)) (S [] 36278850576))) (B 27182375168 132 1048592 [] (B 27182375168 464 17891584 [] (S [592] 36028359696) (B 27182375168 320 16842752 [452,383,291,423] (S [662,663,694] 23427449091) (B 27182375168 510 17895953 [378,262,418] (S [584,686] 36045136641) (S [584] 36045136656)))) (B 27182375168 384 17825792 [476,447] (B 27182375168 178 1052929 [269] (S [1018,840,660] 31744929921) (B 27182375168 336 16843008 [140,307] (S [584] 10338391056) (B 27182375168 324 16842768 [152,295,96,480] (S [] 31480885776) (S [584,592,712,788] 10339439376)))) (B 27182375168 196 1114128 [] (B 27182375168 288 16781312 [484,380] (S [733,734,1021] 31745725056) (B 27182375168 416 17829888 [508,312,260] (S [] 26969592096) (B 27182375168 480 17895424 [] (S [766,998,1018] 34719810051) (B 27182375168 502 17895697 [306] (S [734,642] 32252384016) (B 27182375168 510 17895953 [314,262,418] (S [] 35825918001) (S [] 35825918256)))))) (B 27182375168 388 17825808 [] (B 27182375168 180 1052944 [] (S [592] 36011463696) (B 27182375168 320 16842752 [383,291] (S [672,766,674] 27237876291) (S [584] 36011528976))) (B 27182375168 452 17891344 [] (B 27182375168 110 69905 [] (S [1022] 36312523521) (B 27182375168 400 17826048 [] (S [] 36295746576) (B 27182375168 100 69648 [] (B 27182375168 238 1118481 [138] (S [1020] 36329234736) (S [1020] 36329234736)) (S [] 36312339216)))) (B 27182375168 510 17895953 [262,418] (S [] 36278915841) (B 27182375168 508 17895952 [260,416] (S [584,712] 27724685616) (S [] 36278915856))))))))))) (B 13723832576 104 273 [] (B 22887342336 208 1114128 [] (B 31763669248 384 285212672 [488,476,447,268,179] (S [619,621,622,634,643,765,1005,1006,1018] 35187486786) (B 31763669248 388 285212688 [492] (B 31763669248 506 286331137 [298,402] (S [642,746] 32285807376) (S [634,800] 36329238816)) (B 31763669248 452 286261264 [] (B 31763669248 496 286330880 [288,380,276] (S [983,775] 19199632656) (S [644,982,983,774,775] 19199763216)) (B 31763669248 500 286330896 [292] (B 31763669248 460 286261520 [] (S [990,1006,898] 23746253376) (S [] 35020555536)) (B 31763669248 510 286331153 [302,406,418] (S [] 36278915841) (B 31763669248 508 286331152 [300,404,416] (S [] 35020554576) (S [772] 36278915856))))))) (B 22887342336 400 2097168 [504] (B 27468701952 452 34603024 [] (B 27468701952 158 16781585 [] (S [800] 27237958416) (S [] 27253687056)) (B 27468701952 254 17895697 [150,162] (S [580,621,634,752,927,955,959] 5745297456) (B 27468701952 255 17895698 [151,163,192,312] (S [] 32252384016) (S [580,622] 36278915856)))) (B 22887342336 464 2162704 [] (B 27468701952 252 17895696 [148,160] (S [580] 36028305696) (B 27468701952 254 17895697 [150,162] (S [592,622,656,832] 32252384016) (S [592,784,704] 36278915856))) (B 22887342336 252 1118496 [148,160] (B 27182309632 472 17891600 [] (S [592] 36028174656) (B 27182309632 320 16842752 [480,468,383,279,291,439] (S [633,690,698] 14837711136) (B 27182309632 510 17895713 [350,362,258,406,418] (S [580] 36045017121) (S [580] 36045017376)))) (B 22887342336 384 2097152 [488,476,447] (B 22887342336 250 1118481 [146,301] (S [] 35810193936) (B 22887342336 240 1118224 [] (S [773] 35004953616) (B 22887342336 239 1118482 [135,312] (S [] 35775787536) (B 22887342336 254 1118497 [150,162,285,297] (S [657] 31247905296) (S [785,787] 35541824016))))) (B 22887342336 468 2162720 [] (B 22887342336 240 1118224 [] (S [] 36278977296) (B 22887342336 254 1118497 [150,162] (S [832] 32285991696) (S [788,704] 36312523536))) (B 22887342336 500 2166816 [] (B 22887342336 250 1118481 [146] (S [752,772] 35810193936) (B 22887342336 254 1118497 [150,162] (S [634,644,832] 32302706976) (B 22887342336 506 2167057 [402] (B 32050000400 192 285212672 [314,308,255,151,163] (S [754,792] 26714001936) (S [] 35020616976)) (B 22887342336 255 1118498 [151,163,192,308] (S [] 32302706976) (S [772] 36329238816))))) (B 22887342336 254 1118497 [150,162] (B 31763608080 383 269554193 [279,291,320,482,470] (S [633,837] 14049313296) (S [] 32285807376)) (B 22887342336 255 1118498 [151,163,192] (B 27182309632 508 17895712 [316,404,416] (S [752,780,1002] 26969592096) (S [] 32285807376)) (B 22887342336 510 2167073 [406,418] (S [] 36312339201) (B 22887342336 508 2167072 [404,416] (B 22887342336 250 1118481 [146] (S [] 23730598176) (B 22887342336 474 2162961 [] (S [] 36278834496) (S [] 36312388896))) (S [] 36312339216)))))))))))) (B 13723832576 110 290 [] (B 22885376528 136 1048832 [] (B 31760593424 500 286327056 [] (B 36344967696 196 285212928 [304,440] (S [608,895,989,897] 19435696656) (S [] 36278899536)) (B 31760593424 196 17826048 [] (B 31760593424 404 285278464 [] (B 31760593424 320 269484032 [456,383,273,291,487,427,469,409,149,167,65,422,318,201] (C [] 320) (S [610,719,784,816,895,988,1014,1020,1022,785,818,981] 32267113056)) (B 31760593424 468 286327040 [272,408,382,290,486,426] (S [608,880] 23730598416) (B 31760593424 510 286331168 [314,374,400,418] (S [578,670,734] 28008788481) (S [] 36276949776)))) (B 31760593424 388 285212928 [] (B 31760593424 320 269484032 [456,383,273,291,427,409] (S [610,696,700,998,999] 26902745616) (S [592] 36011521296)) (B 31760593424 452 286261504 [] (B 31760593424 148 16843008 [] (S [] 36009624336) (S [] 36276949776)) (B 31760593424 468 286327040 [] (B 31760593424 492 286265616 [356] (S [608,684,744,772,784,832] 31247905296) (S [] 36278850576)) (B 31760593424 510 286331168 [374,400,418] (S [578,670,734] 28008788481) (S [] 36278915856))))))) (B 22885376528 200 1114368 [] (B 31760593424 504 286330896 [304] (S [766,656] 32269214736) (B 31760593424 384 285212672 [494,476,447,276,294,153,171] (S [592] 31247717136) (B 31760593424 408 285282304 [] (B 31760593424 480 286261264 [] (S [784,800,1003,803] 32269222416) (B 31760593424 488 286265360 [288,380] (S [] 19168175376) (S [610,764,1020] 36329177376))) (B 31760593424 472 286330880 [272,382,290,490] (S [807] 19168309776) (B 31760593424 508 286331152 [308,416] (S [] 26969526576) (B 31760593424 510 286331168 [310,400,418] (S [578,764,770,862,989] 26666869761) (S [] 36293726736))))))) (B 22885376528 252 1118736 [160] (B 31763669520 456 286261504 [] (S [592] 36011462976) (B 31763669520 472 286265600 [] (S [592,664,989,897] 19435508496) (B 31763669520 320 269484032 [480,383,273,291,433] (S [694] 14804157456) (B 31763669520 510 286331408 [350,258,400,418] (S [610,957] 23211491841) (S [580] 36028305696))))) (B 22885376528 504 2167056 [] (B 32050000400 460 553652480 [] (B 32050000400 254 286331152 [144,162,360] (S [696] 19435692816) (B 32050000400 255 286331153 [145,163,192,268,312,431,413] (S [] 32252384016) (S [584] 36278915856))) (B 32050000400 254 286331152 [144,162,360] (S [696,832] 32269030416) (B 32050000400 255 286331153 [145,163,192,312] (S [] 32269214736) (S [784] 36295746576)))) (B 22885376528 392 2097408 [] (B 27465626128 452 34603264 [] (B 27465626128 223 17895697 [131] (S [943] 26969519376) (S [608] 23746257216)) (B 27465626128 254 17895712 [144,162] (S [608] 19384455696) (B 27465626128 255 17895713 [145,163,192] (S [] 32252318736) (S [580] 36278850576)))) (B 22885376528 456 2162944 [] (B 27465626128 254 17895712 [144,162] (S [832] 32252384016) (S [584,704] 36278850576)) (B 22885376528 472 2167040 [] (B 27465626128 255 17895713 [145,163,192,280,443,298,490] (S [] 32269222416) (S [656] 36278915856)) (B 22885376528 384 2097152 [494,476,447] (B 22885376528 228 1114384 [266,181] (S [] 35289121296) (B 22885376528 250 1118496 [] (S [610,664,706] 31242867216) (B 22885376528 336 1118208 [140,307,354] (S [] 31010931216) (S [592] 35541700896)))) (B 22885376528 254 1118752 [144,162] (B 27180343824 383 16847393 [273,291,320,482,464,435] (S [] 15156462096) (S [] 32269160976)) (B 22885376528 508 2167312 [416] (B 27468702224 152 16781568 [356] (S [584] 26969526576) (B 27468702224 250 17895696 [] (S [] 36278976816) (B 27468702224 194 17825808 [] (S [] 35491565856) (B 27468702224 226 17891344 [] (S [] 36295754016) (B 27468702224 450 34603024 [] (S [770,704] 36295676496) (B 27468702224 255 17895953 [145,163,192,316] (S [1011,595,684] 27992076576) (S [578] 36262196256))))))) (B 22885376528 255 1118753 [145,163,192] (S [] 32269160976) (B 22885376528 510 2167328 [400,418] (B 22885376528 184 1052944 [326] (S [] 36326879841) (B 22885376528 224 1114128 [286] (B 31763669520 157 16781825 [] (S [] 36028367361) (S [578] 27253752321)) (B 22885376528 240 1118224 [270] (B 31763669520 157 16781825 [] (B 31763669520 381 269554177 [289] (S [578,592] 27741401601) (S [] 31767933441)) (S [578,592] 28008788481)) (B 22885376528 157 1053185 [] (B 27180343824 381 16847377 [289] (S [578] 27741401601) (S [] 31767933441)) (S [578] 28008788481))))) (S [] 36295692816))))))))))))) (B 13723832576 504 8481 [] (B 22887407872 144 1048832 [360] (S [800,878,894,802] 36326946336) (B 22887407872 208 1114368 [296] (B 31763669248 468 286265360 [260] (S [] 23463142416) (S [814] 32285807376)) (B 22887407872 468 2162960 [] (B 27468701952 254 17895697 [162] (S [592,696] 19435692816) (B 27468701952 255 17895698 [163,192,276,312,439] (S [] 32285991696) (S [] 36295562256))) (B 22887407872 254 1118737 [162] (S [696,832] 32285807376) (B 22887407872 255 1118738 [163,192,312] (S [] 32285991696) (S [] 36312339216)))))) (B 13723832576 144 4112 [] (B 22599045376 200 69648 [] (B 27179294976 388 17825808 [] (B 27179294976 464 17895424 [320,383,291,491,435,171] (S [] 19450442256) (S [762,763,618,619] 19451229456)) (B 27179294976 452 17891344 [] (B 27179294976 380 16847121 [288,488,432] (S [] 14904742416) (S [735,766,767,804,988,1006,1007,1020,806,807] 14632113936)) (B 27179294976 468 17895440 [324] (S [892,990,991,800] 31464112656) (B 27179294976 510 17895698 [310,366,418] (S [670,734] 23730471681) (S [] 36278915856))))) (B 22599045376 392 1114128 [] (B 27179294976 452 17891344 [] (S [] 36028171536) (S [580] 36278850576)) (B 22599045376 456 1118224 [] (S [] 36278850576) (B 22599045376 472 1118480 [328] (S [] 32285807376) (B 22599045376 510 1118498 [366,418] (S [670,734] 23730536961) (S [] 36295692816)))))) (B 13723832576 208 4368 [] (B 22599045376 392 1114128 [] (B 27179294976 452 17891344 [] (B 27179294976 366 16843026 [] (S [764,800,990,991,782,608] 18646315536) (S [40,104,36,100,12,76,44,108,34,10,74,42,6,70,38,265,14,78,46,110,33,9,73,41,5,69,37,266,13,77,45,109,3,35,268,11,43,260,7,296,39,264,15,79,47,580,584,773,774,804,989,990,991,1020,1021,1022,781,782,783,812,813,814] 19199632656)) (S [] 36278915856)) (B 22599045376 456 1118224 [] (S [584] 36278915856) (B 22599045376 384 1114112 [476,447,268,179] (S [608,987,779] 15140733456) (B 22599045376 508 1118497 [300,416] (S [] 35288924496) (B 22599045376 510 1118498 [302,418] (S [] 36295692801) (S [] 36295692816)))))) (B 13723832576 252 4401 [160] (B 22601076992 400 1114128 [] (S [584] 35541700896) (B 22601076992 464 1118224 [] (S [] 15156462096) (B 22601076992 472 1118240 [] (S [664,832] 10861495056) (B 22601076992 495 1118498 [335] (S [] 15156462096) (B 22601076992 510 1118513 [350,258,418] (S [] 19451425281) (S [] 19451302416)))))) (B 13723832576 400 8208 [] (B 18304078080 456 135184 [] (B 22884327680 254 1118482 [162] (S [580,832] 32252384016) (S [580,704] 36278915856)) (B 18304078080 254 69922 [162] (S [580,584] 15156389136) (B 18304078080 255 69923 [163,192] (S [] 32269160976) (S [584] 36295692816)))) (B 13723832576 464 8464 [] (B 18304078080 254 69922 [162] (S [592,832] 32269160976) (S [592,704] 36295692816)) (B 13723832576 472 8480 [] (B 18304082176 254 70162 [162] (S [] 10861433616) (B 18304082176 255 70163 [163,192,280,443] (S [] 32284828176) (S [] 36312339216))) (B 13723832576 384 8192 [476,447] (B 13723832576 176 4113 [271] (S [693] 6500533536) (B 13723832576 240 4369 [] (S [] 35289113616) (B 13723832576 250 4386 [] (S [584,592] 18546394656) (B 13723832576 223 4402 [131,316] (S [] 35557429776) (S [] 35776770576))))) (B 13723832576 254 4402 [162] (S [] 19451290896) (B 13723832576 508 8497 [416] (B 18306109696 154 65569 [] (S [584] 26448515376) (B 18306109696 186 65825 [] (S [] 26985320736) (B 18306109696 250 69921 [] (S [580,592] 26985320736) (B 18306109696 152 65568 [356] (S [832] 32285991216) (B 18306109696 158 65585 [] (S [832] 31516274976) (B 18306109696 320 69632 [188,383,291] (S [] 35810193696) (S [] 36045005136))))))) (B 13723832576 510 8498 [418] (S [] 36312404481) (B 13723832576 255 4403 [163,192] (S [] 32285872656) (S [] 36312404496))))))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_6_2 : checkCert 9 6 512 511 [92,63] [(4580179968,[2,3,4,5])] c_9_6_2 = true := by decide +kernel
private def c_9_6_4 : Cert := (B 13456445440 228 529 [] (B 22618972416 80 65792 [168] (B 31763669248 384 285212672 [464,447,279] (S [606,630,683,1004] 23463084336) (B 31763669248 456 286261504 [] (S [686,1004] 36011459856) (B 31763669248 492 286327056 [324,264,344] (S [814] 32302645776) (B 31763669248 508 286331152 [340,428,280,260] (S [] 27707916576) (S [686] 36295746576))))) (B 22618972416 132 65552 [96,152] (B 27182375168 336 16843008 [468] (S [655,685,686,989,990,991,1021] 31461566496) (B 27182375168 464 17891584 [] (S [985,988,989,1017,1021,769,833,865] 13226174496) (B 27182375168 500 17895696 [404,368,272] (S [798] 32269160976) (S [890] 36045136656)))) (B 22618972416 388 1114128 [] (S [624] 35004895536) (B 22618972416 468 1179920 [] (B 27200266496 384 17825792 [84,447] (S [606,680,757,1020,673] 23206576656) (B 27200266496 76 1048848 [] (S [] 36312523536) (S [672] 36278846736))) (B 22618972416 500 1184016 [272] (B 27200266496 76 1048848 [348] (S [819] 32252441616) (S [] 36278850576)) (B 22618972416 260 1048592 [508,280] (B 22618972416 368 1118464 [140] (S [] 31734448416) (S [624] 31767929136)) (B 22618972416 502 1184017 [274] (S [] 35020558656) (S [] 35020624176)))))))) (B 13456445440 484 4625 [] (B 22618972416 80 65792 [168] (B 31763669248 196 17825808 [288,368] (S [826,958] 36061848336) (S [683,686] 35004895536)) (B 22618972416 246 135441 [] (S [608,736] 35020558656) (B 22618972416 132 65552 [352] (S [882,890] 35004895536) (B 22618972416 388 1114128 [96,152] (S [] 36011528976) (B 22618972416 196 131088 [288] (B 22618972416 340 1114384 [] (S [680,894] 23494668816) (B 22618972416 382 1118737 [94] (S [] 36061848336) (S [826] 36329235216))) (S [736] 35020624176)))))) (B 13456445440 246 546 [] (B 22619037968 100 69648 [146] (B 36344967696 480 4581228544 [] (S [667,672] 36011590416) (B 36344967696 508 4581298432 [408,260,406] (S [808] 28008788256) (B 36344967696 510 4581298448 [364,410,264,262] (S [] 31767806721) (S [667] 36061848336)))) (B 22619037968 388 1114128 [] (S [592,656,616] 35004952896) (B 22619037968 492 1184016 [] (S [672] 36278908176) (B 22619037968 384 1114112 [447] (S [580,592] 36011586576) (B 22619037968 452 1179664 [] (B 27200336400 506 19009552 [258] (S [672] 22135735056) (S [656] 36262196256)) (B 22619037968 508 1188112 [260] (S [656,916] 36262196256) (B 22619037968 510 1188128 [264,262] (S [] 36278977281) (S [656] 36278973456)))))))) (B 13456445440 500 4641 [] (B 22619037952 96 69632 [404,152] (S [670,926] 36291498336) (B 22619037952 100 69648 [400] (S [922] 36293645856) (B 22619037952 68 65552 [432] (S [954] 36329169936) (B 22619037952 388 1114128 [112,136] (S [] 28008788496) (B 22619037952 196 131088 [304] (B 22619037952 364 1118480 [] (S [826] 32285995536) (S [826,832] 32252441616)) (S [] 36278973456)))))) (B 13456445440 96 272 [152] (B 22601076736 196 69633 [] (B 27182375168 464 17891584 [] (S [751] 23695946256) (B 27182375168 510 17895953 [314,358,414,262] (S [] 19451302401) (S [] 35557418256))) (B 22601076736 452 1118209 [] (S [] 23730594576) (B 22601076736 508 1118497 [356,412,260] (S [579,839] 23730590496) (B 22601076736 510 1118498 [358,414,262] (S [669] 36011528961) (S [670] 36011528976))))) (B 13456445440 132 257 [] (B 22601146624 480 1118464 [] (S [] 36045136656) (B 22601146624 320 1052672 [452,383] (B 22601146624 223 70162 [91,292] (S [686] 19418001936) (S [] 35810190096)) (B 22601146624 510 1118993 [378,262] (S [670] 36061848321) (S [] 36061848336)))) (B 13456445440 388 4353 [] (S [] 35004956976) (B 13456445440 260 4097 [508] (B 18037743872 94 4625 [] (S [] 23730598176) (S [80,72,24,135,68,20,139,12,147,28,92,66,18,141,10,149,26,90,6,153,22,86,14,78,30,94,65,17,142,9,150,25,89,5,154,21,85,13,77,29,93,3,156,19,83,11,75,27,132,7,71,23,136,15,144,31] 23746326816)) (B 13456445440 196 513 [] (B 18037743872 146 4353 [] (B 31762690576 510 286335248 [364,314,262] (B 31762690576 416 285216768 [94] (B 36344967696 157 268505345 [] (S [742] 31767933441) (S [] 23730598401)) (B 31762690576 93 1118465 [] (S [160,144,48,176,136,40,277,24,152,56,184,132,36,164,20,148,52,180,12,140,44,172,28,156,60,188,129,33,284,17,145,49,177,9,308,41,169,25,153,57,185,5,133,37,165,21,149,53,13,141,45,29,157,61,670,776,784] 28008788481) (S [670] 32302707201))) (S [1014] 36056810256)) (B 18037743872 434 70145 [] (S [] 15120949536) (B 18037743872 510 74513 [314,262] (B 22619042320 352 1118208 [158] (B 31763673616 93 1057025 [] (S [160,144,48,269,136,40,277,24,293,56,184,132,36,164,20,148,52,180,12,140,44,172,28,156,60,188,129,33,161,17,145,49,177,9,137,41,169,25,153,57,185,5,133,37,165,21,149,53,13,141,45,29,157,61,742,776,784] 27741401601) (S [] 23746327041)) (B 22619042320 93 73985 [] (S [160,144,48,269,136,40,277,24,293,56,184,132,36,164,20,148,52,180,12,140,44,172,28,156,60,188,129,33,161,17,145,49,177,9,137,41,169,25,153,57,185,5,133,37,165,21,149,53,13,141,45,29,157,61,776,784] 28008788481) (S [96,80,48,269,72,40,277,24,293,56,120,68,36,100,20,84,52,116,12,76,44,108,28,92,60,124,65,33,97,17,81,49,113,9,73,41,105,25,89,57,121,5,69,37,101,21,85,53,117,13,77,45,109,29,93,61] 32302707201))) (S [] 35770557216)))) (B 13456445440 452 4609 [] (S [] 34752250416) (B 13456445440 502 4642 [] (S [] 35020681536) (B 13456445440 510 4658 [262] (S [] 35020685361) (S [] 35020685616)))))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_6_4 : checkCert 9 6 512 511 [248,63] [(4580179968,[19,2,3,4,5])] c_9_6_4 = true := by decide +kernel
private def c_9_6_5 : Cert := (B 4580179968 88 18 [] (B 13723832320 240 4369 [] (B 27182370816 492 17895441 [] (B 31763669248 96 1114112 [396,144] (S [774,894,926] 23463211536) (B 31763669248 506 286331137 [266,418] (S [832] 31516275216) (S [] 36329165856))) (B 27182370816 96 69632 [144] (S [643,646,670,772,926] 35742029616) (B 27182370816 384 17825792 [472,447] (S [633,636,764,1017,777] 35273384976) (B 27182370816 416 17829888 [504,264] (S [606] 31751217936) (B 27182370816 488 17895440 [] (B 27182370816 68 65537 [] (S [764] 35251512336) (B 27182370816 100 69633 [] (S [772,1012,1020] 36309393696) (S [772] 36329112336))) (B 27182370816 508 17895697 [268,420] (S [] 18916651296) (S [] 36329169936))))))) (B 13723832320 252 4386 [164] (B 22600098048 496 1118480 [] (S [656,832] 32302638096) (B 22600098048 464 1118464 [] (S [656] 15140733456) (B 22600098048 506 1118737 [418] (S [634,778,896] 26985443856) (S [770] 35541823776)))) (B 13723832320 500 8466 [] (B 22885376256 224 1114128 [276] (S [798,832,895,896] 27703738896) (S [704] 35825914416)) (B 13723832320 224 4353 [] (S [772,1020] 35743220016) (B 13723832320 496 8465 [] (B 22887403520 96 69632 [400] (S [644,926] 35825795856) (B 22887403520 255 1118483 [167,192,304] (S [772,988] 32252384016) (S [832] 34985173776))) (B 13723832320 416 8193 [504] (S [606,704] 34985173776) (B 13723832320 480 8449 [] (S [800,704] 35020624656) (B 13723832320 192 4352 [255,167] (S [] 31444776576) (B 13723832320 508 8482 [420] (S [636] 36329231136) (S [] 35825918736)))))))))) (B 4580179968 240 34 [] (B 13456441344 118 290 [] (B 22601138448 424 1114369 [] (S [592,766] 36293665281) (B 22601138448 416 1114368 [] (S [608] 36309393936) (B 22601138448 504 1118721 [264,382] (S [592] 27741397776) (S [592,1014] 36326105616)))) (B 13456441344 492 4626 [] (B 22618968320 68 65552 [424] (S [954] 36329177616) (B 22618968320 204 131104 [288] (S [] 36295754256) (S [] 36295558416))) (B 13456441344 136 257 [] (B 22601142272 260 1048577 [396,500] (S [762] 28008788496) (S [] 34984064016)) (B 13456441344 392 4353 [] (S [] 36275831136) (B 13456441344 204 514 [] (B 18037739776 458 73745 [] (S [] 36278719536) (B 18037739776 384 69632 [447] (S [990] 35825861136) (S [] 36295496736))) (B 13456441344 460 4610 [] (B 18037739776 200 8208 [260,500] (S [822] 35772638736) (S [] 36295496736)) (B 13456441344 200 513 [] (B 18037739520 452 73729 [] (S [] 36262073376) (S [] 35020428336)) (B 13456441344 456 4609 [] (S [] 36278850576) (B 13456441344 384 4352 [447] (S [] 36028367376) (S [] 36295562256)))))))))) (B 4580179968 94 20 [] (B 13723832592 252 4401 [] (B 27182375440 400 17826048 [] (S [] 36294648096) (B 27182375440 496 17895680 [] (S [672,720,736,800] 32285872656) (B 27182375440 384 17825792 [478,447] (S [40,104,36,100,12,76,44,108,34,98,10,74,42,106,6,70,38,102,14,78,46,110,33,97,9,73,41,105,5,69,37,101,13,77,45,130,3,67,35,99,11,75,43,132,7,71,39,136,15,79,47,578,580,584,592,608,686] 19435696656) (B 27182375440 510 17896208 [258,416] (B 27182375440 157 1049345 [415] (B 27182375440 316 16782080 [194] (B 27182375440 336 16843008 [174] (B 31763669520 109 1114625 [367] (S [648] 23697175041) (S [] 19451425281)) (B 27182375440 349 16843521 [] (B 27182375440 109 70145 [367] (S [] 27992076801) (S [] 32285995521)) (S [577] 31516275201))) (S [285,48,112,40,104,24,88,56,120,36,100,20,84,52,116,12,76,44,108,28,92,60,124,316,33,97,17,81,49,113,9,73,41,105,25,89,57,260,5,69,37,101,21,85,53,264,13,77,45,272,29,93,61,580,584,592] 31767933441)) (S [333,397,269,341,405,277,24,152,88,216,345,409,281,20,148,84,212,12,140,76,204,28,156,92,220,412,284,17,145,81,209,9,137,73,201,25,153,89,217,5,133,69,197,21,149,85,213,13,141,77,205,29,157,93,641,704] 23730598401)) (S [346,410,282,362,426,298,48,176,112,240,370,434,306,40,168,104,232,24,152,88,216,56,184,120,248,376,440,312,34,162,98,226,18,146,82,210,50,178,114,242,10,138,74,202,42,170,106,234,26,154,90,218,58,122,704,895,832] 36311544096))))) (B 13723832592 504 8481 [] (S [672] 36312523536) (B 13723832592 144 4112 [] (S [800] 32284828176) (B 13723832592 400 8208 [] (S [580] 22421849616) (B 13723832592 384 8192 [478,447] (S [592] 36045140496) (B 13723832592 254 4417 [160] (S [] 32284828176) (B 13723832592 510 8513 [416] (S [] 18846590721) (S [348,412,284,144,428,300,48,176,112,240,136,436,308,40,168,104,232,24,152,88,216,56,184,120,248,132,440,312,36,164,100,228,20,148,84,212,52,180,116,244,12,140,76,204,44,172,108,236,28,156,92,220,60,124,767,895,704,832] 36311360016)))))))) (B 4580179968 252 36 [] (B 13456445696 416 4368 [] (S [151,24,88,155,20,84,12,76,28,92,157,18,82,10,74,26,90,6,70,22,86,14,78,30,94,158,17,81,9,73,25,89,5,69,21,85,13,77,29,93,3,67,19,83,11,75,27,91,7,71,23,87,15,79,31,592] 35810193696) (B 13456445696 288 4112 [] (S [720] 32285012496) (B 13456445696 496 4640 [] (S [286,302,48,112,310,40,104,24,88,56,120,314,36,100,20,84,52,116,12,76,44,108,28,92,60,124,316,34,98,18,82,50,114,10,74,42,106,26,90,58,122,6,70,38,102,22,86,54,118,14,78,46,110,30,94,832] 32302645776) (B 13456445696 383 4418 [320] (S [80,72,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,94,65,17,81,9,73,25,89,5,69,21,85,13,77,29,93,3,67,19,83,11,75,27,91,7,71,23,87,15,31,656,672] 23746327056) (B 13456445696 510 4673 [258] (S [285,301,48,112,309,40,104,24,88,56,120,313,36,100,20,84,52,116,12,76,44,108,28,92,60,124,316,33,97,17,81,49,113,9,73,41,105,25,89,57,121,5,69,37,101,21,85,53,117,13,77,45,109,29,93,61] 32302707201) (S [286,302,48,112,310,40,104,24,88,56,120,314,36,100,20,84,52,116,12,76,44,108,28,92,60,124,316,34,98,18,82,50,114,10,74,42,106,26,90,58,122,6,70,38,102,22,86,54,118,14,78,46,110,30,94,62] 32300741136)))))) (B 4580179968 504 51 [] (S [158,174,48,112,182,40,104,24,88,56,120,186,36,100,20,84,52,116,12,76,44,108,28,92,60,124,188,34,98,18,82,50,114,10,74,42,106,26,90,58,122,6,70,38,102,22,86,54,118,14,78,46,110,30,94,704] 36329235216) (B 4580179968 80 17 [] (S [] 35776570896) (B 4580179968 416 33 [] (S [144,136,24,152,132,20,148,12,140,28,156,130,18,146,10,138,26,154,6,134,22,150,14,142,30,158,129,17,145,9,137,25,153,5,133,21,149,13,141,29,157,3,131,19,147,11,139,27,155,7,135,23,151,15,143,31] 27250864656) (S [80,72,24,88,68,20,84,12,76,28,92,66,18,82,10,74,26,90,6,70,22,86,14,78,30,94,65,17,81,9,73,25,89,5,69,21,85,13,77,29,93,3,67,19,83,11,75,27,91,7,71,23,87,15,79,31,287,144,208,136,200,152,216,132,196,148,212,140,204,156,220,130,194,146,210,138,202,154,218,134,198,150,214,142,206,158,222,129,193,145,209,137,201,153,217,133,197,149,213,141,205,157,221,131,195,147,211,139,203,155,219,135,199,151,215,143,207,159,95,286,318,160,96,48,176,112,240,40,168,104,232,56,184,120,248,36,164,100,228,52,180,116,244,44,172,108,236,60,188,124,252,34,162,98,226,50,178,114,242,42,170,106,234,58,186,122,250,38,166,102,230,54,182,118,246,46,174,110,238,62,190,126,316,224] 23696975376))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_6_5 : checkCert 9 6 512 511 [63] [(4580179968,[35,19,2,3,4,5])] c_9_6_5 = true := by decide +kernel
private def c_9_6_3 : Cert := B 4580179968 248 35 [] c_9_6_4 c_9_6_5
private lemma h_9_6_3 : checkCert 9 6 512 511 [63] [(4580179968,[19,2,3,4,5])] c_9_6_3 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_6_4 h_9_6_5
private def c_9_6_1 : Cert := B 4580179968 92 19 [] c_9_6_2 c_9_6_3
private lemma h_9_6_1 : checkCert 9 6 512 511 [63] [(4580179968,[2,3,4,5])] c_9_6_1 = true :=
  checkCert_B_same rfl rfl rfl rfl rfl h_9_6_2 h_9_6_3
private lemma hcert_9_6 : checkCert 9 6 (2 ^ 9) (2 ^ 9 - 1) [2 ^ 6 - 1] (initExcOrb 9 6) c_9_6_1 = true :=
  h_9_6_1

private def c_9_7_1 : Cert := (B 4563402752 184 19 [] (B 13422891008 220 290 [] (B 22568640768 464 1114384 [] (S [656] 36090172176) (B 22568640768 320 1048592 [504] (S [702,712] 31545762576) (B 22568640768 448 1114128 [] (S [] 35020624656) (B 22568640768 500 1118496 [] (S [] 36091089936) (B 22568640768 508 1118752 [288,324] (S [644,652] 31814136096) (B 22568640768 510 1118753 [290,326] (S [] 36092322561) (S [] 36092138256))))))) (B 13422891008 208 273 [] (B 22600093696 508 1118497 [300,324] (S [] 35825860896) (B 22600093696 288 1048592 [496] (S [731,734,955,1019] 31191296016) (B 22600093696 416 1114128 [] (S [] 35288138256) (B 22600093696 488 1118240 [] (B 22600093696 500 1118481 [292] (S [] 27788587536) (S [] 36093305616)) (B 22600093696 504 1118496 [296,320] (S [648] 31545762576) (B 22600093696 510 1118498 [302,326] (S [] 35825861121) (S [] 35822912016))))))) (B 13422891008 496 4385 [] (B 22601142272 222 69906 [] (S [800] 35557429776) (S [] 35822912016)) (B 13422891008 222 291 [] (B 22568640784 504 1118736 [320] (S [648] 31545762576) (B 22568640784 508 1118752 [324] (S [] 35557552416) (B 22568640784 272 1048832 [] (S [955] 31762563456) (B 22568640784 400 1114368 [] (S [] 35525112336) (B 22568640784 510 1118768 [288,326] (B 22568640784 344 1049104 [166] (B 27182375184 413 17826321 [] (S [706] 31814136321) (B 27182375184 477 17891857 [133,421] (B 31763673616 287 268443921 [] (S [706] 31814136321) (S [704] 27238085121)) (B 27182375184 415 17826337 [] (S [706] 31814136321) (S [] 23227281921)))) (B 22568640784 349 1049121 [] (B 27149939216 415 17834257 [] (S [646,654,706] 31814136321) (S [] 23227281921)) (B 22568640784 477 1114657 [] (B 27149939216 280 16785408 [197,230,485] (S [654] 31814136321) (S [642,646,654,704] 31516275201)) (S [] 23494668801)))) (S [] 35556569616)))))) (B 13422891008 508 4402 [324] (S [] 35823956256) (B 13422891008 504 4401 [320] (S [648] 31545762576) (B 13422891008 288 4112 [] (S [959] 31242659856) (B 13422891008 416 4368 [] (S [] 35556569616) (B 13422891008 510 4403 [326] (S [] 35823956481) (S [] 35823956496)))))))))) (B 4563402752 188 20 [] (B 13422891264 222 306 [] (B 22568641040 504 1118736 [] (S [] 35556320016) (B 22568641040 272 1048832 [] (B 27133157904 392 17826048 [] (S [] 31813091856) (S [648,712] 35287093776)) (B 22568641040 400 1114368 [] (S [] 35287093776) (B 22568641040 432 1118464 [] (S [] 35288015376) (B 22568641040 508 1118992 [320] (S [644] 31545766176) (B 22568641040 510 1119008 [288,322] (B 22568641040 348 1049360 [162] (B 27182375440 413 17826561 [] (S [] 31814136321) (B 27182375440 415 17826577 [] (S [] 31814136321) (B 27182375440 477 17892097 [129,451,417] (B 27182375440 287 16778001 [] (S [] 31814136321) (S [] 27238085121)) (S [] 23227281921)))) (B 22568641040 349 1049361 [] (B 27182375440 415 17826577 [] (S [646] 31814136321) (S [] 23227281921)) (B 22568641040 477 1114897 [] (S [642,646,704] 31516275201) (S [] 23494668801)))) (S [] 35556385296))))))) (B 13422891264 504 4401 [] (S [] 35823706896) (B 13422891264 432 4384 [] (S [656] 35822789136) (B 13422891264 288 4112 [] (S [959] 31195287936) (B 13422891264 416 4368 [] (S [] 35556569616) (B 13422891264 508 4417 [320] (S [644] 31545766176) (B 13422891264 510 4418 [322] (S [] 35823772161) (S [] 35823772176)))))))) (B 4563402752 176 18 [] (B 13422886912 488 4370 [] (B 22568636416 192 65552 [296] (S [830] 35822789136) (S [] 36093178896)) (B 13422886912 480 4369 [] (B 22601072640 192 69632 [288] (S [830,959] 36057858576) (S [] 36092203536)) (B 13422886912 504 4386 [328] (S [] 31547728656) (B 13422886912 492 4371 [] (S [] 36093248016) (B 13422886912 320 4097 [496] (S [702] 35204326416) (B 13422886912 448 4353 [] (S [] 15155479056) (S [] 28040184336))))))) (B 4563402752 190 21 [] (B 13422891280 504 4401 [] (S [] 31815115536) (B 13422891280 508 4417 [] (S [] 35825922336) (B 13422891280 288 4112 [] (S [] 35539857936) (B 13422891280 510 4433 [320] (B 18019848464 317 65601 [] (B 22601146896 221 70401 [] (S [] 27253813761) (S [] 35825922561)) (S [] 27788587521)) (S [] 35806999056))))) (B 4563402752 496 35 [] (S [] 36093248016) (B 4563402752 504 36 [] (S [] 36093305616) (B 4563402752 480 34 [] (B 9144631296 272 257 [] (S [] 36092326416) (S [] 35539612176)) (B 4563402752 508 37 [] (S [] 36093309216) (B 4563402752 160 17 [] (S [] 35810193936) (S [192,160,96,224,144,80,208,48,176,112,240,136,72,200,40,168,104,232,24,152,88,216,56,184,120,248,132,68,196,36,164,100,228,20,148,84,212,52,180,116,244,12,140,76,204,44,172,108,236,28,156,92,220,60,188,124,252,130,66,194,34,162,98,226,18,146,82,210,50,178,114,242,10,138,74,202,42,170,106,234,26,154,90,218,58,186,122,250,6,134,70,198,38,166,102,230,22,150,86,214,54,182,118,246,14,142,78,206,46,174,110,238,30,158,94,222,62,190,126] 36061852176))))))))))
set_option maxHeartbeats 4000000 in
private lemma h_9_7_1 : checkCert 9 7 512 511 [127] [(4563402752,[2,3,4,5,6])] c_9_7_1 = true := by decide +kernel
private lemma hcert_9_7 : checkCert 9 7 (2 ^ 9) (2 ^ 9 - 1) [2 ^ 7 - 1] (initExcOrb 9 7) c_9_7_1 = true :=
  h_9_7_1

private def c_9_8_1 : Cert := (B 4294967296 376 20 [] (B 8607830016 432 289 [] (S [] 28008727056) (B 8607830016 444 306 [] (S [] 32302703376) (B 8607830016 446 307 [] (S [] 23744360976) (S [] 28005839376)))) (B 4294967296 368 19 [] (B 8607825920 448 273 [] (S [] 23744360976) (B 8607825920 384 257 [] (S [] 28008788496) (S [] 32318374416))) (B 4294967296 380 21 [] (B 8607830272 446 322 [] (S [] 23744360976) (S [] 28005839376)) (B 4294967296 352 18 [] (B 8607760384 384 257 [] (S [] 27992076816) (S [] 32317452816)) (B 4294967296 382 22 [] (S [] 28008788496) (B 4294967296 320 17 [] (S [] 27788587536) (S [] 32318435856)))))))
private lemma h_9_8_1 : checkCert 9 8 512 511 [255] [(4294967296,[2,3,4,5,6,7])] c_9_8_1 = true := by decide +kernel
private lemma hcert_9_8 : checkCert 9 8 (2 ^ 9) (2 ^ 9 - 1) [2 ^ 8 - 1] (initExcOrb 9 8) c_9_8_1 = true :=
  h_9_8_1

end Certs

/-! ## Section 5: Main induction for `4 ≤ n ≤ 9` and `OMA.solution` -/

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

lemma posetSeq_eight (P : Finset (Fin 8) → Prop) (hP : IsDiffuse 8 P) : PosetSeq 8 P := by
  refine posetSeq_step (by omega) posetSeq_seven ?_ P hP
  intro r hr3 hrn
  interval_cases r
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_8_3_1 hcert_8_3
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_8_4_1 hcert_8_4
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_8_5_1 hcert_8_5
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_8_6_1 hcert_8_6
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_8_7_1 hcert_8_7

lemma posetSeq_nine (P : Finset (Fin 9) → Prop) (hP : IsDiffuse 9 P) : PosetSeq 9 P := by
  refine posetSeq_step (by omega) posetSeq_eight ?_ P hP
  intro r hr3 hrn
  interval_cases r
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_9_3_1 hcert_9_3
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_9_4_1 hcert_9_4
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_9_5_1 hcert_9_5
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_9_6_1 hcert_9_6
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_9_7_1 hcert_9_7
  · exact posetSeq_of_maxAtom_cert (by omega) (by omega) (by omega) c_9_8_1 hcert_9_8

end AL2020

theorem SeqTransfer.nine {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (h : S.card = 9) :
    SeqTransfer.Sequenceable S := by
  refine AL2020.sequenceable_of_posetSeq S h0 ?_
  rw [h]
  exact AL2020.posetSeq_nine

namespace SeqTransfer
open OMA.R_arxiv_2203_16658_R1_H3_R1

/-- This part of the argument works in infinite groups as well. -/
theorem ten_all_groups {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (h0 : (0 : G) ∉ A) (hn : A.card = 10) (hz : (∑ a ∈ A, a) = 0) :
    Sequenceable A := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hx0 : x ≠ 0 := fun he => h0 (he ▸ hx)
  obtain ⟨l,hl,hs,hpath⟩ := nine (A.erase x)
    (fun h => h0 (Finset.mem_of_mem_erase h)) (by rw [Finset.card_erase_of_mem hx,hn])
  rcases append_or_hit hx hx0 (by rwa [hz]) l hl hs hpath with done'|⟨i,hi,hu,he⟩
  · exact done'
  rw [hz] at he
  exact (hu.ne (hpath 0 i hi hu.le (by simpa using he.symm)).2).elim

theorem solved_first : OMA.R_arxiv_2203_16658_R1_H3_R1.H1 := by
  intro G _ _ _ A h0 hn hz
  exact ten_all_groups A h0 hn hz

end SeqTransfer

theorem OMA.solution : OMA.R_arxiv_2203_16658_R1_H3_R1.H1 :=
  SeqTransfer.solved_first
