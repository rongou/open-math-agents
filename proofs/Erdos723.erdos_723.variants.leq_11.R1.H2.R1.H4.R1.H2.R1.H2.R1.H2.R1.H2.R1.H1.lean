import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

/-! Classification of two-triple heavy-line patterns on six vertices. -/

namespace Erdos723TwoTripleClassify

open Finset
open scoped BigOperators

private def crossDisj : List (List (Fin 6)) := [[0,3], [0,4], [0,5], [1,3], [1,4], [1,5], [2,3], [2,4], [2,5]]
private def availSh : List (List (Fin 6)) := [[1,3], [2,3], [1,4], [2,4], [0,5], [1,5], [2,5], [3,5], [4,5]]

private def targets14 : List (List Nat) :=
  [[3,5,6,9,10,17,28,33,50],[3,5,6,9,10,20,24,44,49],[3,5,9,14,18,20,34,36,56],
   [3,5,9,14,18,20,24,34,36,49],[3,5,9,14,18,20,24,34,36,40,49],[3,5,6,9,10,17,20,44,50],
   [3,5,6,9,10,17,28,36,50],[3,5,6,9,17,24,33,42,52],[3,5,6,9,17,26,34,40,52],
   [3,5,6,9,18,24,36,42,49],[3,5,6,9,10,17,20,24,44,50],[3,5,6,9,10,17,20,33,44,50],
   [3,5,6,9,10,17,28,36,40,50],[3,5,6,9,10,17,20,24,33,44,50]]

private def decodeWit (c : Nat) : List (Fin 6) × Nat :=
  ((List.finRange 6).map fun i => ⟨((c >>> (3 * i.val)) &&& 7) % 6, Nat.mod_lt _ (by decide)⟩, (c >>> 18) &&& 15)

private def witDisjN : Nat := 0x468d80da36034cd80d1760368ca0d3328345ca0ec08b39422ce0a8b

private def witShN : List Nat :=
  [0xb062760545c606a72017546099b14189d70a3340346c006b52c189d, 0x2c270d81533181ad4609d32016ac509c340354c711336c270d, 0xb10a758529c80a9720335460d1b14429d014b52c429d, 0x2c350d614b5202acc60d532032ac50d436c350d, 0xa0d4344c0d51223544b50512d0968350d, 0x30346c9501765085d208d8f0346c, 0xc0d53253305945c170354c, 0x301ad421622f01ad4, 0xc14b53052d4, 0x34350d]

private def applyPermList (p : List (Fin 6)) (a : Fin 6) : Fin 6 :=
  p.getD a.val 0

private def isPerm6 (p : List (Fin 6)) : Bool :=
  (List.finRange 6).all fun y => (List.finRange 6).any fun x => applyPermList p x == y

private def sameNatSet (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

private def blockCode (p : List (Fin 6)) (blk : List (Fin 6)) : Nat :=
  blk.foldl (fun acc a => acc + (2 : Nat) ^ (applyPermList p a).val) 0

private def blocksDisj (k : Fin 10) : List (List (Fin 6)) :=
  [0,1,2] :: [3,4,5] :: ((List.finRange 9).filterMap fun i =>
    if i.val == k.val then none else some (crossDisj.getD i.val []))

private def blocksSh (x y : Fin 10) : List (List (Fin 6)) :=
  [0,1,2] :: [0,3,4] :: ((List.finRange 9).filterMap fun i =>
    if i.val == x.val || i.val == y.val then none else some (availSh.getD i.val []))

private def checkEntry (L : List (List (Fin 6))) (w : List (Fin 6) × Nat) : Bool :=
  w.2 < 14 && isPerm6 w.1 && sameNatSet (L.map (blockCode w.1)) (targets14.getD w.2 [])

private lemma check_all_disj :
    (List.finRange 10).all (fun k => checkEntry (blocksDisj k) (decodeWit (witDisjN >>> (22 * k.val)))) = true := by
  decide +kernel

private lemma check_all_sh :
    (List.finRange 10).all (fun x =>
      (List.finRange 10).all fun y =>
        if x.val ≤ y.val then checkEntry (blocksSh x y) (decodeWit ((witShN.getD x.val 0) >>> (22 * (y.val - x.val))))
        else true) = true := by
  decide +kernel

private lemma isPerm6_bijective (p : List (Fin 6)) (h : isPerm6 p = true) :
    Function.Bijective (applyPermList p) := by
  have hsurj : Function.Surjective (applyPermList p) := by
    intro y
    have hy : y ∈ List.finRange 6 := List.mem_finRange y
    simp only [isPerm6, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨x, _, hx⟩ := h y hy
    exact ⟨x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma sameNatSet_toFinset (l1 l2 : List Nat) (h : sameNatSet l1 l2 = true) :
    l1.toFinset = l2.toFinset := by
  simp only [sameNatSet, Bool.and_eq_true, List.all_eq_true] at h
  ext n
  simp only [List.mem_toFinset]
  exact ⟨fun hn => by simpa using h.1 n hn, fun hn => by simpa using h.2 n hn⟩

private lemma foldl_add_init (l : List (Fin 6)) (f : Fin 6 → Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private lemma blockCode_eq_sum (p : List (Fin 6)) (hp : isPerm6 p = true)
    (blk : List (Fin 6)) (hNodup : blk.Nodup) :
    let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (applyPermList p) (isPerm6_bijective p hp)
    (∑ a ∈ blk.toFinset.map e.toEmbedding, (2 : Nat)^a.val) = blockCode p blk := by
  intro e
  rw [Finset.sum_map]
  induction blk with
  | nil => simp [blockCode]
  | cons x xs ih =>
    rw [List.nodup_cons] at hNodup
    have hxnot : x ∉ xs.toFinset := by simpa using hNodup.1
    simp only [List.toFinset_cons, Finset.sum_insert hxnot, blockCode, List.foldl_cons, zero_add]
    rw [foldl_add_init, ih hNodup.2]
    rfl

private lemma blockList_image_eq (L : List (List (Fin 6))) (hNodup : ∀ blk ∈ L, blk.Nodup)
    (p : List (Fin 6)) (hp : isPerm6 p = true) :
    let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (applyPermList p) (isPerm6_bijective p hp)
    ((L.map List.toFinset).toFinset.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
      (L.map (blockCode p)).toFinset := by
  intro e
  ext n
  simp only [mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨X, ⟨blk, hblk, rfl⟩, rfl⟩
    exact ⟨blk, hblk, (blockCode_eq_sum p hp blk (hNodup blk hblk)).symm⟩
  · rintro ⟨blk, hblk, rfl⟩
    exact ⟨blk.toFinset, ⟨blk, hblk, rfl⟩, blockCode_eq_sum p hp blk (hNodup blk hblk)⟩

private lemma image_comp_perm (F : Finset (Finset (Fin 6))) (e0 e1 : Equiv.Perm (Fin 6)) :
    (F.image fun X => ∑ a ∈ X.map (e0.trans e1).toEmbedding, (2 : Nat)^a.val) =
    ((F.image fun X => X.map e0.toEmbedding).image fun X => ∑ a ∈ X.map e1.toEmbedding, (2 : Nat)^a.val) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro X _
  simp

private lemma exists_perm_five (a b c d f : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbf : b ≠ f)
    (hcd : c ≠ d) (hcf : c ≠ f) (hdf : d ≠ f) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3 ∧ e f = 4 := by
  let e1 : Equiv.Perm (Fin 6) := Equiv.swap a 0
  have hb0 : e1 b ≠ 0 := fun h => hab (e1.injective (by simp [e1, h]))
  let e2 := e1.trans (Equiv.swap (e1 b) 1)
  have ha2 : e2 a = 0 := by simp [e2, e1, Equiv.swap_apply_of_ne_of_ne hb0.symm (by decide : (0 : Fin 6) ≠ 1)]
  have hb2 : e2 b = 1 := by simp [e2]
  have hc0 : e2 c ≠ 0 := fun h => hac (e2.injective (ha2.trans h.symm))
  have hc1 : e2 c ≠ 1 := fun h => hbc (e2.injective (hb2.trans h.symm))
  let e3 := e2.trans (Equiv.swap (e2 c) 2)
  have ha3 : e3 a = 0 := by simp [e3, ha2, Equiv.swap_apply_of_ne_of_ne hc0.symm (by decide : (0 : Fin 6) ≠ 2)]
  have hb3 : e3 b = 1 := by simp [e3, hb2, Equiv.swap_apply_of_ne_of_ne hc1.symm (by decide : (1 : Fin 6) ≠ 2)]
  have hc3 : e3 c = 2 := by simp [e3]
  have hd0 : e3 d ≠ 0 := fun h => had (e3.injective (ha3.trans h.symm))
  have hd1 : e3 d ≠ 1 := fun h => hbd (e3.injective (hb3.trans h.symm))
  have hd2 : e3 d ≠ 2 := fun h => hcd (e3.injective (hc3.trans h.symm))
  let e4 := e3.trans (Equiv.swap (e3 d) 3)
  have ha4 : e4 a = 0 := by simp [e4, ha3, Equiv.swap_apply_of_ne_of_ne hd0.symm (by decide : (0 : Fin 6) ≠ 3)]
  have hb4 : e4 b = 1 := by simp [e4, hb3, Equiv.swap_apply_of_ne_of_ne hd1.symm (by decide : (1 : Fin 6) ≠ 3)]
  have hc4 : e4 c = 2 := by simp [e4, hc3, Equiv.swap_apply_of_ne_of_ne hd2.symm (by decide : (2 : Fin 6) ≠ 3)]
  have hd4 : e4 d = 3 := by simp [e4]
  have hf0 : e4 f ≠ 0 := fun h => haf (e4.injective (ha4.trans h.symm))
  have hf1 : e4 f ≠ 1 := fun h => hbf (e4.injective (hb4.trans h.symm))
  have hf2 : e4 f ≠ 2 := fun h => hcf (e4.injective (hc4.trans h.symm))
  have hf3 : e4 f ≠ 3 := fun h => hdf (e4.injective (hd4.trans h.symm))
  let e5 := e4.trans (Equiv.swap (e4 f) 4)
  refine ⟨e5, ?_, ?_, ?_, ?_, ?_⟩
  · simp [e5, ha4, Equiv.swap_apply_of_ne_of_ne hf0.symm (by decide : (0 : Fin 6) ≠ 4)]
  · simp [e5, hb4, Equiv.swap_apply_of_ne_of_ne hf1.symm (by decide : (1 : Fin 6) ≠ 4)]
  · simp [e5, hc4, Equiv.swap_apply_of_ne_of_ne hf2.symm (by decide : (2 : Fin 6) ≠ 4)]
  · simp [e5, hd4, Equiv.swap_apply_of_ne_of_ne hf3.symm (by decide : (3 : Fin 6) ≠ 4)]
  · simp [e5]

private lemma blocksDisj_nodup (k : Fin 10) : ∀ blk ∈ blocksDisj k, blk.Nodup := by
  have h1 : ∀ k : Fin 10, (blocksDisj k).all (fun b => decide b.Nodup) = true := by decide +kernel
  intro blk hblk
  have := List.all_eq_true.mp (h1 k) blk hblk
  simpa using this

private lemma blocksSh_nodup (x y : Fin 10) : ∀ blk ∈ blocksSh x y, blk.Nodup := by
  have h1 : ∀ x y : Fin 10, (blocksSh x y).all (fun b => decide b.Nodup) = true := by decide +kernel
  intro blk hblk
  have := List.all_eq_true.mp (h1 x y) blk hblk
  simpa using this

private lemma mem_filterMap_fin9 (L : List (List (Fin 6))) (x y : Fin 10) (blk : List (Fin 6)) :
    blk ∈ (List.finRange 9).filterMap (fun i => if i.val == x.val || i.val == y.val then none else some (L.getD i.val [])) ↔
      ∃ i : Fin 9, L.getD i.val [] = blk ∧ i.val ≠ x.val ∧ i.val ≠ y.val := by
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hcond⟩
    by_cases h : (i.val == x.val || i.val == y.val) = true
    · simp [h] at hcond
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond
      refine ⟨i, hcond, ?_, ?_⟩
      · intro heq; apply h; simp [heq]
      · intro heq; apply h; simp [heq]
  · rintro ⟨i, rfl, hix, hiy⟩
    refine ⟨i, ?_⟩
    have h : ¬ (i.val == x.val || i.val == y.val) = true := by simp [hix, hiy]
    simp [h]

private lemma classify_two_triple (F : Finset (Finset (Fin 6)))
    (hSizes : ∀ X ∈ F, X.card = 2 ∨ X.card = 3)
    (hPair : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → (X ∩ Y).card ≤ 1)
    (hy : (F.filter fun T => T.card = 3).card = 2)
    (hx1 : 7 ≤ (F.filter fun T => T.card = 2).card)
    (hx2 : (F.filter fun T => T.card = 2).card ≤ 9)
    (hDisj : (F.filter fun T => T.card = 2).card ≠ 7 ∨
      ¬ (∃ T1 ∈ F, ∃ T2 ∈ F, T1.card = 3 ∧ T2.card = 3 ∧ T1 ∪ T2 = univ)) :
    ∃ (e : Equiv.Perm (Fin 6)) (idx : Fin 14),
      (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (targets14[idx.val]!).toFinset := by
  obtain ⟨T1, T2, hT12, hTrEq⟩ := Finset.card_eq_two.mp hy
  have hT1m : T1 ∈ F ∧ T1.card = 3 := by
    have := hTrEq ▸ mem_insert_self T1 {T2}
    exact mem_filter.mp this
  have hT2m : T2 ∈ F ∧ T2.card = 3 := by
    have := hTrEq ▸ mem_insert_of_mem (mem_singleton_self T2)
    exact mem_filter.mp this
  have hInterLe : (T1 ∩ T2).card ≤ 1 := hPair T1 hT1m.1 T2 hT2m.1 hT12
  by_cases hInter0 : (T1 ∩ T2).card = 0
  · -- Disjoint triples: |T1 ∪ T2| = 6, so T1 ∪ T2 = univ, hence x ≥ 8!
    have hUnion : T1 ∪ T2 = univ := by
      apply Finset.eq_univ_of_card
      have h := Finset.card_union_add_card_inter T1 T2
      have h6 : Fintype.card (Fin 6) = 6 := by decide
      omega
    have hx8 : 8 ≤ (F.filter fun T => T.card = 2).card := by
      rcases hDisj with hne | hno
      · omega
      · exfalso; exact hno ⟨T1, hT1m.1, T2, hT2m.1, hT1m.2, hT2m.2, hUnion⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT1m.2
    obtain ⟨d, f, g, hdf, hdg, hfg, rfl⟩ := Finset.card_eq_three.mp hT2m.2
    have hDisjT : Disjoint ({a, b, c} : Finset (Fin 6)) {d, f, g} :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hInter0)
    have hne : ∀ u ∈ ({a, b, c} : Finset (Fin 6)), ∀ v ∈ ({d, f, g} : Finset (Fin 6)), u ≠ v :=
      fun u hu v hv h => Finset.disjoint_left.mp hDisjT hu (h ▸ hv)
    obtain ⟨e0, ha, hb, hc, hd, hf⟩ := exists_perm_five a b c d f
      hab hac (hne a (by simp) d (by simp)) (hne a (by simp) f (by simp))
      hbc (hne b (by simp) d (by simp)) (hne b (by simp) f (by simp))
      (hne c (by simp) d (by simp)) (hne c (by simp) f (by simp)) hdf
    have hg : e0 g = 5 := by
      have hg0 : e0 g ≠ 0 := fun h => hne a (by simp) g (by simp) (e0.injective (ha.trans h.symm))
      have hg1 : e0 g ≠ 1 := fun h => hne b (by simp) g (by simp) (e0.injective (hb.trans h.symm))
      have hg2 : e0 g ≠ 2 := fun h => hne c (by simp) g (by simp) (e0.injective (hc.trans h.symm))
      have hg3 : e0 g ≠ 3 := fun h => hdg (e0.injective (hd.trans h.symm))
      have hg4 : e0 g ≠ 4 := fun h => hfg (e0.injective (hf.trans h.symm))
      generalize hgv : e0 g = v
      rw [hgv] at hg0 hg1 hg2 hg3 hg4
      fin_cases v <;> simp_all
    let F' := F.image fun X => X.map e0.toEmbedding
    let P2' := F'.filter fun X => X.card = 2
    have hP2'card : 8 ≤ P2'.card := by
      have hEqP : P2' = (F.filter fun X => X.card = 2).image (fun X => X.map e0.toEmbedding) := by
        ext Y
        simp only [P2', F', mem_filter, mem_image]
        constructor
        · rintro ⟨⟨X, hXF, rfl⟩, hXc⟩; exact ⟨X, ⟨hXF, by simpa using hXc⟩, rfl⟩
        · rintro ⟨X, ⟨hXF, hXc⟩, rfl⟩; exact ⟨⟨X, hXF, rfl⟩, by simpa using hXc⟩
      rw [hEqP, Finset.card_image_of_injective _ (Finset.map_injective e0.toEmbedding)]
      exact hx8
    have hCrossMem : ∀ u v : Fin 6, u ≠ v →
        (({u, v} : Finset (Fin 6)) ∩ {0, 1, 2}).card ≤ 1 →
        (({u, v} : Finset (Fin 6)) ∩ {3, 4, 5}).card ≤ 1 →
        [u, v] ∈ crossDisj ∨ [v, u] ∈ crossDisj := by
      intro u v huv h1 h2; fin_cases u <;> fin_cases v <;> revert huv h1 h2 <;> decide
    have hP2'sub : P2' ⊆ (crossDisj.map List.toFinset).toFinset := by
      intro Y hY
      obtain ⟨hYF', hYc⟩ := mem_filter.mp hY
      obtain ⟨X, hXF, rfl⟩ := mem_image.mp hYF'
      have hXc : X.card = 2 := by simpa using hYc
      have hXne1 : X ≠ {a, b, c} := fun h => by rw [h] at hXc; exact absurd hXc (by rw [hT1m.2]; decide)
      have hXne2 : X ≠ {d, f, g} := fun h => by rw [h] at hXc; exact absurd hXc (by rw [hT2m.2]; decide)
      have hI1 : (X.map e0.toEmbedding ∩ {0, 1, 2}).card ≤ 1 := by
        have h1 : ({a, b, c} : Finset (Fin 6)).map e0.toEmbedding = {0, 1, 2} := by simp [Finset.map_insert, ha, hb, hc]
        rw [← h1, ← Finset.map_inter, Finset.card_map]
        exact hPair X hXF _ hT1m.1 hXne1
      have hI2 : (X.map e0.toEmbedding ∩ {3, 4, 5}).card ≤ 1 := by
        have h2 : ({d, f, g} : Finset (Fin 6)).map e0.toEmbedding = {3, 4, 5} := by simp [Finset.map_insert, hd, hf, hg]
        rw [← h2, ← Finset.map_inter, Finset.card_map]
        exact hPair X hXF _ hT2m.1 hXne2
      obtain ⟨u, v, huv, hUV⟩ := Finset.card_eq_two.mp hYc
      rw [hUV] at hI1 hI2 ⊢
      simp only [List.mem_toFinset, List.mem_map]
      rcases hCrossMem u v huv hI1 hI2 with h | h
      · exact ⟨[u, v], h, by simp⟩
      · exact ⟨[v, u], h, by simp [pair_comm]⟩
    let U9 := (crossDisj.map List.toFinset).toFinset
    have hU9card : U9.card = 9 := by decide
    let R := U9 \ P2'
    have hRcard : R.card ≤ 1 := by
      have hsd := Finset.card_sdiff_of_subset hP2'sub
      change R.card = U9.card - P2'.card at hsd
      omega
    have hF'eq : F' = insert ({0, 1, 2} : Finset (Fin 6)) (insert {3, 4, 5} P2') := by
      ext Y
      simp only [mem_insert, P2', mem_filter]
      constructor
      · intro hY
        obtain ⟨X, hXF, rfl⟩ := mem_image.mp hY
        rcases hSizes X hXF with h2 | h3
        · right; right; exact ⟨hY, by simpa using h2⟩
        · have hXtr : X ∈ F.filter fun T => T.card = 3 := mem_filter.mpr ⟨hXF, h3⟩
          rw [hTrEq, mem_insert, mem_singleton] at hXtr
          rcases hXtr with rfl | rfl
          · left; simp [Finset.map_insert, ha, hb, hc]
          · right; left; simp [Finset.map_insert, hd, hf, hg]
      · rintro (rfl | rfl | ⟨hY, _⟩)
        · exact mem_image.mpr ⟨{a, b, c}, hT1m.1, by simp [Finset.map_insert, ha, hb, hc]⟩
        · exact mem_image.mpr ⟨{d, f, g}, hT2m.1, by simp [Finset.map_insert, hd, hf, hg]⟩
        · exact hY
    have hK : ∃ k : Fin 10, F' = ((blocksDisj k).map List.toFinset).toFinset := by
      have hInj9 : ∀ i j : Fin 9, (crossDisj[i.val]!).toFinset = (crossDisj[j.val]!).toFinset → i = j := by decide
      have hLen9 : crossDisj.length = 9 := by decide
      have hMake : ∀ k : Fin 10,
          (∀ i : Fin 9, (crossDisj[i.val]!).toFinset ∈ R ↔ i.val = k.val) →
          F' = ((blocksDisj k).map List.toFinset).toFinset := by
        intro k hRiff
        rw [hF'eq]
        have hP2eq : P2' = U9 \ R := by
          ext Y; simp only [R, mem_sdiff]
          exact ⟨fun h => ⟨hP2'sub h, fun h2 => h2.2 h⟩, fun ⟨h1, h2⟩ => by by_contra h; exact h2 ⟨h1, h⟩⟩
        rw [hP2eq]
        ext Y
        simp only [mem_insert, mem_sdiff, U9, blocksDisj, List.map_cons, List.toFinset_cons, List.toFinset_nil,
          List.mem_toFinset, List.mem_map]
        constructor
        · rintro (rfl | rfl | ⟨⟨blk, hblk, rfl⟩, hnotR⟩)
          · left; rfl
          · right; left; rfl
          · right; right
            obtain ⟨i, hil, rfl⟩ := List.mem_iff_getElem.mp hblk
            have hi9 : i < 9 := by omega
            have hpos : crossDisj[i]! = crossDisj[i] := getElem!_pos crossDisj i hil
            have hne : i ≠ k.val := (hRiff ⟨i, hi9⟩).not.mp (by dsimp only; rw [hpos]; exact hnotR)
            refine ⟨crossDisj.getD i [], ?_, ?_⟩
            · simp only [List.mem_filterMap, List.mem_finRange, true_and]
              refine ⟨⟨i, hi9⟩, ?_⟩
              simp [hne]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]; rfl
        · rintro (rfl | rfl | ⟨blk, hblk, rfl⟩)
          · left; rfl
          · right; left; rfl
          · right; right
            simp only [List.mem_filterMap, List.mem_finRange, true_and] at hblk
            rcases hblk with ⟨i, hcond⟩
            by_cases h : (i.val == k.val) = true
            · simp [h] at hcond
            · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond
              subst hcond
              have hil : i.val < crossDisj.length := by omega
              have hgd : crossDisj.getD i.val [] = crossDisj[i.val] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]; rfl
              rw [hgd]
              refine ⟨⟨crossDisj[i.val], List.getElem_mem hil, rfl⟩, ?_⟩
              have hne : i.val ≠ k.val := by intro heq; apply h; simp [heq]
              have hpos : crossDisj[i.val]! = crossDisj[i.val] := getElem!_pos crossDisj i.val hil
              rw [← hpos]
              exact (hRiff i).not.mpr hne
      interval_cases hRc : R.card
      · refine ⟨⟨9, by omega⟩, hMake _ ?_⟩
        intro i; have hRe := Finset.card_eq_zero.mp hRc; rw [hRe]; simp; omega
      · obtain ⟨Y1, hY1⟩ := Finset.card_eq_one.mp hRc
        have hY1U : Y1 ∈ U9 := (mem_sdiff.mp (hY1 ▸ mem_singleton_self Y1)).1
        obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hY1U)
        obtain ⟨i1, hi1l, rfl⟩ := List.mem_iff_getElem.mp hblk
        have hi19 : i1 < 9 := by omega
        have hi1eq : crossDisj[i1]! = crossDisj[i1] := getElem!_pos crossDisj i1 hi1l
        refine ⟨⟨i1, by omega⟩, hMake _ ?_⟩
        intro i
        rw [hY1, mem_singleton]
        constructor
        · intro h
          exact congrArg Fin.val (hInj9 i ⟨i1, hi19⟩ (h.trans (congrArg List.toFinset hi1eq.symm)))
        · intro h
          have : i = ⟨i1, hi19⟩ := Fin.ext h
          subst this
          exact congrArg List.toFinset hi1eq
    obtain ⟨k, hF'k⟩ := hK
    have hchk := List.all_eq_true.mp check_all_disj k (List.mem_finRange k)
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
    set w := decodeWit (witDisjN >>> (22 * k.val))
    obtain ⟨⟨hlt, hperm⟩, hsame⟩ := hchk
    let e1 := Equiv.ofBijective (applyPermList w.1) (isPerm6_bijective w.1 hperm)
    refine ⟨e0.trans e1, ⟨w.2, hlt⟩, ?_⟩
    rw [image_comp_perm]
    change (F'.image fun X => ∑ a ∈ X.map e1.toEmbedding, (2 : Nat)^a.val) = _
    rw [hF'k, blockList_image_eq _ (blocksDisj_nodup k) w.1 hperm]
    have hEqT : targets14.getD w.2 [] = targets14[w.2]! := by
      have hl : w.2 < targets14.length := by change w.2 < 14; exact hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, getElem!_pos targets14 w.2 hl]; rfl
    exact (sameNatSet_toFinset _ _ hsame).trans (congrArg List.toFinset hEqT)
  · -- Shared vertex: |T1 ∩ T2| = 1 -> normalize to {0,1,2}, {0,3,4}
    have hInter1 : (T1 ∩ T2).card = 1 := by omega
    obtain ⟨a, haInter⟩ := Finset.card_eq_one.mp hInter1
    have haT1 : a ∈ T1 := (mem_inter.mp (haInter ▸ mem_singleton_self a)).1
    have haT2 : a ∈ T2 := (mem_inter.mp (haInter ▸ mem_singleton_self a)).2
    have hT1e : (T1.erase a).card = 2 := by rw [Finset.card_erase_of_mem haT1, hT1m.2]
    have hT2e : (T2.erase a).card = 2 := by rw [Finset.card_erase_of_mem haT2, hT2m.2]
    obtain ⟨b, c, hbc, hT1er⟩ := Finset.card_eq_two.mp hT1e
    obtain ⟨d, f, hdf, hT2er⟩ := Finset.card_eq_two.mp hT2e
    have hT1eq : T1 = {a, b, c} := by rw [← Finset.insert_erase haT1, hT1er]
    have hT2eq : T2 = {a, d, f} := by rw [← Finset.insert_erase haT2, hT2er]
    have hab : a ≠ b := fun h => (Finset.notMem_erase a T1) (hT1er ▸ h ▸ mem_insert_self a _)
    have hac : a ≠ c := fun h => (Finset.notMem_erase a T1) (hT1er ▸ h ▸ mem_insert_of_mem (mem_singleton_self a))
    have had : a ≠ d := fun h => (Finset.notMem_erase a T2) (hT2er ▸ h ▸ mem_insert_self a _)
    have haf : a ≠ f := fun h => (Finset.notMem_erase a T2) (hT2er ▸ h ▸ mem_insert_of_mem (mem_singleton_self a))
    have hDisjE : ∀ u ∈ ({b, c} : Finset (Fin 6)), ∀ v ∈ ({d, f} : Finset (Fin 6)), u ≠ v := by
      intro u hu v hv huv
      subst huv
      have hu1 : u ∈ T1 := Finset.mem_of_mem_erase (hT1er ▸ hu)
      have hu2 : u ∈ T2 := Finset.mem_of_mem_erase (hT2er ▸ hv)
      have hua : u = a := mem_singleton.mp (haInter ▸ mem_inter.mpr ⟨hu1, hu2⟩)
      exact (Finset.notMem_erase a T1) (hT1er ▸ hua ▸ hu)
    obtain ⟨e0, ha, hb, hc, hd, hf⟩ := exists_perm_five a b c d f
      hab hac had haf hbc (hDisjE b (by simp) d (by simp)) (hDisjE b (by simp) f (by simp))
      (hDisjE c (by simp) d (by simp)) (hDisjE c (by simp) f (by simp)) hdf
    let F' := F.image fun X => X.map e0.toEmbedding
    let P2' := F'.filter fun X => X.card = 2
    have hP2'card : 7 ≤ P2'.card := by
      have hEqP : P2' = (F.filter fun X => X.card = 2).image (fun X => X.map e0.toEmbedding) := by
        ext Y
        simp only [P2', F', mem_filter, mem_image]
        constructor
        · rintro ⟨⟨X, hXF, rfl⟩, hXc⟩; exact ⟨X, ⟨hXF, by simpa using hXc⟩, rfl⟩
        · rintro ⟨X, ⟨hXF, hXc⟩, rfl⟩; exact ⟨⟨X, hXF, rfl⟩, by simpa using hXc⟩
      rw [hEqP, Finset.card_image_of_injective _ (Finset.map_injective e0.toEmbedding)]
      exact hx1
    have hShMem : ∀ u v : Fin 6, u ≠ v →
        (({u, v} : Finset (Fin 6)) ∩ {0, 1, 2}).card ≤ 1 →
        (({u, v} : Finset (Fin 6)) ∩ {0, 3, 4}).card ≤ 1 →
        [u, v] ∈ availSh ∨ [v, u] ∈ availSh := by
      intro u v huv h1 h2; fin_cases u <;> fin_cases v <;> revert huv h1 h2 <;> decide
    have hP2'sub : P2' ⊆ (availSh.map List.toFinset).toFinset := by
      intro Y hY
      obtain ⟨hYF', hYc⟩ := mem_filter.mp hY
      obtain ⟨X, hXF, rfl⟩ := mem_image.mp hYF'
      have hXc : X.card = 2 := by simpa using hYc
      have hXne1 : X ≠ T1 := fun h => by rw [h] at hXc; exact absurd hXc (by rw [hT1m.2]; decide)
      have hXne2 : X ≠ T2 := fun h => by rw [h] at hXc; exact absurd hXc (by rw [hT2m.2]; decide)
      have hI1 : (X.map e0.toEmbedding ∩ {0, 1, 2}).card ≤ 1 := by
        have h1 : T1.map e0.toEmbedding = {0, 1, 2} := by rw [hT1eq]; simp [Finset.map_insert, ha, hb, hc]
        rw [← h1, ← Finset.map_inter, Finset.card_map]
        exact hPair X hXF T1 hT1m.1 hXne1
      have hI2 : (X.map e0.toEmbedding ∩ {0, 3, 4}).card ≤ 1 := by
        have h2 : T2.map e0.toEmbedding = {0, 3, 4} := by rw [hT2eq]; simp [Finset.map_insert, ha, hd, hf]
        rw [← h2, ← Finset.map_inter, Finset.card_map]
        exact hPair X hXF T2 hT2m.1 hXne2
      obtain ⟨u, v, huv, hUV⟩ := Finset.card_eq_two.mp hYc
      rw [hUV] at hI1 hI2 ⊢
      simp only [List.mem_toFinset, List.mem_map]
      rcases hShMem u v huv hI1 hI2 with h | h
      · exact ⟨[u, v], h, by simp⟩
      · exact ⟨[v, u], h, by simp [pair_comm]⟩
    let U9 := (availSh.map List.toFinset).toFinset
    have hU9card : U9.card = 9 := by decide
    let R := U9 \ P2'
    have hRcard : R.card ≤ 2 := by
      have hsd := Finset.card_sdiff_of_subset hP2'sub
      change R.card = U9.card - P2'.card at hsd
      omega
    have hF'eq : F' = insert ({0, 1, 2} : Finset (Fin 6)) (insert {0, 3, 4} P2') := by
      ext Y
      simp only [mem_insert, P2', mem_filter]
      constructor
      · intro hY
        obtain ⟨X, hXF, rfl⟩ := mem_image.mp hY
        rcases hSizes X hXF with h2 | h3
        · right; right; exact ⟨hY, by simpa using h2⟩
        · have hXtr : X ∈ F.filter fun T => T.card = 3 := mem_filter.mpr ⟨hXF, h3⟩
          rw [hTrEq, mem_insert, mem_singleton] at hXtr
          rcases hXtr with rfl | rfl
          · left; rw [hT1eq]; simp [Finset.map_insert, ha, hb, hc]
          · right; left; rw [hT2eq]; simp [Finset.map_insert, ha, hd, hf]
      · rintro (rfl | rfl | ⟨hY, _⟩)
        · exact mem_image.mpr ⟨T1, hT1m.1, by rw [hT1eq]; simp [Finset.map_insert, ha, hb, hc]⟩
        · exact mem_image.mpr ⟨T2, hT2m.1, by rw [hT2eq]; simp [Finset.map_insert, ha, hd, hf]⟩
        · exact hY
    have hXY : ∃ x y : Fin 10, x.val ≤ y.val ∧ F' = ((blocksSh x y).map List.toFinset).toFinset := by
      have hInj9 : ∀ i j : Fin 9, (availSh[i.val]!).toFinset = (availSh[j.val]!).toFinset → i = j := by decide
      have hLen9 : availSh.length = 9 := by decide
      have hFindIdx : ∀ Y ∈ R, ∃ i : Fin 9, (availSh[i.val]!).toFinset = Y := by
        intro Y hY
        obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_sdiff.mp hY).1)
        obtain ⟨i, hil, rfl⟩ := List.mem_iff_getElem.mp hblk
        exact ⟨⟨i, by omega⟩, by rw [getElem!_pos availSh i hil]⟩
      have hMake : ∀ x y : Fin 10,
          (∀ i : Fin 9, (availSh[i.val]!).toFinset ∈ R ↔ i.val = x.val ∨ i.val = y.val) →
          F' = ((blocksSh x y).map List.toFinset).toFinset := by
        intro x y hRiff
        rw [hF'eq]
        have hP2eq : P2' = U9 \ R := by
          ext Y; simp only [R, mem_sdiff]
          exact ⟨fun h => ⟨hP2'sub h, fun h2 => h2.2 h⟩, fun ⟨h1, h2⟩ => by by_contra h; exact h2 ⟨h1, h⟩⟩
        rw [hP2eq]
        ext Y
        simp only [mem_insert, mem_sdiff, U9, blocksSh, List.map_cons, List.toFinset_cons, List.toFinset_nil,
          List.mem_toFinset, List.mem_map]
        constructor
        · rintro (rfl | rfl | ⟨⟨blk, hblk, rfl⟩, hnotR⟩)
          · left; rfl
          · right; left; rfl
          · right; right
            obtain ⟨i, hil, rfl⟩ := List.mem_iff_getElem.mp hblk
            have hi9 : i < 9 := by omega
            have hpos : availSh[i]! = availSh[i] := getElem!_pos availSh i hil
            have hne : i ≠ x.val ∧ i ≠ y.val := by
              have := (hRiff ⟨i, hi9⟩).not.mp (by dsimp only; rw [hpos]; exact hnotR)
              push Not at this; exact this
            refine ⟨availSh.getD i [], ?_, ?_⟩
            · rw [mem_filterMap_fin9]
              exact ⟨⟨i, hi9⟩, rfl, hne.1, hne.2⟩
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]; rfl
        · rintro (rfl | rfl | ⟨blk, hblk, rfl⟩)
          · left; rfl
          · right; left; rfl
          · right; right
            rw [mem_filterMap_fin9] at hblk
            obtain ⟨i, rfl, hix, hiy⟩ := hblk
            have hil : i.val < availSh.length := by omega
            have hgd : availSh.getD i.val [] = availSh[i.val] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]; rfl
            rw [hgd]
            refine ⟨⟨availSh[i.val], List.getElem_mem hil, rfl⟩, ?_⟩
            have hpos : availSh[i.val]! = availSh[i.val] := getElem!_pos availSh i.val hil
            rw [← hpos]
            exact (hRiff i).not.mpr (by push Not; exact ⟨hix, hiy⟩)
      interval_cases hRc : R.card
      · refine ⟨⟨9, by omega⟩, ⟨9, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
        intro i; have hRe := Finset.card_eq_zero.mp hRc; rw [hRe]; simp; omega
      · obtain ⟨Y1, hY1⟩ := Finset.card_eq_one.mp hRc
        obtain ⟨k1, hk1⟩ := hFindIdx Y1 (hY1 ▸ mem_singleton_self Y1)
        refine ⟨⟨k1.val, by omega⟩, ⟨9, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
        intro i
        rw [hY1, mem_singleton, ← hk1]
        constructor
        · intro h; left; exact congrArg Fin.val (hInj9 i k1 h)
        · rintro (h | h)
          · have : i = k1 := Fin.ext h; subst this; rfl
          · dsimp only at h; omega
      · obtain ⟨Y1, Y2, hY12, hReq⟩ := Finset.card_eq_two.mp hRc
        obtain ⟨k1, hk1⟩ := hFindIdx Y1 (hReq ▸ mem_insert_self Y1 _)
        obtain ⟨k2, hk2⟩ := hFindIdx Y2 (hReq ▸ mem_insert_of_mem (mem_singleton_self Y2))
        by_cases hle : k1.val ≤ k2.val
        · refine ⟨⟨k1.val, by omega⟩, ⟨k2.val, by omega⟩, hle, hMake _ _ ?_⟩
          intro i
          rw [hReq, mem_insert, mem_singleton, ← hk1, ← hk2]
          constructor
          · rintro (h | h)
            · left; exact congrArg Fin.val (hInj9 i k1 h)
            · right; exact congrArg Fin.val (hInj9 i k2 h)
          · rintro (h | h)
            · left; have : i = k1 := Fin.ext h; subst this; rfl
            · right; have : i = k2 := Fin.ext h; subst this; rfl
        · refine ⟨⟨k2.val, by omega⟩, ⟨k1.val, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
          intro i
          rw [hReq, mem_insert, mem_singleton, ← hk1, ← hk2]
          constructor
          · rintro (h | h)
            · right; exact congrArg Fin.val (hInj9 i k1 h)
            · left; exact congrArg Fin.val (hInj9 i k2 h)
          · rintro (h | h)
            · right; have : i = k2 := Fin.ext h; subst this; rfl
            · left; have : i = k1 := Fin.ext h; subst this; rfl
    obtain ⟨x, y, hxy, hF'xy⟩ := hXY
    have hchk := check_all_sh
    simp only [List.all_eq_true] at hchk
    have hxy_chk := hchk x (List.mem_finRange x) y (List.mem_finRange y)
    simp only [hxy, ↓reduceIte, checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hxy_chk
    set w := decodeWit ((witShN.getD x.val 0) >>> (22 * (y.val - x.val)))
    obtain ⟨⟨hlt, hperm⟩, hsame⟩ := hxy_chk
    let e1 := Equiv.ofBijective (applyPermList w.1) (isPerm6_bijective w.1 hperm)
    refine ⟨e0.trans e1, ⟨w.2, hlt⟩, ?_⟩
    rw [image_comp_perm]
    change (F'.image fun X => ∑ a ∈ X.map e1.toEmbedding, (2 : Nat)^a.val) = _
    rw [hF'xy, blockList_image_eq _ (blocksSh_nodup x y) w.1 hperm]
    have hEqT : targets14.getD w.2 [] = targets14[w.2]! := by
      have hl : w.2 < targets14.length := by change w.2 < 14; exact hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, getElem!_pos targets14 w.2 hl]; rfl
    exact (sameNatSet_toFinset _ _ hsame).trans (congrArg List.toFinset hEqT)

end Erdos723TwoTripleClassify

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  dsimp only
  intro H _hFive hMeet hMax hy hx1 hx2 hDisj notBad
  classical
  let C (p : Fin 19) := univ.filter fun a : Fin 6 => H a p = true
  let F := (univ.filter fun p => 2 ≤ (C p).card).image C
  have hSizes : ∀ X ∈ F, X.card = 2 ∨ X.card = 3 := by
    intro X hX
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hX
    have h1 := (mem_filter.mp hp).2
    have h2 := hMax p
    dsimp only [C] at h1 ⊢
    omega
  have hPair : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → (X ∩ Y).card ≤ 1 := by
    intro X hX Y hY hXY
    obtain ⟨p, _, rfl⟩ := mem_image.mp hX
    obtain ⟨q, _, rfl⟩ := mem_image.mp hY
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have hap : H a p = true := (mem_filter.mp (mem_inter.mp ha).1).2
    have haq : H a q = true := (mem_filter.mp (mem_inter.mp ha).2).2
    have hbp : H b p = true := (mem_filter.mp (mem_inter.mp hb).1).2
    have hbq : H b q = true := (mem_filter.mp (mem_inter.mp hb).2).2
    have hle := Finset.card_le_one.mp (hMeet a b hab)
    have hpq : p = q := hle p (mem_filter.mpr ⟨mem_univ p, hap, hbp⟩) q (mem_filter.mpr ⟨mem_univ q, haq, hbq⟩)
    exact hXY (congrArg C hpq)
  have hDisj' : (F.filter fun T => T.card = 2).card ≠ 7 ∨
      ¬ (∃ T1 ∈ F, ∃ T2 ∈ F, T1.card = 3 ∧ T2.card = 3 ∧ T1 ∪ T2 = univ) := by
    rcases hDisj with h | h
    · left; exact h
    · right
      rintro ⟨T1, hT1, T2, hT2, h1, h2, hu⟩
      obtain ⟨p, _, rfl⟩ := mem_image.mp hT1
      obtain ⟨q, _, rfl⟩ := mem_image.mp hT2
      exact h ⟨p, q, h1, h2, hu⟩
  obtain ⟨e, idx, hEq⟩ := Erdos723TwoTripleClassify.classify_two_triple F hSizes hPair hy hx1 hx2 hDisj'
  by_cases hlt : idx.val < 3
  · exfalso
    apply notBad
    refine ⟨e, ⟨idx.val, hlt⟩, ?_⟩
    have : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
    rcases this with h0 | h1 | h2
    · simpa [h0, Erdos723TwoTripleClassify.targets14] using hEq
    · simpa [h1, Erdos723TwoTripleClassify.targets14] using hEq
    · simpa [h2, Erdos723TwoTripleClassify.targets14] using hEq
  · refine ⟨e, ⟨idx.val - 3, by omega⟩, ?_⟩
    have hEq' : (Erdos723TwoTripleClassify.targets14[idx.val]!).toFinset =
        (([[3,5,9,14,18,20,24,34,36,49],[3,5,9,14,18,20,24,34,36,40,49],[3,5,6,9,10,17,20,44,50],[3,5,6,9,10,17,28,36,50],[3,5,6,9,17,24,33,42,52],[3,5,6,9,17,26,34,40,52],[3,5,6,9,18,24,36,42,49],[3,5,6,9,10,17,20,24,44,50],[3,5,6,9,10,17,20,33,44,50],[3,5,6,9,10,17,28,36,40,50],[3,5,6,9,10,17,20,24,33,44,50]] : List (List Nat))[idx.val - 3]!).toFinset := by
      have hge : 3 ≤ idx.val := by omega
      have hlt14 : idx.val < 14 := idx.isLt
      interval_cases idx.val <;> rfl
    exact hEq.trans hEq'
