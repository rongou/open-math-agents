import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2

open Finset

private abbrev ProfileRows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev ProfilePoints := Fin 19 ⊕ Fin 92
private abbrev ProfileMatrix := ProfileRows → ProfilePoints → Bool

private def NoRectangle (M : ProfileMatrix) : Prop :=
  ∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true →
    M l q = true → M m q = true → p = q

private def allPairMasksList : List Nat :=
  [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

private def excludedPairPatterns : List (List Nat) :=
  [ [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40]
  , [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48]
  , [3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48] ]

private def canonicalPairPatterns : List (List Nat) :=
  [ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [5, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 40, 48]
  , [5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40]
  , [10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 10, 12, 18, 20, 24, 33, 34, 36, 40, 48]
  , [9, 10, 12, 17, 18, 20, 33, 34, 36, 40, 48]
  , [6, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40]
  , [5, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40]
  , [6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 48] ]

private def compC0 : List (List Nat) :=
  [ [] ]

private def compC1 : List (List Nat) :=
  [ [3] ]

private def compC2 : List (List Nat) :=
  [ [3, 5], [3, 12] ]

private def compC3 : List (List Nat) :=
  [ [3, 5, 6], [3, 5, 9], [3, 6, 12], [3, 5, 24], [3, 12, 48] ]

private def compC4 : List (List Nat) :=
  [ [24, 34, 36, 48], [20, 24, 36, 40], [20, 24, 34, 40]
  , [3, 5, 6, 9], [3, 5, 9, 17], [3, 5, 6, 24]
  , [3, 5, 9, 48], [3, 6, 12, 48], [3, 5, 24, 40] ]

private def allCanonicalComplements : List (List Nat) :=
  compC0 ++ compC1 ++ compC2 ++ compC3 ++ compC4

private def mapMaskList (p : List Nat) (m : Nat) : Nat :=
  (List.range 6).foldl (fun acc i => if (m / 2^i) % 2 == 1 then acc + 2^(p.getD i 0) else acc) 0

private def mapMaskFn (f : Fin 6 → Fin 6) (m : Nat) : Nat :=
  (List.finRange 6).foldl (fun acc i => if (m / 2^i.val) % 2 == 1 then acc + 2^(f i).val else acc) 0

private def degIn (edges : List Nat) (v : Nat) : Nat :=
  edges.countP (fun m => (m / 2^v) % 2 == 1)

private def isPermList (p : List Nat) : Bool :=
  p.length == 6 && p.all (fun u => u < 6) && (List.range 6).all (fun u => p.contains u)

private def searchPerm (edges target : List Nat) : List Nat → List Nat → List Nat → Option (List Nat)
  | [], _, acc =>
    let p := acc.reverse
    if edges.all (fun m => target.contains (mapMaskList p m)) then some p else none
  | v :: vs, used, acc =>
    let dv := degIn edges v
    let cands := (List.range 6).filter (fun u => !used.contains u && degIn target u == dv)
    cands.findSome? (fun u => searchPerm edges target vs (u :: used) (u :: acc))

private def checkStep (prev next : List (List Nat)) : Bool :=
  prev.all fun base =>
    allPairMasksList.all fun m =>
      if base.contains m then true
      else
        let edges := m :: base
        next.any fun target =>
          match searchPerm edges target (List.range 6) [] [] with
          | none => false
          | some p =>
            isPermList p &&
            edges.all (fun x => target.contains (mapMaskList p x)) &&
            target.all (fun y => edges.any (fun x => mapMaskList p x == y))

private theorem checkStep_01 : checkStep compC0 compC1 = true := by decide
private theorem checkStep_12 : checkStep compC1 compC2 = true := by decide
private theorem checkStep_23 : checkStep compC2 compC3 = true := by decide
private theorem checkStep_34 : checkStep compC3 compC4 = true := by decide

private def allPairSets : Finset (Finset (Fin 6)) :=
  Finset.powersetCard 2 Finset.univ

private def pairMask (X : Finset (Fin 6)) : Nat :=
  ∑ a ∈ X, (2 : Nat)^a.val

private lemma allPairSets_card : allPairSets.card = 15 := by decide

private lemma allPairSets_image_pairMask : allPairSets.image pairMask = allPairMasksList.toFinset := by
  decide

private lemma pairMask_injOn : ∀ X ∈ allPairSets, ∀ Y ∈ allPairSets, pairMask X = pairMask Y → X = Y := by
  decide

private lemma mapMaskFn_pairMask (f : Fin 6 → Fin 6) (a b : Fin 6) (hab : a ≠ b) :
    mapMaskFn f (2^a.val + 2^b.val) = 2^(f a).val + 2^(f b).val := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals (simp [mapMaskFn, List.finRange]; try omega)

private lemma mapMaskFn_eq_pairMask_map (e : Equiv.Perm (Fin 6)) (X : Finset (Fin 6)) (hX : X ∈ allPairSets) :
    mapMaskFn e (pairMask X) = pairMask (X.map e.toEmbedding) := by
  rw [allPairSets, Finset.mem_powersetCard] at hX
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX.2
  have hmap : ({a, b} : Finset (Fin 6)).map e.toEmbedding = {e a, e b} := by
    ext x
    simp
  rw [hmap, pairMask, pairMask, Finset.sum_pair hab, Finset.sum_pair (e.injective.ne hab)]
  exact mapMaskFn_pairMask e a b hab

private lemma permOfList_exists (p : List Nat) (hp : isPermList p = true) :
    ∃ e : Equiv.Perm (Fin 6), ∀ m, mapMaskFn e m = mapMaskList p m := by
  simp only [isPermList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hlen, hlt⟩, hcov⟩ := hp
  have hget : ∀ i : Fin 6, p.getD i.val 0 < 6 := by
    intro i
    have hi : i.val < p.length := by omega
    simp only [List.getD_eq_getElem, hi]
    exact hlt _ (List.getElem_mem hi)
  let f : Fin 6 → Fin 6 := fun i => ⟨p.getD i.val 0, hget i⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy : p.contains y.val = true := hcov y.val (List.mem_range.mpr y.isLt)
    have hmem : y.val ∈ p := List.contains_iff_mem.mp hy
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [f, List.getD_eq_getElem, hidx, heq]
  have hbij : Function.Bijective f := (Finite.surjective_iff_bijective).mp hsurj
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro m
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  simp only [mapMaskFn, mapMaskList, hfr, hr, List.foldl_cons, List.foldl_nil,
    Equiv.ofBijective_apply, f]
  rfl

private lemma step_of_checkStep {prev next : List (List Nat)} (hcheck : checkStep prev next = true)
    (base : List Nat) (hbase : base ∈ prev) (m : Nat) (hm : m ∈ allPairMasksList)
    (hnot : m ∉ base) :
    ∃ e : Equiv.Perm (Fin 6), ∃ target ∈ next,
      ((insert m base.toFinset).image (mapMaskFn e)) = target.toFinset := by
  simp only [checkStep, List.all_eq_true] at hcheck
  have h1 := hcheck base hbase m hm
  have hnc : base.contains m = false := by
    cases hc : base.contains m
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hnot
  rw [hnc] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h1
  obtain ⟨target, ht, hmatch⟩ := h1
  cases hs : searchPerm (m :: base) target (List.range 6) [] [] with
  | none => simp [hs] at hmatch
  | some p =>
    simp only [hs, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hmatch
    obtain ⟨⟨hperm, hsub⟩, hsup⟩ := hmatch
    obtain ⟨e, he⟩ := permOfList_exists p hperm
    refine ⟨e, target, ht, ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he x]
      have hx' : x ∈ m :: base := by simpa using hx
      exact List.contains_iff_mem.mp (hsub x hx')
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hsup y hy
      refine ⟨x, by simpa using hx, ?_⟩
      rw [he x, hxy]

private lemma allPairSets_map_eq (e : Equiv.Perm (Fin 6)) :
    allPairSets.image (Finset.map e.toEmbedding) = allPairSets := by
  ext X
  simp only [Finset.mem_image, allPairSets, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    simpa using hY
  · intro hX
    refine ⟨X.map e.symm.toEmbedding, by simpa using hX, ?_⟩
    ext a
    simp

private lemma image_pairMask_map (e : Equiv.Perm (Fin 6)) (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) :
    (H.image (Finset.map e.toEmbedding)).image pairMask = (H.image pairMask).image (mapMaskFn e) := by
  ext m
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨Y, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨pairMask X, ⟨X, hX, rfl⟩, mapMaskFn_eq_pairMask_map e X (hH hX)⟩
  · rintro ⟨k, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X.map e.toEmbedding, ⟨X, hX, rfl⟩, (mapMaskFn_eq_pairMask_map e X (hH hX)).symm⟩

private lemma step_orbit {k : Nat} {prev next : List (List Nat)} (hcheck : checkStep prev next = true)
    (hprev : ∀ H : Finset (Finset (Fin 6)), H ⊆ allPairSets → H.card = k →
      ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ prev, (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset)
    (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = k + 1) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ next,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset := by
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨X, hX⟩ := hne
  let H' := H.erase X
  have hH'sub : H' ⊆ allPairSets := Finset.Subset.trans (Finset.erase_subset X H) hH
  have hH'card : H'.card = k := by
    rw [Finset.card_erase_of_mem hX, hcard]
    omega
  obtain ⟨e1, base, hbase, he1⟩ := hprev H' hH'sub hH'card
  let m := pairMask (X.map e1.toEmbedding)
  have hXmap : X.map e1.toEmbedding ∈ allPairSets := by
    rw [← allPairSets_map_eq e1]
    exact Finset.mem_image_of_mem _ (hH hX)
  have hm : m ∈ allPairMasksList := by
    have : m ∈ allPairMasksList.toFinset := by
      rw [← allPairSets_image_pairMask]
      exact Finset.mem_image_of_mem _ hXmap
    exact List.mem_toFinset.mp this
  have hnot : m ∉ base := by
    intro hmem
    have hmem' : m ∈ (H'.image (Finset.map e1.toEmbedding)).image pairMask := by
      rw [he1]
      exact List.mem_toFinset.mpr hmem
    simp only [Finset.mem_image] at hmem'
    obtain ⟨Y, ⟨Z, hZ, rfl⟩, hYZ⟩ := hmem'
    have hZmap : Z.map e1.toEmbedding ∈ allPairSets := by
      rw [← allPairSets_map_eq e1]
      exact Finset.mem_image_of_mem _ (hH'sub hZ)
    have hZeq : Z.map e1.toEmbedding = X.map e1.toEmbedding := pairMask_injOn _ hZmap _ hXmap hYZ
    have : Z = X := Finset.map_injective e1.toEmbedding hZeq
    exact (Finset.mem_erase.mp hZ).1 this
  obtain ⟨e2, target, htarget, he2⟩ := step_of_checkStep hcheck base hbase m hm hnot
  refine ⟨e1.trans e2, target, htarget, ?_⟩
  have hcomp : H.image (Finset.map (e1.trans e2).toEmbedding) =
      (H.image (Finset.map e1.toEmbedding)).image (Finset.map e2.toEmbedding) := by
    ext Y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      refine ⟨Z.map e1.toEmbedding, ⟨Z, hZ, rfl⟩, ?_⟩
      ext a
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e1 x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨W, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨Z, hZ, ?_⟩
      ext a
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e1 x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
  have hH1sub : H.image (Finset.map e1.toEmbedding) ⊆ allPairSets := by
    rw [← allPairSets_map_eq e1]
    exact Finset.image_subset_image hH
  rw [hcomp, image_pairMask_map e2 _ hH1sub]
  have hHsplit : (H.image (Finset.map e1.toEmbedding)).image pairMask = insert m base.toFinset := by
    rw [← he1, ← Finset.insert_erase hX]
    simp [Finset.image_insert, m, H']
  rw [hHsplit, he2]

private lemma orbit_0 (H : Finset (Finset (Fin 6))) (_ : H ⊆ allPairSets) (hcard : H.card = 0) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC0,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset := by
  refine ⟨Equiv.refl _, [], by simp [compC0], ?_⟩
  rw [Finset.card_eq_zero.mp hcard]
  simp

private lemma orbit_1 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 1) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC1,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_01 orbit_0 H hH hcard

private lemma orbit_2 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 2) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC2,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_12 orbit_1 H hH hcard

private lemma orbit_3 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 3) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC3,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_23 orbit_2 H hH hcard

private lemma orbit_4 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 4) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC4,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_34 orbit_3 H hH hcard

private theorem complement_orbit_covered (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ allPairSets) (hcard : H.card ≤ 4) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ allCanonicalComplements,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset := by
  have hcases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 := by omega
  rcases hcases with h | h | h | h | h
  · obtain ⟨e, t, ht, heq⟩ := orbit_0 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_1 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_2 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_3 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_4 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩

private lemma complement_to_pattern :
    ∀ t ∈ allCanonicalComplements,
      (∃ i : Fin 3, allPairMasksList.toFinset \ t.toFinset = (excludedPairPatterns[i.val]!).toFinset) ∨
      (∃ idx : Fin 15, allPairMasksList.toFinset \ t.toFinset = (canonicalPairPatterns[idx.val]!).toFinset) := by
  decide

private theorem pairPattern_orbit_covered (F : Finset (Finset (Fin 6)))
    (hcard2 : ∀ X ∈ F, X.card = 2) (hle : 11 ≤ F.card) :
    ∃ e : Equiv.Perm (Fin 6),
      (∃ i : Fin 3,
        (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (excludedPairPatterns[i.val]!).toFinset) ∨
      (∃ idx : Fin 15,
        (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (canonicalPairPatterns[idx.val]!).toFinset) := by
  have hFsub : F ⊆ allPairSets := fun X hX =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2 X hX⟩
  let H := allPairSets \ F
  have hHsub : H ⊆ allPairSets := Finset.sdiff_subset
  have hHcard : H.card ≤ 4 := by
    have hsum : H.card + F.card = allPairSets.card := Finset.card_sdiff_add_card_eq_card hFsub
    rw [allPairSets_card] at hsum
    omega
  obtain ⟨e, t, ht, heq⟩ := complement_orbit_covered H hHsub hHcard
  refine ⟨e, ?_⟩
  have himg : (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
      allPairMasksList.toFinset \ t.toFinset := by
    rw [← heq, ← allPairSets_image_pairMask]
    have hFeq : (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
        (F.image (Finset.map e.toEmbedding)).image pairMask := by
      ext m
      simp [pairMask]
    rw [hFeq]
    ext m
    simp only [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨Y, ⟨X, hX, rfl⟩, rfl⟩
      refine ⟨⟨X.map e.toEmbedding, ?_, rfl⟩, ?_⟩
      · rw [← allPairSets_map_eq e]
        exact Finset.mem_image_of_mem _ (hFsub hX)
      · rintro ⟨Z, ⟨W, hW, rfl⟩, hZW⟩
        have hWsub : W.map e.toEmbedding ∈ allPairSets := by
          rw [← allPairSets_map_eq e]
          exact Finset.mem_image_of_mem _ (hHsub hW)
        have hXsub : X.map e.toEmbedding ∈ allPairSets := by
          rw [← allPairSets_map_eq e]
          exact Finset.mem_image_of_mem _ (hFsub hX)
        have hWeq : W.map e.toEmbedding = X.map e.toEmbedding :=
          pairMask_injOn _ hWsub _ hXsub hZW
        have : W = X := Finset.map_injective e.toEmbedding hWeq
        exact (Finset.mem_sdiff.mp hW).2 (this ▸ hX)
    · rintro ⟨⟨Y, hY, rfl⟩, hnot⟩
      have hY' : Y ∈ allPairSets.image (Finset.map e.toEmbedding) := by
        rw [allPairSets_map_eq e]; exact hY
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY'
      by_cases hXF : X ∈ F
      · exact ⟨X.map e.toEmbedding, ⟨X, hXF, rfl⟩, rfl⟩
      · exfalso
        exact hnot ⟨X.map e.toEmbedding, ⟨X, Finset.mem_sdiff.mpr ⟨hX, hXF⟩, rfl⟩, rfl⟩
  rw [himg]
  exact complement_to_pattern t ht

private def pairPattern (M : ProfileMatrix) : Finset Nat :=
  let C (p : Fin 19) := Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let F := (Finset.univ.filter fun p => 2 ≤ (C p).card).image C
  F.image fun X => ∑ a ∈ X, (2 : Nat)^a.val

private def permFiveRows (e : Equiv.Perm (Fin 6)) (M : ProfileMatrix) : ProfileMatrix
  | .inl a, p => M (.inl (e.symm a)) p
  | .inr r, p => M (.inr r) p

private def HasCanonicalPairCompletion (idx : Fin 15) : Prop :=
  let R := ProfileRows
  let P := ProfilePoints
  let A (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ∃ M : R → P → Bool,
    (∀ l, (Finset.univ.filter fun p => M l p = true).card = 11) ∧
    NoRectangle M ∧
    (∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    pairPattern M = (canonicalPairPatterns[idx.val]!).toFinset

def H1 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, idx.val < 4 → ¬ (
    let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
    let P := Fin 19 ⊕ Fin 92
    let A (M : R → P → Bool) (p : P) :=
      (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (M : R → P → Bool) (p : P) :=
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    ∃ M : R → P → Bool,
      (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true → M l q = true → M m q = true → p = q) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
      (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
      (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
      (let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
       ((univ.filter fun p => 2 ≤ (C p).card).image C).image fun X => ∑ a ∈ X, (2 : Nat)^a.val) = (patterns[idx.val]!).toFinset)

def H2 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, 4 ≤ idx.val → ¬ (
    let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
    let P := Fin 19 ⊕ Fin 92
    let A (M : R → P → Bool) (p : P) :=
      (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (M : R → P → Bool) (p : P) :=
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    ∃ M : R → P → Bool,
      (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true → M l q = true → M m q = true → p = q) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
      (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
      (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
      (let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
       ((univ.filter fun p => 2 ≤ (C p).card).image C).image fun X => ∑ a ∈ X, (2 : Nat)^a.val) = (patterns[idx.val]!).toFinset)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  have h : ∀ idx : Fin 15, ¬ HasCanonicalPairCompletion idx := by
    intro idx
    by_cases hlt : idx.val < 4
    · exact h1 idx hlt
    · exact h2 idx (by omega)
  rintro ⟨M, hrows, _, hpairs, _, h5, h3, h1', h19, h92, hA2, hnotExcl⟩
  have hrect : NoRectangle M := fun l m hlm p q hlp hmp hlq hmq =>
    (hpairs l m hlm).unique ⟨hlp, hmp⟩ ⟨hlq, hmq⟩
  let C (p : Fin 19) := Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let P2 := Finset.univ.filter fun p : Fin 19 => 2 ≤ (C p).card
  let F := P2.image C
  have hcard2 : ∀ X ∈ F, X.card = 2 := by
    intro X hX
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
    have hge : 2 ≤ (C p).card := (Finset.mem_filter.mp hp).2
    have hle : (C p).card ≤ 2 := hA2 p
    omega
  have hP2card : 11 ≤ P2.card := by
    have hsum1 : ∑ p : Fin 19, (C p).card = 30 := by
      have hcomm : ∑ p : Fin 19, (C p).card =
          ∑ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card := by
        simp only [C, Finset.card_filter]
        exact Finset.sum_comm
      rw [hcomm]
      simp [h5]
    have hsplit : ∑ p : Fin 19, (C p).card =
        (∑ p ∈ P2, (C p).card) + (∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), (C p).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin 19 => 2 ≤ (C p).card)]
    have hle1 : ∑ p ∈ P2, (C p).card ≤ 2 * P2.card := by
      calc ∑ p ∈ P2, (C p).card ≤ ∑ _p ∈ P2, 2 := Finset.sum_le_sum (fun p _ => hA2 p)
        _ = 2 * P2.card := by simp [Nat.mul_comm]
    have hle2 : ∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), (C p).card ≤
        (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card)).card := by
      calc ∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), (C p).card
          ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), 1 := by
            apply Finset.sum_le_sum
            intro p hp
            have := (Finset.mem_filter.mp hp).2
            omega
        _ = (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card)).card := by simp
    have htot : P2.card + (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card)).card = 19 := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 19)) (fun p => 2 ≤ (C p).card) (fun _ => (1 : Nat))
      simpa [P2] using this
    omega
  have hCinj : Set.InjOn C (P2 : Set (Fin 19)) := by
    intro p hp q hq hpq
    have hpc : (C p).card = 2 := hcard2 (C p) (Finset.mem_image_of_mem C hp)
    obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hpc
    have haC : a ∈ C p := hCab ▸ Finset.mem_insert_self a {b}
    have hbC : b ∈ C p := hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haCq : a ∈ C q := hpq ▸ haC
    have hbCq : b ∈ C q := hpq ▸ hbC
    have hap : M (.inl a) (.inl p) = true := (Finset.mem_filter.mp haC).2
    have hbp : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hbC).2
    have haq : M (.inl a) (.inl q) = true := (Finset.mem_filter.mp haCq).2
    have hbq : M (.inl b) (.inl q) = true := (Finset.mem_filter.mp hbCq).2
    have heq := hrect (.inl a) (.inl b) (fun h => hab (Sum.inl.inj h)) (.inl p) (.inl q) hap hbp haq hbq
    exact Sum.inl.inj heq
  have hFcard : 11 ≤ F.card := by
    rw [Finset.card_image_of_injOn hCinj]
    exact hP2card
  obtain ⟨e, hcov⟩ := pairPattern_orbit_covered F hcard2 hFcard
  rcases hcov with ⟨i, hi⟩ | ⟨idx, hidx⟩
  · exact hnotExcl ⟨e, i, hi⟩
  · apply h idx
    have hAeq : ∀ p : ProfilePoints,
        (Finset.univ.filter fun a : Fin 6 => permFiveRows e M (.inl a) p = true).card =
        (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card := by
      intro p
      apply Finset.card_bij (fun a _ => e.symm a)
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      · intro a _ b _ hab
        exact e.symm.injective hab
      · intro b hb
        refine ⟨e b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa [permFiveRows] using (Finset.mem_filter.mp hb).2
    have hBeq : ∀ p : ProfilePoints,
        (Finset.univ.filter fun b : Fin 37 => permFiveRows e M (.inr (.inl b)) p = true).card =
        (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card := by
      intro p
      rfl
    refine ⟨permFiveRows e M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      cases l with
      | inl a => exact hrows (.inl (e.symm a))
      | inr r => exact hrows (.inr r)
    · intro l m hlm p q hlp hmp hlq hmq
      cases l with
      | inl a =>
        cases m with
        | inl b =>
          have hab : e.symm a ≠ e.symm b := fun h => hlm (congrArg Sum.inl (e.symm.injective h))
          exact hrect (.inl (e.symm a)) (.inl (e.symm b)) (fun h => hab (Sum.inl.inj h)) p q hlp hmp hlq hmq
        | inr r =>
          exact hrect (.inl (e.symm a)) (.inr r) (by simp) p q hlp hmp hlq hmq
      | inr r =>
        cases m with
        | inl b =>
          exact hrect (.inr r) (.inl (e.symm b)) (by simp) p q hlp hmp hlq hmq
        | inr s =>
          exact hrect (.inr r) (.inr s) hlm p q hlp hmp hlq hmq
    · intro a
      exact h5 (e.symm a)
    · exact h3
    · exact h1'
    · intro p
      dsimp only
      rw [hBeq (.inl p), hAeq (.inl p)]
      exact h19 p
    · intro p
      dsimp only
      rw [hBeq (.inr p), hAeq (.inr p)]
      exact h92 p
    · intro p
      dsimp only
      rw [hAeq (.inl p)]
      exact hA2 p
    · have hCmap : ∀ p : Fin 19,
          (Finset.univ.filter fun a : Fin 6 => permFiveRows e M (.inl a) (.inl p) = true) =
          (C p).map e.toEmbedding := by
        intro p
        ext a
        constructor
        · intro ha
          have hma : M (.inl (e.symm a)) (.inl p) = true := (Finset.mem_filter.mp ha).2
          exact Finset.mem_map.mpr ⟨e.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma⟩, by simp⟩
        · intro ha
          rcases Finset.mem_map.mp ha with ⟨b, hb, rfl⟩
          have hmb : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hb).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [permFiveRows] using hmb⟩
      have hpat : pairPattern (permFiveRows e M) =
          (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) := by
        ext m
        simp only [pairPattern, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hCmap, F, P2]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨C p, ⟨p, by simpa using hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨(C p).map e.toEmbedding, ⟨p, by simpa using hp, rfl⟩, rfl⟩
      rw [hpat, hidx]

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2
