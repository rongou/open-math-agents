import OMAReductions.R_mo_514705_R1_H2_R1

/-!
# Containment matchings in Phan's weighted Frankl problem

For six generating members, this proves the positive-degree inequality whenever
each element occurs in at most two generators, with no bound on the ground set
and arbitrary repeated columns. The proof works for every nonnegative increasing
set-weight. Knill, “Graph generated union-closed families of sets”, 1994
(arXiv:math/9409215), treated ordinary, unweighted abundance with arbitrarily many
generators of bounded incidence. The higher-degree weighted assertion here is
Phan's conjecture. Maximum generator incidence at least four is covered by
the earlier observation in ancestor desk note 803973.

A matching that pairs each row omitting a point with a larger row containing it
certifies that point for every nonnegative increasing set-weight. Hall's theorem
therefore gives a specific obstruction at each coordinate of any counterexample:
some collection of omitting rows has fewer neighbors among containing rows.

For complements of boxes in any finite Cartesian grid, every coordinate has
such a matching. Drop its coordinate value from a nontrivial factor of the
missing box. The rectangular hull of the resulting box together with the
distinguished point recovers the initial box. This applies in every dimension
and at all weights. The root desk note on structured searches had tested product
boxes and affine examples at unit weights. The same matching idea applies to
complements of flats of any finite matroid at every nonloop: extend the point
to a basis of the flat, remove it, take closure, and reconstruct by reinserting
the point and taking closure once more.
-/

namespace PhanGrid
open Finset

/-- Pairing a row with a larger row across one coordinate suffices for every
nonnegative increasing set-weight. -/
theorem coordinate_of_recover {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (p : α)
    (recover : Finset α → Finset α)
    (match_row : ∀ A ∈ F, p ∉ A → ∃ B ∈ F, p ∈ B ∧ A ⊆ B ∧ recover B = A)
    (w : Finset α → ℝ) (nonneg : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    (∑ A ∈ F.filter (p ∉ ·), w A) ≤ ∑ B ∈ F.filter (p ∈ ·), w (B.erase p) := by
  classical
  let N := F.filter (p ∉ ·)
  let P := F.filter (p ∈ ·)
  have h (A : Finset α) (hA : A ∈ N) :
      ∃ B ∈ P, A ⊆ B.erase p ∧ recover B = A := by
    obtain ⟨af,pa⟩ := Finset.mem_filter.mp hA
    obtain ⟨B,bf,pb,sub,rec⟩ := match_row A af pa
    exact ⟨B, Finset.mem_filter.mpr ⟨bf,pb⟩, Finset.subset_erase.mpr ⟨sub,pa⟩,rec⟩
  let f := fun A => if ha : A ∈ N then (h A ha).choose else ∅
  have spec (A : Finset α) (hA : A ∈ N) : f A ∈ P ∧ A ⊆ (f A).erase p ∧ recover (f A) = A := by
    simpa [f,hA] using (h A hA).choose_spec
  have inj : (↑N : Set (Finset α)).InjOn f := by
    intro A ha B hb eq
    simpa only [(spec A ha).2.2,(spec B hb).2.2] using congrArg recover eq
  have sub : N.image f ⊆ P := by
    intro B hb
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (spec A ha).1
  change ∑ A ∈ N, w A ≤ ∑ B ∈ P, w (B.erase p)
  calc
    _ ≤ ∑ A ∈ N, w ((f A).erase p) := Finset.sum_le_sum fun A hA => mono (spec A hA).2.1
    _ = ∑ B ∈ N.image f, w (B.erase p) := by rw [Finset.sum_image inj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun B _ _ => nonneg (B.erase p)

/-- Missing points in a rectangular box are closed under coordinate recombination.
For a row omitting p, adjoining a hyperplane through p leaves a missing box
from which its source is recovered by taking its rectangular hull with p. -/
theorem coordinate_rectangular {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (F : Finset (Finset (∀ i, β i))) (p : ∀ i, β i)
    (top : Finset.univ ∈ F)
    (mix : ∀ A ∈ F, ∀ x ∉ A, ∀ y ∉ A, ∀ i, Function.update x i (y i) ∉ A)
    (adjoin : ∀ A ∈ F, ∀ i, A ∪ Finset.univ.filter (fun x => x i = p i) ∈ F)
    (w : Finset (∀ i, β i) → ℝ) (nonneg : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    (∑ A ∈ F.filter (p ∉ ·), w A) ≤ ∑ B ∈ F.filter (p ∈ ·), w (B.erase p) := by
  classical
  let restore (B : Finset (∀ i, β i)) :=
    Finset.univ.filter (fun (x : ∀ i, β i) => ¬ ∀ i, x i = p i ∨ ∃ y ∉ B, y i = x i)
  apply coordinate_of_recover F p restore _ w nonneg mono
  intro A af pa
  have box (x : ∀ i, β i) (coords : ∀ i, ∃ y ∉ A, y i = x i) : x ∉ A := by
    choose y hy val using coords
    have fill (s : Finset ι) : ∃ z ∉ A, ∀ i ∈ s, z i = x i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨p,pa,by simp⟩
      | @insert i s hi ih =>
        obtain ⟨z,hz,matchs⟩ := ih
        refine ⟨Function.update z i (y i i), mix A af z hz (y i) (hy i) i, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with eq | hs
        · subst j
          simpa using val i
        · have ji : j ≠ i := fun e => hi (e ▸ hs)
          exact (Function.update_of_ne ji _ _).trans (matchs j hs)
    obtain ⟨z,hz,eq⟩ := fill Finset.univ
    have zx : z = x := funext fun i => eq i (Finset.mem_univ _)
    exact zx ▸ hz
  by_cases exists_diff : ∃ y ∉ A, y ≠ p
  · obtain ⟨y,ya,yp⟩ := exists_diff
    obtain ⟨i,di⟩ : ∃ i, y i ≠ p i := by
      by_contra! h
      exact yp (funext h)
    let B := A ∪ Finset.univ.filter (fun z => z i = p i)
    refine ⟨B,adjoin A af i,Finset.mem_union_right _ (by simp), Finset.subset_union_left, ?_⟩
    ext x
    simp only [restore, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · contrapose!
      intro xa j
      by_cases e : x j = p j
      · exact Or.inl e
      right
      by_cases ji : j = i
      · subst j
        exact ⟨x,by simpa [B,xa] using e,rfl⟩
      · let z := Function.update x i (y i)
        have za : z ∉ A := mix A af x xa y ya i
        refine ⟨z, ?_, Function.update_of_ne ji _ _⟩
        simpa [B,z,za,di] using (show Function.update x i (y i) ∉ A from za)
    · intro xa ok
      apply box x _ xa
      intro j
      rcases ok j with e | ⟨z,zb,eq⟩
      · exact ⟨p,pa,e.symm⟩
      · exact ⟨z,fun h => zb (Finset.mem_union_left _ h),eq⟩
  · refine ⟨Finset.univ,top,Finset.mem_univ _,Finset.subset_univ _,?_⟩
    ext x
    simp only [restore, Finset.mem_filter, Finset.mem_univ, not_true_eq_false,
      false_and, exists_false, or_false, true_and]
    constructor
    · contrapose!
      intro xa
      have eq : x = p := by
        by_contra h
        exact exists_diff ⟨x,xa,h⟩
      simp [eq]
    · intro hx eq
      exact pa (funext eq ▸ hx)

end PhanGrid

namespace PhanGrid
open Finset

/-- For the family of complements of all grid boxes, each point satisfies the
weighted Frankl inequality for every nonnegative increasing set weight. -/
theorem box_complements {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (p : ∀ i, β i) (w : Finset (∀ i, β i) → ℝ) (hw : ∀ A, 0 ≤ w A) (hm : Monotone w) :
    let F := Finset.univ.image (fun S : (i : ι) → Finset (β i) => (Fintype.piFinset S)ᶜ)
    (∑ A ∈ F.filter (p ∉ ·), w A) ≤ ∑ B ∈ F.filter (p ∈ ·), w (B.erase p) := by
  classical
  let F := Finset.univ.image (fun S : (i : ι) → Finset (β i) => (Fintype.piFinset S)ᶜ)
  apply coordinate_rectangular F p _ _ _ w hw hm
  · exact Finset.mem_image.mpr ⟨fun i => (∅ : Finset (β i)), Finset.mem_univ _, by simp⟩
  · intro A hA x hx y hy i
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hA
    simp only [Finset.mem_compl, not_not, Fintype.mem_piFinset] at hx hy ⊢
    intro j
    by_cases e : j = i
    · subst j
      simpa using hy i
    · simpa [Function.update_of_ne e] using hx j
  · intro A hA i
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hA
    refine Finset.mem_image.mpr ⟨Function.update S i ((S i).erase (p i)),Finset.mem_univ _,?_⟩
    ext z
    simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      Fintype.mem_piFinset]
    have iff : (∀ j, z j ∈ Function.update S i ((S i).erase (p i)) j) ↔
        (∀ j, z j ∈ S j) ∧ z i ≠ p i := by
      constructor
      · intro h
        have at_i : z i ∈ (S i).erase (p i) := by simpa using h i
        refine ⟨fun j => ?_, (Finset.mem_erase.mp at_i).1⟩
        by_cases eq : j = i
        · subst j
          exact (Finset.mem_erase.mp at_i).2
        · simpa [Function.update_of_ne eq] using h j
      · rintro ⟨h,ne⟩ j
        by_cases eq : j = i
        · subst j
          simpa using Finset.mem_erase.mpr ⟨ne,h i⟩
        · simpa [Function.update_of_ne eq] using h j
    rw [iff]
    tauto

end PhanGrid

namespace PhanGrid
open Finset

/-- A Hall witness for a coordinate is a collection of omitting rows with fewer
containing supersets in the family. If no such witness exists, one coordinate
satisfies every nonnegative increasing weighted inequality. -/
theorem coordinate_of_hall {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (p : α)
    (hall : ∀ S ⊆ F.filter (p ∉ ·), S.card ≤ (F.filter (fun B => p ∈ B ∧ ∃ A ∈ S, A ⊆ B)).card)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    (∑ A ∈ F.filter (p ∉ ·), w A) ≤ ∑ B ∈ F.filter (p ∈ ·), w (B.erase p) := by
  classical
  let N := F.filter (p ∉ ·)
  let extrows (a : N) := F.filter (fun B => p ∈ B ∧ (a : Finset α) ⊆ B)
  have cond (s : Finset N) : s.card ≤ (s.biUnion extrows).card := by
    let T := s.map (Function.Embedding.subtype (· ∈ N))
    have sub : T ⊆ N := by
      intro B hb
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hb
      exact a.property
    have eq : F.filter (fun B => p ∈ B ∧ ∃ A ∈ T, A ⊆ B) = s.biUnion extrows := by
      ext B
      constructor
      · intro hb
        obtain ⟨bf,pb,A,hA,ab⟩ := Finset.mem_filter.mp hb
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hA
        exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨bf,pb,ab⟩⟩
      · intro hb
        obtain ⟨a,ha,h⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨bf,pb,ab⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨bf,pb,a,Finset.mem_map.mpr ⟨a,ha,rfl⟩,ab⟩
    have hh := hall T sub
    rw [eq] at hh
    simpa only [T,Finset.card_map] using hh
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' extrows).mp cond
  let recover := fun B => if h : ∃ a, f a = B then (h.choose : Finset α) else ∅
  apply coordinate_of_recover F p recover _ w hw mono
  intro B bf pb
  let a : N := ⟨B,Finset.mem_filter.mpr ⟨bf,pb⟩⟩
  obtain ⟨ff,pf,sub⟩ := Finset.mem_filter.mp (hf a)
  refine ⟨f a,ff,pf,sub,?_⟩
  have ex : ∃ b, f b = f a := ⟨a,rfl⟩
  simp only [recover,dif_pos ex]
  exact congrArg Subtype.val (inj ex.choose_spec)

end PhanGrid

namespace PhanFive
open Finset

/-- If a finite family contains its top and has at most two members, any two of
its members are comparable. -/
private theorem chain_of_two {α : Type*} [DecidableEq α] {P : Finset (Finset α)} {U : Finset α}
    (top : U ∈ P) (covers : ∀ A ∈ P, A ⊆ U) (small : P.card ≤ 2)
    {A B : Finset α} (ha : A ∈ P) (hb : B ∈ P) : A ⊆ B ∨ B ⊆ A := by
  by_cases a : A = U
  · exact Or.inr (a ▸ covers B hb)
  by_cases b : B = U
  · exact Or.inl (b ▸ covers A ha)
  by_cases e : A = B
  · exact Or.inl e.subset
  have hsub : {A,B,U} ⊆ P := by simpa [Finset.insert_subset_iff] using And.intro ha (And.intro hb top)
  have hle := Finset.card_le_card hsub
  simp [e, a, b] at hle
  omega

/-- A maximum-incidence coordinate that is omitted by at most two generators
works simultaneously for every positive degree and every nonnegative layer. -/
theorem high_incidence {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    (G : ι → Finset α) {F : Finset (Finset α)} {U : Finset α} (k : α)
    (gens : ∀ i, G i ∈ F) (generate : ∀ A ∈ F, ∃ I : Finset ι, A = I.biUnion G)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (top : U ∈ F) (covers : ∀ A ∈ F, A ⊆ U)
    (hk : k ∈ U)
    (maximal : ∀ z, (Finset.univ.filter (fun i => z ∈ G i)).card ≤
      (Finset.univ.filter (fun i => k ∈ G i)).card)
    (few : (Finset.univ.filter (fun i => k ∉ G i)).card ≤ 2)
    (m : ℕ) (hm : 0 < m) (w : Finset α → ℝ) (hw : ∀ B, 0 ≤ w B) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, w B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, w B := by
  classical
  apply OMA.R_mo_514705_R1_H2_R1.coordinate_of_extension_counts F covers m k _ w hw
  intro C hC _
  obtain ⟨hCU, hCm⟩ := Finset.mem_powersetCard.mp hC
  have cpos : C.Nonempty := Finset.card_pos.mp (by omega)
  let D := Finset.univ.filter (fun i => k ∉ G i)
  let V := D.biUnion G
  let N := F.filter (fun A => C ⊆ A ∧ k ∉ A)
  let P := F.filter (fun A => C ⊆ A ∧ k ∈ A)
  change N.card ≤ P.card
  have rep (A : Finset α) (ha : A ∈ N) : ∃ I ⊆ D, I.Nonempty ∧ A = I.biUnion G := by
    obtain ⟨hAF, hCA, hkA⟩ := Finset.mem_filter.mp ha
    obtain ⟨I, rfl⟩ := generate A hAF
    refine ⟨I, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hki =>
      hkA (Finset.mem_biUnion.mpr ⟨i, hi, hki⟩)⟩, ?_, rfl⟩
    by_contra! h
    simpa [h] using cpos.mono hCA
  have bound : N.card ≤ 3 := by
    have incl : N ⊆ (D.powerset.erase ∅).image (fun I => I.biUnion G) := by
      intro A hA
      obtain ⟨I, hI, hi, rfl⟩ := rep A hA
      exact Finset.mem_image.mpr ⟨I, Finset.mem_erase.mpr ⟨hi.ne_empty, Finset.mem_powerset.mpr hI⟩, rfl⟩
    have eqc : (D.powerset.erase ∅).card = 2^D.card - 1 := by
      rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset]
    have hpow : 2 ^ D.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) few
    exact (Finset.card_le_card incl).trans (Finset.card_image_le.trans (by omega))
  by_cases hP : 3 ≤ P.card
  · exact bound.trans hP
  have htop : U ∈ P := Finset.mem_filter.mpr ⟨top, hCU, hk⟩
  have comp := @chain_of_two α _ P U htop
    (fun A ha => covers A (Finset.mem_filter.mp ha).1) (by omega)
  have misses (z : α) (hz : z ∈ V) : ∃ i, k ∈ G i ∧ z ∉ G i := by
    by_contra! h
    obtain ⟨i, hi, hiz⟩ := Finset.mem_biUnion.mp hz
    have lt : Finset.univ.filter (fun t => k ∈ G t) ⊂ Finset.univ.filter (fun t => z ∈ G t) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h t (Finset.mem_filter.mp ht).2⟩, ?_⟩
      intro eq
      have hzI : i ∈ Finset.univ.filter (fun t => z ∈ G t) := by simp [hiz]
      rw [← eq] at hzI
      exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hzI).2
    exact (Nat.not_lt_of_ge (maximal z)) (Finset.card_lt_card lt)
  have incl : N ⊆ P.image (fun T => T ∩ V) := by
    intro A hA
    obtain ⟨hAF, hCA, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨I, hI, _, eI⟩ := rep A hA
    have av : A ⊆ V := by
      rw [eI]
      intro z hz
      obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨i, hI hi, hzi⟩
    let Q := P.filter (A ⊆ ·)
    have hQ : Q.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨htop, covers A hAF⟩⟩
    obtain ⟨T, hT, hmin⟩ := Q.exists_min_image Finset.card hQ
    obtain ⟨hTP, hAT⟩ := Finset.mem_filter.mp hT
    have least (B : Finset α) (hb : B ∈ Q) : T ⊆ B := by
      rcases comp hTP (Finset.mem_filter.mp hb).1 with ht | hb'
      · exact ht
      · exact (Finset.eq_of_subset_of_card_le hb' (hmin B hb)).ge
    refine Finset.mem_image.mpr ⟨T, hTP, Finset.Subset.antisymm ?_ (Finset.subset_inter hAT av)⟩
    intro z hz
    obtain ⟨hzT, hzV⟩ := Finset.mem_inter.mp hz
    obtain ⟨i, hi, hzi⟩ := misses z hzV
    have hp : A ∪ G i ∈ P := Finset.mem_filter.mpr ⟨closed A hAF _ (gens i),
      hCA.trans Finset.subset_union_left, Finset.mem_union_right _ hi⟩
    have h := least (A ∪ G i) (Finset.mem_filter.mpr ⟨hp, Finset.subset_union_left⟩) hzT
    exact (Finset.mem_union.mp h).resolve_right hzi
  exact (Finset.card_le_card incl).trans Finset.card_image_le

end PhanFive

namespace PhanFive

open Finset

/-- Pass one weighted inequality back from a family with duplicate columns
identified. Erasing one representative can only leave more weight than erasing
the entire class. -/
theorem lift_coordinate {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset α)) (U : Finset α) (cover : ∀ A ∈ F, A ⊆ U)
    (sig : α → β) (sat : ∀ A ∈ F, ∀ z ∈ U, ∀ t ∈ A, sig z = sig t → z ∈ A)
    (k : α) (hk : k ∈ U) (w : Finset α → ℝ) (mono : Monotone w)
    (h : let S := F.image (fun A => A.image sig)
         let v := fun (B : Finset β) => w (U.filter (fun z => sig z ∈ B))
         (∑ B ∈ S.filter (sig k ∉ ·), v B) ≤ ∑ B ∈ S.filter (sig k ∈ ·), v (B.erase (sig k))) :
    (∑ A ∈ F.filter (k ∉ ·), w A) ≤ ∑ A ∈ F.filter (k ∈ ·), w (A.erase k) := by
  classical
  let p := fun (A : Finset α) => A.image sig
  let u := fun (B : Finset β) => U.filter (fun z => sig z ∈ B)
  have inv (A : Finset α) (hA : A ∈ F) : u (p A) = A := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzU, hzP⟩ := Finset.mem_filter.mp hz
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hzP
      exact sat A hA z hzU t ht heq.symm
    · intro hz
      exact Finset.mem_filter.mpr ⟨cover A hA hz, Finset.mem_image_of_mem sig hz⟩
  have inj : Set.InjOn p (↑F : Set (Finset α)) := by
    intro a ha b hb eq
    simpa only [inv a ha, inv b hb] using congrArg u eq
  have echo (A : Finset α) (hA : A ∈ F) : sig k ∈ p A ↔ k ∈ A := by
    constructor
    · intro h
      obtain ⟨t, ht, e⟩ := Finset.mem_image.mp h
      exact sat A hA k hk t ht e.symm
    · exact Finset.mem_image_of_mem sig
  have pop (A : Finset α) (hA : A ∈ F) : u ((p A).erase (sig k)) ⊆ A.erase k := by
    intro z hz
    obtain ⟨hzU, hzP⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzneq, hzp⟩ := Finset.mem_erase.mp hzP
    apply Finset.mem_erase.mpr
    refine ⟨fun e => hzneq (congrArg sig e), ?_⟩
    rw [← inv A hA]
    exact Finset.mem_filter.mpr ⟨hzU,hzp⟩
  change (∑ B ∈ (F.image p).filter (sig k ∉ ·), w (u B)) ≤
    ∑ B ∈ (F.image p).filter (sig k ∈ ·), w (u (B.erase (sig k))) at h
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_image inj, Finset.sum_image inj] at h
  rw [Finset.sum_filter, Finset.sum_filter]
  calc
    _ = ∑ A ∈ F, if sig k ∉ p A then w (u (p A)) else 0 := by
      exact Finset.sum_congr rfl fun A hA => by simp [echo A hA, inv A hA]
    _ ≤ _ := h
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro A hA
      simp only [echo A hA]
      split_ifs
      · exact mono (pop A hA)
      · rfl

end PhanFive

namespace PhanFive
open Finset

theorem small_join_weight {β : Type*} [DecidableEq β]
    (F : Finset (Finset β)) (T : Finset β) (hne : T.Nonempty) (hcard : T.card ≤ 2)
    (closed : ∀ A ∈ F, A ∪ T ∈ F) (w : Finset β → ℝ) (hw : ∀ A, 0 ≤ w A)
    (hm : Monotone w) :
    ∃ k ∈ T, (∑ A ∈ F.filter (k ∉ ·), w A) ≤ ∑ A ∈ F.filter (k ∈ ·), w (A.erase k) := by
  classical
  by_cases one : T.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp one
    refine ⟨k, by simp, ?_⟩
    let N := F.filter (k ∉ ·)
    let P := F.filter (k ∈ ·)
    have inj : Set.InjOn (insert k) (↑N : Set (Finset β)) := by
      intro A hA B hB eq
      simpa [Finset.erase_insert (Finset.mem_filter.mp hA).2, Finset.erase_insert (Finset.mem_filter.mp hB).2]
        using congrArg (fun s : Finset β => s.erase k) eq
    have sub : N.image (insert k) ⊆ P := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_filter.mpr ⟨by simpa using closed B (Finset.mem_filter.mp hB).1, by simp⟩
    change ∑ A ∈ N, w A ≤ ∑ A ∈ P, w (A.erase k)
    calc
      _ = ∑ A ∈ N.image (insert k), w (A.erase k) := by
        rw [Finset.sum_image inj]
        exact Finset.sum_congr rfl fun a ha => by rw [Finset.erase_insert (Finset.mem_filter.mp ha).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun A _ _ => hw (A.erase k)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (show T.card = 2 by have := Finset.card_pos.mpr hne; omega)
    have h := OMA.R_mo_514705_R1_H2_R1.pair_excess_nonneg F hab
      (fun A hA => by simpa [Finset.union_comm] using closed A hA) w hw hm
    by_cases ha : (∑ A ∈ F.filter (a ∉ ·), w A) ≤ ∑ A ∈ F.filter (a ∈ ·), w (A.erase a)
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, by linarith⟩

end PhanFive

namespace SixTable

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem marked_case : ∀ (a b c d e l₁ l₂ l₄ l₅ : Bool),
  let edge : Fin 6 → Fin 6 → Bool := ![![false, true, false, false, true, true], ![true, false, true, false, a, b], ![false, true, false, true, c, d], ![false, false, true, false, true, true], ![true, a, c, true, false, e], ![true, b, d, true, e, false]]
  let marked : Fin 6 → Bool := ![false,l₁,l₂,false,l₄,l₅]
  (∀ j, 3 ≤ (Finset.univ.filter (fun i => edge j i = true)).card + (if marked j then 1 else 0)) →
  ∃ u v, edge u v = true ∧
    ∀ x y, edge x u = true → edge y v = true → x ≠ v → y ≠ u →
      marked x = false → marked y = false →
      edge x v = true ∨ edge y u = true ∨ x = y ∨ edge x y = true := by decide +kernel

end SixTable

namespace PhanSix

open Finset

private theorem appears_as_pair {V : Type*} [DecidableEq V] {s : Finset V} {a : V}
    (ha : a ∈ s) (hs : s.card ≤ 2) : ∃ b, s = {a,b} := by
  by_cases h2 : s.card = 2
  · obtain ⟨b,c,_,rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨c,rfl⟩
    · exact ⟨b,Finset.pair_comm _ _⟩
  · obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 from by
      have := Finset.card_pos.mpr ⟨a,ha⟩; omega)
    simp only [Finset.mem_singleton] at ha
    subst a
    exact ⟨b,by simp⟩

private theorem relabel_four {x u v y : Fin 6}
    (hxu : x ≠ u) (hxv : x ≠ v) (hxy : x ≠ y)
    (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y) :
    ∃ e : Fin 6 ≃ Fin 6, e 0=x ∧ e 1=u ∧ e 2=v ∧ e 3=y := by
  classical
  let S : Finset (Fin 6) := {x,u,v,y}
  have sc : S.card ≤ 4 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_three))
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:=S) (t:=Finset.univ) (by simpa using (show S.card < 6 by omega))
  obtain ⟨q,_,hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:=insert p S) (t:=Finset.univ) (by simpa [hp] using (show S.card+1 < 6 by omega))
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hp hq
  let f : Fin 6 → Fin 6 := ![x,u,v,y,p,q]
  have inj : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f] <;> grind only
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj),rfl,rfl,rfl,rfl⟩

private theorem rowCard_relabel (R : Fin 6 → Fin 6 → Prop) [DecidableRel R] (e : Fin 6 ≃ Fin 6)
    (i : Fin 6) :
    (univ.filter (fun j => R (e i) (e j))).card = (univ.filter (R (e i))).card := by
  classical
  let src := univ.filter (fun j => R (e i) (e j))
  let dst := univ.filter (R (e i))
  have map : src.map e.toEmbedding = dst := by
    ext j
    constructor
    · intro hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
      simpa [src,dst] using ha
    · intro hj
      exact Finset.mem_map.mpr ⟨e.symm j, by simpa [src,dst] using hj, e.apply_symm_apply j⟩
  exact (Finset.card_map _).symm.trans (congrArg Finset.card map)

private theorem pathCase (R : Fin 6 → Fin 6 → Prop) [DecidableRel R]
    (symm : ∀ i j, R i j → R j i)
    (degree : ∀ i j, R i j → 3 ≤ (univ.filter (R i)).card)
    (h01 : R 0 1) (h12 : R 1 2) (h23 : R 2 3)
    (h02 : ¬ R 0 2) (h03 : ¬ R 0 3) (h13 : ¬ R 1 3)
    (h00 : ¬ R 0 0) (h33 : ¬ R 3 3) :
    ∃ u v, u ≠ v ∧ R u v ∧ ∀ x y, R x u → R y v → x ≠ v → y ≠ u → ¬ R x x → ¬ R y y →
    R x v ∨ R y u ∨ x=y ∨ R x y := by
  classical
  have cap (i a b : Fin 6) (h : ∀ j, R i j → j=a ∨ j=b) :
      (univ.filter (R i)).card ≤ 2 := by
    refine (Finset.card_le_card (t:={a,b}) ?_).trans Finset.card_le_two
    intro j hj
    simpa using h j (Finset.mem_filter.mp hj).2
  have reverse (i j : Fin 6) : R i j ↔ R j i := ⟨symm i j, symm j i⟩
  have d0 := degree 0 1 h01
  have d3 := degree 3 2 (symm _ _ h23)
  have h30 : ¬ R 3 0 := fun h => h03 (symm _ _ h)
  have h31 : ¬ R 3 1 := fun h => h13 (symm _ _ h)
  have h04 : R 0 4 := by
    by_contra hn
    have := cap 0 1 5 (by intro j; fin_cases j <;> simp <;> grind only)
    omega
  have h05 : R 0 5 := by
    by_contra hn
    have := cap 0 1 4 (by intro j; fin_cases j <;> simp <;> grind only)
    omega
  have h34 : R 3 4 := by
    by_contra hn
    have := cap 3 2 5 (by intro j; fin_cases j <;> simp <;> grind only)
    omega
  have h35 : R 3 5 := by
    by_contra hn
    have := cap 3 2 4 (by intro j; fin_cases j <;> simp <;> grind only)
    omega
  have allDeg (i : Fin 6) : 3 ≤ (univ.filter (R i)).card := by
    fin_cases i
    · exact d0
    · exact degree 1 2 h12
    · exact degree 2 3 h23
    · exact d3
    · exact degree 4 0 (symm _ _ h04)
    · exact degree 5 0 (symm _ _ h05)
  let M : Fin 6 → Fin 6 → Bool := ![![false, true, false, false, true, true], ![true, false, true, false, decide (R 1 4), decide (R 1 5)], ![false, true, false, true, decide (R 2 4), decide (R 2 5)], ![false, false, true, false, true, true], ![true, decide (R 1 4), decide (R 2 4), true, false, decide (R 4 5)], ![true, decide (R 1 5), decide (R 2 5), true, decide (R 4 5), false]]
  let L : Fin 6 → Bool := ![false,decide (R 1 1),decide (R 2 2),false,decide (R 4 4),decide (R 5 5)]
  have mm (i j : Fin 6) : M i j = true ↔ i ≠ j ∧ R i j := by
    fin_cases i <;> fin_cases j <;> simp [M,reverse 1 0,reverse 2 0,reverse 2 1,reverse 3 0,reverse 3 1,reverse 3 2,reverse 4 0,reverse 4 1,reverse 4 2,reverse 4 3,reverse 5 0,reverse 5 1,reverse 5 2,reverse 5 3,reverse 5 4,h01,h12,h23,h02,h03,h13,h04,h05,h34,h35]
  have ll (i : Fin 6) : L i = true ↔ R i i := by
    fin_cases i <;> simp [L,h00,h33]
  have d (j : Fin 6) : 3 ≤ (univ.filter (fun i => M j i = true)).card + (if L j then 1 else 0) := by
    apply (allDeg j).trans
    by_cases hj : R j j
    · rw [(ll j).mpr hj]
      simp only [ite_true]
      refine (Finset.card_le_card (t:=insert j (univ.filter (fun i => M j i = true))) ?_).trans
        (Finset.card_insert_le _ _)
      intro i hi
      by_cases h : j=i
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem_univ _, (mm j i).mpr ⟨h,(mem_filter.mp hi).2⟩⟩)
    · have no : L j = false := Bool.eq_false_iff.mpr (fun h => hj ((ll j).mp h))
      simp only [no,Bool.false_eq_true,if_false,Nat.add_zero]
      apply Finset.card_le_card
      intro i hi
      have ri := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,(mm j i).mpr ⟨fun eq => hj (eq ▸ ri),ri⟩⟩
  obtain ⟨u,v,huv,prop⟩ := SixTable.marked_case
    (decide (R 1 4)) (decide (R 1 5)) (decide (R 2 4)) (decide (R 2 5)) (decide (R 4 5))
    (decide (R 1 1)) (decide (R 2 2)) (decide (R 4 4)) (decide (R 5 5)) d
  obtain ⟨ne,edge⟩ := (mm u v).mp huv
  refine ⟨u,v,ne,edge,?_⟩
  intro x y hx hy hxv hyu hxx hyy
  have hxu : x ≠ u := fun p => hxx (p ▸ hx)
  have hyv : y ≠ v := fun p => hyy (p ▸ hy)
  have hxL : L x = false := Bool.eq_false_iff.mpr (fun p => hxx ((ll x).mp p))
  have hyL : L y = false := Bool.eq_false_iff.mpr (fun p => hyy ((ll y).mp p))
  obtain h|h|h|h := prop x y ((mm x u).mpr ⟨hxu,hx⟩) ((mm y v).mpr ⟨hyv,hy⟩) hxv hyu hxL hyL
  · exact Or.inl ((mm x v).mp h).2
  · exact Or.inr (Or.inl ((mm y u).mp h).2)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ((mm x y).mp h).2))

private theorem graphCase (R : Fin 6 → Fin 6 → Prop) [DecidableRel R]
    (symm : ∀ i j, R i j → R j i)
    (active : ∃ i j, R i j)
    (degree : ∀ i j, R i j → 3 ≤ (univ.filter (R i)).card) :
    ∃ u v, u ≠ v ∧ R u v ∧ ∀ x y, R x u → R y v → x ≠ v → y ≠ u → ¬ R x x → ¬ R y y →
    R x v ∨ R y u ∨ x=y ∨ R x y := by
  classical
  obtain ⟨u,z,huz⟩ := active
  obtain ⟨v,huv,hedge⟩ : ∃ v, u ≠ v ∧ R u v := by
    by_contra! hn
    have sub : univ.filter (R u) ⊆ {u} := by
      intro j hj
      simp only [mem_singleton]
      exact Classical.byContradiction (fun h => hn j (Ne.symm h) (mem_filter.mp hj).2)
    have bound := card_le_card sub
    simp only [card_singleton] at bound
    have deg := degree _ _ huz
    omega
  by_contra no
  have fail : ¬ ∀ x y, R x u → R y v → x ≠ v → y ≠ u → ¬ R x x → ¬ R y y →
      R x v ∨ R y u ∨ x=y ∨ R x y := fun h => no ⟨u,v,huv,hedge,h⟩
  push_neg at fail
  obtain ⟨x,y,hxu,hyv,hxv,hyu,hxx,hyy,rxv,ryu,hxy,rxy⟩ := fail
  have xu : x ≠ u := fun e => hxx (e ▸ hxu)
  have vy : v ≠ y := fun e => hyy (e ▸ hyv)
  obtain ⟨e,e0,e1,e2,e3⟩ := relabel_four xu hxv hxy huv hyu.symm vy
  let T (i j : Fin 6) := R (e i) (e j)
  have Tdeg (i j : Fin 6) (h : T i j) : 3 ≤ (univ.filter (T i)).card := by
    rw [show (univ.filter (T i)).card = (univ.filter (R (e i))).card from rowCard_relabel R e i]
    exact degree _ _ h
  obtain ⟨i,j,ne,edge,prot⟩ := pathCase T (fun _ _ h => symm _ _ h) Tdeg
    (by simpa only [T,e0,e1] using hxu)
    (by simpa only [T,e1,e2] using hedge)
    (by simpa only [T,e2,e3] using symm _ _ hyv)
    (by simpa only [T,e0,e2] using rxv)
    (by simpa only [T,e0,e3] using rxy)
    (by simpa only [T,e1,e3] using (show ¬R u y from fun h => ryu (symm _ _ h)))
    (by simpa only [T,e0] using hxx)
    (by simpa only [T,e3] using hyy)
  apply no
  refine ⟨e i,e j,fun h => ne (e.injective h),edge,?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  intro ha hb hay hbu haa hbb
  obtain t|t|t|t := prot a b ha hb (fun h => hay (congrArg e h)) (fun h => hbu (congrArg e h)) haa hbb
  · exact Or.inl t
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl (congrArg e t)))
  · exact Or.inr (Or.inr (Or.inr t))

theorem protected_edge (E : Finset (Finset (Fin 6))) (e2 : ∀ s ∈ E, s.card ≤ 2)
    (active : ∃ i, (E.filter (i ∈ ·)).Nonempty)
    (many : ∀ i, (E.filter (i ∈ ·)).Nonempty → 3 ≤ (E.filter (i ∈ ·)).card) :
    ∃ u v : Fin 6, u ≠ v ∧ {u,v} ∈ E ∧
      ∀ x y : Fin 6, {x,u} ∈ E → {y,v} ∈ E → x ≠ v → y ≠ u → {x} ∉ E → {y} ∉ E →
        {x,v} ∈ E ∨ {y,u} ∈ E ∨ x=y ∨ {x,y} ∈ E := by
  classical
  let R (i j : Fin 6) := ({i,j} : Finset (Fin 6)) ∈ E
  have card (i : Fin 6) : (E.filter (i ∈ ·)).card ≤ (univ.filter (R i)).card := by
    refine (Finset.card_le_card (t:=(univ.filter (R i)).image (fun j => ({i,j} : Finset (Fin 6)))) ?_).trans
      Finset.card_image_le
    intro s hs
    obtain ⟨hs,hmem⟩ := mem_filter.mp hs
    obtain ⟨j,rfl⟩ := appears_as_pair hmem (e2 _ hs)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
  have symm (i j : Fin 6) (h : R i j) : R j i := by simpa only [R, Finset.pair_comm j i] using h
  obtain ⟨i,s,hs⟩ := active
  obtain ⟨hs,hmem⟩ := Finset.mem_filter.mp hs
  obtain ⟨j,rfl⟩ := appears_as_pair hmem (e2 _ hs)
  obtain ⟨u,v,ne,edge,prot⟩ := graphCase R symm ⟨i,j,hs⟩ (by
    intro u v huv
    exact (many u ⟨{u,v},mem_filter.mpr ⟨huv, by simp⟩⟩).trans (card u))
  refine ⟨u,v,ne,edge,?_⟩
  intro a b ha hb hav hbu haa hbb
  exact prot a b ha hb hav hbu (by simpa [R] using haa) (by simpa [R] using hbb)

end PhanSix

namespace PhanSix

open Finset

/-- For a coordinate on an edge uv, rows omitting the coordinate can be matched
by adjoining one of the two endpoint generators. If both choices destroy
recoverability, the two extra swallowed generators form the unmarked ends of
an induced four-vertex path centered at uv. -/
theorem protected_coordinate {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    (F : Finset (Finset α)) (G : ι → Finset α) (sig : α → Finset ι)
    (hsig : ∀ i z, i ∈ sig z ↔ z ∈ G i) (degree : ∀ z, (sig z).card ≤ 2)
    (gens : ∀ i, G i ∈ F) (generate : ∀ A ∈ F, ∃ I : Finset ι, A = I.biUnion G)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (u v : ι) (uv : u ≠ v) (p : α)
    (psig : sig p = {u,v})
    (guard : ∀ x y, (∃ t, sig t = {x,u}) → (∃ t, sig t = {y,v}) → x ≠ v → y ≠ u →
      (¬∃ t, sig t = {x}) → (¬∃ t, sig t = {y}) →
      (∃ t, sig t = {x,v}) ∨ (∃ t, sig t = {y,u}) ∨ x = y ∨ (∃ t, sig t = {x,y}))
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (hm : Monotone w) :
    (∑ A ∈ F.filter (p ∉ ·), w A) ≤ ∑ A ∈ F.filter (p ∈ ·), w (A.erase p) := by
  classical
  let recover (B : Finset α) := (Finset.univ.filter (fun i => p ∉ G i ∧ G i ⊆ B)).biUnion G
  apply PhanGrid.coordinate_of_recover F p recover _ w hw hm
  intro A af pa
  obtain ⟨I, eqI⟩ := generate A af
  have subI (a : ι) (ha : a ∈ I) : G a ⊆ A := by
    rw [eqI]
    exact fun z hz => Finset.mem_biUnion.mpr ⟨a,ha,hz⟩
  have pin (a : ι) (ha : a = u ∨ a = v) : p ∈ G a := by
    apply (hsig a p).mp
    simpa [psig] using ha
  have pu := pin u (Or.inl rfl)
  have pv := pin v (Or.inr rfl)
  have pair (z : α) (a b : ι) (ne : a ≠ b) (ha : z ∈ G a) (hb : z ∈ G b) : sig z = {a,b} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, (hsig a z).mpr ha, (hsig b z).mpr hb]
    · simpa [ne] using degree z
  have base (i : ι) : A ⊆ recover (A ∪ G i) := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp (eqI ▸ hz)
    have ex : a ∈ Finset.univ.filter (fun j => p ∉ G j ∧ G j ⊆ A ∪ G i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => pa (subI a ha h),
        (subI a ha).trans Finset.subset_union_left⟩
    exact Finset.mem_biUnion.mpr ⟨a,ex,hza⟩
  have avoid (z : α) (only : ∀ i ∈ sig z, i ∉ I) : z ∉ A := by
    intro h
    obtain ⟨a,ai,za⟩ := Finset.mem_biUnion.mp (eqI ▸ h)
    exact only a ((hsig a z).mpr za) ai
  have fail_side (i : ι) (pi : p ∈ G i) (neq : recover (A ∪ G i) ≠ A) :
      ∃ a, a ≠ u ∧ a ≠ v ∧ a ∉ I ∧ (∃ z, sig z = {a,i}) ∧ ¬ (∃ z, sig z = {a}) ∧
        ∀ b, b ∉ I → b ≠ i → a ≠ i → ¬∃ z, sig z = {a,b} := by
    have bad : ¬ recover (A ∪ G i) ⊆ A := fun h => neq (Finset.Subset.antisymm h (base i))
    obtain ⟨z,zrec,za⟩ := Finset.not_subset.mp bad
    obtain ⟨a,hr,hza⟩ := Finset.mem_biUnion.mp zrec
    obtain ⟨_,pna,sub⟩ := Finset.mem_filter.mp hr
    have ai : a ∉ I := fun h => za (subI a h hza)
    have au : a ≠ u := fun e => pna (e ▸ pu)
    have av : a ≠ v := fun e => pna (e ▸ pv)
    have ane : a ≠ i := fun e => pna (e ▸ pi)
    have zi := (Finset.mem_union.mp (sub hza)).resolve_left za
    refine ⟨a,au,av,ai,⟨z,pair z a i ane hza zi⟩,?_,?_⟩
    · rintro ⟨t,st⟩
      have nt : t ∉ A := avoid t (by simpa [st] using ai)
      have ta : t ∈ G a := (hsig a t).mp (by simp [st])
      have ti := (hsig i t).mpr ((Finset.mem_union.mp (sub ta)).resolve_left nt)
      simpa [st, Ne.symm ane] using ti
    · intro b bi bne ane' h
      obtain ⟨t,st⟩ := h
      have nt : t ∉ A := by
        apply avoid
        intro j hj
        simp only [st,Finset.mem_insert,Finset.mem_singleton] at hj
        exact hj.elim (fun e => e ▸ ai) (fun e => e ▸ bi)
      have ta : t ∈ G a := (hsig a t).mp (by simp [st])
      have ti := (hsig i t).mpr ((Finset.mem_union.mp (sub ta)).resolve_left nt)
      simpa [st, Ne.symm ane', Ne.symm bne] using ti
  by_cases hu : recover (A ∪ G u) = A
  · exact ⟨A ∪ G u,closed A af _ (gens u),Finset.mem_union_right _ pu,Finset.subset_union_left,hu⟩
  by_cases hv : recover (A ∪ G v) = A
  · exact ⟨A ∪ G v,closed A af _ (gens v),Finset.mem_union_right _ pv,Finset.subset_union_left,hv⟩
  obtain ⟨a,au,av,ai,edgeA,loopA,exA⟩ := fail_side u pu hu
  obtain ⟨b,bu,bv,bi,edgeB,loopB,exB⟩ := fail_side v pv hv
  have un : u ∉ I := fun h => pa (subI u h pu)
  have vn : v ∉ I := fun h => pa (subI v h pv)
  rcases guard a b edgeA edgeB av bu loopA loopB with aV | bU | rfl | ab
  · exact (exA v vn (Ne.symm uv) au aV).elim
  · exact (exB u un uv bv bU).elim
  · exact (exA v vn (Ne.symm uv) au edgeB).elim
  · exact (exA b bi bu au ab).elim

end PhanSix

namespace PhanSix
open Finset

/-- Phan's inequality when every point belongs to at most two of six generators,
for every nonnegative weight on rows that is monotone under inclusion.
The generators can repeat. -/
theorem six_low {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (G : Fin 6 → Finset α) (gens : ∀ i, G i ∈ F)
    (generate : ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (U : Finset α) (top : U ∈ F) (cover : ∀ A ∈ F, A ⊆ U) (nonempty : U.Nonempty)
    (degree : ∀ z, (Finset.univ.filter (fun i => z ∈ G i)).card ≤ 2)
    (w : Finset α → ℝ) (wpos : ∀ A, 0 ≤ w A) (mono : Monotone w) :
    ∃ k : α, (∑ A ∈ F.filter (k ∉ ·), w A) ≤ ∑ A ∈ F.filter (k ∈ ·), w (A.erase k) := by
  classical
  let sig := fun (z : α) => Finset.univ.filter (fun i => z ∈ G i)
  have mem (i : Fin 6) (z : α) : i ∈ sig z ↔ z ∈ G i := by simp [sig]
  let E := U.image sig
  let S := F.image (fun A => A.image sig)
  have e2 (e : Finset (Fin 6)) (he : e ∈ E) : e.card ≤ 2 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    exact degree z
  have gen_image (i : Fin 6) : (G i).image sig = E.filter (i ∈ ·) := by
    ext e
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (cover _ (gens i) hz), (mem i z).mpr hz⟩
    · intro h
      obtain ⟨he,hie⟩ := Finset.mem_filter.mp h
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image_of_mem _ ((mem i z).mp hie)
  have sat (A : Finset α) (hA : A ∈ F) (z : α) (_ : z ∈ U) (t : α) (ht : t ∈ A)
      (same : sig z = sig t) : z ∈ A := by
    obtain ⟨I,rfl⟩ := generate A hA
    obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨i,hi,(mem i z).mp (same ▸ (mem i t).mpr hit)⟩
  have active : ∃ i, (E.filter (i ∈ ·)).Nonempty := by
    obtain ⟨z,hz⟩ := nonempty
    obtain ⟨I,eI⟩ := generate U top
    rw [eI] at hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    exact ⟨i, gen_image i ▸ ⟨sig z, Finset.mem_image_of_mem sig h⟩⟩
  have iffE (e : Finset (Fin 6)) (ne : e.Nonempty) : e ∈ E ↔ ∃ t, sig t = e := by
    constructor
    · intro h
      obtain ⟨t,_,he⟩ := Finset.mem_image.mp h
      exact ⟨t,he⟩
    · rintro ⟨t,rfl⟩
      obtain ⟨i,hi⟩ := ne
      exact Finset.mem_image_of_mem sig (cover _ (gens i) ((mem i t).mp hi))
  by_cases many : ∀ i, (E.filter (i ∈ ·)).Nonempty → 3 ≤ (E.filter (i ∈ ·)).card
  · obtain ⟨u,v,uv,edge,guard⟩ := protected_edge E e2 active many
    obtain ⟨p,ps⟩ := (iffE {u,v} (by simp)).mp edge
    refine ⟨p,protected_coordinate F G sig mem degree gens generate closed u v uv p ps ?_ w wpos mono⟩
    intro a b au bv av bu loopA loopB
    specialize guard a b ((iffE _ (by simp)).mpr au) ((iffE _ (by simp)).mpr bv) av bu
      (fun h => loopA ((iffE _ (by simp)).mp h)) (fun h => loopB ((iffE _ (by simp)).mp h))
    simpa only [iffE _ (Finset.insert_nonempty _ _)] using guard
  · push Not at many
    obtain ⟨i, hi, size⟩ := many
    let w' := fun (B : Finset (Finset (Fin 6))) => w (U.filter (fun z => sig z ∈ B))
    have mono' : Monotone w' := fun A B h => mono (fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h (Finset.mem_filter.mp hz).2⟩)
    have nonneg' (B) : 0 ≤ w' B := wpos _
    have add (A : Finset (Finset (Fin 6))) (ha : A ∈ S) : A ∪ (E.filter (i ∈ ·)) ∈ S := by
      obtain ⟨a,haf,rfl⟩ := Finset.mem_image.mp ha
      rw [← gen_image, ← Finset.image_union]
      exact Finset.mem_image_of_mem _ (closed a haf _ (gens i))
    obtain ⟨b, hb, good⟩ := PhanFive.small_join_weight S _ hi (by omega) add w' nonneg' mono'
    obtain ⟨z,hz,sz⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
    exact ⟨z,PhanFive.lift_coordinate F U cover sig sat z hz w mono (sz ▸ good)⟩

end PhanSix

namespace PhanGrid
open Finset

/-- Every nonloop can be removed from a flat and recovered by closure.
In the family of flat complements, each nonloop separately satisfies every
nonnegative increasing weighted inequality. -/
theorem flat_complements {α : Type*} [Fintype α] [DecidableEq α] (M : Matroid α)
    (F : Finset (Finset α)) (family : ∀ A, A ∈ F ↔ M.IsFlat ((A : Set α)ᶜ))
    (p : α) (hp : M.IsNonloop p) (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (hm : Monotone w) :
    (∑ A ∈ F.filter (p ∉ ·), w A) ≤ ∑ B ∈ F.filter (p ∈ ·), w (B.erase p) := by
  classical
  let restore (B : Finset α) := (M.closure (insert p (B : Set α)ᶜ))ᶜ.toFinset
  apply coordinate_of_recover F p restore _ w hw hm
  intro A hA pa
  let C : Set α := (A : Set α)ᶜ
  have flat : M.IsFlat C := (family A).mp hA
  have hpc : p ∈ C := pa
  obtain ⟨I,hI,pi⟩ := hp.indep.subset_isBasis_of_subset (Set.singleton_subset_iff.mpr hpc) flat.subset_ground
  have pi' : p ∈ I := pi (Set.mem_singleton _)
  let D := M.closure (I \ {p})
  have rebuild : M.closure (insert p D) = C := by
    rw [show M.closure (insert p D) = M.closure (insert p (I \ {p})) from
      M.closure_insert_closure_eq_closure_insert _ _, show insert p (I \ {p}) = I by simp [pi'],
      hI.closure_eq_closure, flat.closure]
  have np : p ∉ D := by
    apply ((hI.indep.sdiff {p}).notMem_closure_iff hp.mem_ground).mpr
    simp [pi', hI.indep]
  have dc : D ⊆ C := by
    rw [← flat.closure]
    exact M.closure_subset_closure (Set.sdiff_subset.trans hI.subset)
  let B := Dᶜ.toFinset
  have cb : (B : Set α)ᶜ = D := by simp [B]
  refine ⟨B,(family B).mpr (cb ▸ M.isFlat_closure _),by simpa [B] using np,?_,?_⟩
  · intro z za
    exact Set.mem_toFinset.mpr (fun d => dc d za)
  · change (M.closure (insert p (B : Set α)ᶜ))ᶜ.toFinset = A
    rw [cb,rebuild]
    simp [C]

end PhanGrid

namespace OMA.R_mo_514705_R1_H2_R1_H2_R2


def H1 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (G : Fin 6 → Finset (Fin n)) (x : Fin n → ℝ),
    0 < m → (∃ U ∈ F, m + 4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i, G i ∈ F) → (∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G) →
    (∃ k, (Finset.univ.filter (fun i => k ∈ G i)).card = 3 ∧
      ∀ j, (Finset.univ.filter (fun i => j ∈ G i)).card ≤ 3) →
    (∀ k : Fin n, ∃ S ⊆ F.filter (k ∉ ·),
      (F.filter (fun B => k ∈ B ∧ ∃ A ∈ S, A ⊆ B)).card < S.card) → (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m → (∃ U ∈ F, m + 4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ G : Fin 6 → Finset (Fin n), (∀ i, G i ∈ F) →
      ∃ A ∈ F, ∀ I : Finset (Fin 6), A ≠ I.biUnion G) →
    (∀ k : Fin n, ∃ S ⊆ F.filter (k ∉ ·),
      (F.filter (fun B => k ∈ B ∧ ∃ A ∈ S, A ⊆ B)).card < S.card) → (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1.H2 := by
  intro six large n m F x hm ht closed small hx
  let w := fun (A : Finset (Fin n)) => ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i
  have hw (A) : 0 ≤ w A := Finset.sum_nonneg fun B _ => Finset.prod_nonneg fun i _ => hx i
  have mono : Monotone w := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono h) fun B _ _ => Finset.prod_nonneg fun i _ => hx i
  by_cases blocked : (∀ k : Fin n, ∃ S ⊆ F.filter (k ∉ ·),
      (F.filter (fun B => k ∈ B ∧ ∃ A ∈ S, A ⊆ B)).card < S.card)
  · by_cases generated : ∃ G : Fin 6 → Finset (Fin n),
      (∀ i, G i ∈ F) ∧ ∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G
    · obtain ⟨G,gens,gen⟩ := generated
      have htop := ht
      obtain ⟨U,hU,hc,cover,_⟩ := ht
      have active : U.Nonempty := Finset.card_pos.mp (by omega)
      let count (z : Fin n) := (Finset.univ.filter (fun i => z ∈ G i)).card
      obtain ⟨k,hk,maxk⟩ := U.exists_max_image count active
      have greatest (z : Fin n) : count z ≤ count k := by
        by_cases hz : z ∈ U
        · exact maxk z hz
        · have h : Finset.univ.filter (fun i => z ∈ G i) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i hi
            exact hz (cover _ (gens i) (Finset.mem_filter.mp hi).2)
          simp [count,h]
      have coeff (B : Finset (Fin n)) : 0 ≤ ∏ i ∈ B, x i :=
        Finset.prod_nonneg fun i _ => hx i
      by_cases high : 4 ≤ count k
      · have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => k ∈ G i)
        change count k + _ = _ at total
        simp only [Finset.card_univ,Fintype.card_fin] at total
        exact ⟨k,PhanFive.high_incidence G k gens gen closed hU cover hk greatest (by omega) m hm _ coeff⟩
      by_cases two : count k ≤ 2
      · exact PhanSix.six_low F G gens gen closed U hU cover active (fun z => (greatest z).trans two)
          w hw mono
      · have eq : count k = 3 := by omega
        exact six n m F G x hm htop closed small gens gen
          ⟨k,eq,fun z => (greatest z).trans eq.le⟩ blocked hx
    · push Not at generated
      exact large n m F x hm ht closed small generated blocked hx
  · push Not at blocked
    obtain ⟨k,hk⟩ := blocked
    exact ⟨k,PhanGrid.coordinate_of_hall F k hk w hw mono⟩

end OMA.R_mo_514705_R1_H2_R1_H2_R2
