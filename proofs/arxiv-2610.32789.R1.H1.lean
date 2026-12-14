import OMAReductions.R_arxiv_2610_32789_R1

-- Credit: @Casper015

/-!
Upper bound in Proposition 1.2 of arXiv:2610.32789.
Translate the binary constant-weight layer inside the q-ary cube and count incidences.
Three edges with the same core and disjoint petals would form a triangle in a translate.
The balanced sunflower bound follows the link-cover and seed argument of Bradač, Bucić
and Sudakov, *Turán numbers of sunflowers* (arXiv:2110.11319). The constant-weight
averaging argument is due to Balogh, Chen and Li (arXiv:2604.05607).
-/

namespace OMA.HammingUpper

open OMA.S_arxiv_2610_32789 Finset Asymptotics Filter

/-- Count incidences between a set and all translates of an indexed pattern. -/
private lemma translate_count {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq G]
    (v : I → G) (A : Finset G) (B : ℕ)
    (bound : ∀ x : G, (univ.filter fun i => x + v i ∈ A).card ≤ B) :
    Fintype.card I * A.card ≤ Fintype.card G * B := by
  classical
  have oneColumn (i : I) : (∑ x : G, if x + v i ∈ A then 1 else 0) = A.card := by
    calc
      _ = ∑ x : G, if x ∈ A then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight (v i)) (fun x => if x ∈ A then (1 : ℕ) else 0)
      _ = _ := by simp
  calc
    _ = ∑ i : I, ∑ x : G, if x + v i ∈ A then 1 else 0 := by simp [oneColumn]
    _ = ∑ x : G, (univ.filter fun i => x + v i ∈ A).card := by
      rw [Finset.sum_comm]
      simp only [Finset.card_filter]
    _ ≤ ∑ _x : G, B := Finset.sum_le_sum fun x _ => bound x
    _ = _ := by simp

private lemma no_triangle {q n r : ℕ} (A : Finset (Fin n → Fin q))
    (hA : ((hammingGraph q n r).induce (A : Set _)).CliqueFree 3) (hr : 0 < r)
    {x y z : Fin n → Fin q} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : hammingDist x y = r) (hxz : hammingDist x z = r)
    (hyz : hammingDist y z = r) : False := by
  classical
  have adj {a b : Fin n → Fin q} (h : hammingDist a b = r) :
      (hammingGraph q n r).Adj a b := by
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp at h
    omega
  let a : (A : Set _) := ⟨x,hx⟩
  let b : (A : Set _) := ⟨y,hy⟩
  let c : (A : Set _) := ⟨z,hz⟩
  exact hA {a,b,c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨adj hxy, adj hxz, adj hyz⟩)

/-- The word with a one on each coordinate in the support. -/
private def mask {q n : ℕ} [NeZero q] (S : Finset (Fin n)) : Fin n → Fin q :=
  fun i => if i ∈ S then 1 else 0

private lemma mask_dist {q n : ℕ} [NeZero q] (hq : 2 ≤ q) (x : Fin n → Fin q)
    (S U : Finset (Fin n)) :
    hammingDist (x + mask S) (x + mask U) = (S \ U).card + (U \ S).card := by
  classical
  have h01 : (0 : Fin q) ≠ 1 := by
    intro eq
    have h := congrArg Fin.val eq
    simp [Nat.mod_eq_of_lt (by omega : 1 < q)] at h
  have e : (univ.filter fun i => x i + mask (q := q) S i ≠ x i + mask (q := q) U i) =
      (S \ U) ∪ (U \ S) := by
    ext i
    by_cases hs : i ∈ S <;> by_cases hu : i ∈ U <;>
      simp [mask, hs, hu, h01, Ne.symm h01]
  change (univ.filter fun i => x i + mask S i ≠ x i + mask U i).card = _
  rw [e, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1

open scoped Classical

/-- Frankl–Katona's intersection lemma in incidence-matrix form. -/
private lemma intersect_witness {α β : Type*} (U : Finset α) (I : Finset β)
    (F : β → Finset α) (hsize : U.card < I.card) :
    ∃ J ⊆ I, J.Nonempty ∧ (U.filter fun x => ∀ i ∈ J, x ∈ F i).card + 1 = J.card := by
  classical
  induction m : U.card using Nat.strong_induction_on generalizing U I F with
  | h m ih =>
    by_cases emptyRow : ∃ i ∈ I, (U ∩ F i) = ∅
    · obtain ⟨i,hi,he⟩ := emptyRow
      refine ⟨{i}, by simpa, singleton_nonempty _, ?_⟩
      have : (U.filter fun x => ∀ j ∈ ({i} : Finset β), x ∈ F j) = U ∩ F i := by ext; simp
      rw [this, he]; simp
    let deg (x : α) := (I.filter fun i => x ∈ F i).card
    let row (i : β) := U ∩ F i
    have pos (i) (hi : i ∈ I) : 0 < (row i).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun h => emptyRow ⟨i,hi,h⟩))
    have large : ∃ i ∈ I, ∃ x ∈ row i, (row i).card < deg x := by
      by_contra! small
      have lower (i) (hi : i ∈ I) :
          (1 : ℚ) ≤ ∑ x ∈ row i, 1 / (deg x : ℚ) := by
        calc
          _ = ∑ _x ∈ row i, 1 / ((row i).card : ℚ) := by
            simp [nsmul_eq_mul, (Nat.ne_of_gt (pos i hi))]
          _ ≤ _ := by
            refine sum_le_sum fun x hx => ?_
            have hd : 0 < deg x := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,(mem_inter.mp hx).2⟩⟩
            exact one_div_le_one_div_of_le (by exact_mod_cast hd) (by exact_mod_cast small i hi x hx)
      have upper (x) : (∑ i ∈ I.filter (fun i => x ∈ F i), 1 / (deg x : ℚ)) ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (deg x : ℚ) * (1 / (deg x : ℚ)) ≤ 1
        by_cases hd : deg x = 0 <;> simp [hd]
      have total : (I.card : ℚ) ≤ U.card := calc
        _ = ∑ _i ∈ I, (1 : ℚ) := by simp
        _ ≤ ∑ i ∈ I, ∑ x ∈ row i, 1 / (deg x : ℚ) := sum_le_sum lower
        _ = ∑ x ∈ U, ∑ i ∈ I.filter (fun i => x ∈ F i), 1 / (deg x : ℚ) := by
          simp_rw [row, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
          rw [Finset.sum_comm]
        _ ≤ ∑ _x ∈ U, (1 : ℚ) := sum_le_sum fun x _ => upper x
        _ = _ := by simp
      exact (not_le_of_gt hsize) (by exact_mod_cast total)
    obtain ⟨i,hi,x,hx,hgt⟩ := large
    let U' := (row i).erase x
    let I' := (I.filter fun j => x ∈ F j).erase i
    have hx' := Finset.mem_inter.mp hx
    have hci : I'.card = deg x - 1 :=
      card_erase_of_mem (mem_filter.mpr ⟨hi,hx'.2⟩)
    have hcu : U'.card = (row i).card - 1 := card_erase_of_mem hx
    have hrow : (row i).card ≤ U.card := card_le_card inter_subset_left
    have hp := pos i hi
    obtain ⟨J,hJ,hne,he⟩ := ih U'.card (by omega) U' I' F (by omega) rfl
    have hji : i ∉ J := fun h => (mem_erase.mp (hJ h)).1 rfl
    refine ⟨insert i J, insert_subset hi (fun j hj => (mem_filter.mp (mem_erase.mp (hJ hj)).2).1),
      insert_nonempty _ _, ?_⟩
    have eq : (U.filter fun a => ∀ j ∈ insert i J, a ∈ F j) =
        insert x (U'.filter fun a => ∀ j ∈ J, a ∈ F j) := by
      ext a
      by_cases eqx : a = x
      · subst a
        simp [hx'.1,hx'.2]
        exact fun j hj => (mem_filter.mp (mem_erase.mp (hJ hj)).2).2
      · simp [U',row,eqx,and_assoc]
    rw [eq, card_insert_of_notMem (by simp [U']), card_insert_of_notMem hji]
    omega


private def ClosedIn {α : Type*} [DecidableEq α] (E : Finset α) (t : ℕ)
    (hit : Finset α → Finset α) (C : Finset α) : Prop :=
  ∀ S ⊆ C, S.card = t → hit S ∩ E ⊆ C

/-- Some t entries of a (2t+1)-edge determine the entire edge under its link covers. -/
private lemma exists_seed {α : Type*} [DecidableEq α] (E : Finset α) (t : ℕ)
    (hit : Finset α → Finset α) (size : E.card = 2*t+1)
    (extend : ∀ S ⊆ E, S.card = t → ∃ x ∈ hit S ∩ E, x ∉ S) :
    ∃ S ⊆ E, S.card = t ∧ ∀ C ⊆ E, ClosedIn E t hit C → S ⊆ C → E ⊆ C := by
  classical
  let Gen (S : Finset α) := ∀ C ⊆ E, ClosedIn E t hit C → S ⊆ C → E ⊆ C
  let seeds := E.powerset.filter Gen
  have hE : E ∈ seeds := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, fun _ _ _ h => h⟩
  obtain ⟨S,hs,minimal⟩ := exists_min_image seeds Finset.card ⟨_,hE⟩
  obtain ⟨hsE,gen⟩ := mem_filter.mp hs
  have se := mem_powerset.mp hsE
  suffices S.card ≤ t by
    obtain ⟨U,su,ue,hu⟩ := exists_subsuperset_card_eq se this (by omega : t ≤ E.card)
    exact ⟨U,ue,hu,fun C ce cc uc => gen C ce cc (su.trans uc)⟩
  by_contra! big
  obtain ⟨I,isub,ic⟩ := exists_subset_card_eq (by omega : t+1 ≤ S.card)
  have ie := isub.trans se
  have omission (i) (hi : i ∈ I) :
      ∃ C : Finset α, C ⊆ E ∧ ClosedIn E t hit C ∧ S.erase i ⊆ C ∧ i ∉ C := by
    have his := isub hi
    have ng : ¬ Gen (S.erase i) := by
      intro hg
      have := minimal (S.erase i) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans se),hg⟩)
      exact (card_erase_lt_of_mem his).not_ge this
    simp only [Gen, not_forall, exists_prop] at ng
    obtain ⟨C,ce,cc,sub,hproper⟩ := ng
    refine ⟨C,ce,cc,sub,fun hiC => hproper (gen C ce cc ?_)⟩
    intro x hx
    by_cases e : x = i
    · simpa [e] using hiC
    · exact sub (mem_erase.mpr ⟨e,hx⟩)
  choose! F hfe hfclosed hsub hmiss using omission
  obtain ⟨J,ji,jne,hj⟩ := intersect_witness (E \ I) I F (by
    rw [card_sdiff_of_subset ie, size, ic]; omega)
  let C := E.filter fun x => ∀ i ∈ J, x ∈ F i
  have ci : C ∩ I = I \ J := by
    ext x
    constructor
    · intro hx
      obtain ⟨hC,hi⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hi,fun hj => hmiss x hi ((mem_filter.mp hC).2 x hj)⟩
    · intro hx
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hx
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨ie hi,fun j hj' => hsub j (ji hj') ?_⟩,hi⟩
      exact mem_erase.mpr ⟨fun h => hj (h ▸ hj'),isub hi⟩
  have diffcard : (C \ I).card + 1 = J.card := by
    refine Eq.trans ?_ hj
    apply congrArg (fun U : Finset α => U.card + 1)
    ext y
    simp [C,and_assoc,and_comm,and_left_comm]
  have cc : C.card = t := by
    have a := card_inter_add_card_sdiff C I
    rw [ci,card_sdiff_of_subset ji,ic,← diffcard] at a
    have lim := card_le_card ji
    rw [ic,← diffcard] at lim
    have arith (u v w : ℕ) (h : v+1 ≤ u+1) (e : u+1-(v+1)+v = w) : w=u := by omega
    exact arith _ _ _ lim a
  have ce : C ⊆ E := filter_subset _ _
  obtain ⟨x,hx,hn⟩ := extend C ce cc
  apply hn
  exact mem_filter.mpr ⟨(mem_inter.mp hx).2, fun i hi =>
    hfclosed i (ji hi) C (fun a ha => (mem_filter.mp ha).2 i hi) cc hx⟩


private def hull {α : Type*} [DecidableEq α] (hit : Finset α → Finset α)
    (S : Finset α) : ℕ → Finset α
  | 0 => S
  | j+1 => let H := hull hit S j
           H ∪ H.powerset.biUnion hit

private def capacity (b t : ℕ) : ℕ → ℕ
  | 0 => t
  | j+1 => let c := capacity b t j
           c + 2^c*b

private lemma hull_card {α : Type*} [DecidableEq α] {hit : Finset α → Finset α}
    {b : ℕ} (cap : ∀ U, (hit U).card ≤ b) (S : Finset α) (j : ℕ) :
    (hull hit S j).card ≤ capacity b S.card j := by
  classical
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let H := hull hit S j
    have hu : (H.powerset.biUnion hit).card ≤ 2^H.card*b := calc
      _ ≤ ∑ U ∈ H.powerset, (hit U).card := card_biUnion_le
      _ ≤ ∑ _U ∈ H.powerset, b := sum_le_sum fun U _ => cap U
      _ = _ := by simp
    exact (card_union_le _ _).trans (Nat.add_le_add ih
      (hu.trans (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0 < 2) ih))))

private lemma inside_hull {α : Type*} [DecidableEq α] {E S : Finset α} {t : ℕ}
    {hit : Finset α → Finset α} (se : S ⊆ E)
    (gen : ∀ C ⊆ E, ClosedIn E t hit C → S ⊆ C → E ⊆ C) :
    E ⊆ hull hit S (E.card+1) := by
  classical
  let H := hull hit S
  have next (j) : H j ⊆ H (j+1) := subset_union_left
  have seed (j) : S ⊆ H j := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih => exact ih.trans (next j)
  have growth (j) : E ⊆ H j ∨ j ≤ (E ∩ H j).card := by
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      by_cases full : E ⊆ H j
      · exact Or.inl (full.trans (next j))
      let C := E ∩ H j
      have nc : ¬ ClosedIn E t hit C := by
        intro closed
        exact full ((gen C inter_subset_left closed (subset_inter se (seed j))).trans inter_subset_right)
      simp only [ClosedIn, not_forall, exists_prop] at nc
      obtain ⟨U,uc,_,non⟩ := nc
      obtain ⟨x,hx,hxc⟩ := Finset.not_subset.mp non
      have inc : C ⊆ E ∩ H (j+1) := inter_subset_inter_left (next j)
      have hx' : x ∈ E ∩ H (j+1) := mem_inter.mpr ⟨(mem_inter.mp hx).2,
        mem_union_right _ (mem_biUnion.mpr ⟨U, mem_powerset.mpr (uc.trans inter_subset_right),
          (mem_inter.mp hx).1⟩)⟩
      have stric := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨inc,fun e => hxc (e ▸ hx')⟩)
      exact Or.inr ((ih.resolve_left full).trans_lt stric)
  rcases growth (E.card+1) with done_ | impossible
  · exact done_
  · have := card_le_card (inter_subset_left : E ∩ H (E.card+1) ⊆ E)
    omega

private def layerConstant (t : ℕ) : ℕ := 2 ^ capacity (2*(2*t+1)) t (2*t+2)

/-- Count the possible seeds, then the subsets of their bounded closures. -/
private lemma count_from_hits {n t : ℕ} (F : Finset (Finset (Fin n)))
    (uniform : ∀ E ∈ F, E.card = 2*t+1)
    (hit : Finset (Fin n) → Finset (Fin n)) (cap : ∀ U, (hit U).card ≤ 2*(2*t+1))
    (extend : ∀ E ∈ F, ∀ S ⊆ E, S.card = t → ∃ x ∈ hit S ∩ E, x ∉ S) :
    F.card ≤ n.choose t * layerConstant t := by
  classical
  let seeds := (univ : Finset (Fin n)).powersetCard t
  let pts (S : Finset (Fin n)) := (hull hit S (2*t+2)).powerset
  have sub : F ⊆ seeds.biUnion pts := by
    intro E he
    obtain ⟨S,se,sc,gen⟩ := exists_seed E t hit (uniform E he) (extend E he)
    have h := inside_hull se gen
    rw [uniform E he] at h
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _,sc⟩, mem_powerset.mpr h⟩
  calc
    _ ≤ (seeds.biUnion pts).card := card_le_card sub
    _ ≤ ∑ S ∈ seeds, (pts S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ seeds, layerConstant t := by
      refine sum_le_sum fun S hs => ?_
      have h := hull_card cap S (2*t+2)
      rw [(mem_powersetCard.mp hs).2] at h
      simpa only [pts,card_powerset,layerConstant] using Nat.pow_le_pow_right (by decide : 0 < 2) h
    _ = _ := by simp [seeds]


/-- In a translated constant-weight layer, disjoint petals give the prescribed distance. -/
private lemma petal_dist {n q t : ℕ} [NeZero q] (hq : 2 ≤ q) (x : Fin n → Fin q)
    {S E D : Finset (Fin n)} (hs : S.card = t) (he : E.card = 2*t+1)
    (hd : D.card = 2*t+1) (se : S ⊆ E) (sd : S ⊆ D) (dis : Disjoint (E \ S) (D \ S)) :
    hammingDist (x + mask E) (x + mask D) = 2*(t+1) := by
  have eq : E ∩ D = S := by
    apply Subset.antisymm _ (subset_inter se sd)
    intro a ha
    by_contra hn
    exact disjoint_left.mp dis (mem_sdiff.mpr ⟨(mem_inter.mp ha).1,hn⟩)
      (mem_sdiff.mpr ⟨(mem_inter.mp ha).2,hn⟩)
  have a := card_inter_add_card_sdiff E D
  have b := card_inter_add_card_sdiff D E
  rw [eq, hs, he] at a
  rw [inter_comm, eq, hs, hd] at b
  rw [mask_dist hq]; omega

/-- A maximal collection of disjoint petals contains at most two petals.
Their union therefore hits every petal over the same core. -/
private lemma link_cover {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} (size : ∀ E ∈ F, E.card ≤ k) (S : Finset α)
    (noThree : ∀ E ∈ F, S ⊆ E → ∀ D ∈ F, S ⊆ D → ∀ B ∈ F, S ⊆ B →
      Disjoint (E \ S) (D \ S) → Disjoint (E \ S) (B \ S) → Disjoint (D \ S) (B \ S) → False) :
    ∃ U : Finset α, U.card ≤ 2*k ∧ ∀ E ∈ F, S ⊆ E → ∃ x ∈ U ∩ E, x ∉ S := by
  classical
  by_cases any : ∃ D ∈ F, S ⊆ D
  · obtain ⟨D,hd,sd⟩ := any
    have small (E) (he : E ∈ F) : (E \ S).card ≤ k := (card_le_card sdiff_subset).trans (size E he)
    by_cases two : ∃ B ∈ F, S ⊆ B ∧ Disjoint (D \ S) (B \ S)
    · obtain ⟨B,hb,sb,db⟩ := two
      refine ⟨(D \ S) ∪ (B \ S), (card_union_le _ _).trans (by have := small D hd; have := small B hb; omega), ?_⟩
      intro E he se
      have nd : ¬ Disjoint ((D \ S) ∪ (B \ S)) (E \ S) := by
        intro hh
        obtain ⟨de,be⟩ := Finset.disjoint_union_left.mp hh
        exact noThree D hd sd B hb sb E he se db de be
      obtain ⟨x,hx,ex⟩ := not_disjoint_iff.mp nd
      exact ⟨x,mem_inter.mpr ⟨hx,(mem_sdiff.mp ex).1⟩,(mem_sdiff.mp ex).2⟩
    · refine ⟨D \ S, (small D hd).trans (by omega), ?_⟩
      intro E he se
      obtain ⟨x,hx,ex⟩ := not_disjoint_iff.mp (fun dis => two ⟨E,he,se,dis⟩)
      exact ⟨x,mem_inter.mpr ⟨hx,(mem_sdiff.mp ex).1⟩,(mem_sdiff.mp ex).2⟩
  · exact ⟨∅, by simp, fun E he se => (any ⟨E,he,se⟩).elim⟩

private lemma layer_bound {n q t : ℕ} [NeZero q] (hq : 2 ≤ q) (x : Fin n → Fin q)
    (A : Finset (Fin n → Fin q))
    (hA : ((hammingGraph q n (2*(t+1))).induce (A : Set _)).CliqueFree 3) :
    (((univ : Finset (Fin n)).powersetCard (2*t+1)).filter fun E => x + mask E ∈ A).card ≤
      n.choose t * layerConstant t := by
  classical
  let F := ((univ : Finset (Fin n)).powersetCard (2*t+1)).filter fun E => x + mask E ∈ A
  have sz (E) (he : E ∈ F) := (mem_powersetCard.mp (mem_filter.mp he).1).2
  have covers (S : Finset (Fin n)) : ∃ U : Finset (Fin n), U.card ≤ 2*(2*t+1) ∧
      ∀ E ∈ F, S ⊆ E → S.card = t → ∃ a ∈ U ∩ E, a ∉ S := by
    by_cases sc : S.card = t
    · obtain ⟨U,hu,hit⟩ := link_cover (F := F) (k := 2*t+1) (fun E he => (sz E he).le) S (by
        intro E he se D hd sd B hb sb ed eb db
        exact no_triangle A hA (by omega) (mem_filter.mp he).2 (mem_filter.mp hd).2 (mem_filter.mp hb).2
          (petal_dist hq x sc (sz E he) (sz D hd) se sd ed)
          (petal_dist hq x sc (sz E he) (sz B hb) se sb eb)
          (petal_dist hq x sc (sz D hd) (sz B hb) sd sb db))
      exact ⟨U,hu,fun E he se _ => hit E he se⟩
    · exact ⟨∅,by simp,fun _ _ _ h => (sc h).elim⟩
  choose hit hbound hh using covers
  exact count_from_hits F sz hit hbound (fun E he S se sc => hh S E he se sc)

private lemma weighted_bound (q n t : ℕ) (hq : 2 ≤ q) :
    n.choose (2*t+1) * T q n (2*(t+1)) ≤ q^n * (n.choose t * layerConstant t) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let L := (univ : Finset (Fin n)).powersetCard (2*t+1)
  have bound (A : Finset (Fin n → Fin q))
      (hA : ((hammingGraph q n (2*(t+1))).induce (A : Set _)).CliqueFree 3) :
      n.choose (2*t+1) * A.card ≤ q^n * (n.choose t * layerConstant t) := by
    have h := translate_count (I := ↥L) (fun i => mask (q := q) i.val) A
      (n.choose t * layerConstant t) (by
        intro x
        change (L.attach.filter fun i => x + mask i.val ∈ A).card ≤ _
        rw [Finset.filter_attach (fun E => x + mask E ∈ A), card_map, card_attach]
        exact layer_bound hq x A hA)
    simpa [L] using h
  by_cases zero : n.choose (2*t+1) = 0
  · simp [zero]
  rw [Nat.mul_comm (n.choose _)]
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero)).mp
  apply csSup_le'
  rintro _ ⟨A,rfl,hA⟩
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero)).mpr (by
    simpa only [Nat.mul_comm A.card] using bound A hA)

private lemma pow_bound (n k : ℕ) (large : 2*k ≤ n) :
    n^k ≤ (2^k * k.factorial) * n.choose k := calc
  _ ≤ (2*(n+1-k))^k := Nat.pow_le_pow_left (by omega) _
  _ = 2^k * (n+1-k)^k := mul_pow _ _ _
  _ ≤ 2^k * n.descFactorial k := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)
  _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

private lemma all_distances (q t : ℕ) (hq : 2 ≤ q) :
    (fun n : ℕ => (T q n (2*(t+1)) : ℝ)) =O[atTop]
      (fun n : ℕ => (q : ℝ)^n / (n : ℝ)^(t+1)) := by
  let k := 2*t+1
  let C := (2^k*k.factorial)*layerConstant t
  refine Asymptotics.isBigO_iff.mpr ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨2*k,?_⟩⟩
  intro n hn
  have npos : 0 < n := by dsimp [k] at hn; omega
  have upper : n^t * (n^(t+1)*T q n (2*(t+1))) ≤ n^t * (C*q^n) := calc
    _ = n^k * T q n (2*(t+1)) := by rw [← mul_assoc, ← pow_add]; congr 2; dsimp [k]; omega
    _ ≤ ((2^k*k.factorial)*n.choose k) * T q n (2*(t+1)) :=
      Nat.mul_le_mul_right _ (pow_bound n k hn)
    _ = (2^k*k.factorial)*(n.choose k * T q n (2*(t+1))) := mul_assoc _ _ _
    _ ≤ (2^k*k.factorial)*(q^n*(n.choose t * layerConstant t)) :=
      Nat.mul_le_mul_left _ (weighted_bound q n t hq)
    _ ≤ (2^k*k.factorial)*(q^n*(n^t * layerConstant t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow n t)))
    _ = _ := by dsimp [C]; ring
  have small := Nat.le_of_mul_le_mul_left upper (Nat.pow_pos npos)
  have realBound : (n : ℝ)^(t+1) * (T q n (2*(t+1)) : ℝ) ≤ (C : ℝ) * (q : ℝ)^n := by
    exact_mod_cast small
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast npos : (0 : ℝ) < n) _)).mpr
  simpa only [mul_comm (T q n (2*(t+1)) : ℝ)] using realBound

end OMA.HammingUpper

theorem OMA.solution : OMA.R_arxiv_2610_32789_R1.H1 := by
  intro q hq h hh
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  exact OMA.HammingUpper.all_distances q t hq
