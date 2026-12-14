import OMAReductions.R_mo_490051_R1

/-! Eliminate every triple with a missing nonempty trace.
A missing singleton makes the two other coordinates have nonnegative
combined score. If all three singleton traces occur, union closure gives
the other nonempty traces. The no-triple case remains a separate branch. -/

namespace OMA.R_mo_490051_R1_H2_R2
open Finset

variable {V : Type*} [DecidableEq V]

theorem score_nonneg_iff (F : Finset (Finset V)) (x : V) :
    0 ≤ (∑ Z∈F,(if x∈Z then (Z.card:ℤ) else -(Z.card:ℤ)-1)) ↔
      (∑ A ∈ F.filter (fun A => x ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => x ∈ A), A.card := by
  rw [← sum_filter_add_sum_filter_not F (fun A => x ∈ A)]
  have hp : ∀ A ∈ F.filter (fun A => x ∈ A), (if x∈A then (A.card:ℤ) else -(A.card:ℤ)-1) = (A.card : ℤ) := by
    intro A hA
    simp [(mem_filter.mp hA).2]
  have hn : ∀ A ∈ F.filter (fun A => x ∉ A),
      (if x∈A then (A.card:ℤ) else -(A.card:ℤ)-1) = -((A.card : ℤ) + 1) := by
    intro A hA
    rw [if_neg (mem_filter.mp hA).2, neg_add, Int.sub_eq_add_neg]
  rw [sum_congr rfl hp, sum_congr rfl hn, sum_neg_distrib]
  rw [← sub_eq_add_neg, sub_nonneg]
  have tad (A : Finset V) : (A.card : ℤ) + 1 = ((A.card + 1 : ℕ) : ℤ) := by norm_cast
  simp only [tad, ← Nat.cast_sum, Int.ofNat_le]


/-- In a triple belonging to a union-closed family, if the third point
never occurs without either of the other two, those two points have
nonnegative combined cardinality-weighted score. -/
theorem score_pair_of_dominated_triple
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (guard : ∀ B∈F, z∈B → x∈B ∨ y∈B) :
    0≤(∑ Z∈F,(if x∈Z then (Z.card:ℤ) else -(Z.card:ℤ)-1))+(∑ Z∈F,(if y∈Z then (Z.card:ℤ) else -(Z.card:ℤ)-1)) := by
  classical
  let K : Finset V := {x,y,z}
  let out (A : Finset V) := A\K
  let W (A : Finset V) := (if x∈A then (A.card:ℤ) else -(A.card:ℤ)-1) + (if y∈A then (A.card:ℤ) else -(A.card:ℤ)-1)
  have fx : x∈K := by simp [K]
  have fy : y∈K := by simp [K]
  have fz : z∈K := by simp [K]
  have r3 : K.card=3 := by simp [K,xy,xz,yz]
  have split_out (A : Finset V) (v : V) : v∈A ↔ v∈out A ∨ (v∈K ∧ v∈A) := by
    simp only [out,mem_sdiff]
    tauto
  have slice (R : Finset V) (rIm : R∈F.image out) :
      0≤∑ A∈F.filter (fun A => out A=R),W A := by
    let G := F.filter (fun A => out A=R)
    let T := insert R G
    let B := R∪K
    obtain ⟨Q,qF,rfl⟩ := mem_image.mp rIm
    have nox : x∉out Q := fun m => (mem_sdiff.mp m).2 fx
    have noy : y∉out Q := fun m => (mem_sdiff.mp m).2 fy
    have nB : B≠out Q := fun e => nox (e ▸ (mem_union_right _ fx : x∈B))
    have bEq : B=Q∪K := by
      ext w
      simp only [B,mem_union,out,mem_sdiff]
      tauto
    have bf : B∈G := by
      refine mem_filter.mpr ⟨bEq ▸ hu Q qF K top,?_⟩
      ext w
      simp only [out,B,mem_sdiff,mem_union]
      tauto
    have bT : B∈T := mem_insert_of_mem bf
    have rRemove : out Q∈T.erase B := mem_erase.mpr ⟨nB.symm,mem_insert_self ..⟩
    have both_disj : Disjoint (out Q) K :=
      Finset.disjoint_left.mpr (fun _ w h => (mem_sdiff.mp w).2 h)
    have bcard : B.card=(out Q).card+3 := by rw [show B=out Q∪K from rfl,card_union_of_disjoint both_disj,r3]
    have topW : W B=2*((out Q).card:ℤ)+6 := by
      simp [W,bcard,show x∈B from mem_union_right _ fx,show y∈B from mem_union_right _ fy]
      omega
    have noneW : W (out Q)= -2*((out Q).card:ℤ)-2 := by
      simp [W,nox,noy]
      omega
    let P := (T.erase B).erase (out Q)
    let M := P.filter (fun A => (x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A))
    let L : Finset (Finset V) := {out Q∪{x},out Q∪{y},out Q∪{x,z},out Q∪{y,z}}
    have facts (A : Finset V) (aP : A∈P) : A∈F ∧ out A=out Q ∧ A≠out Q := by
      obtain ⟨ne,m⟩ := mem_erase.mp aP
      have aT : A∈T := (mem_erase.mp m).2
      have aG : A∈G := (mem_insert.mp aT).resolve_left ne
      exact ⟨(mem_filter.mp aG).1,(mem_filter.mp aG).2,ne⟩
    have both_or (A : Finset V) (aP : A∈P) : x∈A ∨ y∈A := by
      by_contra! h
      obtain ⟨aF,e,ne⟩ := facts A aP
      have zA : z∉A := fun zz => (guard A aF zz).elim h.1 h.2
      apply ne
      ext v
      rw [←e]
      simp only [out,mem_sdiff]
      exact ⟨fun av => ⟨av,fun vK => by
        simp only [K,mem_insert,mem_singleton] at vK
        rcases vK with rfl|rfl|rfl
        · exact h.1 av
        · exact h.2 av
        · exact zA av⟩, And.left⟩
    have msub : M⊆L := by
      intro A am
      obtain ⟨aP,o⟩ := mem_filter.mp am
      have eqOut := (facts A aP).2.1
      have eq (S : Finset V) (q : ∀ v, (v∈K∧v∈A) ↔ v∈S) :
          A=out Q∪S := by
        ext v
        rw [split_out A v,eqOut,mem_union,q v]
      have partition (v : V) : v∈K ↔ v=x ∨ v=y ∨ v=z := by simp [K]
      rcases o with ⟨ai,bi⟩|⟨ai,bi⟩
      · by_cases zz : z∈A
        · have h := eq {x,z} (fun v => by
            rw [partition,mem_insert,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · exact Or.inl rfl
              · exact (bi m).elim
              · exact Or.inr rfl
            · rintro (rfl|rfl)
              · exact ⟨Or.inl rfl,ai⟩
              · exact ⟨Or.inr (Or.inr rfl),zz⟩)
          simp [L,h]
        · have h := eq {x} (fun v => by
            rw [partition,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · rfl
              · exact (bi m).elim
              · exact (zz m).elim
            · rintro rfl
              exact ⟨Or.inl rfl,ai⟩)
          simp [L,h]
      · by_cases zz : z∈A
        · have h := eq {y,z} (fun v => by
            rw [partition,mem_insert,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · exact (bi m).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl|rfl)
              · exact ⟨Or.inr (Or.inl rfl),ai⟩
              · exact ⟨Or.inr (Or.inr rfl),zz⟩)
          simp [L,h]
        · have h := eq {y} (fun v => by
            rw [partition,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · exact (bi m).elim
              · rfl
              · exact (zz m).elim
            · rintro rfl
              exact ⟨Or.inr (Or.inl rfl),ai⟩)
          simp [L,h]
    have m4 : M.card≤4 := by
      apply (card_le_card msub).trans
      change (insert _ (insert _ (insert _ {_} : Finset (Finset V)))).card≤4
      grw [card_insert_le,card_insert_le,card_insert_le]
      simp
    have sumRest : -4≤∑ A∈P,W A := by
      have lower : (∑ A∈P,if ((x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A)) then (-1:ℤ) else 0)≤
          ∑ A∈P,W A := by
        apply sum_le_sum
        intro A aP
        rcases both_or A aP with xx|yy
        · by_cases yy : y∈A
          · simp [W,xx,yy]
          · simp [W,xx,yy]; omega
        · by_cases xx : x∈A
          · simp [W,xx,yy]
          · simp [W,xx,yy]; omega
      rw [←sum_filter] at lower
      have const : (∑ _∈M,(-1:ℤ))=-(M.card:ℤ) := by simp
      change (∑ _∈M,(-1:ℤ))≤_ at lower
      rw [const] at lower
      exact (show (-4:ℤ)≤-(M.card:ℤ) by omega).trans lower
    have nT : 0≤∑ A∈T,W A := by
      rw [←sum_erase_add _ _ bT,←sum_erase_add _ _ rRemove,topW,noneW]
      change 0≤((∑ A∈P,W A)+_)+_
      omega
    change 0≤∑ A∈G,W A
    by_cases hh : out Q∈G
    · rwa [show T=G from insert_eq_of_mem hh] at nT
    · rw [show T=insert (out Q) G from rfl,sum_insert hh,noneW] at nT
      omega
  rw [←sum_add_distrib]
  change 0≤∑ A∈F,W A
  rw [←sum_fiberwise_of_maps_to (t:=F.image out) (fun A aF => mem_image_of_mem _ aF) W]
  exact sum_nonneg slice

/-- Any triple in a negative-score family has a witness containing one
specified point of the triple and neither of the other two. -/
theorem negative_scores_triple_singleton_trace
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hx : (∑ Z∈F,(if x∈Z then (Z.card:ℤ) else -(Z.card:ℤ)-1))<0) (hy : (∑ Z∈F,(if y∈Z then (Z.card:ℤ) else -(Z.card:ℤ)-1))<0) :
    ∃ A∈F, A∩{x,y,z}={z} := by
  classical
  by_contra! no
  have guard (A : Finset V) (aF : A∈F) (az : z∈A) : x∈A ∨ y∈A := by
    by_contra! b
    apply no A aF
    ext v
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨av,rfl|rfl|rfl⟩
      · exact (b.1 av).elim
      · exact (b.2 av).elim
      · rfl
    · rintro rfl
      exact ⟨az,Or.inr (Or.inr rfl)⟩
  have good := score_pair_of_dominated_triple F x y z xy xz yz top hu guard
  omega

/-- Every nonempty subset of a three-element member occurs as a trace
whenever all three points in that member have negative scores.
Consequently a counterexample must realize all seven nonempty traces
on every triple it contains. -/
theorem negative_scores_triple_realizes_nonempty_traces
    (F : Finset (Finset V)) (T : Finset V) (top : T∈F) (t3 : T.card=3)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (bad : ∀ x∈T,(∑ Z∈F,(if x∈Z then (Z.card:ℤ) else -(Z.card:ℤ)-1))<0) :
    ∀ B⊆T, B.Nonempty → ∃ A∈F,A∩T=B := by
  classical
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp t3
  let K : Finset V := {x,y,z}
  let P := F.image (fun A => A∩K)
  have hx := bad x (by simp)
  have hy := bad y (by simp)
  have hz := bad z (by simp)
  have zy : ({y,z,x}:Finset V) = K := by
    ext v
    simp only [K,mem_insert,mem_singleton]
    tauto
  have zx : ({x,z,y}:Finset V) = K := by
    ext v
    simp only [K,mem_insert,mem_singleton]
    tauto
  have one (v : V) (vK : v∈K) : ({v}:Finset V)∈P := by
    simp only [K,mem_insert,mem_singleton] at vK
    rcases vK with e|e|e
    · subst v
      obtain ⟨A,a,eq⟩ := negative_scores_triple_singleton_trace F y z x yz xy.symm xz.symm
        (zy.symm ▸ top) hu hy hz
      exact mem_image.mpr ⟨A,a,by rwa [zy] at eq⟩
    · subst v
      obtain ⟨A,a,eq⟩ := negative_scores_triple_singleton_trace F x z y xz xy yz.symm
        (zx.symm ▸ top) hu hx hz
      exact mem_image.mpr ⟨A,a,by rwa [zx] at eq⟩
    · subst v
      obtain ⟨A,a,eq⟩ := negative_scores_triple_singleton_trace F x y z xy xz yz top hu hx hy
      exact mem_image.mpr ⟨A,a,eq⟩
  have unionP (A B : Finset V) (a : A∈P) (b : B∈P) : A∪B∈P := by
    obtain ⟨I,iF,rfl⟩ := mem_image.mp a
    obtain ⟨J,jF,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨I∪J,hu I iF J jF,by
      ext v
      simp only [mem_inter,mem_union]
      tauto⟩
  have all (B : Finset V) (sub : B⊆K) (ne : B.Nonempty) : B∈P := by
    induction B using Finset.induction_on with
    | empty => simp at ne
    | insert v B _ ih =>
      have vK : v∈K := sub (mem_insert_self ..)
      have small : B⊆K := (subset_insert _ _).trans sub
      by_cases b : B.Nonempty
      · have u := unionP {v} B (one v vK) (ih small b)
        simpa only [singleton_union] using u
      · rw [not_nonempty_iff_eq_empty.mp b]
        exact one v vK
  intro B sub ne
  exact mem_image.mp (all B sub ne)


/-- The residual case without a three-element member. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0<n →
    (∀ i : Fin n,∃ A∈F,i∈A) →
    (∀ A∈F,∀ B∈F,A∪B∈F) →
    ¬ (∃ B∈F,∃ k∈B,∀ A∈F,k∉A → Disjoint A B) →
    (∀ T∈F,T.card≠3) →
    ∃ k : Fin n, (∑ A∈F.filter (fun A => k∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => k∈A),A.card

/-- The residual case with triples, each of which realizes all seven
nonempty traces. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0<n →
    (∀ i : Fin n,∃ A∈F,i∈A) →
    (∀ A∈F,∀ B∈F,A∪B∈F) →
    ¬ (∃ B∈F,∃ k∈B,∀ A∈F,k∉A → Disjoint A B) →
    (∃ T∈F,T.card=3) →
    (∀ T∈F,T.card=3 → ∀ S⊆T,S.Nonempty → ∃ A∈F,A∩T=S) →
    ∃ k : Fin n, (∑ A∈F.filter (fun A => k∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => k∈A),A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1.H2 := by
  intro noTriple fullTrace n F npos cover closed noDisjoint
  by_cases t : ∃ T∈F,T.card=3
  · by_contra! fail
    have neg (k : Fin n) : (∑ Z∈F,(if k∈Z then (Z.card:ℤ) else -(Z.card:ℤ)-1))<0 :=
      lt_of_not_ge (fun h => (not_le_of_gt (fail k)) ((score_nonneg_iff F k).mp h))
    have traces : ∀ T∈F,T.card=3 → ∀ S⊆T,S.Nonempty → ∃ A∈F,A∩T=S := by
      intro T tF card
      exact negative_scores_triple_realizes_nonempty_traces F T tF card closed (fun k _ => neg k)
    obtain ⟨k,w⟩ := fullTrace n F npos cover closed noDisjoint t traces
    exact (not_le_of_gt (fail k)) w
  · exact noTriple n F npos cover closed noDisjoint (fun T h q => t ⟨T,h,q⟩)

end OMA.R_mo_490051_R1_H2_R2
