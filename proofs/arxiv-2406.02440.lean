import OMAStatements.S_arxiv_2406_02440

-- Credit: @DanielZagaynov (first solve); this shorter version by @alan-phobos-claude.

open Finset Matroid OMA.S_arxiv_2406_02440
namespace Golf
variable {n : ℕ}
abbrev V (n : ℕ) := Finset (Fin n)
abbrev I (M : Matroid (Fin n)) (F : V n) := M.Indep (F : Set _)
abbrev D (M : Matroid (Fin n)) : Faces n := {F | I M F}
abbrev R (M : Matroid (Fin n)) (B : V n) (b x : Fin n) :=
  b ∈ B ∧ x ∉ B ∧ I M (insert x (B.erase b))
variable {M : Matroid (Fin n)} {B A : V n}

theorem side (hE : M.E = Set.univ) (hB : M.IsBase (B : Set _)) (S : Set (Fin n))
    (h : ∀ b x, R M B b x → x ∈ S → b ∈ S) : M.IsBasis ((B : Set _) ∩ S) S := by
  apply (hB.indep.inter_right S).isBasis_of_subset_of_subset_closure Set.inter_subset_right
  intro x hx
  by_cases hxB : x ∈ B
  · exact M.subset_closure _ (by rw [hE]; exact Set.subset_univ _) ⟨hxB,hx⟩
  have he : x ∈ M.E := by rw [hE]; trivial
  have hc := (hB.fundCircuit_isCircuit he hxB).mem_closure_sdiff_singleton_of_mem
    (M.mem_fundCircuit x (B : Set _))
  refine M.closure_mono ?_ hc
  intro b hb
  have hn : b ≠ x := hb.2
  have bb : b ∈ B := Or.resolve_left ((M.fundCircuit_subset_insert x (B : Set _)) hb.1) hn
  refine ⟨bb,h b x ⟨bb,hxB,?_⟩ hx⟩
  have hi := (hB.indep.mem_fundCircuit_iff (show x ∈ M.closure (B : Set _) by rwa [hB.closure_eq]) hxB).mp hb.1
  have eqn : (↑(insert x (B.erase b)) : Set (Fin n)) = insert x (B : Set _) \ {b} := by
    ext t
    simp only [coe_insert,coe_erase,Set.mem_diff,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  simpa only [I,eqn] using hi

theorem swap {S T U J : Set (Fin n)} (h : M.IsBasis T S) (i : M.Indep J)
    (j : J ⊆ S) (d : Disjoint S U) (k : M.Indep (U ∪ T)) : M.Indep (U ∪ J) := by
  obtain ⟨T',h',hj⟩ := i.subset_isBasis_of_subset j h.subset_ground
  have hi := (h'.contract_indep_iff_of_disjoint d).mp ((h.contract_indep_iff_of_disjoint d).mpr k)
  exact hi.subset fun _ ht => Or.elim ht Or.inl (fun u => Or.inr (hj u))

theorem sep (hE : M.E = Set.univ) (hB : M.IsBase (B : Set _)) (S : V n)
    (h : ∀ b x, R M B b x → (x ∈ S ↔ b ∈ S)) (F : V n) :
    F ∈ D M ↔ F ∩ S ∈ D M ∧ F \ S ∈ D M := by
  change I M F ↔ I M (F ∩ S) ∧ I M (F \ S)
  simp only [I,coe_inter,coe_sdiff]
  constructor
  · exact fun i => ⟨i.inter_right _,i.sdiff _⟩
  rintro ⟨i,j⟩
  let U : Set (Fin n) := S
  have l := side hE hB U (fun b x r => (h b x r).mp)
  have r := side hE hB Uᶜ (fun b x e => mt (h b x e).mpr)
  have k : M.Indep (((B : Set _) ∩ Uᶜ) ∪ ((B : Set _) ∩ U)) :=
    hB.indep.subset fun _ ht => Or.elim ht And.left And.left
  have v := swap l i Set.inter_subset_right (by exact Set.disjoint_left.mpr fun _ a b => b.2 a) k
  have w := swap r j (show (F : Set _) \ U ⊆ Uᶜ from fun _ a => a.2)
    (by exact Set.disjoint_left.mpr fun _ a b => a b.2)
    (by rwa [Set.union_comm] : M.Indep (((F : Set _) ∩ U) ∪ ((B : Set _) ∩ Uᶜ)))
  apply w.subset
  intro t ht
  by_cases u : t ∈ U
  · exact Or.inl ⟨ht,u⟩
  · exact Or.inr ⟨ht,u⟩

theorem cross (hE : M.E = Set.univ) (hB : M.IsBase (B : Set _)) (hs : CannotSplit (D M))
    (p : Fin n → Prop) {x z : Fin n} (hx : x ∉ B) (hz : z ∉ B) (px : p x) (pz : ¬ p z) :
    ∃ b u v, p u ∧ ¬ p v ∧ R M B b u ∧ R M B b v := by
  classical
  by_contra hn
  let S := univ.filter (fun t => if t ∈ B then ∃ u, p u ∧ R M B t u else p t)
  have no : z ∉ S := by simp [S,hz,pz]
  apply hs S ⟨x,by simp [S,hx,px]⟩ (fun e => no (by rw [e]; exact mem_univ _))
  refine fun F => sep hE hB S ?_ F
  intro b v r
  simp only [S,mem_filter,mem_univ,true_and,if_pos r.1,if_neg r.2.1]
  refine ⟨fun h => ⟨v,h,r⟩,?_⟩
  rintro ⟨u,hu,ru⟩
  by_contra hv
  exact hn ⟨b,u,v,hu,hv,ru,r⟩

theorem path (hE : M.E = Set.univ) (hB : M.IsBase (B : Set _)) (hs : CannotSplit (D M))
    (hk : 2 < (Bᶜ).card) :
    ∃ x y z b c, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ R M B b x ∧ R M B b y ∧ R M B c y ∧ R M B c z := by
  classical
  have third (u v : Fin n) : ∃ t, t ∉ B ∧ t ∉ ({u,v} : V n) := by
    obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_le_two (a := u) (b := v)) hk)
    exact ⟨t,mem_compl.mp ht,ht'⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Bᶜ).card by omega)
  obtain ⟨z,hz,hz'⟩ := third x x
  obtain ⟨b,u,y,hu,hy,p,q⟩ := cross hE hB hs (fun t => t = x) (mem_compl.mp hx) hz rfl
    (by simpa using hz')
  change u = x at hu
  subst u
  change y ≠ x at hy
  obtain ⟨t,ht,ht'⟩ := third x y
  obtain ⟨c,v,w,hv,hw,r,s⟩ := cross hE hB hs (fun t => t ∈ ({x,y} : V n))
    (mem_compl.mp hx) ht (by simp) ht'
  simp only [mem_insert,mem_singleton,not_or] at hv hw
  rcases hv with rfl | rfl
  · exact ⟨y,_,w,b,c,hy,(Ne.symm hw.1),(Ne.symm hw.2),q,p,r,s⟩
  · exact ⟨x,_,w,b,c,hy.symm,(Ne.symm hw.2),(Ne.symm hw.1),p,q,r,s⟩

abbrev Pt (M : Matroid (Fin n)) (A : V n) (x : Fin n) := x ∉ A ∧ I M (insert x A)

theorem bound (hB : M.IsBase (B : Set _)) {F : V n} (i : I M F) : F.card ≤ B.card := by
  obtain ⟨J,hJ,hF⟩ := i.exists_isBase_superset
  have v := Set.ncard_le_ncard hF (Set.toFinite _)
  rw [hJ.ncard_eq_ncard_of_isBase hB,Set.ncard_coe_finset,Set.ncard_coe_finset] at v
  exact v

variable {K : Type*} [Field K]

theorem four (hB : M.IsBase (B : Set _)) (ht : T2Vanishes K (D M))
    (hk : A.card + 1 = B.card) {a b d e : Fin n}
    (ab : a ≠ b) (da : d ≠ a) (db : d ≠ b) (ea : e ≠ a) (eb : e ≠ b) (ed : e ≠ d)
    (pa : Pt M A a) (pb : Pt M A b) (pd : Pt M A d) (pe : Pt M A e) : False := by
  classical
  let L := link (D M) A
  have small {X : V n} (h : X ∈ L) : X.card ≤ 1 := by
    have hc := bound hB (F := X ∪ A) h.2
    rw [card_union_of_disjoint h.1] at hc
    omega
  have bad {X : V n} {u v : Fin n} (ne : u ≠ v) (hu : u ∈ X) (hv : v ∈ X) :
      X ∉ L := fun h => ne (card_le_one_iff.mp (small h) hu hv)
  have vert {u} (p : Pt M A u) : {u} ∈ L := by
    refine ⟨disjoint_singleton_left.mpr p.1,?_⟩
    change I M ({u} ∪ A)
    rw [← insert_eq]; exact p.2
  have iA : I M A := pa.2.subset (by exact_mod_cast subset_insert a A)
  have emp : ∅ ∈ L := ⟨disjoint_empty_left _,by change I M (∅ ∪ A); rwa [empty_union]⟩
  have hv : ∀ t ∈ ({a,b} : V n), {t} ∈ L := by
    intro t h
    rcases mem_insert.mp h with rfl | h
    · exact vert pa
    · obtain rfl := mem_singleton.mp h
      exact vert pb
  have H := ht A iA {a,b} ⟨a,by simp⟩ hv
  have p0 : ∅ ∈ nFamily L {a,b} :=
    ⟨emp,disjoint_empty_left _,bad ab (by simp) (by simp)⟩
  have q {t} (p : Pt M A t) (ha : t ≠ a) (hb : t ≠ b) : {t} ∈ smallerFamily L {a,b} := by
    refine ⟨⟨vert p,disjoint_singleton_left.mpr (by simp [ha,hb]),bad ab (by simp) (by simp)⟩,
      {a},⟨by simp,?_⟩,bad ha (by simp) (by simp)⟩
    intro sub
    exact ab (mem_singleton.mp (sub (show b ∈ ({a,b} : V n) by simp))).symm
  have qd := q pd da db
  have qe := q pe ea eb
  let c : V n → V n → K := fun X Y => if X = ∅ ∧ Y = {d} then 1 else 0
  obtain ⟨f,hf,g⟩ := H c (by
    intro X hX Y _ _
    have hn : X ≠ ∅ := by
      rintro rfl
      obtain ⟨_,T,hT,hn⟩ := hX
      apply hn
      rw [empty_union]
      by_cases h0 : T = ∅
      · simpa [h0] using emp
      have hc := card_lt_card hT
      rw [card_pair ab] at hc
      have hp := card_pos.mpr (nonempty_of_ne_empty h0)
      obtain ⟨t,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
      exact hv t (hT.1 (mem_singleton_self _))
    simp [c,hn]) (by
    intro X _ Y _ Z hZ h1 h2
    have := small (X := Z) hZ.1
    have := card_lt_card h1
    have := card_lt_card h2
    omega)
  have v := g ∅ p0 {d} qd.1 (empty_ssubset.mpr (singleton_nonempty _))
  have w := g ∅ p0 {e} qe.1 (empty_ssubset.mpr (singleton_nonempty _))
  have ne : ({e} : V n) ≠ {d} := fun h => ed (singleton_inj.mp h)
  simp only [c,true_and,if_true,ne,if_false] at v w
  rw [hf _ qd] at v
  rw [hf _ qe] at w
  exact one_ne_zero (show (1 : K) = 0 by linear_combination v - w)

theorem pivot {b c x y : Fin n} (p : R M B b x) (q : R M B c y) (bc : b ≠ c)
    (h : ¬ R M B c x) : I M (insert x (insert y ((B.erase b).erase c))) := by
  let T := (B.erase b).erase c
  have v : insert b T = B.erase c := by
    change insert b ((B.erase b).erase c) = _
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨bc,p.1⟩)]
  have i : I M (insert x T) := p.2.2.subset
    (by exact_mod_cast insert_subset_insert x (erase_subset c (B.erase b)))
  have j : I M (insert y (insert b T)) := by rw [v]; exact q.2.2
  have nx : x ∉ T := fun a => p.2.1 (mem_of_mem_erase (mem_of_mem_erase a))
  have ny : y ∉ insert b T := by rw [v]; simp [q.2.1]
  have lt : (insert x T).card < (insert y (insert b T)).card := by
    rw [card_insert_of_notMem nx,card_insert_of_notMem ny,card_insert_of_notMem (show b ∉ T by simp [T])] <;> omega
  obtain ⟨z,hz,hn,hi⟩ := i.augment_finset j lt
  rcases mem_insert.mp hz with rfl | hz
  · simpa only [I,coe_insert,Set.insert_comm,T] using hi
  rcases mem_insert.mp hz with rfl | hz
  · exfalso
    refine h ⟨q.1,p.2.1,?_⟩
    rw [← v]
    simpa only [I,coe_insert,Set.insert_comm] using hi
  · exact (hn (mem_insert_of_mem hz)).elim

end Golf
open Golf

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_02440.main := by
  intro K _ n M hE Δ hs ht
  classical
  obtain ⟨J,hJ⟩ := M.exists_isBase
  obtain ⟨B,hB⟩ : ∃ B : V n, M.IsBase (B : Set _) :=
    ⟨(Set.toFinite J).toFinset,by simpa using hJ⟩
  refine ⟨B,hB,?_⟩
  by_contra hn
  obtain ⟨x,y,z,b,c,xy,yz,xz,p,q,r,s⟩ :=
    path hE hB hs (by rw [card_compl,Fintype.card_fin]; omega)
  have diff {t u : Fin n} (i : t ∈ B) (o : u ∉ B) : t ≠ u := fun h => o (h ▸ i)
  have pt {t u} (a : R M B t u) : Pt M (B.erase t) u :=
    ⟨fun h => a.2.1 (mem_of_mem_erase h),a.2.2⟩
  have star {t} (a : R M B t x) (v : R M B t y) (w : R M B t z) : False :=
    four hB ht (card_erase_add_one a.1) (diff a.1 a.2.1)
      (diff a.1 v.2.1).symm xy.symm (diff a.1 w.2.1).symm xz.symm yz.symm
      ⟨by simp,by rw [insert_erase a.1]; exact hB.indep⟩ (pt a) (pt v) (pt w)
  by_cases bz : R M B b z
  · exact star p q bz
  by_cases cx : R M B c x
  · exact star cx r s
  have bc : b ≠ c := by rintro rfl; exact bz s
  have cb := mem_erase.mpr ⟨bc.symm,r.1⟩
  let T := (B.erase b).erase c
  have vb : insert b T = B.erase c := by
    change insert b ((B.erase b).erase c) = _
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨bc,p.1⟩)]
  have vc : insert c T = B.erase b := insert_erase cb
  have ny : y ∉ T := fun a => q.2.1 (mem_of_mem_erase (mem_of_mem_erase a))
  have hk : (insert y T).card + 1 = B.card := by
    rw [card_insert_of_notMem ny]
    have h := card_erase_add_one cb
    have := card_erase_add_one p.1
    dsimp [T]
    omega
  have i := pivot p r bc cx
  have j := pivot s q bc.symm bz
  rw [erase_right_comm] at j
  refine four hB ht hk bc (diff p.1 p.2.1).symm (diff r.1 p.2.1).symm
    (diff p.1 s.2.1).symm (diff r.1 s.2.1).symm xz.symm
    ⟨by simp [T,diff p.1 q.2.1],?_⟩ ⟨by simp [T,diff r.1 q.2.1],?_⟩
    ⟨by simp [T,xy,p.2.1],i⟩ ⟨by simp [T,yz.symm,s.2.1],j⟩
  · rw [insert_comm,vb]; exact r.2.2
  · rw [insert_comm,vc]; exact q.2.2
