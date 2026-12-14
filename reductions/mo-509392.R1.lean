import OMAStatements.S_mo_509392

/-! A domino has two possible traversals. Within one checkerboard orientation
a simple path in the directed contraction lifts without repeating any cell.
Complete the prescribed matching to a maximal one before testing its defects. -/

namespace OMA.R_mo_509392_R1
open OMA.S_mo_509392
open scoped Classical
noncomputable section

private abbrev board (n : ℕ) := Finset.range n ×ˢ Finset.range n
private abbrev holes (n : ℕ) (m : Cell → Cell) := (board n).filter fun p => m p=p
private abbrev Ext (n : ℕ) (m m' : Cell → Cell) :=
  ∀ p, onBoard n p → m p ≠ p → m' p=m p
private abbrev Maximal (n : ℕ) (m : Cell → Cell) :=
  ∀ p q, onBoard n p → onBoard n q → m p=p → m q=q → ¬ adjacent p q

private theorem mem_board {n : ℕ} {p : Cell} : p∈board n ↔ onBoard n p := by
  simp [board,onBoard]

private theorem maximal_extension {n : ℕ} {m : Cell → Cell} (pm : packing n m) :
    ∃ m', packing n m' ∧ Ext n m m' ∧ Maximal n m' := by
  classical
  let P (k : ℕ) := ∃ f : Cell → Cell, packing n f ∧ Ext n m f ∧ (holes n f).card=k
  have ex : ∃ k, P k := ⟨_,m,pm,fun _ _ _ => rfl,rfl⟩
  obtain ⟨f,pf,ef,hf⟩ := Nat.find_spec ex
  refine ⟨f,pf,ef,?_⟩
  intro p q hp hq fp fq adj
  have ne : p≠q := by intro e; subst q; rcases adj with h|h <;> omega
  let g (x : Cell) := if x=p then q else if x=q then p else f x
  have gp : g p=q := by simp [g]
  have gq : g q=p := by simp [g,ne.symm]
  have old (x : Cell) (hx : onBoard n x) (h : f x ≠ x) : g x=f x := by
    have xp : x≠p := by rintro rfl; exact h fp
    have xq : x≠q := by rintro rfl; exact h fq
    simp [g,xp,xq]
  have pg : packing n g := by
    intro x hx
    by_cases xp : x=p
    · subst x; exact ⟨gp ▸ hq,by rw [gp,gq],Or.inr (gp ▸ adj)⟩
    by_cases xq : x=q
    · subst x
      have rev : adjacent q p := by
        rcases adj with ⟨h,h'⟩|⟨h,h'⟩
        · exact Or.inl ⟨h.symm,h'.symm⟩
        · exact Or.inr ⟨h.symm,h'.symm⟩
      exact ⟨gq ▸ hp,by rw [gq,gp],Or.inr (gq ▸ rev)⟩
    have gx : g x=f x := by simp [g,xp,xq]
    obtain ⟨hb,hi,ha⟩ := pf x hx
    refine ⟨gx ▸ hb,?_,gx ▸ ha⟩
    by_cases fx : f x=x
    · simp [gx,fx]
    · have hfx : f (f x)≠f x := by rwa [hi,ne_comm]
      rw [gx,old _ hb hfx,hi]
  have eg : Ext n m g := by
    intro x hx hm
    rw [old x hx (by rwa [ef x hx hm]),ef x hx hm]
  have sub : holes n g ⊂ holes n f := by
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨p,?_,?_⟩
    · intro x xg
      obtain ⟨xb,gxx⟩ := Finset.mem_filter.mp xg
      refine Finset.mem_filter.mpr ⟨xb,?_⟩
      by_contra nf
      exact nf ((old x (mem_board.mp xb) nf).symm.trans gxx)
    · exact Finset.mem_filter.mpr ⟨mem_board.mpr hp,fp⟩
    · simp [holes,gp,ne.symm]
  have lt := Finset.card_lt_card sub
  exact (Nat.not_lt_of_ge (Nat.find_min' ex (show P (holes n g).card from ⟨g,pg,eg,rfl⟩))) (hf ▸ lt)

private theorem restrict_path {n : ℕ} {m f : Cell → Cell} (he : Ext n m f)
    {l : List Cell} (h : respectingPath n f l) : respectingPath n m l := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro p hp ne
  have e := he p (h.1 p hp) ne
  exact e ▸ h.2.2.2 p hp (by rwa [e])

private abbrev color (p : Cell) := (p.1+p.2)%2
private theorem flips {p q : Cell} (h : adjacent p q) : color p ≠ color q := by
  unfold color
  rcases h with ⟨e,h|h⟩|⟨e,h|h⟩ <;> omega

private abbrev expand (m : Cell → Cell) (l : List Cell) := l.flatMap fun p => [p,m p]

private theorem lift_run {n : ℕ} {m : Cell → Cell} (pm : packing n m) {b : ℕ}
    (l : List Cell) (hl : ∀ p ∈ l, onBoard n p ∧ m p ≠ p ∧ color p=b)
    (hd : l.Nodup) (hc : l.IsChain (fun p q => adjacent (m p) q)) :
    respectingPath n m (expand m l) ∧ (expand m l).length=2*l.length := by
  induction l with
  | nil => simp [expand,respectingPath]
  | cons p t ih =>
    obtain ⟨bp,mp,cp⟩ := hl p (by simp)
    obtain ⟨bm,inv,alt⟩ := pm p bp
    have ad := alt.resolve_left mp
    have hmcolor := flips ad
    obtain ⟨pn,dt⟩ := List.nodup_cons.mp hd
    have tt := fun q (hq : q∈t) => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨⟨bd,nd,ch,ed⟩,sz⟩ := ih tt dt hc.tail
    have no1 : p ∉ expand m t := by
      intro hx
      obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with e|e
      · exact pn (e ▸ hq)
      · have u := tt q hq
        have v := flips ((pm q u.1).2.2.resolve_left u.2.1)
        exact v (by rw [←e,u.2.2,cp])
    have no2 : m p ∉ expand m t := by
      intro hx
      obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with e|e
      · exact hmcolor (by rw [e,(tt q hq).2.2,cp])
      · have eq := congrArg m e
        rw [inv,(pm q (tt q hq).1).2.1] at eq
        exact pn (eq ▸ hq)
    change respectingPath n m (p::m p::expand m t) ∧ _+_=_
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · intro q hq; rcases List.mem_cons.mp hq with rfl|hq
      · exact bp
      rcases List.mem_cons.mp hq with rfl|hq
      · exact bm
      exact bd _ hq
    · simp [List.nodup_cons,mp.symm,no1,no2,nd]
    · apply List.isChain_cons_cons.mpr
      refine ⟨ad,?_⟩
      cases t with
      | nil => simp [expand]
      | cons q u =>
        apply List.isChain_cons_cons.mpr
        exact ⟨(List.isChain_cons_cons.mp hc).1,ch⟩
    · intro q hq nfix
      have edge : [p,m p] <:+: p::m p::expand m t := ⟨[],expand m t,rfl⟩
      rcases List.mem_cons.mp hq with rfl|hq
      · exact Or.inl edge
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [inv]; exact Or.inr edge
      rcases ed q hq nfix with ⟨a,c,eq⟩|⟨a,c,eq⟩
      · exact Or.inl ⟨p::m p::a,c,by simp [←eq]⟩
      · exact Or.inr ⟨p::m p::a,c,by simp [←eq]⟩
    · change (expand m t).length+1+1=2*(t.length+1)
      rw [sz]; omega

/-- Lift a set of contracted dominoes back to its two cells per representative.
A missed intact row and a missed intact column form an unhit grid cross. -/
private theorem missed_cross (n : ℕ) (m : Cell → Cell) (S : Finset Cell)
    (small : (holes n m).card+2*S.card<n) :
    ∃ r<n, ∃ c<n, ∀ p : Cell, onBoard n p → (p.1=r ∨ p.2=c) →
      m p≠p ∧ p∉S ∧ p∉S.image m := by
  classical
  let U := (holes n m ∪ S) ∪ S.image m
  have bound : U.card<n := by
    have hu := Finset.card_union_le (holes n m ∪ S) (S.image m)
    have hv := Finset.card_union_le (holes n m) S
    have hi := Finset.card_image_le (s:=S) (f:=m)
    dsimp [U]; omega
  have miss (f : Cell → ℕ) : ∃ t<n, t∉U.image f := by
    by_contra! h
    have sub : Finset.range n ⊆ U.image f := fun t ht => h t (Finset.mem_range.mp ht)
    have hh := Finset.card_le_card sub
    rw [Finset.card_range] at hh
    exact (not_le_of_gt bound) (hh.trans Finset.card_image_le)
  obtain ⟨r,hr,missr⟩ := miss Prod.fst
  obtain ⟨c,hc,missc⟩ := miss Prod.snd
  refine ⟨r,hr,c,hc,?_⟩
  intro p hp coord
  have out : p∉U := by
    intro pin
    rcases coord with e|e
    · exact missr (Finset.mem_image.mpr ⟨p,pin,e⟩)
    · exact missc (Finset.mem_image.mpr ⟨p,pin,e⟩)
  simp only [U,Finset.mem_union,not_or] at out
  exact ⟨fun h => out.1.1 (Finset.mem_filter.mpr ⟨mem_board.mpr hp,h⟩),out.1.2,out.2⟩

/-- At every topological cut the outward arc multiplicity is paid for by
positive vertex imbalance, independently of the size of the prefix. -/
private theorem prefix_flow {V : Type} [Fintype V] [DecidableEq V]
    (a : V → V → ℕ) (S : Finset V) (closed : ∀ i∈S, ∀ j∈Sᶜ, a j i=0) :
    (∑ i∈S, ∑ j∈Sᶜ, (a i j : ℤ)) ≤ ∑ i : V, max 0 (∑ j : V, ((a i j : ℤ)-a j i)) := by
  classical
  let d := fun i j : V => (a i j : ℤ)-a j i
  have cancel : (∑ i∈S, ∑ j∈S, d i j)=0 := by
    simp only [d,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s:=S) (t:=S) (f:=fun i j => (a i j : ℤ))]
    simp
  have split : (∑ i∈S, ∑ j : V, d i j) = ∑ i∈S, ∑ j∈Sᶜ, (a i j : ℤ) := by
    calc
      _ = ∑ i∈S, ((∑ j∈S, d i j)+(∑ j∈Sᶜ, d i j)) :=
        Finset.sum_congr rfl fun i _ => (S.sum_add_sum_compl _).symm
      _ = _ := by
        rw [Finset.sum_add_distrib,cancel,zero_add]
        exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
          simp [d,closed i hi j hj]
  rw [←split]
  calc
    _ ≤ ∑ i∈S, max 0 (∑ j, d i j) := Finset.sum_le_sum fun _ _ => le_max_right .. 
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_left ..

/-- Long directed paths on maximal packings with a bounded number of holes. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ C : ℕ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
  ∀ m : Cell → Cell, packing n m →
    (∀ p q, onBoard n p → onBoard n q → m p=p → m q=q → ¬ adjacent p q) →
    (((Finset.range n ×ˢ Finset.range n).filter fun p => m p=p).card≤K) →
    ∃ b : ℕ, ∃ l : List Cell, (∀ p∈l, onBoard n p ∧ m p≠p ∧ (p.1+p.2)%2=b) ∧
      l.Nodup ∧ l.IsChain (fun p q => adjacent (m p) q) ∧ n^2≤C*l.length

/-- A uniform guarantee above a defect cutoff on maximal packings. -/
def H2 : Prop :=
  ∃ K C : ℕ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
  ∀ m : Cell → Cell, packing n m →
    (∀ p q, onBoard n p → onBoard n q → m p=p → m q=q → ¬ adjacent p q) →
    (K<((Finset.range n ×ˢ Finset.range n).filter fun p => m p=p).card) →
    ∃ l : List Cell, respectingPath n m l ∧ n^2≤C*l.length

theorem main : H1 → H2 → type_of% @OMA.S_mo_509392.main := by
  rintro h1 ⟨K,C,hC,N,h2⟩
  obtain ⟨D,hD,J,hj⟩ := h1 K
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left ..),max N J,?_⟩
  intro n hn m pm
  obtain ⟨f,pf,ex,mx⟩ := maximal_extension pm
  by_cases few : (holes n f).card≤K
  · obtain ⟨b,l,hl,hd,hc,size⟩ := hj n ((le_max_right ..).trans hn) f pf mx few
    obtain ⟨walk,len⟩ := lift_run pf l hl hd hc
    exact ⟨_,restrict_path ex walk,size.trans (by rw [len]; gcongr <;> omega)⟩
  · obtain ⟨l,hl,size⟩ := h2 n ((le_max_left ..).trans hn) f pf mx (lt_of_not_ge few)
    exact ⟨l,restrict_path ex hl,size.trans (Nat.mul_le_mul_right _ (le_max_left ..))⟩

end
end OMA.R_mo_509392_R1
