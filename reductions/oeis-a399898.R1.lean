import OMAStatements.S_oeis_a399898

/-!
# Quantitative estimates for the grasshopper barrycade

At each stage the next row appends a helper followed by its smallest
unused positive integer. Both new partial sums must avoid every earlier
row. This proof constructs the unique array and gives an explicit
upper bound for each helper, uniform in the previous partial sum.
In any interval of length L, one row has at most 1+floor(sqrt(2L))
positive partial sums: the intervening increments are distinct
positive integers. Two applications of this estimate control the
two sums that each proposed helper creates.

Every positive m is used in the first 2m cells of every row. The
prefix sums of a fixed row are asymptotic to c²/2, with the explicit
two-sided error bound below. A missed s can be tested using just
rows up to floor(s/2) and columns up to floor(sqrt(2s)).
A missed s>=2 is followed by an occupied sum s+1 which is inside a
row, at its third or a later column. The initial pairs therefore
cannot account for that neighboring hit.

At the start h of row R, let D count the completed pairs of earlier
partial sums strictly below h and let O count the earlier rows with
an unpaired partial sum there. The exact number of global holes
below h is h-1-2D-O. The conjecture is equivalent to this deficit
being unbounded. One sufficient route is eventual 2D+R<=h and
unbounded R-O. Both quantities use finite pieces of the array.

The grasshopper construction and its qualitative existence proof
are Theorem 3 of M. Dębski, J. Grytczuk, P. Naroski, B. Pawlik,
J. Przybyło and M. Śleszyńska-Nowak, Finite and infinite barrycades,
https://arxiv.org/abs/2609.18476 . Bartłomiej Pawlik entered
https://oeis.org/A399898 . Sean A. Irvine's OEIS table lists 5,000
missed sums. The registry statement was contributed by @romechenko
in #83521. Infinitely many missed sums remain conjectural.
-/

namespace ParallelA399898

open OMA.S_oeis_a399898 Finset Filter
open scoped Topology Classical

set_option maxHeartbeats 2000000 in
theorem grasshopper_facts :
    (∃! g : ℕ → ℕ → ℕ, IsConstruction g) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r : ℕ, (∀ i : ℕ,0 < g r i) ∧ Function.Injective (g r) ∧
        ∀ m : ℕ,0 < m → ∃ j < 2*m,g r j=m)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r S L : ℕ, ((Icc 1 L).filter (fun x =>
        ∃ c : ℕ,0 < c ∧ sumPrefix g r c=S+x)).card ≤ 1+(2*L).sqrt)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r i : ℕ,g r i ≤ i+8*(r+1)*(i.sqrt+1+2*(r+1)))) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r c : ℕ, c*(c+1) ≤ 2*sumPrefix g r c ∧
        2*sumPrefix g r c ≤ c*(c-1)+16*c*(r+1)*(c.sqrt+1+2*(r+1)))) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ b : ℕ,g 0 (2*b)=2*b+2 ∧ g 0 (2*b+1)=2*b+1)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r : ℕ,g r 1=1 ∧ 2*r+2 ≤ g r 0 ∧ g r 0+2 ≤ g (r+1) 0)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ s : ℕ, (∀ r c : ℕ,0 < c → sumPrefix g r c≠s) ↔
        ∀ r ≤ s/2,∀ c ≤ (2*s).sqrt,0 < c → sumPrefix g r c≠s)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ s : ℕ,2 ≤ s → (0 < s ∧ ∀ r c : ℕ, 0 < c → sumPrefix g r c≠s) → ∃ r c : ℕ,3 ≤ c ∧ sumPrefix g r c=s+1)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r c : ℕ,0 < c → sumPrefix g r c≠6)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ R : ℕ, ((Ico 1 (g R 0)).filter (fun s => (0 < s ∧ ∀ r c : ℕ, 0 < c → sumPrefix g r c≠s))).card
        +2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card%2)+1=g R 0)) ∧
    (∀ g : ℕ → ℕ → ℕ, IsConstruction g → ((type_of% @OMA.S_oeis_a399898.main) ↔ ∀ B : ℕ, ∃ R : ℕ,
        2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card%2)+B < g R 0)) ∧
    ((∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ᶠ R : ℕ in atTop, 2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+R ≤ g R 0) → (∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ B : ℕ,∃ R : ℕ,B ≤ R-(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card%2)) → (type_of% @OMA.S_oeis_a399898.main)) := by
  classical
  let pref (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, f j

  let sums (f : ℕ → ℕ) : Set ℕ := {y | ∃ c : ℕ, 0<c ∧ pref f c=y}

  let sparse (F : Set ℕ) (r : ℕ) : Prop :=
    ∀ S L : ℕ, ((Icc 1 L).filter (fun x => S+x∈F)).card ≤ r*(1+(2*L).sqrt)

  let budget (r c : ℕ) : ℕ := c+8*(r+1)*((c.sqrt+1)+2*(r+1))

  have positive_sum (s : Finset ℕ) (pos : ∀ v∈s, 0<v) :
      s.card*(s.card+1) ≤ 2*s.sum id := by
    induction s using Finset.strongInductionOn
    rename_i s ih
    by_cases h : s.Nonempty
    · let t := s.max' h
      have ht : t∈s := max'_mem _ _
      have bound : s.card ≤ t := by
        have sub : s ⊆ Icc 1 t := fun x hx => mem_Icc.mpr ⟨pos x hx,le_max' _ _ hx⟩
        simpa using card_le_card sub
      have small := ih (s.erase t) (erase_ssubset ht) (fun x hx => pos x (mem_of_mem_erase hx))
      have card := card_erase_add_one ht
      have tot := Finset.add_sum_erase s id ht
      change t + (s.erase t).sum id=s.sum id at tot
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

  have pref_strict {f : ℕ → ℕ} (pos : ∀ i, 0<f i) : StrictMono (pref f) := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (show pref f i < pref f i+f i by have := pos i;omega).trans_eq (sum_range_succ f i).symm

  have gap_lower {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 0<f i)
      (i j : ℕ) (h : i≤j) :
      (j-i)*(j-i+1)+2*pref f i ≤ 2*pref f j := by
    let s := (Ico i j).image f
    have lo := positive_sum s (fun x hx => by obtain ⟨k,_,rfl⟩:=mem_image.mp hx;exact pos k)
    have cc : s.card=j-i := by rw [Finset.card_image_of_injective _ inj,Nat.card_Ico]
    have ss : s.sum id = ∑ k∈Ico i j,f k := by
      exact sum_image (fun _ _ _ _ e => inj e)
    rw [cc,ss] at lo
    have he : pref f i+(∑ k∈Ico i j,f k)=pref f j := sum_range_add_sum_Ico _ h
    omega

  have sparse_row {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 0<f i) :
      sparse (sums f) 1 := by
    classical
    intro S L
    let t := (Icc 1 L).filter (fun x => S+x∈sums f)
    change t.card ≤ 1*(1+(2*L).sqrt)
    by_cases h : t.Nonempty
    · let a:=t.min' h
      let b:=t.max' h
      have amin : a∈t := min'_mem _ _
      have bmax : b∈t := max'_mem _ _
      obtain ⟨i,_,hi⟩ := (mem_filter.mp amin).2
      obtain ⟨j,_,hj⟩ := (mem_filter.mp bmax).2
      have ab : a≤b := min'_le _ _ bmax
      have strict := pref_strict pos
      have ij : i≤j := strict.le_iff_le.mp (by omega)
      have lo := gap_lower inj pos i j ij
      have high := (mem_Icc.mp (mem_filter.mp bmax).1).2
      have dist : j-i ≤ (2*L).sqrt := Nat.le_sqrt.mpr (by nlinarith)
      have sub : (t.image (fun x => S+x)) ⊆ (Icc i j).image (pref f) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        obtain ⟨c,_,hc⟩ := (mem_filter.mp hx).2
        have ax : a≤x := min'_le _ _ hx
        have xb : x≤b := le_max' _ _ hx
        exact mem_image.mpr ⟨c,mem_Icc.mpr ⟨strict.le_iff_le.mp (by omega),strict.le_iff_le.mp (by omega)⟩,hc⟩
      have count := (card_le_card sub).trans (card_image_le)
      rw [card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),Nat.card_Icc] at count
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

  have sparse_union {F G : Set ℕ} {r t : ℕ} (hF : sparse F r) (hG : sparse G t) :
      sparse (F∪G) (r+t) := by
    classical
    intro S L
    let A := (Icc 1 L).filter fun x => S+x∈F
    let B := (Icc 1 L).filter fun x => S+x∈G
    refine (card_le_card (t:=A∪B) ?_).trans ?_
    · intro x hx
      simp only [mem_filter,Set.mem_union] at hx
      obtain ⟨hx,hf|hg⟩ := hx
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,hg⟩)
    · calc
        (A∪B).card ≤ A.card+B.card := card_union_le _ _
        _ ≤ r*(1+(2*L).sqrt)+t*(1+(2*L).sqrt) := Nat.add_le_add (hF S L) (hG S L)
        _ = _ := (Nat.add_mul ..).symm

  have budget_room (r c : ℕ) :
      c+1+2*r*(1+(2*budget r c).sqrt) < budget r c := by
    have t := Nat.lt_succ_sqrt c
    have root : (2*budget r c).sqrt ≤ 2*(c.sqrt+1)+8*(r+1) := by
      apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      dsimp only [budget]
      nlinarith
    have hh := Nat.mul_le_mul_left (2*r) (Nat.succ_le_succ root)
    dsimp only [budget] at *
    nlinarith

  let mex (l : List ℕ) : ℕ := sInf {x : ℕ | 0<x ∧ x∉l}

  let eligible (F : Set ℕ) (l : List ℕ) (x : ℕ) : Prop :=
    0<x ∧ x∉l ∧ x≠mex l ∧ l.sum+x∉F ∧ l.sum+mex l+x∉F

  let chooseHelp (F : Set ℕ) (l : List ℕ) : ℕ := sInf {x : ℕ | eligible F l x}

  let stage (F : Set ℕ) (b : ℕ) : List ℕ :=
    Nat.rec [] (fun _ l => l++[chooseHelp F l,mex l]) b

  let rowFor (F : Set ℕ) (j : ℕ) : ℕ := ((stage F (j/2+1))[j]?).getD 0

  have mex_spec (l : List ℕ) : IsLeast {x : ℕ | 0<x ∧ x∉l} (mex l) := by
    have no : l.toFinset.sup id+1 ∉ l := by
      intro h
      have hh := le_sup (f:=id) (List.mem_toFinset.mpr h)
      change l.toFinset.sup id+1 ≤ l.toFinset.sup id at hh
      omega
    exact isLeast_csInf ⟨l.toFinset.sup id+1,by omega,no⟩

  have mex_bound (l : List ℕ) : mex l ≤ l.length+1 := by
    by_contra! h
    have sub : Icc 1 (l.length+1) ⊆ l.toFinset := by
      intro x hx
      by_contra! fail
      have m := (mex_spec l).2 (show x∈{x : ℕ | 0<x ∧ x∉l} from
        ⟨(mem_Icc.mp hx).1,by simpa using fail⟩)
      have hh := (mem_Icc.mp hx).2
      omega
    have count := (card_le_card sub).trans (List.toFinset_card_le _)
    simp at count

  have help_spec {F : Set ℕ} {r : ℕ} (hF : sparse F r) (l : List ℕ) :
      IsLeast {x | eligible F l x} (chooseHelp F l) ∧ chooseHelp F l ≤ budget r l.length := by
    classical
    let L := budget r l.length
    let A := (Icc 1 L).filter fun x => l.sum+x∈F
    let B := (Icc 1 L).filter fun x => l.sum+mex l+x∈F
    let D := insert (mex l) l.toFinset ∪ (A∪B)
    have ac : A.card ≤ r*(1+(2*L).sqrt) := hF _ _
    have bc : B.card ≤ r*(1+(2*L).sqrt) := hF _ _
    have cnt1 := (card_union_le (insert (mex l) l.toFinset) (A∪B))
    have cnt2 := card_union_le A B
    have cnt3 := Finset.card_insert_le (mex l) l.toFinset
    have cnt4 := List.toFinset_card_le (l:=l)
    have cap : D.card<L := by
      have room := budget_room r l.length
      change l.length+1+2*r*(1+(2*L).sqrt)<L at room
      change (insert (mex l) l.toFinset ∪ (A∪B)).card<L
      rw [Nat.mul_assoc 2] at room
      omega
    obtain ⟨x,hx,notin⟩ : ∃ x∈Icc 1 L,x∉D := by
      by_contra! h
      have := card_le_card h
      simpa using (not_le_of_gt cap (by simpa using this))
    have ok : eligible F l x := by
      have hn : x ≠ mex l ∧ x∉l ∧ x∉A ∧ x∉B := by
        simpa [D,not_or,and_assoc] using notin
      refine ⟨(mem_Icc.mp hx).1,hn.2.1,hn.1,?_,?_⟩
      · intro hit
        exact hn.2.2.1 (mem_filter.mpr ⟨hx,hit⟩)
      · intro hit
        exact hn.2.2.2 (mem_filter.mpr ⟨hx,hit⟩)
    have least : IsLeast {x | eligible F l x} (chooseHelp F l) := isLeast_csInf ⟨x,ok⟩
    exact ⟨least,(least.2 ok).trans (mem_Icc.mp hx).2⟩

  have len_stage (F : Set ℕ) (b : ℕ) : (stage F b).length=2*b := by
    induction b with
    | zero => rfl
    | succ b ih => change ((stage F b)++[_,_]).length=_;simp [ih];omega

  have values (F : Set ℕ) (b : ℕ) :
      rowFor F (2*b)=chooseHelp F (stage F b) ∧ rowFor F (2*b+1)=mex (stage F b) := by
    have e : (2*b+1)/2=b := by omega
    simp only [rowFor,Nat.mul_div_cancel_left _ (by decide : 0<2),e]
    change (((stage F b)++[_,_])[2*b]?).getD 0=_ ∧ (((stage F b)++[_,_])[2*b+1]?).getD 0=_
    rw [List.getElem?_append_right (by rw [len_stage]),List.getElem?_append_right (by rw [len_stage];omega)]
    simp [len_stage]
    exact ⟨rfl,rfl⟩

  have stage_add (F : Set ℕ) (b : ℕ) :
      stage F (b+1)=stage F b++[rowFor F (2*b),rowFor F (2*b+1)] := by
    rw [(values F b).1,(values F b).2]

  have list_stage (F : Set ℕ) (b : ℕ) :
      (List.range (2*b)).map (rowFor F)=stage F b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [stage_add,show 2*(b+1)=2*b+1+1 by omega,List.range_succ,List.map_append,
        List.range_succ,List.map_append,ih]
      simp [List.append_assoc]

  have mem_stage (F : Set ℕ) (b x : ℕ) :
      x∈stage F b ↔ ∃ j<2*b,rowFor F j=x := by
    rw [←list_stage]
    simp

  have sum_stage (F : Set ℕ) (b : ℕ) : (stage F b).sum=pref (rowFor F) (2*b) := by
    rw [←list_stage]
    generalize 2*b=n
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.range_succ,pref,sum_range_succ] using congrArg (fun z : ℕ => z+rowFor F n) ih

  have built_pos_inj {F : Set ℕ} {r : ℕ} (hF : sparse F r) :
      (∀ i,0<rowFor F i) ∧ Function.Injective (rowFor F) := by
    have pair (b : ℕ) := (help_spec hF (stage F b)).1.1
    have target (b : ℕ) := (mex_spec (stage F b)).1
    constructor
    · intro i
      obtain ⟨b,rfl|rfl⟩ : ∃b, i=2*b ∨ i=2*b+1 := ⟨i/2,by omega⟩
      · rw [(values F b).1]
        exact (pair b).1
      · rw [(values F b).2]
        exact (target b).1
    · have no (i j : ℕ) (lt : i<j) : rowFor F i ≠ rowFor F j := by
        intro eq
        obtain ⟨b,rfl|rfl⟩ : ∃b, j=2*b ∨ j=2*b+1 := ⟨j/2,by omega⟩
        · rw [(values F b).1] at eq
          exact (pair b).2.1 ((mem_stage _ _ _).mpr ⟨i,lt,eq⟩)
        · rw [(values F b).2] at eq
          rcases lt_or_eq_of_le (by omega : i ≤ 2*b) with h|rfl
          · exact (target b).2 ((mem_stage _ _ _).mpr ⟨i,h,eq⟩)
          · exact (pair b).2.2.1 ((values F b).1.symm.trans eq)
      intro i j eq
      rcases lt_trichotomy i j with h|h|h
      · exact (no _ _ h eq).elim
      · exact h
      · exact (no _ _ h eq.symm).elim

  let blocked (r : ℕ) : Set ℕ := Nat.rec ∅ (fun _ F => F∪sums (rowFor F)) r

  let canon (r : ℕ) : ℕ → ℕ := rowFor (blocked r)

  have good (r : ℕ) : sparse (blocked r) r := by
    induction r with
    | zero => intro S L;simp [blocked]
    | succ r ih =>
      obtain ⟨pos,inj⟩:=built_pos_inj ih
      exact sparse_union ih (sparse_row inj pos)

  have forbidden (r v : ℕ) : v∈blocked r ↔ ∃ i < r, ∃ c : ℕ, 0 < c ∧ sumPrefix canon i c=v := by
    induction r with
    | zero => simp [blocked]
    | succ r ih =>
      change (v∈blocked r ∨ ∃ c : ℕ, 0 < c ∧ sumPrefix canon r c=v) ↔ _
      rw [ih]
      constructor
      · rintro (⟨i,hi,h⟩|h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨r,by omega,h⟩
      · rintro ⟨i,hi,h⟩
        rcases lt_or_eq_of_le (by omega : i≤r) with lt|rfl
        · exact Or.inl ⟨_,lt,h⟩
        · exact Or.inr h

  have available (r v : ℕ) : Available canon r v ↔ v∉blocked r := by
    rw [forbidden]
    simp only [not_exists,not_and]
    rfl

  have construct : IsConstruction canon := by
    intro r b
    let F := blocked r
    let l := stage F b
    have fr (x : ℕ) : Fresh (canon r) (2*b) x ↔ 0 < x ∧ x∉l := by
      simp only [Fresh,l,mem_stage,not_exists,not_and,canon,F]
    have sum : sumPrefix canon r (2*b)=l.sum := (sum_stage F b).symm
    have eh (x : ℕ) : Helper canon r (2*b) (mex l) x ↔ eligible F l x := by
      simp only [Helper,fr,available,sum,eligible,F]
      rw [show l.sum+x+mex l=l.sum+mex l+x by omega]
      tauto
    have mx := mex_spec l
    have hs := (help_spec (good r) l).1
    refine ⟨mex l,⟨(fr _).mpr mx.1,fun x hx => mx.2 ((fr _).mp hx)⟩,?_,(values F b).2⟩
    change IsLeast _ (rowFor F (2*b))
    rw [(values F b).1]
    exact ⟨(eh _).mpr hs.1,fun x hx => hs.2 ((eh _).mp hx)⟩

  have increasing_mex {F : Set ℕ} : StrictMono (fun b => mex (stage F b)) := by
    apply strictMono_nat_of_lt_succ
    intro b
    have next := (mex_spec (stage F (b+1))).1
    have no : mex (stage F (b+1)) ∉ stage F b := fun h =>
      next.2 (show _∈stage F b++[chooseHelp F (stage F b),mex (stage F b)] from List.mem_append_left _ h)
    have le := (mex_spec (stage F b)).2 (show _∈{x : ℕ | 0 < x ∧ x∉stage F b} from ⟨next.1,no⟩)
    apply lt_of_le_of_ne le
    intro eq
    apply next.2
    rw [←eq,stage_add]
    simp [(values F b).2]

  have term_by (r m : ℕ) (hm : 0 < m) : ∃ j < 2*m,canon r j=m := by
    let F := blocked r
    refine (mem_stage F m m).mp ?_
    by_contra h
    have all : ∀ n : ℕ,n  <  mex (stage F n) := by
      intro n
      induction n with
      | zero => exact (mex_spec _).1.1
      | succ n ih =>
        have lt := (increasing_mex (F:=F)) (Nat.lt_succ_self n)
        change mex (stage F n) < mex (stage F (n+1)) at lt
        omega
    have lo := all m
    exact (not_le_of_gt lo) ((mex_spec _).2 (show _∈{x : ℕ | 0 < x ∧ x∉stage F m} from ⟨hm,h⟩))

  have term_bound (r i : ℕ) : canon r i ≤ budget r i := by
    obtain ⟨b,rfl|rfl⟩ : ∃ b, i=2*b ∨ i=2*b+1 := ⟨i/2,by omega⟩
    · change rowFor (blocked r) (2*b) ≤ _
      rw [(values _ _).1]
      simpa only [len_stage] using (help_spec (good r) (stage (blocked r) b)).2
    · change rowFor (blocked r) (2*b+1) ≤ _
      rw [(values _ _).2]
      have h := mex_bound (stage (blocked r) b)
      rw [len_stage] at h
      dsimp only [budget]
      omega

  have prefix_bounds (r c : ℕ) :
      c*(c+1) ≤ 2*sumPrefix canon r c ∧
      2*sumPrefix canon r c ≤ c*(c-1)+16*c*(r+1)*(c.sqrt+1+2*(r+1)) := by
    obtain ⟨pos,inj⟩ := built_pos_inj (good r)
    have low := gap_lower inj pos 0 c (by omega)
    refine ⟨by simpa [pref,sumPrefix,canon] using low,?_⟩
    let K := 8*(r+1)*(c.sqrt+1+2*(r+1))
    have h : (∑ i∈range c,canon r i) ≤ ∑ i∈range c,(i+K) := by
      apply sum_le_sum
      intro i hi
      have sqrt := Nat.sqrt_le_sqrt ((mem_range.mp hi).le)
      have hi := term_bound r i
      dsimp only [budget] at hi
      exact hi.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (by omega : i.sqrt+1+2*(r+1) ≤ c.sqrt+1+2*(r+1))) _)
    rw [sum_add_distrib,sum_const,card_range,Nat.nsmul_eq_mul] at h
    have he := Finset.sum_range_id_mul_two c
    change 2*(∑ i∈range c,canon r i) ≤ _
    dsimp only [K] at h
    nlinarith

  have unique (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) : g=canon := by
    funext r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have av (v : ℕ) : Available g r v ↔ Available canon r v := by
        have eq : ∀ i  <  r, ∀ c, sumPrefix g i c=sumPrefix canon i c := by
          intro i hi c
          simp only [sumPrefix,ih i hi]
        simp only [Available]
        constructor <;> intro h i hi c hc
        · rw [←eq i hi c];exact h i hi c hc
        · rw [eq i hi c];exact h i hi c hc
      have block : ∀ b : ℕ, ∀ i  <  2*b,g r i=canon r i := by
        intro b
        induction b with
        | zero => simp
        | succ b ib =>
          have fr (x : ℕ) : Fresh (g r) (2*b) x ↔ Fresh (canon r) (2*b) x := by
            simp only [Fresh]
            constructor <;> rintro ⟨pos,hh⟩ <;> refine ⟨pos,?_⟩ <;> intro i hi
            · rw [←ib i hi];exact hh i hi
            · rw [ib i hi];exact hh i hi
          obtain ⟨k,hk,hh,endg⟩ := hg r b
          obtain ⟨k',hk',hh',endc⟩ := construct r b
          have eqk := le_antisymm (hk.2 ((fr _).mpr hk'.1)) (hk'.2 ((fr _).mp hk.1))
          rw [←eqk] at hh' endc
          have sum : sumPrefix g r (2*b)=sumPrefix canon r (2*b) :=
            sum_congr rfl (fun j hj => ib j (mem_range.mp hj))
          have he (x : ℕ) : Helper g r (2*b) k x ↔ Helper canon r (2*b) k x := by
            simp only [Helper,fr,sum,av]
          have eqh := le_antisymm (hh.2 ((he _).mpr hh'.1)) (hh'.2 ((he _).mp hh.1))
          intro i hi
          rcases lt_or_ge i (2*b) with lo|lo
          · exact ib i lo
          · rcases (by omega : i=2*b ∨ i=2*b+1) with rfl|rfl
            · exact eqh
            · exact endg.trans endc.symm
      funext i
      exact block (i+1) i (by omega)

  have target_one (r : ℕ) : canon r 1=1 := by
    obtain ⟨k,m,_,e⟩ := construct r 0
    have h1 := m.2 (show Fresh (canon r) (2*0) 1 from ⟨by decide,by simp⟩)
    have hpos := m.1.1
    simpa using (e.trans (by omega : k=1))

  have head_spec (r : ℕ) :
      IsLeast {x : ℕ | 2 ≤ x ∧ x∉blocked r ∧ x+1∉blocked r} (canon r 0) := by
    obtain ⟨k,_,hh,ek⟩ := construct r 0
    have k1 : k=1 := by simpa [target_one] using ek.symm
    rw [k1] at hh
    have cut (x:ℕ) : Helper canon r 0 1 x ↔ 2 ≤ x ∧ x∉blocked r ∧ x+1∉blocked r := by
      constructor
      · rintro ⟨⟨pos,_⟩,ne,u,v⟩
        refine ⟨by omega,(available _ _).mp ?_,(available _ _).mp ?_⟩
        · simpa [sumPrefix] using u
        · simpa [sumPrefix] using v
      · rintro ⟨lo,u,v⟩
        refine ⟨⟨by omega,by simp⟩,by omega,?_,?_⟩
        · simpa [sumPrefix] using (available _ _).mpr u
        · simpa [sumPrefix] using (available _ _).mpr v
    exact ⟨(cut _).mp hh.1,fun _ hx => hh.2 ((cut _).mpr hx)⟩

  have pair_forbidden (r : ℕ) : canon r 0∈blocked (r+1) ∧ canon r 0+1∈blocked (r+1) := by
    have h1 : sumPrefix canon r 1=canon r 0 := by simp [sumPrefix]
    have h2 : sumPrefix canon r 2=canon r 0+1 := by simp [sumPrefix,sum_range_succ,target_one]
    exact ⟨(forbidden (r+1) (canon r 0)).mpr ⟨r,by omega,1,by omega,h1⟩,
      (forbidden (r+1) (canon r 0+1)).mpr ⟨r,by omega,2,by omega,h2⟩⟩

  have head_gap (r : ℕ) : canon r 0+2  ≤  canon (r+1) 0 := by
    have hs := (head_spec (r+1)).1
    have subset : blocked r ⊆ blocked (r+1) := fun _ h => Or.inl h
    have lo := (head_spec r).2 (show _∈{x : ℕ | 2 ≤ x ∧ x∉blocked r ∧ x+1∉blocked r} from
      ⟨hs.1,fun h => hs.2.1 (subset h),fun h => hs.2.2 (subset h)⟩)
    obtain ⟨a,b⟩ := pair_forbidden r
    by_contra! small
    rcases (by omega : canon (r+1) 0=canon r 0 ∨ canon (r+1) 0=canon r 0+1) with e|e
    · exact hs.2.1 (e ▸ a)
    · exact hs.2.1 (e ▸ b)

  have head_lower (r : ℕ) : 2*r+2  ≤  canon r 0 := by
    induction r with
    | zero => exact (head_spec 0).1.1
    | succ r ih => have := head_gap r;omega

  have sum_mono (r : ℕ) : StrictMono (sumPrefix canon r) := pref_strict (built_pos_inj (good r)).1

  have min_possum (r c : ℕ) (hc : 0  <  c) : canon r 0  ≤  sumPrefix canon r c := by
    have mono := (sum_mono r).monotone (show 1 ≤ c by omega)
    simpa [show sumPrefix canon r 1=canon r 0 by simp [sumPrefix]] using mono

  have finite_test (s : ℕ) :
      (∀ r c : ℕ, 0  <  c → sumPrefix canon r c≠s) ↔
      ∀ r  ≤  s/2, ∀ c  ≤  (2*s).sqrt, 0  <  c → sumPrefix canon r c≠s := by
    constructor
    · exact fun h r _ c _ hc => h r c hc
    · intro small r c hc hit
      have upper := min_possum r c hc
      have head := head_lower r
      have cmin := (prefix_bounds r c).1
      rw [hit] at cmin
      have cap : c ≤ (2*s).sqrt := Nat.le_sqrt.mpr (by nlinarith)
      exact small r (by omega) c cap hc hit

  have no_adjacent (s : ℕ) (h : 2 ≤ s) :
      (∃r c : ℕ, 0 < c ∧ sumPrefix canon r c=s) ∨
        (∃r c : ℕ, 0 < c ∧ sumPrefix canon r c=s+1) := by
    let r := s
    by_contra! none
    have no1 : s∉blocked r := by
      rintro x
      obtain ⟨i,_,c,hc,he⟩ := (forbidden _ _).mp x
      exact none.1 i c hc he
    have no2 : s+1∉blocked r := by
      rintro x
      obtain ⟨i,_,c,hc,he⟩ := (forbidden _ _).mp x
      exact none.2 i c hc he
    have lo := (head_spec r).2 (show s∈{x : ℕ | 2 ≤ x ∧ x∉blocked r ∧ x+1∉blocked r} from ⟨h,no1,no2⟩)
    have hi := head_lower r
    dsimp only [r] at *
    omega

  let visits (g : ℕ → ℕ → ℕ) (i H : ℕ) : Finset ℕ :=
    (Ico 1 H).filter (fun s => ∃ c∈Icc 1 H, sumPrefix g i c=s)

  let paired (g : ℕ → ℕ → ℕ) (R : ℕ) : ℕ :=
    ∑ i∈range R, (visits g i (g R 0)).card/2

  let unmatched (g : ℕ → ℕ → ℕ) (R : ℕ) : ℕ :=
    ∑ i∈range R, (visits g i (g R 0)).card%2

  let missed (s : ℕ) : Prop := 0 < s ∧ ∀ r c : ℕ, 0 < c → sumPrefix canon r c≠s

  have visits_eq (i H s : ℕ) :
      s∈visits canon i H ↔ s∈Ico 1 H ∧ s∈sums (canon i) := by
    simp only [visits,Finset.mem_filter]
    constructor
    · rintro ⟨h,⟨c,hc,he⟩⟩
      exact ⟨h,c,(mem_Icc.mp hc).1,he⟩
    · rintro ⟨h,⟨c,hc,he⟩⟩
      have lo := (sum_mono i).id_le c
      change c ≤ pref (canon i) c at lo
      have cap := (mem_Ico.mp h).2
      exact ⟨h,c,mem_Icc.mpr ⟨hc,by omega⟩,he⟩

  have fresh_sum (r c : ℕ) (hc : 0 < c) : sumPrefix canon r c∉blocked r := by
    obtain ⟨b,z|z⟩ : ∃ b, c=2*b+1 ∨ c=2*b+2 := ⟨(c-1)/2,by omega⟩
    · obtain ⟨k,_,help,_⟩ := construct r b
      have hit := (available _ _).mp help.1.2.2.1
      simpa [z,sumPrefix,sum_range_succ] using hit
    · obtain ⟨k,_,help,endval⟩ := construct r b
      have hit := (available _ _).mp help.1.2.2.2
      simpa [z,show 2*b+2=2*b+1+1 by omega,sumPrefix,sum_range_succ,endval] using hit

  have hits_count (r H : ℕ) :
      (@Finset.filter ℕ (fun x : ℕ => x∈blocked r) (fun x => Classical.propDecidable _) (Ico 1 H)).card = ∑ i∈range r,(visits canon i H).card := by
    classical
    induction r with
    | zero => simp [blocked]
    | succ r ih =>
      let B := @Finset.filter ℕ (fun x : ℕ => x∈blocked r) (fun x => Classical.propDecidable _) (Ico 1 H)
      let P := visits canon r H
      have un : (@Finset.filter ℕ (fun x : ℕ => x∈blocked (r+1)) (fun x => Classical.propDecidable _) (Ico 1 H))=B∪P := by
        ext x
        simp only [mem_filter,mem_union,B,P,visits_eq]
        change (_ ∧ (_ ∨ _)) ↔ _
        tauto
      have dis : Disjoint B P := by
        apply disjoint_left.mpr
        intro x bx px
        obtain ⟨_,⟨c,hc,he⟩⟩ := (visits_eq _ _ _).mp px
        apply fresh_sum r c hc
        rw [show sumPrefix canon r c=x from he]
        exact ((@Finset.mem_filter ℕ (fun a : ℕ => a∈blocked r) (fun a => Classical.propDecidable _) (Ico 1 H) x).mp bx).2
      rw [un,card_union_of_disjoint dis,sum_range_succ]
      exact congrArg (fun z => z+(visits canon r H).card) ih

  have future_bound (R s : ℕ) (h : s < canon R 0) :
      s∈blocked R ↔ ∃ i c : ℕ, 0<c ∧ sumPrefix canon i c=s := by
    rw [forbidden]
    constructor
    · rintro ⟨i,_,c,le,eq⟩
      exact ⟨i,c,le,eq⟩
    · rintro ⟨i,c,le,eq⟩
      have mono : Monotone (fun r => canon r 0) :=
        monotone_nat_of_le_succ (fun r => (Nat.le_add_right _ 2).trans (head_gap r))
      refine ⟨i,?_,c,le,eq⟩
      by_contra! ge
      have b : canon R 0 ≤ canon i 0 := mono ge
      have v := min_possum i c le
      omega

  have frontier_count (R : ℕ) :
      ((Ico 1 (canon R 0)).filter missed).card+2*paired canon R+unmatched canon R+1=canon R 0 := by
    classical
    let h := canon R 0
    let S := Ico 1 h
    have comp : S.filter missed = @Finset.filter ℕ (fun x : ℕ => x∉blocked R) (fun x => Classical.propDecidable _) S := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨xs,pos,no⟩
        refine ⟨xs,fun hit => ?_⟩
        obtain ⟨i,c,hc,eq⟩ := (future_bound R x (mem_Ico.mp xs).2).mp hit
        exact no i c hc eq
      · rintro ⟨xs,no⟩
        exact ⟨xs,(mem_Ico.mp xs).1,fun i c hc eq => no ((future_bound R x (mem_Ico.mp xs).2).mpr ⟨i,c,hc,eq⟩)⟩
    have cover := @Finset.card_filter_add_card_filter_not ℕ S (fun x : ℕ => x∈blocked R) (fun x => Classical.propDecidable _) (fun x => Classical.propDecidable _)
    have ha := hits_count R h
    have split : 2*paired canon R+unmatched canon R = ∑ i∈range R,(visits canon i h).card := by
      dsimp only [paired,unmatched]
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      dsimp only [h]
      omega
    have pos : 1≤h := (head_lower R).trans' (by omega)
    change (S.filter missed).card+2*paired canon R+unmatched canon R+1=h
    rw [comp]
    change (@Finset.filter ℕ (fun x : ℕ => x∈blocked R) (fun x => Classical.propDecidable _) S).card= _ at ha
    change (@Finset.filter ℕ (fun x : ℕ => x∈blocked R) (fun x => Classical.propDecidable _) S).card+(@Finset.filter ℕ (fun x : ℕ => x∉blocked R) (fun x => Classical.propDecidable _) S).card=S.card at cover
    have card : S.card=h-1 := Nat.card_Ico ..
    omega

  have count_implies
      (growth : ∀ᶠ R : ℕ in atTop, 2*paired canon R+R ≤ canon R 0)
      (lag : ∀ B : ℕ,∃ R : ℕ,B ≤ R-unmatched canon R) : {s | missed s}.Infinite := by
    classical
    by_contra finite
    have hf : {s : ℕ | missed s}.Finite := by simpa using finite
    obtain ⟨K,hK⟩ := eventually_atTop.mp growth
    obtain ⟨R,hR⟩ := lag (K+hf.toFinset.card+2)
    have large : K≤R := by omega
    have go := hK R large
    have count := frontier_count R
    have sub : (Ico 1 (canon R 0)).filter missed ⊆ hf.toFinset := by
      intro x hx
      exact hf.mem_toFinset.mpr (mem_filter.mp hx).2
    have cap := card_le_card sub
    omega

  have successor_internal (s : ℕ) (hs : 2 ≤ s) (absent : missed s) :
      ∃ r c : ℕ, 3 ≤ c ∧ sumPrefix canon r c=s+1 := by
    obtain prior | after := no_adjacent s hs
    · obtain ⟨r,c,hc,hit⟩ := prior
      exact (absent.2 r c hc hit).elim
    obtain ⟨r,c,hc,seen⟩ := after
    refine ⟨r,c,?_,seen⟩
    by_contra! small
    rcases (by omega : c=1 ∨ c=2) with rfl|rfl
    · have head : canon r 0=s+1 := by simpa [sumPrefix] using seen
      have clean : s∉blocked r := by
        intro z
        obtain ⟨i,_,j,hj,hit⟩ := (forbidden r s).mp z
        exact absent.2 i j hj hit
      have next : s+1∉blocked r := head ▸ (head_spec r).1.2.1
      have least := (head_spec r).2 (show s∈{x : ℕ | 2 ≤ x ∧ x∉blocked r ∧ x+1∉blocked r} from ⟨hs,clean,next⟩)
      omega
    · have head : canon r 0=s := by simpa [sumPrefix,sum_range_succ,target_one] using seen
      exact absent.2 r 1 (by omega) (by simpa [sumPrefix] using head)

  have registry_iff :
      (type_of% @OMA.S_oeis_a399898.main) ↔ ∀ B : ℕ,∃ R : ℕ,
        2*paired canon R+unmatched canon R+B < canon R 0 := by
    classical
    constructor
    · rintro ⟨g,hg,inf⟩ B
      rw [unique g hg] at inf
      change {s | missed s}.Infinite at inf
      obtain ⟨t,sub,cnt⟩ := inf.exists_subset_card_eq B
      let R:=t.sup id+1
      have inc : t ⊆ (Ico 1 (canon R 0)).filter missed := by
        intro x hx
        have mx := le_sup (f:=id) hx
        change x ≤ t.sup id at mx
        have absent : missed x := sub hx
        have hh := head_lower R
        have eqR : t.sup id+1=R := rfl
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨absent.1,by omega⟩,absent⟩
      have cap := card_le_card inc
      have count := frontier_count R
      exact ⟨R,by omega⟩
    · intro many
      refine ⟨canon,construct,?_⟩
      change {s | missed s}.Infinite
      by_contra finite
      have hf : {s | missed s}.Finite := by simpa using finite
      obtain ⟨R,hR⟩ := many (hf.toFinset.card+1)
      have cap : ((Ico 1 (canon R 0)).filter missed).card ≤ hf.toFinset.card :=
        card_le_card (fun _ hx => hf.mem_toFinset.mpr (mem_filter.mp hx).2)
      have count := frontier_count R
      omega

  have first_pairs (b : ℕ) : canon 0 (2*b)=2*b+2 ∧ canon 0 (2*b+1)=2*b+1 := by
    have step (t : ℕ) (used : ∀ x : ℕ,(∃ j < 2*t,canon 0 j=x) ↔ 0 < x ∧ x ≤ 2*t) :
        canon 0 (2*t)=2*t+2 ∧ canon 0 (2*t+1)=2*t+1 := by
      obtain ⟨k,m,h,e⟩ := construct 0 t
      have fr (x : ℕ) : Fresh (canon 0) (2*t) x ↔ 2*t < x := by
        constructor
        · rintro ⟨pos,no⟩
          by_contra! le
          obtain ⟨j,jlt,eq⟩ := (used x).mpr ⟨pos,le⟩
          exact no j jlt eq
        · intro lt
          refine ⟨by omega,fun j jl eq => ?_⟩
          have := ((used x).mp ⟨j,jl,eq⟩).2
          omega
      have mink := m.2 ((fr _).mpr (Nat.lt_succ_self _))
      have lowk := (fr k).mp m.1
      have eq : k=2*t+1 := by omega
      have ok : Helper canon 0 (2*t) k (2*t+2) :=
        ⟨(fr _).mpr (by omega),by omega,by simp [Available],by simp [Available]⟩
      have top := h.2 ok
      have low := (fr _).mp h.1.1
      have diff := h.1.2.1
      exact ⟨by omega,by omega⟩
    have all : ∀ t x : ℕ,(∃ j < 2*t,canon 0 j=x) ↔ 0 < x ∧ x ≤ 2*t := by
      intro t
      induction t with
      | zero => intro x;simp;omega
      | succ t ih =>
        intro x
        obtain ⟨a,z⟩ := step t ih
        constructor
        · rintro ⟨j,hj,eq⟩
          rcases lt_or_ge j (2*t) with low|high
          · have := (ih x).mp ⟨j,low,eq⟩;omega
          · rcases (by omega : j=2*t ∨ j=2*t+1) with rfl|rfl <;> omega
        · rintro ⟨pos,top⟩
          by_cases low : x ≤ 2*t
          · obtain ⟨j,hj,he⟩ := (ih x).mpr ⟨pos,low⟩
            exact ⟨j,by omega,he⟩
          · rcases (by omega : x=2*t+1 ∨ x=2*t+2) with rfl|rfl
            · exact ⟨_,by omega,z⟩
            · exact ⟨_,by omega,a⟩
    exact step b (all b)

  have six_missed : missed 6 := by
    have a := first_pairs 0
    have b := first_pairs 1
    have v0 : canon 0 0=2 := a.1
    have v1 : canon 0 1=1 := a.2
    have v2 : canon 0 2=4 := b.1
    have t1 : sumPrefix canon 0 1=2 := by simp [sumPrefix,v0]
    have t2 : sumPrefix canon 0 2=3 := by simp [sumPrefix,sum_range_succ,v0,v1]
    have t3 : sumPrefix canon 0 3=7 := by simp [sumPrefix,sum_range_succ,v0,v1,v2]
    have jump (c : ℕ) (hc : 0 < c) : sumPrefix canon 0 c=2 ∨ sumPrefix canon 0 c=3 ∨ 7 ≤ sumPrefix canon 0 c := by
      by_cases h : 3 ≤ c
      · exact Or.inr (Or.inr (t3 ▸ (sum_mono 0).monotone h))
      · interval_cases c <;> omega
    have four : canon 1 0=4 := by
      have prev (y : ℕ) (h4:4 ≤ y) (hy:y ≤ 5) : y∉blocked 1 := by
        intro hit
        obtain ⟨i,hi,c,hc,eq⟩ := (forbidden 1 y).mp hit
        have zi : i=0 := by omega
        subst i
        rcases jump c hc with j|j|j <;> omega
      have hi := (head_spec 1).2 (show 4∈{x : ℕ | 2 ≤ x ∧ x∉blocked 1 ∧ x+1∉blocked 1} from
        ⟨by decide,prev 4 (by decide) (by decide),prev 5 (by decide) (by decide)⟩)
      have lo := head_lower 1
      omega
    have s1 : sumPrefix canon 1 1=4 := by simp [sumPrefix,four]
    have s2 : sumPrefix canon 1 2=5 := by simp [sumPrefix,sum_range_succ,four,target_one]
    have v3 : 1 < canon 1 2 := by
      have neq := (built_pos_inj (good 1)).2.ne (by decide : (2:ℕ)≠1)
      change canon 1 2≠canon 1 1 at neq
      rw [target_one] at neq
      have pos := (built_pos_inj (good 1)).1 2
      change 0 < canon 1 2 at pos
      omega
    have s3 : 7 ≤ sumPrefix canon 1 3 := by
      change 7 ≤ (∑ i∈range (2+1),canon 1 i)
      rw [sum_range_succ]
      change 7 ≤ sumPrefix canon 1 2+canon 1 2
      omega
    have seven : 7∈blocked 2 := (forbidden 2 7).mpr ⟨0,by decide,3,by decide,t3⟩
    have late : 6 < canon 2 0 := by
      have lo := head_lower 2
      have hi := (head_spec 2).1.2.2
      by_contra! h
      have e : canon 2 0=6 := by omega
      rw [e] at hi
      exact hi seven
    refine ⟨by decide,?_⟩
    intro r c hc eq
    have hit := (future_bound 2 6 late).mpr ⟨r,c,hc,eq⟩
    obtain ⟨i,hi,j,hj,he⟩ := (forbidden 2 6).mp hit
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · rcases jump j hj with h|h|h <;> omega
    · by_cases h : 3 ≤ j
      · have old := (sum_mono 1).monotone h
        omega
      · interval_cases j <;> omega
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact ⟨canon,construct,unique⟩
  · intro g hg
    rw [unique g hg]
    exact fun r => ⟨(built_pos_inj (good r)).1,(built_pos_inj (good r)).2,term_by r⟩
  · intro g hg
    rw [unique g hg]
    exact fun r S L => by simpa only [one_mul,sums,canon,pref,sumPrefix,Set.mem_ofPred_eq] using (sparse_row (built_pos_inj (good r)).2 (built_pos_inj (good r)).1 S L)
  · intro g hg
    rw [unique g hg]
    exact term_bound
  · intro g hg
    rw [unique g hg]
    exact prefix_bounds
  · intro g hg
    rw [unique g hg]
    exact first_pairs
  · intro g hg
    rw [unique g hg]
    exact fun r => ⟨target_one r,head_lower r,head_gap r⟩
  · intro g hg
    rw [unique g hg]
    exact finite_test
  · intro g hg
    rw [unique g hg]
    exact successor_internal
  · intro g hg
    rw [unique g hg]
    exact six_missed.2
  · intro g hg
    rw [unique g hg]
    exact frontier_count
  · intro g hg
    rw [unique g hg]
    exact registry_iff
  · exact fun h1 h2 => ⟨canon,construct,count_implies (h1 canon construct) (h2 canon construct)⟩

theorem exists_unique : ∃! g : ℕ → ℕ → ℕ, IsConstruction g :=
  grasshopper_facts.1

theorem row_permutation : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r : ℕ, (∀ i : ℕ,0 < g r i) ∧ Function.Injective (g r) ∧
    ∀ m : ℕ,0 < m → ∃ j < 2*m,g r j=m) :=
  grasshopper_facts.2.1

theorem interval_sparsity : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r S L : ℕ, ((Icc 1 L).filter (fun x =>
    ∃ c : ℕ,0 < c ∧ sumPrefix g r c=S+x)).card ≤ 1+(2*L).sqrt) :=
  grasshopper_facts.2.2.1

theorem entry_bound : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r i : ℕ,g r i ≤ i+8*(r+1)*(i.sqrt+1+2*(r+1))) :=
  grasshopper_facts.2.2.2.1

theorem quadratic_prefix_bounds : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r c : ℕ, c*(c+1) ≤ 2*sumPrefix g r c ∧
    2*sumPrefix g r c ≤ c*(c-1)+16*c*(r+1)*(c.sqrt+1+2*(r+1))) :=
  grasshopper_facts.2.2.2.2.1

theorem first_pairs : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ b : ℕ,g 0 (2*b)=2*b+2 ∧ g 0 (2*b+1)=2*b+1) :=
  grasshopper_facts.2.2.2.2.2.1

theorem initial_pairs : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r : ℕ,g r 1=1 ∧ 2*r+2 ≤ g r 0 ∧ g r 0+2 ≤ g (r+1) 0) :=
  grasshopper_facts.2.2.2.2.2.2.1

theorem finite_miss_test : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ s : ℕ, (∀ r c : ℕ,0 < c → sumPrefix g r c≠s) ↔
    ∀ r ≤ s/2,∀ c ≤ (2*s).sqrt,0 < c → sumPrefix g r c≠s) :=
  grasshopper_facts.2.2.2.2.2.2.2.1

theorem missed_successor : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ s : ℕ,2 ≤ s → (0 < s ∧ ∀ r c : ℕ, 0 < c → sumPrefix g r c≠s) → ∃ r c : ℕ,3 ≤ c ∧ sumPrefix g r c=s+1) :=
  grasshopper_facts.2.2.2.2.2.2.2.2.1

theorem confirmed_six : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ r c : ℕ,0 < c → sumPrefix g r c≠6) :=
  grasshopper_facts.2.2.2.2.2.2.2.2.2.1

theorem frontier_identity : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → (∀ R : ℕ, ((Ico 1 (g R 0)).filter (fun s => (0 < s ∧ ∀ r c : ℕ, 0 < c → sumPrefix g r c≠s))).card
    +2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card%2)+1=g R 0) :=
  grasshopper_facts.2.2.2.2.2.2.2.2.2.2.1

theorem unbounded_deficit : ∀ g : ℕ → ℕ → ℕ, IsConstruction g → ((type_of% @OMA.S_oeis_a399898.main) ↔ ∀ B : ℕ, ∃ R : ℕ,
    2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card%2)+B < g R 0) :=
  grasshopper_facts.2.2.2.2.2.2.2.2.2.2.2.1

theorem sufficient : (∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ᶠ R : ℕ in atTop, 2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+R ≤ g R 0) → (∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ B : ℕ,∃ R : ℕ,B ≤ R-(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card%2)) → (type_of% @OMA.S_oeis_a399898.main) :=
  grasshopper_facts.2.2.2.2.2.2.2.2.2.2.2.2

end ParallelA399898

namespace OMA.R_oeis_a399898_R1

open OMA.S_oeis_a399898 ParallelA399898 Finset Filter
open scoped Topology Classical

/-- Below each sufficiently late row head there are at most (head−R)/2 complete pairs. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ᶠ R : ℕ in atTop, 2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+R ≤ g R 0

/-- Arbitrarily many of the earlier rows have an even number of partial sums below a later head. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ B : ℕ,∃ R : ℕ,B ≤ R-(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card%2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399898.main :=
  sufficient

end OMA.R_oeis_a399898_R1
