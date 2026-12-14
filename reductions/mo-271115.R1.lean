import OMAStatements.S_mo_271115

/-! Rotating a toroidal board. Rows containing a single mark can always be
completed after the rows containing several marks have been packed. We give
explicit criteria for packing the latter, and separate ordered-array routing
from the final balanced-board diameter problem. -/

namespace OMA.R_mo_271115_R1
open OMA.S_mo_271115 Finset Equiv Fin.NatCast
open scoped Classical
noncomputable section

private abbrev Z (n : ℕ) := Fin n
private abbrev occupied {n : ℕ} (F : Z n → Finset (Z n)) (H : Finset (Z n)) (h : Shifts n) :=
  H.biUnion fun r => (F r).image (fun x => x+h r)
private def Apart {n : ℕ} (F : Z n → Finset (Z n)) (H : Finset (Z n)) (h : Shifts n) :=
  ∀ i ∈ H, ∀ j ∈ H, ∀ a ∈ F i, ∀ b ∈ F j, a+h i=b+h j → i=j

private theorem place_heavy {n d : ℕ} [NeZero n] (F : Z n → Finset (Z n))
    (H : Finset (Z n)) (size : ∀ i ∈ H, (F i).card ≤ d)
    (room : d*d*(H.card-1)<n) : ∃ h, Apart F H h := by
  induction H using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [Apart]⟩
  | @insert i H hi ih =>
    rw [card_insert_of_notMem hi] at room
    simp only [Nat.add_sub_cancel] at room
    have old := fun j (hj : j ∈ H) => size j (mem_insert_of_mem hj)
    obtain ⟨h,hh⟩ := ih old (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) room)
    let T := occupied F H h
    let bad := (T ×ˢ F i).image (fun p => p.1-p.2)
    have cap : T.card ≤ H.card*d := calc
      _ ≤ ∑ j ∈ H, ((F j).image (fun x => x+h j)).card := card_biUnion_le
      _ ≤ ∑ _ ∈ H, d := sum_le_sum fun j hj => card_image_le.trans (old j hj)
      _ = _ := by simp
    have space : bad.card < n := calc
      _ ≤ (T ×ˢ F i).card := card_image_le
      _ = T.card*(F i).card := card_product _ _
      _ ≤ (H.card*d)*d := Nat.mul_le_mul cap (size i (mem_insert_self _ _))
      _ = d*d*H.card := by ring
      _ < _ := room
    obtain ⟨t,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset (Fin n)).card by simpa using space)
    let g : Shifts n := Function.update h i t
    have gi : g i=t := Function.update_self ..
    have go {j : Fin n} (hj : j∈H) : g j=h j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    have sep {j a b : Fin n} (hj : j∈H) (ha : a∈F i) (hb : b∈F j) : a+t≠b+h j := by
      intro eq
      apply free
      refine mem_image.mpr ⟨(b+h j,a),mem_product.mpr ⟨mem_biUnion.mpr
        ⟨j,hj,mem_image.mpr ⟨b,hb,rfl⟩⟩,ha⟩,?_⟩
      change b+h j-a=t
      rw [← eq]; abel
    refine ⟨g,?_⟩
    intro j hj k hk a ha b hb eq
    rcases mem_insert.mp hj with eqj|hjold
    · subst j
      rcases mem_insert.mp hk with eqk|hkold
      · exact eqk.symm
      · exact (sep hkold ha hb (by simpa only [gi,go hkold] using eq)).elim
    · rcases mem_insert.mp hk with eqk|hkold
      · subst k
        exact (sep hjold hb ha (by simpa only [gi,go hjold] using eq.symm)).elim
      · exact hh _ hjold _ hkold _ ha _ hb (by simpa only [go hjold,go hkold] using eq)

private abbrev rowSets {n : ℕ} (S : Finset (Cell n)) (v : Shifts n) (r : Fin n) :=
  univ.filter fun c => (r-v c,c) ∈ S
private abbrev heavy {n : ℕ} (F : Z n → Finset (Z n)) := univ.filter fun i => 1<(F i).card

private def Routed {n : ℕ} (S : Finset (Cell n)) :=
  ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n, p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

private theorem finish_rows {n : ℕ} [NeZero n] (S : Finset (Cell n)) (sz : S.card=n)
    (v : Shifts n) (F : Fin n → Finset (Fin n)) (hf : F=rowSets S v)
    (h : Shifts n) (apart : Apart F (heavy F) h) : Routed S := by
  let e : Fin n ≃ S := (Finset.equivFinOfCardEq sz).symm
  let p := fun i : Fin n => (e i : Cell n)
  let r := fun i => (p i).1+v (p i).2
  let c := fun i => (p i).2
  have mem (i : Fin n) : c i ∈ F (r i) := by
    rw [hf]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change ((p i).1+v (p i).2-v (p i).2,(p i).2)∈S
    rw [add_sub_cancel_right]
    exact (e i).property
  have distinct {i j : Fin n} (hr : r i=r j) (hc : c i=c j) : i=j := by
    apply e.injective
    apply Subtype.ext
    apply Prod.ext _ hc
    change (p i).1+v (c i)=(p j).1+v (c j) at hr
    rw [hc] at hr
    exact add_right_cancel hr
  let T := {i : Fin n // r i ∈ heavy F}
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair (fun i : T => (i : Fin n))
    (fun i : T => c i+h (r i)) Subtype.val_injective (by
      intro a b eq
      have hr := apart _ a.property _ b.property _ (mem a) _ (mem b) eq
      apply Subtype.ext
      apply distinct hr
      change c a+h (r a)=c b+h (r b) at eq
      rw [hr] at eq
      exact add_right_cancel eq)
  have consistent {i j : Fin n} (eq : r i=r j) : s i - c i = s j - c j := by
    by_cases large : r i ∈ heavy F
    · have a := hs ⟨i,large⟩
      have b := hs ⟨j,eq ▸ large⟩
      change s i=c i+h (r i) at a
      change s j=c j+h (r j) at b
      rw [a,b,eq]
      abel
    · have small : (F (r i)).card≤1 := by simpa [heavy] using large
      have same := Finset.card_le_one.mp small (c i) (mem i) (c j) (eq ▸ mem j)
      rw [distinct eq same]
  let g := fun a : Fin n => if h : ∃ i,r i=a then s h.choose-c h.choose else 0
  have mark (i : Fin n) : c i+g (r i)=s i := by
    have ex : ∃ j,r j=r i := ⟨i,rfl⟩
    simp only [g,dif_pos ex]
    rw [consistent ex.choose_spec]; abel
  refine ⟨v,g,fun j => ?_⟩
  let i := s.symm j
  refine ⟨p i,⟨(e i).property,(mark i).trans (s.apply_symm_apply j)⟩,?_⟩
  rintro q ⟨hq,he⟩
  let k := e.symm ⟨q,hq⟩
  have pk : p k=q := congrArg Subtype.val (e.apply_symm_apply _)
  have sk : s k=j := (mark k).symm.trans (by
    change (shiftRows g (shiftColumns v (p k))).2=j
    rwa [pk])
  exact pk.symm.trans (congrArg p (s.injective (sk.trans (s.apply_symm_apply j).symm)))

private theorem sparse_rows {n d : ℕ} [NeZero n] (S : Finset (Cell n)) (sz : S.card=n)
    (v : Shifts n) (size : ∀ i, (rowSets S v i).card≤d)
    (room : d*d*((heavy (rowSets S v)).card-1)<n) : Routed S := by
  obtain ⟨h,hh⟩ := place_heavy _ _ (fun i _ => size i) room
  exact finish_rows S sz v _ rfl h hh

private theorem two_column_sizes {n : ℕ} (S : Finset (Cell n)) (a b : Fin n) (ab : a≠b)
    (cols : ∀ p∈S, p.2=a ∨ p.2=b) :
    (univ.filter fun i => (i,a)∈S).card + (univ.filter fun i => (i,b)∈S).card = S.card := by
  let X := (univ.filter fun i => (i,a)∈S).image fun i => (i,a)
  let Y := (univ.filter fun i => (i,b)∈S).image fun i => (i,b)
  have both : X ∪ Y=S := by
    ext p
    obtain ⟨r,c⟩ := p
    simp only [X,Y,mem_union,mem_image,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro (⟨i,hi,eq⟩|⟨i,hi,eq⟩) <;> obtain ⟨rfl,rfl⟩ := eq <;> exact hi
    · intro h
      rcases cols (r,c) h with eq|eq
      · exact Or.inl ⟨r,eq ▸ h,rfl,eq.symm⟩
      · exact Or.inr ⟨r,eq ▸ h,rfl,eq.symm⟩
  have dis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    rintro z hz hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    exact ab (congrArg Prod.snd hj).symm
  have cap (c : Fin n) : ((univ.filter fun i => (i,c)∈S).image fun i => (i,c)).card =
      (univ.filter fun i => (i,c)∈S).card :=
    card_image_of_injective _ (show Function.Injective (fun i : Fin n => (i,c)) from
      fun _ _ h => congrArg Prod.fst h)
  exact (congrArg₂ Nat.add (cap a).symm (cap b).symm).trans
    ((card_union_of_disjoint dis).symm.trans (congrArg Finset.card both))

private theorem shift_average {n : ℕ} [NeZero n] (A B : Finset (Fin n)) (sz : A.card+B.card=n) :
    ∃ t : Fin n, 4*((A ×ˢ B).filter fun z => z.1-z.2=t).card ≤ n := by
  have total := sum_card_fiberwise_eq_card_filter (A ×ˢ B) univ (fun z => z.1-z.2)
  simp only [mem_univ,filter_true,card_product] at total
  by_contra! high
  have larger : (∑ _ : Fin n,n) < ∑ t : Fin n,4*((A ×ˢ B).filter fun z => z.1-z.2=t).card :=
    sum_lt_sum_of_nonempty (univ_nonempty) (fun t _ => high t)
  rw [← Finset.mul_sum,total] at larger
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at larger
  zify at larger sz
  nlinarith [sq_nonneg ((A.card : ℤ)-B.card)]

/-- A single vertical-horizontal shuffle suffices for arbitrary marks in any
two columns, at every board size. -/
theorem two_columns {n : ℕ} [NeZero n] (S : Finset (Cell n)) (sz : S.card=n)
    (a b : Fin n) (ab : a≠b) (cols : ∀ p∈S, p.2=a ∨ p.2=b) :
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n, p∈S ∧
      (shiftRows h (shiftColumns v p)).2=j := by
  let A := univ.filter fun i => (i,a)∈S
  let B := univ.filter fun i => (i,b)∈S
  obtain ⟨t,mt⟩ := shift_average A B ((two_column_sizes S a b ab cols).trans sz)
  let v : Shifts n := fun c => if c=b then t else 0
  let F := rowSets S v
  have subset (r : Fin n) : F r ⊆ {a,b} := by
    intro c hc
    exact mem_insert.mpr ((cols (r-v c,c) (mem_filter.mp hc).2).imp_right mem_singleton.mpr)
  have size (r : Fin n) : (F r).card≤2 := (card_le_card (subset r)).trans card_le_two
  have cover (r : Fin n) (hr : r∈heavy F) : a∈F r ∧ b∈F r := by
    have grow : 1<(F r).card := (mem_filter.mp hr).2
    have full := eq_of_subset_of_card_le (subset r) (card_le_two.trans (show 2≤(F r).card from grow))
    rw [full]; simp
  have bound : (heavy F).card ≤ ((A ×ˢ B).filter fun z => z.1-z.2=t).card := by
    apply card_le_card_of_injOn (fun r => (r,r-t))
    · intro r hr
      obtain ⟨ha,hb⟩ := cover r hr
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
        mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
      · simpa [v,ab] using ha'
      · simpa [v] using hb'
      · change r-(r-t)=t; abel
    · intro i _ j _ eq
      exact congrArg Prod.fst eq
  have pos := NeZero.pos n
  exact sparse_rows (d:=2) S sz v size (by change 2*2*((heavy F).card-1)<n; omega)

/-- If every row after one vertical move lies in a cyclic interval in a
common unit step, and the total interval lengths fit on the board, translate
these intervals to consecutive blocks. -/
theorem progression_rows {n : ℕ} [NeZero n] (S : Finset (Cell n)) (sz : S.card=n)
    (v : Shifts n) (e : Fin n ≃+ Fin n) (start : Fin n → Fin n) (L : Fin n → ℕ)
    (total : ∑ i,L i ≤ n) (arcs : ∀ i, ∀ a ∈ rowSets S v i, ∃ k : ℕ, k<L i ∧
      a=start i+e (k : Fin n)) : Routed S := by
  let offset := fun i : Fin n => ∑ j ∈ (univ.filter fun t : Fin n => t < i), L j
  have prefix_sum (i : Fin n) : offset i+L i = ∑ j ∈ insert i (univ.filter fun t : Fin n => t < i),L j := by
    rw [sum_insert (by simp)]
    exact Nat.add_comm _ _
  have bound (i : Fin n) : offset i+L i≤n := by
    rw [prefix_sum]
    exact (sum_le_sum_of_subset (subset_univ _)).trans total
  have mono {i j : Fin n} (lt : i<j) : offset i+L i≤offset j := by
    rw [prefix_sum]
    apply sum_le_sum_of_subset
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact mem_filter.mpr ⟨mem_univ _,lt⟩
    · exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp h).2).trans lt⟩
  let h := fun i => e (offset i : Fin n)-start i
  apply finish_rows S sz v _ rfl h
  intro i _ j _ a ha b hb eq
  obtain ⟨s,hs,rfl⟩ := arcs i a ha
  obtain ⟨t,ht,rfl⟩ := arcs j b hb
  have repr (i : Fin n) (s : ℕ) :
      start i+e (s : Fin n)+h i=e ((offset i+s : ℕ) : Fin n) := by
    rw [Nat.cast_add,map_add]
    dsimp [h]
    abel
  rw [repr,repr] at eq
  have same := congrArg Fin.val (e.injective eq)
  have bi : offset i+s<n := by have := bound i; omega
  have bj : offset j+t<n := by have := bound j; omega
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt bi,Nat.mod_eq_of_lt bj] at same
  rcases lt_trichotomy i j with ij|ij|ji
  · have := mono ij; omega
  · exact ij
  · have := mono ji; omega

private theorem first_two {n : ℕ} [NeZero n] (ht : hasColumnTransversal n)
    (p : Fin n → Cell n) (inj : Function.Injective p) :
    ∃ v h : Shifts n, Function.Injective (fun i => (shiftRows h (shiftColumns v (p i))).2) := by
  let S := univ.image p
  have size : S.card=n := by simp [S,card_image_of_injective _ inj]
  obtain ⟨v,h,all⟩ := ht S size
  refine ⟨v,h,fun i j eq => inj ?_⟩
  apply (all ((shiftRows h (shiftColumns v (p j))).2)).unique
  · exact ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,eq⟩
  · exact ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩

private theorem assigned {n : ℕ} (f z : Fin n → Fin n) (h : Function.Injective f) :
    ∃ g : Shifts n, ∀ i, g (f i)=z i := by
  let e := Equiv.ofBijective f h.bijective_of_finite
  exact ⟨fun j => z (e.symm j),fun i => congrArg z (e.symm_apply_apply i)⟩

/-- If all n-sets have a column transversal, any ordered array of n distinct
cells can be sent to any other prescribed ordered array in six half-shuffles.
This is the partial-array routing step of van de Vel, Corollary 4.3. -/
theorem six_phases {n : ℕ} [NeZero n] (ht : hasColumnTransversal n)
    (p q : Fin n → Cell n) (ip : Function.Injective p) (iq : Function.Injective q) :
    ∃ moves : List (Sum (Shifts n) (Shifts n)), moves.length≤6 ∧
      ∀ i, moves.foldl advance (p i)=q i := by
  obtain ⟨v,h,hx⟩ := first_two ht p ip
  let x := fun i => shiftRows h (shiftColumns v (p i))
  obtain ⟨w,g,hy⟩ := first_two ht (fun i => (q i).swap) (Prod.swap_injective.comp iq)
  let y := fun i => shiftColumns g (shiftRows w (q i))
  have jy : Function.Injective (fun i => (y i).1) := hy
  obtain ⟨a,ha⟩ := assigned (fun i => (x i).2) (fun i => (y i).1-(x i).1) hx
  obtain ⟨b,hb⟩ := assigned (fun i => (y i).1) (fun i => (y i).2-(x i).2) jy
  have bridge (i : Fin n) : shiftRows b (shiftColumns a (x i))=y i := by
    have row : (x i).1+a (x i).2=(y i).1 := by rw [ha]; abel
    apply Prod.ext
    · exact row
    · change (x i).2+b ((x i).1+a (x i).2)=(y i).2
      rw [row,hb]; abel
  refine ⟨[.inr v,.inl h,.inr a,.inl b,.inr (fun j => -g j),.inl (fun j => -w j)],by simp,?_⟩
  intro i
  change shiftRows (fun j => -w j) (shiftColumns (fun j => -g j)
    (shiftRows b (shiftColumns a (x i))))=q i
  rw [bridge]
  simp [y,shiftRows,shiftColumns]

/-- It remains to find transversals where every vertical shift defeats the
size criterion and the marked cells use at least three columns. -/
def H1 : Prop :=
  ∀ n : ℕ, 34<n → n≠37 → ∀ [NeZero n], ∀ S : Finset (OMA.S_mo_271115.Cell n), S.card=n →
    (∀ a b : Fin n, a≠b → ∃ p∈S, p.2≠a ∧ p.2≠b) →
    (∀ v : OMA.S_mo_271115.Shifts n, ∀ d : ℕ,
      let F := fun r : Fin n => (Finset.univ : Finset (Fin n)).filter fun c => (r-v c,c)∈S
      (∀ r, (F r).card≤d) → n≤d*d*(((Finset.univ : Finset (Fin n)).filter fun r => 1<(F r).card).card-1)) →
    (∀ (v : OMA.S_mo_271115.Shifts n) (e : Fin n ≃+ Fin n) (a : Fin n → Fin n) (L : Fin n → ℕ),
      (∑ i,L i)≤n → ∃ r c : Fin n, (r-v c,c)∈S ∧ ∀ k : ℕ, k<L r → c≠a r+e (k:Fin n)) →
    ∃ v h : OMA.S_mo_271115.Shifts n, ∀ j : Fin n, ∃! p : OMA.S_mo_271115.Cell n,
      p∈S ∧ (OMA.S_mo_271115.shiftRows h (OMA.S_mo_271115.shiftColumns v p)).2=j

/-- Route balanced colorings within the claimed budget assuming that every
ordered pair of n-arrays can be routed in six half-shuffles. -/
def H2 : Prop :=
  ∀ n : ℕ, 34<n → n≠37 →
    (∀ p q : Fin n → OMA.S_mo_271115.Cell n, Function.Injective p → Function.Injective q →
      ∃ moves : List (Sum (OMA.S_mo_271115.Shifts n) (OMA.S_mo_271115.Shifts n)), moves.length≤6 ∧
        ∀ i, moves.foldl OMA.S_mo_271115.advance (p i)=q i) →
    OMA.S_mo_271115.diameterAtMost n (if n%2=0 then 6*n-3 else 6*n+3)

theorem necessary (h : type_of% @OMA.S_mo_271115.main) : H1 ∧ H2 := by
  exact ⟨fun n big ne _ S size _ _ _ => (h n big ne).1 S size,
    fun n big ne _ => (h n big ne).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_271115.main := by
  intro sparse diameter n big ne
  let : NeZero n := ⟨by omega⟩
  have route : hasColumnTransversal n := by
    intro S sz
    by_cases two : ∃ a b : Fin n, a≠b ∧ ∀ p∈S,p.2=a ∨ p.2=b
    · obtain ⟨a,b,ab,cols⟩ := two
      exact two_columns S sz a b ab cols
    · push Not at two
      by_cases good : ∃ (v : Shifts n) (d : ℕ), (∀ r, (rowSets S v r).card≤d) ∧
          d*d*((heavy (rowSets S v)).card-1)<n
      · obtain ⟨v,d,size,room⟩ := good
        exact sparse_rows S sz v size room
      · push Not at good
        by_cases align : ∃ (v : Shifts n) (e : Fin n ≃+ Fin n) (a : Fin n → Fin n) (L : Fin n → ℕ),
            (∑ i,L i)≤n ∧ ∀ r c : Fin n, (r-v c,c)∈S → ∃ k : ℕ, k<L r ∧ c=a r+e (k:Fin n)
        · obtain ⟨v,e,a,L,len,cover⟩ := align
          exact progression_rows S sz v e a L len (fun r c hc => cover r c (mem_filter.mp hc).2)
        · push Not at align
          exact sparse n big ne S sz two good align
  exact ⟨route,diameter n big ne (six_phases route)⟩

end
end OMA.R_mo_271115_R1
