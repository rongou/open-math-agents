import OMAStatements.S_oeis_a399907

/-!
# Cofiniteness and growth in the greedy infinite quasi-barrycade

For every row r, at most r−1 positive integers are absent. For fixed r and
every real ε > 0 the kth entry eventually satisfies a(r,k) ≤ (1+ε)k.
The sum of the first k entries is asymptotic to k²/2. All these results
hold unconditionally for the registered construction.

The rows are injective, so gaps between consecutive sums of a fixed row
eventually exceed any fixed width. A sufficiently late interval of this
width therefore contains at most r−1 forbidden sums from the earlier rows.
Translate any finite family of permanently omitted entries by a late prefix
sum: all those proposed entries must be forbidden by the greedy rule.
The same interval bound, applied to successive blocks of candidates, also
controls the row's growth.

The construction, conjectures and first row formulas are due to Dębski,
Grytczuk, Naroski, Pawlik, Przybyło and Śleszyńska-Nowak, Section 3.1,
https://arxiv.org/abs/2609.18476 . The registered statement is due to
Sudharsan Rajendiran. R1 (#117146) split its two original conjuncts.
The cited paper prints four initial infinite row patterns and numerical data
for later rows. The finite certificates below prove both registered claims
through row 12, including every index of each infinite row. From row 13
onward the two remaining conditions are exclusion of the proposed missing
entry and coverage of every other positive entry. A row certificate stores
its prefix; prior forbidden sums consist of finitely many exceptions and
finitely many translates of tails of the triangular numbers. Once the prefix
has filled its interval up to a sole omission, triangular gaps prove its
entire tail is consecutive.
-/

namespace ParallelA399907

open OMA.S_oeis_a399907 Finset Filter
open scoped BigOperators Classical

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem barrycade_facts :
    (∀ n : ℕ,Function.Injective (row n) ∧ ∀ k,0<row n k) ∧
    (∀ n w : ℕ,∃ T : ℕ,∀ A ≥ T,((Ico A (A+w)).filter (fun x => x∈forb n)).card ≤ n) ∧
    (∀ n : ℕ,{x : ℕ | 0<x ∧ x∉Set.range (row n)}.Finite ∧ {x : ℕ | 0<x ∧ x∉Set.range (row n)}.ncard ≤ n-1) ∧
    (∀ n : ℕ,∀ ε : ℝ,0 < ε → ∃ K : ℕ,∀ k ≥ K,(row n k:ℝ) ≤ (1+ε)*k) ∧
    (∀ n : ℕ,Tendsto (fun k : ℕ => (2:ℝ)*((∑ i ∈ range k,row n i):ℕ)/(k:ℝ)^2) atTop (nhds 1)) ∧
    (∀ n K m : ℕ,m ≤ K+1 → (∀ j ≥ K,(fun k : ℕ => ∑ i ∈ range k,(i+1)) (j+1)∈forb (n-1)) →
        (∀ j ≥ K,∀ x,x+m=(fun k : ℕ => ∑ i ∈ range k,(i+1)) (j+2) → x∉forb (n-1)) →
        (∀ v : ℕ,v∈pre (forb (n-1)) K ↔ 0<v ∧ v≤K+1 ∧ v≠m) →
        (pre (forb (n-1)) K).sum+m=(fun k : ℕ => ∑ i ∈ range k,(i+1)) (K+1) → ∀ j ≥ K,row n j=j+2) ∧
    (∀ k : ℕ,row 1 k=k+1 ∧ row 2 k=k+2 ∧ row 3 0=4 ∧ row 3 1=3 ∧ row 3 2=1 ∧ (3≤k → row 3 k=k+2)) ∧
    (∀ n : ℕ,2 ≤ n → n ≤ 3 → ∃! m : ℕ,0 < m ∧ ∀ k : ℕ,row n k ≠ m) ∧
    (∀ n : ℕ,2 ≤ n → n ≤ 12 →
        let m:=([1,2,10,16,29,39,51,74,101,129,131] : List ℕ)[n-2]?.getD 0
        (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row n k≠v) ↔ v=m) ∧
        a n=m ∧ (4≤n → row n 0=m+1) ∧ ∀ k ≥ max 3 m,row n k=k+2) ∧
    ((type_of% @OMA.S_oeis_a399907.main) ↔ (∀ n : ℕ,13≤n → 1<row n 0 ∧ ∀ k : ℕ,row n k≠row n 0-1) ∧ (∀ n : ℕ,13≤n → ∀ v : ℕ,0<v → v≠row n 0-1 → ∃ k : ℕ,row n k=v)) := by
  classical
  let window (F : Set ℕ) (r : ℕ) : Prop :=
    ∀ w : ℕ,∃ T : ℕ,∀ A ≥ T,((Ico A (A+w)).filter (fun x => x∈F)).card ≤ r

  let pick (F : Set ℕ) (l : List ℕ) : ℕ :=
    sInf {m : ℕ | 0 < m ∧ m∉l ∧ l.sum+m∉F}

  have pre_len (F : Set ℕ) (n : ℕ) : (pre F n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pre,ih]

  have current (F : Set ℕ) (n : ℕ) : rowWith F n = pick F (pre F n) := by
    change ((pre F n)++[pick F (pre F n)]).getD n 0=_
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [pre_len])]
    simp [pre_len]

  have pre_append (F : Set ℕ) (n : ℕ) : pre F (n+1)=pre F n++[rowWith F n] := by
    rw [current];rfl

  have pre_mem (F : Set ℕ) (k m : ℕ) : m∈pre F k ↔ ∃ i < k,rowWith F i=m := by
    induction k with
    | zero => simp [pre]
    | succ k ih =>
      rw [pre_append,List.mem_append,ih,List.mem_singleton]
      constructor
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨k,by omega,e.symm⟩
      · rintro ⟨i,hi,e⟩
        rcases lt_or_eq_of_le (show i ≤ k by omega) with lt|rfl
        · exact Or.inl ⟨i,lt,e⟩
        · exact Or.inr e.symm

  have pre_sum (F : Set ℕ) (k : ℕ) : (pre F k).sum=∑ i ∈ range k,rowWith F i := by
    induction k with
    | zero => simp [pre]
    | succ k ih => rw [pre_append,List.sum_append,ih,sum_range_succ];simp

  have room {F : Set ℕ} {r : ℕ} (w : window F r) (l : List ℕ) :
      ∃ m : ℕ,0 < m ∧ m∉l ∧ l.sum+m∉F := by
    obtain ⟨T,hT⟩:=w (r+1)
    let A:=max T (l.sum+l.toFinset.sup id+1)
    have cap:=hT A (le_max_left ..)
    have witness : ∃ y ∈ Ico A (A+(r+1)),y∉F := by
      by_contra! none
      rw [filter_true_of_mem none,Nat.card_Ico] at cap
      omega
    obtain ⟨y,hy,out⟩:=witness
    have lower:=(mem_Ico.mp hy).1
    have bound : l.sum+l.toFinset.sup id+1 ≤ A:=le_max_right ..
    have eq : l.sum+(y-l.sum)=y:=by omega
    refine ⟨y-l.sum,by omega,?_,by rwa [eq]⟩
    intro mem
    have capped : y-l.sum ≤ l.toFinset.sup id:=le_sup (f:=id) (List.mem_toFinset.mpr mem)
    omega

  have spec {F : Set ℕ} {r : ℕ} (w : window F r) (k : ℕ) :
      0 < rowWith F k ∧ rowWith F k ∉ pre F k ∧
      (pre F k).sum+rowWith F k ∉ F ∧
      ∀ m : ℕ,0 < m → m∉pre F k → (pre F k).sum+m ∉ F → rowWith F k ≤ m := by
    rw [current]
    let S:={m : ℕ | 0 < m ∧ m∉pre F k ∧ (pre F k).sum+m ∉ F}
    have ne : S.Nonempty:=room w (pre F k)
    obtain ⟨positive,new,free⟩:=Nat.sInf_mem ne
    exact ⟨positive,new,free,fun m p u notf => Nat.sInf_le (show m∈S from ⟨p,u,notf⟩)⟩

  have row_inj {F : Set ℕ} {r : ℕ} (w : window F r) : Function.Injective (rowWith F) := by
    have diff (i j : ℕ) (lt : i < j) : rowWith F i ≠ rowWith F j := by
      intro same
      exact (spec w j).2.1 ((pre_mem F j _).mpr ⟨i,lt,same⟩)
    intro i j same
    rcases lt_trichotomy i j with lt|e|gt
    · exact False.elim (diff i j lt same)
    · exact e
    · exact False.elim (diff j i gt same.symm)

  have eventually_large {f : ℕ → ℕ} (inj : Function.Injective f) (w : ℕ) :
      ∃ K : ℕ,∀ n ≥ K,w < f n := by
    classical
    have fin : {j : ℕ | f j ≤ w}.Finite:=(Set.finite_Iic w).preimage inj.injOn
    let b:=fin.toFinset.sup id
    refine ⟨b+1,fun n hn => ?_⟩
    by_contra! ne
    have cap : n ≤ b:=le_sup (f:=id) (fin.mem_toFinset.mpr ne)
    omega

  have ps_window {f : ℕ → ℕ} (inj : Function.Injective f) : window (psums f) 1 := by
    classical
    intro W
    obtain ⟨K,hK⟩:=eventually_large inj W
    let P:=fun n : ℕ => ∑ i ∈ range n,f i
    have mono : Monotone P := by
      apply monotone_nat_of_le_succ
      intro n
      change _ ≤ ∑ i ∈ range (n+1),f i
      rw [sum_range_succ];exact Nat.le_add_right .. 
    refine ⟨P (K+1)+1,fun A lo => ?_⟩
    apply Finset.card_le_one.mpr
    have no (x y : ℕ) (hx : x ∈ (Ico A (A+W)).filter (fun x => x∈psums f))
        (hy : y ∈ (Ico A (A+W)).filter (fun x => x∈psums f)) : ¬x < y := by
      intro xy
      rcases mem_filter.mp hx with ⟨in1,⟨i,ex⟩⟩
      rcases mem_filter.mp hy with ⟨in2,⟨j,ey⟩⟩
      change x=P (i+1) at ex
      change y=P (j+1) at ey
      have xi:=(mem_Ico.mp in1).1
      have upper:=(mem_Ico.mp in2).2
      have ij : i < j := by
        by_contra! ne
        have : P (j+1) ≤ P (i+1):=mono (by omega)
        omega
      have big : K ≤ i+1:=by
        by_contra! small
        have := mono (show i+1 ≤ K+1 by omega)
        omega
      have gap:=hK (i+1) big
      have add : P (i+2)=P (i+1)+f (i+1):=sum_range_succ f (i+1)
      have least:=mono (show i+2 ≤ j+1 by omega)
      omega
    intro x hx y hy
    exact le_antisymm (le_of_not_gt (no y x hy hx)) (le_of_not_gt (no x y hx hy))

  have union_window {F G : Set ℕ} {r t : ℕ} (fw : window F r) (gw : window G t) :
      window (F∪G) (r+t) := by
    intro W
    obtain ⟨K,h⟩:=fw W
    obtain ⟨L,k⟩:=gw W
    refine ⟨max K L,fun A lo => ?_⟩
    let fset:=(Ico A (A+W)).filter (fun x => x∈F)
    let gset:=(Ico A (A+W)).filter (fun x => x∈G)
    have ub : (fset∪gset).card ≤ r+t:=(card_union_le fset gset).trans (Nat.add_le_add (h _ ((le_max_left ..).trans lo)) (k _ ((le_max_right ..).trans lo)))
    apply (card_le_card ?_).trans ub
    intro x hx
    simp only [mem_filter,Set.mem_union] at hx
    obtain ⟨iv,infg⟩:=hx
    rcases infg with inf|ing
    · exact mem_union_left _ (mem_filter.mpr ⟨iv,inf⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨iv,ing⟩)

  have forbid_window (n : ℕ) : window (forb n) n := by
    induction n with
    | zero => intro W;exact ⟨0,fun _ _ => by simp [forb]⟩
    | succ n ih => exact union_window ih (ps_window (row_inj ih))

  let omitted (f : ℕ → ℕ) (x : ℕ) : Prop := 0 < x ∧ x∉Set.range f

  have sum_index {F : Set ℕ} {r : ℕ} (w : window F r) (k : ℕ) : k ≤ (pre F k).sum := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [pre_append,List.sum_append,List.sum_singleton]
      have p:=(spec w k).1
      omega

  have finite_test {F : Set ℕ} {r : ℕ} (w : window F r) (s : Finset ℕ)
      (miss : ∀ x ∈ s,omitted (rowWith F) x) : s.card ≤ r := by
    classical
    let Z:=s.sup id
    obtain ⟨T,hT⟩:=w (Z+1)
    obtain ⟨K,hK⟩:=eventually_large (row_inj w) Z
    let n:=max T K
    let A:=(pre F n).sum
    have big : T ≤ A:=(le_max_left ..).trans (sum_index w n)
    have val : Z < rowWith F n:=hK n (le_max_right ..)
    have maps : Set.MapsTo (fun m => A+m) s ((Ico A (A+(Z+1))).filter (fun y => y∈F)) := by
      intro m hm
      have le : m ≤ Z:=le_sup (f:=id) hm
      change A+m ∈ (Ico A (A+(Z+1))).filter (fun y => y∈F)
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      by_contra not_f
      have absent:=miss m hm
      have fresh : m∉pre F n:=by
        intro old
        obtain ⟨i,_,e⟩:=(pre_mem F n m).mp old
        exact absent.2 ⟨i,e⟩
      have too:=(spec w n).2.2.2 m absent.1 fresh not_f
      omega
    exact (card_le_card_of_injOn _ maps (fun _ _ _ _ eq => Nat.add_left_cancel eq)).trans (hT A big)

  have cofinite_rows (n : ℕ) : {x : ℕ | omitted (row n) x}.Finite ∧
      {x : ℕ | omitted (row n) x}.ncard ≤ n-1 := by
    classical
    let S:={x : ℕ | omitted (row n) x}
    have cap (s : Finset ℕ) (h : ↑s ⊆ S) : s.card ≤ n-1 :=
      finite_test (forbid_window (n-1)) s h
    have fin : S.Finite := by
      by_contra h
      obtain ⟨s,sub,eq⟩:=Set.Infinite.exists_subset_card_eq h n
      have bound:=cap s sub
      by_cases positive : 0 < n
      · omega
      · obtain rfl : n=0:=by omega
        obtain ⟨s2,sub2,eq2⟩:=Set.Infinite.exists_subset_card_eq h 1
        have b:=cap s2 sub2
        omega
    refine ⟨fin,?_⟩
    change S.ncard ≤ n-1
    rw [Set.ncard_eq_toFinset_card S fin]
    exact cap fin.toFinset (by simp)

  have grid_cap {F : Set ℕ} {r W T : ℕ}
      (cap : ∀ A ≥ T,((Ico A (A+W)).filter (fun x => x∈F)).card ≤ r)
      (A : ℕ) (lo : T ≤ A) (q : ℕ) :
      ((Ico A (A+q*W)).filter (fun x => x∈F)).card ≤ q*r := by
    classical
    induction q with
    | zero => simp
    | succ q ih =>
      let U:=A+q*W
      have eq : ((Ico A U).filter (fun x => x∈F)).card+
          ((Ico U (U+W)).filter (fun x => x∈F)).card=
          ((Ico A (U+W)).filter (fun x => x∈F)).card := by
        simp only [card_filter]
        rw [Finset.sum_Ico_consecutive _ (show A ≤ U by dsimp [U];omega) (by omega)]
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,←eq]
      exact Nat.add_le_add ih (cap U (by dsimp [U];omega))

  have row_upper {F : Set ℕ} {r : ℕ} (w : window F r) (B : ℕ) (bp : 0 < B) :
      ∃ K : ℕ,∀ n ≥ K,B*rowWith F n ≤ (B+r)*(n+B) := by
    let W:=B+r
    obtain ⟨T,hT⟩:=w W
    refine ⟨T,fun n ln => ?_⟩
    let A:=(pre F n).sum+1
    have start : T ≤ A:=by have:=sum_index w n;dsimp [A];omega
    let q:=n/B+1
    have roomq : n < B*q:=Nat.lt_mul_div_succ n bp
    have cap:=grid_cap hT A start q
    have nextle : rowWith F n ≤ q*W := by
      by_contra! too
      let Good:=(Ico A (A+q*W)).filter (fun x => x∉F)
      have maps : Set.MapsTo (fun x => x-(pre F n).sum) Good (pre F n).toFinset := by
        intro x hx
        have hx : x∈(Ico A (A+q*W)).filter (fun x => x∉F):=hx
        rcases mem_filter.mp hx with ⟨part,out⟩
        obtain ⟨lo,hi⟩:=mem_Ico.mp part
        dsimp only [A] at lo hi
        apply List.mem_toFinset.mpr
        by_contra absent
        have parent : (pre F n).sum+(x-(pre F n).sum)=x:=by omega
        have low:=(spec w n).2.2.2 (x-(pre F n).sum) (by omega) absent (by rwa [parent])
        omega
      have inj : Set.InjOn (fun x => x-(pre F n).sum) Good := by
        intro x hx y hy eq
        have xl : A ≤ x:=(mem_Ico.mp (mem_filter.mp (show x∈(Ico A (A+q*W)).filter (fun x => x∉F) from hx)).1).1
        have yl : A ≤ y:=(mem_Ico.mp (mem_filter.mp (show y∈(Ico A (A+q*W)).filter (fun x => x∉F) from hy)).1).1
        dsimp only [A] at xl yl
        change x-(pre F n).sum=y-(pre F n).sum at eq
        omega
      have goodle : Good.card ≤ n := by
        have b:=card_le_card_of_injOn _ maps inj
        exact b.trans ((List.toFinset_card_le _).trans_eq (pre_len F n))
      have parts:=card_filter_add_card_filter_not (s:=Ico A (A+q*W)) (fun x => x∈F)
      change _+Good.card=(Ico A (A+q*W)).card at parts
      rw [Nat.card_Ico] at parts
      have mul : q*W=q*r+B*q:=by dsimp [W];ring
      omega
    have floor : B*(n/B) ≤ n:=Nat.mul_div_le _ _
    have out := Nat.mul_le_mul_left B nextle
    have bound : B*q ≤ n+B:=by dsimp [q];rw [Nat.mul_succ];omega
    calc
      _ ≤ B*(q*W) := out
      _ = W*(B*q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ bound

  have relative_upper {F : Set ℕ} {r : ℕ} (w : window F r) (ε : ℝ) (he : 0 < ε) :
      ∃ K : ℕ,∀ n ≥ K,(rowWith F n:ℝ) ≤ (1+ε)*n := by
    obtain ⟨b,hb⟩:=exists_nat_gt ((2*(r:ℝ)+1)/ε)
    have rsmall : 2*(r:ℝ)+1 < (b:ℝ)*ε:=(div_lt_iff₀ he).mp hb
    have bp : 0 < b:=by
      by_contra! z
      have zero : b=0:=by omega
      rw [zero] at rsmall
      push_cast at rsmall
      linarith
    obtain ⟨T,hT⟩:=row_upper w b bp
    obtain ⟨M,hM⟩:=exists_nat_gt ((2*((b:ℝ)+r))/ε)
    refine ⟨max T M,fun n hn => ?_⟩
    have nn : (M:ℝ) ≤ n:=by exact_mod_cast ((le_max_right ..).trans hn : M ≤ n)
    have high : 2*((b:ℝ)+r) < (n:ℝ)*ε:=lt_of_lt_of_le ((div_lt_iff₀ he).mp hM) (mul_le_mul_of_nonneg_right nn he.le)
    have ub : (b:ℝ)*rowWith F n ≤ ((b:ℝ)+r)*((n:ℝ)+b):=by exact_mod_cast hT n ((le_max_left ..).trans hn)
    have bpos : 0 < (b:ℝ):=by exact_mod_cast bp
    apply (le_of_mul_le_mul_left (a:=(b:ℝ)) · bpos)
    nlinarith [mul_le_mul_of_nonneg_right rsmall.le (Nat.cast_nonneg n),mul_le_mul_of_nonneg_right high.le bpos.le]

  have distinct_sum (s : Finset ℕ) (pos : ∀ x ∈ s,0 < x) :
      s.card*(s.card+1) ≤ 2*∑ x ∈ s,x := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s top ih =>
      have fresh : a∉s:=fun ha => (top a ha).false
      have old : ∀ x ∈ s,0 < x:=fun x hx => pos x (mem_insert_of_mem hx)
      have ub : s.card ≤ a-1:=by
        have sub : s ⊆ Ico 1 a:=fun x hx => mem_Ico.mpr ⟨old x hx,top x hx⟩
        simpa only [Nat.card_Ico] using card_le_card sub
      have positive:=pos a (mem_insert_self a s)
      rw [card_insert_of_notMem fresh,sum_insert fresh]
      have lower:=ih old
      have le : s.card+1 ≤ a:=by omega
      nlinarith

  have quadratic_floor {F : Set ℕ} {r : ℕ} (w : window F r) (n : ℕ) :
      n*(n+1) ≤ 2*∑ i ∈ range n,rowWith F i := by
    classical
    let s:=(range n).image (rowWith F)
    have positive : ∀ x ∈ s,0 < x := by
      intro x hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      exact (spec w i).1
    have floor:=distinct_sum s positive
    dsimp only [s] at floor
    rw [card_image_of_injective _ (row_inj w),card_range,sum_image (row_inj w).injOn] at floor
    exact floor

  have quadratic_limit {F : Set ℕ} {r : ℕ} (w : window F r) :
      Tendsto (fun n : ℕ => (2:ℝ)*((∑ i ∈ range n,rowWith F i):ℕ)/(n:ℝ)^2) atTop (nhds 1) := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨T,hT⟩:=relative_upper w (ε/2) (by positivity)
    let D:=(range T).sup (rowWith F)
    have bound (i : ℕ) : (rowWith F i:ℝ) ≤ (1+ε/2)*i+D := by
      by_cases high : T ≤ i
      · exact (hT i high).trans (le_add_of_nonneg_right (Nat.cast_nonneg D))
      · have capped : rowWith F i ≤ D:=le_sup (f:=rowWith F) (mem_range.mpr (by omega))
        have realcap : (rowWith F i:ℝ) ≤ D:=by exact_mod_cast capped
        exact realcap.trans (le_add_of_nonneg_left (by positivity))
    obtain ⟨Q,hQ⟩:=exists_nat_gt (4*(D:ℝ)/ε)
    refine ⟨Q+1,fun n hn => ?_⟩
    have np : 0 < n:=by omega
    have npos : 0 < (n:ℝ):=by exact_mod_cast np
    have lo:=quadratic_floor w n
    have floor : (n:ℝ)*((n:ℝ)+1) ≤ 2*∑ i ∈ range n,(rowWith F i:ℝ):=by exact_mod_cast lo
    have cap := sum_le_sum (s:=range n) (fun i _ => bound i)
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at cap
    have sumid : (∑ i ∈ range n,(i:ℝ))*2 ≤ (n:ℝ)^2 := by
      have h:=sum_range_id_mul_two n
      have le : (∑ i ∈ range n,i)*2 ≤ n^2:=by rw [h,pow_two];exact Nat.mul_le_mul_left n (Nat.sub_le ..)
      have casted : (((∑ i ∈ range n,i):ℕ):ℝ)*2 ≤ (n:ℝ)^2:=by exact_mod_cast le
      simpa only [Nat.cast_sum] using casted
    have cost : 4*(D:ℝ) < (n:ℝ)*ε:=lt_of_lt_of_le ((div_lt_iff₀ he).mp hQ)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show Q ≤ n by omega)) he.le)
    rw [Real.dist_eq]
    push_cast
    have ge : 1 ≤ 2*(∑ i ∈ range n,(rowWith F i:ℝ))/(n:ℝ)^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left sumid (by positivity : 0 ≤ 1+ε/2),mul_lt_mul_of_pos_left cost npos]

  have force_candidate {F : Set ℕ} {r : ℕ} (w : window F r) (k c : ℕ)
      (positive : 0 < c) (new : ∀ j < k,rowWith F j ≠ c) (free : (pre F k).sum+c∉F)
      (least : ∀ v : ℕ,0 < v → v < c → (∃ j < k,rowWith F j=v) ∨ (pre F k).sum+v∈F) :
      rowWith F k=c := by
    obtain ⟨p,u,ok,low⟩:=spec w k
    have ub:=low c positive (fun h => by obtain ⟨j,lt,e⟩:=(pre_mem F k c).mp h;exact new j lt e) free
    rcases lt_or_eq_of_le ub with lt|eq
    · rcases least _ p lt with used|notok
      · exact False.elim (u ((pre_mem F k _).mpr used))
      · exact False.elim (ok notok)
    · exact eq

  let tri (k : ℕ) : ℕ:=∑ i ∈ range k, (i+1)

  have tri_step (k : ℕ) : tri (k+1)=tri k+(k+1):=sum_range_succ (fun i : ℕ => i+1) k

  have tri_mono : StrictMono tri:=strictMono_nat_of_lt_succ (fun i => by rw [tri_step];omega)

  have first_row (k : ℕ) : rowWith (forb 0) k=k+1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      apply force_candidate (forbid_window 0) k (k+1) (by omega)
      · intro j lt
        rw [ih j lt];omega
      · simp [forb]
      · intro v positive small
        left
        exact ⟨v-1,by omega,by rw [ih _ (by omega)];omega⟩

  have forbid_one (x : ℕ) : x∈forb 1 ↔ ∃ j : ℕ,x=tri (j+1) := by
    change x∈forb 0 ∪ psums (rowWith (forb 0)) ↔ _
    rw [show forb 0 ∪ psums (rowWith (forb 0))=psums (rowWith (forb 0)) from Set.empty_union _]
    change (∃ k : ℕ,x=∑ i ∈ range (k+1),rowWith (forb 0) i) ↔ _
    simp only [first_row,tri]

  have no_tri_between {j x : ℕ} (lo : tri j < x) (hi : x < tri (j+1)) : x∉forb 1 := by
    intro hit
    obtain ⟨i,eq⟩:=(forbid_one x).mp hit
    by_cases l : i+1 ≤ j
    · have:=tri_mono.monotone l;omega
    · have h : tri (j+1) ≤ tri (i+1):=tri_mono.monotone (by omega)
      omega

  have second_row (k : ℕ) : rowWith (forb 1) k=k+2 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have pfx_eq : (pre (forb 1) k).sum+1=tri (k+1) := by
        rw [pre_sum,tri_step]
        have eq : (∑ j ∈ range k,rowWith (forb 1) j)=∑ j ∈ range k,((j+1)+1) :=
          sum_congr rfl (fun j hj => ih j (mem_range.mp hj))
        rw [eq,sum_add_distrib,sum_const,card_range]
        change tri k+k*1+1=tri k+(k+1)
        omega
      apply force_candidate (forbid_window 1) k (k+2) (by omega)
      · intro j lt
        rw [ih j lt];omega
      · apply no_tri_between (j:=k+1)
        · omega
        · rw [tri_step (k+1)];omega
      · intro v pos small
        by_cases one : v=1
        · right;rw [one,forbid_one];exact ⟨k,pfx_eq⟩
        · left;exact ⟨v-2,by omega,by rw [ih _ (by omega)];omega⟩

  have forbid_two (x : ℕ) : x∈forb 2 ↔
      (∃ j : ℕ,x=tri (j+1)) ∨ ∃ j : ℕ,x+1=tri (j+2) := by
    change x∈forb 1 ∪ psums (rowWith (forb 1)) ↔ _
    rw [Set.mem_union,forbid_one]
    apply or_congr_right
    change (∃ j : ℕ,x=∑ i ∈ range (j+1),rowWith (forb 1) i) ↔ _
    have total (j : ℕ) : (∑ i ∈ range j,rowWith (forb 1) i)+1=tri (j+1) := by
      rw [tri_step]
      have eq : (∑ i ∈ range j,rowWith (forb 1) i)=∑ i ∈ range j,((i+1)+1) :=
        sum_congr rfl (fun i _ => second_row i)
      rw [eq,sum_add_distrib,sum_const,card_range]
      change tri j+j*1+1=tri j+(j+1)
      omega
    constructor <;> rintro ⟨j,e⟩ <;> refine ⟨j,?_⟩
    · have h : (∑ i ∈ range (j+1),rowWith (forb 1) i)+1=tri (j+2):=total (j+1)
      omega
    · have h : (∑ i ∈ range (j+1),rowWith (forb 1) i)+1=tri (j+2):=total (j+1)
      omega

  have no_two_between {j x : ℕ} (lo : tri j < x) (hi : x+1 < tri (j+1)) : x∉forb 2 := by
    have absent : x∉forb 1:=no_tri_between lo (by omega)
    have after : x+1∉forb 1:=no_tri_between (by omega) hi
    intro hit
    rcases (forbid_two x).mp hit with tri1|⟨i,e⟩
    · exact absent ((forbid_one x).mpr tri1)
    · exact after ((forbid_one _).mpr ⟨i+1,e⟩)

  have tail_cert {F : Set ℕ} {r : ℕ} (w : window F r) (K m : ℕ)
      (small : m ≤ K+1) (blocked : ∀ j ≥ K,tri (j+1)∈F)
      (free : ∀ j ≥ K,∀ x,x+m=tri (j+2) → x∉F)
      (init1 : ∀ v : ℕ,v∈pre F K ↔ 0<v ∧ v≤K+1 ∧ v≠m)
      (init2 : (pre F K).sum+m=tri (K+1)) :
      ∀ j ≥ K,rowWith F j=j+2 := by
    have step (j : ℕ) (hj : K ≤ j)
        (seen : ∀ v : ℕ,v ∈ pre F j ↔ 0<v ∧ v≤j+1 ∧ v≠m)
        (total : (pre F j).sum+m=tri (j+1)) : rowWith F j=j+2 := by
      apply force_candidate w j (j+2) (by omega)
      · intro i hi eq
        have := ((seen _).mp ((pre_mem _ j _).mpr ⟨i,hi,eq⟩)).2.1
        omega
      · apply free j hj
        rw [show j+2=(j+1)+1 from rfl,tri_step (j+1)]
        omega
      · intro v pos lt
        by_cases eq : v=m
        · subst v;right;rw [total];exact blocked j hj 
        · left;exact (pre_mem _ j _).mp ((seen _).mpr ⟨pos,by omega,eq⟩)
    intro j hj
    have both : (∀ v : ℕ,v∈pre F j ↔ 0<v ∧ v≤j+1 ∧ v≠m) ∧ (pre F j).sum+m=tri (j+1) := by
      induction j,hj using Nat.le_induction with
      | base => exact ⟨init1,init2⟩
      | succ j hj ih =>
        rw [pre_append,step j hj ih.1 ih.2]
        constructor
        · intro v
          rw [List.mem_append,List.mem_singleton,ih.1]
          omega
        · rw [List.sum_append,List.sum_singleton,tri_step (j+1)]
          omega
    exact step j hj both.1 both.2

  have third_start : rowWith (forb 2) 0=4 ∧ rowWith (forb 2) 1=3 ∧ rowWith (forb 2) 2=1 := by
    have bad1 : 1∈forb 2:=(forbid_two _).mpr (Or.inl ⟨0,by decide⟩)
    have bad2 : 2∈forb 2:=(forbid_two _).mpr (Or.inr ⟨0,by decide⟩)
    have bad3 : 3∈forb 2:=(forbid_two _).mpr (Or.inl ⟨1,by decide⟩)
    have bad5 : 5∈forb 2:=(forbid_two _).mpr (Or.inr ⟨1,by decide⟩)
    have bad6 : 6∈forb 2:=(forbid_two _).mpr (Or.inl ⟨2,by decide⟩)
    have ok4 : 4∉forb 2:=no_two_between (j:=2) (by decide) (by decide)
    have ok7 : 7∉forb 2:=no_two_between (j:=3) (by decide) (by decide)
    have ok8 : 8∉forb 2:=no_two_between (j:=3) (by decide) (by decide)
    have e0 : rowWith (forb 2) 0=4 := by
      apply force_candidate (forbid_window 2) 0 4 (by decide) (by omega) ok4
      intro v pos lt
      right
      simp only [pre,List.sum_nil,Nat.zero_add]
      interval_cases v <;> assumption
    have pre1 : pre (forb 2) 1=[4]:=by rw [show 1=0+1 from rfl,pre_append,e0];rfl
    have e1 : rowWith (forb 2) 1=3 := by
      apply force_candidate (forbid_window 2) 1 3 (by decide)
      · intro j hj
        have : j=0:=by omega
        simp [this,e0]
      · simpa [pre1] using ok7
      · intro v pos lt
        right;rw [pre1];interval_cases v <;> assumption
    have pre2 : pre (forb 2) 2=[4,3]:=by rw [show 2=1+1 from rfl,pre_append,pre1,e1];rfl
    refine ⟨e0,e1,?_⟩
    apply force_candidate (forbid_window 2) 2 1 (by decide)
    · intro j hj;interval_cases j <;> simp [e0,e1]
    · simpa [pre2] using ok8
    · omega

  have third_row (j : ℕ) (hj : 3≤j) : rowWith (forb 2) j=j+2 := by
    obtain ⟨e0,e1,e2⟩:=third_start
    have pre3 : pre (forb 2) 3=[4,3,1] := by
      rw [show 3=2+1 from rfl,pre_append,show 2=1+1 from rfl,pre_append,show 1=0+1 from rfl,pre_append]
      rw [e2,e1,e0];rfl
    apply tail_cert (forbid_window 2) 3 2 (by decide) _ _ _ _ j hj
    · intro i _;exact (forbid_two _).mpr (Or.inl ⟨i,rfl⟩)
    · intro i hi x hx
      apply no_two_between (j:=i+1)
      · rw [show i+2=(i+1)+1 from rfl,tri_step (i+1)] at hx
        omega
      · change x+1<tri (i+2);omega
    · intro v;rw [pre3];simp;omega
    · rw [pre3];decide

  have early_omission (n : ℕ) (lo : 2≤n) (hi : n≤3) :
      ∃! m : ℕ,0 < m ∧ ∀ k : ℕ,row n k ≠ m := by
    rcases (show n=2 ∨ n=3 by omega) with rfl|rfl
    · refine ⟨1,⟨by decide,?_⟩,?_⟩
      · intro k;change rowWith (forb 1) k≠1;rw [second_row];omega
      · intro m h
        by_contra ne
        have hm:=h.1
        have e:=h.2 (m-2)
        change rowWith (forb 1) (m-2)≠m at e
        rw [second_row] at e;omega
    · obtain ⟨e0,e1,e2⟩:=third_start
      refine ⟨2,⟨by decide,?_⟩,?_⟩
      · intro k
        change rowWith (forb 2) k≠2
        by_cases h : 3≤k
        · rw [third_row _ h];omega
        · interval_cases k <;> simp [e0,e1,e2]
      · intro m h
        have hm:=h.1
        have absent : ∀ k,rowWith (forb 2) k≠m:=h.2
        by_cases le : 5 ≤ m
        · have h:=absent (m-2)
          rw [third_row _ (by omega)] at h;omega
        · have ha:=absent 0
          have hb:=absent 1
          have hc:=absent 2
          omega

  have lowest {n m : ℕ} (h : 0 < m ∧ ∀ k : ℕ,row n k≠m)
      (unique : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row n k≠v) → v=m) : a n=m := by
    have eq : {v : ℕ | 0<v ∧ ∀ k : ℕ,row n k≠v}={m} := by
      ext v;constructor
      · intro hv;exact unique v hv
      · intro hv;have : v=m:=hv;simpa [this] using h
    simp [a,eq]

  have split_criterion :
      (type_of% @OMA.S_oeis_a399907.main) ↔
      (∀ n : ℕ,4≤n → 1<row n 0 ∧ ∀ k : ℕ,row n k≠row n 0-1) ∧
      (∀ n : ℕ,4≤n → ∀ v : ℕ,0<v → v≠row n 0-1 → ∃ k : ℕ,row n k=v) := by
    constructor
    · rintro ⟨holes,first⟩
      have vital (n : ℕ) (hn : 4≤n) :
          (0<row n 0-1 ∧ ∀ k : ℕ,row n k≠row n 0-1) ∧
          (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row n k≠v) → v=row n 0-1) := by
        obtain ⟨m,hm,huniq⟩:=holes n (by omega)
        have eq:=first n hn
        rw [lowest hm huniq] at eq
        change (m:ℤ)=(row n 0:ℤ)-1 at eq
        have pos:=hm.1
        have eval : m=row n 0-1:=by omega
        subst m;exact ⟨hm,huniq⟩
      constructor
      · intro n hn
        have h:=(vital n hn).1
        exact ⟨by omega,h.2⟩
      · intro n hn v pos ne
        by_contra! absence
        exact ne ((vital n hn).2 v ⟨pos,absence⟩)
    · rintro ⟨excluded,covered⟩
      have unique (n : ℕ) (hn : 4≤n) (v : ℕ) (hv : 0<v ∧ ∀ k : ℕ,row n k≠v) :
          v=row n 0-1 := by
        by_contra ne
        obtain ⟨k,e⟩:=covered n hn v hv.1 ne
        exact hv.2 k e
      constructor
      · intro n hn;by_cases hi : n≤3
        · exact early_omission n hn hi
        · have h:=excluded n (by omega)
          exact ⟨row n 0-1,⟨by omega,h.2⟩,unique n (by omega)⟩
      · intro n hn
        have h:=excluded n hn
        have h0 : 0<row n 0-1:=by omega
        rw [lowest ⟨h0,h.2⟩ (unique n hn)]
        change ((row n 0-1:ℕ):ℤ)=(row n 0:ℤ)-1
        omega

  let triangleFast (n : ℕ) := n*(n+1)/2

  have twice_tri (n : ℕ) : 2*tri n=n*(n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tri_step];nlinarith

  have tri_fast (n : ℕ) : tri n=triangleFast n := by
    unfold triangleFast
    rw [←twice_tri]
    omega

  let triIndex (x : ℕ) := ((8*x+1).sqrt-1)/2

  have triIndex_exact (j : ℕ) : triIndex (tri j)=j := by
    have twice:=twice_tri j
    have eq : 8*tri j+1=(2*j+1)^2:=by nlinarith
    simp only [triIndex,eq,Nat.sqrt_eq']
    omega

  let rayHit (x : ℕ) (t : ℕ × ℕ) : Bool :=
    let j:=triIndex (x+t.1)
    decide (t.2 ≤ j) && (triangleFast j == x+t.1)

  have ray_iff (x d b : ℕ) : rayHit x (d,b)=true ↔ ∃ j ≥ b,x+d=tri j := by
    simp only [rayHit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨ge,eq⟩;exact ⟨_,ge,by rw [tri_fast,eq]⟩
    · rintro ⟨j,ge,eq⟩
      rw [eq,triIndex_exact,←tri_fast]
      exact ⟨ge,rfl⟩

  let mask (E : List ℕ) (D : List (ℕ × ℕ)) (x : ℕ) : Bool :=
    E.contains x || D.any (rayHit x)

  have mask_iff (E : List ℕ) (D : List (ℕ × ℕ)) (x : ℕ) : mask E D x=true ↔
      x∈E ∨ ∃ p∈D,∃ j ≥ p.2,x+p.1=tri j := by
    simp only [mask,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true]
    constructor
    · rintro (hit|⟨⟨d,b⟩,mem,ray⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨_,mem,(ray_iff _ _ _).mp ray⟩
    · rintro (hit|⟨⟨d,b⟩,mem,ray⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨_,mem,(ray_iff _ _ _).mpr ray⟩

  let tailCheck (E : List ℕ) (D : List (ℕ×ℕ)) (L : List ℕ) (m : ℕ) : Bool :=
    let K:=L.length
    decide (0 < m ∧ m≤K+1) && (L.sum+m == triangleFast (K+1)) &&
    L.all (fun v => decide (0<v ∧ v≤K+1 ∧ v≠m)) &&
    (List.range (K+2)).all (fun v => v==0 || v==m || L.contains v) &&
    E.all (fun x => decide (x+m<triangleFast (K+2))) &&
    D.all (fun p => decide (p.1≤K+1 ∧ p.1≠m))

  let prefixTotals (L : List ℕ) := (List.range L.length).map (fun j => (L.take (j+1)).sum)

  have profile_step (n : ℕ) (E : List ℕ) (D : List (ℕ×ℕ))
      (faith : ∀ x,mask E D x=true ↔ x∈forb n)
      (triangle_row : (0,1)∈D) (L : List ℕ) (m : ℕ)
      (pfx : ∀ k ≤ L.length,pre (forb n) k=L.take k) (ct : tailCheck E D L m=true) :
      (∀ x,mask (E++prefixTotals L) ((m,L.length+2)::D) x=true ↔ x∈forb (n+1)) ∧
      (∀ k ≤ L.length,pre (forb n) k=L.take k) ∧
      (∀ j ≥ L.length,rowWith (forb n) j=j+2) ∧
      (∀ v : ℕ,(0<v ∧ ∀ j,rowWith (forb n) j≠v) ↔ v=m) := by
    have full : pre (forb n) L.length=L:=by simpa using pfx _ le_rfl
    simp only [tailCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ct
    obtain ⟨⟨⟨⟨⟨⟨small,ts⟩,e_sum⟩,contained⟩,cover⟩,efar⟩,dfar⟩:=ct
    have sum0 : (pre (forb n) L.length).sum+m=tri (L.length+1):=by rwa [full,tri_fast]
    have seen (v : ℕ) : v∈pre (forb n) L.length ↔ 0<v ∧ v≤L.length+1 ∧ v≠m := by
      rw [full]
      constructor
      · intro mem;exact contained v mem
      · rintro ⟨positive,less,ne⟩
        have test:=cover v (List.mem_range.mpr (by omega))
        simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at test
        rcases test with (e|e)|e
        · omega
        · contradiction
        · exact e
    have tail : ∀ j ≥ L.length,rowWith (forb n) j=j+2 := by
      apply tail_cert (forbid_window n) _ m ts _ _ seen sum0
      · intro j _
        apply (faith _).mp
        apply (mask_iff ..).mpr
        exact Or.inr ⟨(0,1),triangle_row,j+1,by omega,by simp⟩
      · intro j hj x eq hit
        have hmask:=(mask_iff ..).mp ((faith _).mpr hit)
        rcases hmask with e|⟨⟨d,b⟩,mem,t,_,e⟩
        · have early:=efar x e
          rw [←tri_fast] at early
          have :=tri_mono.monotone (show L.length+2 ≤ j+2 by omega)
          omega
        · obtain ⟨maxd,diff⟩:=dfar _ mem
          change d≤L.length+1 at maxd
          change d≠m at diff
          change x+d=tri t at e
          have low : j+2 ≤ t := by
            by_contra! less
            have cap:=tri_mono.monotone (show t ≤ j+1 by omega)
            have step:=tri_step (j+1)
            change tri (j+2)=tri (j+1)+(j+2) at step
            omega
          have hi : t ≤ j+2 := by
            by_contra! greater
            have cap:=tri_mono.monotone (show j+3 ≤ t by omega)
            have step:=tri_step (j+2)
            change tri (j+3)=tri (j+2)+(j+3) at step
            omega
          obtain rfl : t=j+2:=by omega
          omega
    have total (j : ℕ) (hj : L.length ≤ j) : (pre (forb n) j).sum+m=tri (j+1) := by
      induction j,hj using Nat.le_induction with
      | base => exact sum0
      | succ j hj ih => rw [pre_append,List.sum_append,List.sum_singleton,tail _ hj,tri_step (j+1)];omega
    refine ⟨?_,pfx,tail,?_⟩
    · intro x
      change _ ↔ x∈forb n ∪ psums (rowWith (forb n))
      rw [Set.mem_union,←faith,mask_iff,mask_iff]
      simp only [List.mem_append,List.mem_cons] 
      have part : x∈psums (rowWith (forb n)) ↔ x∈prefixTotals L ∨
          ∃ j ≥ L.length+2,x+m=tri j := by
        constructor
        · rintro ⟨i,ei⟩
          rw [←pre_sum] at ei
          by_cases short : i<L.length
          · left;apply List.mem_map.mpr;refine ⟨i,List.mem_range.mpr short,?_⟩
            rw [←pfx (i+1) (by omega)];exact ei.symm
          · right;refine ⟨i+2,by omega,?_⟩
            rw [ei];exact total (i+1) (by omega)
        · rintro (h|⟨j,hj,eq⟩)
          · obtain ⟨i,mem,eq⟩:=List.mem_map.mp h
            have smalli:=List.mem_range.mp mem
            refine ⟨i,?_⟩
            rw [←pre_sum,pfx _ (by omega)];exact eq.symm
          · refine ⟨j-2,?_⟩
            rw [←pre_sum]
            have ht:=total (j-2+1) (by omega)
            rw [show j-2+1+1=j by omega] at ht
            omega
      rw [part]
      constructor
      · rintro ((h|h)|⟨p,(rfl|h),j,ge,eq⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j,ge,eq⟩)
        · exact Or.inl (Or.inr ⟨_,h,j,ge,eq⟩)
      · rintro ((h|h)|(h|⟨j,ge,eq⟩))
        · exact Or.inl (Or.inl h)
        · obtain ⟨p,mem,j,ge,eq⟩:=h;exact Or.inr ⟨p,Or.inr mem,j,ge,eq⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨_,Or.inl rfl,j,ge,eq⟩
    · intro v
      constructor
      · rintro ⟨pos,absent⟩
        by_contra diff
        by_cases size : v ≤ L.length+1
        · obtain ⟨i,_,eq⟩:=(pre_mem _ _ _).mp ((seen v).mpr ⟨pos,size,diff⟩)
          exact absent i eq
        · have miss:=absent (v-2)
          rw [tail _ (by omega)] at miss;omega
      · intro same;subst v
        refine ⟨small,fun j eq => ?_⟩
        by_cases short : j<L.length
        · exact ((seen m).mp ((pre_mem _ _ _).mpr ⟨j,short,eq⟩)).2.2 rfl
        · rw [tail _ (by omega)] at eq;omega

  let encBits (l : List ℕ) : ℕ := l.foldr (fun x r => 2^x ||| r) 0

  have bits_mem (l : List ℕ) (v : ℕ) : (encBits l).testBit v=true ↔ v∈l := by
    induction l with
    | nil => simp [encBits]
    | cons h t ih =>
      change (2^h ||| encBits t).testBit v=true ↔ _
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
      tauto

  let checkStep (b : ℕ→Bool) (bs s : ℕ) (z : ℕ×List ℕ) : Bool :=
    let v:=z.1
    let lower:=2^v-1
    decide (0<v) && !bs.testBit v && !b (s+v) &&
    z.2.all (fun q => b (s+q)) && ((((bs ||| encBits z.2 ||| 1) &&& lower)) == lower)

  let runSteps (b : ℕ→Bool) (c : List (ℕ×List ℕ)) (bs s : ℕ) : Bool :=
    c.foldr (fun pair rest u a => checkStep b u a pair && rest (u ||| 2^pair.1) (a+pair.1))
      (fun _ _ => true) bs s

  have run_correct (F : Set ℕ) {r : ℕ} (w : window F r) (b : ℕ→Bool)
      (faith : ∀ x,b x=true ↔ x∈F) (c : List (ℕ×List ℕ)) (ok : runSteps b c 0 0=true) :
      ∀ k ≤ c.length,pre F k=(c.map Prod.fst).take k := by
    have go (C : List (ℕ×List ℕ)) (k bs s : ℕ) (hs : (pre F k).sum=s)
        (hu : ∀ v,bs.testBit v=true ↔ v∈pre F k) (h : runSteps b C bs s=true) :
        ∀ i ≤ C.length,pre F (k+i)=pre F k ++ (C.map Prod.fst).take i := by
      induction C generalizing k bs s with
      | nil => simp
      | cons item rest ih =>
        rcases item with ⟨v,Z⟩
        change (checkStep b bs s (v,Z) && runSteps b rest (bs ||| 2^v) (s+v))=true at h
        rw [Bool.and_eq_true] at h
        obtain ⟨first,remaining⟩:=h
        simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,beq_iff_eq] at first
        obtain ⟨⟨⟨⟨pos,fresh⟩,free⟩,bad⟩,cover⟩:=first
        have value : rowWith F k=v := by
          apply force_candidate w k v pos
          · intro j lt e
            have yes:=(hu v).mpr ((pre_mem _ _ _).mpr ⟨j,lt,e⟩)
            rw [fresh] at yes;contradiction
          · rw [hs];intro e;have yes:=(faith _).mpr e;rw [free] at yes;contradiction
          · intro q qp qv
            have bit:=congrArg (fun u : ℕ => u.testBit q) cover
            simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true qv,
              Bool.and_true,Bool.or_eq_true,bits_mem,Nat.testBit_one_eq_true_iff_self_eq_zero] at bit
            rcases bit with (used|skip)|zero
            · exact Or.inl ((pre_mem _ _ _).mp ((hu _).mp used))
            · right;rw [hs];exact (faith _).mp (bad q skip)
            · omega
        have next : pre F (k+1)=pre F k++[v]:=by rw [pre_append,value]
        have nhs : (pre F (k+1)).sum=s+v:=by simp [next,hs]
        have nhu (u : ℕ) : (bs ||| 2^v).testBit u=true ↔ u∈pre F (k+1) := by
          rw [next]
          simp only [Nat.testBit_or,Bool.or_eq_true,hu,Nat.testBit_two_pow,decide_eq_true_eq,
            List.mem_append,List.mem_singleton];tauto
        intro i hi;cases i with
        | zero => simp
        | succ i =>
          have recu:=ih (k+1) _ _ nhs nhu remaining i (by simpa using hi)
          rw [show k+(i+1)=(k+1)+i by omega,recu,next]
          simp
    intro k hk
    simpa [pre] using go c 0 0 0 rfl (by simp [pre]) ok k hk

  let maskBits (E : ℕ) (D : List (ℕ×ℕ)) (x : ℕ) : Bool := E.testBit x || D.any (rayHit x)

  have bits_equiv (E : List ℕ) (D : List (ℕ×ℕ)) (b : ℕ) (hb : b=encBits E) (x : ℕ) :
      maskBits b D x=true ↔ mask E D x=true := by
    simp only [hb,maskBits,mask,Bool.or_eq_true,List.contains_iff_mem,bits_mem]

  have numerical_range : ∀ n : ℕ,2 ≤ n → n ≤ 12 →
      let m:=([1,2,10,16,29,39,51,74,101,129,131] : List ℕ)[n-2]?.getD 0
      (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row n k≠v) ↔ v=m) ∧
      a n=m ∧ (4≤n → row n 0=m+1) ∧ ∀ k ≥ max 3 m,row n k=k+2 := by
    have base : ∀ x,mask [] [(0,1)] x=true ↔ x∈forb 1 := by
      intro x;rw [mask_iff,forbid_one]
      simp only [List.not_mem_nil,false_or,List.mem_singleton]
      constructor
      · rintro ⟨_,rfl,j,lower,eq⟩
        change 1 ≤ j at lower
        change x+0=tri j at eq
        exact ⟨j-1,by simpa [show j-1+1=j by omega] using eq⟩
      · rintro ⟨j,eq⟩;exact ⟨(0,1),rfl,j+1,Nat.le_add_left 1 j,by simpa using eq⟩
    let e2 : List ℕ:=[]
    let d2 : List (ℕ×ℕ):=[(0,1)]
    let l2 : List ℕ:=[]
    let c2 : List (ℕ×List ℕ):=[]
    let b2 : ℕ:=0x0
    have bits2 : b2=encBits e2:=by decide +kernel
    have faith2 : ∀ x,maskBits b2 d2 x=true ↔ x∈forb 1:=fun x => (bits_equiv e2 d2 b2 bits2 x).trans (base x)
    have checked2:=run_correct _ (forbid_window 1) (maskBits b2 d2) faith2 c2 (by decide +kernel)
    have p2:=profile_step 1 e2 d2 (by exact base) (by decide +kernel) l2 1 (by exact checked2) (by decide +kernel)
    have result2 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 2 k≠v) ↔ v=1) ∧ a 2=1 ∧ (4≤2 → row 2 0=1+1) ∧ ∀ k ≥ max 3 1,row 2 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 2 k≠v) ↔ v=1:=p2.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · omega
      · intro j hj;apply p2.2.2.1;change 0 ≤ j;omega
    let e3 : List ℕ:=e2++prefixTotals l2
    let d3 : List (ℕ×ℕ):=(1,l2.length+2)::d2
    let l3 : List ℕ:=[4,3,1]
    let c3 : List (ℕ×List ℕ):=[(4,[1,2,3]),(3,[1,2]),(1,[])]
    let b3 : ℕ:=0x0
    have bits3 : b3=encBits e3:=by decide +kernel
    have faith3 : ∀ x,maskBits b3 d3 x=true ↔ x∈forb 2:=fun x => (bits_equiv e3 d3 b3 bits3 x).trans (p2.1 x)
    have checked3:=run_correct _ (forbid_window 2) (maskBits b3 d3) faith3 c3 (by decide +kernel)
    have p3:=profile_step 2 e3 d3 (by exact p2.1) (by decide +kernel) l3 2 (by exact checked3) (by decide +kernel)
    have result3 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 3 k≠v) ↔ v=2) ∧ a 3=2 ∧ (4≤3 → row 3 0=2+1) ∧ ∀ k ≥ max 3 2,row 3 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 3 k≠v) ↔ v=2:=p3.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · omega
      · intro j hj;apply p3.2.2.1;change 3 ≤ j;omega
    let e4 : List ℕ:=e3++prefixTotals l3
    let d4 : List (ℕ×ℕ):=(2,l3.length+2)::d3
    let l4 : List ℕ:=[11,1,4,2,5,6,3,7,8,9]
    let c4 : List (ℕ×List ℕ):=[(11,[1,2,3,4,5,6,7,8,9,10]),(1,[]),(4,[2,3]),(2,[]),(5,[3]),(6,[3]),(3,[]),(7,[]),(8,[]),(9,[])]
    let b4 : ℕ:=0x190
    have bits4 : b4=encBits e4:=by decide +kernel
    have faith4 : ∀ x,maskBits b4 d4 x=true ↔ x∈forb 3:=fun x => (bits_equiv e4 d4 b4 bits4 x).trans (p3.1 x)
    have checked4:=run_correct _ (forbid_window 3) (maskBits b4 d4) faith4 c4 (by decide +kernel)
    have p4:=profile_step 3 e4 d4 (by exact p3.1) (by decide +kernel) l4 10 (by exact checked4) (by decide +kernel)
    have result4 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 4 k≠v) ↔ v=10) ∧ a 4=10 ∧ (4≤4 → row 4 0=10+1) ∧ ∀ k ≥ max 3 10,row 4 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 4 k≠v) ↔ v=10:=p4.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p4.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 4 0]=[11] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p4.2.2.1;change 10 ≤ j;omega
    let e5 : List ℕ:=e4++prefixTotals l4
    let d5 : List (ℕ×ℕ):=(10,l4.length+2)::d4
    let l5 : List ℕ:=[17,5,2,1,6,7,3,8,9,4,10,11,13,12,14,15]
    let c5 : List (ℕ×List ℕ):=[(17,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(5,[1,2,3,4]),(2,[1]),(1,[]),(6,[3,4]),(7,[3,4]),(3,[]),(8,[4]),(9,[4]),(4,[]),(10,[]),(11,[]),(13,[12]),(12,[]),(14,[]),(15,[])]
    let b5 : ℕ:=0x100808120851990
    have bits5 : b5=encBits e5:=by decide +kernel
    have faith5 : ∀ x,maskBits b5 d5 x=true ↔ x∈forb 4:=fun x => (bits_equiv e5 d5 b5 bits5 x).trans (p4.1 x)
    have checked5:=run_correct _ (forbid_window 4) (maskBits b5 d5) faith5 c5 (by decide +kernel)
    have p5:=profile_step 4 e5 d5 (by exact p4.1) (by decide +kernel) l5 16 (by exact checked5) (by decide +kernel)
    have result5 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 5 k≠v) ↔ v=16) ∧ a 5=16 ∧ (4≤5 → row 5 0=16+1) ∧ ∀ k ≥ max 3 16,row 5 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 5 k≠v) ↔ v=16:=p5.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p5.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 5 0]=[17] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p5.2.2.1;change 16 ≤ j;omega
    let e6 : List ℕ:=e5++prefixTotals l5
    let d6 : List (ℕ×ℕ):=(16,l5.length+2)::d5
    let l6 : List ℕ:=[30,3,4,5,6,2,1,8,10,11,7,12,13,9,17,16,14,15,18,19,20,21,22,23,24,25,26,27,28]
    let c6 : List (ℕ×List ℕ):=[(30,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]),(3,[1,2]),(4,[1,2]),(5,[1,2]),(6,[1,2]),(2,[1]),(1,[]),(8,[7]),(10,[7,9]),(11,[7,9]),(7,[]),(12,[9]),(13,[9]),(9,[]),(17,[14,15,16]),(16,[14,15]),(14,[]),(15,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[])]
    let b6 : ℕ:=0x2000400100100080100450282c1a3c71990
    have bits6 : b6=encBits e6:=by decide +kernel
    have faith6 : ∀ x,maskBits b6 d6 x=true ↔ x∈forb 5:=fun x => (bits_equiv e6 d6 b6 bits6 x).trans (p5.1 x)
    have checked6:=run_correct _ (forbid_window 5) (maskBits b6 d6) faith6 c6 (by decide +kernel)
    have p6:=profile_step 5 e6 d6 (by exact p5.1) (by decide +kernel) l6 29 (by exact checked6) (by decide +kernel)
    have result6 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 6 k≠v) ↔ v=29) ∧ a 6=29 ∧ (4≤6 → row 6 0=29+1) ∧ ∀ k ≥ max 3 29,row 6 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 6 k≠v) ↔ v=29:=p6.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p6.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 6 0]=[30] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p6.2.2.1;change 29 ≤ j;omega
    let e7 : List ℕ:=e6++prefixTotals l6
    let d7 : List (ℕ×ℕ):=(29,l6.length+2)::d6
    let l7 : List ℕ:=[40,6,11,3,1,2,4,7,5,9,10,8,17,16,18,15,12,13,14,21,22,19,20,23,24,25,26,27,28,29,30,31,32,34,33,35,36,37,38]
    let c7 : List (ℕ×List ℕ):=[(40,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]),(6,[1,2,3,4,5]),(11,[1,2,3,4,5,7,8,9,10]),(3,[1,2]),(1,[]),(2,[]),(4,[]),(7,[5]),(5,[]),(9,[8]),(10,[8]),(8,[]),(17,[12,13,14,15,16]),(16,[12,13,14,15]),(18,[12,13,14,15]),(15,[12,13,14]),(12,[]),(13,[]),(14,[]),(21,[19,20]),(22,[19,20]),(19,[]),(20,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(34,[33]),(33,[]),(35,[]),(36,[]),(37,[]),(38,[])]
    let b7 : ℕ:=0x10000001000000200000080000040000040000080000200001000010000200008001000400060006011009008901204d0f86e3e3c71990
    have bits7 : b7=encBits e7:=by decide +kernel
    have faith7 : ∀ x,maskBits b7 d7 x=true ↔ x∈forb 6:=fun x => (bits_equiv e7 d7 b7 bits7 x).trans (p6.1 x)
    have checked7:=run_correct _ (forbid_window 6) (maskBits b7 d7) faith7 c7 (by decide +kernel)
    have p7:=profile_step 6 e7 d7 (by exact p6.1) (by decide +kernel) l7 39 (by exact checked7) (by decide +kernel)
    have result7 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 7 k≠v) ↔ v=39) ∧ a 7=39 ∧ (4≤7 → row 7 0=39+1) ∧ ∀ k ≥ max 3 39,row 7 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 7 k≠v) ↔ v=39:=p7.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p7.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 7 0]=[40] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p7.2.2.1;change 39 ≤ j;omega
    let e8 : List ℕ:=e7++prefixTotals l7
    let d8 : List (ℕ×ℕ):=(39,l7.length+2)::d7
    let l8 : List ℕ:=[52,18,1,2,9,3,7,5,4,6,8,10,15,16,11,12,13,14,17,19,20,23,22,21,24,27,28,25,26,29,30,31,32,33,34,35,36,37,38,40,39,41,42,43,45,44,46,47,48,49,50]
    let c8 : List (ℕ×List ℕ):=[(52,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]),(18,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]),(1,[]),(2,[]),(9,[3,4,5,6,7,8]),(3,[]),(7,[4,5,6]),(5,[4]),(4,[]),(6,[]),(8,[]),(10,[]),(15,[11,12,13,14]),(16,[11,12,13,14]),(11,[]),(12,[]),(13,[]),(14,[]),(17,[]),(19,[]),(20,[]),(23,[21,22]),(22,[21]),(21,[]),(24,[]),(27,[25,26]),(28,[25,26]),(25,[]),(26,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(40,[39]),(39,[]),(41,[]),(42,[]),(43,[]),(45,[44]),(44,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[])]
    let b8 : ℕ:=0x20000000008000000004000000004000000008000000040000000100000001000000020000000800000040100004010000802000200800100400100400200802002040010100100802200180110024000e000e01140d01898528ff0fc7e3e3c71990
    have bits8 : b8=encBits e8:=by decide +kernel
    have faith8 : ∀ x,maskBits b8 d8 x=true ↔ x∈forb 7:=fun x => (bits_equiv e8 d8 b8 bits8 x).trans (p7.1 x)
    have checked8:=run_correct _ (forbid_window 7) (maskBits b8 d8) faith8 c8 (by decide +kernel)
    have p8:=profile_step 7 e8 d8 (by exact p7.1) (by decide +kernel) l8 51 (by exact checked8) (by decide +kernel)
    have result8 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 8 k≠v) ↔ v=51) ∧ a 8=51 ∧ (4≤8 → row 8 0=51+1) ∧ ∀ k ≥ max 3 51,row 8 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 8 k≠v) ↔ v=51:=p8.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p8.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 8 0]=[52] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p8.2.2.1;change 51 ≤ j;omega
    let e9 : List ℕ:=e8++prefixTotals l8
    let d9 : List (ℕ×ℕ):=(51,l8.length+2)::d8
    let l9 : List ℕ:=[75,9,2,7,1,6,11,3,10,4,5,8,17,15,12,13,14,16,18,19,21,22,23,25,24,20,26,27,28,29,30,31,32,33,35,34,37,40,39,36,38,42,41,43,45,44,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73]
    let c9 : List (ℕ×List ℕ):=[(75,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74]),(9,[1,2,3,4,5,6,7,8]),(2,[1]),(7,[1,3,4,5,6]),(1,[]),(6,[3,4,5]),(11,[3,4,5,8,10]),(3,[]),(10,[4,5,8]),(4,[]),(5,[]),(8,[]),(17,[12,13,14,15,16]),(15,[12,13,14]),(12,[]),(13,[]),(14,[]),(16,[]),(18,[]),(19,[]),(21,[20]),(22,[20]),(23,[20]),(25,[20,24]),(24,[20]),(20,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(35,[34]),(34,[]),(37,[36]),(40,[36,38,39]),(39,[36,38]),(36,[]),(38,[]),(42,[41]),(41,[]),(43,[]),(45,[44]),(44,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(62,[]),(63,[]),(64,[]),(65,[]),(66,[]),(67,[]),(68,[]),(69,[]),(70,[]),(71,[]),(72,[]),(73,[])]
    let b9 : ℕ:=0x800000000000200000000000100000000000100000000000200000000000800000000008000000000040000000000800000000020000000001000000000200000000020020000008008000004004000004004000008008000020040000100100001001000020020000800800040040110004018000802800200900100500100c00202802006040050100900842210188118034001e002e091c2f11ad87e8ff1fc7e3e3c71990
    have bits9 : b9=encBits e9:=by decide +kernel
    have faith9 : ∀ x,maskBits b9 d9 x=true ↔ x∈forb 8:=fun x => (bits_equiv e9 d9 b9 bits9 x).trans (p8.1 x)
    have checked9:=run_correct _ (forbid_window 8) (maskBits b9 d9) faith9 c9 (by decide +kernel)
    have p9:=profile_step 8 e9 d9 (by exact p8.1) (by decide +kernel) l9 74 (by exact checked9) (by decide +kernel)
    have result9 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 9 k≠v) ↔ v=74) ∧ a 9=74 ∧ (4≤9 → row 9 0=74+1) ∧ ∀ k ≥ max 3 74,row 9 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 9 k≠v) ↔ v=74:=p9.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p9.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 9 0]=[75] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p9.2.2.1;change 74 ≤ j;omega
    let e10 : List ℕ:=e9++prefixTotals l9
    let d10 : List (ℕ×ℕ):=(74,l9.length+2)::d9
    let l10 : List ℕ:=[102,7,4,3,1,10,2,13,5,12,6,11,15,8,14,9,16,17,22,18,19,20,23,25,21,24,27,28,26,29,30,31,33,32,34,35,36,37,38,39,40,41,42,43,44,46,45,47,48,50,51,49,52,53,54,55,56,57,58,59,60,61,62,63,65,64,66,67,68,70,69,71,72,73,74,76,75,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100]
    let c10 : List (ℕ×List ℕ):=[(102,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101]),(7,[1,2,3,4,5,6]),(4,[1,2,3]),(3,[1,2]),(1,[]),(10,[2,5,6,8,9]),(2,[]),(13,[5,6,8,9,11,12]),(5,[]),(12,[6,8,9,11]),(6,[]),(11,[8,9]),(15,[8,9,14]),(8,[]),(14,[9]),(9,[]),(16,[]),(17,[]),(22,[18,19,20,21]),(18,[]),(19,[]),(20,[]),(23,[21]),(25,[21,24]),(21,[]),(24,[]),(27,[26]),(28,[26]),(26,[]),(29,[]),(30,[]),(31,[]),(33,[32]),(32,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(46,[45]),(45,[]),(47,[]),(48,[]),(50,[49]),(51,[49]),(49,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(62,[]),(63,[]),(65,[64]),(64,[]),(66,[]),(67,[]),(68,[]),(70,[69]),(69,[]),(71,[]),(72,[]),(73,[]),(74,[]),(76,[75]),(75,[]),(77,[]),(78,[]),(79,[]),(80,[]),(81,[]),(82,[]),(83,[]),(84,[]),(85,[]),(86,[]),(87,[]),(88,[]),(89,[]),(90,[]),(91,[]),(92,[]),(93,[]),(94,[]),(95,[]),(96,[]),(97,[]),(98,[]),(99,[]),(100,[])]
    let b10 : ℕ:=0x10000000000000000008000000000000000008000000000000000010000000000000000040000000000000000200000000000000002000000000000000040000000000000001000000000000000080000000000000008000000000000001000000000000000400000000000000200000000000000200000000000000400000000000001000000000000008000000000000080000000000001000000000000040000000000002000000000000200000000000040000080000010000020000008000010000008000010000010000020000040000080000400000800002000004000040000080002000002000080000100020000020020000002006000000800c00000400600000400c0000080180000200c0000100900001011000020420000820800042040110404018100803800201900100d00101c00206802026040450110901842610388318074003e213e0d9c3f71fd8fe8ff1fc7e3e3c71990
    have bits10 : b10=encBits e10:=by decide +kernel
    have faith10 : ∀ x,maskBits b10 d10 x=true ↔ x∈forb 9:=fun x => (bits_equiv e10 d10 b10 bits10 x).trans (p9.1 x)
    have checked10:=run_correct _ (forbid_window 9) (maskBits b10 d10) faith10 c10 (by decide +kernel)
    have p10:=profile_step 9 e10 d10 (by exact p9.1) (by decide +kernel) l10 101 (by exact checked10) (by decide +kernel)
    have result10 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 10 k≠v) ↔ v=101) ∧ a 10=101 ∧ (4≤10 → row 10 0=101+1) ∧ ∀ k ≥ max 3 101,row 10 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 10 k≠v) ↔ v=101:=p10.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p10.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 10 0]=[102] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p10.2.2.1;change 101 ≤ j;omega
    let e11 : List ℕ:=e10++prefixTotals l10
    let d11 : List (ℕ×ℕ):=(101,l10.length+2)::d10
    let l11 : List ℕ:=[130,1,13,2,3,11,4,14,8,7,9,5,10,16,6,17,12,19,15,18,22,21,20,26,28,23,24,25,29,27,31,30,32,33,35,34,36,38,37,39,40,41,45,42,43,44,46,47,48,49,50,52,51,53,55,54,56,57,58,59,60,61,62,63,66,67,64,65,68,69,70,71,72,73,74,75,76,77,79,78,80,81,82,84,83,85,86,87,88,90,89,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,115,114,116,117,118,119,120,121,122,123,124,125,126,127,128]
    let c11 : List (ℕ×List ℕ):=[(130,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129]),(1,[]),(13,[2,3,4,5,6,7,8,9,10,11,12]),(2,[]),(3,[]),(11,[4,5,6,7,8,9,10]),(4,[]),(14,[5,6,7,8,9,10,12]),(8,[5,6,7]),(7,[5,6]),(9,[5,6]),(5,[]),(10,[6]),(16,[6,12,15]),(6,[]),(17,[12,15]),(12,[]),(19,[15,18]),(15,[]),(18,[]),(22,[20,21]),(21,[20]),(20,[]),(26,[23,24,25]),(28,[23,24,25,27]),(23,[]),(24,[]),(25,[]),(29,[27]),(27,[]),(31,[30]),(30,[]),(32,[]),(33,[]),(35,[34]),(34,[]),(36,[]),(38,[37]),(37,[]),(39,[]),(40,[]),(41,[]),(45,[42,43,44]),(42,[]),(43,[]),(44,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(52,[51]),(51,[]),(53,[]),(55,[54]),(54,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(62,[]),(63,[]),(66,[64,65]),(67,[64,65]),(64,[]),(65,[]),(68,[]),(69,[]),(70,[]),(71,[]),(72,[]),(73,[]),(74,[]),(75,[]),(76,[]),(77,[]),(79,[78]),(78,[]),(80,[]),(81,[]),(82,[]),(84,[83]),(83,[]),(85,[]),(86,[]),(87,[]),(88,[]),(90,[89]),(89,[]),(91,[]),(92,[]),(93,[]),(94,[]),(95,[]),(96,[]),(97,[]),(98,[]),(99,[]),(100,[]),(101,[]),(102,[]),(103,[]),(104,[]),(105,[]),(106,[]),(107,[]),(108,[]),(109,[]),(110,[]),(111,[]),(112,[]),(113,[]),(115,[114]),(114,[]),(116,[]),(117,[]),(118,[]),(119,[]),(120,[]),(121,[]),(122,[]),(123,[]),(124,[]),(125,[]),(126,[]),(127,[]),(128,[])]
    let b11 : ℕ:=0x10000000000000000000000001000000000000000000000000200000000000000000000000080000000000000000000000040000000000000000000000040000000000000000000000080000000000000000000000200000000000000000000001000000000000000000000010000000000000000000000200000000000000000000008000000000000000000000400000000000000000000040000000000000000000008000000000000000000002000000000000000000001000000000000000000001000000000000000000002000000000000000000008000000000000000000040000000000000000000400000000000000000008000000000000000000200000000000000000010000000000000000002000000000000000000200000000000000000080000010000000000040000008000000000040000008000000000080000010000000000400000040000000001000000200000000010000002000000000200000040000000008000001000000000800000080000000040000008000000008000001000000002000000400000001000000200000001000000200000002000000400000008000001000000040000008000000400000080000008000001000000200000040000010000002000001000000200000800000040000180000010000060000008000050000008000090000010000420000040001080000400010800002000204000040008080002000402000080040100020008020020002002006001000800c01000400602000400c0800080188000200c4000100980001013000020520000860800046040110c04018900807800203900104d00141c00a068220260c0454110d03842e1838931a0f4087e23be3fbc7f71fd8fe8ff1fc7e3e3c71990
    have bits11 : b11=encBits e11:=by decide +kernel
    have faith11 : ∀ x,maskBits b11 d11 x=true ↔ x∈forb 10:=fun x => (bits_equiv e11 d11 b11 bits11 x).trans (p10.1 x)
    have checked11:=run_correct _ (forbid_window 10) (maskBits b11 d11) faith11 c11 (by decide +kernel)
    have p11:=profile_step 10 e11 d11 (by exact p10.1) (by decide +kernel) l11 129 (by exact checked11) (by decide +kernel)
    have result11 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 11 k≠v) ↔ v=129) ∧ a 11=129 ∧ (4≤11 → row 11 0=129+1) ∧ ∀ k ≥ max 3 129,row 11 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 11 k≠v) ↔ v=129:=p11.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p11.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 11 0]=[130] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p11.2.2.1;change 129 ≤ j;omega
    let e12 : List ℕ:=e11++prefixTotals l11
    let d12 : List (ℕ×ℕ):=(129,l11.length+2)::d11
    let l12 : List ℕ:=[132,13,3,2,12,1,14,4,6,8,9,10,5,7,15,16,21,11,22,18,17,20,19,25,28,23,24,26,30,29,27,35,36,31,34,32,33,37,38,39,40,41,44,45,42,43,46,47,48,49,50,51,52,53,54,56,57,55,58,60,59,61,62,63,65,67,68,64,66,69,70,71,72,73,74,75,76,77,78,80,79,81,82,83,85,84,86,87,88,89,91,90,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,116,115,117,118,119,120,121,122,123,124,125,126,127,128,130,129]
    let c12 : List (ℕ×List ℕ):=[(132,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131]),(13,[1,2,3,4,5,6,7,8,9,10,11,12]),(3,[1,2]),(2,[1]),(12,[1,4,5,6,7,8,9,10,11]),(1,[]),(14,[4,5,6,7,8,9,10,11]),(4,[]),(6,[5]),(8,[5,7]),(9,[5,7]),(10,[5,7]),(5,[]),(7,[]),(15,[11]),(16,[11]),(21,[11,17,18,19,20]),(11,[]),(22,[17,18,19,20]),(18,[17]),(17,[]),(20,[19]),(19,[]),(25,[23,24]),(28,[23,24,26,27]),(23,[]),(24,[]),(26,[]),(30,[27,29]),(29,[27]),(27,[]),(35,[31,32,33,34]),(36,[31,32,33,34]),(31,[]),(34,[32,33]),(32,[]),(33,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(44,[42,43]),(45,[42,43]),(42,[]),(43,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(56,[55]),(57,[55]),(55,[]),(58,[]),(60,[59]),(59,[]),(61,[]),(62,[]),(63,[]),(65,[64]),(67,[64,66]),(68,[64,66]),(64,[]),(66,[]),(69,[]),(70,[]),(71,[]),(72,[]),(73,[]),(74,[]),(75,[]),(76,[]),(77,[]),(78,[]),(80,[79]),(79,[]),(81,[]),(82,[]),(83,[]),(85,[84]),(84,[]),(86,[]),(87,[]),(88,[]),(89,[]),(91,[90]),(90,[]),(92,[]),(93,[]),(94,[]),(95,[]),(96,[]),(97,[]),(98,[]),(99,[]),(100,[]),(101,[]),(102,[]),(103,[]),(104,[]),(105,[]),(106,[]),(107,[]),(108,[]),(109,[]),(110,[]),(111,[]),(112,[]),(113,[]),(114,[]),(116,[115]),(115,[]),(117,[]),(118,[]),(119,[]),(120,[]),(121,[]),(122,[]),(123,[]),(124,[]),(125,[]),(126,[]),(127,[]),(128,[]),(130,[129]),(129,[])]
    let b12 : ℕ:=0x40000000000000000000000000000000400000000000000000000000000000008000000000000000000000000000000200000000000000000000000000000010000000000000000000000000000001000000000000000000000000000000200000000000000000000000000000080000000000000000000000000000040000000000000000000000000000040000000000000000000000000000080000000000000000000000000000200000000000000000000000000001000000000000000000000000000010000000000000000000000000000400000000000000000000000000008000000000000000000000000000400000000000000000000000000040000000000000000000000000008000000000000000000000000002000000000000000000000000001000000000000000000000000001000000000000000000000000002000000000000000000000000008000000000000000000000000040000000000000000000000000400000000000000000000000008000000000000000000000000200000000000000000000000010000001000000000000000001000000100000000000000000200000020000000000000000080000008000000000000000040000004000000000000000040000004000000000000000080000008000000000000000200000020000000000000001000000100000000000000010000001000000000000000200000020000000000000010000000800000000000000400000040000000000000040000004000000000000008000000800000000000002000000200000000000001000000100000000000002000000100000000000002000000200000000000008000000800000000000040000004000000000000400000040000000000010000000800000000000200000020000000000010000001000000000001000000200000000000200000020000000000080000008000001000040000004000000800040000004000000800080000008000001000200000040000004001000000100000020010000001000000200800000020000004080000000800000101000000080000008040000004000000808000000800000102000000200000041000000100000021000000100000022000000200000048000000800000140000004000000c000000400000180000008000003000000200000140000010000022000001000002200000800000840000180000410000060000408000050000808000090002010000420020040001080400400010810002000204080040008084002000402400080040180020008060020002012006001010800c01040400602080400c0840080188400200c50001009a0001017000020720000960800146040310c0403890080f800283900504d01141c40a0e8221261c045c310d238c6e3878d31b1f42d7e2fbe3fbc7f71fd8fe8ff1fc7e3e3c71990
    have bits12 : b12=encBits e12:=by decide +kernel
    have faith12 : ∀ x,maskBits b12 d12 x=true ↔ x∈forb 11:=fun x => (bits_equiv e12 d12 b12 bits12 x).trans (p11.1 x)
    have checked12:=run_correct _ (forbid_window 11) (maskBits b12 d12) faith12 c12 (by decide +kernel)
    have p12:=profile_step 11 e12 d12 (by exact p11.1) (by decide +kernel) l12 131 (by exact checked12) (by decide +kernel)
    have result12 : (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 12 k≠v) ↔ v=131) ∧ a 12=131 ∧ (4≤12 → row 12 0=131+1) ∧ ∀ k ≥ max 3 131,row 12 k=k+2 := by
      have hole : ∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row 12 k≠v) ↔ v=131:=p12.2.2.2
      refine ⟨hole,lowest ((hole _).mpr rfl) (fun v h => (hole v).mp h),?_,?_⟩
      · intro _
        have init:=p12.2.1 1 (by decide +kernel)
        rw [show 1=0+1 from rfl,pre_append] at init
        change [row 12 0]=[132] at init
        exact (List.cons.inj init).1
      · intro j hj;apply p12.2.2.1;change 131 ≤ j;omega
    intro n lo hi;interval_cases n <;> first | exact result2 | exact result3 | exact result4 | exact result5 | exact result6 | exact result7 | exact result8 | exact result9 | exact result10 | exact result11 | exact result12

  have range_criterion :
      (type_of% @OMA.S_oeis_a399907.main) ↔
      (∀ n : ℕ,13≤n → 1<row n 0 ∧ ∀ k : ℕ,row n k≠row n 0-1) ∧
      (∀ n : ℕ,13≤n → ∀ v : ℕ,0<v → v≠row n 0-1 → ∃ k : ℕ,row n k=v) := by
    rw [split_criterion]
    constructor
    · rintro ⟨he,hc⟩
      exact ⟨fun n hn => he n (by omega),fun n hn => hc n (by omega)⟩
    · rintro ⟨he,hc⟩
      have closed (n : ℕ) (lo : 4≤n) (hi : n≤12) :
          (1<row n 0 ∧ ∀ k : ℕ,row n k≠row n 0-1) ∧
          (∀ v : ℕ,0<v → v≠row n 0-1 → ∃ k : ℕ,row n k=v) := by
        obtain ⟨hole,_,first,_⟩:=numerical_range n (by omega) hi
        have e:=first lo
        have neq:= (hole _).mpr rfl
        constructor
        · refine ⟨by omega,?_⟩
          intro k
          have:=neq.2 k;omega
        · intro v hv ne
          by_contra! absent
          have := (hole v).mp ⟨hv,absent⟩
          omega
      constructor
      · intro n hn
        by_cases later : 13≤n
        · exact he n later
        · exact (closed n hn (by omega)).1
      · intro n hn
        by_cases later : 13≤n
        · exact hc n later
        · exact (closed n hn (by omega)).2
  exact ⟨fun n => ⟨row_inj (forbid_window (n-1)),fun k => (spec (forbid_window (n-1)) k).1⟩,
    forbid_window,
    cofinite_rows,
    fun n => relative_upper (forbid_window (n-1)),
    fun n => quadratic_limit (forbid_window (n-1)),
    fun n => tail_cert (forbid_window (n-1)),
    fun k => ⟨first_row k,second_row k,third_start.1,third_start.2.1,third_start.2.2,third_row k⟩,
    early_omission,
    numerical_range,
    range_criterion⟩

theorem row_positive_injective : ∀ n : ℕ,Function.Injective (row n) ∧ ∀ k,0<row n k :=
  barrycade_facts.1

theorem late_forbidden_sums : ∀ n w : ℕ,∃ T : ℕ,∀ A ≥ T,((Ico A (A+w)).filter (fun x => x∈forb n)).card ≤ n :=
  barrycade_facts.2.1

theorem bounded_omissions : ∀ n : ℕ,{x : ℕ | 0<x ∧ x∉Set.range (row n)}.Finite ∧ {x : ℕ | 0<x ∧ x∉Set.range (row n)}.ncard ≤ n-1 :=
  barrycade_facts.2.2.1

theorem entry_growth : ∀ n : ℕ,∀ ε : ℝ,0 < ε → ∃ K : ℕ,∀ k ≥ K,(row n k:ℝ) ≤ (1+ε)*k :=
  barrycade_facts.2.2.2.1

theorem partial_sum_asymptotic : ∀ n : ℕ,Tendsto (fun k : ℕ => (2:ℝ)*((∑ i ∈ range k,row n i):ℕ)/(k:ℝ)^2) atTop (nhds 1) :=
  barrycade_facts.2.2.2.2.1

theorem tail_certificate : ∀ n K m : ℕ,m ≤ K+1 → (∀ j ≥ K,(fun k : ℕ => ∑ i ∈ range k,(i+1)) (j+1)∈forb (n-1)) →
    (∀ j ≥ K,∀ x,x+m=(fun k : ℕ => ∑ i ∈ range k,(i+1)) (j+2) → x∉forb (n-1)) →
    (∀ v : ℕ,v∈pre (forb (n-1)) K ↔ 0<v ∧ v≤K+1 ∧ v≠m) →
    (pre (forb (n-1)) K).sum+m=(fun k : ℕ => ∑ i ∈ range k,(i+1)) (K+1) → ∀ j ≥ K,row n j=j+2 :=
  barrycade_facts.2.2.2.2.2.1

theorem first_three_rows : ∀ k : ℕ,row 1 k=k+1 ∧ row 2 k=k+2 ∧ row 3 0=4 ∧ row 3 1=3 ∧ row 3 2=1 ∧ (3≤k → row 3 k=k+2) :=
  barrycade_facts.2.2.2.2.2.2.1

theorem small_omissions : ∀ n : ℕ,2 ≤ n → n ≤ 3 → ∃! m : ℕ,0 < m ∧ ∀ k : ℕ,row n k ≠ m :=
  barrycade_facts.2.2.2.2.2.2.2.1

theorem certified_rows : ∀ n : ℕ,2 ≤ n → n ≤ 12 →
    let m:=([1,2,10,16,29,39,51,74,101,129,131] : List ℕ)[n-2]?.getD 0
    (∀ v : ℕ,(0<v ∧ ∀ k : ℕ,row n k≠v) ↔ v=m) ∧
    a n=m ∧ (4≤n → row n 0=m+1) ∧ ∀ k ≥ max 3 m,row n k=k+2 :=
  barrycade_facts.2.2.2.2.2.2.2.2.1

theorem omission_criterion : (type_of% @OMA.S_oeis_a399907.main) ↔ (∀ n : ℕ,13≤n → 1<row n 0 ∧ ∀ k : ℕ,row n k≠row n 0-1) ∧ (∀ n : ℕ,13≤n → ∀ v : ℕ,0<v → v≠row n 0-1 → ∃ k : ℕ,row n k=v) :=
  barrycade_facts.2.2.2.2.2.2.2.2.2

end ParallelA399907

namespace OMA.R_oeis_a399907_R2

open OMA.S_oeis_a399907 ParallelA399907

/-- Each row from row 13 onwards omits the positive integer just below its first entry. -/
def H1 : Prop :=
  ∀ n : ℕ,13≤n → 1<row n 0 ∧ ∀ k : ℕ,row n k≠row n 0-1

/-- Every other positive integer occurs in each row from row 13 onwards. -/
def H2 : Prop :=
  ∀ n : ℕ,13≤n → ∀ v : ℕ,0<v → v≠row n 0-1 → ∃ k : ℕ,row n k=v

theorem necessary (h : type_of% @OMA.S_oeis_a399907.main) : H1 ∧ H2 :=
  omission_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399907.main :=
  fun hm hc => omission_criterion.mpr ⟨hm,hc⟩

end OMA.R_oeis_a399907_R2
