import OMAReductions.R_mo_479729_R1
import Mathlib

namespace PartitionMassTransfer
open OMA.S_mo_479729

noncomputable abbrev Q (k m : ℕ) := p (m+k) k

theorem positive (k m : ℕ) (hk : 1 ≤ k) : 0<Q k m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have a := (PartitionEstimates.bounds (m+j) j).1
  have b := Nat.choose_pos (by omega : j ≤ m+j)
  by_contra! z
  change p (m+(j+1)) (j+1) ≤ 0 at z
  rw [show m+j+1=m+(j+1) by omega,Nat.eq_zero_of_le_zero z,mul_zero] at a
  omega

private theorem empty_of_lt (n k : ℕ) (h : n< k) : p n k=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hc := (Finset.mem_filter.mp hq).2
  have bound (s : Multiset ℕ) (pos : ∀ a∈s, 0< a) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have := ih (fun i hi => pos i (by simp [hi]))
      have := pos a (by simp)
      simp; omega
  have b := bound q.parts (fun _ => q.parts_pos)
  rw [q.parts_sum,hc] at b
  omega

theorem recurrence (k m : ℕ) : Q (k+1) m=Q k m+(if k+1 ≤ m then Q (k+1) (m-(k+1)) else 0) := by
  have eq := PartitionRecurrence.split (m+k) k (by omega)
  rw [Nat.add_sub_cancel,show m+k+1=m+(k+1) by omega] at eq
  by_cases h : k+1 ≤ m
  · simpa only [Q,if_pos h,Nat.sub_add_cancel h] using eq
  · rw [empty_of_lt _ _ (by omega : m< k+1)] at eq
    simpa only [Q,if_neg h] using eq

end PartitionMassTransfer

namespace PartitionFiniteRows
open PartitionMassTransfer

abbrev Row := List ℕ

def links (k : ℕ) (xs ys : Row) : Bool :=
  decide (ys.length=xs.length) && (ys == List.zipWith (·+·) xs (List.replicate k 0 ++ ys))

def agrees (K : ℕ) (xs : Row) := ∀ i (hi : i < xs.length), xs[i]=Q K i

theorem links_sound (k : ℕ) (xs ys : Row) (old : agrees k xs) (link : links (k+1) xs ys=true) :
    agrees (k+1) ys := by
  obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp link
  have len := of_decide_eq_true hl
  have eq := eq_of_beq he
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hi' : i < (List.zipWith (·+·) xs (List.replicate (k+1) 0 ++ ys)).length := by rwa [← eq]
    have ent : ys[i]=(List.zipWith (·+·) xs (List.replicate (k+1) 0 ++ ys))[i] := by
      exact List.getElem_of_eq eq hi
    rw [ent,List.getElem_zipWith,old,PartitionMassTransfer.recurrence]
    by_cases h : k+1 ≤ i
    · rw [if_pos h,List.getElem_append_right (by simpa using h)]
      simp only [List.length_replicate]
      rw [ih (i-(k+1)) (by omega)]
    · rw [if_neg h,List.getElem_append_left (by simpa using (show i < k+1 by omega)),List.getElem_replicate]

def good (xs : Row) : Bool :=
  ((List.zipWith (fun b ac => decide (ac < b*b)) (xs.drop 1)
    (List.zipWith (·*·) xs (xs.drop 2))).drop 37).all id

theorem good_sound (K : ℕ) (xs : Row) (eq : agrees K xs) (checked : good xs=true)
    (m : ℕ) (lo : 38 ≤ m) (hi : m+1 < xs.length) : Q K (m-1)*Q K (m+1)<Q K m^2 := by
  let bs := (List.zipWith (fun b ac : ℕ => decide (ac < b*b)) (xs.drop 1)
    (List.zipWith (·*·) xs (xs.drop 2))).drop 37
  have idx : m-38 < bs.length := by simp only [bs,List.length_drop,List.length_zipWith]; omega
  have at_m := List.all_eq_true.mp checked (bs[m-38]) (List.getElem_mem idx)
  change bs[m-38]=true at at_m
  unfold agrees at eq
  simp only [bs,List.getElem_drop,List.getElem_zipWith,decide_eq_true_eq,eq] at at_m
  simpa only [show 37+(m-38)=m-1 by omega,show 1+(m-1)=m by omega,show 2+(m-1)=m+1 by omega,pow_two] using at_m

end PartitionFiniteRows

namespace PartitionScan
open PartitionFiniteRows PartitionMassTransfer

def pop : Row → Row → ℕ × Row × Row
  | x::xs, back => (x,xs,back)
  | [], back => (back.reverse.headD 0,back.reverse.tail,[])

private theorem pop_spec (front back : Row) (nonempty : front++back.reverse ≠ []) :
    front++back.reverse=(pop front back).1::((pop front back).2.1++(pop front back).2.2.reverse) := by
  cases front with
  | cons => rfl
  | nil =>
    simp only [pop,List.nil_append,List.reverse_nil,List.append_nil] at nonempty ⊢
    cases e : back.reverse with
    | nil => contradiction
    | cons => rfl

def scan : Row → Row → Row → Row
  | [], _, _ => []
  | a::as, front, back =>
    let (x,rest,pending) := pop front back
    let y := a+x
    y::scan as rest (y::pending)

theorem length_scan (source front back : Row) : (scan source front back).length=source.length := by
  induction source generalizing front back with
  | nil => rfl
  | cons a source ih =>
    obtain ⟨x,rest,pending,h⟩ : ∃ x rest pending, pop front back=(x,rest,pending) := by cases pop front back with | mk x q => cases q; exact ⟨_,_,_,rfl⟩
    simp only [scan,h,List.length_cons,ih]

private theorem recurrence (source front back : Row) (nonempty : front++back.reverse ≠ []) :
    scan source front back = List.zipWith (·+·) source (front++back.reverse++scan source front back) := by
  induction source generalizing front back with
  | nil => rfl
  | cons a source ih =>
    obtain ⟨x,rest,pending,h⟩ : ∃ x rest pending, pop front back=(x,rest,pending) := by cases pop front back with | mk x q => cases q; exact ⟨_,_,_,rfl⟩
    have e := pop_spec front back nonempty
    rw [h] at e
    change front++back.reverse=x::(rest++pending.reverse) at e
    simp only [scan,h,e,List.cons_append,List.zipWith_cons_cons]
    congr 1
    have h' := ih rest ((a+x)::pending) (by simp)
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using h'

def next (k : ℕ) (row : Row) := scan row (List.replicate k 0) []

theorem correct (k : ℕ) (row : Row) (old : agrees k row) :
    agrees (k+1) (next (k+1) row) := by
  apply links_sound _ _ _ old
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact decide_eq_true (length_scan _ _ _)
  · apply beq_iff_eq.mpr
    simpa only [next,List.reverse_nil,List.append_nil] using recurrence row (List.replicate (k+1) 0) [] (by simp)

def batch : ℕ → ℕ → Row → Bool × Row
  | 0, _, row => (true,row)
  | t+1, k, row =>
    let nextRow := next (k+1) row
    let result := batch t (k+1) nextRow
    (good nextRow && result.1, result.2)

theorem batch_sound (t k : ℕ) (row : Row) (base : agrees k row) (ok : (batch t k row).1=true) :
    (batch t k row).2.length=row.length ∧ agrees (k+t) (batch t k row).2 ∧
    ∀ j, k < j → j ≤ k+t → ∀ m, 38 ≤ m → m+1 < row.length → Q j (m-1)*Q j (m+1)<Q j m^2 := by
  induction t generalizing k row with
  | zero => exact ⟨rfl,base,fun _ _ _ => by omega⟩
  | succ t ih =>
    have eq := correct k row base
    have len : (next (k+1) row).length=row.length := length_scan _ _ _
    obtain ⟨good,subcheck⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨small,endpoint,all⟩ := ih (k+1) _ eq subcheck
    refine ⟨small.trans len,?_,?_⟩
    · simpa only [batch,show k+1+t=k+(t+1) by omega] using endpoint
    · intro j hj htop m hm hmax
      by_cases first : j=k+1
      · subst j
        exact good_sound _ _ eq good m hm (by rwa [len])
      · exact all j (by omega) (by omega) m hm (by rwa [len])

end PartitionScan

namespace PartitionInitialKit
open PartitionFiniteRows PartitionScan PartitionMassTransfer OMA.S_mo_479729
abbrev N : ℕ := 226
abbrev Rows := Row × Row

def products (s : Rows) (z : Row) : Bool :=
  (((s.1.drop 27).zip ((s.2.drop 26).zip (z.drop 25))).all
    (fun v => decide (v.1*v.2.2 < v.2.1*v.2.1)))

def Covered (k : ℕ) := ∀ j m, 1 ≤ j → j ≤ k → 26 ≤ m → m+1<N →
  Q (j-1) (m+1)*Q (j+1) (m-1)<Q j m^2
structure Valid (k : ℕ) (s : Rows) : Prop where
  la : s.1.length=N
  lb : s.2.length=N
  a : agrees k s.1
  b : agrees (k+1) s.2
  cov : Covered k

def nextPair (k : ℕ) (s : Rows) : Rows := (s.2, next (k+2) s.2)
def advance : ℕ → ℕ → Rows → Rows
  | 0,_,s => s
  | t+1,k,s => advance t (k+1) (nextPair k s)
def pass : ℕ → ℕ → Rows → Bool
  | 0,_,_ => true
  | t+1,k,s => products s (nextPair k s).2 && pass t (k+1) (nextPair k s)

theorem once {k : ℕ} {s : Rows} (v : Valid k s) (test : products s (nextPair k s).2=true) :
    Valid (k+1) (nextPair k s) := by
  let z := next (k+2) s.2
  have lz : z.length=N := (length_scan _ _ _).trans v.lb
  have az : agrees (k+2) z := correct (k+1) s.2 v.b
  refine ⟨v.lb,lz,v.b,az,?_⟩
  intro j m jl ju ml mu
  by_cases old : j≤k
  · exact v.cov j m jl old ml mu
  have e : j=k+1 := by omega
  subst j
  let t := m-26
  let zs := (s.1.drop 27).zip ((s.2.drop 26).zip (z.drop 25))
  have ht : t<zs.length := by
    simp only [t,zs,List.length_zip,List.length_drop,v.la,v.lb,lz]; omega
  have check := of_decide_eq_true (List.all_eq_true.mp test zs[t] (List.getElem_mem ht))
  have aa (i : ℕ) (h : i<s.1.length) : s.1[i]=Q k i := v.a i h
  have bb (i : ℕ) (h : i<s.2.length) : s.2[i]=Q (k+1) i := v.b i h
  have cc (i : ℕ) (h : i<z.length) : z[i]=Q (k+2) i := az i h
  simp only [zs,List.getElem_zip,List.getElem_drop,aa,bb,cc] at check
  simpa only [show 27+t=m+1 by dsimp [t]; omega,show 25+t=m-1 by dsimp [t]; omega,
    show 26+t=m by dsimp [t]; omega,Nat.add_sub_cancel,pow_two] using check

theorem extend {k : ℕ} {s : Rows} (t : ℕ) (v : Valid k s) (test : pass t k s=true) :
    Valid (k+t) (advance t k s) := by
  induction t generalizing k s with
  | zero => exact v
  | succ t ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    simpa only [advance,show k+(t+1)=k+1+t by omega] using ih (once v a) b

def d0 : Rows := (1::List.replicate 225 0,List.replicate 226 1)
private theorem empty_part (n : ℕ) : p (n+1) 0=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have he := Multiset.card_eq_zero.mp (Finset.mem_filter.mp hq).2
  have sum := q.parts_sum
  rw [he,Multiset.sum_zero] at sum
  omega
theorem v0 : Valid 0 d0 := by
  refine ⟨by simp only [d0,List.length_cons,List.length_replicate,N],by simp only [d0,List.length_replicate,N],?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero => simp [d0,Q,p]
    | succ i => simp only [d0,List.getElem_cons_succ,List.getElem_replicate,Q,Nat.add_zero,empty_part]
  · intro i hi
    have low := positive 1 i (by decide)
    have high := PartitionFewParts.one (i+1)
    change Q 1 i ≤ 1 at high
    simpa only [d0,List.getElem_replicate] using (show 1=Q 1 i by omega)
  · intro j m a b; omega

def d8 := advance 8 0 d0
set_option maxRecDepth 8000 in
private def v8 : Valid 8 d8 := extend 8 v0 (by decide +kernel)

def d16 := advance 8 8 d8
set_option maxRecDepth 8000 in
private def v16 : Valid 16 d16 := extend 8 v8 (by decide +kernel)

def d24 := advance 8 16 d16
set_option maxRecDepth 8000 in
private def v24 : Valid 24 d24 := extend 8 v16 (by decide +kernel)

def d32 := advance 8 24 d24
set_option maxRecDepth 8000 in
private def v32 : Valid 32 d32 := extend 8 v24 (by decide +kernel)

def d40 := advance 8 32 d32
set_option maxRecDepth 8000 in
private def v40 : Valid 40 d40 := extend 8 v32 (by decide +kernel)

def d48 := advance 8 40 d40
set_option maxRecDepth 8000 in
private def v48 : Valid 48 d48 := extend 8 v40 (by decide +kernel)

def d56 := advance 8 48 d48
set_option maxRecDepth 8000 in
private def v56 : Valid 56 d56 := extend 8 v48 (by decide +kernel)

def d64 := advance 8 56 d56
set_option maxRecDepth 8000 in
private def v64 : Valid 64 d64 := extend 8 v56 (by decide +kernel)

def d72 := advance 8 64 d64
set_option maxRecDepth 8000 in
private def v72 : Valid 72 d72 := extend 8 v64 (by decide +kernel)

def d75 := advance 3 72 d72
set_option maxRecDepth 8000 in
private def v75 : Valid 75 d75 := extend 3 v72 (by decide +kernel)

theorem triangle (n k : ℕ) (hk : 1 ≤ k) (hm : k+26 ≤ n) (hn : n ≤ 225) (kl : k ≤ 75) :
    p n (k-1)*p n (k+1)<p n k^2 := by
  have h := v75.cov k (n-k) hk kl (by omega) (by dsimp [N]; omega)
  simpa only [Q,show n-k+1+(k-1)=n by omega,show n-k-1+(k+1)=n by omega,
    show n-k+k=n by omega] using h
def val (i : ℕ) := d75.2.getD i 0
theorem exact_val (i : ℕ) (hi : i ≤ 76) : val i = Fintype.card (Nat.Partition i) := by
  rw [val,List.getD_eq_getElem _ _ (by rw [v75.lb]; dsimp [N]; omega),v75.b]
  exact PartitionBoundary.plateau i 76 hi
def tally (r : ℕ) := ∑ j ∈ Finset.range r,val j
set_option maxRecDepth 12000 in
private def cert : 4*val 26 ≤ 5*val 25 ∧ ∀ i : Fin 76,
    5*tally (i.val-2) ≤ 4*tally i.val ∧ 40*tally i.val ≤ 16*tally (i.val+2)+25*tally (i.val-2) ∧
    tally (i.val-2)*tally (i.val+2) ≤ tally i.val^2 := by decide +kernel
theorem base : 4*Fintype.card (Nat.Partition 26) ≤ 5*Fintype.card (Nat.Partition 25) := by
  simpa only [exact_val 26 (by decide),exact_val 25 (by decide)] using cert.1
def band (r : ℕ) (hr : r ≤ 75) :=
  cert.2 ⟨r,by omega⟩
end PartitionInitialKit



namespace PartitionRatio
abbrev P (m : ℕ) := Fintype.card (Nat.Partition m)
end PartitionRatio

/- A finite table for evaluating the exact partition counts, with
correctness proved against the catalogue's multiset definition. -/
namespace PartitionTable
open OMA.S_mo_479729

def rows (K : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.ofFn (fun i : Fin (K+1) => if i.val=0 then 1 else 0)]
  | n+1 =>
    let past := rows K n
    let row := List.ofFn (fun i : Fin (K+1) =>
      match i.val with
      | 0 => 0
      | j+1 => if j≤n then (past.getD 0 []).getD j 0 + (past.getD j []).getD (j+1) 0 else 0)
    row :: past

private lemma entry {K k : ℕ} (h : k≤K) (f : Fin (K+1) → ℕ) :
    (List.ofFn f).getD k 0 = f ⟨k,by omega⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using (show k<K+1 by omega)),List.getElem_ofFn]

private lemma empty_part (n : ℕ) : p (n+1) 0=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  have he := Multiset.card_eq_zero.mp (Finset.mem_filter.mp h).2
  have sum := q.parts_sum
  rw [he,Multiset.sum_zero] at sum
  omega

private lemma too_many (n k : ℕ) (h : n<k) : p n k=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hc := (Finset.mem_filter.mp hq).2
  have bound (s : Multiset ℕ) (pos : ∀ a∈s, 0<a) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have := ih (fun i hi => pos i (by simp [hi]))
      have := pos a (by simp)
      simp; omega
  have := bound q.parts (fun _ => q.parts_pos)
  rw [q.parts_sum,hc] at this
  omega

theorem correct (K n d k : ℕ) (hd : d≤n) (hk : k≤K) :
    ((rows K n).getD d []).getD k 0 = p (n-d) k := by
  induction n generalizing d k with
  | zero =>
    obtain rfl : d=0 := by omega
    simp only [rows,List.getD_cons_zero,entry hk,Nat.zero_sub]
    by_cases z : k=0
    · subst k
      simp [p]
    · simp [z,too_many 0 k (by omega)]
  | succ n ih =>
    cases d with
    | succ d => simpa only [rows,List.getD_cons_succ,Nat.succ_sub_succ_eq_sub] using ih d k (by omega) hk
    | zero =>
      simp only [rows,List.getD_cons_zero,entry hk,Nat.sub_zero]
      cases k with
      | zero => exact (empty_part n).symm
      | succ j =>
        by_cases small : j≤n
        · simp only [small,if_true]
          rw [ih 0 j (by omega) (by omega),ih j (j+1) small hk,Nat.sub_zero]
          exact (PartitionRecurrence.split n j small).symm
        · simp [small,too_many (n+1) (j+1) (by omega)]

end PartitionTable

namespace PartitionMassPrefix
open PartitionRatio

private def v (j : ℕ) := ((PartitionTable.rows 39 78).getD (78-(j+j)) []).getD j 0
private lemma exact_value (j : ℕ) (h : j≤39) : v j=P j := by
  dsimp [v]
  rw [PartitionTable.correct 39 78 (78-(j+j)) j (by omega) h,show 78-(78-(j+j))=j+j by omega]
  exact PartitionBoundary.plateau j j (le_refl _)

private def computed : 5*v 39 ≤ 6*v 38 ∧ ∀ i : Fin 39,
    v i.val*6^(38-i.val) ≤ v 38*5^(38-i.val) := by decide +kernel

theorem ratio : 5*P 39 ≤ 6*P 38 := by
  simpa only [exact_value 38 (by decide),exact_value 39 (by decide)] using computed.1

theorem initial_bound (s : ℕ) (h : s≤38) : P s*6^(38-s) ≤ P 38*5^(38-s) := by
  have eq := computed.2 ⟨s,by omega⟩
  simpa only [exact_value s (by omega),exact_value 38 (by decide)] using eq

private def checked_small : ∀ i : Fin 12,
    v (26+i.val-1)*v (26+i.val+1)<v (26+i.val)^2 := by decide +kernel

theorem small_logconcavity (m : ℕ) (hm : 26 ≤ m) (hm' : m ≤ 37) :
    P (m-1)*P (m+1)<P m^2 := by
  have a := checked_small ⟨m-26,by omega⟩
  dsimp only at a
  rw [show 26+(m-26)=m by omega,exact_value (m-1) (by omega),
    exact_value (m+1) (by omega),exact_value m (by omega)] at a
  exact a

end PartitionMassPrefix

namespace PartitionMassTransfer
open OMA.S_mo_479729
theorem monotone (K : ℕ) (hk : 1 ≤ K) : Monotone (Q K) := by
  apply monotone_nat_of_le_succ
  intro m
  induction K,hk using Nat.le_induction generalizing m with
  | base =>
    have lo := positive 1 (m+1) (le_refl _)
    exact (PartitionFewParts.one _).trans lo
  | succ k hk outer =>
    induction m using Nat.strong_induction_on with
    | h m inner =>
      rw [recurrence k m,recurrence k (m+1)]
      apply Nat.add_le_add (outer m)
      split_ifs with a b c
      · have h := inner (m-(k+1)) (by omega)
        rwa [show m+1-(k+1)=m-(k+1)+1 by omega]
      · omega
      · exact Nat.zero_le _
      · rfl

theorem cross (f : ℕ → ℕ) (pos : ∀ x, 0< f x) {s m : ℕ}
    (lc : ∀ i, s< i → i ≤ m → f (i-1)*f (i+1) ≤ f i^2)
    (i h : ℕ) (si : s ≤ i) (ih : i ≤ h) (hm : h ≤ m) :
    f (h+1)*f i ≤ f h*f (i+1) := by
  induction h,ih using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ h ih prev =>
    have a := lc (h+1) (by omega) hm
    rw [Nat.add_sub_cancel] at a
    have t := Nat.mul_le_mul_right (f i) a
    have u := Nat.mul_le_mul_left (f (h+1)) (prev (by omega))
    apply Nat.le_of_mul_le_mul_left (c:=f h) _ (pos _)
    nlinarith only [t,u]

theorem inward (f : ℕ → ℕ) (pos : ∀ x, 0< f x) {s m : ℕ}
    (lc : ∀ i, s< i → i ≤ m → f (i-1)*f (i+1) ≤ f i^2)
    (i j d : ℕ) (si : s ≤ i) (ij : i ≤ j) (last : j+d ≤ m) :
    f (j+d)*f i ≤ f j*f (i+d) := by
  induction d generalizing i j with
  | zero => simp
  | succ d prev =>
    by_cases eq : i=j
    · subst j; exact le_of_eq (mul_comm ..)
    have c := cross f pos lc i (j+d) si (by omega) (by omega)
    have z := prev (i+1) j (by omega) (by omega) (by omega)
    rw [show i+1+d=i+(d+1) by omega] at z
    exact c.trans z

theorem strict_of_cross (n k : ℕ) (hk : 2 ≤ k) (hn : 3*k ≤ n)
    (cr₁ : Q (k+1) (n-k)*Q (k+1) (n-2*k) ≤ Q (k+1) (n-k-1)*Q (k+1) (n-2*k+1))
    (cr₂ : Q (k+1) (n-k)*Q (k+1) (n-2*k-1) ≤ Q (k+1) (n-k-1)*Q (k+1) (n-2*k))
    (mid : Q (k+1) (n-k-1)*Q (k+1) (n-3*k) ≤ Q (k+1) (n-2*k)*Q (k+1) (n-2*k-1))
    (strictMass : Q (k+1) (n-k-1)*Q (k+1) (n-k+1)<Q (k+1) (n-k)^2) :
    p n (k-1)*p n (k+1)< p n k^2 := by
  let f := Q (k+1)
  let m := n-k
  let s := n-3*k
  let t := n-2*k
  have hm : m=s+2*k := by dsimp [s,m]; omega
  have ht : t=s+k := by dsimp [s,t]; omega
  change f m*f t ≤ f (m-1)*f (t+1) at cr₁
  change f m*f (t-1) ≤ f (m-1)*f t at cr₂
  change f (m-1)*f s ≤ f t*f (t-1) at mid
  have mono := monotone (k+1) (by omega)
  have mg : f (t-1) ≤ f m := mono (by omega)
  have tg : f (t-1) ≤ f t := mono (by omega)
  have r (u : ℕ) (hu : k+1 ≤ u) : Q k u+f (u-(k+1))=f u := by
    simpa only [if_pos hu] using (recurrence k u).symm
  have c := r m (by omega)
  rw [show m-(k+1)=t-1 by omega] at c
  have a := r (m+1) (by omega)
  rw [show m+1-(k+1)=t by omega] at a
  have b := r (t+1) (by omega)
  rw [show t+1-(k+1)=s by omega] at b
  have l := recurrence (k-1) (m+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),if_pos (by omega : k ≤ m+1),show m+1-k=t+1 by omega] at l
  have combined : Q (k-1) (m+1)+f (t+1)+f t=f (m+1)+f s := by omega
  have target : Q (k-1) (m+1)*f (m-1)<Q k m^2 := by
    change f (m-1)*f (m+1)< f m^2 at strictMass
    have id := congrArg (fun z : ℕ => f (m-1)*z) combined
    have c₂ := congrArg (fun z : ℕ => z^2) c
    have c₃ := congrArg (fun z : ℕ => z*f (t-1)) c
    have prod := Int.mul_nonneg (Int.sub_nonneg.mpr (show (f (t-1):ℤ) ≤ f m by exact_mod_cast mg))
      (Int.sub_nonneg.mpr (show (f (t-1):ℤ) ≤ f t by exact_mod_cast tg))
    zify at strictMass cr₁ cr₂ mid id c₂ c₃ ⊢
    nlinarith only [strictMass,cr₁,cr₂,mid,id,c₂,c₃,prod]
  change p (m+1+(k-1)) (k-1)*p (m-1+(k+1)) (k+1)< p (m+k) k^2 at target
  simpa only [show m+1+(k-1)=n by dsimp [m]; omega,
    show m-1+(k+1)=n by dsimp [m]; omega,show m+k=n by dsimp [m]; omega] using target

/-- Transferring log-concavity in the mass of partitions with a fixed cap on
the number of parts to log-concavity in the number of parts of a fixed mass. -/
theorem strict (n k : ℕ) (hk : 2 ≤ k) (hn : 3*k ≤ n)
    (lc : ∀ i, n-3*k< i → i ≤ n-k → Q (k+1) (i-1)*Q (k+1) (i+1) ≤ Q (k+1) i^2)
    (strictMass : Q (k+1) (n-k-1)*Q (k+1) (n-k+1)<Q (k+1) (n-k)^2) :
    p n (k-1)*p n (k+1)< p n k^2 := by
  let f := Q (k+1)
  let m := n-k
  let s := n-3*k
  let t := n-2*k
  have hm : m=s+2*k := by dsimp [s,m]; omega
  have ht : t=s+k := by dsimp [s,t]; omega
  have pos (i) : 0< f i := positive (k+1) i (by omega)
  have cr₁ := cross f pos lc t (m-1) (by omega) (by omega) (by dsimp [m]; omega)
  have cr₂ := cross f pos lc (t-1) (m-1) (by omega) (by omega) (by dsimp [m]; omega)
  have mid := inward f pos lc s t (k-1) (le_refl _) (by omega) (by change t+(k-1) ≤ m; omega)
  rw [show t+(k-1)=m-1 by omega,show s+(k-1)=t-1 by omega] at mid
  rw [show m-1+1=m by omega] at cr₁ cr₂
  rw [show t-1+1=t by omega] at cr₂
  exact strict_of_cross n k hk hn cr₁ cr₂ mid strictMass

end PartitionMassTransfer

namespace PartitionMassUniform
open PartitionMassTransfer OMA.S_mo_479729 PartitionRatio

private theorem grow (f : ℕ → ℕ) (c j d : ℕ) (jc : c ≤ j)
    (h : ∀ i, c ≤ i → 5*f (i+1) ≤ 6*f i) : 5^d*f (j+d) ≤ 6^d*f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have z := Nat.mul_le_mul_left (5^d) (h (j+d) (by omega))
    have w := Nat.mul_le_mul_left 6 ih
    rw [pow_succ,pow_succ,←Nat.add_assoc]
    nlinarith only [z,w]

private theorem prefix_inward (f : ℕ → ℕ) (fp : ∀ i, 0< f i) (s k : ℕ) (small : s ≤ 37)
    (big : 39 ≤ k) (lc : ∀ i, 38 ≤ i → f (i-1)*f (i+1) ≤ f i^2)
    (anchor : 5*f 39 ≤ 6*f 38)
    (initial_bound : f s*6^(38-s) ≤ f 38*5^(38-s)) :
    f (s+2*k-1)*f s ≤ f (s+k)*f (s+k-1) := by
  let t := s+k
  let m := s+2*k
  let h := 38-s
  have all {m' : ℕ} : ∀ i, 37< i → i ≤ m' → f (i-1)*f (i+1) ≤ f i^2 :=
    fun i hi _ => lc i (by omega)
  have ratio (i : ℕ) (hi : 38 ≤ i) : 5*f (i+1) ≤ 6*f i := by
    have cmp := cross f fp (m:=i) all 38 i (by decide) hi (le_refl _)
    have a := Nat.mul_le_mul_left 5 cmp
    have b := Nat.mul_le_mul_left (f i) anchor
    apply Nat.le_of_mul_le_mul_left (c:=f 38) _ (fp _)
    nlinarith only [a,b]
  have g := grow f 38 t h (by dsimp [t]; omega) ratio
  have edge : f (t+h)*f s ≤ f t*f 38 := by
    have a := Nat.mul_le_mul_right (f s) g
    have b := Nat.mul_le_mul_right (f t) initial_bound
    change f s*6^h ≤ f 38*5^h at initial_bound
    change (f s*6^h)*f t ≤ (f 38*5^h)*f t at b
    apply Nat.le_of_mul_le_mul_left (c:=5^h) _ (pow_pos (by decide) _)
    nlinarith only [a,b]
  have mid := inward f fp (m:=m) all 38 (t+h) (t-1-38) (by decide)
    (by dsimp [t,h]; omega) (by dsimp [t,h,m]; omega)
  rw [show t+h+(t-1-38)=m-1 by dsimp [m,h,t]; omega,
    show 38+(t-1-38)=t-1 by dsimp [t]; omega] at mid
  have a := Nat.mul_le_mul_right (f s) mid
  have b := Nat.mul_le_mul_right (f (t-1)) edge
  change f (m-1)*f s ≤ f t*f (t-1)
  apply Nat.le_of_mul_le_mul_left (c:=f 38) _ (fp _)
  nlinarith only [a,b]

theorem central (n k : ℕ) (hn : 226 ≤ n) (hk : 6 ≤ k) (near : 3*k ≤ n)
    (lc : ∀ m : ℕ, 38 ≤ m → Q (k+1) (m-1)*Q (k+1) (m+1)<Q (k+1) m^2) :
    p n (k-1)*p n (k+1)< p n k^2 := by
  let s := n-3*k
  let t := n-2*k
  let m := n-k
  let f := Q (k+1)
  have hs : m=s+2*k := by dsimp [m,s]; omega
  have ht : t=s+k := by dsimp [t,s]; omega
  have strict := lc m (by dsimp [m]; omega)
  by_cases start : 37 ≤ s
  · exact PartitionMassTransfer.strict n k (by omega) near
      (fun i hi _ => (lc _ (by change n-3*k< i at hi; dsimp [s] at start; omega)).le) strict
  have big : 39 ≤ k := by dsimp [s] at start; omega
  have all : ∀ i, 37< i → i ≤ m → f (i-1)*f (i+1) ≤ f i^2 := fun i hi _ => (lc i (by omega)).le
  have pos (i) : 0< f i := PartitionMassTransfer.positive (k+1) i (by omega)
  have c₁ := cross f pos all t (m-1) (by omega) (by omega) (by omega)
  have c₂ := cross f pos all (t-1) (m-1) (by omega) (by omega) (by omega)
  rw [show m-1+1=m by omega] at c₁ c₂
  rw [show t-1+1=t by omega] at c₂
  have eq (j : ℕ) (hj : j ≤ 39) : f j=P j := PartitionBoundary.plateau j (k+1) (by omega)
  have anchor : 5*f 39 ≤ 6*f 38 := by rw [eq 39 (by decide),eq 38 (by decide)]; exact PartitionMassPrefix.ratio
  have pre : f s*6^(38-s) ≤ f 38*5^(38-s) := by
    rw [eq s (by omega),eq 38 (by decide)]
    exact PartitionMassPrefix.initial_bound s (by omega)
  have mid := prefix_inward f pos s k (by omega) big (fun i hi => (lc i hi).le) anchor pre
  rw [←hs,←ht] at mid
  exact PartitionMassTransfer.strict_of_cross n k (by omega) near c₁ c₂ mid strict

end PartitionMassUniform

namespace PartitionMassWhole
open OMA.S_mo_479729 PartitionMassTransfer PartitionRatio

/-- A single log-concavity statement with the number of allowed parts fixed
suffices for Sun's entire conjecture. -/
theorem sufficient (mass : ∀ K j : ℕ, 7 ≤ K → 38 ≤ j →
    Q K (j-1)*Q K (j+1)<Q K j^2) : type_of% @OMA.S_mo_479729.main := by
  apply OMA.R_mo_479729_R1.main
  · intro m hm
    by_cases large : 38 ≤ m
    · have h := mass (m+1) m (by omega) large
      change p (m-1+(m+1)) (m+1)*p (m+1+(m+1)) (m+1)<p (m+(m+1)) (m+1)^2 at h
      simpa only [PartitionBoundary.plateau (m-1) (m+1) (by omega),
        PartitionBoundary.plateau (m+1) (m+1) (le_refl _),PartitionBoundary.plateau m (m+1) (by omega)] using h
    · exact PartitionMassPrefix.small_logconcavity m hm (by omega)
  · intro n k hn hk near _
    exact PartitionMassUniform.central n k hn hk near (fun m hm => mass (k+1) m (by omega) hm)

end PartitionMassWhole

namespace PartitionBandData
abbrev S (r : ℕ) := ∑ j ∈ Finset.range r, Fintype.card (Nat.Partition j)
end PartitionBandData

namespace PartitionGlobalDefect
open OMA.S_mo_479729 PartitionRatio PartitionBandData

/-- Removing a column realizes restricted partitions as a subfamily of all
partitions of the residual integer. -/
theorem upper (m k : ℕ) : p (m+k) k ≤ P m := by
  by_cases full : m≤k
  · exact (PartitionBoundary.plateau _ _ full).le
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show k≤ m by omega)
    clear full
    induction r generalizing k with
    | zero => simpa [hr] using (PartitionBoundary.plateau m m (le_refl _)).le
    | succ r ih =>
      have shifted := ih (k+1) (by omega)
      have e := PartitionRecurrence.split (m+k) k (by omega)
      rw [show m+(k+1)=m+k+1 by omega,e] at shifted
      omega

/-- The first omitted-part correction always bounds the entire defect. -/
theorem defect (k r : ℕ) : P (k+r) ≤ p (k+r+k) k + S r := by
  induction r generalizing k with
  | zero => simp [P,S,PartitionBoundary.plateau]
  | succ r ih =>
    have shifted := ih (k+1)
    have small := upper r (k+1)
    have step := PartitionRecurrence.split (k+(r+1)+k) k (by omega)
    rw [show k+(r+1)+k-k=r+(k+1) by omega] at step
    rw [show k+1+r=k+(r+1) by omega,show k+(r+1)+(k+1)=k+(r+1)+k+1 by omega,step] at shifted
    change _ ≤ _ + ∑ j ∈ Finset.range (r+1),Fintype.card (Nat.Partition j)
    rw [Finset.sum_range_succ]
    change _ ≤ _+(S r+P r)
    omega

end PartitionGlobalDefect

namespace PartitionFiniteEnvelope
open PartitionMassTransfer PartitionRatio PartitionBandData
open OMA.S_mo_479729

theorem cap_monotone (m : ℕ) : Monotone (fun k => Q k m) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [PartitionMassTransfer.recurrence]
  exact Nat.le_add_right _ _

/-- A supersolution bounds every cap at the specified masses. The base row
is the only restricted partition row needed above that cap. -/
theorem bound (B N : ℕ) (U : ℕ → ℕ)
    (increase : ∀ i j, i ≤ j → j ≤ N → U i ≤ U j)
    (supersol : ∀ m ≤ N, Q B m+(m-B)*U (m-B-1) ≤ U m)
    (m : ℕ) (hm : m ≤ N) : P m ≤ U m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases low : m ≤ B
    · have e := PartitionBoundary.plateau m B low
      have h := supersol m hm
      change Q B m=P m at e
      rw [e,Nat.sub_eq_zero_of_le low,zero_mul,add_zero] at h
      exact h
    have diff := PartitionGlobalDefect.defect B (m-B)
    rw [show B+(m-B)=m by omega] at diff
    have hsum : S (m-B) ≤ (m-B)*U (m-B-1) := by
      calc
        S (m-B) ≤ ∑ i ∈ Finset.range (m-B), U (m-B-1) := by
          apply Finset.sum_le_sum
          intro i hi
          have h := Finset.mem_range.mp hi
          exact (ih i (by omega) (by omega)).trans (increase i _ (by omega) (by omega))
        _ = _ := by simp
    exact diff.trans ((Nat.add_le_add_left hsum _).trans (supersol m hm))

theorem strict (B N : ℕ) (U : ℕ → ℕ)
    (increase : ∀ i j, i ≤ j → j ≤ N → U i ≤ U j)
    (supersol : ∀ m ≤ N, Q B m+(m-B)*U (m-B-1) ≤ U m)
    (m K : ℕ) (in_range : m+1 ≤ N) (hk : B ≤ K)
    (gap : U (m-1)*U (m+1)<Q B m^2) : Q K (m-1)*Q K (m+1)<Q K m^2 := by
  have upper (i : ℕ) (hi : i ≤ N) : Q K i ≤ U i :=
    (PartitionGlobalDefect.upper i K).trans (bound B N U increase supersol i hi)
  exact ((Nat.mul_le_mul (upper (m-1) (by omega)) (upper (m+1) in_range)).trans_lt gap).trans_le
    (Nat.pow_le_pow_left (cap_monotone m hk) 2)

end PartitionFiniteEnvelope

/-! A finite stream of partition rows, with a separately checked recurrence. -/


namespace PartitionCheckpoint
open PartitionScan PartitionFiniteRows PartitionMassTransfer

def unpack : ℕ → ℕ → Row
  | 0, _ => []
  | n+1, bits => (bits % (2^256))::unpack n (bits / (2^256))

def decode (N : ℕ) (blocks : List ℕ) : Row := (blocks.flatMap (unpack 32)).take (N+1)

def build : ℕ → ℕ → Row → Row
  | 0, _, row => row
  | t+1, k, row => build t (k+1) (PartitionScan.next (k+1) row)

theorem build_ok (k t : ℕ) (row : Row) (ok : agrees k row) :
    agrees (k+t) (build t k row) ∧ (build t k row).length=row.length := by
  induction t generalizing k row with
  | zero => exact ⟨ok,rfl⟩
  | succ t ih =>
    obtain ⟨eq,len⟩ := ih (k+1) _ (PartitionScan.correct k row ok)
    have hlen : (PartitionScan.next (k+1) row).length=row.length := PartitionScan.length_scan _ _ _
    exact ⟨by simpa [build,show k+1+t=k+(t+1) by omega] using eq,len.trans hlen⟩

theorem ones (N : ℕ) : agrees 1 (List.replicate (N+1) 1) := by
  intro i hi
  rw [List.getElem_replicate]
  have upper := PartitionFewParts.one (i+1)
  have lower := positive 1 i (by decide)
  change 0 < OMA.S_mo_479729.p (i+1) 1 at lower
  change 1=OMA.S_mo_479729.p (i+1) 1
  omega

theorem link (k t : ℕ) (xs ys : Row) (base : agrees k xs)
    (h : batch t k xs=(true,ys)) :
    ys.length=xs.length ∧ agrees (k+t) ys ∧
    ∀ j, k < j → j ≤ k+t → ∀ m, 38 ≤ m → m+1 < xs.length →
      Q j (m-1)*Q j (m+1)<Q j m^2 := by
  have all := batch_sound t k xs base (by rw [h])
  simpa only [h] using all

end PartitionCheckpoint

namespace PartitionEnvelopeCheck
open PartitionFiniteRows PartitionFiniteEnvelope PartitionMassTransfer

def rising (u : Row) : Bool := (List.zipWith (fun a b : ℕ => decide (a ≤ b)) u (u.drop 1)).all id

def dominates (B : ℕ) (q u : Row) : Bool :=
  (List.zipWith (fun a b : ℕ => decide (a ≤ b))
    (List.zipWith (·+·) q (List.zipWith (·*·) ((List.range u.length).map (·-B))
      (List.replicate (B+1) 0 ++ u))) u).all id

def gaps (q u : Row) : Bool :=
  ((List.zipWith (fun b ac : ℕ => decide (ac < b*b)) (q.drop 1)
    (List.zipWith (·*·) u (u.drop 2))).drop 37).all id

def val (u : Row) (i : ℕ) := u[i]?.getD 0

theorem val_at (u : Row) (i : ℕ) (h : i < u.length) : val u i = u[i] := by
  simp [val,List.getElem?_eq_getElem h]

theorem inc (u : Row) (ok : rising u=true) (i j : ℕ) (h : i ≤ j) (hj : j < u.length) :
    val u i ≤ val u j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    apply (ih (by omega)).trans
    let bs := List.zipWith (fun a b : ℕ => decide (a ≤ b)) u (u.drop 1)
    have idx : j < bs.length := by simp only [bs,List.length_zipWith,List.length_drop]; omega
    have at_j := List.all_eq_true.mp ok (bs[j]) (List.getElem_mem idx)
    simpa only [bs,id_eq,List.getElem_zipWith,List.getElem_drop,decide_eq_true_eq,
      val_at u j (by omega),val_at u (j+1) hj,Nat.add_comm 1 j] using at_j

theorem sup (B : ℕ) (q u : Row) (len : q.length=u.length) (agree : agrees B q)
    (ok : dominates B q u=true) (i : ℕ) (hi : i<u.length) :
    Q B i+(i-B)*val u (i-B-1) ≤ val u i := by
  let bs := List.zipWith (fun a b : ℕ => decide (a ≤ b))
    (List.zipWith (·+·) q (List.zipWith (·*·) ((List.range u.length).map (·-B))
      (List.replicate (B+1) 0 ++ u))) u
  have idx : i < bs.length := by
    simp only [bs,List.length_zipWith,List.length_append,List.length_map,List.length_range,List.length_replicate,len]; omega
  have at_i := List.all_eq_true.mp ok (bs[i]) (List.getElem_mem idx)
  unfold agrees at agree
  simp only [bs,id_eq,List.getElem_zipWith,List.getElem_map,List.getElem_range,decide_eq_true_eq,agree] at at_i
  rw [val_at u i hi]
  by_cases h : B+1 ≤ i
  · simp only [List.getElem_append_right (show (List.replicate (B+1) (0 : ℕ)).length ≤ i by simpa using h),List.length_replicate] at at_i
    simpa only [Nat.sub_add_eq,val_at u (i-B-1) (by omega)] using at_i
  · simpa only [Nat.sub_eq_zero_of_le (show i ≤ B by omega),zero_mul,add_zero] using at_i

theorem gap (B : ℕ) (q u : Row) (len : q.length=u.length) (agree : agrees B q)
    (ok : gaps q u=true) (m : ℕ) (lo : 38 ≤ m) (hi : m+1<u.length) :
    val u (m-1)*val u (m+1)<Q B m^2 := by
  let bs := (List.zipWith (fun b ac : ℕ => decide (ac < b*b)) (q.drop 1)
    (List.zipWith (·*·) u (u.drop 2))).drop 37
  have idx : m-38 < bs.length := by simp only [bs,List.length_drop,List.length_zipWith,len]; omega
  have at_m := List.all_eq_true.mp ok (bs[m-38]) (List.getElem_mem idx)
  unfold agrees at agree
  simp only [bs,id_eq,List.getElem_drop,List.getElem_zipWith,decide_eq_true_eq,agree] at at_m
  simpa only [show 37+(m-38)=m-1 by omega,show 1+(m-1)=m by omega,show 2+(m-1)=m+1 by omega,
    val_at u (m-1) (by omega),val_at u (m+1) hi,pow_two] using at_m

theorem all (B N : ℕ) (q u : Row) (len : q.length=u.length) (ulen : u.length=N+1)
    (agree : agrees B q) (up : rising u=true) (dom : dominates B q u=true) (gs : gaps q u=true)
    (m K : ℕ) (lo : 38 ≤ m) (hi : m < N) (hk : B ≤ K) :
    Q K (m-1)*Q K (m+1)<Q K m^2 :=
  strict B N (val u) (fun i j h hj => inc u up i j h (by omega))
    (fun m hm => sup B q u len agree dom m (by omega)) m K (by omega) hk
    (gap B q u len agree gs m lo (by omega))

end PartitionEnvelopeCheck

namespace PartitionPackedRows
open PartitionFiniteRows PartitionCheckpoint

/-- Pack a truncated generating function in base 2^256. These values are
witnesses only. The partition recurrence certifies decoded rows separately. -/
def addShifts (mask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | t+1, shift, x =>
    if shift ≥ 256*2641 then x
    else addShifts mask t (2*shift) ((x+(x <<< shift)) &&& mask)

def advance : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | t+1, k, x =>
    advance t (k+1) (addShifts ((1 <<< (256*2641))-1) 12 (256*(k+1)) x)

def row (bits : ℕ) : Row :=
  ((List.range 83).flatMap (fun i => unpack 32 ((bits >>> (8192*i)) % (1 <<< 8192)))).take 2641
end PartitionPackedRows



namespace PartitionFastBox
open PartitionCheckpoint PartitionFiniteRows PartitionMassTransfer

structure Valid (k : ℕ) (row : Row) : Prop where
  len : row.length=2641
  agree : agrees k row
  covered : ∀ j m, 40≤j → j≤k → 38 ≤ m → m<2640 → Q j (m-1)*Q j (m+1)<Q j m^2

theorem extend {k : ℕ} {xs : Row} (t : ℕ) (ys : Row) (v : Valid k xs) (b : PartitionScan.batch t k xs=(true,ys)) :
    Valid (k+t) ys := by
  obtain ⟨len,ok,part⟩ := link k t xs ys v.agree b
  refine ⟨len.trans v.len,ok,?_⟩
  intro j m hj ht hm hu
  by_cases prev : j≤k
  · exact v.covered j m hj prev hm hu
  · exact part j (by omega) ht m hm (by rw [v.len]; omega)

def stepUpper (q u : Row) : Row := List.zipWith (·+·) q
  (List.replicate 901 0 ++ u.mapIdx (fun i z => (i+1)*z))
def upper (q : Row) : Row := stepUpper q (stepUpper q (stepUpper q q))
end PartitionFastBox

namespace PartitionLinearCheck
open PartitionFiniteRows PartitionScan PartitionMassTransfer

/-- Test triple products in a single traversal, including end points when the row has three entries. -/
def triples : Row → Bool
  | a::b::c::xs => decide (a*c<b*b) && triples (b::c::xs)
  | _ => true

theorem at_three (i : ℕ) (xs : Row) (hi : i+2<xs.length) (ok : triples xs=true) :
    xs[i]*(xs[i+2]) < (xs[i+1])^2 := by
  induction i generalizing xs with
  | zero =>
    rcases xs with _|⟨a,xs⟩ <;> simp at hi
    rcases xs with _|⟨b,xs⟩ <;> simp at hi
    rcases xs with _|⟨c,xs⟩ <;> simp at hi
    have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    simpa only [pow_two,List.getElem_cons_zero,List.getElem_cons_succ] using h
  | succ i ih =>
    rcases xs with _|⟨a,xs⟩ <;> simp at hi
    rcases xs with _|⟨b,xs⟩ <;> simp at hi
    rcases xs with _|⟨c,xs⟩ <;> simp at hi
    exact ih (b::c::xs) (by simpa using hi) (Bool.and_eq_true_iff.mp ok).2

def firstIndex (k : ℕ) := if 40≤k then max 37 (k-1) else 37

def run : ℕ → ℕ → Row → Option Row
  | 0,_,xs => some xs
  | t+1,k,xs =>
    let ys := next (k+1) xs
    if triples (ys.drop (firstIndex k)) then run t (k+1) ys else none

theorem row_at (K m : ℕ) (xs : Row) (agree : agrees K xs) (start : ℕ)
    (ok : triples (xs.drop start)=true) (lo : start < m) (hi : m+1<xs.length) :
    Q K (m-1)*Q K (m+1)<Q K m^2 := by
  let i := m-1-start
  have hh := at_three i (xs.drop start) (by dsimp [i]; rw [List.length_drop]; omega) ok
  unfold agrees at agree
  simp only [List.getElem_drop,agree] at hh
  rwa [show start+i=m-1 by dsimp [i]; omega, show start+(i+2)=m+1 by dsimp [i]; omega,
    show start+(i+1)=m by dsimp [i]; omega] at hh

def strictRow (k : ℕ) (xs : Row) : Prop :=
  ∀ m, 38 ≤ m → m+1 < xs.length → Q k (m-1)*Q k (m+1)<Q k m^2

theorem one_step (k : ℕ) (xs : Row) (ok : agrees k xs) (prev : 40≤k → strictRow k xs)
    (h : triples ((next (k+1) xs).drop (firstIndex k))=true) : strictRow (k+1) (next (k+1) xs) := by
  let ys := next (k+1) xs
  have len : ys.length=xs.length := length_scan _ _ _
  intro m hm hi
  by_cases hk : 40≤k
  · rw [firstIndex,if_pos hk] at h
    by_cases stable : m+1<k+1
    · have same (i : ℕ) (lt : i<k+1) : Q (k+1) i=Q k i := by rw [PartitionMassTransfer.recurrence,if_neg (by omega),add_zero]
      rw [same (m-1) (by omega),same (m+1) stable,same m (by omega)]
      exact prev hk m hm (by rwa [←len])
    · exact row_at _ m ys (correct k xs ok) _ h (by omega) hi
  · rw [firstIndex,if_neg hk] at h
    exact row_at _ m ys (correct k xs ok) _ h (by omega) hi

theorem extend {k : ℕ} {xs : Row} (t : ℕ) (ys : Row)
    (v : PartitionFastBox.Valid k xs) (proof : run t k xs=some ys) : PartitionFastBox.Valid (k+t) ys := by
  induction t generalizing k xs with
  | zero =>
    have eq : xs=ys := Option.some.inj proof
    simpa only [Nat.add_zero,←eq] using v
  | succ t ih =>
    let row := next (k+1) xs
    change (if triples (row.drop (firstIndex k)) then run t (k+1) row else none)=some ys at proof
    split at proof
    · rename_i pass
      have len : row.length=xs.length := length_scan _ _ _
      have new : strictRow (k+1) row := one_step k xs v.agree
        (fun hi m lo h => v.covered k m hi (le_refl _) lo (by rw [v.len] at h; omega)) pass
      have valid : PartitionFastBox.Valid (k+1) row := by
        refine ⟨len.trans v.len,correct k xs v.agree,?_⟩
        intro j m jl jt ml mt
        by_cases prev : j≤k
        · exact v.covered j m jl prev ml mt
        · rw [show j=k+1 by omega]
          exact new m ml (by rw [len,v.len]; omega)
      rw [show k+(t+1)=k+1+t by omega]
      exact ih valid proof
    · contradiction
end PartitionLinearCheck

namespace PartitionSummedEnvelope
open Finset hiding val
open PartitionFiniteRows PartitionEnvelopeCheck PartitionFiniteEnvelope PartitionMassTransfer PartitionRatio PartitionBandData

def sums (a : ℕ) : Row → Row
  | [] => []
  | x::xs => a::sums (a+x) xs

theorem length_sums (a : ℕ) (xs : Row) : (sums a xs).length=xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [sums,ih]

theorem prefix_at (xs : Row) (a i : ℕ) (hi : i<xs.length) :
    val (sums a xs) i=a+∑ j ∈ range i,val xs j := by
  induction i generalizing a xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons x xs => simp [sums,val]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      change val (sums (a+x) xs) i = a+∑ j ∈ range (i+1),val (x::xs) j
      rw [ih _ _ (by simpa using hi),Finset.sum_range_succ']
      simp [val]; omega

def step (B : ℕ) (q u : Row) : Row := List.zipWith (·+·) q (List.replicate B 0++sums 0 u)

/-- A delayed queue generates a candidate for the prefix-sum recurrence.
Every use independently checks the fixed-point equality in the kernel. -/
def delayed : Row → Row → Row → ℕ → Row
  | [],_,_,_ => []
  | a::as,front,back,total =>
    let (old,more,wait) := PartitionScan.pop front back
    let y := a+total
    y :: delayed as more (y::wait) (total+old)

def envelope (B : ℕ) (q : Row) := delayed q (List.replicate B 0) [] 0

theorem point {B : ℕ} {q u : Row} (len : q.length=u.length) (agree : agrees B q)
    (fixed : step B q u=u) (m : ℕ) (hi : m<u.length) :
    Q B m+(∑ j ∈ range (m-B),val u j)=val u m := by
  have ht : m < (step B q u).length := by rw [fixed]; exact hi
  have at_m := congrArg (fun xs : Row => val xs m) fixed
  change val (step B q u) m = val u m at at_m
  rw [val_at _ m ht] at at_m
  simp only [step,List.getElem_zipWith] at at_m
  unfold agrees at agree
  rw [agree] at at_m
  by_cases early : m<B
  · rw [List.getElem_append_left (by simpa using early),List.getElem_replicate] at at_m
    simpa only [Nat.sub_eq_zero_of_le early.le,Finset.range_zero,Finset.sum_empty] using at_m
  · rw [List.getElem_append_right (by simp; omega)] at at_m
    simp only [List.length_replicate] at at_m
    have idx : m-B<(sums 0 u).length := by rw [length_sums]; omega
    rw [←val_at _ _ idx,prefix_at _ _ _ (by omega),zero_add] at at_m
    exact at_m

theorem ceiling {B : ℕ} {q u : Row} (len : q.length=u.length) (agree : agrees B q)
    (fixed : step B q u=u) (m : ℕ) (hi : m<u.length) : P m≤val u m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have eq := point len agree fixed m hi
    by_cases low : m≤B
    · have e := PartitionBoundary.plateau m B low
      change Q B m=P m at e
      simpa only [e,Nat.sub_eq_zero_of_le low,Finset.range_zero,Finset.sum_empty,add_zero] using eq.le
    · have h := PartitionGlobalDefect.defect B (m-B)
      rw [show B+(m-B)=m by omega] at h
      have sub : S (m-B) ≤ ∑ i ∈ range (m-B),val u i := by
        apply Finset.sum_le_sum
        intro i mem
        have lt := mem_range.mp mem
        exact ih i (by omega) (by omega)
      exact h.trans ((Nat.add_le_add_left sub _).trans eq.le)

theorem strict {B : ℕ} {q u : Row} (len : q.length=u.length) (agree : agrees B q)
    (fixed : step B q u=u) (g : gaps q u=true) (m K : ℕ) (lo : 38 ≤ m) (hi : m+1<u.length) (cap : B≤K) :
    Q K (m-1)*Q K (m+1)<Q K m^2 := by
  have upper (i : ℕ) (h : i<u.length) : Q K i≤val u i := (PartitionGlobalDefect.upper i K).trans (ceiling len agree fixed i h)
  exact ((Nat.mul_le_mul (upper _ (by omega)) (upper _ hi)).trans_lt (gap B q u len agree g m lo hi)).trans_le (Nat.pow_le_pow_left (cap_monotone m cap) 2)

end PartitionSummedEnvelope

namespace PartitionFastBox
open PartitionMassTransfer PartitionCheckpoint PartitionFiniteRows

private theorem below {k t : ℕ} (below : k+t<40) {xs ys : Row}
    (old : Valid k xs) (link : build t k xs=ys) : Valid (k+t) ys := by
  obtain ⟨agr,len⟩ := build_ok k t xs old.agree
  rw [link] at agr len
  exact ⟨len.trans old.len,agr,by intros; omega⟩

private theorem start : Valid 1 (List.replicate 2641 1) :=
  ⟨List.length_replicate,ones 2640,by intros; omega⟩

def b5 := PartitionPackedRows.advance 4 1 (PartitionPackedRows.advance 1 0 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v5 : Valid 5 (PartitionPackedRows.row b5) := below (t:=4) (by decide : 5<40) start (by decide +kernel)

def b9 := PartitionPackedRows.advance 4 5 b5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v9 : Valid 9 (PartitionPackedRows.row b9) := below (t:=4) (by decide : 9<40) v5 (by decide +kernel)

def b13 := PartitionPackedRows.advance 4 9 b9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v13 : Valid 13 (PartitionPackedRows.row b13) := below (t:=4) (by decide : 13<40) v9 (by decide +kernel)

def b17 := PartitionPackedRows.advance 4 13 b13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v17 : Valid 17 (PartitionPackedRows.row b17) := below (t:=4) (by decide : 17<40) v13 (by decide +kernel)

def b21 := PartitionPackedRows.advance 4 17 b17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v21 : Valid 21 (PartitionPackedRows.row b21) := below (t:=4) (by decide : 21<40) v17 (by decide +kernel)

def b25 := PartitionPackedRows.advance 4 21 b21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v25 : Valid 25 (PartitionPackedRows.row b25) := below (t:=4) (by decide : 25<40) v21 (by decide +kernel)

def b29 := PartitionPackedRows.advance 4 25 b25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v29 : Valid 29 (PartitionPackedRows.row b29) := below (t:=4) (by decide : 29<40) v25 (by decide +kernel)

def b33 := PartitionPackedRows.advance 4 29 b29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v33 : Valid 33 (PartitionPackedRows.row b33) := below (t:=4) (by decide : 33<40) v29 (by decide +kernel)

def b37 := PartitionPackedRows.advance 4 33 b33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v37 : Valid 37 (PartitionPackedRows.row b37) := below (t:=4) (by decide : 37<40) v33 (by decide +kernel)

def b39 := PartitionPackedRows.advance 2 37 b37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v39 : Valid 39 (PartitionPackedRows.row b39) := below (t:=2) (by decide : 39<40) v37 (by decide +kernel)

def b43 := PartitionPackedRows.advance 4 39 b39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v43 : Valid 43 (PartitionPackedRows.row b43) := PartitionLinearCheck.extend 4 _ v39 (by decide +kernel)

def b47 := PartitionPackedRows.advance 4 43 b43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v47 : Valid 47 (PartitionPackedRows.row b47) := PartitionLinearCheck.extend 4 _ v43 (by decide +kernel)

def b51 := PartitionPackedRows.advance 4 47 b47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v51 : Valid 51 (PartitionPackedRows.row b51) := PartitionLinearCheck.extend 4 _ v47 (by decide +kernel)

def b55 := PartitionPackedRows.advance 4 51 b51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def v55 : Valid 55 (PartitionPackedRows.row b55) := PartitionLinearCheck.extend 4 _ v51 (by decide +kernel)

end PartitionFastBox

namespace PartitionRadixLaw
open PartitionMassTransfer
/-- Evaluation of a truncated series at an integer base. -/
def encode (b : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => encode b a n+a n*b^n

theorem addition (b : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    encode b (fun i => f i+g i) n=encode b f n+encode b g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [encode,ih]; ring

theorem shift (b k n : ℕ) (a : ℕ → ℕ) :
    encode b (fun i => if k ≤ i then a (i-k) else 0) n = b^k*encode b a (n-k) := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,ih]
    by_cases h : k ≤ n
    · rw [if_pos h,show n+1-k=(n-k)+1 by omega,encode]
      have e : b^n=b^(n-k)*b^k := by rw [←pow_add,Nat.sub_add_cancel h]
      conv_lhs => arg 2; rw [e]
      ring
    · simp [if_neg h,Nat.sub_eq_zero_of_le (show n ≤ k by omega),Nat.sub_eq_zero_of_le (show n+1 ≤ k by omega),encode]

theorem truncate (b : ℕ) (a : ℕ → ℕ) {r n : ℕ} (h : r ≤ n) :
    encode b a n ≡ encode b a r [MOD b^r] := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have z : a n*b^n ≡ 0 [MOD b^r] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow b h) _)
    exact (ih.add z).trans (by simp [Nat.ModEq])

theorem equation (b k n : ℕ) :
    encode b (Q (k+1)) n ≡ encode b (Q k) n + b^(k+1)*encode b (Q (k+1)) n [MOD b^n] := by
  have f : Q (k+1)=fun i => Q k i+(if k+1 ≤ i then Q (k+1) (i-(k+1)) else 0) := funext (recurrence k)
  conv_lhs => rw [f,addition,shift]
  apply Nat.ModEq.add_left
  by_cases h : k+1 ≤ n
  · have h' := (truncate b (Q (k+1)) (Nat.sub_le n (k+1))).symm.mul_left' (b^(k+1))
    rwa [←pow_add,show k+1+(n-(k+1))=n by omega] at h'
  · have z (a : ℕ) : b^(k+1)*a ≡ 0 [MOD b^n] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact (z _).trans (z _).symm

theorem unique (b n s x y a : ℕ) (hx : x ≡ a+(b*s)*x [MOD b^n])
    (hy : y ≡ a+(b*s)*y [MOD b^n]) : x ≡ y [MOD b^n] := by
  have all (r : ℕ) (hr : r ≤ n) : x ≡ y [MOD b^r] := by
    induction r with
    | zero => simp [Nat.ModEq,Nat.mod_one]
    | succ r ih =>
      have h := ((ih (by omega)).mul_left s).mul_left' b
      rw [←pow_succ'] at h
      have add := (h.add_left a)
      simp only [←Nat.mul_assoc] at add
      exact ((hx.of_dvd (pow_dvd_pow b hr)).trans add).trans (hy.of_dvd (pow_dvd_pow b hr)).symm
  exact all n (by omega)
end PartitionRadixLaw

namespace PartitionRadixRead
open PartitionMassTransfer PartitionRadixLaw PartitionCheckpoint PartitionFiniteRows

theorem small (b : ℕ) (a : ℕ → ℕ) (n : ℕ) (hb : 0<b) (bound : ∀ i, i<n → a i<b) :
    encode b a n<b^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i hi => bound i (by omega))
    have w := bound n (by omega)
    simp only [encode,pow_succ]
    calc
      _ < b^n+a n*b^n := Nat.add_lt_add_right h _
      _ = (a n+1)*b^n := by ring
      _ ≤ _ := by rw [Nat.mul_comm (b^n) b]; exact Nat.mul_le_mul_right _ w

theorem read (b x n i : ℕ) (a : ℕ → ℕ) (hb : 0<b) (hi : i<n) (bound : ∀ j, j<n → a j<b)
    (cert : x ≡ encode b a n [MOD b^n]) : x/b^i%b = a i := by
  have h := (cert.of_dvd (pow_dvd_pow b (show i+1 ≤ n by omega))).trans (truncate b a (show i+1 ≤ n by omega))
  have e : x % b^(i+1) = encode b a (i+1) := Eq.trans h (Nat.mod_eq_of_lt (small b a _ hb (fun j hj => bound j (by omega))))
  rw [←Nat.mod_mul_right_div_self,←pow_succ,e,encode,Nat.add_mul_div_right _ _ (pow_pos hb _),Nat.div_eq_of_lt (small b a i hb (fun j hj => bound j (by omega))),zero_add]

abbrev B : ℕ := 2^256
def chunks : ℕ → ℕ → Row
  | 0,_ => []
  | t+1,x => unpack 32 (x%B^32) ++ chunks t (x/B^32)

theorem unpack_len (n x : ℕ) : (unpack n x).length=n := by
  induction n generalizing x <;> simp_all [unpack]
theorem chunks_len (t x : ℕ) : (chunks t x).length=32*t := by
  induction t generalizing x <;> simp_all [chunks,unpack_len,Nat.mul_succ,Nat.add_comm]
theorem unpack_at (n x i : ℕ) (hi : i<n) : (unpack n x)[i]'(by rwa [unpack_len])=x/B^i%B := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unpack,B]
    | succ i => simpa only [unpack,List.getElem_cons_succ,ih _ _ (by omega : i<n),Nat.div_div_eq_div_mul,←pow_succ'] using (rfl : x/B^(i+1)%B=x/B^(i+1)%B)

theorem chunks_at (t x i : ℕ) (hi : i<32*t) :
    (chunks t x)[i]'(by rwa [chunks_len])=x/B^i%B := by
  induction t generalizing x i with
  | zero => omega
  | succ t ih =>
    change (unpack 32 (x%B^32) ++ chunks t (x/B^32))[i]'(by simp only [List.length_append,unpack_len,chunks_len]; omega)=_
    by_cases first : i<32
    · rw [List.getElem_append_left (by rwa [unpack_len]),unpack_at _ _ _ first]
      have e : B^32=B^i*B^(32-i) := by rw [←pow_add]; congr 1; omega
      rw [e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
    · rw [List.getElem_append_right (by rw [unpack_len]; omega)]
      simp only [unpack_len]
      rw [ih _ _ (by omega),Nat.div_div_eq_div_mul,←pow_add,show 32+(i-32)=i by omega]
end PartitionRadixRead

namespace PartitionRadixBound
open PartitionFiniteRows PartitionSummedEnvelope PartitionEnvelopeCheck PartitionMassTransfer
def q : Row := PartitionPackedRows.row PartitionFastBox.b55
def u : Row := envelope 55 q
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def certificate : step 55 q u=u ∧ u.length=2641 ∧ u.all (fun x => decide (x<2^256))=true := by decide +kernel

theorem digits (K i : ℕ) (hi : i<2641) : Q K i<2^256 := by
  have len : q.length=2641 := PartitionFastBox.v55.len
  have ok : agrees 55 q := PartitionFastBox.v55.agree
  have h := ceiling (len.trans certificate.2.1.symm) ok certificate.1 i (by rwa [certificate.2.1])
  have hu : i<u.length := by rwa [certificate.2.1]
  have strict := of_decide_eq_true (List.all_eq_true.mp certificate.2.2 u[i] (List.getElem_mem hu))
  exact (PartitionGlobalDefect.upper i K).trans_lt (h.trans_lt (by rwa [val_at u i hu]))
end PartitionRadixBound

namespace PartitionRadixCover
open PartitionRadixLaw PartitionRadixRead PartitionFiniteRows PartitionMassTransfer PartitionLinearCheck

abbrev N : ℕ := 2641
def decoded (x : ℕ) : Row := (chunks 83 x).take N
theorem size (x : ℕ) : (decoded x).length=N := by simp [decoded,chunks_len,N]
def Good (k x : ℕ) := x ≡ encode B (Q k) N [MOD B^N]
theorem agree (k x : ℕ) (h : Good k x) : agrees k (decoded x) := by
  intro i hi
  have bound : i<N := by rwa [size] at hi
  simp only [decoded,List.getElem_take]
  rw [chunks_at _ _ _ (by dsimp [N] at bound; omega)]
  exact read B x N i _ (by decide) bound (PartitionRadixBound.digits k) h

theorem toDigits (a : ℕ → ℕ) (n : ℕ) : Nat.ofDigits B ((List.range n).map a)=encode B a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,Nat.ofDigits_append,ih,
      List.length_map,List.length_range,Nat.ofDigits_singleton,encode]
    rw [Nat.mul_comm (B^n)]

theorem begin_good {k x : ℕ} (xs : Row) (len : xs.length=N) (ok : agrees k xs) (eq : Nat.ofDigits B xs=x) : Good k x := by
  have e : xs=(List.range N).map (Q k) := by
    apply List.ext_getElem
    · simp [len]
    · intro i h h'; simpa only [List.getElem_map,List.getElem_range] using ok i h
  rw [e,toDigits] at eq
  unfold Good; rw [eq]

def rule (k x y : ℕ) : Bool :=
  decide (y % B^N = (x + (y <<< (256*(k+1)))) % B^N)

theorem next_rule (b n k x y : ℕ) (h : x ≡ encode b (Q k) n [MOD b^n])
    (v : y ≡ x+b^(k+1)*y [MOD b^n]) : y ≡ encode b (Q (k+1)) n [MOD b^n] := by
  have e := equation b k n
  rw [pow_succ'] at v e
  exact unique b n (b^k) _ _ (encode b (Q k) n) (v.trans (h.add_right _)) e

theorem next_good {k x y : ℕ} (h : Good k x) (r : rule k x y=true) : Good (k+1) y := by
  have v := of_decide_eq_true r
  change y % B^N = (x+(y <<< (256*(k+1)))) % B^N at v
  have sx : y <<< (256*(k+1))=B^(k+1)*y := by rw [Nat.shiftLeft_eq]; dsimp only [B]; rw [←pow_mul,Nat.mul_comm y]
  rw [sx] at v
  change y ≡ x+B^(k+1)*y [MOD B^N] at v
  exact next_rule B N k x y h v

def Covered (k : ℕ) := ∀ j m : ℕ, 40 ≤ j → j ≤ k → 38 ≤ m → m+1<N →
  Q j (m-1)*Q j (m+1)<Q j m^2

end PartitionRadixCover

namespace PartitionTailCover
open PartitionRadixRead PartitionRadixCover PartitionLinearCheck PartitionMassTransfer PartitionFiniteRows
open PartitionSummedEnvelope PartitionEnvelopeCheck

def suffix (x s : ℕ) : Row :=
  (chunks ((N-s+31)/32) (x >>> (256*s))).take (N-s)

theorem suffix_len (x s : ℕ) : (suffix x s).length=N-s := by
  simp only [suffix,List.length_take,chunks_len]
  omega

theorem suffix_at {k x : ℕ} (ok : Good k x) (s i : ℕ) (h : i<(suffix x s).length) :
    (suffix x s)[i]=Q k (s+i) := by
  have h' := h; rw [suffix_len] at h'
  have lt : i<32*((N-s+31)/32) := by omega
  have z := PartitionRadixRead.read B x N (s+i) _ (by decide) (by omega : s+i<N) (PartitionRadixBound.digits k) ok
  simp only [suffix,List.getElem_take,chunks_at _ _ _ lt,Nat.shiftRight_eq_div_pow]
  rw [show 2^(256*s)=B^s by simp only [B,pow_mul],Nat.div_div_eq_div_mul,←pow_add]
  exact z

def Prefix (k m : ℕ) := ∀ K i, k ≤ K → 38 ≤ i → i ≤ m →
  Q K (i-1)*Q K (i+1)<Q K i^2

def seed (x m : ℕ) := (decoded x).take (m+2)
def upper (k x m : ℕ) := envelope k (seed x m)
def valid (k x m : ℕ) := 
  let q := seed x m
  let u := upper k x m
  step k q u=u ∧ u.length=m+2 ∧ gaps q u=true

theorem prefix_ok {k x m : ℕ} (good : Good k x) (hm : m+2 ≤ N) (cert : valid k x m) : Prefix k m := by
  let q := seed x m
  let u := upper k x m
  have len : q.length=m+2 := by simp [q,seed,size,Nat.min_eq_left hm]
  have ac : agrees k q := by
    intro i hi
    simp only [q,seed,List.getElem_take]
    apply agree _ _ good
  obtain ⟨fix,ul,g⟩ := cert
  intro K i hk lo hi
  apply PartitionSummedEnvelope.strict (len.trans ul.symm) ac fix g i K lo _ hk
  rw [ul]; omega

def fromIndex (k m : ℕ) := max (firstIndex k) m
def run (m : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,x => some x
  | t+1,k,x =>
    let y := PartitionPackedRows.advance 1 k x
    if rule k x y && triples (suffix y (fromIndex k m)) then run m t (k+1) y else none

theorem extend {base m k x y : ℕ} (pref : Prefix base m) (bk : base ≤ k) (t : ℕ)
    (ok : Good k x) (prev : Covered k) (cert : run m t k x=some y) :
    Good (k+t) y ∧ Covered (k+t) := by
  induction t generalizing k x with
  | zero =>
    have e : x=y := Option.some.inj cert
    simpa only [Nat.add_zero,←e] using And.intro ok prev
  | succ t ih =>
    let z := PartitionPackedRows.advance 1 k x
    let start := fromIndex k m
    change (if rule k x z && triples (suffix z start) then run m t (k+1) z else none)=some y at cert
    split at cert
    · rename_i yes
      obtain ⟨r,g⟩ := Bool.and_eq_true_iff.mp yes
      have next := next_good ok r
      have cov : Covered (k+1) := by
        intro j i jl ju il iu
        by_cases old : j ≤ k
        · exact prev j i jl old il iu
        rw [show j=k+1 by omega] at jl ⊢
        by_cases early : i ≤ m
        · exact pref _ _ (by omega) il early
        by_cases stable : i+1<k+1 ∧ 40 ≤ k
        · have e (a : ℕ) (lo : a<k+1) : Q (k+1) a=Q k a := by rw [recurrence,if_neg (by omega),add_zero]
          rw [e _ (by omega),e _ stable.1,e _ (by omega)]
          exact prev _ _ stable.2 (le_refl _) il iu
        have lt : start < i := by dsimp [start,fromIndex,firstIndex]; split <;> omega
        let a := i-1-start
        have triple := at_three a (suffix z start) (by rw [suffix_len]; dsimp [a]; omega) g
        simp only [suffix_at next] at triple
        rwa [show start+a=i-1 by dsimp [a]; omega,show start+(a+2)=i+1 by dsimp [a]; omega,
          show start+(a+1)=i by dsimp [a]; omega] at triple
      rw [show k+(t+1)=k+1+t by omega]
      exact ih (by omega) next cov cert
    · contradiction
end PartitionTailCover


namespace PartitionFastBox
open PartitionRadixCover PartitionMassTransfer PartitionFiniteRows

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c55 : Good 55 b55 ∧ Covered 55 := by
  refine ⟨begin_good _ v55.len v55.agree (by decide +kernel),?_⟩
  intro j m hj hk hm ht
  exact v55.covered j m hj hk hm (by dsimp [N] at ht; omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def pref55 := PartitionTailCover.prefix_ok c55.1 (m:=78) (by decide) (by unfold PartitionTailCover.valid; decide +kernel)

def b59 := PartitionPackedRows.advance 4 55 b55
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c59 : Good 59 b59 ∧ Covered 59 := PartitionTailCover.extend pref55 (by decide : 55≤55) 4 c55.1 c55.2 (by decide +kernel)

def b63 := PartitionPackedRows.advance 4 59 b59
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c63 : Good 63 b63 ∧ Covered 63 := PartitionTailCover.extend pref55 (by decide : 55≤59) 4 c59.1 c59.2 (by decide +kernel)

def b67 := PartitionPackedRows.advance 4 63 b63
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c67 : Good 67 b67 ∧ Covered 67 := PartitionTailCover.extend pref55 (by decide : 55≤63) 4 c63.1 c63.2 (by decide +kernel)

def b71 := PartitionPackedRows.advance 4 67 b67
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c71 : Good 71 b71 ∧ Covered 71 := PartitionTailCover.extend pref55 (by decide : 55≤67) 4 c67.1 c67.2 (by decide +kernel)

def b75 := PartitionPackedRows.advance 4 71 b71
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c75 : Good 75 b75 ∧ Covered 75 := PartitionTailCover.extend pref55 (by decide : 55≤71) 4 c71.1 c71.2 (by decide +kernel)

def b79 := PartitionPackedRows.advance 4 75 b75
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c79 : Good 79 b79 ∧ Covered 79 := PartitionTailCover.extend pref55 (by decide : 55≤75) 4 c75.1 c75.2 (by decide +kernel)

def b83 := PartitionPackedRows.advance 4 79 b79
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c83 : Good 83 b83 ∧ Covered 83 := PartitionTailCover.extend pref55 (by decide : 55≤79) 4 c79.1 c79.2 (by decide +kernel)

def b87 := PartitionPackedRows.advance 4 83 b83
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c87 : Good 87 b87 ∧ Covered 87 := PartitionTailCover.extend pref55 (by decide : 55≤83) 4 c83.1 c83.2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def pref87 := PartitionTailCover.prefix_ok c87.1 (m:=144) (by decide) (by unfold PartitionTailCover.valid; decide +kernel)

def b91 := PartitionPackedRows.advance 4 87 b87
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c91 : Good 91 b91 ∧ Covered 91 := PartitionTailCover.extend pref87 (by decide : 87≤87) 4 c87.1 c87.2 (by decide +kernel)

def b95 := PartitionPackedRows.advance 4 91 b91
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c95 : Good 95 b95 ∧ Covered 95 := PartitionTailCover.extend pref87 (by decide : 87≤91) 4 c91.1 c91.2 (by decide +kernel)

def b99 := PartitionPackedRows.advance 4 95 b95
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c99 : Good 99 b99 ∧ Covered 99 := PartitionTailCover.extend pref87 (by decide : 87≤95) 4 c95.1 c95.2 (by decide +kernel)

def b103 := PartitionPackedRows.advance 4 99 b99
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c103 : Good 103 b103 ∧ Covered 103 := PartitionTailCover.extend pref87 (by decide : 87≤99) 4 c99.1 c99.2 (by decide +kernel)

def b107 := PartitionPackedRows.advance 4 103 b103
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c107 : Good 107 b107 ∧ Covered 107 := PartitionTailCover.extend pref87 (by decide : 87≤103) 4 c103.1 c103.2 (by decide +kernel)

def b111 := PartitionPackedRows.advance 4 107 b107
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c111 : Good 111 b111 ∧ Covered 111 := PartitionTailCover.extend pref87 (by decide : 87≤107) 4 c107.1 c107.2 (by decide +kernel)

def b115 := PartitionPackedRows.advance 4 111 b111
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c115 : Good 115 b115 ∧ Covered 115 := PartitionTailCover.extend pref87 (by decide : 87≤111) 4 c111.1 c111.2 (by decide +kernel)

def b119 := PartitionPackedRows.advance 4 115 b115
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c119 : Good 119 b119 ∧ Covered 119 := PartitionTailCover.extend pref87 (by decide : 87≤115) 4 c115.1 c115.2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def pref119 := PartitionTailCover.prefix_ok c119.1 (m:=222) (by decide) (by unfold PartitionTailCover.valid; decide +kernel)

def b123 := PartitionPackedRows.advance 4 119 b119
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c123 : Good 123 b123 ∧ Covered 123 := PartitionTailCover.extend pref119 (by decide : 119≤119) 4 c119.1 c119.2 (by decide +kernel)

def b127 := PartitionPackedRows.advance 4 123 b123
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c127 : Good 127 b127 ∧ Covered 127 := PartitionTailCover.extend pref119 (by decide : 119≤123) 4 c123.1 c123.2 (by decide +kernel)

def b131 := PartitionPackedRows.advance 4 127 b127
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c131 : Good 131 b131 ∧ Covered 131 := PartitionTailCover.extend pref119 (by decide : 119≤127) 4 c127.1 c127.2 (by decide +kernel)

def b135 := PartitionPackedRows.advance 4 131 b131
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c135 : Good 135 b135 ∧ Covered 135 := PartitionTailCover.extend pref119 (by decide : 119≤131) 4 c131.1 c131.2 (by decide +kernel)

def b139 := PartitionPackedRows.advance 4 135 b135
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c139 : Good 139 b139 ∧ Covered 139 := PartitionTailCover.extend pref119 (by decide : 119≤135) 4 c135.1 c135.2 (by decide +kernel)

def b143 := PartitionPackedRows.advance 4 139 b139
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c143 : Good 143 b143 ∧ Covered 143 := PartitionTailCover.extend pref119 (by decide : 119≤139) 4 c139.1 c139.2 (by decide +kernel)

def b147 := PartitionPackedRows.advance 4 143 b143
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c147 : Good 147 b147 ∧ Covered 147 := PartitionTailCover.extend pref119 (by decide : 119≤143) 4 c143.1 c143.2 (by decide +kernel)

def b151 := PartitionPackedRows.advance 4 147 b147
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c151 : Good 151 b151 ∧ Covered 151 := PartitionTailCover.extend pref119 (by decide : 119≤147) 4 c147.1 c147.2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def pref151 := PartitionTailCover.prefix_ok c151.1 (m:=311) (by decide) (by unfold PartitionTailCover.valid; decide +kernel)

def b155 := PartitionPackedRows.advance 4 151 b151
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c155 : Good 155 b155 ∧ Covered 155 := PartitionTailCover.extend pref151 (by decide : 151≤151) 4 c151.1 c151.2 (by decide +kernel)

def b159 := PartitionPackedRows.advance 4 155 b155
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def c159 : Good 159 b159 ∧ Covered 159 := PartitionTailCover.extend pref151 (by decide : 151≤155) 4 c155.1 c155.2 (by decide +kernel)

theorem upto159 : Covered 159 := c159.2
theorem radix159 : Good 159 b159 := c159.1
end PartitionFastBox

namespace PartitionTangentEnvelope
open Finset PartitionMassTransfer
/-- Delayed mass coefficients are extended by zero at negative indices. -/
noncomputable def shifted (d k n : ℕ) : ℤ := if d≤n then (Q k (n-d):ℤ) else 0

theorem shift_rule (d k n : ℕ) :
    shifted d (k+1) n=shifted d k n+if k+1≤n then shifted d (k+1) (n-(k+1)) else 0 := by
  unfold shifted
  by_cases hd : d≤n
  · simp only [if_pos hd]
    rw [PartitionMassTransfer.recurrence k (n-d),Nat.cast_add]
    by_cases hk : k+1≤n-d
    · simp [hk,show k+1≤n by omega,show d≤n-(k+1) by omega,show n-d-(k+1)=n-(k+1)-d by omega]
    · by_cases hn : k+1≤n
      · simp [hk,hn,show ¬d≤n-(k+1) by omega]
      · simp [hk,hn]
  · have no : ¬d≤n-(k+1) := by omega
    simp [hd,no]

noncomputable def curve (a b k n : ℕ) : ℤ :=
  (b:ℤ)^2*shifted 0 k n-2*(a:ℤ)*b*shifted 1 k n+(a:ℤ)^2*shifted 2 k n

theorem curve_rule (a b k n : ℕ) : curve a b (k+1) n=curve a b k n+
    if k+1≤n then curve a b (k+1) (n-(k+1)) else 0 := by
  unfold curve
  rw [shift_rule 0 k n,shift_rule 1 k n,shift_rule 2 k n]
  split <;> ring

def total (u : ℕ → ℕ) (n : ℕ) : ℤ := ∑ j∈range n,(u j:ℤ)
theorem total_succ (u : ℕ → ℕ) (n : ℕ) : total u (n+1)=total u n+u n := by
  simp [total,Finset.sum_range_succ]
theorem total_nonneg (u : ℕ → ℕ) (n : ℕ) : 0≤total u n := by unfold total; positivity

/-- An upper sequence constructed from the positive part of a signed row
controls all later caps. The missing-part correction starts at B+1. -/
theorem signed_bound (F : ℕ → ℕ → ℤ) (step : ∀ k n,F (k+1) n=F k n+
    if k+1≤n then F (k+1) (n-(k+1)) else 0) (B N : ℕ) (u : ℕ → ℕ)
    (sup : ∀ n, n<N → (F B n).toNat+total u (n-B) ≤ (u n:ℤ))
    (n : ℕ) (hi : n<N) (K : ℕ) (hk : B≤K) :
    F K n ≤ F B n+total u (n-B) - total u (n-K) := by
  induction n using Nat.strong_induction_on generalizing K with
  | h n ih =>
    induction K,hk using Nat.le_induction with
    | base => omega
    | succ k kb ind =>
      rw [step]
      by_cases fit : k+1≤n
      · rw [if_pos fit]
        have lr : n-(k+1)<n := by omega
        have t := ih (n-(k+1)) lr (by omega) (k+1) (by omega)
        have bound := sup (n-(k+1)) (by omega)
        have nn := total_nonneg u ((n-(k+1))-(k+1))
        have pt : F B (n-(k+1)) ≤ ((F B (n-(k+1))).toNat:ℤ) := by omega
        have e : total u (n-k)=total u (n-(k+1))+u (n-(k+1)) := by
          rw [show n-k=(n-(k+1))+1 by omega,total_succ]
        omega
      · rw [if_neg fit]
        have e : n-k=n-(k+1) := by omega
        rw [e] at ind; omega

/-- A negative second difference at slope a/b implies strict log concavity. -/
theorem discriminant (x y z a b : ℤ) (xp : 0<x) (cur : b^2*z-2*a*b*y+a^2*x<0) :
    x*z<y^2 := by
  by_contra! fail
  have p := mul_neg_of_pos_of_neg xp cur
  have sq := sq_nonneg (b*y-a*x)
  have h := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr fail)
  nlinarith only [p,sq,h]

theorem gap {a b K m : ℕ} (kpos : 0 < K) (mpos : 0 < m) (neg : curve a b K (m+1)<0) :
    Q K (m-1)*Q K (m+1)<Q K m^2 := by
  have h : (b:ℤ)^2*(Q K (m+1):ℤ)-2*(a:ℤ)*b*(Q K m:ℤ)+(a:ℤ)^2*(Q K (m-1):ℤ)<0 := by
    simpa [curve,shifted,show 2 ≤ m+1 by omega,show m+1-2=m-1 by omega] using neg
  have pp : 0<(Q K (m-1):ℤ) := by exact_mod_cast PartitionMassTransfer.positive K (m-1) kpos
  exact_mod_cast discriminant _ _ _ _ _ pp h
end PartitionTangentEnvelope

namespace PartitionTangentCheck
open Finset hiding val
open PartitionTangentEnvelope PartitionSummedEnvelope PartitionEnvelopeCheck PartitionFiniteRows PartitionRadixCover

def wrow (a b : ℕ) (q : Row) : List ℤ :=
  List.zipWith (fun (z : ℕ) (xy : ℕ × ℕ) =>
    (b:ℤ)^2*(z:ℤ)-2*(a:ℤ)*b*(xy.1:ℤ)+(a:ℤ)^2*(xy.2:ℤ))
    q ((0::q).zip (0::0::q))
theorem wlen (a b : ℕ) (q : Row) : (wrow a b q).length=q.length := by
  simp [wrow,List.length_zip]

theorem lag {q : Row} {K : ℕ} (ok : agrees K q) (d i : ℕ) (hi : i < q.length) :
    (((List.replicate d 0++q)[i]'(by simp; omega):ℕ):ℤ)=shifted d K i := by
  by_cases large : d ≤ i
  · rw [List.getElem_append_right (by simp; omega)]
    simpa only [List.length_replicate,shifted,if_pos large] using
      congrArg (fun v : ℕ => (v:ℤ)) (ok (i-d) (by omega))
  · rw [List.getElem_append_left (by simp; omega),List.getElem_replicate]
    simp [shifted,large]

theorem watt {q : Row} {K : ℕ} (ok : agrees K q) (a b i : ℕ) (hi : i < q.length) :
    (wrow a b q)[i]'(by rwa [wlen])=curve a b K i := by
  have s0 := lag ok 0 i hi
  have s1 := lag ok 1 i hi
  have s2 := lag ok 2 i hi
  change (q[i]:ℤ)=_ at s0
  change (((0::q)[i]'(by simp;omega):ℕ):ℤ)=_ at s1
  change (((0::0::q)[i]'(by simp;omega):ℕ):ℤ)=_ at s2
  simp only [wrow,List.getElem_zipWith,List.getElem_zip,curve,s0,s1,s2]

theorem step_value (B : ℕ) (q u : Row) (len : q.length=u.length)
    (fixed : step B q u=u) (i : ℕ) (hi : i < u.length) :
    val u i=val q i+∑ j∈range (i-B),val u j := by
  have lt : i < (step B q u).length := by rwa [fixed]
  have at_i := congrArg (fun xs : Row => val xs i) fixed
  rw [val_at _ i lt] at at_i
  simp only [step,List.getElem_zipWith] at at_i
  rw [val_at _ i (by omega : i < q.length)]
  by_cases early : i < B
  · rw [List.getElem_append_left (by simpa using early),List.getElem_replicate] at at_i
    simpa only [Nat.sub_eq_zero_of_le early.le,Finset.range_zero,Finset.sum_empty,add_zero] using at_i.symm
  · rw [List.getElem_append_right (by simp;omega)] at at_i
    simp only [List.length_replicate] at at_i
    have idx : i-B < (sums 0 u).length := by rw [length_sums]; omega
    rw [←val_at _ _ idx,prefix_at _ _ _ (by omega),zero_add] at at_i
    exact at_i.symm

/-- A queue propagates the positive part of a signed curvature row. -/
def delay : Row → Row → Row → ℕ → Row
  | [],_,_,_ => []
  | x::xs,front,back,s =>
    let (a,rest,pending) := PartitionScan.pop front back
    let y := x+s
    y::delay xs rest (y::pending) (s+a)

def tests (W : List ℤ) (u : Row) (first : ℕ) : Bool :=
  ((List.zipWith (fun c (v : ℕ) => decide (c+(v:ℤ) < 0)) W u).drop first).all id

def checked (B x a b lo hi : ℕ) : Prop :=
  let q := (decoded x).take (hi+2)
  let W := wrow a b q
  let P := W.map Int.toNat
  let u := delay P (List.replicate B 0) [] 0
  step B P u=u ∧ u.length=hi+2 ∧ tests W u (lo+1)=true

set_option maxHeartbeats 800000 in
theorem correct {B x a b lo hi : ℕ} (good : Good B x) (lim : hi+2 ≤ N)
    (check : checked B x a b lo hi) (K m : ℕ) (hk : B ≤ K) (kp : 0 < K)
    (ml : lo ≤ m) (mp : 0  <  m) (mh : m ≤ hi) :
    PartitionMassTransfer.Q K (m-1)*PartitionMassTransfer.Q K (m+1) < PartitionMassTransfer.Q K m^2 := by
  let q := (decoded x).take (hi+2)
  let W := wrow a b q
  let P := W.map Int.toNat
  let u := delay P (List.replicate B 0) [] 0
  have qlen : q.length=hi+2 := by simp [q,size,Nat.min_eq_left lim]
  have qa : agrees B q := by
    intro i h; simp only [q,List.getElem_take]; apply agree _ _ good
  have wlen' : W.length=hi+2 := (wlen a b q).trans qlen
  have plen : P.length=hi+2 := by simp [P,wlen']
  obtain ⟨fix,len,ts⟩ : step B P u=u ∧ u.length=hi+2 ∧ tests W u (lo+1)=true := check
  have sup (i : ℕ) (h : i < hi+2) : ((curve a b B i).toNat:ℤ)+total (val u) (i-B) ≤ (val u i:ℤ) := by
    have v := step_value B P u (plen.trans len.symm) fix i (by omega)
    have wt := watt qa a b i (by omega)
    have e : val P i=(curve a b B i).toNat := by
      rw [val_at _ i (by omega)]
      simp only [P,List.getElem_map]
      rw [←wt]
    rw [e] at v
    unfold total
    exact_mod_cast v.symm.le
  let i := m+1
  have hi' : i < hi+2 := by dsimp [i]; omega
  have major := signed_bound (curve a b) (curve_rule a b) B (hi+2) (val u) sup i hi' K hk
  let bs := List.zipWith (fun c (v : ℕ) => decide (c+(v:ℤ) < 0)) W u
  have atI : i-(lo+1) < (bs.drop (lo+1)).length := by
    simp only [bs,List.length_drop,List.length_zipWith,wlen',len]; dsimp [i];omega
  have checkedI := List.all_eq_true.mp ts ((bs.drop (lo+1))[i-(lo+1)]) (List.getElem_mem atI)
  simp only [id_eq,bs,List.getElem_drop,List.getElem_zipWith,decide_eq_true_eq] at checkedI
  have ix : lo+1+(i-(lo+1))=i := by dsimp [i];omega
  have neg : curve a b B i+(val u i:ℤ) < 0 := by
    have wt : W[i]'(by omega)=curve a b B i := watt qa a b i (by omega)
    have hh : W[i]'(by omega)+(u[i]'(by omega):ℤ) < 0 := by simpa only [ix] using checkedI
    rw [←wt,val_at u i (by omega)]
    exact hh
  have rem := total_nonneg (val u) (i-K)
  have positive := sup i hi'
  have nn : (0:ℤ)  ≤  (curve a b B i).toNat := by positivity
  exact gap kp mp (by change curve a b K i < 0; linarith only [major,positive,nn,neg,rem])
end PartitionTangentCheck

namespace PartitionFiniteBox
open PartitionMassTransfer PartitionTangentCheck PartitionFastBox PartitionRadixCover
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band0 : checked 159 b159 593 512 38 92 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band1 : checked 159 b159 565 512 93 206 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band2 : checked 159 b159 550 512 207 385 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band3 : checked 159 b159 541 512 386 643 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band4 : checked 159 b159 535 512 644 996 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band5 : checked 159 b159 531 512 997 1423 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band6 : checked 159 b159 528 512 1424 1949 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band7 : checked 159 b159 526 512 1950 2462 := by unfold checked; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private def band8 : checked 159 b159 525 512 2463 2639 := by unfold checked; decide +kernel
theorem verified (k m : ℕ) (hk : 40 ≤ k) (hm : 38 ≤ m) (ht : m < 2640) :
    Q k (m-1)*Q k (m+1)<Q k m^2 := by
  by_cases finite : k ≤ 159
  · exact upto159 k m hk finite hm (by dsimp [N]; omega)
  have ge : 159 ≤ k := by omega
  by_cases h0 : m ≤ 92
  · exact correct radix159 (by decide) band0 k m ge (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : m ≤ 206
  · exact correct radix159 (by decide) band1 k m ge (by omega) (by omega) (by omega) (by omega)
  by_cases h2 : m ≤ 385
  · exact correct radix159 (by decide) band2 k m ge (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : m ≤ 643
  · exact correct radix159 (by decide) band3 k m ge (by omega) (by omega) (by omega) (by omega)
  by_cases h4 : m ≤ 996
  · exact correct radix159 (by decide) band4 k m ge (by omega) (by omega) (by omega) (by omega)
  by_cases h5 : m ≤ 1423
  · exact correct radix159 (by decide) band5 k m ge (by omega) (by omega) (by omega) (by omega)
  by_cases h6 : m ≤ 1949
  · exact correct radix159 (by decide) band6 k m ge (by omega) (by omega) (by omega) (by omega)
  by_cases h7 : m ≤ 2462
  · exact correct radix159 (by decide) band7 k m ge (by omega) (by omega) (by omega) (by omega)
  exact correct radix159 (by decide) band8 k m ge (by omega) (by omega) (by omega) (by omega)
end PartitionFiniteBox

namespace PartitionPeriod
open PartitionMassTransfer Function Finset

abbrev Seq := ℕ → ℤ

def Flat (L d : ℕ) (f : Seq) := (fwdDiff L)^[d+1] f = 0

theorem next {L d : ℕ} {f : Seq} : Flat L (d+1) f ↔ Flat L d (fwdDiff L f) := by
  simp only [Flat,iterate_succ_apply]

theorem shift {L d : ℕ} {f : Seq} (h : Flat L d f) (s : ℕ) :
    Flat L d (fun n => f (n+s)) := by
  funext n
  simpa only [fwdDiff_iter_comp_add, Pi.zero_apply] using congrFun h (n+s)

theorem add {L d : ℕ} {f g : Seq} (hf : Flat L d f) (hg : Flat L d g) : Flat L d (f+g) := by
  unfold Flat at hf hg ⊢
  rw [fwdDiff_iter_add,hf,hg,add_zero]

theorem sub {L d : ℕ} {f g : Seq} (hf : Flat L d f) (hg : Flat L d g) : Flat L d (f-g) := by
  change (fwdDiff L)^[d+1] (f-g) = 0
  have eq := map_sub ((fwdDiff_aux.fwdDiffₗ ℕ ℤ L)^(d+1)) f g
  unfold Flat at hf hg
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow] at hf hg ⊢
  rw [eq,hf,hg,sub_zero]

theorem mul (L a b : ℕ) (f g : Seq) (hf : Flat L a f) (hg : Flat L b g) : Flat L (a+b) (f*g) := by
  cases a with
  | zero =>
    have periodic (n : ℕ) : f (n+L)=f n := sub_eq_zero.mp (congrFun hf n)
    have eq : fwdDiff L (f*g)=f*fwdDiff L g := by
      funext n
      change f (n+L)*g (n+L)-f n*g n=f n*(g (n+L)-g n)
      rw [periodic]; ring
    cases b with
    | zero =>
      exact show fwdDiff L (f*g)=0 by rw [eq,show fwdDiff L g=0 from hg,mul_zero]
    | succ b =>
      rw [Nat.zero_add,next,eq]
      simpa only [Nat.zero_add] using mul L 0 b f (fwdDiff L g) hf (next.mp hg)
  | succ a =>
    cases b with
    | zero =>
      have periodic (n : ℕ) : g (n+L)=g n := sub_eq_zero.mp (congrFun hg n)
      have eq : fwdDiff L (f*g)=(fwdDiff L f)*g := by
        funext n
        change f (n+L)*g (n+L)-f n*g n=(f (n+L)-f n)*g n
        rw [periodic]; ring
      rw [Nat.add_zero,next,eq]
      exact mul L a 0 _ _ (next.mp hf) hg
    | succ b =>
      have eq : fwdDiff L (f*g)=(fwdDiff L f)*(fun n => g (n+L)) + f*fwdDiff L g := by
        funext n
        change f (n+L)*g (n+L)-f n*g n=(f (n+L)-f n)*g (n+L)+f n*(g (n+L)-g n)
        ring
      rw [show (a+1)+(b+1)=(a+(b+1))+1 by omega,next,eq]
      apply add
      · exact mul L a (b+1) _ _ (next.mp hf) (shift hg L)
      · simpa only [Nat.succ_add,Nat.add_succ] using mul L (a+1) b _ _ hf (next.mp hg)
termination_by a+b

noncomputable abbrev q (k : ℕ) : Seq := fun n => (Q k n : ℤ)

private theorem stride (k m t : ℕ) :
    q (k+1) (m+t*(k+1))-q (k+1) m = ∑ i ∈ range t, q k (m+(i+1)*(k+1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,← ih]
    have eq := recurrence k (m+(t+1)*(k+1))
    rw [if_pos (by nlinarith),show m+(t+1)*(k+1)-(k+1)=m+t*(k+1) by rw [Nat.succ_mul]; omega] at eq
    have eq' : q (k+1) (m+(t+1)*(k+1))=q k (m+(t+1)*(k+1))+q (k+1) (m+t*(k+1)) := by exact_mod_cast eq
    linarith

theorem count (L d : ℕ) (divides : ∀ j, 1 ≤ j → j ≤ d+1 → j ∣ L) : Flat L d (q (d+1)) := by
  induction d with
  | zero =>
    have one (m : ℕ) : q 1 m=1 := by
      have hi := PartitionFewParts.one (m+1)
      have lo := positive 1 m (by decide)
      change 0 < OMA.S_mo_479729.p (m+1) 1 at lo
      change (OMA.S_mo_479729.p (m+1) 1 : ℤ)=1
      omega
    funext m
    change q 1 (m+L)-q 1 m=0
    rw [one,one,sub_self]
  | succ d ih =>
    have prev := ih (fun j hj hj' => divides j hj (by omega))
    obtain ⟨t,ht⟩ := divides (d+2) (by omega) (le_refl _)
    have eq : fwdDiff L (q (d+2)) = ∑ i ∈ range t, (fun n => q (d+1) (n+(i+1)*(d+2))) := by
      funext n
      simp only [Finset.sum_apply,fwdDiff,ht,mul_comm (d+2) t]
      exact stride (d+1) n t
    rw [next,eq]
    change (fwdDiff L)^[d+1] _=0
    rw [fwdDiff_iter_finsetSum]
    exact sum_eq_zero (fun i _ => shift prev ((i+1)*(d+2)))

end PartitionPeriod

namespace PartitionPeriod
open Function PartitionMassTransfer

/-- The log-concavity determinant centered at mass n+1. -/
noncomputable def det (K : ℕ) (n : ℕ) : ℤ :=
  q K (n+1)*q K (n+1)-q K n*q K (n+2)

theorem flat_det (L d : ℕ) (divides : ∀ j, 1 ≤ j → j ≤ d+1 → j ∣ L) :
    Flat L (d+d) (det (d+1)) := by
  have qflat := count L d divides
  exact sub (mul L d d _ _ (shift qflat 1) (shift qflat 1)) (mul L d d _ _ qflat (shift qflat 2))

theorem propagate {L d : ℕ} {f : Seq} (hf : Flat L d f) (base : ℕ)
    (init : ∀ j ≤ d, 0 ≤ (fwdDiff L)^[j] f base) (strict : 0 < f base) (t : ℕ) :
    (∀ j ≤ d, 0 ≤ (fwdDiff L)^[j] f (base+t*L)) ∧ 0 < f (base+t*L) := by
  induction t with
  | zero => simpa using And.intro init strict
  | succ t ih =>
    have inc (j : ℕ) (hj : j ≤ d) :
        (fwdDiff L)^[j] f (base+t*L) ≤ (fwdDiff L)^[j] f (base+(t+1)*L) := by
      have nonneg : 0 ≤ (fwdDiff L)^[j+1] f (base+t*L) := by
        by_cases last : j=d
        · subst j
          change (fwdDiff L)^[d+1] f=0 at hf
          rw [hf]; exact le_refl _
        · exact ih.1 (j+1) (by omega)
      rw [iterate_succ_apply'] at nonneg
      change 0 ≤ (fwdDiff L)^[j] f ((base+t*L)+L) - (fwdDiff L)^[j] f (base+t*L) at nonneg
      rw [Nat.succ_mul,← Nat.add_assoc]
      linarith
    exact ⟨fun j hj => (ih.1 j hj).trans (inc j hj),ih.2.trans_le (inc 0 (by omega))⟩

theorem sign {L d N : ℕ} (hL : 0 < L) {f : Seq} (hf : Flat L d f)
    (init : ∀ r < L, (∀ j ≤ d, 0 ≤ (fwdDiff L)^[j] f (N+r)) ∧ 0 < f (N+r))
    (n : ℕ) (hn : N ≤ n) : 0 < f n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := init (m%L) (Nat.mod_lt _ hL)
  have p := (propagate hf _ h.1 h.2 (m/L)).2
  rwa [Nat.add_assoc,Nat.mul_comm (m/L) L,Nat.mod_add_div] at p

theorem strict_of_det {K n : ℕ} (h : 0 < det K n) :
    Q K n*Q K (n+2)<Q K (n+1)^2 := by
  change 0 < (Q K (n+1) : ℤ)*(Q K (n+1) : ℤ)-(Q K n : ℤ)*(Q K (n+2) : ℤ) at h
  rw [pow_two]
  exact_mod_cast (sub_pos.mp h)

end PartitionPeriod

namespace PartitionDataLookup
open PartitionPeriod

def masses (K N : ℕ) : List ℤ :=
  ((PartitionTable.rows K (N+K)).reverse.drop K).map (fun row => (row.getD K 0 : ℤ))

private theorem rows_length (K n : ℕ) : (PartitionTable.rows K n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [PartitionTable.rows,List.length_cons,ih]

theorem length (K N : ℕ) : (masses K N).length=N+1 := by
  simp only [masses,List.length_map,List.length_drop,List.length_reverse,rows_length]
  omega

theorem correct (K N i : ℕ) (hi : i < (masses K N).length) : (masses K N)[i]=q K i := by
  have hi' := hi
  rw [length] at hi'
  simp only [masses,List.getElem_map,List.getElem_drop,List.getElem_reverse,rows_length]
  have hidx : N+K+1-1-(K+i) < (PartitionTable.rows K (N+K)).length := by rw [rows_length]; omega
  have eq := PartitionTable.correct K (N+K) (N+K+1-1-(K+i)) K (by omega) (le_refl _)
  rw [List.getD_eq_getElem _ _ hidx,show N+K-(N+K+1-1-(K+i))=i+K by omega] at eq
  exact_mod_cast eq

def discs (xs : List ℤ) : List ℤ :=
  List.zipWith (·-·) ((xs.drop 1).map (fun x => x*x)) (List.zipWith (·*·) xs (xs.drop 2))

def deltas (L : ℕ) (xs : List ℤ) := List.zipWith (·-·) (xs.drop L) xs

def nonnegative (L : ℕ) : ℕ → List ℤ → Bool
  | 0, xs => (xs.take L).all (fun x => decide (0 ≤ x))
  | j+1, xs => (xs.take L).all (fun x => decide (0 ≤ x)) && nonnegative L j (deltas L xs)

theorem disc_length (xs : List ℤ) : (discs xs).length=xs.length-2 := by
  simp only [discs,List.length_zipWith,List.length_map,List.length_drop]
  omega

theorem delta_length (L : ℕ) (xs : List ℤ) : (deltas L xs).length=xs.length-L := by
  simp only [deltas,List.length_zipWith,List.length_drop]
  omega

theorem disc_correct (K N i : ℕ) (hi : i < (discs (masses K N)).length) :
    (discs (masses K N))[i]=det K i := by
  simp only [discs,List.getElem_zipWith,List.getElem_map,List.getElem_drop]
  simp only [correct,det,Nat.add_comm 1 i,Nat.add_comm 2 i]

theorem delta_correct (L i : ℕ) (xs : List ℤ) (hi : i < (deltas L xs).length) :
    (deltas L xs)[i]=xs[L+i]'(by rw [delta_length] at hi; omega) - xs[i]'(by rw [delta_length] at hi; omega) := by
  simp only [deltas,List.getElem_zipWith,List.getElem_drop]


private theorem head_ok (L : ℕ) (xs : List ℤ) (enough : L ≤ xs.length)
    (ok : (xs.take L).all (fun x => decide (0 ≤ x))=true) (i : ℕ) (hi : i < L) :
    0 ≤ xs[i]'(by omega) := by
  have idx : i < (xs.take L).length := by simp only [List.length_take]; omega
  have h := List.all_eq_true.mp ok _ (List.getElem_mem idx)
  simpa using h

theorem sound (L d : ℕ) (xs : List ℤ) (f : Seq)
    (enough : (d+1)*L ≤ xs.length) (values_eq : ∀ i (hi : i < xs.length), xs[i] = f i)
    (checked : nonnegative L d xs=true) (j : ℕ) (hj : j ≤ d) (r : ℕ) (hr : r < L) :
    0 ≤ (fwdDiff L)^[j] f r := by
  have len : L ≤ xs.length := by nlinarith
  induction d generalizing xs f j with
  | zero =>
    obtain rfl : j=0 := by omega
    change 0 ≤ f r
    rw [← values_eq r (by omega)]
    exact head_ok L xs len checked r hr
  | succ d ih =>
    obtain ⟨here,there⟩ := Bool.and_eq_true_iff.mp checked
    cases j with
    | zero =>
      change 0 ≤ f r
      rw [← values_eq r (by omega)]
      exact head_ok L xs len here r hr
    | succ j =>
      rw [Function.iterate_succ_apply]
      rw [Nat.succ_mul] at enough
      have smaller : (d+1)*L ≤ (deltas L xs).length := by rw [delta_length]; omega
      have agrees (i : ℕ) (hi : i < (deltas L xs).length) : (deltas L xs)[i]=fwdDiff L f i := by
        rw [delta_correct,values_eq,values_eq,Nat.add_comm L i]
        rfl
      exact ih (deltas L xs) (fwdDiff L f) smaller agrees there j (by omega) (by nlinarith)

def window (K N L d : ℕ) := (discs (masses K (N+(d+1)*L+1))).drop N

def check (K N L d : ℕ) : Bool :=
  let xs := window K N L d
  (xs.take L).all (fun x => decide (0 < x)) && nonnegative L d xs

theorem verified {d L N : ℕ} (hL : 0 < L) (divides : ∀ j, 1 ≤ j → j ≤ d+1 → j ∣ L)
    (checked : check (d+1) N L (d+d)=true) (m : ℕ) (hm : N < m) :
    PartitionMassTransfer.Q (d+1) (m-1) * PartitionMassTransfer.Q (d+1) (m+1) <
      PartitionMassTransfer.Q (d+1) m ^ 2 := by
  let xs := window (d+1) N L (d+d)
  have len : xs.length=(d+d+1)*L := by
    simp only [xs,window,List.length_drop,disc_length,length]; omega
  have entry (i : ℕ) (hi : i < xs.length) : xs[i]=det (d+1) (N+i) := by
    simp only [xs,window,List.getElem_drop,disc_correct]
  obtain ⟨pos,nonneg⟩ := Bool.and_eq_true_iff.mp checked
  have init (r : ℕ) (hr : r < L) :
      (∀ j ≤ d+d, 0 ≤ (fwdDiff L)^[j] (det (d+1)) (N+r)) ∧ 0 < det (d+1) (N+r) := by
    constructor
    · intro j hj
      have h := sound L (d+d) xs (fun i => det (d+1) (i+N)) len.ge
        (fun i hi => by rw [entry, Nat.add_comm N i]) nonneg j hj r hr
      simpa only [fwdDiff_iter_comp_add,Nat.add_comm r N] using h
    · have hlen : r < xs.length := by rw [len]; nlinarith
      have idx : r < (xs.take L).length := by simp only [List.length_take]; omega
      have h := List.all_eq_true.mp pos ((xs.take L)[r]) (List.getElem_mem idx)
      simpa only [decide_eq_true_eq,List.getElem_take,entry] using h
  have pos' := strict_of_det (sign hL (flat_det L d divides) init (m-1) (by omega))
  simpa only [show m-1+1=m by omega, show m-1+2=m+1 by omega] using pos'

end PartitionDataLookup

namespace PartitionWave
open PartitionPeriod Function

def applyDiffs : List ℕ → Seq → Seq
  | [], f => f
  | h::hs, f => applyDiffs hs (fwdDiff h f)

theorem zeros (hs : List ℕ) : applyDiffs hs 0 = 0 := by
  induction hs with
  | nil => rfl
  | cons a hs ih =>
    change applyDiffs hs (fwdDiff a 0)=0
    rw [show fwdDiff a (0 : Seq)=0 by funext n; exact sub_self 0,ih]

theorem shifted (hs : List ℕ) (f : Seq) (b : ℕ) :
    applyDiffs hs (fun n => f (n+b)) = fun n => applyDiffs hs f (n+b) := by
  induction hs generalizing f with
  | nil => rfl
  | cons s hs ih =>
    change applyDiffs hs (fwdDiff s (fun n => f (n+b))) = _
    rw [show fwdDiff s (fun n => f (n+b)) = fun n => fwdDiff s f (n+b) by
      funext n; exact fwdDiff_comp_add s f b n, ih]
    rfl

theorem added (hs : List ℕ) (f g : Seq) : applyDiffs hs (f+g) = applyDiffs hs f+applyDiffs hs g := by
  induction hs generalizing f g with
  | nil => rfl
  | cons s hs ih => exact (congrArg (applyDiffs hs) (fwdDiff_add s f g)).trans (ih _ _)

theorem scaled (hs : List ℕ) (f : Seq) (C : ℤ) :
    applyDiffs hs (fun n => C*f n) = fun n => C*applyDiffs hs f n := by
  induction hs generalizing f with
  | nil => rfl
  | cons s hs ih =>
    change applyDiffs hs (fwdDiff s _) = _
    rw [show fwdDiff s (fun n => C*f n) = fun n => C*fwdDiff s f n by funext n; exact (mul_sub ..).symm,ih]
    rfl

theorem unique (hs : List ℕ) (pos : ∀ h ∈ hs, 0 < h) (f g : Seq)
    (recurs : applyDiffs hs f=applyDiffs hs g) (init : ∀ i < hs.sum, f i=g i) : f=g := by
  induction hs generalizing f g with
  | nil => exact recurs
  | cons h hs ih =>
    have hp := pos h (by simp)
    have inc := ih (fun x hx => pos x (by simp [hx])) (fwdDiff h f) (fwdDiff h g) recurs
      (fun i hi => by
        change f (i+h)-f i = g (i+h)-g i
        rw [init (i+h) (by rw [List.sum_cons]; omega),init i (by rw [List.sum_cons]; omega)])
    funext i
    induction i using Nat.strong_induction_on with
    | h i rec =>
      by_cases small : i < h
      · exact init i (by rw [List.sum_cons]; omega)
      · have eq := congrFun inc (i-h)
        change f (i-h+h)-f (i-h)=g (i-h+h)-g (i-h) at eq
        rw [Nat.sub_add_cancel (by omega),rec (i-h) (by omega)] at eq
        omega

def steps : ℕ → List ℕ
  | 0 => []
  | k+1 => (k+1)::steps k

theorem positive_steps (k : ℕ) : ∀ j ∈ steps k, 0 < j := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · exact ih j hj

theorem partition_zero (k : ℕ) : applyDiffs (steps (k+1)) (q (k+1))=0 := by
  induction k with
  | zero => exact count 1 0 (by intro j hj h; interval_cases j <;> decide)
  | succ k ih =>
    have eq : fwdDiff (k+2) (q (k+2)) = fun n => q (k+1) (n+(k+2)) := by
      funext n
      have s := PartitionMassTransfer.recurrence (k+1) (n+(k+2))
      rw [if_pos (by omega),Nat.add_sub_cancel] at s
      have s' : q (k+2) (n+(k+2))=q (k+1) (n+(k+2))+q (k+2) n := by exact_mod_cast s
      change q (k+2) (n+(k+2))-q (k+2) n=_
      rw [s',add_sub_cancel_right]
    change applyDiffs (steps (k+1)) (fwdDiff (k+2) (q (k+2)))=0
    rw [eq,shifted,ih]; rfl

end PartitionWave

namespace PartitionWave
open PartitionPeriod Function

theorem zero_flat (L d : ℕ) : Flat L d (0 : Seq) := by
  induction d with
  | zero => funext n; exact sub_self 0
  | succ d ih =>
    apply next.mpr
    rwa [show fwdDiff L (0 : Seq)=0 by funext n; exact sub_self 0]

theorem increase {L d : ℕ} {f : Seq} (h : Flat L d f) : Flat L (d+1) f := by
  unfold Flat at h ⊢
  rw [iterate_succ_apply',h]
  funext n; exact sub_self 0

theorem from_period (L d : ℕ) (f : Seq) (cycle : ∀ n, f (n+L)=f n) : Flat L d f := by
  induction d with
  | zero => funext n; exact sub_eq_zero.mpr (cycle n)
  | succ d ih => exact increase ih

theorem multiple_drop {L d : ℕ} {f : Seq} (h : Flat L (d+1) f) (t : ℕ) :
    Flat L d (fwdDiff (t*L) f) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul,show fwdDiff 0 f=0 by funext n; exact sub_self _]
    exact zero_flat _ _
  | succ t ih =>
    have eq : fwdDiff ((t+1)*L) f=fwdDiff (t*L) f+(fun n => fwdDiff L f (n+t*L)) := by
      funext n
      simp only [fwdDiff,Pi.add_apply,Nat.succ_mul,Nat.add_assoc]
      abel
    rw [eq]
    exact add ih (shift (next.mp h) _)

theorem annihilate (hs : List ℕ) (L d : ℕ) (f : Seq) (h : Flat L d f)
    (many : d < (hs.filter (fun s => decide (L ∣ s))).length) : applyDiffs hs f=0 := by
  induction hs generalizing d f with
  | nil => simp at many
  | cons s hs ih =>
    change applyDiffs hs (fwdDiff s f)=0
    by_cases div : L ∣ s
    · simp only [List.filter_cons,div,decide_true,if_true,List.length_cons] at many
      obtain ⟨t,rfl⟩ := div
      rw [Nat.mul_comm L t]
      cases d with
      | zero =>
        have per (n : ℕ) : f (n+L)=f n := sub_eq_zero.mp (congrFun h n)
        have rep (n t : ℕ) : f (n+t*L)=f n := by
          induction t with
          | zero => simp
          | succ t ih => rw [Nat.succ_mul,← Nat.add_assoc,per,ih]
        rw [show fwdDiff (t*L) f=0 by funext n; exact sub_eq_zero.mpr (rep n t),zeros]
      | succ d => exact ih d _ (multiple_drop h t) (by omega)
    · simp only [List.filter_cons,div,decide_false,Bool.false_eq_true,if_false] at many
      exact ih d _ (sub (shift h s) h) many

def ev : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a::p, x => a+x*ev p x

theorem ev_split (p : List ℤ) (x : ℤ) : ev p x=p.headD 0 + x*ev p.tail x := by
  cases p <;> simp [ev]

theorem polynomial_wave (L d : ℕ) (p : ℕ → List ℤ) (period : ∀ n, p (n+L)=p n)
    (degree : ∀ n, (p n).length ≤ d+1) : Flat L d (fun n => ev (p n) n) := by
  induction d generalizing p with
  | zero =>
    apply from_period
    intro n
    rw [period]
    have H := degree n
    cases eq : p n with
    | nil => rfl
    | cons a t =>
      rw [eq,List.length_cons] at H
      obtain rfl : t=[] := List.length_eq_zero_iff.mp (by omega)
      simp [ev]
  | succ d ih =>
    let tail := fun n => (p n).tail
    have tailflat := ih tail (fun n => congrArg List.tail (period n))
      (fun n => by dsimp [tail]; rw [List.length_tail]; have := degree n; omega)
    have lin : Flat L 1 (fun n : ℕ => (n : ℤ)) := by
      apply next.mpr
      apply from_period
      intro n; simp [fwdDiff]
    have top := mul L d 1 _ _ tailflat lin
    have hd := from_period L (d+1) (fun n => (p n).headD 0) (fun n => congrArg (fun v : List ℤ => v.headD 0) (period n))
    convert add hd top using 1
    funext n
    change ev (p n) n = (p n).headD 0 + ev (p n).tail n * n
    rw [ev_split (p n),mul_comm (n : ℤ)]

end PartitionWave

namespace PartitionWave
namespace Coeffs

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def scale (a : ℤ) (p : List ℤ) := p.map (a*·)
def minus (p q : List ℤ) := plus p (scale (-1) q)

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => plus (scale a q) (0::times p q)

def translate : List ℤ → ℤ → List ℤ
  | [], _ => []
  | a::p, s =>
    let t := translate p s
    plus [a] (plus (scale s t) (0::t))

theorem eval_plus (p q : List ℤ) (x : ℤ) : ev (plus p q) x=ev p x+ev q x := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,ev]
    | cons b q => simp only [plus,ev,ih]; ring

theorem eval_scale (a : ℤ) (p : List ℤ) (x : ℤ) : ev (scale a p) x=a*ev p x := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih =>
    change a*b+x*ev (scale a p) x=a*(b+x*ev p x)
    rw [ih]; ring

theorem eval_minus (p q : List ℤ) (x : ℤ) : ev (minus p q) x=ev p x-ev q x := by
  rw [minus,eval_plus,eval_scale]; ring

theorem eval_times (p q : List ℤ) (x : ℤ) : ev (times p q) x=ev p x*ev q x := by
  induction p with
  | nil => simp [times,ev]
  | cons a p ih =>
    simp only [times,eval_plus,eval_scale,ev,ih]; ring

theorem eval_translate (p : List ℤ) (s x : ℤ) : ev (translate p s) x=ev p (s+x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [translate,eval_plus,eval_scale,ev,ih]; ring

def nonneg (p : List ℤ) := p.all (fun a => decide (0 ≤ a))

theorem nonneg_eval (p : List ℤ) (x : ℤ) (hx : 0 ≤ x) (h : nonneg p=true) : 0 ≤ ev p x := by
  induction p with
  | nil => exact le_refl _
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
    exact add_nonneg (of_decide_eq_true ha) (mul_nonneg hx (ih hp))

theorem pos_eval (p : List ℤ) (x : ℤ) (hx : 0 ≤ x) (h : nonneg p=true) (hp : 0 < p.headD 0) :
    0 < ev p x := by
  cases p with
  | nil => contradiction
  | cons a p =>
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hx (nonneg_eval p x hx (Bool.and_eq_true_iff.mp h).2))

def covers : List ℤ → List ℤ → Bool
  | [], p => p.isEmpty
  | e::es, p => decide (-e ≤ p.headD 0 ∧ p.headD 0 ≤ e) && covers es p.tail

theorem covered (es p : List ℤ) (h : covers es p=true) (x : ℤ) (hx : 0 ≤ x) :
    -ev es x ≤ ev p x ∧ ev p x ≤ ev es x := by
  induction es generalizing p with
  | nil =>
    cases p with
    | nil => simp [ev]
    | cons => simp [covers] at h
  | cons e es ih =>
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hu⟩ := of_decide_eq_true b
    obtain ⟨l,u⟩ := ih p.tail c
    rw [ev_split p,ev]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left l hx]
    · nlinarith [mul_le_mul_of_nonneg_left u hx]

end Coeffs
end PartitionWave

namespace PartitionWave
open PartitionPeriod Coeffs

structure Wave where
  polys : List (List ℤ)
  envelope : List ℤ

def Wave.coeffs (w : Wave) (n : ℕ) := w.polys.getD (n%w.polys.length) []
def Wave.val (w : Wave) (n : ℕ) := ev (w.coeffs n) n

def Wave.valid (w : Wave) (K : ℕ) : Bool :=
  let m := ((steps K).filter (fun j => decide (w.polys.length ∣ j))).length
  decide (0 < w.polys.length ∧ 0 < m) && w.polys.all (fun p => decide (p.length ≤ m))

theorem Wave.member (w : Wave) (n : ℕ) (nz : 0 < w.polys.length) : w.coeffs n ∈ w.polys := by
  unfold Wave.coeffs
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ nz)]
  exact List.getElem_mem _

theorem Wave.killed (w : Wave) (K : ℕ) (h : w.valid K=true) : applyDiffs (steps K) w.val=0 := by
  let M := ((steps K).filter (fun j => decide (w.polys.length ∣ j))).length
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨nz,hm⟩ := of_decide_eq_true a
  change 0 < M at hm
  apply annihilate _ w.polys.length (M-1)
  · apply polynomial_wave
    · intro n
      simp only [Wave.coeffs,Nat.add_mod_right]
    · intro n
      have le := of_decide_eq_true (List.all_eq_true.mp b _ (w.member n nz))
      change (w.coeffs n).length ≤ M at le
      omega
  · change M-1 < M; omega

def waves : List Wave → Seq
  | [], _ => 0
  | w::ws, n => w.val n + waves ws n

theorem waves_killed (ws : List Wave) (K : ℕ) (h : ws.all (fun w => w.valid K)=true) :
    applyDiffs (steps K) (waves ws)=0 := by
  induction ws with
  | nil => exact zeros _
  | cons w ws ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    change applyDiffs (steps K) (w.val+waves ws)=0
    rw [added,w.killed K a,ih b,add_zero]

def envelopes : List Wave → List ℤ
  | [] => []
  | w::ws => plus w.envelope (envelopes ws)

def Wave.bounded (w : Wave) := decide (0 < w.polys.length) && w.polys.all (covers w.envelope)

theorem waves_bounded (ws : List Wave) (h : ws.all Wave.bounded=true) (n : ℕ) :
    -ev (envelopes ws) n ≤ waves ws n ∧ waves ws n ≤ ev (envelopes ws) n := by
  induction ws with
  | nil => simp [waves,envelopes,ev]
  | cons w ws ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
    have e := covered _ _ (List.all_eq_true.mp d _ (w.member n (of_decide_eq_true c))) (n : ℤ) (by positivity)
    obtain ⟨l,u⟩ := ih b
    simp only [envelopes,eval_plus,waves,Wave.val]
    omega

def samples (K : ℕ) (C : ℤ) (ws : List Wave) : Bool :=
  let count := (steps K).sum
  let ms := PartitionDataLookup.masses K count
  (List.range count).all (fun n => decide (C * ms.getD n 0 = waves ws n))

theorem model (d : ℕ) (C : ℤ) (ws : List Wave) (valid : ws.all (fun w => w.valid (d+1))=true)
    (sample : samples (d+1) C ws=true) : ∀ n, C*q (d+1) n = waves ws n := by
  apply congrFun
  apply unique (steps (d+1)) (positive_steps (d+1))
  · rw [scaled,partition_zero,waves_killed ws (d+1) valid]
    funext n; exact mul_zero _
  · intro n hn
    let N := (steps (d+1)).sum
    have hi : n < (PartitionDataLookup.masses (d+1) N).length := by
      rw [PartitionDataLookup.length]; change n < N at hn; omega
    have h := of_decide_eq_true (List.all_eq_true.mp sample n (List.mem_range.mpr hn))
    change C*(PartitionDataLookup.masses (d+1) N).getD n 0=waves ws n at h
    rwa [List.getD_eq_getElem _ _ hi,PartitionDataLookup.correct] at h

end PartitionWave

namespace PartitionWave
open Coeffs PartitionPeriod PartitionDataLookup PartitionMassTransfer

def principal (p : List ℤ) : Wave := ⟨[p],[]⟩

def signs (p e : List ℤ) (S : ℕ) : Bool :=
  let lo := translate (minus p e) S
  let hi := plus p e
  let gap := minus (times lo lo) (times (translate hi (S-1 : ℤ)) (translate hi (S+1 : ℤ)))
  nonneg lo && nonneg gap && decide (0 < gap.headD 0)

theorem sign_bound (p e : List ℤ) (S n : ℕ) (hS : 1 ≤ S) (hn : S ≤ n) (cert : signs p e S=true) :
    0 ≤ ev (minus p e) n ∧
    ev (plus p e) (n-1 : ℕ)*ev (plus p e) (n+1 : ℕ) < ev (minus p e) n*ev (minus p e) n := by
  let lo := translate (minus p e) S
  let hi := plus p e
  let gap := minus (times lo lo) (times (translate hi (S-1 : ℤ)) (translate hi (S+1 : ℤ)))
  obtain ⟨lh,gh⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨lh,gn⟩ := Bool.and_eq_true_iff.mp lh
  let t : ℤ := (n:ℤ)-S
  have tpos : 0 ≤ t := by dsimp [t]; omega
  have a := nonneg_eval lo t tpos lh
  have b := pos_eval gap t tpos gn (of_decide_eq_true gh)
  have center : (S : ℤ)+t=n := by dsimp [t]; ring
  have left : (S : ℤ)-1+t = ((n-1 : ℕ) : ℤ) := by omega
  have right : (S : ℤ)+1+t = ((n+1 : ℕ) : ℤ) := by omega
  dsimp only [lo] at a
  rw [eval_translate,center] at a
  dsimp only [gap,lo,hi] at b
  simp only [eval_minus (times _ _),eval_times,eval_translate,center,left,right] at b
  exact ⟨a,sub_pos.mp b⟩

theorem above (d S : ℕ) (C : ℕ) (p : List ℤ) (ws : List Wave)
    (hC : 0 < C) (hS : 0 < S)
    (valid : (principal p::ws).all (fun w => w.valid (d+1))=true)
    (values : samples (d+1) C (principal p::ws)=true)
    (bounded : ws.all Wave.bounded=true) (cert : signs p (envelopes ws) S=true)
    (n : ℕ) (hn : S ≤ n) : Q (d+1) (n-1)*Q (d+1) (n+1)<Q (d+1) n^2 := by
  let f := fun i => (C : ℤ)*q (d+1) i
  let e := envelopes ws
  have eq (i) : f i=ev p i + waves ws i := by
    have h := model d (C : ℤ) _ valid values i
    simpa only [waves,principal,Wave.val,Wave.coeffs,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.mod_one,List.getD_cons_zero] using h
  have bounds (i : ℕ) : ev (minus p e) i ≤ f i ∧ f i ≤ ev (plus p e) i := by
    rw [eq,eval_minus,eval_plus]
    have ⟨l,u⟩ := waves_bounded ws bounded i
    dsimp [e]; omega
  have pos (i) : 0 ≤ f i := by dsimp [f,q]; positivity
  have ⟨lo,gap⟩ := sign_bound p e S n hS hn cert
  have A := mul_le_mul (bounds (n-1)).2 (bounds (n+1)).2 (pos _) ((pos _).trans (bounds _).2)
  have B := mul_self_le_mul_self lo (bounds n).1
  have result := (A.trans_lt gap).trans_le B
  change ((C:ℤ)*q (d+1) (n-1))*((C:ℤ)*q (d+1) (n+1)) < ((C:ℤ)*q (d+1) n)*((C:ℤ)*q (d+1) n) at result
  have scale : (0 : ℤ) < (C:ℤ)*C := by positivity
  have raw : (C:ℤ)*C*(q (d+1) (n-1)*q (d+1) (n+1)) < (C:ℤ)*C*q (d+1) n^2 := by
    convert result using 1 <;> ring
  exact_mod_cast (lt_of_mul_lt_mul_left raw scale.le)

def small (K lo hi : ℕ) := ((discs (masses K hi)).drop (lo-1)).all (fun x => decide (0 < x))

theorem from_small (K lo hi n : ℕ) (hlo : 0 < lo) (hn : lo ≤ n) (hn' : n < hi)
    (h : small K lo hi=true) : Q K (n-1)*Q K (n+1)<Q K n^2 := by
  let xs := (discs (masses K hi)).drop (lo-1)
  have idx : n-lo < xs.length := by simp only [xs,List.length_drop,disc_length,length]; omega
  have eq := of_decide_eq_true (List.all_eq_true.mp h (xs[n-lo]) (List.getElem_mem idx))
  simp only [xs,List.getElem_drop,disc_correct] at eq
  rw [show lo-1+(n-lo)=n-1 by omega] at eq
  simpa only [show n-1+2=n+1 by omega,show n-1+1=n by omega] using strict_of_det eq

end PartitionWave

/-! A finite stream of partition rows, with a separately checked recurrence. -/
namespace PartitionFastWave
open PartitionCheckpoint PartitionFiniteRows PartitionMassTransfer PartitionWave PartitionPeriod

def check (K : ℕ) (C : ℤ) (ws : List Wave) : Bool :=
  let count := (steps K).sum
  let row := build (K-1) 1 (List.replicate (count+1) 1)
  (List.zipWith (fun n (v : ℕ) => decide (C*(v:ℤ) = waves ws n)) (List.range count) row).all id

theorem sound (K : ℕ) (hK : 0<K) (C : ℤ) (ws : List Wave) (cert : check K C ws=true) :
    samples K C ws=true := by
  let count := (steps K).sum
  let row := build (K-1) 1 (List.replicate (count+1) 1)
  have base := build_ok 1 (K-1) _ (ones count)
  have eq : agrees K row := by simpa only [show 1+(K-1)=K by omega] using base.1
  have len : row.length=count+1 := by simpa only [List.length_replicate] using base.2
  let bs := List.zipWith (fun n (v : ℕ) => decide (C*(v:ℤ) = waves ws n)) (List.range count) row
  unfold samples
  apply List.all_eq_true.mpr
  intro n mem
  have hn : n<count := List.mem_range.mp mem
  have idx : n < bs.length := by simp only [bs,List.length_zipWith,List.length_range,len]; omega
  have entry := List.all_eq_true.mp cert (bs[n]) (List.getElem_mem idx)
  unfold agrees at eq
  simp only [bs,id_eq,List.getElem_zipWith,List.getElem_range,decide_eq_true_eq,eq] at entry
  have hi : n < (PartitionDataLookup.masses K count).length := by rw [PartitionDataLookup.length]; omega
  change decide (C*(PartitionDataLookup.masses K count).getD n 0=waves ws n)=true
  rw [List.getD_eq_getElem _ _ hi,PartitionDataLookup.correct]
  exact decide_eq_true entry
end PartitionFastWave

namespace PartitionWave
def scaledWave (scale : ℤ) (rows : List (List ℤ)) (bounds : List ℤ) : Wave :=
  ⟨rows.map (List.map (scale*·)),bounds.map (scale*·)⟩
/-- Decode finite, signed integer polynomials. Zero ends a row; odd digits encode
nonnegative coefficients and even nonzero digits encode negative coefficients. -/
def unpackPolys : ℕ → ℕ → ℕ → List (List ℤ)
  | 0,_,_ => []
  | t+1,b,x =>
    let d := x % (2^b)
    let rows := unpackPolys t b (x >>> b)
    if d=0 then []::rows else
      let z : ℤ := if d%2=1 then ((d/2:ℕ):ℤ) else -((d/2:ℕ):ℤ)
      match rows with
      | [] => [[z]]
      | row::rest => (z::row)::rest

end PartitionWave

namespace PartitionWaveLinks
open PartitionWave PartitionWave.Coeffs PartitionMassTransfer PartitionPeriod

def zeroPoly (p : List ℤ) := p.all (fun x => decide (x=0))
theorem zero_ev (p : List ℤ) (x : ℤ) (h : zeroPoly p=true) : ev p x=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
    simp [ev,of_decide_eq_true ha,ih hp]

def polynomial (k : ℕ) (A B : ℤ) (w v : Wave) (r : ℕ) :=
  minus (translate (minus (scale A (w.coeffs (r+k))) (scale B (v.coeffs (r+k)))) k)
        (scale A (w.coeffs r))
def link (k : ℕ) (A B : ℤ) (w v : Wave) :=
  decide (0<w.polys.length ∧ (v.polys=[] ∨ v.polys.length=w.polys.length)) &&
    (List.range w.polys.length).all (fun r => zeroPoly (polynomial k A B w v r))

theorem linked {k : ℕ} {A B : ℤ} {w v : Wave} (h : link k A B w v=true) (n : ℕ) :
    A*(w.val (n+k)-w.val n)=B*v.val (n+k) := by
  obtain ⟨ok,rows⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pos,same⟩ := of_decide_eq_true ok
  let d := w.polys.length
  let r := n%d
  have rlt : r<d := Nat.mod_lt _ pos
  have e := zero_ev _ (n:ℤ) (List.all_eq_true.mp rows r (List.mem_range.mpr rlt))
  have cr : w.coeffs r=w.coeffs n := by simp [Wave.coeffs,r,d]
  have cs (t : Wave) (eq : t.polys.length=d) : t.coeffs (r+k)=t.coeffs (n+k) := by
    unfold Wave.coeffs
    rw [eq]
    simp only [r,Nat.mod_add_mod]
  have cv : v.coeffs (r+k)=v.coeffs (n+k) := by
    rcases same with nil|eq
    · simp [Wave.coeffs,nil]
    · exact cs _ eq
  simp only [polynomial,eval_minus,eval_translate,eval_scale,cr,cs w rfl,cv] at e
  unfold Wave.val
  push_cast
  rw [add_comm (k:ℤ) n] at e
  linarith

def empty : Wave := ⟨[],[]⟩
def chain (k : ℕ) (A B : ℤ) : List Wave → List Wave → Bool
  | [],vs => vs.isEmpty
  | w::ws,[] => link k A B w empty && chain k A B ws []
  | w::ws,v::vs => link k A B w v && chain k A B ws vs

theorem chain_law (k : ℕ) (A B : ℤ) (ws vs : List Wave) (h : chain k A B ws vs=true) (n : ℕ) :
    A*(waves ws (n+k)-waves ws n)=B*waves vs (n+k) := by
  induction ws generalizing vs with
  | nil =>
    have e : vs=[] := List.isEmpty_iff.mp h
    simp [e,waves]
  | cons w ws ih =>
    cases vs with
    | nil =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      have a := linked l n
      have b := ih [] r
      rw [show empty.val (n+k)=0 by rfl] at a
      simp only [waves] at b ⊢
      linear_combination a+b
    | cons v vs =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      have a := linked l n
      have b := ih vs r
      simp only [waves]
      linarith

def initial (k : ℕ) (A B : ℤ) (ws vs : List Wave) :=
  (List.range k).all (fun n => decide (A*waves ws n=B*waves vs n))

theorem advance (k : ℕ) (A B : ℤ) (pos : 0<A) (ws vs : List Wave)
    (previous : ∀ n, A*q k n=waves vs n)
    (base : initial (k+1) A B ws vs=true) (step : chain (k+1) A B ws vs=true) :
    ∀ n, B*q (k+1) n=waves ws n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply (mul_left_cancel₀ (a:=A) pos.ne')
    have old := previous n
    by_cases early : n<k+1
    · have e := of_decide_eq_true (List.all_eq_true.mp base n (List.mem_range.mpr early))
      have recurrenceEq := recurrence k n
      rw [if_neg (by omega),add_zero] at recurrenceEq
      have eq : q (k+1) n=q k n := by exact_mod_cast recurrenceEq
      rw [eq]
      linear_combination B*old-e
    · let m := n-(k+1)
      have small : m<n := by dsimp [m]; omega
      have add : m+(k+1)=n := by dsimp [m]; omega
      have e := chain_law _ _ _ _ _ step m
      rw [add] at e
      have recurrenceEq := recurrence k n
      rw [if_pos (by omega)] at recurrenceEq
      have eq : q (k+1) n=q k n+q (k+1) m := by exact_mod_cast recurrenceEq
      rw [eq]
      linear_combination B*old + A*(ih m small) - e

theorem samples_of_model (k : ℕ) (C : ℤ) (ws : List Wave) (model : ∀ n, C*q k n=waves ws n) :
    samples k C ws=true := by
  apply List.all_eq_true.mpr
  intro n hn
  have b := List.mem_range.mp hn
  have idx : n<(PartitionDataLookup.masses k (steps k).sum).length := by rw [PartitionDataLookup.length]; omega
  apply decide_eq_true
  rw [List.getD_eq_getElem _ _ idx,PartitionDataLookup.correct]
  exact model n
end PartitionWaveLinks

namespace PartitionWaveCap7
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 152409600

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [87797891, 62748420, 15840279, 1893360, 116130, 3528, 42]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 33075 [[511,84,3],[-511,-84,-3]] [511,84,3],
  scaledWave 156800 [[89,6],[-10],[-79,-6]] [89,6],
  scaledWave (C/32) [[1],[],[-1],[]] [1],
  scaledWave (C/25) [[1],[],[1],[-1],[-1]] [1],
  scaledWave (C/36) [[1],[2],[1],[-1],[-2],[-1]] [2],
  scaledWave (C/49) [[6],[-1],[-1],[-1],[-1],[-1],[-1]] [6]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 7)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def values : samples 7 C (principal p::ws)=true :=
  PartitionFastWave.sound 7 (by decide) C _ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 7 n=waves (principal p::ws) n := model 6 (C:ℤ) (principal p::ws) valid values
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 33=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 7 (m-1)*Q 7 (m+1)<Q 7 m^2 := by
  exact PartitionWave.above 6 33 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap7

namespace PartitionWaveCap8
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 1219276800

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [706078278, 492161075, 123824862, 15302301, 1031940, 38682, 756, 6]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 33075 [[4158,879,54,1],[-4158,-879,-54,-1]] [4158,879,54,1],
  scaledWave 1254400 [[72,4],[-33,-2],[-39,-2]] [72,4],
  scaledWave 4762800 [[18,1],[2],[-18,-1],[-2]] [18,1],
  scaledWave (C/25) [[1],[],[],[],[-1]] [1],
  scaledWave (C/36) [[],[1],[1],[],[-1],[-1]] [1],
  scaledWave (C/49) [[3],[2],[1],[],[-1],[-2],[-3]] [3],
  scaledWave (C/16) (unpackPolys 10 2 0x803) [1]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 8)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 8 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 7 PartitionWaveCap7.C C (by decide) _ _ PartitionWaveCap7.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 8 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 8 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 42=true := by decide +kernel
private def small_certificate : small 8 38 42=true := by decide +kernel

/- Sharp threshold for strict log-concavity in mass with a cap of 8 on part size. -/
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 8 (m-1)*Q 8 (m+1)<Q 8 m^2 := by
  by_cases h : 42 ≤ m
  · exact PartitionWave.above 7 42 C p ws (by decide) (by decide) valid values bounded sign_certificate m h
  · exact from_small 8 38 42 m (by decide) hm (by omega) small_certificate

end PartitionWaveCap8

namespace PartitionWaveCap9
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 438939648000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [256697834389, 175052776500, 43691213950, 5486840100, 390533640, 16443000, 405300, 5400, 30]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 1488375 [[31725,5460,270,4],[-31725,-5460,-270,-4]] [31725,5460,270,4],
  scaledWave 25088000 [[1768,180,4],[-749,-84,-2],[-1019,-96,-2]] [1768,180,4],
  scaledWave (C/512) [[25,1],[20,1],[-25,-1],[-20,-1]] [25,1],
  scaledWave (C/125) [[4],[-1],[-1],[-1],[-1]] [4],
  scaledWave (C/72) [[],[1],[1],[],[-1],[-1]] [1],
  scaledWave (C/49) [[1],[],[2],[],[1],[-2],[-2]] [2],
  scaledWave (C/32) (unpackPolys 16 2 0x22223333) [1],
  scaledWave (C/27) (unpackPolys 12 3 0x2002005) [2]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 9)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 9 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 8 PartitionWaveCap8.C C (by decide) _ _ PartitionWaveCap8.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 9 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 9 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 9 (m-1)*Q 9 (m+1)<Q 9 m^2 := by
  exact PartitionWave.above 8 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap9

namespace PartitionWaveCap10
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 26336378880000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [15592795042935, 10437124416334, 2579405763000, 326081358900, 23962519350, 1082680368, 30492000, 521400, 4950, 20]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 297675 [[9406331,1905750,125400,3300,30],[-9406331,-1905750,-125400,-3300,-30]] [9406331,1905750,125400,3300,30],
  scaledWave 501760000 [[4317,344,6],[-770,-28],[-3547,-316,-6]] [4317,344,6],
  scaledWave (C/1024) [[30,1],[25,1],[-30,-1],[-25,-1]] [30,1],
  scaledWave (C/2500) [[220,8],[-39,-2],[-43,-2],[-67,-2],[-71,-2]] [220,8],
  scaledWave (C/216) [[1],[2],[1],[-1],[-2],[-1]] [2],
  scaledWave (C/49) (unpackPolys 13 2 0x883323) [1],
  scaledWave (C/32) (unpackPolys 12 2 0x220330) [1],
  scaledWave (C/27) (unpackPolys 15 2 0x8880333) [1],
  scaledWave (C/100) (unpackPolys 20 4 0x3020302080203020309) [4]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 10)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 10 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 9 PartitionWaveCap9.C C (by decide) _ _ PartitionWaveCap9.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 10 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 10 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 35=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 10 (m-1)*Q 10 (m+1)<Q 10 m^2 := by
  exact PartitionWave.above 9 35 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap10

namespace PartitionWaveCap11
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 6373403688960000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [3824275390700197, 2520567971470164, 616541771733250, 78040178271000, 5845191371910, 276280206048, 8464497888, 167706000, 2072730, 14520, 44]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 36018675 [[18789881,3245220,179850,3960,30],[-18789881,-3245220,-179850,-3960,-30]] [18789881,3245220,179850,3960,30],
  scaledWave (C/52488) [[3802,264,4],[-1637,-124,-2],[-2165,-140,-2]] [3802,264,4],
  scaledWave (C/1024) [[33,1],[3],[-33,-1],[-3]] [33,1],
  scaledWave (C/2500) [[142,4],[59,2],[-6],[-73,-2],[-122,-4]] [142,4],
  scaledWave (C/216) [[2],[1],[-1],[-2],[-1],[1]] [2],
  scaledWave (C/49) (unpackPolys 11 2 0x88c03) [1],
  scaledWave (C/32) (unpackPolys 10 2 0x200c0) [1],
  scaledWave (C/27) (unpackPolys 13 2 0x880c30) [1],
  scaledWave (C/100) (unpackPolys 20 3 0x1061061051c51c5) [3],
  scaledWave (C/121) (unpackPolys 22 5 0x20080200802008020080200815) [10]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 11)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 11 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 10 PartitionWaveCap10.C C (by decide) _ _ PartitionWaveCap10.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 11 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 11 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 28=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 11 (m-1)*Q 11 (m+1)<Q 11 m^2 := by
  exact PartitionWave.above 10 28 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap11

namespace PartitionWaveCap12
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 229442532802560000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [139533709257367893, 90830310776532327, 21997088871293250, 2779310337682450, 210496192553790, 10248712044714, 332130694896, 7240559040, 104903370, 968110, 5148, 12]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 108056025 [[219215139,42556865,2844270,85150,1170,6],[-219215139,-42556865,-2844270,-85150,-1170,-6]] [219215139,42556865,2844270,85150,1170,6],
  scaledWave (C/1889568) [[166842,16446,468,4],[-67343,-7287,-222,-2],[-99499,-9159,-246,-2]] [166842,16446,468,4],
  scaledWave (C/73728) [[3946,234,3],[702,18],[-3946,-234,-3],[-702,-18]] [3946,234,3],
  scaledWave (C/2500) [[93,2],[],[63,2],[-73,-2],[-83,-2]] [93,2],
  scaledWave (C/2592) [[78,2],[53,1],[-25,-1],[-78,-2],[-53,-1],[25,1]] [78,2],
  scaledWave (C/49) [[1],[],[],[],[],[],[-1]] [1],
  scaledWave (C/64) (unpackPolys 10 2 0x200c0) [1],
  scaledWave (C/81) (unpackPolys 15 3 0x20403140610) [2],
  scaledWave (C/100) (unpackPolys 18 3 0x6182018e38602) [3],
  scaledWave (C/121) (unpackPolys 21 4 0xa080604020030507090b) [5],
  scaledWave (C/72) (unpackPolys 18 3 0x602020080605) [2]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 12)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 12 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 11 PartitionWaveCap11.C C (by decide) _ _ PartitionWaveCap11.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 12 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 12 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 33=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 12 (m-1)*Q 12 (m+1)<Q 12 m^2 := by
  exact PartitionWave.above 11 33 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap12

namespace PartitionWaveCap13
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 2714305163054284800000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [1671828885674410247543, 1077883295556069787785, 258643783082673943500, 32564583937814979050, 2481333389695345185, 123220877654945070, 4150981100906640, 96626490760800, 1555352408610, 16993026050, 120240120, 496860, 910]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 639151387875 [[450180003,76961885,4471740,115570,1365,6],[-450180003,-76961885,-4471740,-115570,-1365,-6]] [450180003,76961885,4471740,115570,1365,6],
  scaledWave (C/1889568) [[146849,11967,282,2],[-32801,-1638,-18],[-114048,-10329,-264,-2]] [146849,11967,282,2],
  scaledWave (C/147456) [[6286,294,3],[4375,252,3],[-6286,-294,-3],[-4375,-252,-3]] [6286,294,3],
  scaledWave (C/12500) [[473,10],[-22],[8],[-22],[-437,-10]] [473,10],
  scaledWave (C/2592) [[51,1],[91,2],[40,1],[-51,-1],[-91,-2],[-40,-1]] [91,2],
  scaledWave (C/343) [[6],[-1],[-1],[-1],[-1],[-1],[-1]] [6],
  scaledWave (C/128) (unpackPolys 16 2 0x22323323) [1],
  scaledWave (C/81) (unpackPolys 12 3 0x10028010) [2],
  scaledWave (C/100) (unpackPolys 18 3 0x2100a18628102) [2],
  scaledWave (C/121) (unpackPolys 20 4 0xa0a0020703090307020) [5],
  scaledWave (C/72) (unpackPolys 24 3 0x821040820c31450c3) [2],
  scaledWave (C/169) (unpackPolys 26 5 0x2008020080200802008020080200819) [12]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 13)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 13 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 12 PartitionWaveCap12.C C (by decide) _ _ PartitionWaveCap12.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 13 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 13 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 29=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 13 (m-1)*Q 13 (m+1)<Q 13 m^2 := by
  exact PartitionWave.above 12 29 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap13

namespace PartitionWaveCap14
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 228001633696559923200000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [142059572225651620924230, 90953323365035207871652, 21645415144214546241375, 2713303751337273012100, 207322902008619722325, 10431758168819453466, 361147231760064750, 8808107041219200, 152625047374800, 1868059473280, 15781515750, 87523800, 286650, 420]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 91307341125 [[254877172850,47596168620,3167927469,100327500,1635375,13230,42],[-254877172850,-47596168620,-3167927469,-100327500,-1635375,-13230,-42]] [254877172850,47596168620,3167927469,100327500,1635375,13230,42],
  scaledWave (C/5668704) [[406875,29800,630,4],[-166910,-13325,-300,-2],[-239965,-16475,-330,-2]] [406875,29800,630,4],
  scaledWave (C/294912) [[8344,336,3],[6139,294,3],[-8344,-336,-3],[-6139,-294,-3]] [8344,336,3],
  scaledWave (C/12500) [[420,8],[-81,-2],[-87,-2],[-123,-2],[-129,-2]] [420,8],
  scaledWave (C/7776) [[25],[170,3],[145,3],[-25],[-170,-3],[-145,-3]] [170,3],
  scaledWave (C/9604) [[630,12],[-67,-2],[-43,-2],[-103,-2],[-107,-2],[-167,-2],[-143,-2]] [630,12],
  scaledWave (C/128) (unpackPolys 12 2 0x202303) [1],
  scaledWave (C/81) (unpackPolys 15 2 0x8833203) [1],
  scaledWave (C/100) (unpackPolys 18 2 0x22330cc88) [1],
  scaledWave (C/121) (unpackPolys 19 4 0x802003090050302040) [4],
  scaledWave (C/72) (unpackPolys 24 3 0x1040820c31450c3082) [2],
  scaledWave (C/169) (unpackPolys 25 4 0xc0a080604020030507090b0d) [6],
  scaledWave (C/196) (unpackPolys 28 4 0x302030203020c0203020302030d) [6]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 14)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 14 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 13 PartitionWaveCap13.C C (by decide) _ _ PartitionWaveCap13.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 14 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 14 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 14 (m-1)*Q 14 (m+1)<Q 14 m^2 := by
  exact PartitionWave.above 13 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap14

namespace PartitionWaveCap15
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 3420024505448398848000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [2152130073207118288205020, 1371641533902223466574120, 324095246816910191101451, 40433338895614930356000, 3091499888394925339150, 156903400470915057960, 5538915337990195161, 139758344174592000, 2554868227454400, 33901214146800, 323168423578, 2155608000, 9545900, 25200, 30]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 1369610116875 [[266110187500,44845685640,2656834047,74340000,1065750,7560,21],[-266110187500,-44845685640,-2656834047,-74340000,-1065750,-7560,-21]] [266110187500,44845685640,2656834047,74340000,1065750,7560,21],
  scaledWave (C/1700611200) [[139002074,13080000,397000,4800,20],[-54018037,-5561950,-180500,-2300,-10],[-84984037,-7518050,-216500,-2500,-10]] [139002074,13080000,397000,4800,20],
  scaledWave (C/294912) [[9424,360,3],[1440,24],[-9424,-360,-3],[-1440,-24]] [9424,360,3],
  scaledWave (C/1125000) [[74480,2880,24],[-10313,-576,-6],[-11807,-612,-6],[-24767,-828,-6],[-27593,-864,-6]] [74480,2880,24],
  scaledWave (C/31104) [[50],[385,6],[335,6],[-50],[-385,-6],[-335,-6]] [385,6],
  scaledWave (C/9604) [[381,6],[224,4],[121,2],[-12],[-119,-2],[-256,-4],[-339,-6]] [381,6],
  scaledWave (C/128) (unpackPolys 10 2 0x803) [1],
  scaledWave (C/243) (unpackPolys 18 3 0x41030c31030c3) [2],
  scaledWave (C/200) (unpackPolys 18 2 0x22330cc88) [1],
  scaledWave (C/121) (unpackPolys 18 3 0x4085028142100) [2],
  scaledWave (C/144) (unpackPolys 22 3 0x6080638a38602184) [3],
  scaledWave (C/169) (unpackPolys 26 4 0xe0e020407030b050b03070402) [7],
  scaledWave (C/196) (unpackPolys 28 4 0x608060806080607090709070907) [4],
  scaledWave (C/225) (unpackPolys 30 5 0x300c0400c080100300c04020030100300c11) [8]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 15)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 15 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 14 PartitionWaveCap14.C C (by decide) _ _ PartitionWaveCap14.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 15 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 15 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 30=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 15 (m-1)*Q 15 (m+1)<Q 15 m^2 := by
  exact PartitionWave.above 14 30 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap15

namespace PartitionWaveCap16
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 164161176261523144704000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [104138055342558785829627600, 66218625131101586946277332, 15551838523600358122992324, 1930966179273344373636875, 147531199047465815673000, 7528976059134256290018, 269528318053785714924, 6974080646644089693, 132677055111744000, 1868650868244160, 19432146165432, 147184794666, 788970000, 2834580, 6120, 6]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 4108830350625 [[4077281706800,735914147500,48393987516,1571045973,27917400,276318,1428,3],[-4077281706800,-735914147500,-48393987516,-1571045973,-27917400,-276318,-1428,-3]] [4077281706800,735914147500,48393987516,1571045973,27917400,276318,1428,3],
  scaledWave (C/5101833600) [[385711311,31069470,807900,8380,30],[-98990320,-5524860,-89760,-440],[-286720991,-25544610,-718140,-7940,-30]] [385711311,31069470,807900,8380,30],
  scaledWave (C/4718592) [[216512,12432,204,1],[48844,1632,12],[-216512,-12432,-204,-1],[-48844,-1632,-12]] [216512,12432,204,1],
  scaledWave (C/1125000) [[53800,1716,12],[19103,756,6],[-3264,-48],[-27263,-876,-6],[-42376,-1548,-12]] [53800,1716,12],
  scaledWave (C/31104) [[145,2],[272,4],[127,2],[-145,-2],[-272,-4],[-127,-2]] [272,4],
  scaledWave (C/9604) [[183,2],[6],[272,4],[-6],[89,2],[-262,-4],[-282,-4]] [282,4],
  scaledWave (C/2048) [[68,1],[8],[8],[8],[-68,-1],[-8],[-8],[-8]] [68,1],
  scaledWave (C/243) (unpackPolys 15 3 0x20083010605) [2],
  scaledWave (C/200) (unpackPolys 14 2 0x830308) [1],
  scaledWave (C/121) (unpackPolys 21 2 0x8323332223) [1],
  scaledWave (C/144) (unpackPolys 22 3 0x2018628618082102) [2],
  scaledWave (C/169) (unpackPolys 23 4 0x80600709030b0300020a02) [5],
  scaledWave (C/196) (unpackPolys 26 4 0xc0c0604005070d0d070500406) [6],
  scaledWave (C/225) (unpackPolys 29 4 0x80a0c080a0203002030b090d0b09) [6],
  scaledWave (C/32) (unpackPolys 18 2 0x80003) [1]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 16)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 16 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 15 PartitionWaveCap15.C C (by decide) _ _ PartitionWaveCap15.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 16 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 16 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 16 (m-1)*Q 16 (m+1)<Q 16 m^2 := by
  exact PartitionWave.above 15 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap16

namespace PartitionWaveCap17
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 759081279033283021111296000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [484445722993954572460700870949, 307970836366980144515811537312, 71972205512652767718925673088, 8895478579686711981855243000, 678545275608793411493997850, 34742332950530385009696048, 1256274439679570707052748, 33124819902690232163304, 649533423779421873120, 9570510661961208960, 106207163628881744, 882392845331088, 5401159544508, 23622490080, 69810840, 124848, 102]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 1187451971330625 [[68771718867483,11420291331680,680852075904,19881270024,316255590,2793168,12852,24],[-68771718867483,-11420291331680,-680852075904,-19881270024,-316255590,-2793168,-12852,-24]] [68771718867483,11420291331680,680852075904,19881270024,316255590,2793168,12852,24],
  scaledWave (C/5101833600) [[367138014,27108540,645360,6120,20],[-144821757,-11643230,-295140,-2940,-10],[-222316257,-15465310,-350220,-3180,-10]] [367138014,27108540,645360,6120,20],
  scaledWave (C/9437184) [[372654,17736,243,1],[234144,13605,216,1],[-372654,-17736,-243,-1],[-234144,-13605,-216,-1]] [372654,17736,243,1],
  scaledWave (C/1125000) [[39863,1044,6],[168],[20585,792,6],[-27095,-876,-6],[-33521,-960,-6]] [39863,1044,6],
  scaledWave (C/31104) [[306,4],[195,2],[-111,-2],[-306,-4],[-195,-2],[111,2]] [306,4],
  scaledWave (C/9604) [[183,2],[-123,-2],[133,2],[143,2],[],[-163,-2],[-173,-2]] [183,2],
  scaledWave (C/4096) [[78,1],[77,1],[76,1],[75,1],[-78,-1],[-77,-1],[-76,-1],[-75,-1]] [78,1],
  scaledWave (C/243) (unpackPolys 12 3 0x2002005) [2],
  scaledWave (C/200) (unpackPolys 18 2 0x22308cc83) [1],
  scaledWave (C/121) (unpackPolys 18 3 0x20801400820c3) [2],
  scaledWave (C/144) (unpackPolys 20 2 0x230cc32088) [1],
  scaledWave (C/169) (unpackPolys 22 4 0x40503090305040006060) [4],
  scaledWave (C/196) (unpackPolys 26 4 0xa020030b07070b030020a0606) [5],
  scaledWave (C/225) (unpackPolys 30 5 0x10040080180500c0f0140d0140f00c0501808) [8],
  scaledWave (C/64) (unpackPolys 32 2 0x2222222233333333) [1],
  scaledWave (C/289) (unpackPolys 34 6 0x2002002002002002002002002002002002002002002002021) [16]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 17)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 17 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 16 PartitionWaveCap16.C C (by decide) _ _ PartitionWaveCap16.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 17 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 17 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 29=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 17 (m-1)*Q 17 (m+1)<Q 17 m^2 := by
  exact PartitionWave.above 16 29 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap17

namespace PartitionWaveCap18
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 27326926045198188760006656000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [17508205507668386058836683577469, 11148497796246859962873982411818, 2595357373788242929707434481168, 319417656612002450475829268000, 24313231611521891704697979600, 1247012682838820199540800308, 45414711757711790698466808, 1214615125840260721886712, 24377475013735454981370, 371920469760261822400, 4338253278835654464, 38649076914472544, 260769946561488, 1308829501560, 4732363440, 11643504, 17442, 12]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 237490394266125 [[11822751130047439,2072241191314350,134238306117040,4398128673120,81929606640,904716540,5857320,20520,30],[-11822751130047439,-2072241191314350,-134238306117040,-4398128673120,-81929606640,-904716540,-5857320,-20520,-30]] [11822751130047439,2072241191314350,134238306117040,4398128673120,81929606640,904716540,5857320,20520,30],
  scaledWave (C/183666009600) [[14363875854,1291788660,39716460,544720,3420,8],[-5412437305,-531026790,-17432030,-251840,-1650,-4],[-8951438549,-760761870,-22284430,-292880,-1770,-4]] [14363875854,1291788660,39716460,544720,3420,8],
  scaledWave (C/18874368) [[530820,22110,270,1],[355131,17493,243,1],[-530820,-22110,-270,-1],[-355131,-17493,-243,-1]] [530820,22110,270,1],
  scaledWave (C/1125000) [[40673,1056,6],[-2670,-36],[1026,12],[-3486,-36],[-35543,-996,-6]] [40673,1056,6],
  scaledWave (C/1119744) [[24706,684,4],[19535,426,2],[-5171,-258,-2],[-24706,-684,-4],[-19535,-426,-2],[5171,258,2]] [24706,684,4],
  scaledWave (C/9604) [[189,2],[-6],[],[6],[153,2],[-169,-2],[-173,-2]] [189,2],
  scaledWave (C/4096) [[10],[10],[86,1],[85,1],[-10],[-10],[-86,-1],[-85,-1]] [86,1],
  scaledWave (C/8748) [[342,4],[24],[48],[-159,-2],[24],[-24],[-183,-2],[-48],[-24]] [342,4],
  scaledWave (C/1000) (unpackPolys 20 3 0x184144187144147) [3],
  scaledWave (C/121) (unpackPolys 17 2 0x88332003) [1],
  scaledWave (C/288) (unpackPolys 20 2 0x230cc32088) [1],
  scaledWave (C/169) (unpackPolys 21 3 0x1050c5000102105) [2],
  scaledWave (C/196) (unpackPolys 28 4 0x203030509050303020204080402) [4],
  scaledWave (C/225) (unpackPolys 29 4 0xa060070b090d0707020306060c08) [6],
  scaledWave (C/64) (unpackPolys 28 3 0x1040820030c51430c0082) [2],
  scaledWave (C/289) (unpackPolys 33 5 0x801c060140400c02004000c0501c0902c0d03c11) [8],
  scaledWave (C/108) (unpackPolys 24 3 0x3002004002003005) [2]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 18)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 18 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 17 PartitionWaveCap17.C C (by decide) _ _ PartitionWaveCap17.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 18 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 18 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 18 (m-1)*Q 18 (m+1)<Q 18 m^2 := by
  exact PartitionWave.above 17 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap18

namespace PartitionWaveCap19
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 6214962790459424069688313774080000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [3988835010077574090509231229552200375, 2548401440766957265014869319795799980, 591597866830798184973219205092976842, 72531820999504486701089083371240000, 5507667172358520011529955401777000, 282659445679817056947158080672920, 10345693216302619899115173781356, 279685714897435833857076570000, 5715602859803479192433724750, 89612147854198245362486400, 1086816960174928951480512, 10220396928226790760000, 74264186860575348000, 412673088217597200, 1719975806556840, 5200960212000, 10767673350, 13645800, 7980]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 27006220183972404375 [[25048457888110879,4103867873591500,244604846721850,7312656859200,123672108840,1235703000,7221900,22800,30],[-25048457888110879,-4103867873591500,-244604846721850,-7312656859200,-123672108840,-1235703000,-7221900,-22800,-30]] [25048457888110879,4103867873591500,244604846721850,7312656859200,123672108840,1235703000,7221900,22800,30],
  scaledWave (C/1652994086400) [[123714504793,9759075750,263206350,3169440,17490,36],[-34951392086,-2045901000,-38925900,-296400,-780],[-88763112707,-7713174750,-224280450,-2873040,-16710,-36]] [123714504793,9759075750,263206350,3169440,17490,36],
  scaledWave (C/18874368) [[602300,24390,285,1],[120215,2850,15],[-602300,-24390,-285,-1],[-120215,-2850,-15]] [602300,24390,285,1],
  scaledWave (C/5625000) [[189500,4560,24],[-29711,-948,-6],[-33119,-996,-6],[-60479,-1284,-6],[-66191,-1332,-6]] [189500,4560,24],
  scaledWave (C/1119744) [[18167,410,2],[30634,760,4],[12467,350,2],[-18167,-410,-2],[-30634,-760,-4],[-12467,-350,-2]] [30634,760,4],
  scaledWave (C/67228) [[1373,14],[-76],[50],[-34],[50],[-76],[-1287,-14]] [1373,14],
  scaledWave (C/4096) [[10],[],[10],[95,1],[-10],[],[-10],[-95,-1]] [95,1],
  scaledWave (C/8748) [[195,2],[181,2],[191,2],[-6],[18],[-6],[-189,-2],[-199,-2],[-185,-2]] [199,2],
  scaledWave (C/1000) (unpackPolys 20 4 0x3020302080203020309) [4],
  scaledWave (C/121) (unpackPolys 15 2 0x88c0003) [1],
  scaledWave (C/288) (unpackPolys 22 3 0x2018428418083103) [2],
  scaledWave (C/169) (unpackPolys 25 2 0xc8c323322223) [1],
  scaledWave (C/196) (unpackPolys 24 3 0x80a28a020c0820803) [2],
  scaledWave (C/225) (unpackPolys 30 4 0x2020b0509050b0202040208080204) [5],
  scaledWave (C/64) (unpackPolys 30 3 0x2080618628618602082102) [2],
  scaledWave (C/289) (unpackPolys 32 5 0x60180200a01400680e088120880e06800502808) [12],
  scaledWave (C/108) (unpackPolys 36 3 0x820841040820830c31451430c3) [2],
  scaledWave (C/361) (unpackPolys 38 6 0x2002002002002002002002002002002002002002002002002002025) [18]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 19)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 19 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 18 PartitionWaveCap18.C C (by decide) _ _ PartitionWaveCap18.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 19 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 19 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 30=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 19 (m-1)*Q 19 (m+1)<Q 19 m^2 := by
  exact PartitionWave.above 18 30 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap19

namespace PartitionWaveCap20
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 124299255809188481393766275481600000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [79745752176549196028769335333756098875, 51195384307809808339689847380583322975, 11863015465978991293863794569646068410, 1449579459808719599763324186544165614, 109797645999792894075308829839400000, 5634047037503558422278867963355800, 206915941685781599679416140792380, 5639400967713821788486035205908, 116883240933882531482817738750, 1872538024352786918957670750, 23423435547958349597453760, 229888342119514377254592, 1770032813456464830000, 10633993518786960000, 49264515137968200, 172408732770456, 440469366750, 774638550, 837900, 420]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 9002073394657468125 [[1434468412214789385,245236563075007637,15638680949802750,512876924033850,9809315409600,115600775304,850468500,3803100,9450,10],[-1434468412214789385,-245236563075007637,-15638680949802750,-512876924033850,-9809315409600,-115600775304,-850468500,-3803100,-9450,-10]] [1434468412214789385,245236563075007637,15638680949802750,512876924033850,9809315409600,115600775304,850468500,3803100,9450,10],
  scaledWave (C/1652994086400) [[120212557500,8812989500,220676400,2464560,12600,24],[-45895492293,-3659220250,-97518750,-1144080,-6090,-12],[-74317065207,-5153769250,-123157650,-1320480,-6510,-12]] [120212557500,8812989500,220676400,2464560,12600,24],
  scaledWave (C/22649241600) [[946559968,51912000,908700,6300,15],[248629500,8982900,94500,300],[-946559968,-51912000,-908700,-6300,-15],[-248629500,-8982900,-94500,-300]] [946559968,51912000,908700,6300,15],
  scaledWave (C/112500000) [[6331500,236700,2520,8],[-711643,-39591,-534,-2],[-827079,-43479,-558,-2],[-2217711,-73719,-702,-2],[-2575067,-79911,-726,-2]] [6331500,236700,2520,8],
  scaledWave (C/3359232) [[14700,140],[64001,1330,6],[49301,1190,6],[-14700,-140],[-64001,-1330,-6],[-49301,-1190,-6]] [64001,1330,6],
  scaledWave (C/67228) [[1260,12],[-153,-2],[-117,-2],[-207,-2],[-213,-2],[-303,-2],[-267,-2]] [1260,12],
  scaledWave (C/8192) [[10],[],[10],[105,1],[-10],[],[-10],[-105,-1]] [105,1],
  scaledWave (C/8748) [[30],[6],[221,2],[],[199,2],[-6],[-30],[-205,-2],[-215,-2]] [221,2],
  scaledWave (C/20000) [[420,4],[137,1],[-29,-1],[181,1],[-73,-1],[-420,-4],[-137,-1],[29,1],[-181,-1],[73,1]] [420,4],
  scaledWave (C/121) (unpackPolys 13 2 0x800003) [1],
  scaledWave (C/864) (unpackPolys 22 3 0x60c0438838403185) [3],
  scaledWave (C/169) (unpackPolys 21 3 0x1000c30c2082005) [2],
  scaledWave (C/196) (unpackPolys 26 2 0x2333320c8888c) [1],
  scaledWave (C/225) (unpackPolys 27 3 0x31c3143144084086080) [3],
  scaledWave (C/64) (unpackPolys 26 2 0x333330088888) [1],
  scaledWave (C/289) (unpackPolys 33 5 0x900c001c130241103c0901409020040200e04008) [9],
  scaledWave (C/108) (unpackPolys 34 3 0x6184102018a28e38a28602104) [3],
  scaledWave (C/361) (unpackPolys 37 5 0x9020070180501003008010003014070240b0340f04413) [9],
  scaledWave (C/200) (unpackPolys 30 4 0x3002003002008002003002003009) [4]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 20)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 20 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 19 PartitionWaveCap19.C C (by decide) _ _ PartitionWaveCap19.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 20 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 20 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 20 (m-1)*Q 20 (m+1)<Q 20 m^2 := by
  exact PartitionWave.above 19 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap20

namespace PartitionWaveCap21
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 1722787685515352352117600578174976000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [1102587484928873689243210437478140347457007, 712205687728801038741587654204509871280750, 164882406734055574022285056995203557994700, 20090083590432248117997253524047873080020, 1517939459770396219801909526699850993750, 77836505008020873002530126345078218000, 2864940476458859636974737291699670200, 78561443827000025131622912663558040, 1646404171705392274675649789631090, 26834586340157649178943415097500, 344108875194264551305074940800, 3494966307424284395742399360, 28180409030895897443347680, 180023301678929357880000, 904884191163262530000, 3532637191151209680, 10483288200547470, 22834639327500, 34403615400, 32016600, 13860]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 31192184312488127053125 [[6087288211821600861,985871291784807274,58559135682593700,1773135760938300,31145499284130,335910121008,2256103080,9193800,20790,20],[-6087288211821600861,-985871291784807274,-58559135682593700,-1773135760938300,-31145499284130,-335910121008,-2256103080,-9193800,-20790,-20]] [6087288211821600861,985871291784807274,58559135682593700,1773135760938300,31145499284130,335910121008,2256103080,9193800,20790,20],
  scaledWave (C/728970392102400) [[55664365379425,4806626593230,146893440288,2127066480,15809850,58212,84],[-20442980044619,-1920354521400,-62569444119,-953700720,-7395570,-28224,-42],[-35221385334806,-2886272071830,-84323996169,-1173365760,-8414280,-29988,-42]] [55664365379425,4806626593230,146893440288,2127066480,15809850,58212,84],
  scaledWave (C/45298483200) [[1713068368,80380080,1211100,7260,15],[992123143,56529000,982410,6600,15],[-1713068368,-80380080,-1211100,-7260,-15],[-992123143,-56529000,-982410,-6600,-15]] [1713068368,80380080,1211100,7260,15],
  scaledWave (C/562500000) [[24492132,780750,7200,20],[7528147,306855,3270,10],[-1701743,-34650,-150],[-12128798,-396945,-3660,-10],[-18189738,-656010,-6660,-20]] [24492132,780750,7200,20],
  scaledWave (C/3359232) [[8085,70],[38983,728,3],[30898,658,3],[-8085,-70],[-38983,-728,-3],[-30898,-658,-3]] [38983,728,3],
  scaledWave (C/8470728) [[410088,8316,36],[-32351,-1044,-6],[-4055,-828,-6],[-62609,-1368,-6],[-66767,-1404,-6],[-132953,-1944,-6],[-111353,-1728,-6]] [410088,8316,36],
  scaledWave (C/16384) (unpackPolys 24 8 0x2fe0002d00003d30002fc0003ff0003d10002d20003fd) [127,1],
  scaledWave (C/26244) [[30],[-193,-2],[269,2],[30],[446,4],[209,2],[-60],[-253,-2],[-478,-4]] [478,4],
  scaledWave (C/20000) [[228,2],[323,3],[231,2],[370,3],[234,2],[-228,-2],[-323,-3],[-231,-2],[-370,-3],[-234,-2]] [370,3],
  scaledWave (C/1331) (unpackPolys 22 5 0x20080200802008020080200815) [10],
  scaledWave (C/864) (unpackPolys 24 3 0x820c41420c3085103) [2],
  scaledWave (C/169) (unpackPolys 20 3 0x82005002083003) [2],
  scaledWave (C/392) (unpackPolys 26 2 0x2333320c8888c) [1],
  scaledWave (C/225) (unpackPolys 26 3 0x30280c0610410410418) [2],
  scaledWave (C/128) (unpackPolys 32 2 0x3333333222222223) [1],
  scaledWave (C/289) (unpackPolys 32 5 0xc00580e0a80e05800300806038060180e01802) [10],
  scaledWave (C/108) (unpackPolys 34 3 0x4080628a38e28a18084106184) [3],
  scaledWave (C/361) (unpackPolys 38 5 0x1e0780c038030080d01c1302c1502c1301c0d008030380c) [15],
  scaledWave (C/200) (unpackPolys 40 3 0x1041861041861041451c71451c7145) [3],
  scaledWave (C/441) (unpackPolys 42 5 0x300c0400c030100c00c0400c03010030300400c030100300c19) [12]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 21)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 21 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 20 PartitionWaveCap20.C C (by decide) _ _ PartitionWaveCap20.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 21 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 21 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 21 (m-1)*Q 21 (m+1)<Q 21 m^2 := by
  exact PartitionWave.above 20 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap21

namespace PartitionWaveCap22
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 75802658162675503493174425439698944000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [48303380066108365589793119334166833225051571, 31427794982805455985982122571934286320011074, 7275367502855658576036390393054846569603550, 884385158180527429875431149201718841135440, 66662719774140589909123563171849183468750, 3414770186780144948791826471728708237500, 125853236272740958203177099951240126000, 3466877475737472340308570189709649280, 73290001698962334528438358743929370, 1211180369513871448407776263008300, 15846839034410280536307866097900, 165487870654771510052485125120, 1385098706620716611231547840, 9295220265349450105175040, 49839269018794485912000, 211790261848615359360, 703404765067899510, 1785582449384580, 3343132461900, 4348159200, 3506580, 1320]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 2835653119317102459375 [[2814527996126611891075,471206876807721265442,29593626775197322750,967151944373939280,18765984099322350,230291938394364,1834680994608,9463090560,30473850,55660,44],[-2814527996126611891075,-471206876807721265442,-29593626775197322750,-967151944373939280,-18765984099322350,-230291938394364,-1834680994608,-9463090560,-30473850,-55660,-44]] [2814527996126611891075,471206876807721265442,29593626775197322750,967151944373939280,18765984099322350,230291938394364,1834680994608,9463090560,30473850,55660,44],
  scaledWave (C/728970392102400) [[54591745347656,4210808876610,114878989869,1485663760,9869580,32508,42],[-16557710582875,-990625315890,-20396872650,-188165600,-796950,-1260],[-38034034764781,-3220183560720,-94482117219,-1297498160,-9072630,-31248,-42]] [54591745347656,4210808876610,114878989869,1485663760,9869580,32508,42],
  scaledWave (C/90596966400) [[2577923128,106864560,1450680,7920,15],[1596372943,77982300,1200210,7260,15],[-2577923128,-106864560,-1450680,-7920,-15],[-1596372943,-77982300,-1200210,-7260,-15]] [2577923128,106864560,1450680,7920,15],
  scaledWave (C/562500000) [[19538084,531621,4200,10],[163944,1296],[8066999,326691,3390,10],[-11993366,-395649,-3660,-10],[-15775661,-463959,-3930,-10]] [19538084,531621,4200,10],
  scaledWave (C/3359232) [[15880,266,1],[28471,506,2],[12591,240,1],[-15880,-266,-1],[-28471,-506,-2],[-12591,-240,-1]] [28471,506,2],
  scaledWave (C/8470728) [[270879,4728,18],[143224,2892,12],[81353,1536,6],[-12144,-96],[-76799,-1500,-6],[-179656,-3180,-12],[-226857,-4380,-18]] [270879,4728,18],
  scaledWave (C/16384) [[126,1],[],[],[127,1],[-126,-1],[],[],[-127,-1]] [127,1],
  scaledWave (C/26244) [[60],[-223,-2],[30],[-30],[506,4],[30],[-30],[-283,-2],[-60]] [506,4],
  scaledWave (C/20000) [[-100,-1],[24],[153,1],[394,3],[365,3],[100,1],[-24],[-153,-1],[-394,-3],[-365,-3]] [394,3],
  scaledWave (C/58564) [[2530,20],[-59,-2],[-63,-2],[-155,-2],[-27,-2],[-339,-2],[-167,-2],[-479,-2],[-351,-2],[-443,-2],[-447,-2]] [2530,20],
  scaledWave (C/864) (unpackPolys 24 3 0x1030820c41420c3085) [2],
  scaledWave (C/169) (unpackPolys 19 2 0x883320003) [1],
  scaledWave (C/392) (unpackPolys 22 2 0x20c308c2083) [1],
  scaledWave (C/225) (unpackPolys 23 2 0xc3023020883) [1],
  scaledWave (C/128) (unpackPolys 24 2 0x303302202203) [1],
  scaledWave (C/289) (unpackPolys 31 4 0x30507070b0050400a0606040208009) [5],
  scaledWave (C/108) (unpackPolys 32 3 0x18a28a28a18010820820810) [2],
  scaledWave (C/361) (unpackPolys 37 5 0x90180034130341b0440f03c0b010050280e038100680c) [13],
  scaledWave (C/200) (unpackPolys 40 4 0xc0c08080202030309090d0d0909030302020808) [6],
  scaledWave (C/441) (unpackPolys 39 5 0x18070200601c08018000803000401800d0440f0341103c0d) [8],
  scaledWave (C/484) (unpackPolys 44 5 0xc0200c0200c0200c0200c020500200c0200c0200c0200c0200c15) [10]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 22)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 22 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 21 PartitionWaveCap21.C C (by decide) _ _ PartitionWaveCap21.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 22 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 22 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 22 (m-1)*Q 22 (m+1)<Q 22 m^2 := by
  exact PartitionWave.above 21 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap22

namespace PartitionWaveCap23
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 120298818504166024043667813172802224128000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [76193257220726531521808122581665557409358358361, 49977172492165322355099027137044821223477004028, 11577595415642410619877429243630131020215755283, 1404752810033768651884343762632373918608943280, 105653368483316871013099077546077824351968750, 5405276215059043248248209087415858093835000, 199343474502490546681868418552440822873250, 5509757584654503971355215565478083732960, 117275863797214878631242790966189890870, 1959817228215902139775653147777510600, 26065953184565850498128277437020290, 278478046584575928116744196810240, 2403126704834961421388068127040, 16787587345629042664980276480, 94829483805420385319284800, 431112759058714481305920, 1563152329365007430610, 4454253769510674360, 9748520091749670, 15804436586400, 17867937780, 12569040, 4140]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 4500181500356241603028125 [[2982888824668473726227,478604434056736756692,28290248461233460625,862114058362964880,15511443829377210,175864877723304,1291119132534,6125312160,18117330,30360,22],[-2982888824668473726227,-478604434056736756692,-28290248461233460625,-862114058362964880,-15511443829377210,-175864877723304,-1291119132534,-6125312160,-18117330,-30360,-22]] [2982888824668473726227,478604434056736756692,28290248461233460625,862114058362964880,15511443829377210,175864877723304,1291119132534,6125312160,18117330,30360,22],
  scaledWave (C/2186911176307200) [[161513641962118,11697244173720,299337288558,3628064160,22569540,69552,84],[-59975989776275,-4717819430100,-128417726199,-1634725680,-10589250,-33768,-42],[-101537652185843,-6979424743620,-170919562359,-1993338480,-11980290,-35784,-42]] [161513641962118,11697244173720,299337288558,3628064160,22569540,69552,84],
  scaledWave (C/90596966400) [[2912766328,119298240,1574880,8280,15],[690899760,18718200,149040,360],[-2912766328,-119298240,-1574880,-8280,-15],[-690899760,-18718200,-149040,-360]] [2912766328,119298240,1574880,8280,15],
  scaledWave (C/562500000) [[19917362,539901,4236,10],[-1472033,-28194,-114],[588762,9936,36],[-2374553,-34734,-114],[-16659538,-486909,-4044,-10]] [19917362,539901,4236,10],
  scaledWave (C/3359232) [[33002,552,2],[24229,332,1],[-8773,-220,-1],[-33002,-552,-2],[-24229,-332,-1],[8773,220,1]] [33002,552,2],
  scaledWave (C/8470728) [[154271,2052,6],[7296,48],[191602,3312,12],[-5952,-48],[44975,1260,6],[-184504,-3228,-12],[-207688,-3396,-12]] [207688,3396,12],
  scaledWave (C/16384) [[138,1],[12],[12],[12],[-138,-1],[-12],[-12],[-12]] [138,1],
  scaledWave (C/26244) [[289,2],[4],[4],[-263,-2],[275,2],[273,2],[-26],[-279,-2],[-277,-2]] [289,2],
  scaledWave (C/20000) [[-106,-1],[-241,-2],[6],[311,2],[170,1],[106,1],[241,2],[-6],[-311,-2],[-170,-1]] [311,2],
  scaledWave (C/58564) [[1347,10],[1058,8],[811,6],[518,4],[399,2],[14],[-153,-2],[-586,-4],[-845,-6],[-1150,-8],[-1413,-10]] [1413,10],
  scaledWave (C/864) (unpackPolys 18 3 0x602020080605) [2],
  scaledWave (C/169) (unpackPolys 17 2 0x88c00003) [1],
  scaledWave (C/392) (unpackPolys 20 3 0x20280800c0803) [2],
  scaledWave (C/225) (unpackPolys 25 3 0x80403140410410143) [2],
  scaledWave (C/128) (unpackPolys 20 2 0xc0200803) [1],
  scaledWave (C/289) (unpackPolys 31 4 0x300305090400404020204040040905) [4],
  scaledWave (C/108) (unpackPolys 32 3 0xc31430c3002082102082003) [2],
  scaledWave (C/361) (unpackPolys 34 5 0x3002e0682a0682e000c0020200601c07018080080) [11],
  scaledWave (C/200) (unpackPolys 38 4 0xa020030b090b0d0b090b030020a080a0c0a08) [6],
  scaledWave (C/441) (unpackPolys 42 6 0x2002001401200400600b00b01700b01900901900b01700b00b006004012014) [16],
  scaledWave (C/484) (unpackPolys 44 4 0xa0c0a0c0a0c0a0c0a0c0a0b0d0b0d0b0d0b0d0b0d0b) [6],
  scaledWave (C/529) (unpackPolys 46 6 0x200200200200200200200200200200200200200200200200200200200200200202d) [22]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 23)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 23 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 22 PartitionWaveCap22.C C (by decide) _ _ PartitionWaveCap22.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 23 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 23 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 30=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 23 (m-1)*Q 23 (m+1)<Q 23 m^2 := by
  exact PartitionWave.above 22 30 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap23

namespace PartitionWaveCap24
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 2887171644099984577048027516147253379072000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [1814856924918575552535605852102684986728811353750, 1200832649280513921770709097009185750834747454025, 278568523437624124843906526181592604169857220450, 33753412167450753570865275755839871510551071601, 2533571897126754622744447975145921299472812500, 129441651702480396166954857425524538019813750, 4774473910752911092290286468443797393179500, 132283028614684744181913738178230498707790, 2830794881855601499059205170833742562500, 47734393961327037494840032238814003750, 643477818222120330136582770743059500, 7005171486407528805496918491359430, 61997684627987920940370606000000, 447674858370478095136783080000, 2639232785645074620801360000, 12674036031032383830356160, 49294898902452541387500, 153767668838964815250, 378808211345602500, 719868836875650, 1017306675000, 1006054500, 621000, 180]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 1500060500118747201009375 [[205584821008156618593750,33828810118641490115625,2094493069981162793250,68049069588665083985,1329850733798812500,16745126185581750,140565889579500,794697275790,2988562500,7163750,9900,6],[-205584821008156618593750,-33828810118641490115625,-2094493069981162793250,-68049069588665083985,-1329850733798812500,-16745126185581750,-140565889579500,-794697275790,-2988562500,-7163750,-9900,-6]] [205584821008156618593750,33828810118641490115625,2094493069981162793250,68049069588665083985,1329850733798812500,16745126185581750,140565889579500,794697275790,2988562500,7163750,9900,6],
  scaledWave (C/52485868231372800) [[3963952711126500,330367732897510,9961187814900,147644572922,1194543000,5372724,12600,12],[-1424530972150518,-128801007121955,-4134389309694,-64453430461,-543856740,-2535162,-6132,-6],[-2539421738975982,-201566725775555,-5826798505206,-83191142461,-650686260,-2837562,-6468,-6]] [3963952711126500,330367732897510,9961187814900,147644572922,1194543000,5372724,12600,12],
  scaledWave (C/2174327193600) [[85705170000,4495367800,79740000,627200,2250,3],[25109134458,929826000,11199420,54000,90],[-85705170000,-4495367800,-79740000,-627200,-2250,-3],[-25109134458,-929826000,-11199420,-54000,-90]] [85705170000,4495367800,79740000,627200,2250,3],
  scaledWave (C/562500000) [[19080000,487200,3600,8],[-2496170,-86685,-780,-2],[-2839185,-93915,-810,-2],[-6435315,-147915,-990,-2],[-7309330,-158685,-1020,-2]] [19080000,487200,3600,8],
  scaledWave (C/241864704) [[4418100,119454,900,2],[3867118,84927,534,1],[-550982,-34527,-366,-1],[-4418100,-119454,-900,-2],[-3867118,-84927,-534,-1],[550982,34527,366,1]] [4418100,119454,900,2],
  scaledWave (C/8470728) [[154271,2052,6],[-78671,-1548,-6],[92489,1632,6],[102527,1716,6],[],[-127727,-1884,-6],[-142889,-1968,-6]] [154271,2052,6],
  scaledWave (C/2359296) [[56944,900,3],[9864,72],[10800,72],[11736,72],[-56944,-900,-3],[-9864,-72],[-10800,-72],[-11736,-72]] [56944,900,3],
  scaledWave (C/78732) [[363,2],[283,2],[281,2],[-600,-4],[319,2],[317,2],[237,2],[-602,-4],[-598,-4]] [602,4],
  scaledWave (C/20000) (unpackPolys 26 9 0x2aa000054a0000e1e0001c14000001d540003a5800050e0000a0800) [170,1],
  scaledWave (C/58564) [[134],[-249,-2],[945,6],[317,2],[1200,8],[283,2],[855,6],[-351,-2],[-134],[-1453,-10],[-1547,-10]] [1547,10],
  scaledWave (C/20736) [[300,2],[30],[202,1],[60],[-98,-1],[30],[-300,-2],[-30],[-202,-1],[-60],[98,1],[-30]] [300,2],
  scaledWave (C/169) (unpackPolys 15 2 0x8000003) [1],
  scaledWave (C/392) (unpackPolys 26 2 0x220cc88cc2233) [1],
  scaledWave (C/225) (unpackPolys 25 2 0x880ccc8880cc) [1],
  scaledWave (C/256) (unpackPolys 20 2 0xc0200803) [1],
  scaledWave (C/289) (unpackPolys 27 3 0x10140a20100620800145) [2],
  scaledWave (C/324) (unpackPolys 34 3 0x51470c3010430820c104030c7) [3],
  scaledWave (C/361) (unpackPolys 37 5 0x280e08816058060380c0101405020030080500c001c0b) [8],
  scaledWave (C/200) (unpackPolys 38 4 0x30709090d090907030020608080c080806020) [6],
  scaledWave (C/441) (unpackPolys 41 5 0xb014002c170541d06c1b04c110140902004040120681a07014) [14],
  scaledWave (C/484) (unpackPolys 42 5 0x1e078140480a0180038160982a0f83e0a8260580e00180a04814) [15],
  scaledWave (C/529) (unpackPolys 45 5 0xb02809020070180501003008010003014070240b0340f0441305417) [11],
  scaledWave (C/144) (unpackPolys 30 3 0x18002000800080018005) [2]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 24)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 24 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 23 PartitionWaveCap23.C C (by decide) _ _ PartitionWaveCap23.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 24 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 24 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 24 (m-1)*Q 24 (m+1)<Q 24 m^2 := by
  exact PartitionWave.above 23 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap24

namespace PartitionWaveCap25
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 26273261961309859651137050396940005749555200000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [16370945298694217078870875688464714019322991619642936, 10930688257345322087738524286155569341977664628141250, 2540731019409875717576858167654294120429294321361925, 307572421528658068378962914518701691552068150824150, 23046033920588689785367717555222981151273950250066, 1175780123823129869780785194356891585659691437500, 43360000915160270455947985374023773742244223750, 1203365569469328356120544252140371756065778500, 25859374249965486453386806600060932463079445, 439250269810089486486257741232367543687500, 5987265069258208905685391620452300342750, 66206149880429404179306841775941534500, 598407176052837620306058611966808960, 4441769318096963546158246782000000, 27131264242658671382981956080000, 136304309578796433527316864000, 561364829713744753096540140, 1883033580048158200162500, 5090820768535290038250, 10917166663850947500, 18130515929105580, 22469872425000, 19549666500, 10647000, 2730]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 3412637637770149882296328125 [[869010972203767680625000,138452243114473932393750,8140777646289316260375,248723345777211417970,4544305613870343750,53292002995588500,415529661797250,2177825801580,7581234375,16802500,21450,12],[-869010972203767680625000,-138452243114473932393750,-8140777646289316260375,-248723345777211417970,-4544305613870343750,-53292002995588500,-415529661797250,-2177825801580,-7581234375,-16802500,-21450,-12]] [869010972203767680625000,138452243114473932393750,8140777646289316260375,248723345777211417970,4544305613870343750,53292002995588500,415529661797250,2177825801580,7581234375,16802500,21450,12],
  scaledWave (C/52485868231372800) [[3958839392624506,298962952338155,8157221393748,109414934461,801492580,3265962,6944,6],[-1268262797528012,-76657197669325,-1648540356771,-16863460250,-88790660,-232050,-238],[-2690576595096494,-222305754668830,-6508681036977,-92551474211,-712701920,-3033912,-6706,-6]] [3958839392624506,298962952338155,8157221393748,109414934461,801492580,3265962,6944,6],
  scaledWave (C/4348654387200) [[160672836792,7372541800,114980580,798200,2535,3],[86929485708,4827211675,86551920,671450,2340,3],[-160672836792,-7372541800,-114980580,-798200,-2535,-3],[-86929485708,-4827211675,-86551920,-671450,-2340,-3]] [160672836792,7372541800,114980580,798200,2535,3],
  scaledWave (C/168750000000) [[8589974704,306540000,3478200,15600,24],[-797461051,-43931790,-640860,-3420,-6],[-929093551,-49169970,-688740,-3540,-6],[-3115297051,-100648530,-1039740,-4260,-6],[-3748123051,-112789710,-1108860,-4380,-6]] [8589974704,306540000,3478200,15600,24],
  scaledWave (C/241864704) [[3486082,79527,516,1],[5671900,140529,975,2],[2185818,61002,459,1],[-3486082,-79527,-516,-1],[-5671900,-140529,-975,-2],[-2185818,-61002,-459,-1]] [5671900,140529,975,2],
  scaledWave (C/59295096) [[1124897,14700,42],[-55800,-336],[17784],[53400,336],[783647,12600,42],[-941489,-13524,-42],[-982439,-13776,-42]] [1124897,14700,42],
  scaledWave (C/4718592) [[69544,984,3],[66547,978,3],[65572,972,3],[66619,966,3],[-69544,-984,-3],[-66547,-978,-3],[-65572,-972,-3],[-66619,-966,-3]] [69544,984,3],
  scaledWave (C/78732) [[666,4],[-36],[353,2],[-369,-2],[72],[281,2],[-297,-2],[-36],[-634,-4]] [666,4],
  scaledWave (C/80000) [[],[-285,-2],[-295,-2],[355,2],[365,2],[],[285,2],[295,2],[-355,-2],[-365,-2]] [365,2],
  scaledWave (C/58564) [[98],[-632,-4],[-235,-2],[415,2],[668,4],[98],[1220,8],[217,2],[-36],[-433,-2],[-1380,-8]] [1380,8],
  scaledWave (C/20736) [[138,1],[143,1],[320,2],[330,2],[182,1],[187,1],[-138,-1],[-143,-1],[-320,-2],[-330,-2],[-182,-1],[-187,-1]] [330,2],
  scaledWave (C/2197) (unpackPolys 26 5 0x2008020080200802008020080200819) [12],
  scaledWave (C/392) (unpackPolys 22 2 0x223008cc803) [1],
  scaledWave (C/675) (unpackPolys 30 3 0x41030c50c31040830c30c2) [2],
  scaledWave (C/256) (unpackPolys 24 2 0x3232002323) [1],
  scaledWave (C/289) (unpackPolys 33 2 0x3323222332223233) [1],
  scaledWave (C/324) (unpackPolys 30 3 0x5018602080820082018605) [2],
  scaledWave (C/361) (unpackPolys 38 4 0x9050903030605020808080802050603030905) [4],
  scaledWave (C/400) (unpackPolys 40 4 0xb0f0f0b0d070302060c0a0e0e0a0c060203070d) [7],
  scaledWave (C/441) (unpackPolys 42 6 0xf00901701302501301700900f00200601200c01401601601400c012006002) [18],
  scaledWave (C/484) (unpackPolys 42 6 0x1000e0003c04405408406c06c08405404403c000e01001402001a01a020014) [16],
  scaledWave (C/529) (unpackPolys 46 6 0x2c02c01601800400800b00501500d01b01101d01101b00d01500500b008004018016) [22],
  scaledWave (C/144) (unpackPolys 48 3 0x820821041040820820c30c31451450c30c3) [2],
  scaledWave (C/125) (unpackPolys 30 4 0x2000002000002000002000009) [4]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 25)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 25 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 24 PartitionWaveCap24.C C (by decide) _ _ PartitionWaveCap24.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 25 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 25 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 25 (m-1)*Q 25 (m+1)<Q 25 m^2 := by
  exact PartitionWave.above 24 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap25

namespace PartitionWaveCap26
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 6831048109940563509295633103204401494884352000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [4215553849221630139426113804816100202541042078804293730, 2840432126659532793426154770974897699460654683151545728, 661874295877574489414637037496033282666258086084230000, 80085449645726586659355093055318084175567800996243170, 5991600593384130488725538882115818435517347398367955, 305259389269590966158976986521993302583524873832500, 11252094761228740157870825025872886590631462075000, 312624695349621050386502857948947419349352721500, 6739841483170216803942186447835553307804009975, 115162594826228689679078310512387717771310210, 1584185378385350701429382553759650881350000, 17747598484713901269878276226993407076300, 163269659349148621764000383153542907550, 1240269619623476004987475920008743680, 7804299925248158115557242560000000, 40712060889117110819694980102400, 175803536339790640359745867200, 625849101444723761407322520, 1823652874232085897000000, 4301736424918332500100, 8080650938082873150, 11796737543430840, 12892984650000, 9920874600, 4791150, 1092]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 37501512502968680025234375 [[19740155076587422920384204658,3203078844790657651618800000,195756091419571160837814000,6315263431689750460772850,123741537296986380406635,1583851427315461804500,13774949705848651320,82882730082051900,345158995516335,976316591250,1789547760,1916460,910],[-19740155076587422920384204658,-3203078844790657651618800000,-195756091419571160837814000,-6315263431689750460772850,-123741537296986380406635,-1583851427315461804500,-13774949705848651320,-82882730082051900,-345158995516335,-976316591250,-1789547760,-1916460,-910]] [19740155076587422920384204658,3203078844790657651618800000,195756091419571160837814000,6315263431689750460772850,123741537296986380406635,1583851427315461804500,13774949705848651320,82882730082051900,345158995516335,976316591250,1789547760,1916460,910],
  scaledWave (C/52485868231372800) [[3947175178020594,282129065352295,7277845618953,92221039344,637738920,2451582,4914,4],[-1431153810738756,-110952984440060,-3042233804673,-40475058477,-291437580,-1159452,-2394,-2],[-2516021367281838,-171176080912235,-4235611814280,-51745980867,-346301340,-1292130,-2520,-2]] [3947175178020594,282129065352295,7277845618953,92221039344,637738920,2451582,4914,4],
  scaledWave (C/8697308774400) [[253026411456,10317481720,145978560,930020,2730,3],[146750708247,7036433755,112606650,793130,2535,3],[-253026411456,-10317481720,-145978560,-930020,-2730,-3],[-146750708247,-7036433755,-112606650,-793130,-2535,-3]] [253026411456,10317481720,145978560,930020,2730,3],
  scaledWave (C/843750000000) [[34879008610,1083324096,10860000,43440,60],[9330553979,382823226,4510740,20100,30],[-2558625732,-58931424,-379080,-720],[-16846497323,-543922074,-5521620,-22020,-30],[-24804439534,-863293824,-9470040,-40800,-60]] [34879008610,1083324096,10860000,43440,60],
  scaledWave (C/241864704) [[1224506,15795,45],[4254580,90252,549,1],[3030074,74457,504,1],[-1224506,-15795,-45],[-4254580,-90252,-549,-1],[-3030074,-74457,-504,-1]] [4254580,90252,549,1],
  scaledWave (C/59295096) [[1187843,15096,42],[-97062,-612],[73242,396],[-48438,-276],[65754,396],[-117750,-612],[-1063589,-14388,-42]] [1187843,15096,42],
  scaledWave (C/4718592) [[15792,84],[13692,84],[79180,1056,3],[78127,1050,3],[-15792,-84],[-13692,-84],[-79180,-1056,-3],[-78127,-1050,-3]] [79180,1056,3],
  scaledWave (C/78732) [[702,4],[36],[72],[-333,-2],[36],[-36],[-369,-2],[-72],[-36]] [702,4],
  scaledWave (C/400000) [[194],[-1619,-10],[-116],[1891,10],[194],[-194],[1619,10],[116],[-1891,-10],[-194]] [1891,10],
  scaledWave (C/58564) [[104],[-104],[-622,-4],[-263,-2],[772,4],[-6],[702,4],[6],[632,4],[-439,-2],[-782,-4]] [782,4],
  scaledWave (C/20736) [[-156,-1],[-161,-1],[190,1],[195,1],[346,2],[356,2],[156,1],[161,1],[-190,-1],[-195,-1],[-346,-2],[-356,-2]] [356,2],
  scaledWave (C/114244) [[4212,24],[-303,-2],[109,-2],[-103,-2],[-55,-2],[-371,-2],[-115,-2],[-587,-2],[-331,-2],[-647,-2],[-599,-2],[-811,-2],[-399,-2]] [4212,24],
  scaledWave (C/2744) (unpackPolys 28 4 0xa04050405040a0b05040504050b) [5],
  scaledWave (C/675) (unpackPolys 27 3 0x108050c20c0420a18083) [2],
  scaledWave (C/256) (unpackPolys 20 2 0x3200023) [1],
  scaledWave (C/289) (unpackPolys 29 3 0x820830830c3020800145) [2],
  scaledWave (C/324) (unpackPolys 24 3 0x3002004002003005) [2],
  scaledWave (C/361) (unpackPolys 35 4 0x5040502030405040804040030020050509) [4],
  scaledWave (C/400) (unpackPolys 40 4 0x90b0503050402040a08080a0402040503050b09) [5],
  scaledWave (C/441) (unpackPolys 39 5 0x2a06826068260380a0200c09018090180a02003000001c11) [10],
  scaledWave (C/484) (unpackPolys 44 5 0x340f0641d0741d0640f034090200c038180701c070180380c02009) [14],
  scaledWave (C/529) (unpackPolys 45 6 0x80030000d02101702502501f01b02100b00f00700600e00a02001a01e024024016) [18],
  scaledWave (C/144) (unpackPolys 44 4 0x8080606040400050507070909070705050004040606) [4],
  scaledWave (C/125) (unpackPolys 45 3 0x8208208104104100000c30c30c5145145) [2],
  scaledWave (C/676) (unpackPolys 52 5 0xc0200c0200c0200c0200c0200c020600200c0200c0200c0200c0200c0200c19) [12]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 26)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 26 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 25 PartitionWaveCap25.C C (by decide) _ _ PartitionWaveCap25.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 26 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 26 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 26 (m-1)*Q 26 (m+1)<Q 26 m^2 := by
  exact PartitionWave.above 25 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap26

namespace PartitionWaveCap27
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 368876597936790429501964187573037680723755008000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [225337292188045984125114924212247471138788716523583177450, 153181749227956884151824301696640490800630402568848283504, 35797605282829793076356078655029929273224863584057137196, 4331050008433044164966062424273452967583225841311862020, 323617762774114977961696458367678229639659127512872285, 16465687297091535294184872592521810018407360864385000, 606554787670347148702341911455785862162582634002500, 16863550154622765225663564922108451816321175939000, 364461612673506411740914658689844730759943827775, 6257343215298604817307701193768254569267576980, 86731818553940664171568833544619859248807010, 982333103509317149908708174810620410251800, 9172554696909378029412295070574000955050, 71055386113244516473785218920017584640, 458476313697249375699459170867880960, 2468760471396477310717071986342400, 11092205973512580153436798653600, 41488470214567109767567694160, 128570031578294221741665840, 327571087428981642846600, 678295149575324531250, 1122474772998699120, 1448242909265880, 1402963707600, 959417550, 412776, 84]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 1012540837580154360681328125 [[41540374304061711275691573838,6586581506916757604725106640,385305488856640473357190500,11775569332651014711120300,217245440782611247541535,2607729064873906853880,21210166363382936940,119108362313140200,462225441963285,1216920404700,2074142070,2063880,910],[-41540374304061711275691573838,-6586581506916757604725106640,-385305488856640473357190500,-11775569332651014711120300,-217245440782611247541535,-2607729064873906853880,-21210166363382936940,-119108362313140200,-462225441963285,-1216920404700,-2074142070,-2063880,-910]] [41540374304061711275691573838,6586581506916757604725106640,385305488856640473357190500,11775569332651014711120300,217245440782611247541535,2607729064873906853880,21210166363382936940,119108362313140200,462225441963285,1216920404700,2074142070,2063880,910],
  scaledWave (C/56684737689882624000) [[4269489291407371566,345156951101218200,10240571579739260,153018715127040,1296351330960,6497411760,19065480,30240,20],[-1506237112354353783,-131740394464671300,-4154877767990770,-65243940452460,-576201819480,-2992509240,-9056460,-14760,-10],[-2763252179053017783,-213416556636546900,-6085693811748490,-87774774674580,-720149511480,-3504902520,-10009020,-15480,-10]] [4269489291407371566,345156951101218200,10240571579739260,153018715127040,1296351330960,6497411760,19065480,30240,20],
  scaledWave (C/8697308774400) [[283536236592,11556081880,160823880,998060,2835,3],[76169300361,2197317780,20815830,79380,105],[-283536236592,-11556081880,-160823880,-998060,-2835,-3],[-76169300361,-2197317780,-20815830,-79380,-105]] [283536236592,11556081880,160823880,998060,2835,3],
  scaledWave (C/843750000000) [[29265863975,794767482,7001868,24660,30],[349236888,4191264,11088],[9883438451,409304646,4756548,20700,30],[-16602341411,-540329562,-5510532,-22020,-30],[-22896197903,-667933830,-6258972,-23340,-30]] [29265863975,794767482,7001868,24660,30],
  scaledWave (C/1934917632) [[5750954,68040,180],[21872245,420300,2358,4],[16121291,352260,2178,4],[-5750954,-68040,-180],[-21872245,-420300,-2358,-4],[-16121291,-352260,-2178,-4]] [21872245,420300,2358,4],
  scaledWave (C/59295096) [[1124970,13608,36],[-107423,-1812,-6],[-47135,-1524,-6],[-176591,-2244,-6],[-185663,-2292,-6],[-328367,-3012,-6],[-279791,-2724,-6]] [1124970,13608,36],
  scaledWave (C/4718592) [[15792,84],[],[15960,84],[91651,1134,3],[-15792,-84],[],[-15960,-84],[-91651,-1134,-3]] [91651,1134,3],
  scaledWave (C/4251528) [[120438,1512,4],[12240,72],[26496,144],[-53415,-720,-2],[15696,72],[-11520,-72],[-67023,-792,-2],[-27936,-144],[-14976,-72]] [120438,1512,4],
  scaledWave (C/400000) [[1967,10],[-152],[-1813,-10],[2043,10],[1737,10],[-1967,-10],[152],[1813,10],[-2043,-10],[-1737,-10]] [2043,10],
  scaledWave (C/58564) [[453,2],[-353,-2],[-363,-2],[-373,-2],[383,2],[393,2],[403,2],[-303,-2],[313,2],[-110],[-443,-2]] [453,2],
  scaledWave (C/41472) [[-378,-2],[-534,-3],[-139,-1],[66],[239,1],[600,3],[378,2],[534,3],[139,1],[-66],[-239,-1],[-600,-3]] [600,3],
  scaledWave (C/114244) [[2242,12],[1615,10],[1454,8],[1135,6],[918,4],[439,2],[270],[-317,-2],[-594,-4],[-1133,-6],[-1570,-8],[-2165,-10],[-2294,-12]] [2294,12],
  scaledWave (C/2744) (unpackPolys 28 4 0x302030203020c0203020302030d) [6],
  scaledWave (C/3375) (unpackPolys 30 5 0xe0380901c04008110100c010110080401c09) [8],
  scaledWave (C/256) (unpackPolys 22 2 0x80c0830203) [1],
  scaledWave (C/289) (unpackPolys 30 3 0x21020c30280820820280c3) [2],
  scaledWave (C/648) (unpackPolys 24 3 0x3002004002003005) [2],
  scaledWave (C/361) (unpackPolys 30 3 0x828400104000428805145) [2],
  scaledWave (C/400) (unpackPolys 38 4 0x3030200302020608060202030020303070907) [4],
  scaledWave (C/441) (unpackPolys 42 4 0xf0309030904060a0a0a0a0a0a0604090309030f0d) [7],
  scaledWave (C/484) (unpackPolys 44 5 0x4c1504c1703c0701c060180e05812050120580e0180601c0703c17) [11],
  scaledWave (C/529) (unpackPolys 46 6 0xd00f02901b02d01b02900f00d00500501601201601c02002001c016012016005005) [22],
  scaledWave (C/288) (unpackPolys 46 5 0xa018003816068260982a09826068160380060280c04812050120480c) [10],
  scaledWave (C/125) (unpackPolys 48 4 0xa0a06060202030050307050705070507030500302020606) [5],
  scaledWave (C/676) (unpackPolys 52 4 0xc0e0c0e0c0e0c0e0c0e0c0e0c0d0f0d0f0d0f0d0f0d0f0d0f0d) [7],
  scaledWave (C/81) (unpackPolys 30 3 0x2000000080000005) [2]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 27)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 27 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 26 PartitionWaveCap26.C C (by decide) _ _ PartitionWaveCap26.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 27 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 27 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 27 (m-1)*Q 27 (m+1)<Q 27 m^2 := by
  exact PartitionWave.above 26 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap27

namespace PartitionWaveCap28
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 92956902680071188234494975268405495542386262016000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [56204277033901512438129443822277155405658454825079321782950, 38524372605768116994640393419900620673154684680194683176954, 9031715532817055722405654506687885887131702934559413334192, 1093014907524201802271772101307254939623039947395506385132, 81587579087786110519195913815441440215108768887129987695, 4146015702596008434373319160550979781042069175493300625, 152615620798179889760012495190311003247267266767192500, 4244423128347185143290263590483559205141541589635500, 91903624081230136835559210822571599380268693691425, 1583963914007921493375731426605476572651068264455, 22093482772987733791430653098654488167787916270, 252542774723206688175585494825249248681054470, 2388047667883711154349506720847932280940350, 18809262646093356030348245087565885237090, 123984115524900146166858963843030961920, 685846184578200290234979580262522880, 3186770075007475303722122964871200, 12425681965843233238895605330560, 40535671834970747378255992680, 110050188147902464007626080, 246618333804910745427750, 450774789770701337370, 660602747186960760, 757006406661960, 653065808850, 398684286, 153468, 28]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 3037622512740463082043984375 [[3362613923021433677381981277942,539656922502354883259504948906,32600166646569962611935582000,1043828668957754342876021900,20448377076878105017477815,264420282463091382821193,2356542889293978845460,14813571491757281100,66220519146847065,209248046422415,456639813630,654498390,554190,210],[-3362613923021433677381981277942,-539656922502354883259504948906,-32600166646569962611935582000,-1043828668957754342876021900,-20448377076878105017477815,-264420282463091382821193,-2356542889293978845460,-14813571491757281100,-66220519146847065,-209248046422415,-456639813630,-654498390,-554190,-210]] [3362613923021433677381981277942,539656922502354883259504948906,32600166646569962611935582000,1043828668957754342876021900,20448377076878105017477815,264420282463091382821193,2356542889293978845460,14813571491757281100,66220519146847065,209248046422415,456639813630,654498390,554190,210],
  scaledWave (C/510162639208943616000) [[38904636858176603727,2883265475853405300,78260991894566730,1069471767203140,8288072505720,38016860280,102146940,148440,90],[-13016072994917693680,-790595549079823200,-17437560604861320,-189675581924360,-1129033382400,-3743130720,-6479760,-4560],[-25888563863258910047,-2092669926773582100,-60823431289705410,-879796185278780,-7159039123320,-34273729560,-95667180,-143880,-90]] [38904636858176603727,2883265475853405300,78260991894566730,1069471767203140,8288072505720,38016860280,102146940,148440,90],
  scaledWave (C/10228035118694400) [[388552580013664,19583659966080,345451736952,2869510560,12187770,25578,21],[123779592047286,4605280390410,59036837580,339249540,895230,882],[-388552580013664,-19583659966080,-345451736952,-2869510560,-12187770,-25578,-21],[-123779592047286,-4605280390410,-59036837580,-339249540,-895230,-882]] [388552580013664,19583659966080,345451736952,2869510560,12187770,25578,21],
  scaledWave (C/843750000000) [[29767883675,807926166,7090068,24828,30],[-2285878056,-50358852,-307440,-552],[943299588,18493020,102312,168],[-4424361648,-73685988,-364896,-552],[-24000943559,-702374346,-6520044,-23892,-30]] [29767883675,807926166,7090068,24828,30],
  scaledWave (C/5804752896) [[28342911,492148,2538,4],[49151984,901472,4872,8],[20809073,409324,2334,4],[-28342911,-492148,-2538,-4],[-49151984,-901472,-4872,-8],[-20809073,-409324,-2334,-4]] [49151984,901472,4872,8],
  scaledWave (C/1660262688) [[67227510,1320186,7308,12],[-4174815,-133575,-990,-2],[2139801,-69255,-846,-2],[-9502107,-208791,-1206,-2],[-10321655,-218535,-1230,-2],[-24652907,-371319,-1590,-2],[-20715827,-318711,-1446,-2]] [67227510,1320186,7308,12],
  scaledWave (C/9437184) [[16968,84],[],[17136,84],[107527,1218,3],[-16968,-84],[],[-17136,-84],[-107527,-1218,-3]] [107527,1218,3],
  scaledWave (C/4251528) [[73071,824,2],[63807,784,2],[69919,816,2],[-4776,-16],[11368,56],[-1720,-16],[-68295,-808,-2],[-75175,-840,-2],[-68199,-800,-2]] [75175,840,2],
  scaledWave (C/400000) [[1267,6],[680,4],[-812,-4],[944,4],[1169,6],[-1267,-6],[-680,-4],[812,4],[-944,-4],[-1169,-6]] [1267,6],
  scaledWave (C/58564) [[465,2],[347,2],[-375,-2],[-379,-2],[6],[12],[812,4],[-12],[-6],[-433,-2],[-437,-2]] [812,4],
  scaledWave (C/124416) [[-673,-3],[-1218,-6],[-545,-3],[-468,-3],[128],[750,3],[673,3],[1218,6],[545,3],[468,3],[-128],[-750,-3]] [1218,6],
  scaledWave (C/114244) [[-225,-2],[-818,-4],[1285,6],[429,2],[2035,10],[812,4],[2025,10],[383,2],[1151,6],[-806,-4],[-587,-2],[-2859,-14],[-2825,-14]] [2859,14],
  scaledWave (C/76832) [[1218,6],[373,1],[-109,-1],[377,1],[-29,-1],[297,1],[-33,-1],[-1218,-6],[-373,-1],[109,1],[-377,-1],[29,1],[-297,-1],[33,1]] [1218,6],
  scaledWave (C/3375) (unpackPolys 27 4 0xe006070a0507006040b060700f) [7],
  scaledWave (C/512) (unpackPolys 28 2 0x220cc8233088c3) [1],
  scaledWave (C/289) (unpackPolys 29 2 0x880ccc8880cc83) [1],
  scaledWave (C/648) (unpackPolys 30 2 0x323008c88c80323) [1],
  scaledWave (C/361) (unpackPolys 37 2 0xc8c8c8888cc8322333) [1],
  scaledWave (C/400) (unpackPolys 34 3 0x2000610820810600083145143) [2],
  scaledWave (C/441) (unpackPolys 41 4 0x7020302030606080406040602003070507050907) [4],
  scaledWave (C/484) (unpackPolys 42 4 0xf0b0509008040a0e0e0e0e0a0408009050b0f0f0f) [7],
  scaledWave (C/529) (unpackPolys 45 6 0x5c05408c04405c02c01c018028058040088050058068050030008000300d01501b) [17],
  scaledWave (C/288) (unpackPolys 46 5 0xb0341304c1504c130340b01c00301406024090280902406014030007) [10],
  scaledWave (C/125) (unpackPolys 47 4 0x60400507070b0909090905070300020604080808080a06) [5],
  scaledWave (C/676) (unpackPolys 50 6 0x2a02a01e01c01200e0060001c03c04c07407c0ac0ac07c07404c03c01c000600e01201c01e) [21],
  scaledWave (C/81) (unpackPolys 45 2 0x8888888880000333333333) [1],
  scaledWave (C/392) (unpackPolys 42 4 0x300200300200300200c00200300200300200300d) [6]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 28)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 28 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 27 PartitionWaveCap27.C C (by decide) _ _ PartitionWaveCap27.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 28 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 28 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 28 (m-1)*Q 28 (m+1)<Q 28 m^2 := by
  exact PartitionWave.above 27 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap28

namespace PartitionWaveCap29
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 156353510307879738610420548401458043502293692710912000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [93597948301831704980905778203711460147433446580880039597534872, 64629401708705637796469488982703042594023229389949360581815650, 15203337353715145779666141353729024800858355296151391062591940, 1840981136578318389150648265891877037981545483357265274068540, 137313151129072231746589766370262783172051324264204235839267, 6969884047044324928942747049279229709644488359543534640625, 256356827070932856816366074627175342621916978129244715000, 7130043988046646887886244489522155875604034883502244500, 154598035989805269838902111063187208721430604416921800, 2672766744827328646447488542082589731962494925761875, 37475182716407243370151609588455784353049722214800, 431694874627426100829691540218000340664490483450, 4126107964749180425824884443181062970207836895, 32963833003658298876073484929191813893291250, 221292983226648273503432243405463029088000, 1252663422560388681986664068418275558400, 5989686424715719119656293781081026080, 24194626004029635397653126827292000, 82426699517170526440067342269800, 235997940403277468959589046000, 564574966093958515983697410, 1118862749848481905088250, 1814433426130481941200, 2366084268420982200, 2419147126337760, 1866625528950, 1021512240, 353220, 58]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 2554640533214729451998990859375 [[7037608880342634987142539315480,1112946253095817778771137241666,64806636389692319614159258500,1978515952415617249725899900,36720083312213074483785075,447992835575231356322913,3756037886401123323000,22165543421523945300,92871705328201800,274717431703715,560666106000,750927450,593775,210],[-7037608880342634987142539315480,-1112946253095817778771137241666,-64806636389692319614159258500,-1978515952415617249725899900,-36720083312213074483785075,-447992835575231356322913,-3756037886401123323000,-22165543421523945300,-92871705328201800,-274717431703715,-560666106000,-750927450,-593775,-210]] [7037608880342634987142539315480,1112946253095817778771137241666,64806636389692319614159258500,1978515952415617249725899900,36720083312213074483785075,447992835575231356322913,3756037886401123323000,22165543421523945300,92871705328201800,274717431703715,560666106000,750927450,593775,210],
  scaledWave (C/510162639208943616000) [[39111221564067946938,2761334303352660000,71308948824286500,926389496814600,6820756176080,29707020000,75747000,104400,60],[-13890448336265474469,-1062115182058336700,-29130517561413750,-397178745778500,-3044356908040,-13722193800,-36046500,-51000,-30],[-25220773227802472469,-1699219121294323300,-42178431262872750,-529210751036100,-3776399268040,-15984826200,-39700500,-53400,-30]] [39111221564067946938,2761334303352660000,71308948824286500,926389496814600,6820756176080,29707020000,75747000,104400,60],
  scaledWave (C/20456070237388800) [[747608372149600,33518281658400,528103211832,3930973200,15001350,28350,21],[381440853971425,20650902512940,373187542707,3097495800,12945975,26460,21],[-747608372149600,-33518281658400,-528103211832,-3930973200,-15001350,-28350,-21],[-381440853971425,-20650902512940,-373187542707,-3097495800,-12945975,-26460,-21]] [747608372149600,33518281658400,528103211832,3930973200,15001350,28350,21],
  scaledWave (C/843750000000) [[29027803084,750061800,6265680,20880,24],[-3211988971,-116225010,-1198140,-4644,-6],[-3689351671,-128436210,-1276980,-4788,-6],[-10178699071,-240017490,-1840740,-5652,-6],[-11947763371,-265383090,-1949820,-5796,-6]] [29027803084,750061800,6265680,20880,24],
  scaledWave (C/5804752896) [[56876250,1018400,5220,8],[46147765,691900,3030,4],[-10728485,-326500,-2190,-4],[-56876250,-1018400,-5220,-8],[-46147765,-691900,-3030,-4],[10728485,326500,2190,4]] [56876250,1018400,5220,8],
  scaledWave (C/1660262688) [[47027029,811125,4026,6],[22569121,459180,2514,4],[13409420,254205,1320,2],[-2403290,-26100,-60],[-12018505,-241155,-1290,-2],[-30714029,-542700,-2706,-4],[-37869746,-714555,-3804,-6]] [47027029,811125,4026,6],
  scaledWave (C/18874368) [[139984,1392,3],[-102139,-1218,-3],[103612,1212,3],[144067,1398,3],[-139984,-1392,-3],[102139,1218,3],[-103612,-1212,-3],[-144067,-1398,-3]] [144067,1398,3],
  scaledWave (C/4251528) [[18774,84],[4232,16],[86257,900,2],[-1008],[73207,840,2],[-2728,-16],[-17766,-84],[-77439,-856,-2],[-83529,-884,-2]] [86257,900,2],
  scaledWave (C/400000) [[1740,8],[531,2],[-207,-2],[663,2],[-339,-2],[-1740,-8],[-531,-2],[207,2],[-663,-2],[339,2]] [1740,8],
  scaledWave (C/58564) [[483,2],[18],[-24],[-24],[18],[-387,-2],[409,2],[413,2],[12],[-457,-2],[-461,-2]] [483,2],
  scaledWave (C/124416) [[10],[-770,-3],[-535,-3],[-10],[-545,-3],[760,3],[-10],[770,3],[535,3],[10],[545,3],[-760,-3]] [770,3],
  scaledWave (C/114244) [[-309,-2],[-2147,-10],[-375,-2],[178],[178],[495,2],[2203,10],[561,2],[1588,8],[1107,6],[-84],[-1503,-6],[-1892,-8]] [2203,10],
  scaledWave (C/76832) [[519,3],[805,4],[580,3],[870,4],[725,3],[935,4],[786,3],[-519,-3],[-805,-4],[-580,-3],[-870,-4],[-725,-3],[-935,-4],[-786,-3]] [935,4],
  scaledWave (C/3375) (unpackPolys 30 5 0x300c0400c080100300c04020030100300c11) [8],
  scaledWave (C/512) (unpackPolys 24 2 0x223002332003) [1],
  scaledWave (C/289) (unpackPolys 24 3 0x82005002083000003) [2],
  scaledWave (C/648) (unpackPolys 30 3 0x20850100c08186200c0405) [2],
  scaledWave (C/361) (unpackPolys 34 3 0x8020820c30c3082080805145) [2],
  scaledWave (C/400) (unpackPolys 36 2 0x23230888832320cccc) [1],
  scaledWave (C/441) (unpackPolys 38 4 0x3002040304040404030402003030500900503) [4],
  scaledWave (C/484) (unpackPolys 42 4 0x703002060a040808040a0602003070b050909050b) [5],
  scaledWave (C/529) (unpackPolys 46 5 0xf01c0d00c0903008038160380e0580e0200c024030340703c0f0740f) [14],
  scaledWave (C/288) (unpackPolys 48 5 0x3c0f0440f02c0500c020100a038100380e0400e02804008030140b03c11) [8],
  scaledWave (C/125) (unpackPolys 48 4 0x7050b090d090b0507030040206080808080808060204003) [6],
  scaledWave (C/676) (unpackPolys 50 6 0x2000a0002c08407c09c0cc0b40b40cc09c07c08402c000a02001e02603202c02c03202601e) [25],
  scaledWave (C/81) (unpackPolys 50 3 0x61841020800c31431431431431430c0082104) [3],
  scaledWave (C/392) (unpackPolys 56 4 0x6060808060608080606080806060707090907070909070709090707) [4],
  scaledWave (C/841) (unpackPolys 58 6 0x2002002002002002002002002002002002002002002002002002002002002002002002002002002002039) [28]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 29)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 29 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 28 PartitionWaveCap28.C C (by decide) _ _ PartitionWaveCap28.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 29 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 29 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 29 (m-1)*Q 29 (m+1)<Q 29 m^2 := by
  exact PartitionWave.above 28 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap29

namespace PartitionWaveCap30
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 140718159277091764749378493561312239152064323439820800000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [83464888284204958340588159713269837936076776584826586672801750950, 57986868766576373622240052644190744840959154206753652246600548660, 13688393324161545336985778021787073821474264843607198347090627750, 1658963512600600739069683403553318112384856021146393558760165400, 123670415519646720959369839745741140796757872781450124371465450, 6271030811518935087549119518773261753158204477660261943816852, 230462128781778198458487773096211525328023886350443902078125, 6408992321813250152095790398052815082792831172566339775000, 139100246713394738626325942200390380752177622403528070625, 2410781210489311284696162698149993913437256400809999750, 33948152537650298785111087962703208770370148495583125, 393628888679631351089359839957753129550621476121500, 3796821671747896478822734126683707731531441873875, 30704831596343214209005246042545785359106839950, 209392160701633452228549775808331632414081250, 1209027724029586301180513156068733646336000, 5925167999512405354196756467439037408000, 24669644262634621130087687907252787200, 87210801895174710304821247185480000, 261195404432204715077931174576000, 660081948537024917974786716000, 1398852672173027547756508800, 2463794928154708974101250, 3561486829069523562000, 4151010011760407250, 3802678029052812, 2634937310250, 1297616600, 404550, 60]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 38319607998220941779984862890625 [[408685476877212549353297823051610,65049087737593065991737579380940,3889637900609991041349476696666,123607546338484461910810881000,2416580798460406221949436950,31438856360657477413101420,284976378067631164885971,1848660472623432897000,8696734420837180575,29718915337961850,73001689003243,125535910500,143377325,97650,30],[-408685476877212549353297823051610,-65049087737593065991737579380940,-3889637900609991041349476696666,-123607546338484461910810881000,-2416580798460406221949436950,-31438856360657477413101420,-284976378067631164885971,-1848660472623432897000,-8696734420837180575,-29718915337961850,-73001689003243,-125535910500,-143377325,-97650,-30]] [408685476877212549353297823051610,65049087737593065991737579380940,3889637900609991041349476696666,123607546338484461910810881000,2416580798460406221949436950,31438856360657477413101420,284976378067631164885971,1848660472623432897000,8696734420837180575,29718915337961850,73001689003243,125535910500,143377325,97650,30],
  scaledWave (C/91829275057609850880000) [[6934526281780226666010,546268388763279971628,15940440835643475000,238209016728831000,2070145109069100,11062920031296,36853110000,74538000,83700,40],[-2408125554790403080535,-204661086437913044814,-6338744534514222600,-99457796172364500,-900562883941350,-4985483241648,-17127028800,-35595000,-40950,-20],[-4526400726989823585475,-341607302325366926814,-9601696301129252400,-138751220556466500,-1169582225127750,-6077436789648,-19726081200,-38943000,-42750,-20]] [6934526281780226666010,546268388763279971628,15940440835643475000,238209016728831000,2070145109069100,11062920031296,36853110000,74538000,83700,40],
  scaledWave (C/40912140474777600) [[1224192980425600,48957872463360,703083380832,4828219200,17127600,30240,21],[670617784015525,31498518369150,510788803707,3871419300,14930475,28350,21],[-1224192980425600,-48957872463360,-703083380832,-4828219200,-17127600,-30240,-21],[-670617784015525,-31498518369150,-510788803707,-3871419300,-14930475,-28350,-21]] [1224192980425600,48957872463360,703083380832,4828219200,17127600,30240,21],
  scaledWave (C/253125000000000) [[12078024120300,412179340840,4737141000,24089600,55800,48],[-932079354927,-51349231210,-771295050,-4708400,-12510,-12],[-1078661969139,-58072798210,-844501050,-4992800,-12870,-12],[-4490956306011,-140549104210,-1488915450,-7001600,-15030,-12],[-5576326490223,-162208207210,-1632429450,-7386800,-15390,-12]] [12078024120300,412179340840,4737141000,24089600,55800,48],
  scaledWave (C/1741425868800) [[28037315894,729352500,5893000,18600,20],[26521089697,569807650,3923000,10700,10],[-1516226197,-159544850,-1970000,-7900,-10],[-28037315894,-729352500,-5893000,-18600,-20],[-26521089697,-569807650,-3923000,-10700,-10],[1516226197,159544850,1970000,7900,10]] [28037315894,729352500,5893000,18600,20],
  scaledWave (C/1660262688) [[29768305,410715,1650,2],[1664695,15030,30],[32287275,571320,2790,4],[-1162495,-12870,-30],[5532170,173565,1140,2],[-31517424,-553770,-2736,-4],[-36572526,-603990,-2844,-4]] [36572526,603990,2844,4],
  scaledWave (C/18874368) [[141328,1392,3],[1344],[1344],[142723,1398,3],[-141328,-1392,-3],[-1344],[-1344],[-142723,-1398,-3]] [142723,1398,3],
  scaledWave (C/12754584) [[22302,84],[-67295,-824,-2],[116585,1036,2],[16758,84],[175246,1816,4],[79121,868,2],[-39060,-168],[-107951,-992,-2],[-195706,-1904,-4]] [195706,1904,4],
  scaledWave (C/72000000) [[1079540,11160,24],[383033,3366,6],[27403,-1422,-6],[608717,4158,6],[-115193,-2214,-6],[-1079540,-11160,-24],[-383033,-3366,-6],[-27403,1422,6],[-608717,-4158,-6],[115193,2214,6]] [1079540,11160,24],
  scaledWave (C/58564) [[489,2],[18],[-30],[6],[],[-6],[30],[-18],[441,2],[-439,-2],[-491,-2]] [491,2],
  scaledWave (C/248832) [[10],[-815,-3],[-580,-3],[-10],[-590,-3],[805,3],[-10],[815,3],[580,3],[10],[590,3],[-805,-3]] [815,3],
  scaledWave (C/114244) [[94],[-1439,-6],[-1351,-6],[-94],[272],[-764,-4],[1032,4],[467,2],[1860,8],[463,2],[828,4],[-1096,-4],[-272]] [1860,8],
  scaledWave (C/76832) [[-677,-3],[-429,-2],[-7],[501,2],[718,3],[1376,6],[1414,6],[677,3],[429,2],[7],[-501,-2],[-718,-3],[-1376,-6],[-1414,-6]] [1414,6],
  scaledWave (C/202500) [[3720,16],[799,2],[983,2],[-714,-4],[1111,2],[-1700,-8],[-618,-4],[163,2],[767,2],[-1242,-4],[-2020,-8],[-181,2],[-1146,-4],[-53,2],[131,2]] [3720,16],
  scaledWave (C/512) (unpackPolys 20 2 0x2000230003) [1],
  scaledWave (C/289) (unpackPolys 23 2 0x88332000003) [1],
  scaledWave (C/1944) (unpackPolys 36 4 0x40209020405030204050308030504020305) [4],
  scaledWave (C/361) (unpackPolys 33 3 0x820083028a104108001430c3) [2],
  scaledWave (C/800) (unpackPolys 36 2 0x23230888832320cccc) [1],
  scaledWave (C/441) (unpackPolys 37 3 0x6104106204100100c00c31420c3) [2],
  scaledWave (C/484) (unpackPolys 42 3 0x3086104100820830418e28a28145147) [3],
  scaledWave (C/529) (unpackPolys 45 4 0x3020302060e080c080a040e020030f050b090d090f07) [7],
  scaledWave (C/288) (unpackPolys 48 4 0x9070703020606080a0c0c0a08060602030707090b0d0d0b) [6],
  scaledWave (C/125) (unpackPolys 49 4 0x907090707030302020606080608080604040200305050709) [4],
  scaledWave (C/676) (unpackPolys 52 6 0x1902903103303903303102901901500b00a01401802803003203803203002801801400a00b015) [28],
  scaledWave (C/81) (unpackPolys 51 3 0x204031451c71c71c51430c0082104186186184) [3],
  scaledWave (C/392) (unpackPolys 56 5 0x6018048120280a010040140502c0b04c130641904c1302c0b01405010040280a04812) [12],
  scaledWave (C/841) (unpackPolys 57 5 0xe0340c02c0a0240801c060140400c02004000c0501c0902c0d03c1104c1505c1906c1d) [14],
  scaledWave (C/900) (unpackPolys 60 5 0x8030140302404008030140800804008030400300804008080140300804024030140300811) [8]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 30)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 30 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 29 PartitionWaveCap29.C C (by decide) _ _ PartitionWaveCap29.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 30 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 30 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 30 (m-1)*Q 30 (m+1)<Q 30 m^2 := by
  exact PartitionWave.above 29 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap30

namespace PartitionWaveCap31
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 4462594985154411135497040166309895040229415889247037030400000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [2625709704361482794981033050104417389883896531383922366823015256726696, 1832591501776117269672728778531924943588261895706148172038667366427840, 434105646256556410089419586325007031216167044751749605993328617988020, 52668837173210024675973988274176146247091897693176001433742524000000, 3925040691200608232497474402618012211521980744279723668624175153480, 198853730197861266216302343096483804132982777109239849048377757488, 7301943800427487953102177287635770916801154629915070754463359375, 203006292558061624783369187744894682980308371086631706624800000, 4408966499566681318927021706718509069528594868872954643907500, 76562410676405547474297994509675821273922862381102792092000, 1081995675913291993448089168139555297223718750591671789090, 12615181183650265664244772516579248518188464333914160000, 122636351595702234787627999026260505120855397337177100, 1002205193300490256890115912655305250720446887430800, 6927917856913566086589197174267322444985378950225, 40693329653935557088867218359760654236098560000, 203719554857945706345227953399180898861452800, 870639907682016169716274887479171753548800, 3177265289712179154262172718309767515200, 9889562914344982728133349513518080000, 26184428314975991831840988789911040, 58711438813184150893205811991200, 110756173030733916299400350850, 174165976732972541803200000, 225387393457856598797400, 235758625039238228928, 194270216376034260, 121338504672000, 53966646360, 15222240, 2046]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 1215229728447580726668659956850390625 [[424968096338778125069943364383320,67167729204712008658127207291712,3895933121002891151921136757708,118729531284999234981422496000,2211204136059089191450921400,27285600220630997282685648,233891986591194263405073,1431715605580072200960,6345026844928242900,20400056201484960,47098780863134,76061381760,81526900,52080,15],[-424968096338778125069943364383320,-67167729204712008658127207291712,-3895933121002891151921136757708,-118729531284999234981422496000,-2211204136059089191450921400,-27285600220630997282685648,-233891986591194263405073,-1431715605580072200960,-6345026844928242900,-20400056201484960,-47098780863134,-76061381760,-81526900,-52080,-15]] [424968096338778125069943364383320,67167729204712008658127207291712,3895933121002891151921136757708,118729531284999234981422496000,2211204136059089191450921400,27285600220630997282685648,233891986591194263405073,1431715605580072200960,6345026844928242900,20400056201484960,47098780863134,76061381760,81526900,52080,15],
  scaledWave (C/275487825172829552640000) [[21282374488016354594869,1552090986881455238442,41810799496473545400,576378151845335100,4620738287125170,22785967353744,70070931840,130890600,135810,60],[-7373818719455543072522,-449125387756850730240,-10058290700356609200,-113725754972914560,-730617286607460,-2781761955840,-6209185920,-7499520,-3780],[-13908555768560811522347,-1102965599124604508202,-31752508796116936200,-462652396872420540,-3890121000517710,-20004205397904,-63861745920,-123391080,-132030,-60]] [21282374488016354594869,1552090986881455238442,41810799496473545400,576378151845335100,4620738287125170,22785967353744,70070931840,130890600,135810,60],
  scaledWave (C/40912140474777600) [[1357809943142656,54758266913280,780122200032,5262996480,18221280,31248,21],[401454840495744,11965245967920,124079558400,580080480,1249920,1008],[-1357809943142656,-54758266913280,-780122200032,-5262996480,-18221280,-31248,-21],[-401454840495744,-11965245967920,-124079558400,-580080480,-1249920,-1008]] [1357809943142656,54758266913280,780122200032,5262996480,18221280,31248,21],
  scaledWave (C/253125000000000) [[10180413020358,306602656820,3155561460,14500000,30540,24],[2371693598787,97883669050,1204710210,6235280,14310,12],[-756518789874,-18554675520,-140735340,-416640,-420],[-4795502573085,-151529312890,-1593324990,-7366160,-15450,-12],[-7000085256186,-234402337460,-2626211340,-12952480,-28980,-24]] [10180413020358,306602656820,3155561460,14500000,30540,24],
  scaledWave (C/1741425868800) [[23232423697,521066850,3699800,10380,10],[36855953474,890220800,6715120,19840,20],[13623529777,369153950,3015320,9460,10],[-23232423697,-521066850,-3699800,-10380,-10],[-36855953474,-890220800,-6715120,-19840,-20],[-13623529777,-369153950,-3015320,-9460,-10]] [36855953474,890220800,6715120,19840,20],
  scaledWave (C/1660262688) [[29743681,410715,1650,2],[-12092431,-250011,-1326,-2],[15553966,278685,1380,2],[17375089,301311,1434,2],[-24624],[-23336095,-354879,-1542,-2],[-27219586,-385821,-1596,-2]] [29743681,410715,1650,2],
  scaledWave (C/18874368) [[160528,1488,3],[22176,96],[23808,96],[25440,96],[-160528,-1488,-3],[-22176,-96],[-23808,-96],[-25440,-96]] [160528,1488,3],
  scaledWave (C/12754584) [[40572,168],[-84473,-908,-2],[21882,84],[-20790,-84],[210610,1984,4],[20874,84],[-19782,-84],[-126137,-1076,-2],[-42756,-168]] [210610,1984,4],
  scaledWave (C/72000000) [[606730,5868,12],[819387,8490,18],[600898,5952,12],[1036635,9366,18],[648394,6036,12],[-606730,-5868,-12],[-819387,-8490,-18],[-600898,-5952,-12],[-1036635,-9366,-18],[-648394,-6036,-12]] [1036635,9366,18],
  scaledWave (C/644204) [[5453,22],[-58],[74],[-256],[404],[-322],[404],[-256],[74],[-58],[-5459,-22]] [5459,22],
  scaledWave (C/248832) [[766,3],[-1488,-6],[722,3],[-639,-3],[-44],[849,3],[-766,-3],[1488,6],[-722,-3],[639,3],[44],[-849,-3]] [1488,6],
  scaledWave (C/114244) [[1012,4],[-1032,-4],[-523,-2],[-942,-4],[6],[124],[124],[6],[1042,4],[469,2],[952,4],[-972,-4],[-266]] [1042,4],
  scaledWave (C/76832) [[-725,-3],[-763,-3],[-1166,-5],[-131,-1],[48],[365,1],[1314,5],[725,3],[763,3],[1166,5],[131,1],[-48],[-365,-1],[-1314,-5]] [1314,5],
  scaledWave (C/202500) [[1656,8],[2207,10],[2880,12],[1794,8],[2657,10],[647,2],[-33,-2],[192],[959,2],[-345,-2],[-2303,-10],[-2174,-8],[-3072,-12],[-2753,-10],[-2312,-8]] [3072,12],
  scaledWave (C/512) (unpackPolys 18 2 0x80003) [1],
  scaledWave (C/289) (unpackPolys 21 2 0x88c0000003) [1],
  scaledWave (C/1944) (unpackPolys 36 4 0x80305040504050308090204050405040209) [4],
  scaledWave (C/361) (unpackPolys 28 3 0x100018140410410140600) [2],
  scaledWave (C/800) (unpackPolys 38 3 0x40c0428818818828403105085085) [2],
  scaledWave (C/441) (unpackPolys 33 2 0xc0822080cc230c83) [1],
  scaledWave (C/484) (unpackPolys 36 3 0x84100100104083145005005143) [2],
  scaledWave (C/529) (unpackPolys 44 4 0x60402080404040408020406030b0509009009050b03) [5],
  scaledWave (C/288) (unpackPolys 42 4 0x40606060806060604000050707070907070705) [4],
  scaledWave (C/125) (unpackPolys 46 3 0x70c30040841861861021000c31c51c51c5) [3],
  scaledWave (C/676) (unpackPolys 52 6 0x2d03102901f01d01500900801401c01e02803002c03002801e01c01400800901501d01f029031) [24],
  scaledWave (C/81) (unpackPolys 54 4 0x50509070907090505030302020404060606060606040402020303) [4],
  scaledWave (C/392) (unpackPolys 54 6 0xe00a0002c03c04c07406407408407406407404c03c02c000a00e01201c01801c02001c01801c012) [16],
  scaledWave (C/841) (unpackPolys 58 7 0x46011802a00b001200580030010013002c01f0054027006c02b007402b006c027005401f002c0130010003005801200b002a) [35],
  scaledWave (C/900) (unpackPolys 60 5 0x20060200c0381604810048160380c020060200901c090340f05c130441305c0f0340901c09) [11],
  scaledWave (C/961) (unpackPolys 62 6 0x200200200200200200200200200200200200200200200200200200200200200200200200200200200200200203d) [30]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 31)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 31 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 30 PartitionWaveCap30.C C (by decide) _ _ PartitionWaveCap30.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 31 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 31 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 31=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 31 (m-1)*Q 31 (m+1)<Q 31 m^2 := by
  exact PartitionWave.above 30 31 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap31

namespace PartitionWaveCap32
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 142803039524941156335905285321916641287341308455905184972800000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [83481300663114973747516295524001428458662774206706032840585380720852288, 58426961456361442678619236551556399791065187117235285343629154810192040, 13886608344535652765967585077747528926050711023813072080442658068230560, 1686974091014837877645201500184839006069504594399366984319657674900796, 125703772690095063798868828684834689986202717179355492802085794827840, 6363745039135697599417730762989834022285943385258757055596897744808, 233493175113222626235650185417269193507363272718575363305302875000, 6489067752203409177739325030371521074909272306491595747102445625, 140990377531414582213408173632815553094318377426799947403420000, 2452067988406100581952083531168599864703739210723096812743500, 34755429710031800942453595783546440961368250704952242795280, 407114241121918779221672608858489553786440465147444127142, 3984249983196297414232274253947956003850131648896712800, 32855679459933330776684552704933114703985972790026300, 229806846725977883746572824967871969782837555409800, 1370090359162644220761822032189566286183942491551, 6987015872832898977396247772568341299407974400, 30545261068581380920969460501542826933644800, 114581535233025007522409541857662071513600, 368695407542218032236686393476443785920, 1015997516668710968676212990058117120, 2390254775672337722807148854707200, 4777933711316908904803039798800, 8059343719888819092363687630, 11362972132721628415339200, 13217110978721213812248, 12455040768347026080, 9265480995324092, 5234654335680, 2109712440, 540144, 66]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 405076576149193575556219985616796875 [[39677719138617741742968628203892800,6279064370972603925375615199382280,372162243695262462723310186250016,11741061623344797411180782615500,228829423049902175956387732800,2986525672740564652059715080,27390776670591399863133336,181809051576018795631989,888128232843663583200,3214314729524198300,8594556732569808,16746375884238,23101958880,21367500,11880,3],[-39677719138617741742968628203892800,-6279064370972603925375615199382280,-372162243695262462723310186250016,-11741061623344797411180782615500,-228829423049902175956387732800,-2986525672740564652059715080,-27390776670591399863133336,-181809051576018795631989,-888128232843663583200,-3214314729524198300,-8594556732569808,-16746375884238,-23101958880,-21367500,-11880,-3]] [39677719138617741742968628203892800,6279064370972603925375615199382280,372162243695262462723310186250016,11741061623344797411180782615500,228829423049902175956387732800,2986525672740564652059715080,27390776670591399863133336,181809051576018795631989,888128232843663583200,3214314729524198300,8594556732569808,16746375884238,23101958880,21367500,11880,3],
  scaledWave (C/275487825172829552640000) [[21529537407189129659616,1503949655161519489308,38744957543972644800,510366206377147560,3907276659982080,18390598586976,53953764480,96103920,95040,40],[-7510010594549131095317,-567220829005357488654,-15506035188121889400,-214261246118177940,-1707253556249010,-8315373354288,-25133391360,-45961080,-46530,-20],[-14019526812639998564299,-936728826156162000654,-23238922355850755400,-296104960258969620,-2200023103733070,-10075225232688,-28820373120,-50142840,-48510,-20]] [21529537407189129659616,1503949655161519489308,38744957543972644800,510366206377147560,3907276659982080,18390598586976,53953764480,96103920,95040,40],
  scaledWave (C/1309188495192883200) [[48605302068381696,2366446726201600,41205685264128,350464537248,1620622080,4154976,5544,3],[16558132343548904,614031332745600,8116308440856,51067779840,165448920,266112,168],[-48605302068381696,-2366446726201600,-41205685264128,-350464537248,-1620622080,-4154976,-5544,-3],[-16558132343548904,-614031332745600,-8116308440856,-51067779840,-165448920,-266112,-168]] [48605302068381696,2366446726201600,41205685264128,350464537248,1620622080,4154976,5544,3],
  scaledWave (C/253125000000000) [[8868020794857,237378970810,2184385590,8998544,17010,12],[131284048896,1888977792,7907328,9984],[2474755118007,104500524538,1280367306,6527504,14670,12],[-4716895865373,-150115733242,-1586376126,-7356176,-15450,-12],[-6757164096387,-193652739898,-1886284098,-8179856,-16230,-12]] [8868020794857,237378970810,2184385590,8998544,17010,12],
  scaledWave (C/5224277606400) [[29232767520,417392580,1742400,2200],[87691689811,1837491810,12319560,32780,30],[58458922291,1420099230,10577160,30580,30],[-29232767520,-417392580,-1742400,-2200],[-87691689811,-1837491810,-12319560,-32780,-30],[-58458922291,-1420099230,-10577160,-30580,-30]] [87691689811,1837491810,12319560,32780,30],
  scaledWave (C/1660262688) [[31023152,424353,1680,2],[-1895503,-16122,-30],[1073952,4068],[1746607,15558,30],[19074016,322977,1488,2],[-24746414,-369081,-1572,-2],[-26275810,-381753,-1596,-2]] [31023152,424353,1680,2],
  scaledWave (C/603979776) [[12000384,184848,792,1],[2492848,23712,48],[2921920,25344,48],[3354544,26976,48],[-12000384,-184848,-792,-1],[-2492848,-23712,-48],[-2921920,-25344,-48],[-3354544,-26976,-48]] [12000384,184848,792,1],
  scaledWave (C/12754584) [[129141,1092,2],[1158,12],[5178,12],[-110133,-1020,-2],[120185,1052,2],[117119,1048,2],[-19008,-72],[-121343,-1064,-2],[-122297,-1060,-2]] [129141,1092,2],
  scaledWave (C/72000000) [[-225425,-2730,-6],[101376,384],[456689,3606,6],[1125723,9750,18],[995835,9258,18],[225425,2730,6],[-101376,-384],[-456689,-3606,-6],[-1125723,-9750,-18],[-995835,-9258,-18]] [1125723,9750,18],
  scaledWave (C/644204) [[5280,20],[-237,-2],[-243,-2],[-381,-2],[-189,-2],[-657,-2],[-399,-2],[-867,-2],[-675,-2],[-813,-2],[-819,-2]] [5280,20],
  scaledWave (C/248832) [[528,2],[-773,-3],[258,1],[38],[-270,-1],[811,3],[-528,-2],[773,3],[-258,-1],[-38],[270,1],[-811,-3]] [811,3],
  scaledWave (C/114244) [[633,2],[-513,-2],[-523,-2],[-533,-2],[-543,-2],[423,2],[693,2],[-443,-2],[583,2],[],[473,2],[-613,-2],[363,2]] [693,2],
  scaledWave (C/76832) [[-304,-1],[-571,-2],[-1056,-4],[-485,-2],[-224,-1],[-142,-1],[386,1],[304,1],[571,2],[1056,4],[485,2],[224,1],[142,1],[-386,-1]] [1056,4],
  scaledWave (C/202500) [[-2016,-8],[-1545,-6],[1120,4],[441,2],[3649,14],[1024,4],[3168,12],[1088,4],[3743,14],[615,2],[992,4],[-1623,-6],[-2208,-8],[-4184,-16],[-4264,-16]] [4264,16],
  scaledWave (C/16384) [[264,1],[],[32],[32],[24],[32],[32],[],[-264,-1],[],[-32],[-32],[-24],[-32],[-32],[]] [264,1],
  scaledWave (C/289) (unpackPolys 19 2 0x800000003) [1],
  scaledWave (C/1944) (unpackPolys 34 3 0x2080618c28a306180821c4107) [3],
  scaledWave (C/361) (unpackPolys 31 2 0x880ccc8880cc803) [1],
  scaledWave (C/800) (unpackPolys 36 2 0x2320c8c8232308c8c3) [1],
  scaledWave (C/441) (unpackPolys 35 3 0x18420802003143010810018145) [2],
  scaledWave (C/484) (unpackPolys 42 2 0x22232232220ccc8cc8ccc) [1],
  scaledWave (C/529) (unpackPolys 43 4 0x404040405040080403002050900504050505050302) [4],
  scaledWave (C/288) (unpackPolys 46 3 0x2082104104102082018618a28a28a18618) [2],
  scaledWave (C/125) (unpackPolys 47 3 0x184104108108208104000c31451431430c3) [2],
  scaledWave (C/676) (unpackPolys 50 6 0x1701300300008048058078098078078098078058048008000301301701f02701f01f02701f) [19],
  scaledWave (C/81) (unpackPolys 53 3 0xe38e28a18610420830c30c308204100c31451c7) [3],
  scaledWave (C/392) (unpackPolys 54 6 0x17019023023025023023019017011007000180400580600880880900880880600580400180007011) [18],
  scaledWave (C/841) (unpackPolys 57 7 0x6400a00005403300ac041011404100fc04900bc03500ac01b003c011004000e006802a00d002e012003e0100044010002a) [36],
  scaledWave (C/900) (unpackPolys 58 6 0x3003002802a02001e0120080002404c07c0840ac0a40c40c40a40ac08407c04c024000801201e02002a028) [24],
  scaledWave (C/961) (unpackPolys 61 5 0xf0380d0300b02809020070180501003008010003014070240b0340f04413054170641b0741f) [15],
  scaledWave (C/64) (unpackPolys 34 2 0x800000003) [1]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 32)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 32 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 31 PartitionWaveCap31.C C (by decide) _ _ PartitionWaveCap31.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 32 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 32 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 32 (m-1)*Q 32 (m+1)<Q 32 m^2 := by
  exact PartitionWave.above 31 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap32

namespace PartitionWaveCap33
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 269178017382933082046928026620399992160986872787043037466329088000000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [156649211846088365316619597058234776414257392234067392802042118152791927192447, 109716521750268238809388383237901892644434411144806545080264757167907835030400, 26158239772939227985252599752880678205784216050582472368997125870861048261200, 3182250066746441441544656957132792424879510922939404918401304446384767853760, 237139309646934673278012228027846288994229765573403070053112303879923462840, 11997793621804801746942310286755323334701073446876548435211713040443287680, 439885198633375379350201000185699743191569934893319136200385298187500000, 12219559664576602376128746065315971557314883814177454695752662317050000, 265556075005316971088119837799098220858405861442697956316970935818750, 4623930250636178053526538944536528653511423334362469568853192680000, 65698273204236969461534048748879698321361242246718399099542055000, 772607393825727140177335821124272539504005265662453935567498720, 7604649074939796334573156644718815082399884365183162930197020, 63203118641163227698013258108872650779249768143715335368000, 446611502262690701416162969663457666698645457872735821000, 2697446299986394590629281858656268720773145938884814960, 13979969749890923740059861522160614894972207896179200, 62337479107046556282991930258894264375449151488000, 239516326928683008590975190572518703804924352000, 793272707460991749513318648252700089271219200, 2262891732393270034391247244319250270934080, 5548411569036593177755334274313611072000, 11652999960663709867545581193450876000, 20857172158192541708129603243032800, 31588205169379847077267317839700, 40087947223321015526025598080, 42068035353357951322215600, 35840391065125723581120, 24152114482995659160, 12382823129846400, 4536573130320, 1057462560, 117810]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 23861035718068247568139138252757419921875 [[1311055674299563969719805905801643995,207500684977118453550615941993761152,11998488739420802370401154455770512,364888161754738928445580134232000,6807737922246448065064673487000,84673913802766081948815792768,737792555273822699260882272,4642086936539338158519504,21458647750530680954550,73395522456010314560,185268744733448376,340507407528288,442768386060,385788480,201960,48],[-1311055674299563969719805905801643995,-207500684977118453550615941993761152,-11998488739420802370401154455770512,-364888161754738928445580134232000,-6807737922246448065064673487000,-84673913802766081948815792768,-737792555273822699260882272,-4642086936539338158519504,-21458647750530680954550,-73395522456010314560,-185268744733448376,-340507407528288,-442768386060,-385788480,-201960,-48]] [1311055674299563969719805905801643995,207500684977118453550615941993761152,11998488739420802370401154455770512,364888161754738928445580134232000,6807737922246448065064673487000,84673913802766081948815792768,737792555273822699260882272,4642086936539338158519504,21458647750530680954550,73395522456010314560,185268744733448376,340507407528288,442768386060,385788480,201960,48],
  scaledWave (C/600012483226422765649920000) [[45576006270621177095500868,3512791504974198940047324,100874840757437622397500,1501086365209409152680,13224626889469079040,73538878741197408,265079343395328,617918027760,898512120,740520,264],[-15615493504157568833031991,-1294707571271557842717780,-39400401497031333955350,-615038664828626421240,-5642485935059879730,-32492707638763680,-120765261517824,-289253123280,-430928190,-363000,-132],[-29960512766463608262468877,-2218083933702641097329544,-61474439260406288442150,-886047700380782731440,-7582140954409199310,-41046171102433728,-144314081877504,-328664904480,-467583930,-377520,-132]] [45576006270621177095500868,3512791504974198940047324,100874840757437622397500,1501086365209409152680,13224626889469079040,73538878741197408,265079343395328,617918027760,898512120,740520,264],
  scaledWave (C/2618376990385766400) [[95388400901064592,4185845792289280,65904567675408,508247442528,2135941710,4986576,6069,3],[46222556879962208,2445784507622575,44090399851344,378504997773,1739418240,4385745,5712,3],[-95388400901064592,-4185845792289280,-65904567675408,-508247442528,-2135941710,-4986576,-6069,-3],[-46222556879962208,-2445784507622575,-44090399851344,-378504997773,-1739418240,-4385745,-5712,-3]] [95388400901064592,4185845792289280,65904567675408,508247442528,2135941710,4986576,6069,3],
  scaledWave (C/1265625000000000) [[44981256709149,1206001458050,11078139150,45467920,85530,60],[-3446792190186,-81847875840,-595820700,-1685760,-1620],[1459431168144,31038020640,206392320,538560,480],[-7872074140506,-139129687560,-817774740,-1949520,-1620],[-35121821546601,-1016061915290,-9870936030,-42371200,-82770,-60]] [44981256709149,1206001458050,11078139150,45467920,85530,60],
  scaledWave (C/10448555212800) [[36099979740,474891780,1851300,2200],[117715800961,2242959180,13942170,34760,30],[81615821221,1768067400,12090870,32560,30],[-36099979740,-474891780,-1851300,-2200],[-117715800961,-2242959180,-13942170,-34760,-30],[-81615821221,-1768067400,-12090870,-32560,-30]] [117715800961,2242959180,13942170,34760,30],
  scaledWave (C/11621838816) [[231465087,3098361,12006,14],[-22211468,-198984,-384],[18791287,144126,246],[-11974723,-97614,-174],[15357967,131886,246],[-31434308,-231864,-384],[-199993842,-2845911,-11556,-14]] [231465087,3098361,12006,14],
  scaledWave (C/1207959552) [[15271056,213360,846,1],[14101229,208215,843,1],[13956064,206532,840,1],[14728419,208311,837,1],[-15271056,-213360,-846,-1],[-14101229,-208215,-843,-1],[-13956064,-206532,-840,-1],[-14728419,-208311,-837,-1]] [15271056,213360,846,1],
  scaledWave (C/38263752) [[184911,1296,2],[121445,1076,2],[126419,1072,2],[-272208,-2244,-4],[154469,1172,2],[147251,1168,2],[87297,948,2],[-275914,-2248,-4],[-273670,-2240,-4]] [275914,2248,4],
  scaledWave (C/72000000) [[-249185,-2826,-6],[-633394,-6144,-12],[26928,96],[963262,7320,12],[552125,3906,6],[249185,2826,6],[633394,6144,12],[-26928,-96],[-963262,-7320,-12],[-552125,-3906,-6]] [963262,7320,12],
  scaledWave (C/127552392) [[3975224,33660,60],[48217,-1620,-6],[36679,-1656,-6],[-142007,-2484,-6],[202585,-1332,-6],[-562847,-4140,-6],[-128633,-2592,-6],[-938489,-5400,-6],[-636809,-4248,-6],[-922631,-5076,-6],[-931289,-5112,-6]] [3975224,33660,60],
  scaledWave (C/248832) [[316,1],[-571,-2],[551,2],[-245,-1],[235,1],[326,1],[-316,-1],[571,2],[-551,-2],[245,1],[-235,-1],[-326,-1]] [571,2],
  scaledWave (C/114244) [[1148,4],[-6],[-12],[-545,-2],[-549,-2],[-541,-2],[581,2],[573,2],[577,2],[-12],[-6],[-1096,-4],[-112]] [1148,4],
  scaledWave (C/76832) [[251,1],[-76],[-621,-2],[-561,-2],[-501,-2],[76],[310,1],[-251,-1],[76],[621,2],[561,2],[501,2],[-76],[-310,-1]] [621,2],
  scaledWave (C/202500) [[-2256,-8],[-3264,-12],[-1563,-6],[-1551,-6],[781,2],[-341,-2],[1815,6],[1803,6],[3468,12],[2232,8],[2597,10],[1449,6],[-240],[-1917,-6],[-3013,-10]] [3468,12],
  scaledWave (C/32768) (unpackPolys 48 10 0x29e80000abc000029f80000a400000288800009e40000269800009e8000039ec0000ebd000039fc0000e410000388c0000de50000369c0000de9) [350,1],
  scaledWave (C/4913) (unpackPolys 34 6 0x2002002002002002002002002002002002002002002002021) [16],
  scaledWave (C/1944) (unpackPolys 34 3 0x4107082018630a28c18602087) [3],
  scaledWave (C/361) (unpackPolys 26 3 0x20801400820c0000003) [2],
  scaledWave (C/800) (unpackPolys 32 3 0xc01030850020801420c4003) [2],
  scaledWave (C/441) (unpackPolys 40 3 0x841020c30c30c3084102018628618) [2],
  scaledWave (C/968) (unpackPolys 42 2 0x22232232220ccc8cc8ccc) [1],
  scaledWave (C/529) (unpackPolys 36 3 0x104000104018028a20a20a28018) [2],
  scaledWave (C/288) (unpackPolys 40 2 0x22222222003333333300) [1],
  scaledWave (C/125) (unpackPolys 40 3 0x104104104104000180c31430c0600) [2],
  scaledWave (C/676) (unpackPolys 50 5 0x40180801c0d02c0b034070200601000240d0440f06c1705c1b03c1103409) [13],
  scaledWave (C/243) (unpackPolys 54 5 0xb0140500802020080380e0380e0380e02008008020140502c0b0440b0440b0440b) [8],
  scaledWave (C/392) (unpackPolys 56 6 0x2301d01f01701300d00500400c01201601e01c02202201c01e01601200c00400500d01301701f01d023) [17],
  scaledWave (C/841) (unpackPolys 58 7 0x3b00d4057012406d012405700d403b007c0170040006008003200f803a012804c013004a00e803e00c80200018010005c01f) [54],
  scaledWave (C/900) (unpackPolys 58 7 0x2200380001e011805201c80860238096025808e0218072014804600780003802200a00380108046012804a011804200e0028) [37],
  scaledWave (C/961) (unpackPolys 62 7 0x50014003200d001800700020020011002401f0054029007402f0084031008402f0074029005401f00240110020002007001800d0032) [40],
  scaledWave (C/128) (unpackPolys 64 2 0x22222222222222223333333333333333) [1],
  scaledWave (C/1089) (unpackPolys 66 6 0x3003004003003004003003004003014004003003004003003004003003004014003004003003004003003004003003029) [20]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 33)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 33 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 32 PartitionWaveCap32.C C (by decide) _ _ PartitionWaveCap32.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 33 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 33 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 33 (m-1)*Q 33 (m+1)<Q 33 m^2 := by
  exact PartitionWave.above 32 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap33

namespace PartitionWaveCap34
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 18304105182039449579191105810187199466947107349518926547710377984000000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [10627909908955931006487107513359751209200017290751714137494463217402148728857775, 7432887222698314196855233608183509820692529047565338473254328795276743980752190, 1777069758104788257956047216622002278676320047497830776324107008875127296196000, 216512496137346894586899193885361830279249411314409561237469928722453798839200, 16138107672057063766159859906879841681536959327439252111294067045488295315600, 816095777571358788415670472748905795952470696246866808367594704189994599792, 29900662355000467123991823236976979512995882191953725043368272597027500000, 830209864230117449852376256687964157030639749817642559874401573764000000, 18043243890962418429971791095397341282032002839369529494157272367500000, 314453437951722911673821903128774600892797361752909149667916293637500, 4476722681903014832404326477884393885670230893194804662234683278000, 52821349450592604135650733184914315317800785031282436298179722800, 522475898633702513917182188595750914384273235847730310365075400, 4371870833855022902983983895767392904850895330210067596276280, 31169323834434896886431628990389845802877529673900866350000, 190405776136433686006829444812566676674897506785492434000, 1000866180008199629339438823229386564745745797321620750, 4540967242119721758461088631055203391434528907289600, 17817815992496443219656546257718873688005223680000, 60519557943062285897598542862591686109370752000, 177917411930885003631764184394495104739872000, 452162211069000794219988096377702731651200, 991009765971975961570680453871655280000, 1866104951875305663034379881011816000, 3002870050737372199041666946938000, 4099025117620121838004257233832, 4699437617564789506132572000, 4464606739474485714325600, 3450280919443152286800, 2112887432377980720, 986080899804000, 329362202400, 70096950, 7140]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 1403590336356955739302302250162201171875 [[1481780656325927879962318874752045695099,233679170566688560486770110634364593750,13747089232069224182557818103707540000,430736576804501216488460451776084000,8363480634157751421597755164123600,109287889825689066994625523582000,1010391907770577883751730639200,6820619033299221296892345600,34274351738107112729217120,129519985972990660547500,368856392562553266800,786836863269016560,1237109462178408,1390256175000,1056006000,485520,102],[-1481780656325927879962318874752045695099,-233679170566688560486770110634364593750,-13747089232069224182557818103707540000,-430736576804501216488460451776084000,-8363480634157751421597755164123600,-109287889825689066994625523582000,-1010391907770577883751730639200,-6820619033299221296892345600,-34274351738107112729217120,-129519985972990660547500,-368856392562553266800,-786836863269016560,-1237109462178408,-1390256175000,-1056006000,-485520,-102]] [1481780656325927879962318874752045695099,233679170566688560486770110634364593750,13747089232069224182557818103707540000,430736576804501216488460451776084000,8363480634157751421597755164123600,109287889825689066994625523582000,1010391907770577883751730639200,6820619033299221296892345600,34274351738107112729217120,129519985972990660547500,368856392562553266800,786836863269016560,1237109462178408,1390256175000,1056006000,485520,102],
  scaledWave (C/600012483226422765649920000) [[46989551687908441199713489,3381578219231714692486912,90334441561314139917750,1249089454545598168800,10223247786098146470,52819899819914304,176953244359584,383507572800,518679810,397760,132],[-16751281809447275397081390,-1022665800025419054521324,-23122163876653839690000,-268143887135957085000,-1811535383115357900,-7537403738053728,-19574367120000,-30895854000,-27096300,-10120],[-30238269878461165802632099,-2358912419206295637965588,-67212277684660300227750,-980945567409641083800,-8411712402982788570,-45282496081860576,-157378877239584,-352611718800,-491583510,-387640,-132]] [46989551687908441199713489,3381578219231714692486912,90334441561314139917750,1249089454545598168800,10223247786098146470,52819899819914304,176953244359584,383507572800,518679810,397760,132],
  scaledWave (C/5236753980771532800) [[161666688760779168,6343477283048080,91336637502432,652298798928,2558768940,5605614,6426,3],[84181002656886757,3877270589488975,62964642649923,495662915853,2111174835,4968369,6069,3],[-161666688760779168,-6343477283048080,-91336637502432,-652298798928,-2558768940,-5605614,-6426,-3],[-84181002656886757,-3877270589488975,-62964642649923,-495662915853,-2111174835,-4968369,-6069,-3]] [161666688760779168,6343477283048080,91336637502432,652298798928,2558768940,5605614,6426,3],
  scaledWave (C/1265625000000000) [[44402026832100,1142007415360,10060974000,39594800,71400,48],[-4181135003157,-155830895290,-1718945550,-7933520,-16170,-12],[-4813648673799,-174390413890,-1866031650,-8365280,-16590,-12],[-16026681733251,-379995638890,-3103729650,-11364080,-19110,-12],[-19380561421893,-431790467290,-3372267150,-11931920,-19530,-12]] [44402026832100,1142007415360,10060974000,39594800,71400,48],
  scaledWave (C/10448555212800) [[53308138167,921972480,5293050,12320,10],[90106823234,1639760500,9836400,23800,20],[36798685067,717788020,4543350,11480,10],[-53308138167,-921972480,-5293050,-12320,-10],[-90106823234,-1639760500,-9836400,-23800,-20],[-36798685067,-717788020,-4543350,-11480,-10]] [90106823234,1639760500,9836400,23800,20],
  scaledWave (C/11621838816) [[223223175,2874480,10710,12],[-17430650,-318945,-1500,-2],[-666560,-202785,-1320,-2],[-33141725,-460335,-1770,-2],[-35423100,-478185,-1800,-2],[-73967265,-756135,-2250,-2],[-62593875,-658095,-2070,-2]] [223223175,2874480,10710,12],
  scaledWave (C/1207959552) [[4730832,33912,54],[3670542,30348,54],[17596312,236772,894,1],[17429553,234987,891,1],[-4730832,-33912,-54],[-3670542,-30348,-54],[-17596312,-236772,-894,-1],[-17429553,-234987,-891,-1]] [17596312,236772,894,1],
  scaledWave (C/38263752) [[321258,2424,4],[-24672,-96],[177011,1264,2],[-188277,-1308,-2],[57120,192],[118067,1072,2],[-132981,-1116,-2],[-32448,-96],[-295078,-2336,-4]] [321258,2424,4],
  scaledWave (C/72000000) [[3948],[-356153,-3234,-6],[-383117,-3318,-6],[533057,3822,6],[556073,3906,6],[-3948],[356153,3234,6],[383117,3318,6],[-533057,-3822,-6],[-556073,-3906,-6]] [556073,3906,6],
  scaledWave (C/127552392) [[2177791,17508,30],[1665416,13848,24],[1259007,10560,18],[778768,6852,12],[762257,4704,6],[46410,156],[-87527,-2436,-6],[-950128,-7428,-12],[-1348257,-10860,-18],[-1922456,-14712,-24],[-2381281,-18192,-30]] [2381281,18192,30],
  scaledWave (C/248832) [[585,2],[-313,-1],[303,1],[292,1],[-282,-1],[605,2],[-585,-2],[313,1],[-303,-1],[-292,-1],[282,1],[-605,-2]] [605,2],
  scaledWave (C/114244) [[681,2],[-12],[12],[509,2],[-573,-2],[-535,-2],[-6],[24],[1190,4],[-24],[6],[-655,-2],[-617,-2]] [1190,4],
  scaledWave (C/76832) (unpackPolys 40 10 0x2ac80000dd7000039640000e4f00003b4400009f40004600003acc00009d6000029600000a4e00002b400000df500047) [360,1],
  scaledWave (C/202500) [[-1188,-4],[-919,-2],[-2372,-8],[-2388,-8],[-271,-2],[-1192,-4],[-285,-2],[-313,-2],[3265,10],[1176,4],[2380,8],[1204,4],[2685,10],[-877,-2],[-905,-2]] [3265,10],
  scaledWave (C/32768) [[-284,-1],[-315,-1],[-8],[-8],[280,1],[311,1],[596,2],[594,2],[284,1],[315,1],[8],[8],[-280,-1],[-311,-1],[-596,-2],[-594,-2]] [596,2],
  scaledWave (C/334084) [[9520,32],[-55,-2],[-127,-2],[141,-2],[273,-2],[-819,-2],[197,-2],[-555,-2],[-151,-2],[-1039,-2],[-635,-2],[-1387,-2],[-371,-2],[-1463,-2],[-1331,-2],[-1063,-2],[-1135,-2]] [9520,32],
  scaledWave (C/1944) (unpackPolys 30 3 0x40184020c0828083018405) [2],
  scaledWave (C/361) (unpackPolys 25 2 0x883320000003) [1],
  scaledWave (C/800) (unpackPolys 40 3 0x820821430c20840c30c31020830c5) [2],
  scaledWave (C/441) (unpackPolys 33 3 0x4200286030104200050c3010) [2],
  scaledWave (C/968) (unpackPolys 36 3 0x80403103010083018085080603) [2],
  scaledWave (C/529) (unpackPolys 45 2 0x88c8c88883333232332233) [1],
  scaledWave (C/288) (unpackPolys 32 2 0x2202200033033000) [1],
  scaledWave (C/125) (unpackPolys 33 2 0x2220800030ccc000) [1],
  scaledWave (C/676) (unpackPolys 48 5 0x280a03010030100300a028020000302c0b03411034110340b02c0300002) [8],
  scaledWave (C/243) (unpackPolys 53 4 0x2060408060a080c0a080604020030507090b0d090b0709050703) [6],
  scaledWave (C/392) (unpackPolys 56 5 0x440700c020181004816070180601c05812040060080301c1104c17074190641d05c13) [14],
  scaledWave (C/841) (unpackPolys 57 7 0x96020809601c806e008801a006002001b0070025008002500a8027007401d0054011002000011008c02b00ec03b013c055) [42],
  scaledWave (C/900) (unpackPolys 60 7 0xfc04b014c0590184059014c04b00fc031006c009002001a00c003e012805201600600160052012803e00c001a0020009006c031) [48],
  scaledWave (C/961) (unpackPolys 61 7 0x6400f00007c03300cc053012c04f015405300fc04d00d402b00940190010005006002400a8034013003e0148054013804a0148032) [42],
  scaledWave (C/128) (unpackPolys 60 4 0x80806060404020200030305050707090907070505030300020204040606) [4],
  scaledWave (C/1089) (unpackPolys 63 5 0x280b0300a02c0c0280b0300a02c01006000803000401800200c170541905c15064170541905c15) [12],
  scaledWave (C/1156) (unpackPolys 68 6 0x3002003002003002003002003002003002003002003002020002003002003002003002003002003002003002003002003021) [16]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 34)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 34 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 33 PartitionWaveCap33.C C (by decide) _ _ PartitionWaveCap33.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 34 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 34 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 34 (m-1)*Q 34 (m+1)<Q 34 m^2 := by
  exact PartitionWave.above 33 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap34

namespace PartitionWaveCap35
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 1281287362742761470543377406713103962686297514466324858339726458880000000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [744087252208175572037676379829085959469136938631704915706549781527009287295707305, 518456923380255979022345042865284767520057590514314679296895697072427264712279700, 124247155318761800344733094028545036313142790444731996139335293655652926881352190, 15161299422169349765212742057191968519440761050833379943249996910588085039576000, 1130493720221683300675861520122919164092968630413175917040992204618557321711600, 57148187866789724240652074650178269803798011179456250344479069259676597868960, 2092534907466663791603791428838053061698334410090210079692070254182806533264, 58071475737113650817562941125574008032980841352682443021244205399120000000, 1262012663776796530119730588808392571690765932498763210223378123974625000, 22008440748419476394394371881133489683898874153159833784703073087625000, 313829188965062358529794157377649328849319390407224074604709375307500, 3713299066090374023097217909587776415101368871547857290431023124000, 36885060117193030715632147911934720063323012037922756570974531800, 310458752254442760288850553399177675818296712277857975734056400, 2230709817383403529484121898537781024205834813644846235968040, 13763204609899568288126671681845930695870188876831031820000, 73251276245256574906955420286116708606161957886020694250, 337452374102285714145470934224446016184169198280448000, 1348780264384067927195260067613010479324609306854400, 4683875514370503740828708370203512088382101760000, 14138158248858340818199205524861582197456115200, 37073903741918230898093192310173512172256000, 84323319867540253601476498682652161059200, 165901817687559987783078596780538480000, 281208339212274308690151569592228000, 408361014492824266414786799714160, 504208808893672270721878301064, 523991909021896252237608000, 452133365134463916556400, 317932518238511853600, 177455607622572048, 75603766392000, 23086636650, 4498200, 420]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 49125661772493450875580578755677041015625 [[3037237454670756273115015583517873757599,482221166947948047171089302368591487500,27821480614816022210201032128702731250,844256190523929237506484620309736000,15761641830386302805020568807923600,197115479511307731609273160668000,1738524318134304313922425225200,11169822883399094737965542400,53328715246948957387692120,191207955262477087935000,516098860428121642100,1042521411109782240,1551024845778408,1648365390000,1183455000,514080,102],[-3037237454670756273115015583517873757599,-482221166947948047171089302368591487500,-27821480614816022210201032128702731250,-844256190523929237506484620309736000,-15761641830386302805020568807923600,-197115479511307731609273160668000,-1738524318134304313922425225200,-11169822883399094737965542400,-53328715246948957387692120,-191207955262477087935000,-516098860428121642100,-1042521411109782240,-1551024845778408,-1648365390000,-1183455000,-514080,-102]] [3037237454670756273115015583517873757599,482221166947948047171089302368591487500,27821480614816022210201032128702731250,844256190523929237506484620309736000,15761641830386302805020568807923600,197115479511307731609273160668000,1738524318134304313922425225200,11169822883399094737965542400,53328715246948957387692120,191207955262477087935000,516098860428121642100,1042521411109782240,1551024845778408,1648365390000,1183455000,514080,102],
  scaledWave (C/600012483226422765649920000) [[47760095484863364902514586,3307704537081652933995000,84871694955473473558500,1126161506607648310800,8839576768033349580,43779155058555840,140529968173056,291706984800,377710740,277200,88],[-16401832736055375407609573,-1225893997337750878549412,-33345039522342277793250,-463879089785386116600,-3788460050612167590,-19413047320549344,-64197721962528,-136815003600,-181370970,-135960,-44],[-31358262748807989494905013,-2081810539743902055445588,-51526655433131195765250,-662282416822262194200,-5051116717421181990,-24366107738006496,-76332246210528,-154891981200,-196339770,-141240,-44]] [47760095484863364902514586,3307704537081652933995000,84871694955473473558500,1126161506607648310800,8839576768033349580,43779155058555840,140529968173056,291706984800,377710740,277200,88],
  scaledWave (C/5236753980771532800) [[177310565066930400,7065765360063760,101602347015960,717547042128,2765202300,5923134,6615,3],[56623774821774957,1718520310018890,18774451217403,98200601100,265472235,357210,189],[-177310565066930400,-7065765360063760,-101602347015960,-717547042128,-2765202300,-5923134,-6615,-3],[-56623774821774957,-1718520310018890,-18774451217403,-98200601100,-265472235,-357210,-189]] [177310565066930400,7065765360063760,101602347015960,717547042128,2765202300,5923134,6615,3],
  scaledWave (C/930234375000000000) [[42537202397638910,1395191713406400,15943003811280,85590162000,234626700,317520,168],[-2725928809216850,-152424682556622,-2318927827545,-15086845200,-47722080,-72324,-42],[-3107249388395795,-173158283195604,-2570633671095,-16278721200,-50143170,-74088,-42],[-16113882399670775,-489495880704096,-5203628581095,-26066275200,-66812970,-84672,-42],[-20590141800355490,-580112866950078,-5849813731545,-28158320400,-69948480,-86436,-42]] [42537202397638910,1395191713406400,15943003811280,85590162000,234626700,317520,168],
  scaledWave (C/10448555212800) [[102614772534,1872045000,10909500,25200,20],[90006560067,1392273020,7042350,14280,10],[-12608212467,-479771980,-3867150,-10920,-10],[-102614772534,-1872045000,-10909500,-25200,-20],[-90006560067,-1392273020,-7042350,-14280,-10],[12608212467,479771980,3867150,10920,10]] [102614772534,1872045000,10909500,25200,20],
  scaledWave (C/24405861513600) [[880905952206,16542792000,97700400,226800,180],[-44309213651,-1399106250,-11180100,-32100,-30],[56852272849,-269087850,-7506300,-28500,-30],[-114881603051,-2493537750,-15705300,-37500,-30],[-126512190551,-2649530250,-16272300,-38100,-30],[-352421651651,-5259540150,-25083300,-47100,-30],[-299633566151,-4471989750,-21953100,-43500,-30]] [880905952206,16542792000,97700400,226800,180],
  scaledWave (C/1207959552) [[4691952,33912,54],[38880],[4759992,34128,54],[21000735,265119,945,1],[-4691952,-33912,-54],[-38880],[-4759992,-34128,-54],[-21000735,-265119,-945,-1]] [21000735,265119,945,1],
  scaledWave (C/38263752) [[345738,2520,4],[27840,96],[59232,192],[-157749,-1212,-2],[33888,96],[-26592,-96],[-187989,-1308,-2],[-61728,-192],[-32640,-96]] [345738,2520,4],
  scaledWave (C/72000000) [[1974],[-206374,-1722,-3],[-220591,-1764,-3],[299971,2016,3],[312214,2058,3],[-1974],[206374,1722,3],[220591,1764,3],[-299971,-2016,-3],[-312214,-2058,-3]] [312214,2058,3],
  scaledWave (C/127552392) [[385998,1116],[-354857,-3360,-6],[1605945,11676,18],[534161,3912,6],[1981592,15120,24],[451001,3648,6],[1394265,11004,18],[-619457,-4200,-6],[-317082,-1116],[-2402263,-18492,-30],[-2659303,-19308,-30]] [2659303,19308,30],
  scaledWave (C/248832) [[630,2],[45],[393,1],[90],[-237,-1],[45],[-630,-2],[-45],[-393,-1],[-90],[237,1],[-45]] [630,2],
  scaledWave (C/114244) [[687,2],[-24],[-12],[6],[6],[-12],[-24],[-573,-2],[649,2],[593,2],[-18],[-667,-2],[-611,-2]] [687,2],
  scaledWave (C/307328) [[70],[535,2],[-755,-2],[-625,-2],[-635,-2],[-505,-2],[725,2],[-70],[-535,-2],[755,2],[625,2],[635,2],[505,2],[-725,-2]] [755,2],
  scaledWave (C/607500) [[-136],[-704],[-2339,-6],[-5933,-18],[-1517,-6],[-3712,-12],[-1559,-6],[-3068,-12],[4492,12],[2221,6],[3848,12],[2263,6],[5407,18],[1441,6],[-704]] [5933,18],
  scaledWave (C/32768) [[-308,-1],[-630,-2],[-322,-1],[-281,-1],[-280,-1],[24],[350,1],[349,1],[308,1],[630,2],[322,1],[281,1],[280,1],[-24],[-350,-1],[-349,-1]] [630,2],
  scaledWave (C/334084) [[4496,16],[3881,14],[3264,12],[2985,10],[2908,8],[1809,6],[1796,4],[1101,2],[880],[-159,-2],[-724,-4],[-1971,-6],[-2132,-8],[-3315,-10],[-4296,-12],[-4939,-14],[-5584,-16]] [5584,16],
  scaledWave (C/1944) (unpackPolys 24 3 0x3002004002003005) [2],
  scaledWave (C/361) (unpackPolys 23 2 0x88c00000003) [1],
  scaledWave (C/800) (unpackPolys 30 3 0x2080140082018600800618) [2],
  scaledWave (C/1323) (unpackPolys 39 4 0x40403030903003040404040300309030304040) [4],
  scaledWave (C/968) (unpackPolys 42 3 0x30840c3080418620418a104180c2085) [2],
  scaledWave (C/529) (unpackPolys 39 3 0x10410410410418e280040200051c3) [3],
  scaledWave (C/288) (unpackPolys 28 2 0x2008000300c000) [1],
  scaledWave (C/625) (unpackPolys 45 4 0x20808020020303020020303090090303020020303020) [4],
  scaledWave (C/676) (unpackPolys 44 4 0x60a0c0a06060004050007070b0d0b07070005040006) [6],
  scaledWave (C/243) (unpackPolys 48 4 0x60604060604060604000300703070709070703070030004) [4],
  scaledWave (C/784) (unpackPolys 54 6 0x601601601a02202602402602201a0160160060001c05c05c06c08c09c09409c08c06c05c05c01c0) [19],
  scaledWave (C/841) (unpackPolys 58 7 0x21002c009002000a00c802a00d80420100040010803600a80320028008002400b00840230114033010c035010c0330114023) [34],
  scaledWave (C/900) (unpackPolys 60 7 0x164053012c03f00c401b0024008006803000f804a01480580180058014804a00f80300068008002401b00c403f012c0530164061) [48],
  scaledWave (C/961) (unpackPolys 62 7 0x4b011407b018c07d018c07b011404b00c40290018004009002a0110050016005401a00680150058014004400a8024001000600a4031) [62],
  scaledWave (C/128) (unpackPolys 62 4 0x6020030707090b0b0b0d0b0b0b090707030020606080a0a0a0c0a0a0a0806) [6],
  scaledWave (C/1089) (unpackPolys 66 7 0x50014003c00e8024009800e0038007002401f0074035007c033007c0350074035007c033007c035007401f0024007003800e009802400e803c) [40],
  scaledWave (C/1156) (unpackPolys 68 5 0x4012040120401204012040120401204012040120401104c1104c1104c1104c1104c1104c1104c1104c11) [9],
  scaledWave (C/1225) (unpackPolys 70 6 0x300300300300800300c00300300800300300300c00800300300300300800c00300300300800300300c003008003003003003031) [24]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 35)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 35 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 34 PartitionWaveCap34.C C (by decide) _ _ PartitionWaveCap34.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 35 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 35 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 35 (m-1)*Q 35 (m+1)<Q 35 m^2 := by
  exact PartitionWave.above 34 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap35

namespace PartitionWaveCap36
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 46126345058739412939561586641671742656706710520787694900230152519680000000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [26860981913031918642242928595040944750849172607312452470294132261316379210215889225, 18604194926331935948490428674514149497643279494551822155364255387162329120963593569, 4466751878951853474753797678385982207684294931907836504409178098332316471239736870, 545898749714292112376988360776566547196081376191606173612817392668017731242330410, 40724699993886838557981617468051138745251990018354623360864895475553737806322000, 2058211790264940859493942729411818020967322303978458536234119228159545210500336, 75322040969598993544018630935991257127778558803691045438036683167578611348752, 2089271850943565750971006062722232496196091001345059569871102982187433750000, 45397382635018069017369751989467002497601981639352867404154234062308750000, 792056412395966682239994717921784899422377530992584281985827945891775000, 11309020747720536309755471186595233116285389269807576889385895755897500, 134126707879502378702214774684936679470480671239744852418296603370500, 1337148967478880125365010430231319882225201978531464688210699821000, 11312279690203412618899236422074670127031086611484129009860749080, 81836348201080440695813552719908912142332254752894514643553320, 509359132210914149569079665198904607836487194607219774483096, 2740819911735243326146232150358670586203620706004449841250, 12797556713548251711028739764787548545204595486635621450, 51992533811712392752580748192515011625185054556083200, 184118453521874258173864085590156136449807470566400, 568833838802517369434776722677831914012394304000, 1533241881476640257030701939813993688291880960, 3602310710243798334337595837805648369801600, 7363386634386251375880753161357802172800, 13055771823676495672081978896524010000, 19994135789685313748899185960557376, 26293762130944826894590281696552, 29463461849158699532855395480, 27843414534615208924098000, 21886945431168903044080, 14044729443063281424, 7164994472878704, 2794208744250, 782104890, 139860, 12]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 49125661772493450875580578755677041015625 [[107501326900265769733386719188814759039487,16929438805639164371790719166680205975207,989793232818493021586278230873524906250,30817870118589145082843976678275635750,595948094977721219155249623277470000,7786279660128962931154032255836816,72369721869008678677961115485040,494637154187809751532919943568,2539609479597313746107044560,9919787156757286309340840,29642505239144568796740,67687566161202782236,117106262549620344,150768765004200,139875384600,88326696,33966,6],[-107501326900265769733386719188814759039487,-16929438805639164371790719166680205975207,-989793232818493021586278230873524906250,-30817870118589145082843976678275635750,-595948094977721219155249623277470000,-7786279660128962931154032255836816,-72369721869008678677961115485040,-494637154187809751532919943568,-2539609479597313746107044560,-9919787156757286309340840,-29642505239144568796740,-67687566161202782236,-117106262549620344,-150768765004200,-139875384600,-88326696,-33966,-6]] [107501326900265769733386719188814759039487,16929438805639164371790719166680205975207,989793232818493021586278230873524906250,30817870118589145082843976678275635750,595948094977721219155249623277470000,7786279660128962931154032255836816,72369721869008678677961115485040,494637154187809751532919943568,2539609479597313746107044560,9919787156757286309340840,29642505239144568796740,67687566161202782236,117106262549620344,150768765004200,139875384600,88326696,33966,6],
  scaledWave (C/21600449396151219563397120000) [[1653373943269614401521256298,125143408024269271266726250,3540344223020891186290500,52341012456379228041900,464150900158794590940,2646707698059265500,10046269838027808,25652629738560,43531604820,47052500,29304,8],[-560075085659193189293261767,-45461658160239596893312541,-1360762090260684792793750,-21083567951027725378950,-194578222859641796010,-1148584919163660462,-4494339172391376,-11790403817280,-20498706030,-22647130,-14388,-4],[-1093298857610421212227994531,-79681749864029674373413709,-2179582132760206393496750,-31257444505351502662950,-269572677299152794930,-1498122778895605038,-5551930665636432,-13862225921280,-23032898790,-24405370,-14916,-4]] [1653373943269614401521256298,125143408024269271266726250,3540344223020891186290500,52341012456379228041900,464150900158794590940,2646707698059265500,10046269838027808,25652629738560,43531604820,47052500,29304,8],
  scaledWave (C/7540925732311007232000) [[276121378118821448192,13051439016501312000,223735266517780160,1919040455223360,9294296985120,26557735680,44341080,39960,15],[99413684299508954040,3663902744539165800,49158690948392760,325615692928680,1180861756200,2385867960,2517480,1080],[-276121378118821448192,-13051439016501312000,-223735266517780160,-1919040455223360,-9294296985120,-26557735680,-44341080,-39960,-15],[-99413684299508954040,-3663902744539165800,-49158690948392760,-325615692928680,-1180861756200,-2385867960,-2517480,-1080]] [276121378118821448192,13051439016501312000,223735266517780160,1919040455223360,9294296985120,26557735680,44341080,39960,15],
  scaledWave (C/930234375000000000) [[36952072046769325,1080287727059898,11163556661040,54674514720,137555250,171612,84],[7473706464432179,312401103516012,3931459889175,21925422960,60575970,81144,42],[-2710833841890720,-69214960729824,-572881105440,-2063802720,-3356640,-2016],[-16984658754673175,-524877967763520,-5578779640455,-27672849120,-69806730,-86688,-42],[-24730285914637609,-798595902082566,-8943355804320,-46863285840,-124967850,-164052,-84]] [36952072046769325,1080287727059898,11163556661040,54674514720,137555250,171612,84],
  scaledWave (C/376147987660800) [[5535877119462,138666914790,1140558300,4098740,6660,4],[5580938049905,116588062155,827525530,2608810,3750,2],[45060930443,-22078852635,-313032770,-1489930,-2910,-2],[-5535877119462,-138666914790,-1140558300,-4098740,-6660,-4],[-5580938049905,-116588062155,-827525530,-2608810,-3750,-2],[-45060930443,22078852635,313032770,1489930,2910,2]] [5580938049905,138666914790,1140558300,4098740,6660,4],
  scaledWave (C/24405861513600) [[643363139853,10737326250,57525300,122580,90],[281495042962,5656193280,33806400,77520,60],[175021455971,3243244950,18394500,40380,30],[-34611274080,-423298080,-1438560,-1440],[-147681922871,-2974850730,-17555340,-39540,-30],[-413966279122,-7118539200,-38601600,-82320,-60],[-503620162713,-9120076470,-52130700,-117180,-90]] [643363139853,10737326250,57525300,122580,90],
  scaledWave (C/2415919104) [[5302368,35856,54],[38880],[5374296,36072,54],[25761213,299139,999,1],[-5302368,-35856,-54],[-38880],[-5374296,-36072,-54],[-25761213,-299139,-999,-1]] [25761213,299139,999,1],
  scaledWave (C/4132485216) [[96161742,1175886,3996,4],[11619864,88704,144],[26649504,188064,288],[-41230323,-539991,-1926,-2],[17523144,106848,144],[-10234440,-84960,-144],[-54931419,-635895,-2070,-2],[-29143008,-195552,-288],[-16415064,-103104,-144]] [96161742,1175886,3996,4],
  scaledWave (C/72000000) [[52017,162],[-252559,-1884,-3],[-31968,-96],[328483,2112,3],[55875,162],[-52017,-162],[252559,1884,3],[31968,96],[-328483,-2112,-3],[-55875,-162]] [328483,2112,3],
  scaledWave (C/127552392) [[300462,828],[-1072120,-7836,-12],[-309311,-3252,-6],[804815,4740,6],[1176016,8148,12],[250986,828],[2036216,15312,24],[278783,3084,6],[-95904,-288],[-886175,-4908,-6],[-2483768,-16656,-24]] [2483768,16656,24],
  scaledWave (C/17915904) [[182420,1332,2],[22518,90],[143158,822,1],[59940,180],[-39262,-510,-1],[37422,90],[-182420,-1332,-2],[-22518,-90],[-143158,-822,-1],[-59940,-180],[39262,510,1],[-37422,-90]] [182420,1332,2],
  scaledWave (C/114244) [[711,2],[-42],[-12],[24],[-18],[],[18],[-24],[12],[42],[621,2],[-709,-2],[-623,-2]] [711,2],
  scaledWave (C/307328) [[665,2],[-58],[-697,-2],[],[-635,-2],[58],[667,2],[-665,-2],[58],[697,2],[],[635,2],[-58],[-667,-2]] [697,2],
  scaledWave (C/607500) [[-68],[1427,6],[-2139,-6],[-2369,-6],[-1717,-6],[-2279,-6],[-1627,-6],[-1857,-6],[2569,6],[68],[2347,6],[200],[3996,12],[-200],[1649,6]] [3996,12],
  scaledWave (C/32768) [[-32],[-363,-1],[-354,-1],[-333,-1],[-312,-1],[-303,-1],[32],[52],[32],[363,1],[354,1],[333,1],[312,1],[303,1],[-32],[-52]] [363,1],
  scaledWave (C/334084) [[-2504,-8],[-3375,-10],[1048,4],[-30],[3812,12],[1779,6],[5176,16],[2664,8],[5480,16],[2217,6],[4180,12],[30],[1616,4],[-3285,-10],[-2824,-8],[-7864,-24],[-8120,-24]] [8120,24],
  scaledWave (C/69984) [[666,2],[24],[96],[417,1],[120],[120],[-249,-1],[96],[24],[-666,-2],[-24],[-96],[-417,-1],[-120],[-120],[249,1],[-96],[-24]] [666,2],
  scaledWave (C/361) (unpackPolys 21 2 0x8000000003) [1],
  scaledWave (C/4000) (unpackPolys 34 4 0xa020030b020080020b030020a03009003) [5],
  scaledWave (C/1323) (unpackPolys 33 3 0x830286004200830050c0420) [2],
  scaledWave (C/968) (unpackPolys 34 3 0x4030200c30200c0405010405) [2],
  scaledWave (C/529) (unpackPolys 39 3 0x20c10400a186381820840030c7140) [3],
  scaledWave (C/576) (unpackPolys 28 2 0x2008000300c000) [1],
  scaledWave (C/625) (unpackPolys 35 4 0x800200030020003009000300200030020) [4],
  scaledWave (C/676) (unpackPolys 42 3 0x6186100140800a38e38e28020140106) [3],
  scaledWave (C/243) (unpackPolys 51 3 0x208108104104030c30c50c51450c3018402084) [2],
  scaledWave (C/784) (unpackPolys 54 5 0x120601606016060120380c00800181a078260c82e0c82e0c8260781a0180020300e) [12],
  scaledWave (C/841) (unpackPolys 57 6 0x300700680980980f00a80b0098088078070028000b01d01f02302702d02b03d02702701b01d00d009008) [30],
  scaledWave (C/900) (unpackPolys 58 7 0x1f00440002000f006001d0084025009c02700940210074018003c00800004401f00c403b010c04b013c04f012c04300ec031) [39],
  scaledWave (C/961) (unpackPolys 61 7 0xda02e80c6020807e011803200c004401f008003100b803600dc03400b802c009002200480060000340250114049016405d01a406f) [55],
  scaledWave (C/128) (unpackPolys 62 5 0xb0340f03c1103c0f0340b0240700c00100c040140601c070200701c060140400c01000301c09) [8],
  scaledWave (C/1089) (unpackPolys 65 7 0x6800e00007403500f405701640630194067017405d012404100a402b003c00b002800e00a80280100048017005c01980640188058015803c) [51],
  scaledWave (C/1156) (unpackPolys 66 7 0x48012003800d80280090018004800800004802600c804a014806e01c8092024807201b805201280320098012000080048018009002800d8038) [36],
  scaledWave (C/1225) (unpackPolys 69 6 0x6006807007808006006803804004802803003804001001400c000200400501100f00d00b01301100f01b01902101f01d01b019) [16],
  scaledWave (C/216) (unpackPolys 42 3 0x600002000020000080000600005) [2]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 36)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 36 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 35 PartitionWaveCap35.C C (by decide) _ _ PartitionWaveCap35.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 36 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 36 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 36 (m-1)*Q 36 (m+1)<Q 36 m^2 := by
  exact PartitionWave.above 35 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap36

namespace PartitionWaveCap37
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 187167608366367855715466083101297696926001326587568562199782293561545850880000000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [109576967595790551164573573136697183024997755286660804243656386784148874636761213172168863, 75280194466178116138451238390387772122322438617952695130409595026671275473475003548531466, 18097506509118118680438795760936076166397557780659699550443961208669155708547802712276460, 2215077289277987977320372029308809979695137848797974487014997884843091970284283495391820, 165344894857670161727536254019148457488950273787010478127424272211028536847961715194010, 8355437642124413348521473117212021285977834866649455868232018120818528658555891524704, 305629619800907257641584376252098049365309629175096678906742862944342322512531285216, 8473376882818602503577428335690020418224594480729727660265875417881255181402500000, 184076711071447434632546242712725325498447205199642580813393249435341706861625000, 3212591547482788104398325420402178811818678087627781416286075566179461126850000, 45917200843748173562954547076385265713610953955168897866780739160964320775000, 545662395118519623414354228706065027785351913439535013919044638564978043000, 5456810506391133978398519112679469462121887611700440551445066988247314700, 46369908736425412223231041315373776982113843631446274362560457639707120, 337461136489762046495706503744852115199097451114712546427892561784560, 2116657948926807170147346304497113085108827908646084519183614990992, 11500462570034559085683844757914738837692984450020121953799057918, 54342794186680434500342975530717724152309929574237321515375300, 223993363391052100710890717203652041747168994316560912025600, 807078793055687528221006463415427852705874230708196812800, 2545326944835459344006324114939400392811795730230097920, 7029491851837804441638531517160744626290038255293440, 16994370297478729458160038424353095007814095532800, 35921895980776808170588505611497352042786425600, 66244375883274668249193791981130840847984800, 106236456385471518127413934771180410723264, 147498848239076496412791230748425801616, 176233557445656543116443046818890960, 179776524334118399066604735858920, 154947533184448546115408097120, 111276318232284990306199392, 65339738169932948930208, 30547159606082068950, 10932191668403460, 2811713147880, 462579624, 36556]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 49834495946208758878264330926542705040439453125 [[437249315832127386893530543830156169973997,69754262027833602387039600405369620731518,4018887211523286251486554585466215132932,121706132912430886934474311398210942500,2271985347607621727942106636383675950,28518442147354514356216347644086048,253812747401296222313897931210912,1657149213020418822725880998112,8112877101273585014383683960,30174066716414180229670000,85760120663211033810056,186091111375951067624,305717037908555364,373511244887760,328668753360,196761264,71706,12],[-437249315832127386893530543830156169973997,-69754262027833602387039600405369620731518,-4018887211523286251486554585466215132932,-121706132912430886934474311398210942500,-2271985347607621727942106636383675950,-28518442147354514356216347644086048,-253812747401296222313897931210912,-1657149213020418822725880998112,-8112877101273585014383683960,-30174066716414180229670000,-85760120663211033810056,-186091111375951067624,-305717037908555364,-373511244887760,-328668753360,-196761264,-71706,-12]] [437249315832127386893530543830156169973997,69754262027833602387039600405369620731518,4018887211523286251486554585466215132932,121706132912430886934474311398210942500,2271985347607621727942106636383675950,28518442147354514356216347644086048,253812747401296222313897931210912,1657149213020418822725880998112,8112877101273585014383683960,30174066716414180229670000,85760120663211033810056,186091111375951067624,305717037908555364,373511244887760,328668753360,196761264,71706,12],
  scaledWave (C/64801348188453658690191360000) [[5143372386455218480345002343,366238989810698506156166127,9702513301125646382768750,134122087123796220782850,1111571612425789057290,5923742241342250314,21017721720445296,50179152687840,79642773870,80542110,46948,12],[-1876720803555940993931619725,-114901560726849924398236250,-2614188056894742691404250,-30838306942106588298000,-215647184273668644750,-953045038953153300,-2733431232378000,-5074827648000,-5881928250,-3866500,-1100],[-3266651582899277486413382618,-251337429083848581757929877,-7088325244230903691364500,-103283780181689632484850,-895924428152120412540,-4970697202389097014,-18284290488067296,-45104325039840,-73760845620,-76675610,-45848,-12]] [5143372386455218480345002343,366238989810698506156166127,9702513301125646382768750,134122087123796220782850,1111571612425789057290,5923742241342250314,21017721720445296,50179152687840,79642773870,80542110,46948,12],
  scaledWave (C/15081851464622014464000) [[550261326523969905152,23696454011220256000,370962273443353280,2912380665808320,12936626209920,33961539360,52173240,43320,15],[254666526473761880607,13210389158747634000,236469020386981700,2063853577905840,10012010214570,28353674160,46563300,41040,15],[-550261326523969905152,-23696454011220256000,-370962273443353280,-2912380665808320,-12936626209920,-33961539360,-52173240,-43320,-15],[-254666526473761880607,-13210389158747634000,-236469020386981700,-2063853577905840,-10012010214570,-28353674160,-46563300,-41040,-15]] [550261326523969905152,23696454011220256000,370962273443353280,2912380665808320,12936626209920,33961539360,52173240,43320,15],
  scaledWave (C/930234375000000000) [[33144076800449831,871531786361292,8153237273895,36264375840,82991370,94248,42],[565728041485908,9007601342040,46439069040,95664240,68040],[7660560681970454,331965716432154,4190142845385,23165556960,63061320,82908,42],[-16693355040161267,-518927750217240,-5542400421495,-27587254800,-69738690,-86688,-42],[-24677010483744926,-693577353918246,-6847418766825,-31938342240,-76382040,-90468,-42]] [33144076800449831,871531786361292,8153237273895,36264375840,82991370,94248,42],
  scaledWave (C/376147987660800) [[4759812071835,104328427395,764762070,2475610,3650,2],[7408862508361,173770634450,1346462930,4571600,7030,4],[2649050436526,69442207055,581700860,2095990,3380,2],[-4759812071835,-104328427395,-764762070,-2475610,-3650,-2],[-7408862508361,-173770634450,-1346462930,-4571600,-7030,-4],[-2649050436526,-69442207055,-581700860,-2095990,-3380,-2]] [7408862508361,173770634450,1346462930,4571600,7030,4],
  scaledWave (C/24405861513600) [[439021519691,6036266250,27016500,48420,30],[27003265380,273427200,806760,720],[425290319482,7473072780,40282800,84360,60],[-16656830820,-206614080,-711720,-720],[52091219531,1851604650,13856340,35940,30],[-423916263502,-7275443040,-39233400,-83040,-60],[-502833229762,-8152313760,-42017280,-85680,-60]] [502833229762,8152313760,42017280,85680,60],
  scaledWave (C/4831838208) [[35085280,368520,1110,1],[-22841217,-290487,-999,-1],[24158768,292812,996,1],[36884831,375063,1113,1],[-35085280,-368520,-1110,-1],[22841217,290487,999,1],[-24158768,-292812,-996,-1],[-36884831,-375063,-1113,-1]] [36884831,375063,1113,1],
  scaledWave (C/4132485216) [[60865821,675855,2130,2],[50293714,615153,2052,2],[56890439,659583,2118,2],[-5946219,-28926,-30],[12606117,80142,114],[-437511,-13254,-30],[-54919602,-646929,-2100,-2],[-62899831,-695295,-2166,-2],[-56452928,-646329,-2088,-2]] [62899831,695295,2166,2],
  scaledWave (C/72000000) [[339763,2172,3],[-42180,-120],[-295474,-2046,-3],[366223,2232,3],[279754,1986,3],[-339763,-2172,-3],[42180,120],[295474,2046,3],[-366223,-2232,-3],[-279754,-1986,-3]] [366223,2232,3],
  scaledWave (C/127552392) [[318750,876],[-297078,-876],[-1032232,-7764,-12],[-379265,-3480,-6],[1462354,9024,12],[-13680,-48],[1274824,8436,12],[20064,48],[1048990,7848,12],[-898079,-4956,-6],[-1504648,-9108,-12]] [1504648,9108,12],
  scaledWave (C/17915904) [[77890,626,1],[78615,642,1],[199388,1390,2],[210636,1422,2],[121498,764,1],[132021,780,1],[-77890,-626,-1],[-78615,-642,-1],[-199388,-1390,-2],[-210636,-1422,-2],[-121498,-764,-1],[-132021,-780,-1]] [210636,1422,2],
  scaledWave (C/1485172) [[9485,26],[-694],[242],[-148],[398],[-460],[632],[-460],[398],[-148],[242],[-694],[-8793,-26]] [9485,26],
  scaledWave (C/307328) [[783,2],[60],[-1406,-4],[-60],[623,2],[118],[118],[-783,-2],[-60],[1406,4],[60],[-623,-2],[-118],[-118]] [1406,4],
  scaledWave (C/607500) [[2279,6],[],[-1939,-6],[-2369,-6],[-200],[-2479,-6],[],[200],[2569,6],[-1649,-6],[200],[],[1739,6],[-200],[1849,6]] [2569,6],
  scaledWave (C/65536) (unpackPolys 48 10 0x38cc0000e3500003a1c0000ef900003d2c0000f4d00003bfc0000a80000028c80000a3400002a180000af800002d280000b4c00002bf80000e81) [422,1],
  scaledWave (C/334084) [[-2724,-8],[-5650,-16],[-4907,-14],[-2458,-8],[-1246,-4],[-2610,-8],[3014,8],[1566,4],[3166,8],[4935,14],[5598,16],[2900,8],[6033,18],[1721,6],[-220],[-2497,-6],[-6621,-18]] [6621,18],
  scaledWave (C/69984) [[231,1],[218,1],[277,1],[657,2],[703,2],[749,2],[426,1],[485,1],[472,1],[-231,-1],[-218,-1],[-277,-1],[-657,-2],[-703,-2],[-749,-2],[-426,-1],[-485,-1],[-472,-1]] [749,2],
  scaledWave (C/6859) (unpackPolys 38 6 0x2002002002002002002002002002002002002002002002002002025) [18],
  scaledWave (C/4000) (unpackPolys 40 3 0x1861c41451041461c7185104145107) [3],
  scaledWave (C/1323) (unpackPolys 36 4 0x20202009002020205004002050502004005) [4],
  scaledWave (C/968) (unpackPolys 34 3 0x4200050c08200c5000810145) [2],
  scaledWave (C/529) (unpackPolys 40 3 0x1840186186186041800830c50c3080) [3],
  scaledWave (C/576) (unpackPolys 40 2 0x20023232323003232323) [1],
  scaledWave (C/625) (unpackPolys 30 4 0x20000020000090000020000020) [4],
  scaledWave (C/676) (unpackPolys 42 3 0x2104028004028a18628a04000a04102) [2],
  scaledWave (C/243) (unpackPolys 42 3 0x2082010000618605018618000402082) [2],
  scaledWave (C/784) (unpackPolys 52 4 0xc0c0e0c080c0600070d090d0f0d0d0f0d090d0700060c080c0e) [7],
  scaledWave (C/841) (unpackPolys 58 6 0x1c01a02202201a01c01400c01000300800500d02101702101702501702101702100d00500800301000c014) [18],
  scaledWave (C/900) (unpackPolys 58 6 0x1a02002e03003803a03a03803002e02001a00a0002c06c0840bc0c40e40ec0ec0e40c40bc08406c02c000a) [29],
  scaledWave (C/961) (unpackPolys 62 7 0x310024002007001e010803c0150064017005c019005400f0042007801c000800900c402d012c041015c05101d4051015c041012c02d) [58],
  scaledWave (C/128) (unpackPolys 64 5 0x3c0f0340b0240500c02010080280c0380e040100380e0300a02004008030140902c0d03c0f04411) [8],
  scaledWave (C/1089) (unpackPolys 66 8 0x710063008d007f00a5007f008d0063007100430037000b000f002200300052004e006a0070007a00780078007a0070006a004e005200300022000f000b00370043) [82],
  scaledWave (C/1156) (unpackPolys 66 7 0x2a00780003e015807202a80a602e80da03280ca03680ba02980aa01c805600f80007802a00e0054014805c01b0064019006c01700520150038) [54],
  scaledWave (C/1225) (unpackPolys 70 7 0x600180048011802c00a000c004000f000801f0044029007403700b403b00a403900a403b00b40370074029004401f000800f004000c00a002c0118048) [48],
  scaledWave (C/216) (unpackPolys 72 3 0x820820821041041040820820820c30c30c31451451450c30c30c3) [2],
  scaledWave (C/1369) (unpackPolys 74 7 0x2000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008049) [36]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 37)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 37 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 36 PartitionWaveCap36.C C (by decide) _ _ PartitionWaveCap36.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 37 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 37 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 37 (m-1)*Q 37 (m+1)<Q 37 m^2 := by
  exact PartitionWave.above 36 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap37

namespace PartitionWaveCap38
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 71123691179219785171877111578493124831880504103276053635917271553387423334400000000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [41965455134475764213447551071629143100687570155430910436232835914237880282857675126458718355, 28542557391395281016825593395131963365578157243171227013382455735806541418527897933933124882, 6866165178142647485952261717165380595841413193236479742939186740850998651608745366480908050, 841580397244183137591085103572922171321370787153928233034251728057244121232336609517996800, 62861635263407496247971957481744802773173285364776523120520852843476362434863342068501450, 3176541374704367951821980668127094259921360621466050528286091967258762511545098969226484, 116146941522271018274068613911814689134795715542730783508177922865441041272432950882080, 3218600290148478040984502152030829248236082564146962771542304810167222810991970000000, 69903023420362029674875186469659079089364117213510020732134871438980851848198875000, 1220193822981723737630381263472656633000722047007875701385924671750322028622850000, 17454369201938875394437007572947947306614186795008225011248668235598567941650000, 207763789706724550956430181628844006800964835927206566426485672879936122568000, 2083253558842018504450919965229213828250770766216650275552932987752492381100, 17771138223437615314157408514343154068867402002906647362635410529669042360, 130009953151121634917883459372515634606601928933849884718324919767878800, 821030603261497492852553206542381267314478004643805878351486452793280, 4499374458555308795373381599964414461014234075037375211446320304790, 21487136650642723312569406304777730548506754556515449274974076580, 89712711169552655739365056851728476394773790064804478203880500, 328265605218780971321065903996516800321495066422443763712000, 1054379253973162190428858275511426429164784330525703347200, 2975385307333146383791925885431335117367755112661268480, 7377551469719998464362206100638186186299485322624000, 16062587932198981303136444223020065006908236544000, 30662431396418256439501824493481913577516056000, 51196964122414390304351555745154596523977984, 74513723118335827457599761136231542598080, 94093079357424855772952358974492662400, 102454523641692755092218388946073000, 95422777500986878260039027672080, 75218721992434187773088614560, 49483484132929067077633920, 26656219757442036311550, 11448822652981857780, 3769058300634900, 892820348160, 135439980, 9880]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 41632828693574568820605121910227823759765625 [[196685580945595679596417975888543789112497142165,30989600991303375282101453252069210161170098910,1802838803642129515754167400537478108013578462,55812126835354487373815824842534058851360000,1074778609454895308729789835690287441691750,14027161719707618820701272509205378363500,130812489036209391312056768211654238176,902284791294188044516229030917480320,4709465030089251292193634826816200,18873999573379428010765524692400,58549129476841462064555821872,140904688207828479284226240,262130523557314467144180,373061908845736273800,398350746094195440,308679633138240,163803955770,53218620,7980],[-196685580945595679596417975888543789112497142165,-30989600991303375282101453252069210161170098910,-1802838803642129515754167400537478108013578462,-55812126835354487373815824842534058851360000,-1074778609454895308729789835690287441691750,-14027161719707618820701272509205378363500,-130812489036209391312056768211654238176,-902284791294188044516229030917480320,-4709465030089251292193634826816200,-18873999573379428010765524692400,-58549129476841462064555821872,-140904688207828479284226240,-262130523557314467144180,-373061908845736273800,-398350746094195440,-308679633138240,-163803955770,-53218620,-7980]] [196685580945595679596417975888543789112497142165,30989600991303375282101453252069210161170098910,1802838803642129515754167400537478108013578462,55812126835354487373815824842534058851360000,1074778609454895308729789835690287441691750,14027161719707618820701272509205378363500,130812489036209391312056768211654238176,902284791294188044516229030917480320,4709465030089251292193634826816200,18873999573379428010765524692400,58549129476841462064555821872,140904688207828479284226240,262130523557314467144180,373061908845736273800,398350746094195440,308679633138240,163803955770,53218620,7980],
  scaledWave (C/64801348188453658690191360000) [[5246049333682827560906129361,360992389554066788304038252,9220345558306311327520050,122752966712638500492540,979178393672859438630,5020069073079375744,17128366401274128,39310788728640,59957044290,58246760,32604,8],[-1777494495893653120832447368,-131719533635201958085514875,-3562651975137083169913000,-49696622543951312782710,-412312596170136501840,-2186658957602455050,-7685465704748832,-18109029681600,-28279027920,-28063750,-16016,-4],[-3468554837789174440073681993,-229272855918864830218523377,-5657693583169228157607050,-73056344168687187709830,-566865797502722936790,-2833410115476920694,-9442900696525296,-21201759047040,-31678016370,-30183010,-16588,-4]] [5246049333682827560906129361,360992389554066788304038252,9220345558306311327520050,122752966712638500492540,979178393672859438630,5020069073079375744,17128366401274128,39310788728640,59957044290,58246760,32604,8],
  scaledWave (C/30163702929244028928000) [[961876856375504835072,37095534539012902400,532345168333539200,3881283286406400,16142173217520,39897765600,57934800,45600,15],[478465302993039194607,21657872085679895800,350253261324940340,2812024525995720,12685904724570,33650367240,52021620,43320,15],[-961876856375504835072,-37095534539012902400,-532345168333539200,-3881283286406400,-16142173217520,-39897765600,-57934800,-45600,-15],[-478465302993039194607,-21657872085679895800,-350253261324940340,-2812024525995720,-12685904724570,-33650367240,-52021620,-43320,-15]] [961876856375504835072,37095534539012902400,532345168333539200,3881283286406400,16142173217520,39897765600,57934800,45600,15],
  scaledWave (C/4651171875000000000) [[167658164260780510,4422753792635934,41367042364725,183595851600,418727400,473508,210],[-12502243322125137,-312054888303606,-2499773208030,-8676114720,-13559490,-7812],[5411840255630991,121462000825914,894001391010,2879845920,4201470,2268],[-33377300067885921,-607511782035606,-3900287762910,-11379994080,-15383970,-7812],[-127190461126400443,-3624649123122636,-35860982784795,-166419588720,-393985410,-460152,-210]] [167658164260780510,4422753792635934,41367042364725,183595851600,418727400,473508,210],
  scaledWave (C/3385331888947200) [[20539410443045,305317357020,1482742170,2889900,1950],[55304786363944,1135017217815,7888238280,24347310,34320,18],[34765375920899,829699860795,6405496110,21457410,32370,18],[-20539410443045,-305317357020,-1482742170,-2889900,-1950],[-55304786363944,-1135017217815,-7888238280,-24347310,-34320,-18],[-34765375920899,-829699860795,-6405496110,-21457410,-32370,-18]] [55304786363944,1135017217815,7888238280,24347310,34320,18],
  scaledWave (C/24405861513600) [[438184098491,6033747690,27016500,48420,30],[-145524236711,-3069481770,-18213420,-40500,-30],[206173208171,3629166390,19761780,41820,30],[228662333291,3977050410,21044820,43140,30],[-933126480,-2518560],[-329347560791,-4973592330,-23979180,-45780,-30],[-397214715971,-5594371830,-25630500,-47100,-30]] [438184098491,6033747690,27016500,48420,30],
  scaledWave (C/4831838208) [[35849920,370680,1110,1],[753840,2160],[846720,2160],[36213071,372903,1113,1],[-35849920,-370680,-1110,-1],[-753840,-2160],[-846720,-2160],[-36213071,-372903,-1113,-1]] [36213071,372903,1113,1],
  scaledWave (C/4132485216) [[20436057,122634,162],[4971063,26022,30],[72900332,769905,2280,2],[-1920672,-5184],[59432635,685431,2166,2],[-2161191,-18438,-30],[-18515385,-117450,-162],[-64403698,-711453,-2196,-2],[-70739141,-751467,-2250,-2]] [72900332,769905,2280,2],
  scaledWave (C/360000000) [[1155030,6870,9],[532901,3918,6],[-704069,-4446,-6],[924149,4974,6],[1006089,6468,9],[-1155030,-6870,-9],[-532901,-3918,-6],[704069,4446,6],[-924149,-4974,-6],[-1006089,-6468,-9]] [1155030,6870,9],
  scaledWave (C/127552392) [[941855,5076,6],[-635759,-4236,-6],[-650585,-4320,-6],[-686495,-4404,-6],[717617,4488,6],[743951,4572,6],[791369,4656,6],[-475025,-3816,-6],[521183,3900,6],[-342342,-924],[-925769,-4992,-6]] [941855,5076,6],
  scaledWave (C/17915904) [[-93378,-688,-1],[-103293,-704,-1],[130710,778,1],[132651,794,1],[224088,1466,2],[235944,1498,2],[93378,688,1],[103293,704,1],[-130710,-778,-1],[-132651,-794,-1],[-224088,-1466,-2],[-235944,-1498,-2]] [235944,1498,2],
  scaledWave (C/1485172) [[8892,24],[-669,-2],[-51,-2],[-369,-2],[-297,-2],[-771,-2],[-387,-2],[-1095,-2],[-711,-2],[-1185,-2],[-1113,-2],[-1431,-2],[-813,-2]] [8892,24],
  scaledWave (C/2151296) [[5209,14],[5165,14],[-4983,-14],[-5097,-14],[-272],[5277,14],[5391,14],[-5209,-14],[-5165,-14],[4983,14],[5097,14],[272],[-5277,-14],[-5391,-14]] [5391,14],
  scaledWave (C/607500) [[2333,6],[4218,12],[-54],[-2223,-6],[-1967,-6],[-2479,-6],[-2223,-6],[54],[4674,12],[2113,6],[146],[-1995,-6],[],[-2451,-6],[-146]] [4674,12],
  scaledWave (C/65536) [[360,1],[-40],[-40],[-381,-1],[-420,-1],[-40],[40],[-321,-1],[-360,-1],[40],[40],[381,1],[420,1],[40],[-40],[321,1]] [420,1],
  scaledWave (C/334084) [[-771,-2],[-2625,-6],[-5367,-14],[-2505,-6],[-1941,-6],[-5007,-14],[-1821,-6],[-711,-2],[1453,2],[460],[4005,10],[2265,6],[7410,20],[2181,6],[3405,10],[-460],[29,2]] [7410,20],
  scaledWave (C/69984) [[-765,-2],[-781,-2],[-412,-1],[-48],[329,1],[701,2],[717,2],[1110,3],[1113,3],[765,2],[781,2],[412,1],[48],[-329,-1],[-701,-2],[-717,-2],[-1110,-3],[-1113,-3]] [1113,3],
  scaledWave (C/521284) [[13338,36],[-251,-2],[505,-2],[-487,-2],[117,-2],[37,-2],[565,-2],[-1339,-2],[-127,-2],[-739,-2],[-743,-2],[-1355,-2],[-143,-2],[-2047,-2],[-1519,-2],[-1599,-2],[-995,-2],[-1987,-2],[-1231,-2]] [13338,36],
  scaledWave (C/4000) (unpackPolys 40 4 0x803020203030202030809020303020203030209) [4],
  scaledWave (C/1323) (unpackPolys 39 3 0x208051440830c04106106180820c5) [2],
  scaledWave (C/968) (unpackPolys 44 3 0x840830c30c20820831430820820c30c3) [2],
  scaledWave (C/529) (unpackPolys 37 3 0x410618018602084000a18602080) [2],
  scaledWave (C/576) (unpackPolys 32 2 0x2000230230003203) [1],
  scaledWave (C/625) (unpackPolys 45 3 0xa208204100030c51451040820800c30c5) [2],
  scaledWave (C/676) (unpackPolys 50 2 0x2223323223330ccc88c8cc888) [1],
  scaledWave (C/243) (unpackPolys 35 2 0x8800033030c000820) [1],
  scaledWave (C/784) (unpackPolys 56 4 0x20a08060602030707090b030707030b09070703020606080a020606) [5],
  scaledWave (C/841) (unpackPolys 57 5 0x80280c014030180100030340702c190541104c0d04c0b03c070340c0180e0281203012) [12],
  scaledWave (C/900) (unpackPolys 60 6 0x2402602802602401e01c01400a00600700b01501d01f02502702902702501f01d01500b00700600a01401c01e) [20],
  scaledWave (C/961) (unpackPolys 59 7 0xe007401a008c020009401e00980210064015004400400002402300ac033010c04d00f404b010404700d403b00740110000010) [38],
  scaledWave (C/128) (unpackPolys 64 4 0x5030204060a0a0c0e0e0e0e0c0a0a0604020305070b0b0d0f0f0f0f0d0b0b07) [7],
  scaledWave (C/1089) (unpackPolys 65 8 0x930073007d005d005300230011001000220052005c007c0072009200940092008600800070006400400038001600001700390041006500710081008700930095) [74],
  scaledWave (C/1156) (unpackPolys 68 8 0x6b0079009300970095009700930079006b005f003f0027000f000e0026003e005e006a0078009200960094009600920078006a005e003e0026000e000f0027003f005f) [75],
  scaledWave (C/1225) (unpackPolys 69 8 0x44001c00001d00450049006300710071006f0081006300710063005300490047001d001d000d000c001c001c0046004800520062007000620080006e0070007000620048) [64],
  scaledWave (C/216) (unpackPolys 72 4 0xc0c0a0a0808060602020303070709090b0b0d0d0b0b0909070703030202060608080a0a) [6],
  scaledWave (C/1369) (unpackPolys 73 6 0x90088080078070068060058050048040038030028020018010008000300500700900b00d00f01101301501701901b01d01f021023025) [18],
  scaledWave (C/1444) (unpackPolys 76 6 0x3002003002003002003002003002003002003002003002003002024002003002003002003002003002003002003002003002003002003025) [18]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 38)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 38 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 37 PartitionWaveCap37.C C (by decide) _ _ PartitionWaveCap37.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 38 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 38 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 38 (m-1)*Q 38 (m+1)<Q 38 m^2 := by
  exact PartitionWave.above 37 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap38

namespace PartitionWaveCap39
open PartitionWave PartitionDataLookup PartitionMassTransfer

def C : ℕ := 8321471867968714865109622054683695605330018980083298275402320771746328530124800000000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def p : List ℤ := [4959578561434678174887822452685973355713034254791937496008635854964655594720749415108374548065, 3334169829531784277762369753499263419026262323273784446812603432501437721833911636712395252300, 802053031756858232060603872052189060912953769359596659880785360746739786236654640693287408785, 98432871337188108776231825098046838608137682807784333105387688526582708483227406289852534000, 7357673037818215261010121856677634545550110351571926267186932667574838164733094305434090650, 371825654383050960715836020181693787654192623167763203361283818025384468722000851762314920, 13591019877937122927719736719104871020363015769728949242760386530846393171536684412718938, 376463477291832247465580154189671501338949121911319115858453933360840008831834870000000, 8173829945211902708877322690081232518873281174044657284725839249964806555081500125000, 142689027570594989619645572356971541612173463264528297278159374579712097935967500000, 2042402307990032276786057290019100434784213823311486331370455996373662128857685000, 24344636224722668456573671694951133780625035367065066458668496110240711430508000, 244661894299744051681192914843850024995756812844185082726999080562982363399100, 2094097189343936544397884343780750615786882681067569854138693431870733908400, 15390588572696754887779782966109986765700598938743755061859278322226676540, 97780142789161124349387727824837245660841152549492218213359876879288000, 539949083900060796148552322107474414040906256933501123427142979888450, 2602994735703220786164786903985598533767293794650731009030926176600, 10993221280881251015751910451759191308086435543096931915889743330, 40781599752214441062268246663385356356666507925260065326080000, 133143498119837518948997201806614930962526897677671678233600, 383010611448226095369103522106539408392128623514333184000, 971298552746165122672434391549759636552577254509004800, 2170982854629516021278784483669123432558048923520000, 4272815175819057295338921738830457558220954872000, 7392225005945770736395190139698496587565323520, 11212607913116317090324818125232407032623168, 14857142102810256388231044819830520648000, 17114490871787192517135446204915795400, 17031430955414362730695883487856800, 14522271346829913537609365359304, 10497065566924729843777584000, 6341790397190045010835050, 3141721170827305630200, 1242558027549517770, 377146168308000, 82463938700, 11559600, 780]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def ws : List Wave := [
  scaledWave 4871040957148224552010799263496655379892578125 [[198395469209801968975591776613268947197129490075,31847499846160869788214467946165613779438862980,1833907571602031245363170357081990281028376491,55436912301385722670101578255134861632690000,1034333168760444889864946895690461949450750,13014386408105586130921387604516457499320,116609011901467490070831674577002945598,770871017623812458941637839717200000,3849077838499677218944621309743000,14735649400727273959688149802400,43616214982869775584048326616,100062562647720588928740000,177316873304323881628500,240227205401732749200,244051434991384020,179844950376000,90722964150,28009800,3990],[-198395469209801968975591776613268947197129490075,-31847499846160869788214467946165613779438862980,-1833907571602031245363170357081990281028376491,-55436912301385722670101578255134861632690000,-1034333168760444889864946895690461949450750,-13014386408105586130921387604516457499320,-116609011901467490070831674577002945598,-770871017623812458941637839717200000,-3849077838499677218944621309743000,-14735649400727273959688149802400,-43616214982869775584048326616,-100062562647720588928740000,-177316873304323881628500,-240227205401732749200,-244051434991384020,-179844950376000,-90722964150,-28009800,-3990]] [198395469209801968975591776613268947197129490075,31847499846160869788214467946165613779438862980,1833907571602031245363170357081990281028376491,55436912301385722670101578255134861632690000,1034333168760444889864946895690461949450750,13014386408105586130921387604516457499320,116609011901467490070831674577002945598,770871017623812458941637839717200000,3849077838499677218944621309743000,14735649400727273959688149802400,43616214982869775584048326616,100062562647720588928740000,177316873304323881628500,240227205401732749200,244051434991384020,179844950376000,90722964150,28009800,3990],
  scaledWave (C/6899399541624661040744674099200000) [[532596845387640869901069480216166,39717879508423518990539891940000,1108416653719964298986357991000,16262657413240907033406241200,144518737412561562795514770,837259695254192933923200,3290920944045038784480,8938541106725630400,16787945260506420,21400555176000,17667489840,8517600,1820],[-178708610060584962071400701580233,-14245143181958024633668306120185,-419907714821688842367856692000,-6450269394835010552459702050,-59617403083601219555583885,-357402568421196323895870,-1447805149384850496240,-4039547238466740000,-7772503157128710,-10127365298050,-8529240720,-4187820,-910],[-353888235327055907829668778635933,-25472736326465494356871585819815,-688508938898275456618501299000,-9812388018405896480946539150,-84901334328960343239930885,-479857126832996610027330,-1843115794660188288240,-4898993868258890400,-9015442103377710,-11273189877950,-9138249120,-4329780,-910]] [532596845387640869901069480216166,39717879508423518990539891940000,1108416653719964298986357991000,16262657413240907033406241200,144518737412561562795514770,837259695254192933923200,3290920944045038784480,8938541106725630400,16787945260506420,21400555176000,17667489840,8517600,1820],
  scaledWave (C/30163702929244028928000) [[1042722230801451459072,41081600336073024000,591960748257948800,4290475091011200,17622034145520,42810768000,60883200,46800,15],[354947019828341772000,10889679672671774800,122828783677236000,687951963190800,2117655540000,3641257200,3276000,1200],[-1042722230801451459072,-41081600336073024000,-591960748257948800,-4290475091011200,-17622034145520,-42810768000,-60883200,-46800,-15],[-354947019828341772000,-10889679672671774800,-122828783677236000,-687951963190800,-2117655540000,-3641257200,-3276000,-1200]] [1042722230801451459072,41081600336073024000,591960748257948800,4290475091011200,17622034145520,42810768000,60883200,46800,15],
  scaledWave (C/4651171875000000000) [[166953006394147340,4249227496222800,38331625879260,164042424000,360683400,393120,168],[-13391123772493235,-514236121535892,-5902019884215,-29880821040,-74677890,-90216,-42],[-15355584149647475,-579791398850244,-6491302530615,-32042369520,-78145410,-92232,-42],[-61620083777583155,-1457311950285156,-12280214677815,-49255501680,-101732610,-104328,-42],[-76586214694423475,-1697888025551508,-13658088786615,-52863731760,-106127490,-106344,-42]] [166953006394147340,4249227496222800,38331625879260,164042424000,360683400,393120,168],
  scaledWave (C/6770663777894400) [[26450242410410,363028629600,1651801320,3042000,1950],[77077369608655,1440622682655,9309886560,27024270,36075,18],[50627127198245,1077594053055,7658085240,23982270,34125,18],[-26450242410410,-363028629600,-1651801320,-3042000,-1950],[-77077369608655,-1440622682655,-9309886560,-27024270,-36075,-18],[-50627127198245,-1077594053055,-7658085240,-23982270,-34125,-18]] [77077369608655,1440622682655,9309886560,27024270,36075,18],
  scaledWave (C/24405861513600) [[456317299511,6257788650,27762060,49140,30],[-31454015100,-305136000,-855000,-720],[24456086400,139276800,178560],[28047504900,285480000,829800,720],[250710976511,4306936950,22286460,44460,30],[-350159017211,-5215323690,-24749940,-46500,-30],[-377918835011,-5469022710,-25451940,-47100,-30]] [456317299511,6257788650,27762060,49140,30],
  scaledWave (C/4831838208) [[41371200,410280,1170,1],[7156940,44280,60],[8137040,46800,60],[9122540,49320,60],[-41371200,-410280,-1170,-1],[-7156940,-44280,-60],[-8137040,-46800,-60],[-9122540,-49320,-60]] [41371200,410280,1170,1],
  scaledWave (C/12397455648) [[27221589,140454,162],[-51235180,-650985,-2136,-2],[106094720,969225,2544,2],[16228269,112266,162],[149320922,1562790,4596,4],[65562158,724605,2220,2],[-43449858,-252720,-324],[-98085742,-911805,-2460,-2],[-171656878,-1693830,-4764,-4]] [171656878,1693830,4764,4],
  scaledWave (C/360000000) [[1579900,9360,12],[526543,2724,3],[-57487,-1428,-3],[768847,3252,3],[-227023,-1956,-3],[-1579900,-9360,-12],[-526543,-2724,-3],[57487,1428,3],[-768847,-3252,-3],[227023,1956,3]] [1579900,9360,12],
  scaledWave (C/127552392) [[970319,5172,6],[586559,4188,6],[-689513,-4416,-6],[-689855,-4452,-6],[32208,48],[32208,96],[1569106,9360,12],[-42672,-96],[-5232,-48],[-867695,-4908,-6],[-895433,-4944,-6]] [1569106,9360,12],
  scaledWave (C/35831808) [[-251340,-1560,-2],[-351795,-2248,-3],[-71850,-642,-1],[71760,184],[179490,918,1],[423555,2432,3],[251340,1560,2],[351795,2248,3],[71850,642,1],[-71760,-184],[-179490,-918,-1],[-423555,-2432,-3]] [423555,2432,3],
  scaledWave (C/347530248) [[9192768,56160,72],[-708713,-4248,-6],[710209,-540,-6],[100783,-2448,-6],[285751,-2016,-6],[-708911,-4860,-6],[175177,-2556,-6],[-1481543,-6804,-6],[-568511,-4500,-6],[-1792169,-7344,-6],[-1640177,-6912,-6],[-2518991,-8820,-6],[-1045673,-5112,-6]] [9192768,56160,72],
  scaledWave (C/2151296) [[5597,14],[388],[-640],[388],[-5323,-14],[4889,14],[6031,14],[-5597,-14],[-388],[640],[-388],[5323,14],[-4889,-14],[-6031,-14]] [6031,14],
  scaledWave (C/3037500) [[1142],[11569,30],[11269,30],[-578],[124],[-12271,-30],[-11693,-30],[-10691,-30],[12709,30],[11707,30],[11129,30],[124],[-578],[-12131,-30],[-11831,-30]] [12709,30],
  scaledWave (C/65536) [[400,1],[-40],[],[-40],[-380,-1],[-40],[],[40],[-400,-1],[40],[],[40],[380,1],[40],[],[-40]] [400,1],
  scaledWave (C/334084) [[3044,8],[-460],[-3196,-8],[-1313,-2],[-1772,-4],[-2275,-6],[-2281,-6],[-3595,-10],[218],[-1156,-4],[1964,4],[218],[4205,10],[2399,6],[2405,6],[1348,4],[247,2]] [4205,10],
  scaledWave (C/69984) [[-795,-2],[-1188,-3],[-1152,-3],[-765,-2],[-742,-2],[-334,-1],[30],[446,1],[818,2],[795,2],[1188,3],[1152,3],[765,2],[742,2],[334,1],[-30],[-446,-1],[-818,-2]] [1188,3],
  scaledWave (C/521284) [[6127,18],[5174,16],[5055,14],[4022,12],[3671,10],[3318,8],[3571,6],[1998,4],[1715,2],[898],[155,-2],[-1122,-4],[-1109,-6],[-2922,-8],[-4129,-10],[-5338,-12],[-5865,-14],[-7306,-16],[-7913,-18]] [7913,18],
  scaledWave (C/4000) (unpackPolys 30 4 0x3002003002008002003002003009) [4],
  scaledWave (C/9261) (unpackPolys 42 5 0x160581101c070300805403020070300702003054080300701c11) [11],
  scaledWave (C/968) (unpackPolys 36 3 0x820050020830830c01000c3083) [2],
  scaledWave (C/529) (unpackPolys 37 3 0x410018140410410140600410603) [2],
  scaledWave (C/1152) (unpackPolys 46 3 0x2085083103085082018620610a10620618) [2],
  scaledWave (C/625) (unpackPolys 46 4 0x406060403003070303050020208020200503030703003) [4],
  scaledWave (C/1352) (unpackPolys 50 2 0x2223323223330ccc88c8cc888) [1],
  scaledWave (C/243) (unpackPolys 31 2 0x80000c030000200) [1],
  scaledWave (C/784) (unpackPolys 52 3 0x86184028e38618a050c31c7140830c10420102) [3],
  scaledWave (C/841) (unpackPolys 54 4 0xe0a0c0040050d070d030b0d0b030d070d0500400c0a0e06060606) [7],
  scaledWave (C/900) (unpackPolys 60 5 0x6816050100280a0080302c0b0441505c1b0541b05c150440b02c030080a028100501606814) [13],
  scaledWave (C/961) (unpackPolys 60 6 0x3403403403402801c01c0180180070004c0640bc0840d40ac0e40ac0d40840bc06404c000701801801c01c028) [28],
  scaledWave (C/128) (unpackPolys 62 4 0x6080a0a0a0c0a0a0a080604020030507090b0b0b0d0b0b0b0907050300204) [6],
  scaledWave (C/1089) (unpackPolys 66 8 0x2d000400060030003a0060006600760082008c008c0082007600660060003a003000060004002d003500590057007b006d009100750091006d007b005700590035) [72],
  scaledWave (C/1156) (unpackPolys 68 8 0x9700890083006b004b002d00110010002c004a006a00820088009600a800a800a8009600880082006a004a002c00100011002d004b006b00830089009700a900a900a9) [84],
  scaledWave (C/1225) (unpackPolys 70 8 0x85008500bd00a100c900a100bd008500850059005b0015001500160026004e005c00780078009600a20094009400a2009600780078005c004e0026001600150015005b0059) [100],
  scaledWave (C/216) (unpackPolys 70 5 0x80100028120581e088260a82e0a82e0a8260881e058120280040200a03810048140581405814048100380a) [11],
  scaledWave (C/1369) (unpackPolys 74 7 0x7201c804e014002e00c80120060007000801b004402b007c03700a403f00bc04300c404300bc03f00a4037007c02b004401b0008007006001200c802e014004e) [57],
  scaledWave (C/1444) (unpackPolys 76 5 0x4814048140481404814048140481404814048140481404813054130541305413054130541305413054130541305413) [10],
  scaledWave (C/1521) (unpackPolys 78 6 0x3003004003003004003003004003003004018003004003003004003003004003003004003018004003003004003003004003003004003003031) [24]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def valid : (principal p::ws).all (fun w => w.valid 39)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def eqModel : ∀ n,(C:ℤ)*PartitionPeriod.q 39 n=waves (principal p::ws) n :=
  PartitionWaveLinks.advance 38 PartitionWaveCap38.C C (by decide) _ _ PartitionWaveCap38.eqModel (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem values : samples 39 C (principal p::ws)=true := PartitionWaveLinks.samples_of_model 39 (C:ℤ) (principal p::ws) eqModel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def bounded : ws.all Wave.bounded=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def sign_certificate : signs p (envelopes ws) 32=true := by decide +kernel
theorem above (m : ℕ) (hm : 38 ≤ m) : Q 39 (m-1)*Q 39 (m+1)<Q 39 m^2 := by
  exact PartitionWave.above 38 32 C p ws (by decide) (by decide) valid values bounded sign_certificate m (by omega)

end PartitionWaveCap39



theorem PartitionLowFinal.verified : ∀ K m : ℕ, 7 ≤ K → K < 40 → 38 ≤ m →
    PartitionMassTransfer.Q K (m-1)*PartitionMassTransfer.Q K (m+1)<PartitionMassTransfer.Q K m^2 := by
  intro K m hK htop hm
  interval_cases K
  · exact PartitionWaveCap7.above m (by omega)
  · exact PartitionWaveCap8.above m (by omega)
  · exact PartitionWaveCap9.above m (by omega)
  · exact PartitionWaveCap10.above m (by omega)
  · exact PartitionWaveCap11.above m (by omega)
  · exact PartitionWaveCap12.above m (by omega)
  · exact PartitionWaveCap13.above m (by omega)
  · exact PartitionWaveCap14.above m (by omega)
  · exact PartitionWaveCap15.above m (by omega)
  · exact PartitionWaveCap16.above m (by omega)
  · exact PartitionWaveCap17.above m (by omega)
  · exact PartitionWaveCap18.above m (by omega)
  · exact PartitionWaveCap19.above m (by omega)
  · exact PartitionWaveCap20.above m (by omega)
  · exact PartitionWaveCap21.above m (by omega)
  · exact PartitionWaveCap22.above m (by omega)
  · exact PartitionWaveCap23.above m (by omega)
  · exact PartitionWaveCap24.above m (by omega)
  · exact PartitionWaveCap25.above m (by omega)
  · exact PartitionWaveCap26.above m (by omega)
  · exact PartitionWaveCap27.above m (by omega)
  · exact PartitionWaveCap28.above m (by omega)
  · exact PartitionWaveCap29.above m (by omega)
  · exact PartitionWaveCap30.above m (by omega)
  · exact PartitionWaveCap31.above m (by omega)
  · exact PartitionWaveCap32.above m (by omega)
  · exact PartitionWaveCap33.above m (by omega)
  · exact PartitionWaveCap34.above m (by omega)
  · exact PartitionWaveCap35.above m (by omega)
  · exact PartitionWaveCap36.above m (by omega)
  · exact PartitionWaveCap37.above m (by omega)
  · exact PartitionWaveCap38.above m (by omega)
  · exact PartitionWaveCap39.above m (by omega)


/-! A strictly positive centered Fourier integral for one exponential tilt
implies log-concavity at that mass. The generating function and inversion
identity are proved here. Compile alongside PartitionMassCriterion.lean. -/
namespace PartitionFourier
open Real MeasureTheory Filter

noncomputable def mode (A : ℕ → ℝ) (n m : ℕ) (θ : ℝ) : ℝ :=
  A n * Real.cos (((n : ℝ)-m)*θ)
noncomputable def centered (A : ℕ → ℝ) (m : ℕ) (θ : ℝ) := ∑' n, mode A n m θ

private theorem bound (A : ℕ → ℝ) (pos : ∀ n, 0 ≤ A n) (n m : ℕ) (θ : ℝ) :
    ‖mode A n m θ‖ ≤ A n := by
  simp only [mode,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos n)]
  exact mul_le_of_le_one_right (pos n) (Real.abs_cos_le_one _)

theorem sum_mode (A : ℕ → ℝ) (pos : ∀ n, 0 ≤ A n) (s : Summable A) (m : ℕ) (θ : ℝ) :
    Summable (fun n => mode A n m θ) :=
  s.of_norm_bounded (fun n => bound A pos n m θ)

theorem continuous_centered (A : ℕ → ℝ) (pos : ∀ n, 0 ≤ A n) (s : Summable A) (m : ℕ) :
    Continuous (centered A m) := by
  apply continuous_tsum (fun n => (by unfold mode; fun_prop)) s
  exact fun n θ => bound A pos n m θ

theorem orthogonal (n m : ℕ) :
    (∫ θ in -π..π, Real.cos (((n:ℝ)-m)*θ)) = if n=m then 2*π else 0 := by
  by_cases heq : n=m
  · subst n; simp; ring
  · have nz : (n:ℝ)-m≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast heq)
    rw [if_neg heq,intervalIntegral.integral_comp_mul_left Real.cos nz,integral_cos]
    have sine : sin (((n:ℝ)-m)*π)=0 := by exact_mod_cast Real.sin_int_mul_pi ((n:ℤ)-m)
    rw [mul_neg,sin_neg,sine]; simp

theorem inversion (A : ℕ → ℝ) (pos : ∀ n, 0 ≤ A n) (s : Summable A) (m : ℕ) :
    (∫ θ in -π..π, centered A m θ) = (2*π)*A m := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F:=fun n θ => mode A n m θ) (f:=centered A m) (a:=-π) (b:=π) (μ:=volume)
    (fun n _ => A n) (fun n => (show Continuous (mode A n m) by unfold mode; fun_prop).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun θ _ => bound A pos n m θ)
    (Filter.Eventually.of_forall fun _ _ => s) intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => (sum_mode A pos s m θ).hasSum)
  have term (n : ℕ) : (∫ θ in -π..π, mode A n m θ)= if n=m then (2*π)*A m else 0 := by
    simp only [mode,intervalIntegral.integral_const_mul,orthogonal]
    split_ifs with hn
    · subst n; ring
    · ring
  simp_rw [term] at h
  simpa using h.tsum_eq.symm

theorem weight_identity (A : ℕ → ℝ) (pos : ∀ n, 0 ≤ A n) (s : Summable A) (m : ℕ) (θ : ℝ) :
    2*(1-Real.cos θ)*centered A (m+1) θ =
      2*centered A (m+1) θ - centered A m θ - centered A (m+2) θ := by
  have eq (n : ℕ) : (2*(1-Real.cos θ))*mode A n (m+1) θ =
      2*mode A n (m+1) θ - mode A n m θ - mode A n (m+2) θ := by
    let y := ((n:ℝ)-(m+1))*θ
    have left : ((n:ℝ)-m)*θ=y+θ := by dsimp [y]; ring
    have right : ((n:ℝ)-(m+2))*θ=y-θ := by dsimp [y]; ring
    simp only [mode,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,left,right]
    change 2*(1-Real.cos θ)*(A n*Real.cos y)=2*(A n*Real.cos y)-A n*Real.cos (y+θ)-A n*Real.cos (y-θ)
    rw [Real.cos_add,Real.cos_sub]; ring
  unfold centered
  rw [← tsum_mul_left,← tsum_mul_left,
    ← ((sum_mode A pos s (m+1) θ).mul_left 2).tsum_sub (sum_mode A pos s m θ),
    ← (((sum_mode A pos s (m+1) θ).mul_left 2).sub (sum_mode A pos s m θ)).tsum_sub (sum_mode A pos s (m+2) θ)]
  exact tsum_congr eq

theorem strict_of_positive_integral (A : ℕ → ℝ) (pos : ∀ n, 0 ≤ A n) (s : Summable A) (m : ℕ)
    (positive : 0 < ∫ θ in -π..π, (1-Real.cos θ)*centered A (m+1) θ) :
    A m*A (m+2)<A (m+1)^2 := by
  have cont (j) := continuous_centered A pos s j
  have id : (∫ θ in -π..π, 2*((1-Real.cos θ)*centered A (m+1) θ))=
      (2*π)*(2*A (m+1)-A m-A (m+2)) := by
    have e : (fun θ => 2*((1-Real.cos θ)*centered A (m+1) θ)) =
        fun θ => 2*centered A (m+1) θ-centered A m θ-centered A (m+2) θ := by
      funext θ; rw [←mul_assoc,weight_identity A pos s m]
    rw [e]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
      inversion A pos s,inversion A pos s,inversion A pos s]
    · ring
    all_goals first | (apply Continuous.intervalIntegrable; fun_prop (disch := exact cont _))
  rw [intervalIntegral.integral_const_mul] at id
  have bigger : A m+A (m+2)<2*A (m+1) := by
    have h : 0 < (2*π)*(2*A (m+1)-A m-A (m+2)) := id ▸ (by linarith)
    have := (mul_pos_iff_of_pos_left (by positivity : 0 < 2*π)).mp h
    linarith
  nlinarith [sq_nonneg (A m-A (m+2)),sq_lt_sq' (by linarith [pos m,pos (m+1),pos (m+2)]) bigger]

end PartitionFourier

namespace PartitionSeries
open PartitionMassTransfer Finset

theorem weight_summable (k : ℕ) (r : ℝ) (pos : 0 < r) (small : r < 1) :
    Summable (fun m => (Q (k+1) m : ℝ)*r^m) := by
  let c := (k+1).choose 2
  have geom := summable_choose_mul_geometric_of_norm_lt_one k (r:=r) (by rwa [Real.norm_eq_abs,abs_of_pos pos])
  have tail := (summable_nat_add_iff c).mpr geom
  have upper : Summable (fun m : ℕ => (((m+c+k).choose k : ℕ) : ℝ)*r^m) := by
    apply (tail.mul_right (r^c)⁻¹).congr
    intro m
    change (((m+c+k).choose k : ℝ)*r^(m+c))*(r^c)⁻¹=_
    rw [pow_add]
    field_simp [pos.ne']
  apply upper.of_nonneg_of_le (fun m => by positivity)
  intro m
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := (PartitionEstimates.bounds (m+k) k).2
  have h' := Nat.le_mul_of_pos_left (OMA.S_mo_479729.p (m+k+1) (k+1)) (Nat.factorial_pos (k+1))
  have eq : m+k+c=m+c+k := by omega
  change (k+1).factorial*OMA.S_mo_479729.p (m+k+1) (k+1) ≤ (m+k+c).choose k at h
  rw [eq] at h
  have natle : Q (k+1) m ≤ (m+c+k).choose k := by simpa only [Q,Nat.add_assoc] using h'.trans h
  exact_mod_cast natle

noncomputable def gen (K : ℕ) (z : ℂ) := ∑' m, (Q K m : ℂ)*z^m

theorem summable (k : ℕ) (z : ℂ) (nz : z≠0) (hz : ‖z‖ < 1) :
    Summable (fun m => (Q (k+1) m : ℂ)*z^m) := by
  apply (weight_summable k ‖z‖ (norm_pos_iff.mpr nz) hz).of_norm_bounded
  intro m
  simp only [norm_mul,Complex.norm_natCast,norm_pow,le_refl]

theorem next (k : ℕ) (z : ℂ) (nz : z≠0) (hz : ‖z‖ < 1) :
    gen (k+2) z*(1-z^(k+2))=gen (k+1) z := by
  let K := k+2
  let f := fun m : ℕ => (if K ≤ m then (Q K (m-K) : ℂ)*z^m else 0)
  have subeq (m : ℕ) : (Q K m : ℂ)*z^m - (Q (k+1) m : ℂ)*z^m = f m := by
    have eq := recurrence (k+1) m
    change Q K m=Q (k+1) m+_ at eq
    by_cases h : K ≤ m
    · rw [if_pos h] at eq
      dsimp only [f]; rw [if_pos h,eq,Nat.cast_add]; ring
    · rw [if_neg h,add_zero] at eq
      simp only [f,if_neg h,eq,sub_self]
  have sf := (summable (k+1) z nz hz).sub (summable k z nz hz)
  have sf' : Summable f := sf.congr subeq
  have lo : ∑ n ∈ range K, f n = 0 := sum_eq_zero (fun n hn => by simp [f,not_le.mpr (mem_range.mp hn)])
  have high (n : ℕ) : f (n+K) = ((Q K n:ℂ)*z^n)*z^K := by simp [f,pow_add,mul_assoc]
  have eq := sf'.sum_add_tsum_nat_add K
  simp only [lo,zero_add,high,tsum_mul_right] at eq
  have difference := (summable (k+1) z nz hz).tsum_sub (summable k z nz hz)
  change (∑' m, ((Q K m : ℂ)*z^m - (Q (k+1) m : ℂ)*z^m))=_ at difference
  simp only [subeq] at difference
  change (∑' m, f m) = gen K z-gen (k+1) z at difference
  change gen K z*z^K = ∑' m, f m at eq
  change gen K z*(1-z^K) = gen (k+1) z
  linear_combination -eq-difference

theorem inverse (k : ℕ) (z : ℂ) (nz : z≠0) (hz : ‖z‖ < 1) :
    gen (k+1) z * ∏ j ∈ range (k+1), (1-z^(j+1))=1 := by
  induction k with
  | zero =>
    have one (m : ℕ) : Q 1 m=1 := by
      have h := PartitionFewParts.one (m+1)
      have h' := positive 1 m (by decide)
      change 0 < OMA.S_mo_479729.p (m+1) 1 at h'
      change OMA.S_mo_479729.p (m+1) 1=1
      omega
    simp only [gen,one,Nat.cast_one,one_mul,Finset.prod_range_succ,Finset.prod_range_zero,Nat.zero_add,pow_one]
    rw [tsum_geometric_of_norm_lt_one hz,inv_mul_cancel₀]
    intro h
    have z1 := sub_eq_zero.mp h
    simp [← z1] at hz
  | succ k ih =>
    rw [Finset.prod_range_succ,mul_comm (∏ j ∈ range (k+1), (1-z^(j+1))) (1-z^(k+1+1))]
    rw [← mul_assoc,next k z nz hz,ih]

end PartitionSeries

namespace PartitionTilt
open Complex PartitionMassTransfer PartitionFourier PartitionSeries Finset Real

noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)
noncomputable def point (r θ : ℝ) : ℂ := (r:ℂ)*unitPhase θ
noncomputable def normal (K : ℕ) (r : ℝ) : ℝ := ∏ j ∈ range K, (1-r^(j+1))
noncomputable def den (K : ℕ) (z : ℂ) := ∏ j ∈ range K, (1-z^(j+1))
noncomputable def char (K m : ℕ) (r θ : ℝ) : ℂ :=
  (normal K r:ℂ)*(unitPhase (-(m:ℝ)*θ)/den K (point r θ))
noncomputable def weights (K : ℕ) (r : ℝ) (n : ℕ) : ℝ := (Q K n : ℝ)*r^n

theorem phase_mul (a b : ℝ) : unitPhase a*unitPhase b=unitPhase (a+b) := by
  simp only [unitPhase,←Complex.exp_add,Complex.ofReal_add,add_mul]

theorem phase_pow (θ : ℝ) (n : ℕ) : (unitPhase θ)^n=unitPhase ((n:ℝ)*θ) := by
  induction n with
  | zero => simp [unitPhase]
  | succ n ih => rw [pow_succ,ih,phase_mul,Nat.cast_succ,add_mul,one_mul]

theorem mode_eq (K m n : ℕ) (r θ : ℝ) :
    (unitPhase (-(m:ℝ)*θ)*((Q K n:ℂ)*(point r θ)^n)).re = mode (weights K r) n m θ := by
  have eq : unitPhase (-(m:ℝ)*θ)*((Q K n:ℂ)*(point r θ)^n) =
      (weights K r n:ℂ)*unitPhase (((n:ℝ)-m)*θ) := by
    simp only [point,weights,mul_pow,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,phase_pow]
    calc
      _ = ((Q K n:ℂ)*(r:ℂ)^n)*(unitPhase (-(m:ℝ)*θ)*unitPhase ((n:ℝ)*θ)) := by ring
      _ = _ := by rw [phase_mul,show -(m:ℝ)*θ+n*θ=((n:ℝ)-m)*θ by ring]
  rw [eq,Complex.re_ofReal_mul]
  exact congrArg _ (Complex.exp_ofReal_mul_I_re _)

theorem real_char (k m : ℕ) (r θ : ℝ) (pos : 0 < r) (small : r < 1) :
    (char (k+1) m r θ).re=normal (k+1) r*centered (weights (k+1) r) m θ := by
  let z := point r θ
  have normz : ‖z‖=r := by simp [z,point,unitPhase,norm_mul,abs_of_pos pos]
  have nz : z≠0 := norm_pos_iff.mp (normz ▸ pos)
  have hz : ‖z‖ < 1 := normz ▸ small
  have inv := inverse k z nz hz
  change gen (k+1) z*den (k+1) z=1 at inv
  have nzD : den (k+1) z≠0 := by intro zero; rw [zero,mul_zero] at inv; exact zero_ne_one inv
  have eqg := (eq_div_iff nzD).mpr inv
  have eqc : char (k+1) m r θ=(normal (k+1) r : ℂ)*(unitPhase (-(m:ℝ)*θ)*gen (k+1) z) := by
    rw [eqg]; dsimp only [char,z]; ring
  rw [eqc,Complex.re_ofReal_mul,gen,←tsum_mul_left,Complex.re_tsum ((PartitionSeries.summable k z nz hz).mul_left _)]
  exact congrArg (normal (k+1) r*·) (tsum_congr (fun n => mode_eq _ _ _ _ _))

theorem strict (k m : ℕ) (r : ℝ) (pos : 0 < r) (small : r < 1)
    (h : 0 < ∫ θ in -π..π, (1-Real.cos θ)*(char (k+1) (m+1) r θ).re) :
    Q (k+1) m * Q (k+1) (m+2) < Q (k+1) (m+1)^2 := by
  have normPos : 0 < normal (k+1) r := by
    apply Finset.prod_pos
    intro j _
    exact sub_pos.mpr (pow_lt_one₀ pos.le small (by omega))
  have eq : (fun θ => (1-Real.cos θ)*(char (k+1) (m+1) r θ).re) =
      fun θ => normal (k+1) r*((1-Real.cos θ)*centered (weights (k+1) r) (m+1) θ) := by
    funext θ; rw [real_char k (m+1) r θ pos small]; ring
  rw [eq,intervalIntegral.integral_const_mul] at h
  have q := strict_of_positive_integral (weights (k+1) r) (fun n => by unfold weights; positivity)
    (weight_summable k r pos small) m ((mul_pos_iff_of_pos_left normPos).mp h)
  have e : r^m*r^(m+2)=(r^(m+1))^2 := by rw [←pow_add,←pow_mul]; congr 1; omega
  have raw : (r^(m+1))^2*((Q (k+1) m:ℝ)*Q (k+1) (m+2)) <
      (r^(m+1))^2*(Q (k+1) (m+1):ℝ)^2 := by
    dsimp only [weights] at q
    calc
      _ = ((Q (k+1) m:ℝ)*r^m)*((Q (k+1) (m+2):ℝ)*r^(m+2)) := by rw [←e]; ring
      _ < _ := q
      _ = _ := by ring
  exact_mod_cast lt_of_mul_lt_mul_left raw (by positivity : 0 ≤ (r^(m+1))^2)

end PartitionTilt

/-! Results for the large-mass Fourier proof. Theorems below establish the
existence and size of the centered tilt, its exact modulus, the convergent
logarithm series and the global quadratic, cubic and quartic error bounds.
Compile this file alongside PartitionFourierCriterion and PartitionMassCriterion. -/

namespace PartitionSaddle
open Finset Real Set

noncomputable def term (j : ℕ) (s : ℝ) : ℝ := (j:ℝ)/(exp (s*j)-1)
noncomputable def mean (K : ℕ) (s : ℝ) : ℝ := ∑ i ∈ range K, term (i+1) s

theorem denominator {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : 0 < j) : 0 < exp (s*j)-1 := by
  have : 0 < s*(j:ℝ) := by positivity
  exact sub_pos.mpr (one_lt_exp_iff.mpr this)

theorem term_bound {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : 0 < j) :
    s*term j s ≤ exp (-(s*j/2)) := by
  let x := s*j/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h := self_le_sinh_iff.mpr hx
  rw [sinh_eq] at h
  have eq : exp (-x)*(exp (s*j)-1) = exp x-exp (-x) := by
    rw [mul_sub,mul_one,←exp_add]
    congr 2; dsimp [x]; ring
  unfold term
  rw [←mul_div_assoc,div_le_iff₀ (denominator hs j hj)]
  change s*j ≤ exp (-x)*(exp (s*j)-1)
  rw [eq]
  dsimp [x] at h
  linarith

theorem bound (K : ℕ) {s : ℝ} (hs : 0 < s) : mean K s*s^2 < 2 := by
  let r := exp (-(s/2))
  have hr : 0 < r := exp_pos _
  have lt : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have e (i : ℕ) : exp (-(s*((i+1:ℕ):ℝ)/2))=r^(i+1) := by
    dsimp [r]; rw [←Real.exp_nat_mul]; congr 1; ring
  have a : s*mean K s ≤ ∑ i ∈ range K, r^(i+1) := by
    unfold mean
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (term_bound hs (i+1) (by omega)).trans_eq (e i))
  have geo : (∑ i ∈ range K, r^(i+1))*(1-r)=r*(1-r^K) := by
    clear a
    induction K with
    | zero => simp
    | succ k ih => rw [sum_range_succ,add_mul,ih,pow_succ r k]; ring
  have g : (∑ i ∈ range K, r^(i+1)) < r/(1-r) := by
    apply (lt_div_iff₀ (by linarith)).2
    rw [geo]; nlinarith [mul_pos hr (pow_pos hr K)]
  have re : r*exp (s/2)=1 := by rw [←Real.exp_add]; simp [r]
  have lower := Real.add_one_le_exp (s/2)
  have u : s*(r/(1-r)) ≤ 2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left lower hr.le]
  nlinarith [mul_lt_mul_of_pos_left (a.trans_lt g) hs]

theorem exists_center (K m : ℕ) (hk : 1 ≤ K) (hm : 1 ≤ m) :
    ∃ s : ℝ, 0 < s ∧ mean K s=m := by
  let a := log (1+1/((m:ℝ)+1))
  have mp : 0 < (m:ℝ)+1 := by positivity
  have ap : 0 < a := log_pos (by have := one_div_pos.mpr mp; linarith)
  have ea : exp a = 1+1/((m:ℝ)+1) := exp_log (by positivity)
  have al : a ≤ 2 := by
    have small : 1/((m:ℝ)+1) ≤ 1 := (div_le_iff₀ mp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    have h := log_le_sub_one_of_pos (show 0 < 1+1/((m:ℝ)+1) by positivity)
    dsimp [a]; linarith
  have lower : (m:ℝ) ≤ mean K a := by
    have h : term 1 a ≤ mean K a := by
      apply Finset.single_le_sum (f := fun i : ℕ => term (i+1) a) (a:=0)
      · intro i _; unfold term; exact div_nonneg (by positivity) (denominator ap _ (by omega)).le
      · exact Finset.mem_range.mpr (by omega)
    simp only [term,Nat.cast_one,mul_one,ea,add_sub_cancel_left,one_div,inv_inv] at h
    linarith
  have upper : mean K 2 ≤ m := by
    have h := bound K (s:=2) (by norm_num)
    have h' : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have cont : ContinuousOn (mean K) (Icc a 2) := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro s h
    exact (denominator (ap.trans_le h.1) _ (by omega)).ne'
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' al cont ⟨upper,lower⟩
  exact ⟨s,ap.trans_le hs.1,he⟩

/-- The centered tilt supplies at least forty effective parts throughout the analytic range. -/
theorem large_center (K m : ℕ) (hk : 40 ≤ K) (hm : 3200 ≤ m) :
    ∃ s : ℝ, 0 < s ∧ mean K s=m ∧ 40 ≤ min K ⌊1/s⌋₊ := by
  obtain ⟨s,hs,h⟩ := exists_center K m (by omega) (by omega)
  have b := bound K hs
  rw [h] at b
  have mlo : (3200:ℝ) ≤ m := by exact_mod_cast hm
  have sl : s < 1/40 := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right mlo (sq_nonneg s),
      mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ s+1/40 by positivity)]
  refine ⟨s,hs,h,le_min hk (Nat.le_floor ?_)⟩
  change (40:ℝ) ≤ 1/s
  apply (le_div_iff₀ hs).mpr
  linarith
end PartitionSaddle

namespace PartitionLogChar
open Complex PartitionTilt Finset

noncomputable def factor (a : ℝ) (v : ℂ) : ℂ := log (1-(a:ℂ))-log (1-v)
noncomputable def L (K m : ℕ) (r θ : ℝ) : ℂ :=
  ((-(m:ℝ)*θ:ℝ):ℂ)*I + ∑ j ∈ range K, factor (r^(j+1)) ((point r θ)^(j+1))

theorem nonzero {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro h
  have eq := (sub_eq_zero.mp h).symm
  simp [eq] at hz

theorem exp_factor (a : ℝ) (v : ℂ) (ha : 0 ≤ a) (h : a < 1) (hv : ‖v‖ < 1) :
    exp (factor a v) = (1-(a:ℂ))/(1-v) := by
  have h' : ‖(a:ℂ)‖ < 1 := by simpa [abs_of_nonneg ha] using h
  rw [factor,Complex.exp_sub,Complex.exp_log (nonzero h'),Complex.exp_log (nonzero hv)]

theorem point_norm (r θ : ℝ) (hr : 0 ≤ r) : ‖point r θ‖=r := by
  simp [point,unitPhase,norm_mul,abs_of_nonneg hr]

theorem exponential (K m : ℕ) (r θ : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    exp (L K m r θ) = char K m r θ := by
  have prod_eq (j : ℕ) : exp (factor (r^(j+1)) ((point r θ)^(j+1))) =
      (1-(r^(j+1):ℝ):ℂ)/(1-(point r θ)^(j+1)) := by
    apply exp_factor _ _ (by positivity) (pow_lt_one₀ hr.le hr1 (by omega))
    rw [norm_pow,point_norm r θ hr.le]; exact pow_lt_one₀ hr.le hr1 (by omega)
  unfold L char
  rw [Complex.exp_add,Complex.exp_sum]
  simp only [prod_eq,Finset.prod_div_distrib,normal,den,Complex.ofReal_prod,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_pow,unitPhase]
  ring

/-- The individual Taylor coefficient, with imaginary linear drift subtracted. -/
noncomputable def atom (a t : ℝ) (n : ℕ) : ℂ :=
  ((a:ℂ)^n/(n:ℂ))*(unitPhase ((n:ℝ)*t)-1-(((n:ℝ)*t:ℝ):ℂ)*I)

theorem atom_series (a t : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    HasSum (atom a t) (factor a ((a:ℂ)*unitPhase t)-((a/(1-a)*t:ℝ):ℂ)*I) := by
  let v : ℂ := (a:ℂ)*unitPhase t
  have ha' : ‖(a:ℂ)‖ < 1 := by simpa [abs_of_nonneg ha] using ha1
  have hv : ‖v‖ < 1 := by simpa [v,unitPhase,norm_mul,abs_of_nonneg ha] using ha1
  have geom := (hasSum_geometric_of_norm_lt_one ha').mul_left ((a:ℂ)*(t:ℂ)*I)
  have shift : HasSum (fun n : ℕ => atom a t (n+1)) (factor a v-((a/(1-a)*t:ℝ):ℂ)*I) := by
    have roots := (Complex.hasSum_taylorSeries_neg_log' hv).sub (Complex.hasSum_taylorSeries_neg_log' ha')
    have value : factor a v-((a/(1-a)*t:ℝ):ℂ)*I =
        -log (1-v) - -log (1-(a:ℂ)) - (a:ℂ)*(t:ℂ)*I*(1-(a:ℂ))⁻¹ := by
      dsimp only [factor]; push_cast; simp only [div_eq_mul_inv]; ring
    rw [value]
    apply (roots.sub geom).congr_fun
    intro n
    dsimp only [atom,v]
    rw [mul_pow,phase_pow]
    push_cast
    have nz : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [nz]
    rw [pow_succ (a:ℂ) n]; ring
  have all := (hasSum_nat_add_iff 1 (f:=atom a t)).mp shift
  simpa [atom] using all

end PartitionLogChar

namespace PartitionCenteredLog
open Complex Finset PartitionLogChar PartitionTilt
noncomputable def drift (j : ℕ) (r : ℝ) := (r^j/(1-r^j))*(j:ℝ)
noncomputable def centeredFactor (a t : ℝ) : ℂ :=
  factor a ((a:ℂ)*unitPhase t)-((a/(1-a)*t:ℝ):ℂ)*I

theorem drift_saddle (j : ℕ) (s : ℝ) : drift j (Real.exp (-s))=PartitionSaddle.term j s := by
  have eq : Real.exp (-s)^j = (Real.exp (s*j))⁻¹ := by
    rw [←Real.exp_nat_mul,←Real.exp_neg]; congr 1; ring
  unfold drift PartitionSaddle.term
  rw [eq]
  by_cases zero : Real.exp (s*j)=1
  · simp [zero]
  · field_simp [(Real.exp_pos (s*j)).ne',sub_ne_zero.mpr zero]

theorem sum_saddle (K : ℕ) (s : ℝ) :
    ∑ j ∈ range K, drift (j+1) (Real.exp (-s))=PartitionSaddle.mean K s := by
  simp only [drift_saddle,PartitionSaddle.mean]

theorem sum_centered (K m : ℕ) (r θ : ℝ) (center : ∑ j ∈ range K, drift (j+1) r=m) :
    L K m r θ=∑ j ∈ range K, centeredFactor (r^(j+1)) (((j+1:ℕ):ℝ)*θ) := by
  have d (j : ℕ) : (point r θ)^(j+1)=((r^(j+1):ℝ):ℂ)*unitPhase (((j+1:ℕ):ℝ)*θ) := by
    simp only [point,mul_pow,phase_pow,Complex.ofReal_pow]
  have shift : (∑ j ∈ range K, ((r^(j+1)/(1-r^(j+1))*(((j+1:ℕ):ℝ)*θ):ℝ):ℂ)*I) =
      (((m:ℝ)*θ:ℝ):ℂ)*I := by
    rw [←Finset.sum_mul,←Complex.ofReal_sum]
    have h (j : ℕ) : r^(j+1)/(1-r^(j+1))*(((j+1:ℕ):ℝ)*θ)=drift (j+1) r*θ := by
      unfold drift; ring
    simp only [h,←Finset.sum_mul,center]
  simp only [L,centeredFactor,Finset.sum_sub_distrib,d,shift]
  push_cast; ring

theorem centered_series (K m : ℕ) (r θ : ℝ) (hr : 0 < r) (hr1 : r<1)
    (center : ∑ j ∈ range K, drift (j+1) r=m) :
    HasSum (fun n => ∑ j ∈ range K, atom (r^(j+1)) (((j+1:ℕ):ℝ)*θ) n) (L K m r θ) := by
  rw [sum_centered K m r θ center]
  apply hasSum_sum
  intro j _
  exact atom_series _ _ (by positivity) (pow_lt_one₀ hr.le hr1 (by omega))

end PartitionCenteredLog

namespace PartitionTrigRemainder
open Real Set

private theorem increasing {f d : ℝ → ℝ} (der : ∀ x, HasDerivAt f (d x) x)
    (pos : ∀ x, 0 ≤ x → 0 ≤ d x) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=d) (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr (fun y => (der y).continuousAt)).continuousOn
    · intro y _; exact (der y).hasDerivWithinAt
    · intro y hy; exact pos y (interior_subset hy)
  exact mono (by simp) hx hx

theorem sine_lower (x : ℝ) (hx : 0 ≤ x) : x-x^3/6 ≤ sin x := by
  let f := fun y : ℝ => sin y-y+y^3/6
  have d (y : ℝ) : HasDerivAt f (cos y-1+y^2/2) y := by
    dsimp only [f]; apply (((hasDerivAt_sin y).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 3 y).div_const 6)).congr_deriv
    norm_num; ring
  have h := increasing d (fun y _ => by linarith [one_sub_sq_div_two_le_cos (x:=y)]) x hx
  simp [f] at h; linarith

theorem sine_error (x : ℝ) : |sin x-x| ≤ |x|^3/6 := by
  have pos (y : ℝ) (hy : 0 ≤ y) : |sin y-y| ≤ |y|^3/6 := by
    rw [abs_of_nonpos (by linarith [le_abs_self (sin y),abs_sin_le_abs (x:=y),abs_of_nonneg hy] : sin y-y≤0),
      abs_of_nonneg hy]
    linarith [sine_lower y hy]
  rcases le_or_gt 0 x with h|h
  · exact pos x h
  · have q := pos (-x) (by linarith)
    rw [sin_neg,show -sin x- -x = -(sin x-x) by ring,abs_neg,abs_neg] at q
    exact q

theorem cosine_upper (x : ℝ) : cos x ≤ 1-x^2/2+x^4/24 := by
  have pos (z : ℝ) (hz : 0 ≤ z) : cos z ≤ 1-z^2/2+z^4/24 := by
    let f := fun y : ℝ => 1-y^2/2+y^4/24-cos y
    have d (y : ℝ) : HasDerivAt f (-y+y^3/6+sin y) y := by
      dsimp only [f]
      apply (((((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y))).congr_deriv
      norm_num; ring
    have h := increasing d (fun y hy => by linarith [sine_lower y hy]) z hz
    simp [f] at h; linarith
  rcases le_or_gt 0 x with h|h
  · exact pos x h
  · have q := pos (-x) (by linarith)
    rw [cos_neg] at q; linarith

theorem quadratic_lower (x : ℝ) (hx : |x| ≤ 2) : x^2/3 ≤ 1-cos x := by
  have h := abs_le.mp hx
  have e : x^2 ≤ 4 := by nlinarith [mul_nonneg (by linarith [h.1] : 0 ≤ x+2) (by linarith [h.2] : 0 ≤ 2-x)]
  nlinarith [cosine_upper x,mul_le_mul_of_nonneg_right e (sq_nonneg x)]

end PartitionTrigRemainder

namespace PartitionCharModulus
open Complex Finset PartitionTilt

theorem single (a t : ℝ) :
    ‖1-(a:ℂ)*unitPhase t‖^2=(1-a)^2 + 2*a*(1-Real.cos t) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal]
  have unit : Complex.normSq (unitPhase t)=1 := by
    rw [Complex.normSq_eq_norm_sq]; simp [unitPhase]
  rw [unit]
  simp only [Complex.normSq_one,one_mul,Complex.conj_re,Complex.re_ofReal_mul,unitPhase,Complex.exp_ofReal_mul_I_re]
  ring

noncomputable def step (a t : ℝ) := 1+2*a*(1-Real.cos t)/(1-a)^2

theorem factor (a t : ℝ) (ha : a < 1) :
    ‖1-(a:ℂ)*unitPhase t‖^2=(1-a)^2*step a t := by
  rw [single]
  unfold step; field_simp [(sub_pos.mpr ha).ne']

theorem product (K m : ℕ) (r θ : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ‖char K m r θ‖^2 * (∏ j ∈ range K, step (r^(j+1)) ((j+1:ℕ)*θ))=1 := by
  have d (j : ℕ) : (point r θ)^(j+1)=((r^(j+1):ℝ):ℂ)*unitPhase (((j+1:ℕ):ℝ)*θ) := by
    simp only [point,mul_pow,phase_pow,Complex.ofReal_pow]
  have fact : ‖den K (point r θ)‖^2 = (normal K r)^2*∏ j ∈ range K, step (r^(j+1)) ((j+1:ℕ)*θ) := by
    unfold den normal
    rw [norm_prod,←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [d,factor _ _ (pow_lt_one₀ hr.le hr1 (by omega))]
  have pos : 0 < normal K r := by
    exact Finset.prod_pos (fun j _ => sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by omega)))
  have step_pos (j : ℕ) : 0 < step (r^(j+1)) (((j+1:ℕ):ℝ)*θ) := by
    unfold step
    have h := Real.cos_le_one (((j+1:ℕ):ℝ)*θ)
    positivity
  have pr : 0 < ∏ j ∈ range K, step (r^(j+1)) ((j+1:ℕ)*θ) := Finset.prod_pos (fun j _ => step_pos j)
  simp only [char,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
    unitPhase,Complex.norm_exp_ofReal_mul_I,one_div,mul_pow,inv_pow]
  rw [fact]
  field_simp [pos.ne',pr.ne']
  simp only [mul_comm θ]
end PartitionCharModulus

namespace PartitionFactorMoments
open Complex PartitionLogChar PartitionCenteredLog PartitionTilt PartitionTrigRemainder

noncomputable def moment (p : ℕ) (a : ℝ) := ∑' n : ℕ, (n:ℝ)^p*a^n

theorem hasMoment (p : ℕ) (a : ℝ) (ha : 0 ≤ a) (one : a < 1) :
    HasSum (fun n : ℕ => (n:ℝ)^p*a^n) (moment p a) :=
  (summable_pow_mul_geometric_of_norm_lt_one p (by simpa [abs_of_nonneg ha] using one)).hasSum

theorem real_atom (a t : ℝ) (n : ℕ) :
    (atom a t n).re=(a^n/n)*(Real.cos (n*t)-1) := by
  have eq : atom a t n=((a^n/n:ℝ):ℂ)*(unitPhase ((n:ℝ)*t)-1-(((n:ℝ)*t:ℝ):ℂ)*I) := by
    simp [atom]
  rw [eq,Complex.re_ofReal_mul]
  have phase : (unitPhase ((n:ℝ)*t)).re=Real.cos (n*t) := Complex.exp_ofReal_mul_I_re _
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,phase]

theorem imag_atom (a t : ℝ) (n : ℕ) :
    (atom a t n).im=(a^n/n)*(Real.sin (n*t)-n*t) := by
  have eq : atom a t n=((a^n/n:ℝ):ℂ)*(unitPhase ((n:ℝ)*t)-1-(((n:ℝ)*t:ℝ):ℂ)*I) := by
    simp [atom]
  rw [eq,Complex.im_ofReal_mul]
  have phase : (unitPhase ((n:ℝ)*t)).im=Real.sin (n*t) := Complex.exp_ofReal_mul_I_im _
  simp only [Complex.sub_im,Complex.one_im,Complex.mul_I_im,Complex.ofReal_re,sub_zero,phase]

theorem real_bounds (a t : ℝ) (n : ℕ) (ha : 0 ≤ a) :
    ((n:ℝ)^1*a^n)*(-(t^2)/2) ≤ (atom a t n).re ∧
    (atom a t n).re ≤ ((n:ℝ)^1*a^n)*(-(t^2)/2)+((n:ℝ)^3*a^n)*(t^4/24) := by
  rw [real_atom]; cases n with
  | zero => simp
  | succ n =>
    let j : ℝ := (n+1:ℕ)
    have jp : 0 < j := by dsimp [j]; positivity
    have c : 0 ≤ a^(n+1)/j := by positivity
    have l := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=j*t)) c
    have u := mul_le_mul_of_nonneg_left (cosine_upper (j*t)) c
    change j^1*a^(n+1)*(-(t^2)/2) ≤ a^(n+1)/j*(Real.cos (j*t)-1) ∧ _
    constructor
    · field_simp [jp.ne'] at l ⊢; nlinarith
    · change a^(n+1)/j*(Real.cos (j*t)-1) ≤ j^1*a^(n+1)*(-(t^2)/2)+j^3*a^(n+1)*(t^4/24)
      field_simp [jp.ne'] at u ⊢; nlinarith

theorem imag_bound (a t : ℝ) (n : ℕ) (ha : 0 ≤ a) :
    |(atom a t n).im| ≤ ((n:ℝ)^2*a^n)*(|t|^3/6) := by
  rw [imag_atom,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^n/n)]
  cases n with
  | zero => simp
  | succ n =>
    let j : ℝ := (n+1:ℕ)
    have jp : 0 < j := by dsimp [j]; positivity
    change a^(n+1)/j*|Real.sin (j*t)-j*t| ≤ (j^2*a^(n+1))*(|t|^3/6)
    calc
      _ ≤ a^(n+1)/j*(|j*t|^3/6) := mul_le_mul_of_nonneg_left (sine_error _) (by positivity)
      _ = _ := by rw [abs_mul,abs_of_pos jp]; field_simp

/-- Real and imaginary Taylor estimates on the logarithm of one centered geometric factor. -/
theorem estimate (a t : ℝ) (ha : 0 ≤ a) (one : a < 1) :
    moment 1 a*(-(t^2)/2) ≤ (centeredFactor a t).re ∧
    (centeredFactor a t).re ≤ moment 1 a*(-(t^2)/2)+moment 3 a*(t^4/24) ∧
    |(centeredFactor a t).im| ≤ moment 2 a*(|t|^3/6) := by
  have s : HasSum (atom a t) (centeredFactor a t) := atom_series a t ha one
  have sr := Complex.hasSum_re s
  have si := Complex.hasSum_im s
  have lo := (hasMoment 1 a ha one).mul_right (-(t^2)/2)
  have up := lo.add ((hasMoment 3 a ha one).mul_right (t^4/24))
  have iq := (hasMoment 2 a ha one).mul_right (|t|^3/6)
  refine ⟨hasSum_le (fun n => (real_bounds a t n ha).1) lo sr,
    hasSum_le (fun n => (real_bounds a t n ha).2) sr up,abs_le.mpr ⟨?_,?_⟩⟩
  · exact hasSum_le (fun n => (abs_le.mp (imag_bound a t n ha)).1) iq.neg si
  · exact hasSum_le (fun n => (abs_le.mp (imag_bound a t n ha)).2) si iq
end PartitionFactorMoments

namespace PartitionMomentClosed
open PartitionFactorMoments

theorem first (a : ℝ) (ha : 0 ≤ a) (one : a < 1) : moment 1 a = a/(1-a)^2 := by
  simpa only [moment,pow_one] using tsum_coe_mul_geometric_of_norm_lt_one (r:=a) (by simpa [abs_of_nonneg ha] using one)

private theorem shifted (p : ℕ) (hp : 0<p) (a : ℝ) (ha : 0 ≤ a) (one : a<1) :
    HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)^p*a^(n+1)) (moment p a) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasMoment p a ha one)
  simpa [Nat.ne_of_gt hp] using h

theorem second (a : ℝ) (ha : 0 ≤ a) (one : a < 1) : moment 2 a = a*(1+a)/(1-a)^3 := by
  have g := hasSum_geometric_of_norm_lt_one (ξ:=a) (by simpa [abs_of_nonneg ha] using one)
  have f := (hasMoment 1 a ha one).mul_left 2
  have expn := (((hasMoment 2 a ha one).add f).add g).mul_right a
  have e : moment 2 a = ((moment 2 a + 2*moment 1 a)+(1-a)⁻¹)*a := by
    apply (shifted 2 (by decide) a ha one).unique
    apply expn.congr_fun
    intro n
    simp only [Nat.cast_add,Nat.cast_one,pow_succ a n,pow_one]
    ring
  rw [first a ha one] at e
  field_simp [(sub_pos.mpr one).ne'] at e ⊢
  linear_combination e

theorem third (a : ℝ) (ha : 0 ≤ a) (one : a < 1) : moment 3 a = a*(1+4*a+a^2)/(1-a)^4 := by
  have g := hasSum_geometric_of_norm_lt_one (ξ:=a) (by simpa [abs_of_nonneg ha] using one)
  have f := (hasMoment 1 a ha one).mul_left 3
  have f' := (hasMoment 2 a ha one).mul_left 3
  have expn := ((((hasMoment 3 a ha one).add f').add f).add g).mul_right a
  have e : moment 3 a = (((moment 3 a + 3*moment 2 a)+3*moment 1 a)+(1-a)⁻¹)*a := by
    apply (shifted 3 (by decide) a ha one).unique
    apply expn.congr_fun
    intro n
    simp only [Nat.cast_add,Nat.cast_one,pow_succ a n,pow_one]
    ring
  rw [first a ha one,second a ha one] at e
  field_simp [(sub_pos.mpr one).ne'] at e ⊢
  linear_combination e
end PartitionMomentClosed

namespace PartitionCumulant
open PartitionFactorMoments PartitionCenteredLog PartitionLogChar Finset

noncomputable def cumulant (K q : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ range K, (((j+1:ℕ):ℝ)^q * moment (q-1) (r^(j+1)))

theorem bounds (K m : ℕ) (r θ : ℝ) (hr : 0<r) (one : r<1)
    (c : ∑ j ∈ range K, drift (j+1) r=m) :
    -cumulant K 2 r*θ^2/2 ≤ (L K m r θ).re ∧
    (L K m r θ).re ≤ -cumulant K 2 r*θ^2/2+cumulant K 4 r*θ^4/24 ∧
    |(L K m r θ).im| ≤ cumulant K 3 r*|θ|^3/6 := by
  let A (j : ℕ) := centeredFactor (r^(j+1)) (((j+1:ℕ):ℝ)*θ)
  have e (j : ℕ) := estimate (r^(j+1)) (((j+1:ℕ):ℝ)*θ) (pow_nonneg hr.le _) (pow_lt_one₀ hr.le one (by omega))
  have l (j : ℕ) : ((((j+1:ℕ):ℝ)^2*moment 1 (r^(j+1)))*(-θ^2/2)) ≤ (A j).re := by
    convert (e j).1 using 1 <;> ring
  have u (j : ℕ) : (A j).re ≤ (((j+1:ℕ):ℝ)^2*moment 1 (r^(j+1)))*(-θ^2/2)+
      (((j+1:ℕ):ℝ)^4*moment 3 (r^(j+1)))*(θ^4/24) := by
    convert (e j).2.1 using 1 <;> ring
  have w (j : ℕ) : |(A j).im| ≤ (((j+1:ℕ):ℝ)^3*moment 2 (r^(j+1)))*(|θ|^3/6) := by
    have h := (e j).2.2
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (j+1))] at h
    convert h using 1 <;> ring
  have logs : L K m r θ=∑ j ∈ range K, A j := sum_centered K m r θ c
  rw [logs,Complex.re_sum,Complex.im_sum]
  have lower := Finset.sum_le_sum (s:=range K) (fun j _ => l j)
  have upper := Finset.sum_le_sum (s:=range K) (fun j _ => u j)
  have imVal := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=range K) (fun j _ => w j))
  simp only [Finset.sum_add_distrib,←Finset.sum_mul] at lower upper imVal
  change (∑ j ∈ range K, ((j+1:ℕ):ℝ)^2*moment 1 (r^(j+1)))*(-θ^2/2) ≤ _ at lower
  change _ ≤ (∑ j ∈ range K, ((j+1:ℕ):ℝ)^2*moment 1 (r^(j+1)))*(-θ^2/2)+
      (∑ j ∈ range K, ((j+1:ℕ):ℝ)^4*moment 3 (r^(j+1)))*(θ^4/24) at upper
  change _ ≤ (∑ j ∈ range K, ((j+1:ℕ):ℝ)^3*moment 2 (r^(j+1)))*(|θ|^3/6) at imVal
  change cumulant K 2 r*(-θ^2/2) ≤ _ at lower
  change _ ≤ cumulant K 2 r*(-θ^2/2)+cumulant K 4 r*(θ^4/24) at upper
  change _ ≤ cumulant K 3 r*(|θ|^3/6) at imVal
  exact ⟨by linarith,by linarith,by linarith⟩
end PartitionCumulant

/-! Certified uniform moment bounds for the restricted-partition Fourier integral. -/

namespace PartitionMomentShape
open Real PartitionMomentClosed PartitionFactorMoments

noncomputable def g (q : ℕ) (t : ℝ) := t^q*moment (q-1) (exp (-t))

theorem two_exp (t : ℝ) (ht : 0<t) : g 2 t=t^2*exp t/(exp t-1)^2 := by
  have e := exp_pos t
  have h : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  unfold g; rw [show 2-1=1 by decide,first _ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)),exp_neg]
  field_simp [e.ne',h.ne']

theorem two_hyp (t : ℝ) (ht : 0<t) : g 2 t = ((t/2)/sinh (t/2))^2 := by
  let x := t/2
  have h : exp t=exp x*exp x := by rw [←exp_add]; dsimp [x]; congr 1; ring
  have a := exp_pos x
  have b : 1 < exp x := one_lt_exp_iff.mpr (by dsimp [x]; linarith)
  have c : exp x*exp x ≠ 1 := by nlinarith [mul_lt_mul_of_pos_left b a]
  rw [two_exp t ht,h]
  change _=(x/sinh x)^2
  rw [sinh_eq,exp_neg]
  field_simp [a.ne',sub_ne_zero.mpr c]
  dsimp only [x]; ring

theorem ratio_series (x : ℝ) (hx : 0<x) :
    HasSum (fun n : ℕ => x^(2*n)/((2*n+1).factorial:ℝ)) (sinh x/x) := by
  apply ((Real.hasSum_sinh x).div_const x).congr_fun
  intro n
  rw [pow_succ]; field_simp

theorem two_decreases {s t : ℝ} (hs : 0<s) (st : s ≤ t) : g 2 t ≤ g 2 s := by
  have ht := hs.trans_le st
  have a : 0<s/2 := by positivity
  have b : 0<t/2 := by positivity
  have up : sinh (s/2)/(s/2) ≤ sinh (t/2)/(t/2) := by
    exact hasSum_le (fun n => div_le_div_of_nonneg_right (pow_le_pow_left₀ a.le (by linarith) _) (by positivity))
      (ratio_series _ a) (ratio_series _ b)
  have inv := one_div_le_one_div_of_le (div_pos (sinh_pos_iff.mpr a) a) up
  simp only [one_div_div] at inv
  rw [two_hyp t ht,two_hyp s hs]
  exact pow_le_pow_left₀ (div_nonneg b.le (sinh_pos_iff.mpr b).le) inv _

theorem two_unit (t : ℝ) (ht : 0<t) : 0 < g 2 t ∧ g 2 t ≤ 1 := by
  have hp : 0<t/2 := by positivity
  rw [two_hyp t ht]
  have a : 0<(t/2)/sinh (t/2) := div_pos hp (sinh_pos_iff.mpr hp)
  have b : (t/2)/sinh (t/2) ≤ 1 := (div_le_one (sinh_pos_iff.mpr hp)).mpr (self_le_sinh_iff.mpr hp.le)
  exact ⟨sq_pos_of_pos a,by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(t/2)/sinh (t/2)) (by linarith : 0 ≤ 1+(t/2)/sinh (t/2))]⟩

theorem lower_one (t : ℝ) (ht : 0<t) (le : t≤1) : 9/10 ≤ g 2 t := by
  apply le_trans _ (two_decreases ht le)
  rw [two_exp 1 (by norm_num)]
  have a : (2.718:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have b : exp 1 ≤ (2.719:ℝ) := by linarith [exp_one_lt_d9]
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ exp 1+2.719-2 by linarith)]

theorem lower_two (t : ℝ) (ht : 0<t) (le : t≤2) : 7/10 ≤ g 2 t := by
  apply le_trans _ (two_decreases ht le)
  rw [two_exp 2 (by norm_num)]
  have e : exp 2=exp 1*exp 1 := by rw [←exp_add]; norm_num
  have a : (7.38:ℝ) ≤ exp 2 := by rw [e]; nlinarith [sq_nonneg (exp 1-2.718),exp_one_gt_d9]
  have b : exp 2 ≤ (7.40:ℝ) := by
    rw [e]; nlinarith [mul_nonneg (show 0 ≤ 2.719-exp 1 by linarith [exp_one_lt_d9])
      (show 0 ≤ 2.719+exp 1 by positivity)]
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ exp 2+7.40-2 by linarith)]
end PartitionMomentShape

namespace PartitionShortMoments
open Real Set PartitionMomentShape PartitionMomentClosed PartitionFactorMoments

private theorem positive_from_zero {f d : ℝ → ℝ} (der : ∀ x, HasDerivAt f (d x) x) (hz : f 0=0)
    (pos : ∀ x, 0 ≤ x → 0 ≤ d x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=d) (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr (fun y => (der y).continuousAt)).continuousOn
    · intro y _; exact (der y).hasDerivWithinAt
    · intro y hy; exact pos y (interior_subset hy)
  simpa only [hz] using mono (by simp) hx hx

theorem coth_bound {x : ℝ} (hx : 0≤x) : 3*x*cosh x ≤ (3+x^2)*sinh x := by
  have h (y : ℝ) (hy : 0≤y) : 0≤y*cosh y-sinh y := by
    have d (t : ℝ) : HasDerivAt (fun v => v*cosh v-sinh v) (t*sinh t) t := by
      apply (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv
      simp
    exact positive_from_zero d (by simp) (fun t ht => mul_nonneg ht (sinh_nonneg_iff.mpr ht)) hy
  have d (t : ℝ) : HasDerivAt (fun v => (3+v^2)*sinh v-3*v*cosh v) (t*(t*cosh t-sinh t)) t := by
    apply ((((hasDerivAt_const t (3:ℝ)).add (hasDerivAt_pow 2 t)).mul (hasDerivAt_sinh t)).sub
      (((hasDerivAt_id t).const_mul 3).mul (hasDerivAt_cosh t))).congr_deriv
    simp; ring
  exact sub_nonneg.mp (positive_from_zero d (by simp) (fun t ht => mul_nonneg ht (h t ht)) hx)

theorem three_hyp (t : ℝ) (ht : 0<t) : g 3 t = g 2 t*(t*cosh (t/2)/sinh (t/2)) := by
  have a : 0 < exp (-t) := exp_pos _
  have b : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have x : exp (-t)=((exp (t/2))^2)⁻¹ := by rw [exp_neg,pow_two,←exp_add]; congr 2; ring
  have e := exp_pos (t/2)
  have e1 : 1 < exp (t/2) := one_lt_exp_iff.mpr (by linarith)
  have non : exp (t/2)^2-1≠0 := by nlinarith [mul_lt_mul_of_pos_left e1 e]
  unfold g
  rw [show 3-1=2 by decide,show 2-1=1 by decide,second _ a.le b,first _ a.le b,
    x,cosh_eq,sinh_eq,exp_neg]
  field_simp [e.ne',non]

theorem four_alg (t : ℝ) (ht : 0<t) : g 4 t = g 2 t*(t^2+6*g 2 t) := by
  have a := exp_pos (-t)
  have b : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  unfold g
  rw [show 4-1=3 by decide,show 2-1=1 by decide,third _ a.le b,first _ a.le b]
  field_simp [(sub_pos.mpr b).ne']; ring

theorem short (t : ℝ) (ht : 0<t) (bound : t≤2) : g 3 t ≤ (8/3)*g 2 t ∧ g 4 t ≤ 10*g 2 t := by
  obtain ⟨gp,gu⟩ := two_unit t ht
  have sq : t^2 ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2-t by linarith) (show 0 ≤ 2+t by linarith)]
  have hp : 0 < sinh (t/2) := sinh_pos_iff.mpr (by linarith)
  have rat : t*cosh (t/2)/sinh (t/2) ≤ 8/3 := by
    apply (div_le_iff₀ hp).mpr
    have h := coth_bound (x:=t/2) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right sq hp.le]
  constructor
  · rw [three_hyp t ht,mul_comm (8/3)]; exact mul_le_mul_of_nonneg_left rat gp.le
  · rw [four_alg t ht,mul_comm 10]; exact mul_le_mul_of_nonneg_left (by linarith) gp.le
end PartitionShortMoments

namespace PartitionVariance
open PartitionMomentShape PartitionFactorMoments PartitionCumulant Real Finset

noncomputable def W (K q : ℕ) (s : ℝ) := ∑ j ∈ range K, g q (s*(j+1:ℕ))

theorem scaling (K q : ℕ) (s : ℝ) : W K q s=s^q*cumulant K q (exp (-s)) := by
  unfold W cumulant
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq : exp (-(s*((j+1:ℕ):ℝ)))=exp (-s)^(j+1) := by rw [←exp_nat_mul]; congr 1; ring
  simp only [g,eq,mul_pow,mul_assoc]

theorem lower (J K : ℕ) {s : ℝ} (hs : 0<s) (cap : J≤K) (u : s*J≤1) :
    (9/10:ℝ)*J ≤ W K 2 s := by
  have a : (∑ j ∈ range J, (9/10:ℝ)) ≤ W J 2 s := by
    apply Finset.sum_le_sum
    intro j hj
    have le : j+1 ≤ J := Finset.mem_range.mp hj
    exact lower_one _ (by positivity) ((mul_le_mul_of_nonneg_left (by exact_mod_cast le) hs.le).trans u)
  have b : W J 2 s ≤ W K 2 s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono cap)
    intro j _ _; exact (two_unit _ (by positivity)).1.le
  simpa [mul_comm] using a.trans b

theorem lower_twice (J K : ℕ) {s : ℝ} (hs : 0<s) (cap : 2*J≤K) (u : s*J≤1) :
    (16/10:ℝ)*J ≤ W K 2 s := by
  have a := lower J J hs (le_refl _) u
  have b : (∑ j ∈ range J, (7/10:ℝ)) ≤ ∑ j ∈ range J, g 2 (s*((J+j+1:ℕ):ℝ)) := by
    apply Finset.sum_le_sum
    intro j hj
    have jle : J+j+1 ≤ 2*J := by have := Finset.mem_range.mp hj; omega
    have jl : ((J+j+1:ℕ):ℝ) ≤ 2*(J:ℝ) := by exact_mod_cast jle
    apply lower_two _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left jl hs.le]
  have eq : W (J+J) 2 s = W J 2 s + ∑ j ∈ range J, g 2 (s*((J+j+1:ℕ):ℝ)) := by
    exact Finset.sum_range_add _ _ _
  have c : W (J+J) 2 s ≤ W K 2 s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro j _ _; exact (two_unit _ (by positivity)).1.le
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  rw [eq] at c
  linarith
end PartitionVariance

namespace PartitionVarianceFour
open Real Finset PartitionMomentShape PartitionVariance
private theorem floor_bound (n : ℕ) (c A B : ℝ) (hc : 0≤c) (hn : 0<n)
    (a : A ≤ exp n) (b : exp n ≤ B) (cert : c*(B-1)^2 ≤ (n:ℝ)^2*A)
    (t : ℝ) (ht : 0<t) (hi : t≤n) : c≤g 2 t := by
  apply le_trans _ (two_decreases ht hi)
  rw [two_exp n (by positivity)]
  have h : 0<exp n-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  apply (le_div_iff₀ (sq_pos_of_pos h)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le (by linarith) 2) hc).trans
    (cert.trans (mul_le_mul_of_nonneg_left a (by positivity)))

theorem third_lower (t : ℝ) (ht : 0<t) (hi : t≤3) : (49/100:ℝ)≤g 2 t := by
  apply floor_bound 3 _ 20.08 20.10 (by norm_num) (by decide) _ _ (by norm_num) t ht hi
  · change _ ≤ exp 3
    rw [show exp 3=exp 1^3 by rw [←exp_nat_mul]; norm_num]
    exact (by norm_num : (20.08:ℝ) ≤ 2.71828^3).trans (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.71828:ℝ) ≤ exp 1) _)
  · norm_num; rw [show exp 3=exp 1^3 by rw [←exp_nat_mul]; norm_num]
    exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1≤2.71829) 3).trans (by norm_num)

theorem fourth_lower (t : ℝ) (ht : 0<t) (hi : t≤4) : (30/100:ℝ)≤g 2 t := by
  apply floor_bound 4 _ 54.59 54.61 (by norm_num) (by decide) _ _ (by norm_num) t ht hi
  · change _ ≤ exp 4
    rw [show exp 4=exp 1^4 by rw [←exp_nat_mul]; norm_num]
    exact (by norm_num : (54.59:ℝ) ≤ 2.71828^4).trans (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.71828:ℝ) ≤ exp 1) _)
  · norm_num; rw [show exp 4=exp 1^4 by rw [←exp_nat_mul]; norm_num]
    exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1≤2.71829) 4).trans (by norm_num)

private theorem block (J b : ℕ) (c s : ℝ) (hs : 0<s) (u : s*J≤1)
    (low : ∀ t : ℝ, 0<t → t≤((b+1:ℕ):ℝ) → c≤g 2 t) :
    W (b*J) 2 s+c*J ≤ W ((b+1)*J) 2 s := by
  have a : (∑ j ∈ range J, c) ≤ ∑ j ∈ range J, g 2 (s*((b*J+j+1:ℕ):ℝ)) := by
    apply Finset.sum_le_sum
    intro j mem
    have h : b*J+j+1 ≤ (b+1)*J := by rw [Nat.add_mul]; have := Finset.mem_range.mp mem; omega
    have he : ((b*J+j+1:ℕ):ℝ) ≤ (b+1:ℕ)* (J:ℝ) := by exact_mod_cast h
    apply low _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left he hs.le,
      mul_le_mul_of_nonneg_left u (show 0≤((b+1:ℕ):ℝ) by positivity)]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
  unfold W
  rw [Nat.add_mul,Nat.one_mul,Finset.sum_range_add]
  linarith

theorem four (J K : ℕ) (s : ℝ) (hs : 0<s) (hk : 4*J≤K) (u : s*J≤1) :
    (239/100:ℝ)*J ≤ W K 2 s := by
  have a := lower_twice J (2*J) hs (le_refl _) u
  have b := block J 2 (49/100) s hs u (by simpa using third_lower)
  have c := block J 3 (30/100) s hs u (by simpa using fourth_lower)
  have d : W (4*J) 2 s ≤ W K 2 s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    intro j _ _; exact (two_unit _ (by positivity)).1.le
  linarith

theorem average (f : ℕ → ℝ) (anti : Antitone f) (k r : ℕ) :
    (k:ℝ)*(∑ j ∈ range (k+r), f j) ≤ ((k+r:ℕ):ℝ)*(∑ j ∈ range k, f j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a : (∑ j ∈ range k, f (k+r)) ≤ ∑ j ∈ range k, f j :=
      Finset.sum_le_sum (fun j mem => anti (by have := Finset.mem_range.mp mem; omega))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
    rw [show k+(r+1)=k+r+1 by omega,Finset.sum_range_succ,Nat.cast_succ]
    nlinarith

theorem intermediate (J K : ℕ) (s : ℝ) (hs : 0<s) (hj : 0<J) (hk : K≤4*J) (u : s*J≤1) :
    (59/100:ℝ)*K ≤ W K 2 s := by
  let f := fun j : ℕ => g 2 (s*((j+1:ℕ):ℝ))
  have anti : Antitone f := by
    intro i j h
    exact two_decreases (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ h) hs.le)
  have a := average f anti K (4*J-K)
  rw [show K+(4*J-K)=4*J by omega] at a
  change (K:ℝ)*W (4*J) 2 s ≤ ((4*J:ℕ):ℝ)*W K 2 s at a
  push_cast at a
  have l := mul_le_mul_of_nonneg_left (four J (4*J) s hs (le_refl _) u) (Nat.cast_nonneg (α:=ℝ) K)
  have jp : 0<(J:ℝ) := by exact_mod_cast hj
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) jp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) jp.le]
end PartitionVarianceFour

namespace PartitionHigherMoment
open PartitionFactorMoments PartitionMomentClosed

theorem fourth (a : ℝ) (ha : 0 ≤ a) (one : a < 1) :
    moment 4 a = a*(1+11*a+11*a^2+a^3)/(1-a)^5 := by
  have g := hasSum_geometric_of_norm_lt_one (ξ:=a) (by simpa [abs_of_nonneg ha] using one)
  have sh : HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)^4*a^(n+1)) (moment 4 a) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (hasMoment 4 a ha one)
  have f := (hasMoment 1 a ha one).mul_left 4
  have f' := (hasMoment 2 a ha one).mul_left 6
  have f'' := (hasMoment 3 a ha one).mul_left 4
  have h := (((((hasMoment 4 a ha one).add f'').add f').add f).add g).mul_right a
  have e : moment 4 a = ((((moment 4 a+4*moment 3 a)+6*moment 2 a)+4*moment 1 a)+(1-a)⁻¹)*a := by
    apply sh.unique
    apply h.congr_fun
    intro n
    simp only [Nat.cast_add,Nat.cast_one,pow_succ a n,pow_one]
    ring
  rw [first a ha one,second a ha one,third a ha one] at e
  field_simp [(sub_pos.mpr one).ne'] at e ⊢
  linear_combination e
end PartitionHigherMoment

namespace PartitionMomentPolynomial

abbrev P := List ℤ
def ev : P → ℝ → ℝ
  | [],_ => 0
  | a::p,x => a+x*ev p x

def plus : P → P → P
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def scale (a : ℤ) (p : P) : P := p.map (a*·)
def times : P → P → P
  | [], _ => []
  | a::p,q => plus (scale a q) (0::times p q)
def power (p : P) : ℕ → P
  | 0 => [1]
  | n+1 => times p (power p n)
def geom (p : P) : ℕ → P
  | 0 => []
  | n+1 => plus (geom p n) (power p n)

theorem eval_plus (p q : P) (x : ℝ) : ev (plus p q) x=ev p x+ev q x := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,ev]
    | cons b q => simp only [plus,ev,ih,Int.cast_add]; ring

theorem eval_scale (a : ℤ) (p : P) (x : ℝ) : ev (scale a p) x=a*ev p x := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih =>
    change ((a*b:ℤ):ℝ)+x*ev (scale a p) x=a*((b:ℝ)+x*ev p x)
    rw [ih,Int.cast_mul]; ring

theorem eval_times (p q : P) (x : ℝ) : ev (times p q) x=ev p x*ev q x := by
  induction p with
  | nil => simp [times,ev]
  | cons a p ih => rw [times,eval_plus,eval_scale]; simp only [ev,Int.cast_zero,zero_add,ih]; ring

theorem eval_power (p : P) (n : ℕ) (x : ℝ) : ev (power p n) x=(ev p x)^n := by
  induction n with
  | zero => simp [power,ev]
  | succ n ih => rw [power,eval_times,ih,pow_succ]; ring

theorem eval_geom (p : P) (n : ℕ) (x : ℝ) :
    ev (geom p n) x = ∑ i ∈ Finset.range n, (ev p x)^i := by
  induction n with
  | zero => simp [geom,ev]
  | succ n ih => rw [geom,eval_plus,eval_power,ih,Finset.sum_range_succ]

def test (lo hi : P) : Bool := (plus hi (scale (-1) lo)).all (fun z => decide (0≤z))
theorem sound (lo hi : P) (x : ℝ) (hx : 0≤x) (cert : test lo hi=true) : ev lo x ≤ ev hi x := by
  have pos (p : P) (c : p.all (fun z => decide (0≤z))=true) : 0≤ev p x := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      obtain ⟨aok,ps⟩ := Bool.and_eq_true_iff.mp c
      have az := of_decide_eq_true aok
      exact add_nonneg (by exact_mod_cast az) (mul_nonneg hx (ih ps))
  have e := pos _ cert
  rw [eval_plus,eval_scale] at e
  push_cast at e; linarith

def Y : P := [1,1]
def Z : P := power Y 32
def D : P := times Y (geom (power Y 2) 16)
def numer3 := plus Z (power Z 2)
def numer4 := plus (plus Z (scale 4 (power Z 2))) (power Z 3)
def numer5 := plus (plus (plus Z (scale 11 (power Z 2))) (scale 11 (power Z 3))) (power Z 4)

private def cert3 : test (scale (100*16^3) numer3) (scale 201 (power D 3))=true := by decide +kernel
private def cert4 : test (scale (100*16^4) numer4) (scale 619 (power D 4))=true := by decide +kernel
private def cert5 : test (scale (10*16^5) numer5) (scale 261 (power D 5))=true := by decide +kernel

/-- Three rational upper bounds proved by coefficient comparisons in y−1. -/
theorem bounds (y : ℝ) (hy : 1≤y) :
    let z := y^32
    let d := y*(∑ i ∈ Finset.range 16, (y^2)^i)
    100*16^3*(z+z^2) ≤ 201*d^3 ∧
    100*16^4*(z+4*z^2+z^3) ≤ 619*d^4 ∧
    10*16^5*(z+11*z^2+11*z^3+z^4) ≤ 261*d^5 := by
  have a := sound _ _ (y-1) (by linarith) cert3
  have b := sound _ _ (y-1) (by linarith) cert4
  have c := sound _ _ (y-1) (by linarith) cert5
  have v : ev Y (y-1)=y := by simp [Y,ev]
  simp only [numer3,numer4,numer5,eval_plus,eval_scale,eval_power,eval_times,D,eval_geom,Z,v,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at a b c
  exact ⟨a,b,c⟩
end PartitionMomentPolynomial

open Real Finset
namespace PartitionGlobalMoments
open PartitionMomentShape PartitionFactorMoments PartitionMomentClosed PartitionHigherMoment

private theorem scaled_bound (q : ℕ) (v d N C : ℝ) (hv : 0≤v) (hd : 0<d) (hn : 0≤N)
    (ratio : v≤16/d) (h : 16^q*N≤C*d^q) : v^q*N≤C := by
  calc
    _ ≤ (16/d)^q*N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv ratio _) hn
    _ = (16^q*N)/d^q := by rw [div_pow]; ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hd _)).mpr h

theorem universal (t : ℝ) (ht : 0<t) : g 3 t ≤ 201/100 ∧ g 4 t ≤ 619/100 ∧ g 5 t ≤ 261/10 := by
  let y := exp (t/32)
  let z := exp t
  let G := ∑ i ∈ range 16, (y^2)^i
  let d := y*G
  have hy : 1<y := one_lt_exp_iff.mpr (by positivity)
  have yp : 0<y := (by positivity : (0:ℝ)<1).trans hy
  have hz : 1<z := one_lt_exp_iff.mpr ht
  have zp : 0<z := (by positivity : (0:ℝ)<1).trans hz
  have eq : y^32=z := by dsimp [y,z]; rw [←Real.exp_nat_mul]; congr 1; norm_num; ring
  have Gp : 0<G := Finset.sum_pos (fun j _ => by positivity) (by simp)
  have dp : 0<d := mul_pos yp Gp
  have eqG : G*(y^2-1) = z-1 := by
    dsimp only [G]; rw [geom_sum_mul,←pow_mul]; exact congrArg (·-1) eq
  have tlim : t*y ≤ 16*(y^2-1) := by
    have h := Real.self_le_sinh_iff.mpr (show 0≤t/32 by positivity)
    rw [Real.sinh_eq,Real.exp_neg] at h
    change t/32 ≤ (y-y⁻¹)/2 at h
    field_simp [yp] at h
    nlinarith
  have vlim : t/(z-1) ≤ 16/d := by
    rw [div_le_div_iff₀ (sub_pos.mpr hz) dp,←eqG]; dsimp only [d]
    nlinarith [mul_le_mul_of_nonneg_right tlim Gp.le]
  have h := PartitionMomentPolynomial.bounds y hy.le
  change _ ∧ _ ∧ _ at h
  obtain ⟨a,b,c⟩ := h
  rw [eq] at a b c
  change 100*16^3*(z+z^2) ≤ 201*d^3 at a
  change 100*16^4*(z+4*z^2+z^3) ≤ 619*d^4 at b
  change 10*16^5*(z+11*z^2+11*z^3+z^4) ≤ 261*d^5 at c
  have vp : 0 ≤ t/(z-1) := div_nonneg ht.le (sub_pos.mpr hz).le
  have A := scaled_bound 3 _ d (z+z^2) (201/100) vp dp (by positivity) vlim (by linarith)
  have B := scaled_bound 4 _ d (z+4*z^2+z^3) (619/100) vp dp (by positivity) vlim (by linarith)
  have C := scaled_bound 5 _ d (z+11*z^2+11*z^3+z^4) (261/10) vp dp (by positivity) vlim (by linarith)
  have ea := exp_pos (-t)
  have eb : exp (-t)<1 := exp_lt_one_iff.mpr (by linarith)
  have ex : exp (-t)=z⁻¹ := Real.exp_neg t
  unfold g
  rw [show 3-1=2 by decide,show 4-1=3 by decide,show 5-1=4 by decide,
    second _ ea.le eb,third _ ea.le eb,fourth _ ea.le eb,ex]
  refine ⟨le_trans (le_of_eq ?_) A,le_trans (le_of_eq ?_) B,le_trans (le_of_eq ?_) C⟩ <;>
    field_simp [zp.ne',(sub_pos.mpr hz).ne'] <;> ring
end PartitionGlobalMoments

namespace PartitionMomentSum
open Real Finset PartitionMomentShape PartitionVariance PartitionFactorMoments

/-- Interchanging the finite part-size sum and the geometric series loses
at most the reciprocal-square sum. This avoids a quadrature-error estimate. -/
theorem global (K q : ℕ) (hq : 2≤q) (s C : ℝ) (hs : 0<s)
    (cap : ∀ t : ℝ, 0<t → g (q+1) t ≤ C) : s*W K q s ≤ C*(π^2/6) := by
  let f (j n : ℕ) := s*(s*((j+1:ℕ):ℝ))^q*((n:ℝ)^(q-1)*exp (-(s*((j+1:ℕ):ℝ)))^n)
  have hsum (j : ℕ) : HasSum (f j) (s*g q (s*((j+1:ℕ):ℝ))) := by
    have ep : exp (-(s*((j+1:ℕ):ℝ))) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hs (by positivity)))
    have h := (hasMoment (q-1) _ (exp_pos _).le ep).mul_left (s*(s*((j+1:ℕ):ℝ))^q)
    simpa only [f,g,mul_assoc] using h
  have all : HasSum (fun n => ∑ j ∈ range K, f j n) (s*W K q s) := by
    unfold W; rw [Finset.mul_sum]
    exact hasSum_sum (fun j _ => hsum j)
  have z := hasSum_zeta_two.mul_left C
  apply hasSum_le _ all z
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [f,zero_pow (show q-1≠0 by omega)]
  have tpos : 0<s*(n:ℝ) := by positivity
  let a := exp (-(s*(n:ℝ)))
  have ap : 0<a := exp_pos _
  have ab : a<1 := exp_lt_one_iff.mpr (by linarith)
  have hle : (∑ j ∈ range K, ((j+1:ℕ):ℝ)^q*a^(j+1)) ≤ moment q a := by
    have e := (hasMoment q a ap.le ab).summable.sum_le_tsum (range (K+1)) (fun i _ => by positivity)
    rw [sum_range_succ'] at e
    simpa only [moment,Nat.cast_zero,zero_pow (by omega : q≠0),zero_mul,add_zero] using e
  have eq (j : ℕ) : exp (-(s*((j+1:ℕ):ℝ)))^n=a^(j+1) := by
    dsimp [a]; rw [←exp_nat_mul,←exp_nat_mul]; congr 1; ring
  have termwise (j : ℕ) : f j n=(s^(q+1)*(n:ℝ)^(q-1))*(((j+1:ℕ):ℝ)^q*a^(j+1)) := by
    unfold f; rw [eq,mul_pow,pow_succ]; ring
  simp only [termwise,←Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have B := cap (s*(n:ℝ)) tpos
  change (s*(n:ℝ))^(q+1)*moment ((q+1)-1) a≤C at B
  simp only [Nat.add_sub_cancel,mul_pow] at B
  have np : 0 < (n:ℝ)^2 := by positivity
  rw [one_div,←div_eq_mul_inv,le_div_iff₀ np]
  have pw : (n:ℝ)^(q+1)=(n:ℝ)^(q-1)*(n:ℝ)^2 := by rw [←pow_add]; congr 1; omega
  rw [pw] at B
  linear_combination B

theorem zeta_bound : π^2/6 ≤ (33/20:ℝ) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr pi_lt_d4.le) (show 0 ≤ 3.1416+π by positivity)]

end PartitionMomentSum

namespace PartitionMomentBudget
open Real Finset PartitionMomentShape PartitionVariance PartitionVarianceFour
open PartitionMomentSum PartitionGlobalMoments PartitionFactorMoments

theorem w_nonneg (K q : ℕ) (s : ℝ) (hs : 0<s) : 0 ≤ W K q s := by
  apply Finset.sum_nonneg
  intro j _; unfold g moment; exact mul_nonneg (by positivity) (tsum_nonneg (fun n => by positivity))

private theorem wide (K J q : ℕ) (hq : 2≤q) (s C : ℝ) (hs : 0<s) (hc : 0≤C)
    (supply : 1 ≤ s*((J:ℝ)+1)) (bound : ∀ t : ℝ, 0<t → g (q+1) t ≤ C) :
    W K q s ≤ C*(33/20)*((J:ℝ)+1) := by
  have a := (global K q hq s C hs bound).trans (mul_le_mul_of_nonneg_left zeta_bound hc)
  have b := mul_le_mul_of_nonneg_right supply (w_nonneg K q s hs)
  have c := mul_le_mul_of_nonneg_right a (show 0≤(J:ℝ)+1 by positivity)
  nlinarith

theorem all_bounds (J K : ℕ) (s : ℝ) (hs : 0<s) (J40 : 40≤J) (cap : J≤K)
    (one : s*J≤1) (full : J<K → 1 ≤ s*((J:ℝ)+1)) :
    (9/10:ℝ)*J ≤ W K 2 s ∧ W K 2 s ≤ (345/100:ℝ)*J ∧
    W K 3 s ≤ (45/100:ℝ)*W K 2 s*sqrt (W K 2 s) ∧
    W K 4 s ≤ (if K≤2*J then (28/100:ℝ) else 20/100)*(W K 2 s)^2 := by
  have jr : (40:ℝ) ≤ J := by exact_mod_cast J40
  have base := lower J K hs cap one
  have W0 : 0 ≤ W K 2 s := by linarith
  have sq := Real.sq_sqrt W0
  have vUpper : W K 2 s ≤ (345/100:ℝ)*J := by
    by_cases eq : K=J
    · have h : W K 2 s ≤ ∑ j ∈ range K, (1:ℝ) := by
        exact Finset.sum_le_sum (fun j _ => (two_unit _ (by positivity)).2)
      simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using (by
        simp only [sum_const,card_range,nsmul_eq_mul,mul_one,eq] at h ⊢; linarith :
        W K 2 s ≤ 345/100*(J:ℝ))
    · have b := wide K J 2 (by decide) s (201/100) hs (by norm_num) (full (by omega))
          (fun t ht => (universal t ht).1)
      linarith
  refine ⟨base,vUpper,?_⟩
  by_cases small : K ≤ 2*J
  · rw [if_pos small]
    have h (j : ℕ) (mem : j∈range K) := PartitionShortMoments.short (s*((j+1:ℕ):ℝ)) (by positivity) (by
      have q : j+1 ≤ 2*J := by have := Finset.mem_range.mp mem; omega
      have v : ((j+1:ℕ):ℝ) ≤ 2*(J:ℝ) := by exact_mod_cast q
      nlinarith [mul_le_mul_of_nonneg_left v hs.le])
    have a := Finset.sum_le_sum (s:=range K) (fun j mem => (h j mem).1)
    have b := Finset.sum_le_sum (s:=range K) (fun j mem => (h j mem).2)
    rw [←Finset.mul_sum] at a b
    change W K 3 s ≤ (8/3)*W K 2 s at a
    change W K 4 s ≤ 10*W K 2 s at b
    have root : 6 ≤ sqrt (W K 2 s) := (Real.le_sqrt (by norm_num) W0).mpr (by linarith)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left root W0]
    · nlinarith [mul_nonneg W0 (show 0≤W K 2 s-36 by linarith)]
  rw [if_neg small]
  have two := lower_twice J K hs (by omega) one
  by_cases middle : K ≤ 4*J
  · have av := intermediate J K s hs (by omega) middle one
    have a : W K 3 s ≤ ∑ _j ∈ range K, (201/100:ℝ) := Finset.sum_le_sum (fun j _ => (universal _ (by positivity)).1)
    have b : W K 4 s ≤ ∑ _j ∈ range K, (619/100:ℝ) := Finset.sum_le_sum (fun j _ => (universal _ (by positivity)).2.1)
    simp only [sum_const,card_range,nsmul_eq_mul] at a b
    have root : 8 ≤ sqrt (W K 2 s) := (Real.le_sqrt (by norm_num) W0).mpr (by linarith)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left root W0]
    · nlinarith [mul_nonneg W0 (show 0≤W K 2 s-64 by linarith)]
  · have av := four J K s hs (by omega) one
    have a := wide K J 3 (by decide) s (619/100) hs (by norm_num) (full (by omega))
        (fun t ht => (universal t ht).2.1)
    have b := wide K J 4 (by decide) s (261/10) hs (by norm_num) (full (by omega))
        (fun t ht => (universal t ht).2.2)
    have root : 9.77 ≤ sqrt (W K 2 s) := (Real.le_sqrt (by norm_num) W0).mpr (by linarith)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left root W0]
    · nlinarith [mul_nonneg W0 (show 0≤W K 2 s-95.6 by linarith)]
end PartitionMomentBudget

/-! The central contribution exceeds 0.90 and the adjoining interval costs at most 0.55. -/

namespace PartitionNormalized
open Real Finset PartitionMomentBudget PartitionSaddle PartitionVariance PartitionCumulant
open PartitionLogChar PartitionCenteredLog

noncomputable def J (K : ℕ) (s : ℝ) := min K ⌊1/s⌋₊
noncomputable def V (K : ℕ) (s : ℝ) := cumulant K 2 (exp (-s))
noncomputable def eta (K j : ℕ) : ℝ := if K≤2*j then 28/100 else 20/100

theorem size (K : ℕ) (s : ℝ) (hs : 0<s) : s*J K s ≤ 1 ∧
    (J K s < K → 1 ≤ s*((J K s:ℝ)+1)) := by
  have a : (J K s:ℝ) ≤ ⌊1/s⌋₊ := by exact_mod_cast min_le_right K ⌊1/s⌋₊
  have b := a.trans (Nat.floor_le (by positivity : 0 ≤ 1/s))
  constructor
  · rw [mul_comm]; exact (le_div_iff₀ hs).mp b
  · intro h
    have e : J K s=⌊1/s⌋₊ := min_eq_right (by dsimp [J] at h; omega)
    have q := Nat.lt_floor_add_one (1/s)
    rw [e,mul_comm]; exact (div_lt_iff₀ hs).mp q |>.le

theorem estimates (K : ℕ) (s : ℝ) (hs : 0<s) (hj : 40≤J K s) :
    0<V K s ∧ (9/10:ℝ)*(J K s:ℝ)^3 ≤ V K s ∧
    cumulant K 3 (exp (-s)) ≤ (45/100:ℝ)*V K s*sqrt (V K s) ∧
    cumulant K 4 (exp (-s)) ≤ eta K (J K s)*(V K s)^2 := by
  let j := J K s
  have jp : (40:ℝ)≤(j:ℝ) := by exact_mod_cast hj
  obtain ⟨u,wide⟩ := size K s hs
  obtain ⟨lo,_,a,b⟩ := all_bounds j K s hs hj (min_le_left _ _) u wide
  have link : W K 2 s=s^2*V K s := scaling _ _ _
  rw [link] at lo a b
  have vp : 0<V K s := by by_contra! bad; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) bad]
  have vbound : (9/10:ℝ)*(j:ℝ)^3 ≤ V K s := by
    have uj : s*(j:ℝ) ≤ 1 := u
    have z := pow_le_pow_left₀ (by positivity : 0 ≤ s*(j:ℝ)) uj 2
    nlinarith [mul_le_mul_of_nonneg_right lo (sq_nonneg (j:ℝ)),mul_le_mul_of_nonneg_left z vp.le]
  have root : sqrt (s^2*V K s)=s*sqrt (V K s) := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  rw [root,scaling] at a
  rw [scaling] at b
  refine ⟨vp,vbound,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ (pow_pos hs 3)).mp
    nlinarith only [a]
  · change s^4*cumulant K 4 (exp (-s)) ≤ eta K j * (s^2*V K s)^2 at b
    apply (mul_le_mul_iff_right₀ (pow_pos hs 4)).mp
    nlinarith only [b]

theorem at_frequency (K m : ℕ) (s x : ℝ) (hs : 0<s) (hj : 40≤J K s) (center : mean K s=m) :
    let θ := x/sqrt (V K s);
    let logChar := L K m (exp (-s)) θ;
    -x^2/2 ≤ logChar.re ∧ logChar.re ≤ -x^2/2+eta K (J K s)*x^4/24 ∧
    |logChar.im| ≤ (45/100:ℝ)*|x|^3/6 := by
  let v := V K s
  let z := x/sqrt v
  obtain ⟨vp,_,three,four⟩ := estimates K s hs hj
  change 0<v at vp
  change cumulant K 3 (exp (-s)) ≤ (45/100)*v*sqrt v at three
  change cumulant K 4 (exp (-s)) ≤ eta K (J K s)*v^2 at four
  have root : 0<sqrt v := Real.sqrt_pos.mpr vp
  have rt : (sqrt v)^2=v := Real.sq_sqrt vp.le
  have ⟨a,b,c⟩ := bounds K m (exp (-s)) z (exp_pos _) (exp_lt_one_iff.mpr (by linarith)) ((sum_saddle K s).trans center)
  change -v*z^2/2 ≤ _ at a
  change _ ≤ -v*z^2/2+cumulant K 4 (exp (-s))*z^4/24 at b
  have k2 : v*z^2=x^2 := by dsimp only [z]; rw [div_pow,rt]; field_simp [vp.ne']
  have k4 : v^2*z^4=x^4 := by rw [show v^2*z^4=(v*z^2)^2 by ring,k2]; ring
  have k3 : v*sqrt v*|z|^3=|x|^3 := by
    dsimp only [z]; rw [abs_div,abs_of_pos root,div_pow]
    have vv : v*sqrt v=(sqrt v)^3 := by calc
      v*sqrt v=(sqrt v)^2*sqrt v := congrArg (·*sqrt v) rt.symm
      _ = _ := by ring
    rw [vv]; field_simp [root.ne']
  change -x^2/2 ≤ _ ∧ _ ≤ -x^2/2+eta K (J K s)*x^4/24 ∧ _ ≤ _
  constructor
  · nlinarith only [a,k2]
  constructor
  · have p := mul_le_mul_of_nonneg_right four (by positivity : 0≤z^4)
    nlinarith only [b,k2,p,congrArg (eta K (J K s)*·) k4]
  · have p := mul_le_mul_of_nonneg_right three (by positivity : 0≤|z|^3)
    nlinarith only [c,p,k3]
end PartitionNormalized

namespace PartitionGridIntegral
open Real Set Finset MeasureTheory intervalIntegral
noncomputable def grid (a : ℕ → ℚ) (B : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ range N, ((a (i+1))^3-(a i)^3)/3 * B i

theorem integral_quad (a b C : ℝ) : (∫ x in a..b, C*x^2) = (b^3-a^3)/3*C := by
  rw [intervalIntegral.integral_const_mul,integral_pow]; norm_num; ring

theorem lower (a : ℕ → ℚ) (B : ℕ → ℚ) (N : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    (order : ∀ i<N, a i ≤ a (i+1))
    (b : ∀ i<N, ∀ x ∈ Icc (a i:ℝ) (a (i+1):ℝ), (B i:ℝ)*x^2 ≤ f x) :
    (grid a B N:ℝ) ≤ ∫ x in (a 0:ℝ)..(a N:ℝ), f x := by
  rw [←intervalIntegral.sum_integral_adjacent_intervals (a:=fun j => (a j:ℝ)) (n:=N)
    (fun i _ => hf.intervalIntegrable _ _)]
  unfold grid; push_cast
  apply Finset.sum_le_sum
  intro i hi
  have le : (a i:ℝ) ≤ (a (i+1):ℝ) := by exact_mod_cast order i (mem_range.mp hi)
  rw [←integral_quad]
  exact intervalIntegral.integral_mono_on le ((by fun_prop : Continuous (fun x : ℝ => (B i:ℝ)*x^2)).intervalIntegrable _ _) (hf.intervalIntegrable _ _) (b i (mem_range.mp hi))

theorem upper (a : ℕ → ℚ) (B : ℕ → ℚ) (N : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    (order : ∀ i<N, a i ≤ a (i+1))
    (b : ∀ i<N, ∀ x ∈ Icc (a i:ℝ) (a (i+1):ℝ), f x ≤ (B i:ℝ)*x^2) :
    (∫ x in (a 0:ℝ)..(a N:ℝ), f x) ≤ (grid a B N:ℝ) := by
  rw [←intervalIntegral.sum_integral_adjacent_intervals (a:=fun j => (a j:ℝ)) (n:=N)
    (fun i _ => hf.intervalIntegrable _ _)]
  unfold grid; push_cast
  apply Finset.sum_le_sum
  intro i hi
  have le : (a i:ℝ) ≤ (a (i+1):ℝ) := by exact_mod_cast order i (mem_range.mp hi)
  rw [←integral_quad]
  exact intervalIntegral.integral_mono_on le (hf.intervalIntegrable _ _) ((by fun_prop : Continuous (fun x : ℝ => (B i:ℝ)*x^2)).intervalIntegrable _ _) (b i (mem_range.mp hi))
end PartitionGridIntegral

namespace PartitionCentralGrid
open Real Set PartitionGridIntegral

def node (i : ℕ) : ℚ := i/10
def weight (i : ℕ) : ℚ :=
  let b := node (i+1)
  (99/100)*(1-b^2/128)^64*(1-(9/20*b^3/6)^2/2)

private def certificate : (9/10:ℚ) < grid node weight 25 := by decide +kernel

noncomputable def profile (x : ℝ) := (99/100)*x^2*exp (-x^2/2)*(1-(9/20*x^3/6)^2/2)

theorem estimate (x b : ℝ) (hx : 0≤x) (xb : x≤b) (endpt : b≤5/2) :
    (99/100)*(1-b^2/128)^64*(1-(9/20*b^3/6)^2/2)*x^2 ≤ profile x := by
  have bp : 0≤b := hx.trans xb
  have x2 := pow_le_pow_left₀ hx xb 2
  have b2 := pow_le_pow_left₀ bp endpt 2
  have base : 0 ≤ 1-b^2/128 := by nlinarith
  have exp0 := add_one_le_exp (-b^2/128)
  have low : (1-b^2/128)^64 ≤ exp (-x^2/2) := by
    calc
      _ ≤ exp (-b^2/128)^64 := pow_le_pow_left₀ base (by linarith) _
      _ = exp (-b^2/2) := by rw [←exp_nat_mul]; congr 1; norm_num; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have b3 := pow_le_pow_left₀ bp endpt 3
  have x3 := pow_le_pow_left₀ hx xb 3
  have ub : 9/20*b^3/6 ≤ (75/64:ℝ) := by linarith
  have ub' := pow_le_pow_left₀ (by positivity : 0≤9/20*b^3/6) ub 2
  have ph : 0 ≤ 1-(9/20*b^3/6)^2/2 := by norm_num at ub'; linarith
  have p : 1-(9/20*b^3/6)^2/2 ≤ 1-(9/20*x^3/6)^2/2 := by
    have h := pow_le_pow_left₀ (by positivity : 0≤9/20*x^3/6) (show 9/20*x^3/6≤9/20*b^3/6 by linarith) 2
    linarith
  have a := mul_le_mul low p ph (exp_pos _).le
  unfold profile
  nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg x)]

theorem integral : (9/10:ℝ) < ∫ x in (0:ℝ)..5/2, profile x := by
  have h := lower node weight 25 profile (by unfold profile; fun_prop) (fun i hi => by unfold node; push_cast; linarith)
    (fun i hi x ⟨hx,ht⟩ => by
      have npos : (0:ℝ) ≤ (node i:ℝ) := by unfold node; push_cast; positivity
      have bnd : (node (i+1):ℝ) ≤ 5/2 := by
        have h : (i:ℝ)+1≤25 := by exact_mod_cast hi
        unfold node; push_cast; linarith
      have q := estimate x (node (i+1)) (npos.trans hx) ht bnd
      simpa only [weight,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one,Rat.cast_pow] using q)
  have c : (9/10:ℝ)<(grid node weight 25:ℝ) := by
    have h : (((9/10:ℚ):ℝ)) < ((grid node weight 25:ℚ):ℝ) := Rat.cast_lt.mpr certificate
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have a : ((node 0:ℚ):ℝ)=0 := by norm_num [node]
  have b : ((node 25:ℚ):ℝ)=5/2 := by norm_num [node]
  rw [a,b] at h
  exact c.trans_le h
end PartitionCentralGrid

namespace PartitionArcCore
open Real PartitionNormalized PartitionLogChar PartitionTilt PartitionTrigRemainder PartitionSaddle

noncomputable def normWeight (v x : ℝ) := 2*v*(1-cos (x/sqrt v))
noncomputable def integrand (K m : ℕ) (s x : ℝ) :=
  normWeight (V K s) x * (char K m (exp (-s)) (x/sqrt (V K s))).re

theorem weights (v x : ℝ) (hv : 0<v) :
    0≤normWeight v x ∧ normWeight v x ≤ x^2 := by
  let z := x/sqrt v
  have eq : v*z^2=x^2 := by dsimp [z]; rw [div_pow,Real.sq_sqrt hv.le]; field_simp
  have h := Real.one_sub_sq_div_two_le_cos (x:=z)
  have h' := Real.cos_le_one z
  change 0≤2*v*(1-cos z) ∧ 2*v*(1-cos z)≤x^2
  exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left h hv.le]⟩

theorem lower_weight (v x : ℝ) (hv : 100≤v) (lo : 0≤x) (hi : x≤5/2) :
    (99/100:ℝ)*x^2 ≤ normWeight v x := by
  let z := x/sqrt v
  have vp : 0<v := by linarith
  have e : v*z^2=x^2 := by dsimp [z]; rw [div_pow,Real.sq_sqrt vp.le]; field_simp
  have b := pow_le_pow_left₀ lo hi 2
  have zle : z^2 ≤ 12/100 := by nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg z)]
  have h := cosine_upper z
  change _ ≤ 2*v*(1-cos z)
  nlinarith [mul_le_mul_of_nonneg_left h vp.le,
    mul_le_mul_of_nonneg_left zle (show 0≤v*z^2 by positivity)]

theorem core (K m : ℕ) (s x : ℝ) (hs : 0<s) (j40 : 40≤J K s) (c : mean K s=m)
    (lo : 0≤x) (hi : x≤5/2) : PartitionCentralGrid.profile x ≤ integrand K m s x := by
  let v := V K s
  let z := x/sqrt v
  let l := L K m (exp (-s)) z
  have ⟨vp,vl,_,_⟩ := estimates K s hs j40
  have j : (40:ℝ)≤J K s := by exact_mod_cast j40
  have V100 : 100≤v := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤40) j 3]
  have ⟨low,_,phase⟩ := at_frequency K m s x hs j40 c
  change -x^2/2≤l.re at low
  change |l.im| ≤ (45/100:ℝ)*|x|^3/6 at phase
  rw [abs_of_nonneg lo] at phase
  have pi2 := pow_le_pow_left₀ (abs_nonneg _) phase 2
  rw [sq_abs] at pi2
  have ph : 1-(9/20*x^3/6)^2/2 ≤ cos l.im := by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=l.im)]
  have b3 := pow_le_pow_left₀ lo hi 3
  have p : 0≤1-(9/20*x^3/6)^2/2 := by
    have ub : 9/20*x^3/6 ≤ 75/64 := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity : 0≤9/20*x^3/6) ub 2]
  have amp := mul_le_mul (exp_le_exp.mpr low) ph p (exp_pos _).le
  have h := mul_le_mul (lower_weight v x V100 lo hi) amp (mul_nonneg (exp_pos _).le p) (weights v x vp).1
  have ch : char K m (exp (-s)) z=Complex.exp l := (exponential K m _ z (exp_pos _) (exp_lt_one_iff.mpr (by linarith))).symm
  unfold PartitionCentralGrid.profile
  change _ ≤ normWeight v x*(char K m (exp (-s)) z).re
  rw [ch,Complex.exp_re]
  nlinarith only [h]
end PartitionArcCore

namespace PartitionWeightedProduct
open Real Finset

theorem chord (w y : ℝ) (hw : 0≤w) (hw1 : w≤1) (y0 : 0≤y) : (1+y)^w ≤ 1+w*y := by
  have a := Real.geom_mean_le_arith_mean2_weighted (w₁:=1-w) (w₂:=w)
    (p₁:=1) (p₂:=1+y) (by linarith) hw (by norm_num) (by linarith) (by ring)
  rw [Real.one_rpow,one_mul] at a; linarith

theorem product (K : ℕ) (y : ℝ) (g P : ℕ → ℝ) (hy : 0≤y)
    (h : ∀ i<K, 0≤g i ∧ g i≤1 ∧ 1+g i*y≤P i) :
    (1+y)^(∑ i ∈ range K, g i) ≤ ∏ i ∈ range K, P i := by
  rw [Real.rpow_sum_of_pos (by linarith : 0<1+y)]
  apply Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (by linarith) _)
  intro i hi; obtain ⟨a,b,c⟩ := h i (mem_range.mp hi)
  exact (chord (g i) y a b hy).trans c

theorem power_floor (b y L p : ℝ) (hb : 0≤b) (hl : 0<L) (hp : 0≤p) (hle : p≤L)
    (ratio : b*(p/L)≤y) : (1+b)^p ≤ (1+y)^L := by
  have w0 := div_nonneg hp hl.le
  have w1 := (div_le_one hl).mpr hle
  have a := chord (p/L) b w0 w1 hb
  have h : (1+b)^(p/L)≤1+y := by nlinarith
  have b' := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : 0≤1+b) _) h hl.le
  rw [←Real.rpow_mul (by linarith : 0≤1+b),div_mul_cancel₀ _ hl.ne'] at b'
  exact b'

/-- Absorb v^6 into a product when the sum of d/(1+d) is at least three. -/
theorem absorb (K : ℕ) (d : ℕ → ℝ) (v : ℝ) (hv : 1≤v)
    (dn : ∀ i<K, 0≤d i) (weight : 3 ≤ ∑ i ∈ range K, d i/(1+d i)) :
    v^6*(∏ i ∈ range K, (1+d i)) ≤ ∏ i ∈ range K, (1+d i*v^2) := by
  let P := fun i => (1+d i*v^2)/(1+d i)
  have v2 : 1≤v^2 := by nlinarith [sq_nonneg (v-1)]
  have a := product K (v^2-1) (fun i => d i/(1+d i)) P (by linarith) (by
    intro i hi
    have h := dn i hi
    have h' : 0<1+d i := by linarith
    refine ⟨div_nonneg h h'.le,(div_le_one h').mpr (by linarith),?_⟩
    dsimp [P]
    apply le_of_eq; field_simp; ring)
  rw [show 1+(v^2-1)=v^2 by ring] at a
  have b := (Real.rpow_le_rpow_of_exponent_le v2 weight).trans a
  have id : (v^2)^(3:ℝ)=v^6 := by norm_cast; ring
  rw [id] at b
  dsimp only [P] at b; rw [Finset.prod_div_distrib] at b
  exact (le_div_iff₀ (Finset.prod_pos (fun i mem => by have := dn i (mem_range.mp mem); linarith))).mp b
end PartitionWeightedProduct

namespace PartitionArcProduct
open Real Finset PartitionMomentShape PartitionMomentClosed PartitionVariance
open PartitionWeightedProduct PartitionCharModulus PartitionTrigRemainder

noncomputable def part (s θ : ℝ) (i : ℕ) := step (exp (-s)^(i+1)) (((i+1:ℕ):ℝ)*θ)

theorem part_one (s θ : ℝ) (i : ℕ) : 1≤part s θ i := by
  unfold part step; have := cos_le_one (((i+1:ℕ):ℝ)*θ)
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _))

theorem part_formula (s θ : ℝ) (i : ℕ) (hs : 0<s) :
    part s θ i = 1+2*g 2 (s*((i+1:ℕ):ℝ))*(1-cos (((i+1:ℕ):ℝ)*θ))/(s*((i+1:ℕ):ℝ))^2 := by
  let t := s*((i+1:ℕ):ℝ)
  have tp : 0<t := by dsimp [t]; positivity
  have e : exp (-s)^(i+1)=exp (-t) := by rw [←exp_nat_mul]; dsimp [t]; congr 1; ring
  have hz := (exp_pos (-t)).le
  have ho := exp_lt_one_iff.mpr (neg_lt_zero.mpr tp)
  unfold part step; rw [e]
  change _=1+2*g 2 t*(1-cos _)/t^2
  unfold g; rw [show 2-1=1 by decide,first _ hz ho]
  field_simp [tp.ne',(sub_pos.mpr ho).ne']

theorem quadratic (s θ : ℝ) (j : ℕ) (hs : 0<s) (hθ : |((j+1:ℕ):ℝ)*θ|≤2) :
    1+g 2 (s*((j+1:ℕ):ℝ))*(2/3*θ^2/s^2) ≤ part s θ j := by
  have tpos : 0<s*((j+1:ℕ):ℝ) := by positivity
  have gp := (two_unit _ tpos).1
  have a := quadratic_lower _ hθ
  rw [part_formula s θ j hs]
  apply add_le_add_right
  apply (le_div_iff₀ (sq_pos_of_pos tpos)).mpr
  calc
    _ = (2*g 2 (s*((j+1:ℕ):ℝ)))*((((j+1:ℕ):ℝ)*θ)^2/3) := by field_simp [hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)

theorem central (K M J : ℕ) (s θ : ℝ) (hs : 0<s) (hp : 0<J) (hk : M≤K) (hm : M≤2*J)
    (hθ : |θ|≤1/(J:ℝ)) :
    (1+2/3*θ^2/s^2)^(W M 2 s) ≤ ∏ j ∈ range K, part s θ j := by
  have jp : 0<(J:ℝ) := by exact_mod_cast hp
  have a := product M (2/3*θ^2/s^2) (fun i => g 2 (s*((i+1:ℕ):ℝ))) (part s θ) (by positivity) (by
    intro j mem
    have jl : ((j+1:ℕ):ℝ)≤2*J := by exact_mod_cast (show j+1 ≤ 2*J by omega)
    obtain ⟨gn,gu⟩ := two_unit (s*((j+1:ℕ):ℝ)) (by positivity)
    refine ⟨gn.le,gu,quadratic s θ j hs ?_⟩
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (2*(J:ℝ))*(1/(J:ℝ)) := mul_le_mul jl hθ (abs_nonneg _) (by positivity)
      _ = 2 := by field_simp)
  apply a.trans
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hk)
    (fun i _ => (by linarith [part_one s θ i])) (fun i _ _ => part_one s θ i)
end PartitionArcProduct

namespace PartitionArcDecay
open Real Finset PartitionArcProduct PartitionNormalized PartitionMomentBudget PartitionWeightedProduct
open PartitionVariance PartitionCharModulus PartitionTilt

noncomputable def factorC (K J : ℕ) : ℝ := if K≤2*J then 1/54 else 1/207
def exponent (K J : ℕ) := if K≤2*J then 18 else 32

theorem decay (K m : ℕ) (s x : ℝ) (hs : 0<s) (h40 : 40≤J K s)
    (hz : |x/sqrt (V K s)|≤1/(J K s:ℝ)) :
    ‖char K m (exp (-s)) (x/sqrt (V K s))‖ ≤
      ((1+factorC K (J K s)*x^2)^(exponent K (J K s)))⁻¹ := by
  let j := J K s
  let v := V K s
  let z := x/sqrt v
  let y := 2/3*z^2/s^2
  let w := W K 2 s
  let C := factorC K j
  let p := exponent K j
  have jp : (40:ℝ)≤(j:ℝ) := by exact_mod_cast h40
  have cap : j≤K := min_le_left _ _
  obtain ⟨sJ,supply⟩ := size K s hs
  obtain ⟨wl,wu,_,_⟩ := all_bounds j K s hs h40 cap sJ supply
  change 9/10*(j:ℝ) ≤ w at wl
  change w ≤ 345/100*(j:ℝ) at wu
  have wp : 0<w := by linarith
  have vp : 0<v := (estimates K s hs h40).1
  have wv : w=s^2*v := scaling _ _ _
  have yz : y*w=2/3*x^2 := by dsimp [y,z]; rw [wv,div_pow,Real.sq_sqrt vp.le]; field_simp [vp.ne',hs.ne']
  have y0 : 0≤y := by dsimp [y]; positivity
  have cp : 0<C := by dsimp [C,factorC]; split <;> norm_num
  let base := 1+C*x^2
  have bp : 0<base := by dsimp only [base]; positivity
  have raw : base^(2*p) ≤ ∏ i ∈ range K, part s z i := by
    by_cases scr : K≤2*j
    · have a := central K K j s z hs (by omega) (le_refl _) scr hz
      change (1+y)^w ≤ _ at a
      have p1 : p=18 := if_pos scr
      have c1 : C=1/54 := if_pos scr
      have r : (x^2/54)*(36/w)≤y := by
        rw [←mul_div_assoc,div_le_iff₀ wp]; nlinarith only [yz]
      have h := power_floor (x^2/54) y w 36 (by positivity) wp (by norm_num) (by linarith) r
      have he : base^(2*p)=(1+x^2/54)^(36:ℝ) := by rw [p1]; dsimp only [base]; rw [c1]; norm_num; ring
      rw [he]; exact h.trans a
    · have a := central K (2*j) j s z hs (by omega) (by omega) (le_refl _) hz
      let w' := W (2*j) 2 s
      have wl' : 16/10*(j:ℝ) ≤ w' := lower_twice j (2*j) hs (le_refl _) sJ
      have w'p : 0<w' := by linarith
      have p1 : p=32 := if_neg scr
      have c1 : C=1/207 := if_neg scr
      have r : (x^2/207)*(64/w')≤y := by
        rw [←mul_div_assoc,div_le_iff₀ w'p]
        nlinarith only [yz,mul_le_mul_of_nonneg_left wu y0,mul_le_mul_of_nonneg_left wl' y0]
      have h := power_floor (x^2/207) y w' 64 (by positivity) w'p (by norm_num) (by linarith) r
      have he : base^(2*p)=(1+x^2/207)^(64:ℝ) := by rw [p1]; dsimp only [base]; rw [c1]; norm_num; ring
      rw [he]; exact h.trans a
  have prod := PartitionCharModulus.product K m (exp (-s)) z (exp_pos _) (exp_lt_one_iff.mpr (by linarith))
  change ‖char K m (exp (-s)) z‖^2*(∏ i ∈ range K, part s z i)=1 at prod
  change ‖char K m (exp (-s)) z‖ ≤ (base^p)⁻¹
  rw [←one_div,le_div_iff₀ (pow_pos bp _)]
  have b := mul_le_mul_of_nonneg_left raw (sq_nonneg ‖char K m (exp (-s)) z‖)
  have hpow : base^(2*p)=(base^p)^2 := by rw [←pow_mul,Nat.mul_comm]
  rw [hpow,prod] at b
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (by positivity : 0<‖char K m (exp (-s)) z‖*base^p+1)]
end PartitionArcDecay

namespace PartitionCentralTailGrid
open Real Set Finset PartitionGridIntegral

def node (i : ℕ) : ℚ := (i+50)/20
def coeff (η c : ℚ) (p i : ℕ) : ℚ :=
  let a := node i
  let b := node (i+1)
  let y := max 0 (a^2/2-η*b^4/24)
  min ((1+y/64)^64)⁻¹ ((1+c*a^2)^p)⁻¹
def rounded (η c : ℚ) (p i : ℕ) : ℚ := (⌈100000*coeff η c p i⌉:ℤ)/100000
def tail (c : ℚ) (p : ℕ) : ℚ := (c^2*(1+144*c)^(p-3))⁻¹

private def cert1 : grid node (rounded (7/25) (1/54) 18) 190+tail (1/54) 18 < 11/20 := by decide +kernel
private def cert2 : grid node (rounded (1/5) (1/207) 32) 190+tail (1/207) 32 < 11/20 := by decide +kernel

noncomputable def env (η c : ℝ) (p : ℕ) (x : ℝ) :=
  min (exp (min 0 (-x^2/2+η*x^4/24))) ((1+c*x^2)^p)⁻¹

theorem positive (η c : ℝ) (p : ℕ) (x : ℝ) (hc : 0≤c) : 0 ≤ env η c p x := by
  unfold env; exact le_min (exp_pos _).le (by positivity)

theorem cont (η c : ℝ) (p : ℕ) (hc : 0≤c) : Continuous (env η c p) := by
  have nz : ∀ x : ℝ, (1+c*x^2)^p ≠ 0 := by intro x; positivity
  unfold env; fun_prop (disch := assumption)

theorem coefficient (η c : ℚ) (p i : ℕ) (he : 0≤η) (hc : 0≤c) (x : ℝ)
    (ha : (node i:ℝ) ≤ x) (hb : x ≤ (node (i+1):ℝ)) :
    env η c p x ≤ (rounded η c p i:ℝ) := by
  let a : ℝ := node i
  let b : ℝ := node (i+1)
  let y := max 0 (a^2/2-(η:ℝ)*b^4/24)
  have ap : 0≤a := by dsimp [a,node]; push_cast; positivity
  have xp : 0≤x := ap.trans ha
  have yp : 0≤y := le_max_left _ _
  have ηp : (0:ℝ)≤η := by exact_mod_cast he
  have cp : (0:ℝ)≤c := by exact_mod_cast hc
  have yl : min 0 (-x^2/2+(η:ℝ)*x^4/24) ≤ -y := by
    by_cases h : 0 ≤ a^2/2-(η:ℝ)*b^4/24
    · dsimp only [y]; rw [max_eq_right h]
      apply le_trans (min_le_right _ _)
      nlinarith [pow_le_pow_left₀ ap ha 2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp hb 4) ηp]
    · dsimp only [y]; rw [max_eq_left (by linarith),neg_zero]
      exact min_le_left _ _
  have eb : exp (-y) ≤ ((1+y/64)^64)⁻¹ := by
    rw [exp_neg]
    apply inv_anti₀ (by positivity)
    calc
      (1+y/64)^64 ≤ (exp (y/64))^64 := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (y/64)]) _
      _ = exp y := by rw [←exp_nat_mul]; congr 1; norm_num; ring
  have rb : ((1+(c:ℝ)*x^2)^p)⁻¹ ≤ ((1+(c:ℝ)*a^2)^p)⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap ha 2) cp]
  have raw := min_le_min ((exp_le_exp.mpr yl).trans eb) rb
  have r : coeff η c p i ≤ rounded η c p i := by
    unfold rounded; apply (le_div_iff₀ (by norm_num)).mpr
    simpa [mul_comm] using Int.le_ceil (100000*coeff η c p i)
  apply le_trans _ (show ((coeff η c p i:ℚ):ℝ) ≤ (rounded η c p i:ℝ) by exact_mod_cast r)
  simpa only [coeff,env,a,b,y,Rat.cast_min,Rat.cast_max,Rat.cast_div,Rat.cast_inv,Rat.cast_pow,
    Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] using raw

theorem grid_upper (η c : ℚ) (p : ℕ) (he : 0≤η) (hc : 0≤c) :
    (∫ x in (5/2:ℝ)..12, x^2*env η c p x) ≤ (grid node (rounded η c p) 190:ℝ) := by
  have q := upper node (rounded η c p) 190 (fun x => x^2*env η c p x)
    ((continuous_id.pow 2).mul (cont η c p (by exact_mod_cast hc)))
    (fun i _ => by unfold node; push_cast; linarith) (fun i _ x ⟨a,b⟩ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (coefficient η c p i he hc x a b) (sq_nonneg _))
  have a : ((node 0:ℚ):ℝ)=5/2 := by norm_num [node]
  have b : ((node 190:ℚ):ℝ)=12 := by norm_num [node]
  rwa [a,b] at q

theorem budgets :
    (∫ x in (5/2:ℝ)..12, x^2*env (7/25) (1/54) 18 x) + (tail (1/54) 18:ℝ) < 11/20 ∧
    (∫ x in (5/2:ℝ)..12, x^2*env (1/5) (1/207) 32 x) + (tail (1/207) 32:ℝ) < 11/20 := by
  have a := grid_upper (7/25) (1/54) 18 (by norm_num) (by norm_num)
  have b := grid_upper (1/5) (1/207) 32 (by norm_num) (by norm_num)
  have a' := Rat.cast_lt (K:=ℝ) |>.mpr cert1
  have b' := Rat.cast_lt (K:=ℝ) |>.mpr cert2
  push_cast at a b a' b'
  exact ⟨by linarith,by linarith⟩
end PartitionCentralTailGrid

namespace PartitionTailIntegral
open Real Set MeasureTheory intervalIntegral PartitionCentralTailGrid

theorem point (η c x : ℝ) (p : ℕ) (hp : 3≤p) (hc : 0<c) (hx : 12≤x) :
    x^2*env η c p x ≤ (c^3*(1+144*c)^(p-3))⁻¹*x^(-4:ℤ) := by
  let a := 1+c*x^2
  let b := 1+144*c
  have xp : 0<x := by linarith
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have b_le_a : b≤a := by dsimp [a,b]; nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤12) hx 2) hc.le]
  have h : b^(p-3)*(c*x^2)^3 ≤ a^p := by
    rw [←Nat.sub_add_cancel hp,pow_add]
    simp only [Nat.add_sub_cancel]
    apply mul_le_mul (pow_le_pow_left₀ bp.le b_le_a _) (pow_le_pow_left₀ (by positivity) (by dsimp [a]; linarith) _)
      (by positivity) (by positivity)
  have e := mul_le_mul_of_nonneg_left (min_le_right (exp (min 0 (-x^2/2+η*x^4/24))) (a^p)⁻¹) (sq_nonneg x)
  apply e.trans
  rw [show x^(-4:ℤ)=(x^4)⁻¹ by norm_num]
  change x^2*(a^p)⁻¹ ≤ (c^3*b^(p-3))⁻¹*(x^4)⁻¹
  rw [←div_eq_mul_inv,←mul_inv,←one_div,div_le_div_iff₀ (pow_pos ap _) (by positivity)]
  nlinarith only [h]

theorem integrate (η c T : ℝ) (p : ℕ) (hp : 3≤p) (hc : 0<c) (scale : 1≤5184*c) (hT : 12≤T) :
    (∫ x in (12:ℝ)..T, x^2*env η c p x) ≤ (c^2*(1+144*c)^(p-3))⁻¹ := by
  let A := (c^3*(1+144*c)^(p-3))⁻¹
  have Ap : 0<A := by dsimp [A]; positivity
  have nz : (0:ℝ)∉Set.uIcc 12 T := by rw [Set.uIcc_of_le hT]; simp
  have inv_integrable : IntervalIntegrable (fun x : ℝ => x^(-4:ℤ)) volume 12 T := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_zpow₀ (-4:ℤ)).mono
    intro x hx hzero
    have eq : x=0 := hzero
    exact nz (eq ▸ hx)
  have e := intervalIntegral.integral_mono_on hT (((continuous_id.pow 2).mul (cont η c p hc.le)).intervalIntegrable _ _)
    (inv_integrable.const_mul A) (fun x hx => point η c x p hp hc hx.1)
  have eval : (∫ x in (12:ℝ)..T, x^(-4:ℤ)) ≤ 1/5184 := by
    rw [integral_zpow (n:=(-4:ℤ)) (Or.inr ⟨by norm_num,nz⟩)]
    norm_num
    have h : (0:ℝ) ≤ (T^3)⁻¹ := inv_nonneg.mpr (pow_nonneg (show 0≤T by linarith) 3)
    linarith only [h]
  rw [intervalIntegral.integral_const_mul] at e
  apply e.trans ((mul_le_mul_of_nonneg_left eval Ap.le).trans ?_)
  dsimp only [A]
  have bp : 0 < (1+144*c)^(p-3) := by positivity
  field_simp [hc,bp]
  nlinarith [mul_le_mul_of_nonneg_right scale (sq_nonneg c)]
end PartitionTailIntegral

namespace PartitionIntegralSplit
open Real Finset Set MeasureTheory PartitionTilt PartitionSeries PartitionFourier PartitionNormalized PartitionArcCore PartitionSaddle

noncomputable def physical (K m : ℕ) (s θ : ℝ) := (1-Real.cos θ)*(char K m (Real.exp (-s)) θ).re

theorem char_cont (K m : ℕ) (r : ℝ) (hr : 0<r) (one : r<1) : Continuous (char K m r) := by
  have nz (θ : ℝ) : den K (point r θ) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply PartitionLogChar.nonzero
    rw [norm_pow,PartitionLogChar.point_norm r θ hr.le]
    exact pow_lt_one₀ hr.le one (by omega)
  unfold char
  apply continuous_const.mul
  apply Continuous.div _ _ nz
  · unfold unitPhase; fun_prop
  · unfold den point unitPhase; fun_prop

theorem phys_cont (K m : ℕ) (s : ℝ) (hs : 0<s) : Continuous (physical K m s) := by
  exact (continuous_const.sub Real.continuous_cos).mul (Complex.continuous_re.comp
    (char_cont K m _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))))

theorem norm_eq (K m : ℕ) (s x : ℝ) :
    integrand K m s x = 2*V K s*physical K m s (x/sqrt (V K s)) := by
  unfold integrand normWeight physical; ring

theorem int_cont (K m : ℕ) (s : ℝ) (hs : 0<s) : Continuous (integrand K m s) := by
  simp_rw [funext (norm_eq K m s)]
  exact continuous_const.mul ((phys_cont K m s hs).comp (continuous_id.div_const _))

theorem phys_even (k m : ℕ) (s θ : ℝ) (hs : 0<s) : physical (k+1) m s (-θ)=physical (k+1) m s θ := by
  let r := Real.exp (-s)
  have pos : 0<r := Real.exp_pos _
  have one : r<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have e : centered (weights (k+1) r) m (-θ)=centered (weights (k+1) r) m θ := by
    unfold centered; apply tsum_congr; intro n; simp only [mode,mul_neg,Real.cos_neg]
  unfold physical
  rw [Real.cos_neg,real_char k m r (-θ) pos one,real_char k m r θ pos one,e]

theorem center_integral (K m : ℕ) (s : ℝ) (hs : 0<s) (j40 : 40≤J K s) (c : mean K s=m) :
    (9/10:ℝ)<∫ x in (0:ℝ)..5/2, integrand K m s x := by
  apply PartitionCentralGrid.integral.trans_le
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((by unfold PartitionCentralGrid.profile; fun_prop : Continuous PartitionCentralGrid.profile).intervalIntegrable _ _)
    ((int_cont K m s hs).intervalIntegrable _ _) (fun x h => core K m s x hs j40 c h.1 h.2)

theorem normalized_integral (K m : ℕ) (s a b : ℝ) (vp : 0<V K s) :
    (∫ x in (a*sqrt (V K s))..(b*sqrt (V K s)), integrand K m s x) =
    (2*V K s*sqrt (V K s))*(∫ θ in a..b, physical K m s θ) := by
  have h := intervalIntegral.integral_comp_div (physical K m s) (a:=a*sqrt (V K s))
    (b:=b*sqrt (V K s)) (Real.sqrt_pos.mpr vp).ne'
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr vp).ne',mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr vp).ne'] at h
  simp_rw [norm_eq,intervalIntegral.integral_const_mul,h,smul_eq_mul]; ring

/-- It suffices to control the two tails on the positive half-circle. -/
theorem positive (k m : ℕ) (s : ℝ) (hs : 0<s) (j40 : 40≤J (k+1) s) (c : mean (k+1) s=m)
    (shell : let v := V (k+1) s; let j := J (k+1) s;
      -(11/20:ℝ) ≤ ∫ x in (5/2:ℝ)..((1/(j:ℝ))*sqrt v), integrand (k+1) m s x)
    (outer : let v := V (k+1) s; let j := J (k+1) s;
      -(1/20:ℝ) ≤ (2*v*sqrt v)*(∫ θ in (1/(j:ℝ))..π, physical (k+1) m s θ)) :
    0 < ∫ θ in -π..π, physical (k+1) m s θ := by
  let v := V (k+1) s
  let a : ℝ := 1/(J (k+1) s:ℝ)
  have vp : 0<v := (estimates _ _ hs j40).1
  have first := center_integral (k+1) m s hs j40 c
  have cont := int_cont (k+1) m s hs
  have phys := phys_cont (k+1) m s hs
  have combine := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cont.intervalIntegrable 0 (5/2))
      (cont.intervalIntegrable (5/2) (a*sqrt v))
  have scale := normalized_integral (k+1) m s 0 a vp
  simp only [zero_mul] at scale
  change (-(11/20):ℝ) ≤ ∫ x in (5/2:ℝ)..(a*sqrt v), integrand (k+1) m s x at shell
  change (-(1/20):ℝ) ≤ (2*v*sqrt v)*(∫ θ in a..π, physical (k+1) m s θ) at outer
  have scaled : (0:ℝ) < (2*v*sqrt v)*(∫ θ in 0..a, physical (k+1) m s θ) +
      (2*v*sqrt v)*(∫ θ in a..π, physical (k+1) m s θ) := by
    change _=2*v*sqrt v*_ at scale
    linarith
  rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals (phys.intervalIntegrable _ _) (phys.intervalIntegrable _ _)] at scaled
  have half := (mul_pos_iff_of_pos_left (by positivity : 0<2*v*sqrt v)).mp scaled
  have symm := intervalIntegral.integral_comp_neg (physical (k+1) m s) (a:=0) (b:=π)
  simp only [phys_even k m s _ hs,neg_zero] at symm
  have adj := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (phys.intervalIntegrable (-π) 0) (phys.intervalIntegrable 0 π)
  linarith
end PartitionIntegralSplit

namespace PartitionShell
open Real Finset Set MeasureTheory PartitionTilt PartitionNormalized PartitionArcCore PartitionIntegralSplit
open PartitionArcDecay PartitionSaddle PartitionCentralTailGrid PartitionLogChar

private theorem norm_le_one (K m : ℕ) (s θ : ℝ) (hs : 0<s) :
    ‖char K m (exp (-s)) θ‖ ≤ 1 := by
  have p := PartitionCharModulus.product K m (exp (-s)) θ (exp_pos _) (exp_lt_one_iff.mpr (by linarith))
  change ‖char K m (exp (-s)) θ‖^2*(∏ i ∈ range K, PartitionArcProduct.part s θ i)=1 at p
  have b : 1 ≤ ∏ i ∈ range K, PartitionArcProduct.part s θ i := Finset.one_le_prod (fun i _ => PartitionArcProduct.part_one s θ i)
  have h := mul_le_mul_of_nonneg_left b (sq_nonneg ‖char K m (exp (-s)) θ‖)
  rw [p,mul_one] at h
  nlinarith [sq_nonneg (‖char K m (exp (-s)) θ‖-1)]

theorem point (K m : ℕ) (s x : ℝ) (hs : 0<s) (h40 : 40≤J K s) (cent : mean K s=m)
    (hx : |x/sqrt (V K s)|≤1/(J K s:ℝ)) : |integrand K m s x| ≤
    x^2*env (eta K (J K s)) (factorC K (J K s)) (exponent K (J K s)) x := by
  let z := x/sqrt (V K s)
  let l := L K m (exp (-s)) z
  let h := char K m (exp (-s)) z
  have vp := (estimates K s hs h40).1
  have ⟨_,b,_⟩ := at_frequency K m s x hs h40 cent
  change l.re ≤ -x^2/2+eta K (J K s)*x^4/24 at b
  have he : h=Complex.exp l := (exponential K m _ z (exp_pos _) (exp_lt_one_iff.mpr (by linarith))).symm
  have eq : ‖h‖=exp l.re := by rw [he,Complex.norm_exp]
  have nr : l.re≤0 := exp_le_one_iff.mp (eq ▸ (norm_le_one K m s z hs : ‖h‖≤1))
  have c := decay K m s x hs h40 hx
  have limit : ‖h‖ ≤ env (eta K (J K s)) (factorC K (J K s)) (exponent K (J K s)) x :=
    le_min (eq.trans_le (exp_le_exp.mpr (le_min nr b))) c
  obtain ⟨wn,wu⟩ := weights (V K s) x vp
  change |normWeight (V K s) x*h.re| ≤ _
  rw [abs_mul,abs_of_nonneg wn]
  exact mul_le_mul wu ((Complex.abs_re_le_norm _).trans limit) (abs_nonneg _) (sq_nonneg _)

private theorem envelope_integral (η c : ℚ) (p : ℕ) (T : ℝ) (_hT : 5/2≤T) (hc : 0<c)
    (scale : 1≤5184*c) (hp : 3≤p)
    (budget : (∫ x in (5/2:ℝ)..12, x^2*env η c p x)+(tail c p:ℝ)<11/20) :
    (∫ x in (5/2:ℝ)..T, x^2*env η c p x) ≤ 11/20 := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have cf : Continuous (fun x : ℝ => x^2*env η c p x) := (continuous_id.pow 2).mul (cont (η:ℝ) c p cp.le)
  have qt : (tail c p:ℝ) = ((c:ℝ)^2*(1+144*c)^(p-3))⁻¹ := by unfold tail; push_cast; rfl
  rw [qt] at budget
  by_cases le : T≤12
  · have extra := intervalIntegral.integral_nonneg_of_forall (μ:=volume) le (fun x => mul_nonneg (sq_nonneg x) (positive η c p x cp.le))
    have eq := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable (5/2) T) (cf.intervalIntegrable T 12)
    change _+_ = ∫ x in (5/2:ℝ)..12, x^2*env η c p x at eq
    have z : 0≤((c:ℝ)^2*(1+144*c)^(p-3))⁻¹ := by positivity
    linarith
  · have eq := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable (5/2) 12) (cf.intervalIntegrable 12 T)
    have a := PartitionTailIntegral.integrate (η:ℝ) c T p hp cp (by exact_mod_cast scale) (by linarith)
    change _+_=∫ x in (5/2:ℝ)..T, x^2*env η c p x at eq
    linarith

theorem verified (K m : ℕ) (s : ℝ) (hs : 0<s) (h40 : 40≤J K s) (cent : mean K s=m) :
    -(11/20:ℝ) ≤ ∫ x in (5/2:ℝ)..((1/(J K s:ℝ))*sqrt (V K s)), integrand K m s x := by
  let j := J K s
  let v := V K s
  let T := (1/(j:ℝ))*sqrt v
  obtain ⟨vp,vl,_,_⟩ := estimates K s hs h40
  change 9/10*(j:ℝ)^3≤v at vl
  have jr : 40≤(j:ℝ) := by exact_mod_cast h40
  have jp : 0<(j:ℝ) := by linarith
  have rt : 0<sqrt v := sqrt_pos.mpr vp
  have Tlo : 5/2 ≤ T := by
    change 5/2 ≤ (1/(j:ℝ))*sqrt v
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ jp]
    apply (Real.le_sqrt (by positivity) vp.le).mpr
    nlinarith [mul_le_mul_of_nonneg_right jr (sq_nonneg (j:ℝ))]
  have gc : 0 ≤ factorC K j := by unfold factorC; split <;> norm_num
  have fc : Continuous (fun x : ℝ => x^2*env (eta K j) (factorC K j) (exponent K j) x) := (continuous_id.pow 2).mul (cont (eta K j) (factorC K j) (exponent K j) gc)
  have comparison := intervalIntegral.integral_mono_on (μ:=volume) Tlo ((int_cont K m s hs).abs.intervalIntegrable _ _)
    (fc.intervalIntegrable _ _) (fun x hx => point K m s x hs h40 cent (by
      rw [abs_of_nonneg (div_nonneg (by linarith [hx.1]) rt.le),div_le_iff₀ rt]; exact hx.2))
  have absint := (intervalIntegral.abs_integral_le_integral_abs (f:=integrand K m s) Tlo).trans comparison
  have actual : (∫ x in (5/2:ℝ)..T, x^2*env (eta K j) (factorC K j) (exponent K j) x) ≤ 11/20 := by
    by_cases low : K≤2*j
    · simp only [eta,factorC,exponent,if_pos low]
      have q := envelope_integral (7/25) (1/54) 18 T Tlo (by norm_num) (by norm_num) (by decide)
      norm_num only [Rat.cast_div,Rat.cast_ofNat] at q
      rw [show (28/100:ℝ)=7/25 by norm_num]
      exact q budgets.1
    · simp only [eta,factorC,exponent,if_neg low]
      have q := envelope_integral (1/5) (1/207) 32 T Tlo (by norm_num) (by norm_num) (by decide)
      norm_num only [Rat.cast_div,Rat.cast_ofNat] at q
      rw [show (20/100:ℝ)=1/5 by norm_num]
      exact q budgets.2
  exact (abs_le.mp (absint.trans actual)).1
end PartitionShell

/-! Uniform estimates for the outer arc and strict log-concavity throughout the large-mass range. -/

namespace PartitionPhaseSum
open PartitionTilt PartitionCharModulus Complex Real Finset

theorem osc (J : ℕ) (θ : ℝ) (hp : 0<θ) (hi : θ≤π) :
    (∑ i ∈ range J, Real.cos (((i+1:ℕ):ℝ)*θ)) ≤ π/θ := by
  let z := unitPhase θ
  let A := ∑ i ∈ range J, z^(i+1)
  have zn : ‖z‖=1 := by simp [z,unitPhase]
  have a : A=z*(∑ i ∈ range J, z^i) := by
    dsimp [A]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i _; rw [pow_succ,mul_comm]
  have e : A*(z-1)=z*(z^J-1) := by rw [a,mul_assoc,geom_sum_mul]
  have num : ‖z^J-1‖≤2 := by
    have h := norm_sub_le (z^J) 1
    simpa only [norm_pow,zn,one_pow,norm_one,one_add_one_eq_two] using h
  have den : 2*(θ/π) ≤ ‖z-1‖ := by
    have h := single 1 θ
    change ‖1-(1:ℝ)*z‖^2=(1-(1:ℝ))^2+2*(1:ℝ)*(1-Real.cos θ) at h
    simp only [Complex.ofReal_one,one_mul,sub_self,zero_pow (by decide : 2≠0),zero_add,mul_one] at h
    rw [norm_sub_rev] at h
    have trig := Real.sin_sq_eq_half_sub (θ/2)
    rw [show 2*(θ/2)=θ by ring] at trig
    have jordan := Real.mul_le_sin (x:=θ/2) (by linarith) (by linarith)
    have eql : ‖z-1‖=2*Real.sin (θ/2) := by
      have sp : 0≤Real.sin (θ/2) := by nlinarith [mul_nonneg (show 0≤2/π by positivity) (show 0≤θ/2 by linarith)]
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      nlinarith
    rw [eql]; calc
      2*(θ/π)=2*(2/π*(θ/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left jordan (by norm_num)
  have ne := congrArg norm e
  simp only [norm_mul,zn,one_mul] at ne
  have re : A.re=∑ i ∈ range J, Real.cos (((i+1:ℕ):ℝ)*θ) := by
    dsimp only [A]; rw [Complex.re_sum]; apply Finset.sum_congr rfl
    intro i _; dsimp only [z]; rw [phase_pow]; exact Complex.exp_ofReal_mul_I_re _
  rw [←re]
  apply le_trans (Complex.re_le_norm _)
  apply (le_div_iff₀ hp).mpr
  have pr := mul_le_mul_of_nonneg_left den (norm_nonneg A)
  rw [ne] at pr
  have h := pr.trans num
  field_simp [Real.pi_pos] at h
  linarith

theorem high (J : ℕ) (θ : ℝ) (hp : 0<θ) (hi : θ≤π) (large : 8≤J*θ) :
    (3/5:ℝ)*J ≤ ∑ i ∈ range J, (1-Real.cos (((i+1:ℕ):ℝ)*θ)) := by
  have h := osc J θ hp hi
  have p : π/θ ≤ 2/5*(J:ℝ) := by
    apply (div_le_iff₀ hp).mpr
    linarith [Real.pi_lt_d2]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  linarith
end PartitionPhaseSum

namespace PartitionMinorWeights
open Real Finset PartitionTrigRemainder

noncomputable def b (θ : ℝ) (i : ℕ) : ℝ := 1-cos (((i+1:ℕ):ℝ)*θ)
noncomputable def d (J : ℕ) (θ : ℝ) (i : ℕ) := 9/5*((J:ℝ)/((i+1:ℕ):ℝ))^2*b θ i
noncomputable def w (J : ℕ) (θ : ℝ) (i : ℕ) := d J θ i/(1+d J θ i)

theorem b_bounds (θ : ℝ) (i : ℕ) : 0≤b θ i ∧ b θ i≤2 :=
  ⟨sub_nonneg.mpr (cos_le_one _),by dsimp [b]; linarith [neg_one_le_cos (((i+1:ℕ):ℝ)*θ)]⟩
theorem dn (J : ℕ) (θ : ℝ) (i : ℕ) : 0≤d J θ i := by
  unfold d; exact mul_nonneg (by positivity) (b_bounds θ i).1

theorem quadratic (J : ℕ) (θ : ℝ) (i : ℕ) (small : |((i+1:ℕ):ℝ)*θ|≤2) :
    3/5*((J:ℝ)*θ)^2 ≤ d J θ i := by
  have h := quadratic_lower _ small
  have mult := mul_le_mul_of_nonneg_left h (show 0≤9/5*((J:ℝ)/((i+1:ℕ):ℝ))^2 by positivity)
  apply le_trans (le_of_eq ?_) mult
  field_simp; ring

theorem weight_from (J : ℕ) (θ a : ℝ) (i : ℕ) (apos : 0≤a) (lo : a≤d J θ i) :
    a/(1+a)≤w J θ i := by
  unfold w
  rw [div_le_div_iff₀ (by linarith) (by linarith [dn J θ i])]
  linarith

private theorem first_terms (J N : ℕ) (θ a : ℝ) (Nle : N≤J) (apos : 0≤a)
    (h : ∀ i<N, a≤d J θ i) : (N:ℝ)*(a/(1+a)) ≤ ∑ i ∈ range J, w J θ i := by
  have p : (∑ i ∈ range N, a/(1+a)) ≤ ∑ i ∈ range N, w J θ i :=
    Finset.sum_le_sum (fun i hi => weight_from J θ a i apos (h i (mem_range.mp hi)))
  have ext : (∑ i ∈ range N, w J θ i) ≤ ∑ i ∈ range J, w J θ i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nle)
    intro i _ _; unfold w; have := dn J θ i; positivity
  simpa only [sum_const,card_range,nsmul_eq_mul] using p.trans ext

theorem sum_five (J : ℕ) (θ : ℝ) (hj : 40≤J) (hp : 0<θ) (hi : θ≤π) (start : 1≤J*θ) :
    5 ≤ ∑ i ∈ range J, w J θ i := by
  have jr : (40:ℝ)≤J := by exact_mod_cast hj
  by_cases low : (J:ℝ)*θ≤4
  · have h := first_terms J (J/2) θ (3/5) (by omega) (by norm_num) (fun i mem => by
      have le : 2*((i+1:ℕ):ℝ)≤J := by exact_mod_cast (show 2*(i+1)≤J by omega)
      have small : |((i+1:ℕ):ℝ)*θ|≤2 := by rw [abs_of_nonneg (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right le hp.le]
      apply le_trans _ (quadratic J θ i small)
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) start 2])
    have p : (20:ℝ)≤(J/2:ℕ) := by exact_mod_cast (show 20≤J/2 by omega)
    linarith
  by_cases mid : (J:ℝ)*θ≤8
  · have h := first_terms J (J/4) θ 1 (by omega) (by norm_num) (fun i mem => by
      have le : 4*((i+1:ℕ):ℝ)≤J := by exact_mod_cast (show 4*(i+1)≤J by omega)
      have small : |((i+1:ℕ):ℝ)*θ|≤2 := by rw [abs_of_nonneg (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right le hp.le]
      apply le_trans _ (quadratic J θ i small)
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (show 4≤(J:ℝ)*θ by linarith) 2])
    have p : (10:ℝ)≤(J/4:ℕ) := by exact_mod_cast (show 10≤J/4 by omega)
    linarith
  · have all : (∑ i ∈ range J, 9/23*b θ i) ≤ ∑ i ∈ range J, w J θ i := by
      apply Finset.sum_le_sum
      intro i mem
      have range : ((i+1:ℕ):ℝ)≤J := by exact_mod_cast (mem_range.mp mem : i+1 ≤ J)
      have one : 1≤(J:ℝ)/((i+1:ℕ):ℝ) := (one_le_div (by positivity)).mpr range
      have ⟨bp,bu⟩ := b_bounds θ i
      have base : 9/5*b θ i≤d J θ i := by
        unfold d; nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) one 2) bp]
      apply le_trans _ (weight_from J θ _ i (by positivity) base)
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right bu bp]
    rw [←Finset.mul_sum] at all
    have h := PartitionPhaseSum.high J θ hp hi (by linarith)
    change 3/5*(J:ℝ) ≤ ∑ i ∈ range J, b θ i at h
    linarith
end PartitionMinorWeights

namespace PartitionUniformModulus
open Real Finset PartitionNormalized PartitionArcProduct PartitionMinorWeights PartitionMomentShape PartitionVariance PartitionMomentBudget PartitionWeightedProduct PartitionCharModulus PartitionTilt

theorem absorb10 (N : ℕ) (d : ℕ → ℝ) (v : ℝ) (hv : 1≤v) (h0 : ∀ i<N, 0≤d i)
    (weight : 5 ≤ ∑ i ∈ range N, d i/(1+d i)) :
    v^10*(∏ i ∈ range N, (1+d i)) ≤ ∏ i ∈ range N, (1+d i*v^2) := by
  let P := fun i => (1+d i*v^2)/(1+d i)
  have v2 : 1≤v^2 := by nlinarith [sq_nonneg (v-1)]
  have a := PartitionWeightedProduct.product N (v^2-1) (fun i => d i/(1+d i)) P (by linarith) (by
    intro i hi
    have h := h0 i hi
    have h' : 0<1+d i := by linarith
    refine ⟨div_nonneg h h'.le,(div_le_one h').mpr (by linarith),?_⟩
    dsimp [P]; apply le_of_eq; field_simp; ring)
  rw [show 1+(v^2-1)=v^2 by ring] at a
  have b := (Real.rpow_le_rpow_of_exponent_le v2 weight).trans a
  have id : (v^2)^(5:ℝ)=v^10 := by norm_cast; ring
  rw [id] at b; dsimp only [P] at b; rw [Finset.prod_div_distrib] at b
  exact (le_div_iff₀ (Finset.prod_pos (fun i mem => by have := h0 i (mem_range.mp mem); linarith))).mp b

theorem squared (K m N : ℕ) (s θ : ℝ) (hs : 0<s) (h40 : 40≤N) (hN : N ≤ J K s)
    (hp : 0<θ) (hπ : θ≤π) (start : 1≤N*θ) :
    (V K s)^3*‖char K m (Real.exp (-s)) θ‖^2*(∏ i ∈ range N, (1+d N θ i)) ≤ 64*(N:ℝ)^9 := by
  let j := J K s
  have jc : j≤K := min_le_left _ _
  obtain ⟨uj,full⟩ := size K s hs
  obtain ⟨_,upper,_,_⟩ := all_bounds j K s hs (by omega) jc uj full
  have vv : W K 2 s=s^2*V K s := scaling _ _ _
  rw [vv] at upper
  have jp : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have cp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have small : s*(N:ℝ)≤1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hs.le).trans uj
  let v := 1/(s*(N:ℝ))
  have vge : 1≤v := (one_le_div (mul_pos hs cp)).mpr small
  have lim : s^3*V K s≤4 := by
    change s*(j:ℝ) ≤ 1 at uj
    nlinarith [mul_le_mul_of_nonneg_left upper hs.le]
  have vp := (estimates K s hs (by omega)).1
  have vscale : (V K s)^3 ≤ 64*(N:ℝ)^9*v^10 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ s^3*V K s) lim 3
    have small9 : (V K s)^3 ≤ 64*(N:ℝ)^9*v^9 := by
      dsimp only [v]; field_simp [hs,cp]; nlinarith only [h]
    exact small9.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ vge (by decide : 9≤10)) (by positivity))
  have lepart (i : ℕ) (hi : i<N) : 1+d N θ i*v^2 ≤ part s θ i := by
    let t := s*((i+1:ℕ):ℝ)
    have tp : 0<t := by dsimp [t]; positivity
    have tl : t≤1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast (show i+1≤N by omega)) hs.le).trans small
    have gmin := lower_one t tp tl
    rw [part_formula s θ i hs]
    change 1+d N θ i*v^2 ≤ 1+2*g 2 t*b θ i/t^2
    apply add_le_add_right
    have bb := (b_bounds θ i).1
    have lo := mul_le_mul_of_nonneg_right gmin bb
    apply (le_div_iff₀ (sq_pos_of_pos tp)).mpr
    calc
      _ = 9/5*b θ i := by dsimp [d,v,t]; field_simp [hs.ne',cp.ne']
      _ ≤ _ := by linarith
  have absb := absorb10 N (d N θ) v vge (fun i _ => dn N θ i) (sum_five N θ h40 hp hπ start)
  have step1 : (∏ i ∈ range N, (1+d N θ i*v^2)) ≤ ∏ i ∈ range N, part s θ i :=
    Finset.prod_le_prod (fun i _ => by have := dn N θ i; positivity) (fun i hi => lepart i (mem_range.mp hi))
  have step2 : (∏ i ∈ range N, part s θ i) ≤ ∏ i ∈ range K, part s θ i :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (hN.trans jc)) (fun i _ => by linarith [part_one s θ i])
      (fun i _ _ => part_one s θ i)
  have chain := absb.trans (step1.trans step2)
  have prod := PartitionCharModulus.product K m (Real.exp (-s)) θ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))
  change ‖char K m (Real.exp (-s)) θ‖^2*(∏ i ∈ range K, part s θ i)=1 at prod
  let F := ∏ i ∈ range N, (1+d N θ i)
  have fp : 0≤F := Finset.prod_nonneg (fun i _ => by have := dn N θ i; positivity)
  have c := mul_le_mul_of_nonneg_left chain (sq_nonneg ‖char K m (Real.exp (-s)) θ‖)
  rw [prod] at c
  change _*(v^10*F) ≤ 1 at c
  have ans := mul_le_mul_of_nonneg_left c (show 0≤64*(N:ℝ)^9 by positivity)
  change (V K s)^3*‖char K m (Real.exp (-s)) θ‖^2*F ≤ _
  nlinarith only [ans,mul_le_mul_of_nonneg_right vscale (mul_nonneg (sq_nonneg ‖char K m (Real.exp (-s)) θ‖) fp)]
end PartitionUniformModulus

namespace PartitionAdaptiveMinor
open Real Finset PartitionNormalized PartitionMinorWeights PartitionTilt

theorem root_bound (v a z t : ℝ) (vp : 0≤v) (ap : 0≤a) (zp : 0≤z) (tp : 0≤t)
    (h : v^3*a^2*z^2 ≤ t^2) : v*sqrt v*a*z ≤ t := by
  have id : (v*sqrt v*a*z)^2 = v^3*a^2*z^2 := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt vp]; ring
  rw [←id] at h
  exact (sq_le_sq₀ (by positivity) tp).mp h

theorem factor (K m N : ℕ) (s θ : ℝ) (hs : 0<s) (cap : 41≤N) (hj : N ≤ J K s)
    (lo : 1/(N:ℝ)≤θ) (hi : θ≤1/((N:ℝ)-1)) :
    V K s*sqrt (V K s)*‖char K m (exp (-s)) θ‖ ≤ 8*(N:ℝ)^4*sqrt N*(4/5)^N := by
  have nn : (41:ℝ)≤N := by exact_mod_cast cap
  have np : 0<(N:ℝ) := by linarith
  have nm : 0<(N:ℝ)-1 := by linarith
  have hp := (one_div_pos.mpr np).trans_le lo
  have start := (div_le_iff₀ np).mp lo
  have stop := (le_div_iff₀ nm).mp hi
  have πhi : θ≤π := hi.trans (le_trans ((div_le_one nm).mpr (by linarith)) (by linarith [Real.pi_gt_three]))
  have θ1 : θ≤1 := hi.trans ((div_le_one nm).mpr (by linarith))
  have p := PartitionUniformModulus.squared K m N s θ hs (by omega) hj hp πhi (by linarith)
  have lower : (∏ _i ∈ range N, (5/4:ℝ)^2) ≤ ∏ i ∈ range N, (1+d N θ i) := by
    apply Finset.prod_le_prod (by intros; positivity)
    intro i mem
    have inc : ((i+1:ℕ):ℝ)≤N := by exact_mod_cast (mem_range.mp mem : i+1≤N)
    have small : |((i+1:ℕ):ℝ)*θ|≤2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right inc hp.le]
    have b := quadratic N θ i small
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (by linarith : 1≤(N:ℝ)*θ) 2]
  simp only [prod_const,card_range] at lower
  rw [←pow_mul,Nat.mul_comm, pow_mul] at lower
  have vp := (estimates K s hs (by omega)).1
  have lim := (mul_le_mul_of_nonneg_left lower (show 0≤(V K s)^3*‖char K m (exp (-s)) θ‖^2 by positivity)).trans p
  have rhs : (8*(N:ℝ)^4*sqrt N)^2=64*(N:ℝ)^9 := by rw [mul_pow,Real.sq_sqrt np.le]; ring
  rw [←rhs] at lim
  have h := root_bound _ _ _ _ vp.le (norm_nonneg _) (by positivity) (by positivity) lim
  have t := mul_le_mul_of_nonneg_right h (show (0:ℝ)≤(4/5)^N by positivity)
  rwa [mul_assoc,←mul_pow,show (5/4:ℝ)*(4/5)=1 by norm_num,one_pow,mul_one] at t

noncomputable def remainder (N : ℕ) : ℝ := 15/2*((N:ℝ)+4)*(4/5)^N

theorem drop (N : ℕ) : remainder N-remainder (N+1)=(3/2:ℝ)*N*(4/5)^N := by
  unfold remainder; rw [pow_succ]; push_cast; ring

theorem start_bound : remainder 41 < 36/1000 := by norm_num [remainder]

theorem cell_budget (N : ℕ) (cap : 41≤N) :
    (1/((N:ℝ)-1)-1/(N:ℝ))*((1/((N:ℝ)-1))^2*(8*(N:ℝ)^4*sqrt N*(4/5)^N))
    ≤ remainder N-remainder (N+1) := by
  have nn : (41:ℝ)≤N := by exact_mod_cast cap
  have np : 0<(N:ℝ) := by linarith
  have nm : 0<(N:ℝ)-1 := by linarith
  have id : (1/((N:ℝ)-1)-1/(N:ℝ))*((1/((N:ℝ)-1))^2*(8*(N:ℝ)^4*sqrt N*(4/5)^N))
       = 8*((N:ℝ)/((N:ℝ)-1))^3*sqrt N*(4/5)^N := by field_simp; ring
  rw [id,drop]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have q : (N:ℝ)/((N:ℝ)-1) ≤ 41/40 := (div_le_iff₀ nm).mpr (by linarith)
  have pow := pow_le_pow_left₀ (div_nonneg np.le nm.le) q 3
  have r : sqrt N ≤ (N:ℝ)/6 := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [mul_nonneg np.le (show 0≤(N:ℝ)-36 by linarith)])
  nlinarith [mul_le_mul_of_nonneg_right (show ((N:ℝ)/((N:ℝ)-1))^3≤9/8 by linarith) (Real.sqrt_nonneg (N:ℝ))]
end PartitionAdaptiveMinor

namespace PartitionAdaptiveIntegral
open Real Finset Set MeasureTheory PartitionTilt PartitionNormalized PartitionAdaptiveMinor PartitionIntegralSplit

noncomputable def major (K m : ℕ) (s θ : ℝ) : ℝ := 2*V K s*sqrt (V K s)*|physical K m s θ|

theorem major_cont (K m : ℕ) (s : ℝ) (hs : 0<s) : Continuous (major K m s) :=
  continuous_const.mul (phys_cont K m s hs).abs

theorem basic (K m : ℕ) (s θ : ℝ) (vp : 0<V K s) :
    major K m s θ ≤ (2*(1-cos θ))*(V K s*sqrt (V K s)*‖char K m (exp (-s)) θ‖) := by
  unfold major physical; rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  have h := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (char K m (exp (-s)) θ))
    (mul_nonneg (show 0≤2*V K s*sqrt (V K s) by positivity) (sub_nonneg.mpr (cos_le_one θ)))
  linarith only [h]

theorem cell (K m N : ℕ) (s : ℝ) (hs : 0<s) (cap : 41≤N) (bound : N ≤ J K s) :
    (∫ θ in (1/(N:ℝ))..(1/((N:ℝ)-1)), major K m s θ) ≤ remainder N - remainder (N+1) := by
  have n : (41:ℝ)≤N := by exact_mod_cast cap
  have p : 0<(N:ℝ) := by linarith
  have q : 0<(N:ℝ)-1 := by linarith
  have ord : 1/(N:ℝ) ≤ 1/((N:ℝ)-1) := one_div_le_one_div_of_le q (by linarith)
  let C := (1/((N:ℝ)-1))^2*(8*(N:ℝ)^4*sqrt N*(4/5)^N)
  have vp := (estimates K s hs (by omega)).1
  have h := intervalIntegral.integral_mono_on (μ:=volume) ord ((major_cont K m s hs).intervalIntegrable _ _)
    ((continuous_const : Continuous (fun _ : ℝ => C)).intervalIntegrable _ _) (fun θ hθ => by
      apply (basic K m s θ vp).trans
      have h0 := (one_div_pos.mpr p).le.trans hθ.1
      apply mul_le_mul _ (factor K m N s θ hs cap bound hθ.1 hθ.2) (by positivity) (sq_nonneg _)
      have h := Real.one_sub_sq_div_two_le_cos (x:=θ)
      linarith [pow_le_pow_left₀ h0 hθ.2 2])
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  exact h.trans (cell_budget N cap)

theorem through (K m : ℕ) (s : ℝ) (hs : 0<s) (j40 : 40≤J K s) :
    (∫ θ in (1/(J K s:ℝ))..(1/40:ℝ), major K m s θ) ≤ 36/1000 := by
  let j := J K s
  have cf := major_cont K m s hs
  have h (t : ℕ) (bound : 40+t≤j) :
      (∫ θ in (1/((40+t:ℕ):ℝ))..(1/40:ℝ), major K m s θ) ≤ remainder 41-remainder (41+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have a := ih (by omega)
      have b := cell K m (41+t) s hs (by omega) (by omega)
      have eq := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        (cf.intervalIntegrable (1/((41+t:ℕ):ℝ)) (1/((40+t:ℕ):ℝ))) (cf.intervalIntegrable _ (1/40))
      rw [show ((41+t:ℕ):ℝ)-1=((40+t:ℕ):ℝ) by push_cast; ring] at b
      rw [show 40+t.succ=41+t by omega,←eq]
      rw [show 41+t.succ=41+t+1 by omega]
      linarith
  have z := h (j-40) (by omega)
  rw [show 40+(j-40)=j by omega] at z
  have tail : 0≤remainder (41+(j-40)) := by unfold remainder; positivity
  exact z.trans (by linarith [start_bound])
end PartitionAdaptiveIntegral

namespace PartitionOuterGrid
open Finset
def D : ℕ := 3072
def scale : ℕ := 10^9
def radius (l j : ℕ) : ℕ :=
  let left := j*l % D
  min (D/4) (min left (D-(left+j)))
def base (j : ℕ) := j^2*D^2
def numerator (l j : ℕ) := base j+43200*(radius l j)^2
def denProd : ℕ := ∏ i ∈ range 40, base (i+1)
def numProd (l : ℕ) := ∏ i ∈ range 40, numerator l (i+1)
def coeff (l : ℕ) := 707*40^4*20*(l+1)^2*scale
def cost (l : ℕ) := Nat.sqrt ((coeff l)^2*denProd/(D^6*numProd l))+1
def sliceCost (f : ℕ → ℕ) (off n : ℕ) := ((List.range n).map (fun i => f (off+i))).sum
def total := sliceCost cost 12 1524
theorem bridge (f : ℕ → ℕ) (off n : ℕ) : ∑ i ∈ Finset.range n,f (off+i)=sliceCost f off n := by
  unfold sliceCost
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih]; simp

private theorem combine {f : ℕ → ℕ} {s n x y : ℕ}
    (left : sliceCost f 12 s=x) (right : sliceCost f (12+s) n=y) :
    sliceCost f 12 (s+n)=x+y := by
  rw [←bridge,Finset.sum_range_add,bridge,left]
  apply congrArg (x+·)
  rw [←bridge] at right
  simpa only [Nat.add_assoc] using right

private theorem z0 : sliceCost cost 12 0=0 := rfl
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z96 : sliceCost cost 12 96=12110812 :=
  combine (s:=0) (n:=96) (x:=0) (y:=12110812) z0 (show sliceCost cost 12 96=12110812 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z192 : sliceCost cost 12 192=12110908 :=
  combine (s:=96) (n:=96) (x:=12110812) (y:=96) z96 (show sliceCost cost 108 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z288 : sliceCost cost 12 288=12111004 :=
  combine (s:=192) (n:=96) (x:=12110908) (y:=96) z192 (show sliceCost cost 204 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z384 : sliceCost cost 12 384=12111100 :=
  combine (s:=288) (n:=96) (x:=12111004) (y:=96) z288 (show sliceCost cost 300 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z480 : sliceCost cost 12 480=12111196 :=
  combine (s:=384) (n:=96) (x:=12111100) (y:=96) z384 (show sliceCost cost 396 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z576 : sliceCost cost 12 576=12111292 :=
  combine (s:=480) (n:=96) (x:=12111196) (y:=96) z480 (show sliceCost cost 492 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z672 : sliceCost cost 12 672=12111388 :=
  combine (s:=576) (n:=96) (x:=12111292) (y:=96) z576 (show sliceCost cost 588 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z768 : sliceCost cost 12 768=12111484 :=
  combine (s:=672) (n:=96) (x:=12111388) (y:=96) z672 (show sliceCost cost 684 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z864 : sliceCost cost 12 864=12111580 :=
  combine (s:=768) (n:=96) (x:=12111484) (y:=96) z768 (show sliceCost cost 780 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z960 : sliceCost cost 12 960=12111676 :=
  combine (s:=864) (n:=96) (x:=12111580) (y:=96) z864 (show sliceCost cost 876 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z1056 : sliceCost cost 12 1056=12111772 :=
  combine (s:=960) (n:=96) (x:=12111676) (y:=96) z960 (show sliceCost cost 972 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z1152 : sliceCost cost 12 1152=12111868 :=
  combine (s:=1056) (n:=96) (x:=12111772) (y:=96) z1056 (show sliceCost cost 1068 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z1248 : sliceCost cost 12 1248=12111964 :=
  combine (s:=1152) (n:=96) (x:=12111868) (y:=96) z1152 (show sliceCost cost 1164 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z1344 : sliceCost cost 12 1344=12112060 :=
  combine (s:=1248) (n:=96) (x:=12111964) (y:=96) z1248 (show sliceCost cost 1260 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z1440 : sliceCost cost 12 1440=12112156 :=
  combine (s:=1344) (n:=96) (x:=12112060) (y:=96) z1344 (show sliceCost cost 1356 96=96 by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def z1524 : sliceCost cost 12 1524=12152370 :=
  combine (s:=1440) (n:=84) (x:=12112156) (y:=40214) z1440 (show sliceCost cost 1452 84=40214 by decide +kernel)
theorem total_eq : total=12152370 := z1524
end PartitionOuterGrid

namespace PartitionGridCosine
open Real PartitionOuterGrid PartitionTrigRemainder

/-- A quadratic lower bound through one quarter of a turn. -/
theorem quarter (u : ℝ) (lo : 0≤u) (hi : u≤1/4) : 15*u^2 ≤ 1-cos (2*π*u) := by
  let x := 2*π*u
  have xp : 0≤x := by dsimp [x]; positivity
  have xu : x≤ 63/40 := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left hi pi_pos.le,pi_lt_d2]
  have x2 := pow_le_pow_left₀ xp xu 2
  have h := cosine_upper x
  have h' : (39/100:ℝ)*x^2 ≤ 1-cos x := by nlinarith [mul_le_mul_of_nonneg_right x2 (sq_nonneg x)]
  have p2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14) pi_gt_d2.le 2
  dsimp [x] at h'
  nlinarith [mul_le_mul_of_nonneg_right p2 (sq_nonneg u)]

theorem compare (r u : ℝ) (rn : 0≤r) (rc : r≤1/4) (left : r≤u) (right : r≤1-u) :
    15*r^2 ≤ 1-cos (2*π*u) := by
  have a (y : ℝ) (hy : r≤y) (le : y≤1/2) : cos (2*π*y) ≤ cos (2*π*r) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) _ (mul_le_mul_of_nonneg_left hy (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left le pi_pos.le]
  have c : cos (2*π*u) ≤ cos (2*π*r) := by
    by_cases hu : u≤1/2
    · exact a u left hu
    · have h := a (1-u) right (by linarith)
      rwa [show 2*π*(1-u)=2*π-2*π*u by ring,cos_two_pi_sub] at h
  linarith [quarter r rn rc]

theorem cell (l j : ℕ) (t : ℝ) (lo : (l:ℝ) ≤ t) (hi : t ≤ (l:ℝ)+1) :
    15*((radius l j:ℝ)/D)^2 ≤ 1-cos ((j:ℝ)*(2*π*t/D)) := by
  let a := (j*l)%D
  let n := (j*l)/D
  have dp : 0<(D:ℝ) := by norm_num [D]
  have divmod : (a:ℝ)+(D:ℝ)*(n:ℝ)=(j:ℝ)*(l:ℝ) := by
    exact_mod_cast Nat.mod_add_div (j*l) D
  let r := radius l j
  by_cases cross : D≤a+j
  · have hz : r=0 := by simp [r,radius,show D-((j*l)%D+j)=0 by omega]
    change 15*((r:ℝ)/D)^2 ≤ _
    rw [hz]; simp only [Nat.cast_zero,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    linarith [cos_le_one ((j:ℝ)*(2*π*t/D))]
  · have maxr : r≤D/4 := min_le_left _ _
    have al : r≤a := (min_le_right _ _).trans (min_le_left _ _)
    have ar : r≤D-(a+j) := (min_le_right _ _).trans (min_le_right _ _)
    have sum : r+(a+j)≤D := by omega
    have cl : (r:ℝ)≤a := by exact_mod_cast al
    have cr : (r:ℝ)+((a:ℝ)+(j:ℝ))≤D := by exact_mod_cast sum
    let u := (j:ℝ)*t/(D:ℝ)-n
    have low : (r:ℝ)/(D:ℝ) ≤ u := by
      dsimp only [u]; rw [le_sub_iff_add_le,le_div_iff₀ dp]
      field_simp [dp.ne']; nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg j)]
    have high : (r:ℝ)/(D:ℝ) ≤ 1-u := by
      dsimp only [u]; field_simp [dp.ne']; nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg j)]
    have cut : (r:ℝ)/(D:ℝ)≤1/4 := by
      rw [div_le_iff₀ dp]; norm_num [D] at maxr ⊢; exact_mod_cast maxr
    have c := compare _ u (by positivity) cut low high
    have eq : (j:ℝ)*(2*π*t/D)=2*π*u+(n:ℝ)*(2*π) := by dsimp only [u]; ring
    rw [eq,cos_add_nat_mul_two_pi]
    exact c
end PartitionGridCosine

namespace PartitionGridProduct
open Real Finset PartitionOuterGrid PartitionMinorWeights PartitionTilt PartitionNormalized

theorem pos_base (i : ℕ) : 0<base (i+1) := by unfold base D; positivity
theorem pos_num (l i : ℕ) : 0<numerator l (i+1) := (pos_base i).trans_le (Nat.le_add_right _ _)
theorem positive_num (l : ℕ) : 0<numProd l := Finset.prod_pos (fun i _ => pos_num l i)
theorem positive_den : 0<denProd := Finset.prod_pos (fun i _ => pos_base i)

theorem rounding (l : ℕ) : (coeff l)^2*denProd ≤ (cost l*D^3)^2*numProd l := by
  have p := positive_num l
  have d : 0<D^6*numProd l := Nat.mul_pos (by decide) p
  have h := (Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_sqrt' ((coeff l)^2*denProd/(D^6*numProd l)))
  change _ < (cost l)^2*(D^6*numProd l) at h
  nlinarith only [h]

theorem bound_product (l : ℕ) (t : ℝ) (lo : (l:ℝ)≤t) (hi : t≤(l:ℝ)+1) :
    (numProd l:ℝ)/(denProd:ℝ) ≤ ∏ i ∈ range 40, (1+d 40 (2*π*t/D) i) := by
  have term (i : ℕ) : (numerator l (i+1):ℝ)/(base (i+1):ℝ) ≤ 1+d 40 (2*π*t/D) i := by
    have g := PartitionGridCosine.cell l (i+1) t lo hi
    let j := i+1
    have jp : 0<(j:ℝ) := by dsimp [j]; positivity
    have dp : 0<(D:ℝ) := by norm_num [D]
    change 15*((radius l j:ℝ)/D)^2 ≤ 1-cos ((j:ℝ)*(2*π*t/D)) at g
    have mult := mul_le_mul_of_nonneg_left g (show 0≤9/5*((40:ℝ)/(j:ℝ))^2 by positivity)
    change (numerator l j:ℝ)/(base j:ℝ) ≤ 1+9/5*((40:ℝ)/(j:ℝ))^2*(1-cos ((j:ℝ)*(2*π*t/D)))
    apply le_trans _ (add_le_add_right mult 1)
    unfold numerator base; push_cast; apply le_of_eq; field_simp [jp.ne',dp.ne']; ring
  unfold numProd denProd
  push_cast
  rw [←Finset.prod_div_distrib]
  exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => term i)

theorem transfer (a c x u n d : ℝ) (ap : 0≤a) (cp : 0≤c) (xp : 0≤x) (up : 0≤u) (np : 0<n)
    (h : a^2*n≤c^2*d) (g : x^2*d≤u^2*n) : a*x≤c*u := by
  apply (sq_le_sq₀ (mul_nonneg ap xp) (mul_nonneg cp up)).mp
  apply (le_of_mul_le_mul_right _ np)
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),mul_le_mul_of_nonneg_left g (sq_nonneg c)]

theorem point (K m l : ℕ) (s t : ℝ) (hs : 0<s) (hc : 40≤J K s) (lo : (l:ℝ)≤t) (hi : t≤(l:ℝ)+1)
    (θp : 1/40 ≤ 2*π*t/D) (θu : 2*π*t/D≤π) :
    (V K s*sqrt (V K s)*‖char K m (exp (-s)) (2*π*t/D)‖)*(coeff l:ℝ)
      ≤ (56*40^4:ℝ)*(cost l:ℝ)*(D:ℝ)^3 := by
  let θ := 2*π*t/D
  let a := V K s*sqrt (V K s)*‖char K m (exp (-s)) θ‖
  have vp := (estimates K s hs hc).1
  have ap : 0≤a := by dsimp only [a]; positivity
  have dp : 0<(denProd:ℝ) := by exact_mod_cast positive_den
  have np : 0<(numProd l:ℝ) := by exact_mod_cast positive_num l
  have sq := PartitionUniformModulus.squared K m 40 s θ hs (by decide) hc (by dsimp [θ]; linarith) θu
    (by dsimp [θ]; norm_num; linarith)
  have af : a^2=(V K s)^3*‖char K m (exp (-s)) θ‖^2 := by
    dsimp [a]; rw [mul_pow,mul_pow,Real.sq_sqrt vp.le]; ring
  rw [←af] at sq
  have p := (mul_le_mul_of_nonneg_left (bound_product l t lo hi) (sq_nonneg a)).trans sq
  rw [←mul_div_assoc,div_le_iff₀ dp] at p
  have bound : a^2*(numProd l:ℝ) ≤ (56*40^4:ℝ)^2*(denProd:ℝ) := by
    apply p.trans
    apply mul_le_mul_of_nonneg_right _ dp.le
    norm_num
  have g : (coeff l:ℝ)^2*(denProd:ℝ) ≤ ((cost l:ℝ)*(D:ℝ)^3)^2*(numProd l:ℝ) := by exact_mod_cast rounding l
  have z := transfer _ _ _ _ _ _ ap (show 0≤(56*40^4:ℝ) by positivity) (Nat.cast_nonneg (coeff l)) (mul_nonneg (Nat.cast_nonneg (cost l)) (pow_nonneg (Nat.cast_nonneg D) 3)) np bound g
  change a*(coeff l:ℝ) ≤ (56*40^4:ℝ)*(cost l:ℝ)*(D:ℝ)^3
  simpa only [mul_assoc] using z
end PartitionGridProduct

namespace PartitionGridIntegralBound
open Real Finset Set MeasureTheory PartitionOuterGrid PartitionAdaptiveIntegral PartitionTilt PartitionNormalized
noncomputable def mesh (l : ℕ) : ℝ := 2*π*(l:ℝ)/D
noncomputable def width : ℝ := 2*π/D
noncomputable def edge (i : ℕ) : ℝ := max (1/40) (mesh (12+i))
theorem width_pos : 0<width := by unfold width D; positivity
theorem next (l : ℕ) : mesh (l+1)=mesh l+width := by unfold mesh width; push_cast; ring

theorem bound (K m l : ℕ) (s θ : ℝ) (hs : 0<s) (hc : 40≤J K s)
    (θp : 1/40≤θ) (θu : θ≤π) (lo : mesh l≤θ) (hi : θ≤ mesh (l+1)) :
    width*major K m s θ ≤ (cost l:ℝ)/scale := by
  have dp : (0:ℝ)<D := by norm_num [D]
  have sp : (0:ℝ)<scale := by norm_num [scale]
  have w := width_pos
  let t := θ*(D:ℝ)/(2*π)
  have id : 2*π*t/D=θ := by dsimp [t]; field_simp [Real.pi_ne_zero,dp.ne']
  have lt : (l:ℝ)≤t := by
    dsimp [t]; rw [le_div_iff₀ (by positivity)]; dsimp [mesh] at lo
    linarith [(div_le_iff₀ dp).mp lo]
  have ut : t≤(l:ℝ)+1 := by
    dsimp [t]; rw [div_le_iff₀ (by positivity)]; dsimp [mesh] at hi; push_cast at hi
    linarith [(le_div_iff₀ dp).mp hi]
  have p := PartitionGridProduct.point K m l s t hs hc lt ut (id ▸ θp) (id ▸ θu)
  rw [id] at p
  let a := V K s*sqrt (V K s)*‖char K m (exp (-s)) θ‖
  have vp := (estimates K s hs hc).1
  have ap : 0≤a := by dsimp [a]; positivity
  change a*(coeff l:ℝ) ≤ _ at p
  unfold coeff at p; push_cast at p
  have h1 := basic K m s θ vp
  change major K m s θ ≤ 2*(1-cos θ)*a at h1
  have h2 : 1-cos θ ≤ 20*((l:ℝ)+1)^2/(D:ℝ)^2 := by
    have hh := pow_le_pow_left₀ (show 0≤θ by linarith) hi 2
    unfold mesh at hh; push_cast at hh
    rw [div_pow] at hh
    have hh' := (le_div_iff₀ (sq_pos_of_pos dp)).mp hh
    have b := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
    apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x:=θ)) (sq_nonneg (D:ℝ)),
      mul_le_mul_of_nonneg_right b (sq_nonneg ((l:ℝ)+1))]
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 ap) (by norm_num : (0:ℝ)≤2)
  have h4 : major K m s θ ≤ (2*20*((l:ℝ)+1)^2*a)/(D:ℝ)^2 := by
    apply h1.trans; linarith only [h3,show 2*(20*((l:ℝ)+1)^2/(D:ℝ)^2*a)=(2*20*((l:ℝ)+1)^2*a)/(D:ℝ)^2 by ring]
  apply (mul_le_mul_of_nonneg_left h4 w.le).trans
  unfold width
  apply (le_div_iff₀ sp).mpr
  have bπ : 4*π*(56:ℝ)≤707 := by linarith [pi_lt_d2]
  field_simp [dp.ne']
  nlinarith only [p,mul_le_mul_of_nonneg_right bπ (show 0≤20*((l:ℝ)+1)^2*a*(scale:ℝ) by positivity)]

theorem cell (K m i : ℕ) (s : ℝ) (hs : 0<s) (hc : 40≤J K s) (ir : i<1524) :
    (∫ θ in edge i..edge (i+1), major K m s θ) ≤ (cost (12+i):ℝ)/scale := by
  let l := 12+i
  have wp := width_pos
  have upper : edge (i+1)=mesh (l+1) := by
    apply max_eq_right
    change 1/40 ≤ mesh (l+1)
    unfold mesh D
    have n : (13:ℝ)≤(l+1:ℕ) := by exact_mod_cast (show 13≤l+1 by dsimp [l]; omega)
    push_cast at n ⊢
    nlinarith [mul_le_mul_of_nonneg_left n pi_pos.le,pi_gt_three]
  have a : mesh l ≤ edge i := le_max_right _ _
  have ord : edge i≤edge (i+1) := by
    apply max_le_max (le_refl _)
    change mesh l≤ mesh (l+1)
    rw [next]; linarith
  have pihi : edge (i+1)≤π := by
    rw [upper]; unfold mesh D
    have n : ((l+1:ℕ):ℝ)≤1536 := by exact_mod_cast (show l+1≤1536 by dsimp [l]; omega)
    nlinarith [mul_le_mul_of_nonneg_left n pi_pos.le]
  let C := (cost l:ℝ)/scale/width
  have cp : 0≤C := by dsimp [C]; positivity
  have h := intervalIntegral.integral_mono_on (μ:=volume) ord ((major_cont K m s hs).intervalIntegrable _ _)
    ((continuous_const : Continuous (fun _ : ℝ => C)).intervalIntegrable _ _) (fun θ h => by
      apply (le_div_iff₀ wp).mpr
      rw [mul_comm]
      exact bound K m l s θ hs hc ((le_max_left _ _).trans h.1) (h.2.trans pihi) (a.trans h.1) (h.2.trans_eq upper))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have length : edge (i+1)-edge i≤width := by rw [upper,next]; linarith
  exact h.trans ((mul_le_mul_of_nonneg_right length cp).trans_eq (by dsimp [C]; field_simp [wp.ne']; rfl))

theorem verified (K m : ℕ) (s : ℝ) (hs : 0<s) (hc : 40≤J K s) :
    (∫ θ in (1/40:ℝ)..π, major K m s θ) ≤ 13/1000 := by
  have a : edge 0=1/40 := by unfold edge mesh D; apply max_eq_left; norm_num; linarith [pi_lt_d2]
  have b : edge 1524=π := by unfold edge mesh D; norm_num; rw [max_eq_right (by linarith [pi_gt_three])]; ring
  rw [←a,←b,←intervalIntegral.sum_integral_adjacent_intervals (a:=edge) (n:=1524) (fun i _ => (major_cont K m s hs).intervalIntegrable _ _)]
  apply (Finset.sum_le_sum (fun i hi => cell K m i s hs hc (mem_range.mp hi))).trans
  rw [←Finset.sum_div]
  have sum : ∑ i ∈ range 1524, cost (12+i) = total := bridge cost 12 1524
  have cast : (∑ i ∈ range 1524, (cost (12+i):ℝ)) = (total:ℝ) := by exact_mod_cast sum
  rw [cast,total_eq]; norm_num [scale]
end PartitionGridIntegralBound

namespace PartitionSharperCenter
open Real Finset PartitionMomentShape PartitionMomentSum PartitionSaddle PartitionFactorMoments

theorem mean_bound (K : ℕ) (s : ℝ) (hs : 0<s) : s^2*mean K s ≤ π^2/6 := by
  let f (i n : ℕ) := s^2*((i+1:ℕ):ℝ)*(exp (-(s*((i+1:ℕ):ℝ))))^(n+1)
  have summand (i : ℕ) : HasSum (f i) (s^2*term (i+1) s) := by
    let t := s*((i+1:ℕ):ℝ)
    let a := exp (-t)
    have tp : 0<t := by dsimp [t]; positivity
    have ap : 0<a := exp_pos _
    have al : a<1 := exp_lt_one_iff.mpr (by linarith)
    have geo := (hasSum_geometric_of_norm_lt_one (ξ:=a) (by simpa [abs_of_nonneg ap.le] using al)).mul_right a
    have eq : (1-a)⁻¹*a = 1/(exp t-1) := by
      dsimp [a]; rw [exp_neg]; field_simp [exp_ne_zero t,(sub_pos.mpr (one_lt_exp_iff.mpr tp)).ne']
    rw [eq] at geo
    have feq : f i=fun n => (s^2*((i+1:ℕ):ℝ))*(a^n*a) := by
      funext n; change _*a^(n+1)=_* (a^n*a); rw [pow_succ a n]
    have result : s^2*((i+1:ℕ):ℝ)*(1/(exp t-1))=s^2*term (i+1) s := by
      unfold term; dsimp only [t]; ring
    rw [feq,←result]; exact geo.mul_left _
  have sum : HasSum (fun n => ∑ i ∈ range K, f i n) (s^2*mean K s) := by
    unfold mean; rw [Finset.mul_sum]; exact hasSum_sum (fun i _ => summand i)
  have z := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero,sub_zero] at z
  apply hasSum_le _ sum z
  intro n
  let t := s*((n+1:ℕ):ℝ)
  let a := exp (-t)
  have tp : 0<t := by dsimp [t]; positivity
  have ap : 0<a := exp_pos _
  have al : a<1 := exp_lt_one_iff.mpr (by linarith)
  have terms : (∑ i ∈ range K, ((i+1:ℕ):ℝ)*a^(i+1)) ≤ moment 1 a := by
    have h := (hasMoment 1 a ap.le al).summable.sum_le_tsum (range (K+1)) (fun i _ => by positivity)
    rw [sum_range_succ'] at h
    simpa only [moment,pow_one,Nat.cast_zero,zero_mul,add_zero] using h
  have id (i : ℕ) : f i n=s^2*(((i+1:ℕ):ℝ)*a^(i+1)) := by
    have e : exp (-(s*((i+1:ℕ):ℝ)))^(n+1)=a^(i+1) := by
      dsimp only [a,t]; rw [←exp_nat_mul,←exp_nat_mul]; congr 1; ring
    dsimp only [f]; rw [e]; ring
  simp only [id,←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left terms (sq_nonneg s)).trans
  have b := (two_unit t tp).2
  change (s*((n+1:ℕ):ℝ))^2*moment 1 a≤1 at b
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity))).mpr
  nlinarith only [b]

theorem center (K m : ℕ) (hk : 40≤K) (hm : 2640 ≤ m) :
    ∃ s : ℝ, 0<s ∧ mean K s=m ∧ 40 ≤ min K ⌊1/s⌋₊ := by
  obtain ⟨s,hs,h⟩ := exists_center K m (by omega) (by omega)
  have v := (mean_bound K s hs).trans zeta_bound
  rw [h] at v
  have mass : (2640:ℝ) ≤ m := by exact_mod_cast hm
  have p : s≤1/40 := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right mass (sq_nonneg s),
       mul_pos (sub_pos.mpr bad) (show 0<s+1/40 by positivity)]
  refine ⟨s,hs,h,le_min hk (Nat.le_floor ?_)⟩
  change (40:ℝ)≤1/s
  exact (le_div_iff₀ hs).mpr (by linarith)
end PartitionSharperCenter

namespace PartitionLargeMassFinal
open Real Set MeasureTheory PartitionNormalized PartitionTilt PartitionIntegralSplit PartitionAdaptiveIntegral PartitionMassTransfer

theorem outer (K m : ℕ) (s : ℝ) (hs : 0<s) (hc : 40≤J K s) :
    -(1/20:ℝ) ≤ (2*V K s*sqrt (V K s))*(∫ θ in (1/(J K s:ℝ))..π, physical K m s θ) := by
  let a := 1/(J K s:ℝ)
  have vp := (estimates K s hs hc).1
  have sp : 0≤2*V K s*sqrt (V K s) := by positivity
  have j : (40:ℝ)≤(J K s:ℝ) := by exact_mod_cast hc
  have aπ : a≤π := (one_div_le_one_div_of_le (by norm_num : 0<(40:ℝ)) j).trans (by linarith [pi_gt_three])
  have cf := major_cont K m s hs
  have join := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable a (1/40)) (cf.intervalIntegrable _ π)
  have b := through K m s hs hc
  have c := PartitionGridIntegralBound.verified K m s hs hc
  have h : (∫ θ in a..π, major K m s θ) ≤ 49/1000 := by
    rw [←join]; linarith only [b,c]
  have absint := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=physical K m s) aπ
  have bound := mul_le_mul_of_nonneg_left absint sp
  unfold major at h
  rw [intervalIntegral.integral_const_mul] at h
  have signed := mul_le_mul_of_nonneg_left (neg_abs_le (∫ θ in a..π, physical K m s θ)) sp
  linarith

theorem verified (K m : ℕ) (hK : 40≤K) (hm : 2640 ≤ m) :
    Q K (m-1)*Q K (m+1)<Q K m^2 := by
  obtain ⟨s,hs,cent,hc⟩ := PartitionSharperCenter.center K m hK hm
  let k := K-1
  let n := m-1
  have ek : k+1=K := by dsimp [k]; omega
  have en : n+1=m := by dsimp [n]; omega
  have h := PartitionIntegralSplit.positive k m s hs (by rwa [ek]) (by rwa [ek])
    (by simpa only [ek] using PartitionShell.verified K m s hs hc cent)
    (by simpa only [ek] using outer K m s hs hc)
  have strict := PartitionTilt.strict k n (exp (-s)) (exp_pos _) (exp_lt_one_iff.mpr (by linarith)) (by simpa only [en,physical] using h)
  rw [ek,show n+2=m+1 by omega,en] at strict
  exact strict
end PartitionLargeMassFinal

/-- Strict log-concavity of the number of partitions of n into k parts in Sun's entire proposed range. -/
private lemma mass_proved : ∀ K j : ℕ, 7 ≤ K → 38 ≤ j →
    PartitionMassTransfer.Q K (j - 1) * PartitionMassTransfer.Q K (j + 1) < PartitionMassTransfer.Q K j ^ 2 := by
  intro K m hk hm
  by_cases low : K < 40
  · exact PartitionLowFinal.verified K m hk low hm
  by_cases small : m < 2640
  · exact PartitionFiniteBox.verified K m (by omega) hm small
  exact PartitionLargeMassFinal.verified K m (by omega) (by omega)

theorem OMA.solution : OMA.R_mo_479729_R1.H1 := by
  intro m hm
  by_cases large : 38 ≤ m
  · have h := mass_proved (m + 1) m (by omega) large
    change OMA.S_mo_479729.p (m - 1 + (m + 1)) (m + 1) * OMA.S_mo_479729.p (m + 1 + (m + 1)) (m + 1) <
      OMA.S_mo_479729.p (m + (m + 1)) (m + 1) ^ 2 at h
    simpa only [PartitionBoundary.plateau (m - 1) (m + 1) (by omega),
      PartitionBoundary.plateau (m + 1) (m + 1) (le_refl _),
      PartitionBoundary.plateau m (m + 1) (by omega)] using h
  · exact PartitionMassPrefix.small_logconcavity m hm (by omega)
