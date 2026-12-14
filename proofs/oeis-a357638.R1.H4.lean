import OMAReductions.R_oeis_a357638_R1

-- Step oeis-a357638.R1.H4: hypothesis H4 of reduction oeis-a357638.R1 = conjunct 4 of the root statement OMA.S_oeis_a357638.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a357638.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a357638); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.Rat

/-! # The skew-alternating row statistic on integer partitions

Represent a partition by its Ferrers column heights. The ith row length
is the number of columns higher than i, with row indices starting at zero.
The positive signs in the skew-alternating sum occur in rows 0,3,4,7,8,...
-/

namespace Conjectures.SkewPartition
open Finset

def positive (i : ℕ) : Bool := i%4==0 || i%4==3

def rowLen {n : ℕ} (p : n.Partition) (i : ℕ) := p.parts.countP (i<·)

def skew {n : ℕ} (p : n.Partition) : ℤ :=
  ∑ i ∈ range n, if positive i then (rowLen p i : ℤ) else -(rowLen p i : ℤ)

/-- Number of positive rows in a column of height h. -/
def weight (h : ℕ) := 2*(h/4) + if h%4=0 then 0 else 1

def flip (h : ℕ) := 4*weight h-h

theorem height_bounds (h : ℕ) : weight h≤h ∧ h≤3*weight h := by
  unfold weight
  split <;> omega

theorem height_flip (h : ℕ) :
    weight (flip h)=weight h ∧ flip (flip h)=h ∧ flip h+h=4*weight h := by
  unfold flip weight
  split_ifs <;> omega

theorem flip_pos {h : ℕ} (hh : 0<h) : 0<flip h := by
  have := height_bounds h
  have := (height_flip h).2.2
  omega

def tally (s : Multiset ℕ) := (s.map weight).sum

theorem tally_bounds (s : Multiset ℕ) : tally s ≤ s.sum ∧ s.sum ≤ 3*tally s := by
  induction s using Multiset.induction with
  | empty => simp [tally]
  | cons h s ih =>
    have hh := height_bounds h
    change (Multiset.map weight s).sum ≤ s.sum ∧ _ at ih
    simp only [tally,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    omega

theorem tally_flip (s : Multiset ℕ) :
    tally (s.map flip)=tally s ∧ (s.map flip).sum+s.sum=4*tally s := by
  induction s using Multiset.induction with
  | empty => simp [tally]
  | cons h s ih =>
    have hw := (height_flip h).1
    have hh := (height_flip h).2.2
    rw [Multiset.map_cons]
    change tally (flip h ::ₘ s.map flip)=tally (h ::ₘ s) ∧
      (flip h ::ₘ s.map flip).sum+(h ::ₘ s).sum=4*tally (h ::ₘ s)
    have add (a : ℕ) (t : Multiset ℕ) : tally (a ::ₘ t)=weight a+tally t := by simp [tally]
    rw [add,add,hw,ih.1,Multiset.sum_cons,Multiset.sum_cons]
    exact ⟨rfl, by omega⟩

theorem flip_involutive (s : Multiset ℕ) : (s.map flip).map flip = s := by
  simp only [Multiset.map_map]
  simp [(height_flip _).2.1]

private theorem sign_sum (h : ℕ) :
    (∑ i ∈ range h, if positive i then (1:ℤ) else -1)=2*(weight h : ℤ)-h := by
  induction h with
  | zero => simp [weight]
  | succ h ih =>
    rw [sum_range_succ,ih]
    simp only [positive, Bool.or_eq_true,beq_iff_eq,weight,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    split_ifs <;> push_cast <;> omega

private theorem column_contribution (h B : ℕ) (hh : h≤B) :
    (∑ i ∈ range B, if i<h then (if positive i then (1:ℤ) else -1) else 0)=2*(weight h:ℤ)-h := by
  rw [← sign_sum]
  rw [← sum_filter]
  congr 1
  ext i
  simp
  omega

private theorem rectangular_sum (s : Multiset ℕ) (B : ℕ) (hs : ∀ h∈s,h≤B) :
    (∑ i ∈ range B, if positive i then ((s.countP (i<·)):ℤ) else -(s.countP (i<·):ℤ))=
      2*(tally s:ℤ)-(s.sum:ℤ) := by
  induction s using Multiset.induction with
  | empty => simp [tally]
  | cons h s ih =>
    have hh := hs h (by simp)
    have ih' := ih fun a ha => hs a (by simp [ha])
    have hc := column_contribution h B hh
    simp only [Multiset.countP_cons,Multiset.sum_cons,Nat.cast_add]
    rw [show tally (h ::ₘ s)=weight h+tally s by simp [tally], Nat.cast_add]
    calc
      _ = (∑ i ∈ range B, if positive i then ((s.countP (i<·)):ℤ) else -(s.countP (i<·):ℤ))+
          ∑ i ∈ range B, if i<h then (if positive i then (1:ℤ) else -1) else 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        split_ifs <;> simp_all
        ring
      _ = _ := by rw [ih',hc]; ring

theorem skew_eq {n : ℕ} (p : n.Partition) : skew p=2*(tally p.parts:ℤ)-n := by
  simpa [skew,rowLen,p.parts_sum] using rectangular_sum p.parts n (fun _ h => p.le_of_mem_parts h)

end Conjectures.SkewPartition

/-! # Ferrers columns and ordinary integer partitions

The multiset of column heights describes each Young diagram exactly once.
Counting the columns reaching row i recovers its usual row length.
-/

namespace Conjectures.SkewPartition
open Finset

end Conjectures.SkewPartition

/-! # The palindromic columns of Gus Wiseman's skew-alternating partition triangle

The jth column counts partitions with skew sum 2j−n. Reflecting each
Ferrers column of height h to height 4 weight(h)−h preserves j. Forgetting
the total height identifies the column with partitions of j having three
colors for an odd part and one color for an even part.
-/

namespace A357638
open Conjectures.SkewPartition Finset
noncomputable section

abbrev Fiber (n j : ℕ) := {p : n.Partition // skew p=2*(j:ℤ)-n}

def T (n j : ℕ) := Nat.card (Fiber n j)

theorem in_column {n j : ℕ} (p : n.Partition) : skew p=2*(j:ℤ)-n ↔ tally p.parts=j := by
  rw [skew_eq];omega

private def reflect {n m j : ℕ} (hnm : n+m=4*j) (p : Fiber n j) : Fiber m j := by
  have hp := (in_column p.val).mp p.property
  have hh := tally_flip p.val.parts
  have hs := p.val.parts_sum
  let q : m.Partition := ⟨p.val.parts.map flip,by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    exact flip_pos (p.val.parts_pos hb),by omega⟩
  exact ⟨q,(in_column q).mpr (hh.1.trans hp)⟩

theorem palindrome {j n : ℕ} (hn : n≤4*j) : T n j=T (4*j-n) j := by
  apply Nat.card_congr
  refine ⟨reflect (by omega),reflect (by omega),?_,?_⟩ <;> intro p <;>
    exact Subtype.ext (Nat.Partition.ext (flip_involutive p.val.parts))

theorem outside {n j : ℕ} (h : n<j ∨ 3*j<n) : T n j=0 := by
  have : IsEmpty (Fiber n j) := ⟨fun p => by
    have h₁ := (in_column p.val).mp p.property
    have h₂ := tally_bounds p.val.parts
    have h₃ := p.val.parts_sum
    omega⟩
  exact Nat.card_of_isEmpty

private theorem all_ones (m : Multiset ℕ) (hp : ∀ h∈m,0<h) (he : tally m=m.sum) :
    m=Multiset.replicate m.sum 1 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons h m ih =>
    have ht := (tally_bounds m).1
    have hb := (height_bounds h).1
    have hh := hp h (by simp)
    rw [show tally (h ::ₘ m)=weight h+tally m by simp [tally],Multiset.sum_cons] at he
    have hr := ih (fun a ha => hp a (by simp [ha])) (by omega)
    have hone : h=1 := by
      have heq : weight h=h := by omega
      unfold weight at heq
      split_ifs at heq <;> omega
    subst h
    rw [Multiset.sum_cons,add_comm 1,Multiset.replicate_succ,←hr]

theorem endpoints (j : ℕ) : T j j=1 ∧ T (3*j) j=1 := by
  have h : T j j=1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    let p : j.Partition := ⟨Multiset.replicate j 1,fun hh => by
      have := Multiset.eq_of_mem_replicate hh;omega,by simp⟩
    have hp : tally p.parts=j := by simp [p,tally,weight,Multiset.map_replicate]
    refine ⟨⟨p,(in_column p).mpr hp⟩,?_⟩
    intro q
    apply Subtype.ext
    apply Nat.Partition.ext
    have hq := (in_column q.val).mp q.property
    exact (all_ones q.val.parts (fun _ hi => q.val.parts_pos hi)
      (hq.trans q.val.parts_sum.symm)).trans (by rw [q.val.parts_sum])
  have he := palindrome (j:=j) (n:=j) (by omega)
  rw [show 4*j-j=3*j by omega] at he
  exact ⟨h,he.symm.trans h⟩

/-- A part of positive weight has one color for even weights, three for odd. -/
abbrev Color := (w : ℕ) × Fin (if w%2=0 then 1 else 3)

def encode (h : ℕ) : Color :=
  ⟨weight h, ⟨h%4-1,by unfold weight; split_ifs <;> omega⟩⟩

def decode (c : Color) : ℕ :=
  if c.1%2=0 then 2*c.1 else 2*c.1-1+c.2.val

theorem decode_encode (h : ℕ) : decode (encode h)=h := by
  simp only [decode,encode,weight]
  split_ifs <;> omega

theorem encode_decode (c : Color) : encode (decode c)=c := by
  obtain ⟨w,⟨i,hi⟩⟩ := c
  have hw : weight (decode ⟨w,⟨i,hi⟩⟩)=w := by
    simp only [weight,decode]
    split_ifs at * <;> omega
  apply Sigma.ext hw
  apply (Fin.heq_ext_iff (by change (if weight (decode _) % 2=0 then 1 else 3) = _; rw [hw])).mpr
  change (decode ⟨w,⟨i,hi⟩⟩)%4-1=i
  by_cases hw2 : w%2=0 <;> simp only [decode,hw2,if_true,if_false] at hi ⊢ <;> omega

def coloredSize (m : Multiset Color) := (m.map Sigma.fst).sum
abbrev Colored (j : ℕ) := {m : Multiset Color // (∀ c∈m,0<c.1) ∧ coloredSize m=j}
abbrev Heights (j : ℕ) := {m : Multiset ℕ // (∀ h∈m,0<h) ∧ tally m=j}

private theorem decode_weight (c : Color) : weight (decode c)=c.1 :=
  congrArg Sigma.fst (encode_decode c)

def colored_equiv (j : ℕ) : Heights j ≃ Colored j where
  toFun p := ⟨p.val.map encode, by
    refine ⟨?_,?_⟩
    · intro c hc
      obtain ⟨h,hh,rfl⟩ := Multiset.mem_map.mp hc
      change 0<weight h
      have := p.property.1 h hh
      have := height_bounds h
      omega
    · simpa [coloredSize,tally,Multiset.map_map,Function.comp_def,encode] using p.property.2⟩
  invFun c := ⟨c.val.map decode,by
    refine ⟨?_,?_⟩
    · intro h hh
      obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hh
      have hpos := c.property.1 v hv
      have hbound := (height_bounds (decode v)).1
      rw [decode_weight] at hbound
      omega
    · simpa [tally,coloredSize,Multiset.map_map,Function.comp_def,decode_weight] using c.property.2⟩
  left_inv p := Subtype.ext (by simp [Multiset.map_map,decode_encode])
  right_inv p := Subtype.ext (by simp [Multiset.map_map,encode_decode])

abbrev Column (j : ℕ) := (n : Fin (3*j+1)) × Fiber n.val j

private def forget {j : ℕ} (c : Column j) : Heights j :=
  ⟨c.2.val.parts,⟨fun _ h => c.2.val.parts_pos h,(in_column c.2.val).mp c.2.property⟩⟩

def forget_equiv (j : ℕ) : Column j ≃ Heights j := by
  apply Equiv.ofBijective forget
  constructor
  · rintro ⟨n,⟨p,hp⟩⟩ ⟨m,⟨q,hq⟩⟩ h
    have he : p.parts=q.parts := congrArg Subtype.val h
    have hnm : n=m := Fin.ext (p.parts_sum.symm.trans ((congrArg Multiset.sum he).trans q.parts_sum))
    subst m
    have hpq := Nat.Partition.ext he
    subst q
    rfl
  · intro p
    have hi := (tally_bounds p.val).2
    have hj := p.property.2
    let n : Fin (3*j+1) := ⟨p.val.sum,by omega⟩
    let q : n.val.Partition := ⟨p.val,fun h => p.property.1 _ h,rfl⟩
    exact ⟨⟨n,⟨q,(in_column q).mpr hj⟩⟩,rfl⟩

theorem column_sum (j : ℕ) : (∑ n ∈ range (3*j+1), T n j)=Nat.card (Colored j) := by
  classical
  have he := Nat.card_congr ((forget_equiv j).trans (colored_equiv j))
  rw [← he]
  change _=Nat.card (Sigma _)
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro n _
  exact Nat.card_eq_fintype_card

end
end A357638

/-! # Coefficients of the finite Euler products for the skew partition columns

For every available height, its geometric factor selects an arbitrary
multiplicity. Splitting a coefficient among those factors gives a finite
function whose value at h is the total weight of all columns of height h.
Division by the positive weight recovers their multiplicity.
-/

namespace A357638
open Conjectures.SkewPartition Finset PowerSeries
open scoped PowerSeries
noncomputable section

def geom (w : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun i => if w ∣ i then 1 else 0

private theorem total_by_height (s : Finset ℕ) (m : Multiset ℕ) (hs : ∀ h∈m,h∈s) :
    (∑ h ∈ s, m.count h * weight h)=tally m := by
  induction m using Multiset.induction with
  | empty => simp [tally]
  | cons a m ih =>
    have ha := hs a (by simp)
    have ht := ih fun h hh => hs h (by simp [hh])
    simp only [Multiset.count_cons,add_mul,sum_add_distrib]
    rw [ht]
    simp [tally,ite_mul,ha,add_comm]

private def loads (m : Multiset ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset m.toFinset (fun h => m.count h * weight h) (by
    intro h hn
    by_contra hc
    have : h ∉ m := by simpa using hc
    simp [Multiset.count_eq_zero.mpr this] at hn)

private def unpack (f : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset f.support (fun h => f h/weight h) (by
    intro h hn
    by_contra hc
    simp [Finsupp.notMem_support_iff.mp hc] at hn)

private def choices (s : Finset ℕ) (j : ℕ) :=
  (finsuppAntidiag s j).filter (fun f => ∀ h∈s, weight h ∣ f h)

private theorem loads_apply (m : Multiset ℕ) (h : ℕ) : loads m h=m.count h*weight h := rfl
private theorem unpack_apply (f : ℕ →₀ ℕ) (h : ℕ) : unpack f h=f h/weight h := rfl

private def loadEquiv (s : Finset ℕ) (j : ℕ) (hs : ∀ h∈s,0<h)
    (cover : ∀ h, 0<h → weight h≤j → h∈s) : Heights j ≃ (choices s j) := by
  have inside (p : Heights j) : ∀ h∈p.val, h∈s := by
    intro h hh
    apply cover h (p.property.1 h hh)
    rw [← p.property.2]
    exact Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨h,hh,rfl⟩)
  refine ⟨fun m => ⟨loads m,?_⟩,fun f => ⟨(unpack f.val).toMultiset,?_⟩,?_,?_⟩
  · rw [choices,mem_filter,mem_finsuppAntidiag]
    refine ⟨⟨?_,?_⟩,fun _ _ => dvd_mul_left ..⟩
    · exact (total_by_height s m.val (inside m)).trans m.property.2
    · intro h hh
      exact inside m h (Multiset.mem_toFinset.mp (Finsupp.support_onFinset_subset hh))
  · obtain ⟨hf,hd⟩ := mem_filter.mp f.property
    obtain ⟨hSum,hSub⟩ := mem_finsuppAntidiag.mp hf
    have inc : ∀ h∈(unpack f.val).toMultiset,h∈s := fun h hh =>
      hSub (Finsupp.support_onFinset_subset ((Finsupp.mem_toMultiset ..).mp hh))
    refine ⟨fun h hh => hs h (inc h hh),?_⟩
    rw [← total_by_height s _ inc]
    apply Eq.trans _ hSum
    apply sum_congr rfl
    intro h hh
    rw [Finsupp.count_toMultiset,unpack_apply,Nat.div_mul_cancel (hd h hh)]
  · intro m
    apply Subtype.ext
    ext h
    rw [Finsupp.count_toMultiset,unpack_apply,loads_apply]
    by_cases hh : h∈m.val
    · have h₁ := m.property.1 h hh
      have h₂ := height_bounds h
      exact Nat.mul_div_cancel _ (by omega)
    · simp [Multiset.count_eq_zero.mpr hh]
  · intro f
    apply Subtype.ext
    ext h
    change loads (unpack f.val).toMultiset h = f.val h
    rw [loads_apply,Finsupp.count_toMultiset,unpack_apply]
    apply Nat.div_mul_cancel
    obtain ⟨hf,hd⟩ := mem_filter.mp f.property
    by_cases hh : h∈s
    · exact hd h hh
    · have hz : h ∉ f.val.support := fun hc => hh ((mem_finsuppAntidiag.mp hf).2 hc)
      simp [Finsupp.notMem_support_iff.mp hz]

theorem finite_coeff (s : Finset ℕ) (j : ℕ) (hs : ∀ h∈s,0<h)
    (cover : ∀ h, 0<h → weight h≤j → h∈s) :
    coeff j (∏ h ∈ s, geom (weight h)) = (Nat.card (Colored j):ℚ) := by
  rw [coeff_prod,← Nat.card_congr (colored_equiv j),Nat.card_congr (loadEquiv s j hs cover),
    Nat.card_eq_fintype_card,Fintype.card_coe]
  simp only [geom,coeff_mk,prod_boole,choices,Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

end
end A357638

/-! # The Euler product for the column sums of A357638

Four consecutive column heights contribute one even part and three
versions of the preceding odd part. The finite products stabilize
coefficient by coefficient, giving the literal A298311 generating series.
-/

namespace A357638
open Conjectures.SkewPartition Finset PowerSeries Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology
noncomputable section

def factor (i : ℕ) : ℚ⟦X⟧ :=
  (1-X^(2*i+2))⁻¹ * ((1-X^(2*i+1))⁻¹)^3

private theorem geom_eq {w : ℕ} (hw : 0<w) : geom w=(1-(X:ℚ⟦X⟧)^w)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [zero_pow hw.ne'])).mpr
  ext k
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',geom,coeff_mk,coeff_one]
  by_cases hk : w≤k
  · simp only [if_pos hk,coeff_mk,Nat.dvd_sub_iff_left hk (dvd_refl w),sub_self,if_neg (show k≠0 by omega)]
  · rw [if_neg hk,sub_zero]
    by_cases h0 : k=0
    · simp [h0]
    · have hnd : ¬ w∣k := fun h => hk (Nat.le_of_dvd (by omega) h)
      simp [h0,hnd]

private def block (i : ℕ) : Finset ℕ := {4*i+1,4*i+2,4*i+3,4*i+4}

private theorem block_product (i : ℕ) : (∏ h ∈ block i, geom (weight h)) = factor i := by
  have hw (r : ℕ) (hr : 0<r) (hr' : r≤4) :
      weight (4*i+r) = if r=4 then 2*i+2 else 2*i+1 := by
    unfold weight;split_ifs <;> omega
  simp [block,hw,geom_eq (by omega : 0<2*i+1),geom_eq (by omega : 0<2*i+2),factor]
  ring

theorem euler_product :
    HasProd factor (PowerSeries.mk (fun j => (Nat.card (Colored j) : ℚ))) := by
  rw [HasProd,WithPiTopology.tendsto_iff_coeff_tendsto]
  intro j
  apply tendsto_atTop_of_eventually_const (i₀:=range j)
  intro s hsj
  have hd : Set.PairwiseDisjoint (↑s) block := by
    intro i _ k _ hne
    change Disjoint (block i) (block k)
    rw [Finset.disjoint_left]
    intro h hi hk
    simp only [block,mem_insert,mem_singleton] at hi hk
    omega
  rw [coeff_mk]
  simp_rw [← block_product]
  rw [← prod_biUnion hd,finite_coeff]
  · intro h hh
    rcases mem_biUnion.mp hh with ⟨i,_,hi⟩
    simp only [block,mem_insert,mem_singleton] at hi
    omega
  · intro h hh hweight
    apply mem_biUnion.mpr
    refine ⟨(h-1)/4, hsj (mem_range.mpr ?_),?_⟩
    · dsimp [weight] at hweight
      split_ifs at hweight <;> omega
    · simp only [block,mem_insert,mem_singleton]
      omega

theorem column_sum_product (j : ℕ) :
    ((∑ n ∈ range (3*j+1), T n j) : ℚ)=coeff j (∏' i : ℕ,factor i) := by
  rw [euler_product.tprod_eq,coeff_mk,← column_sum]
  push_cast
  rfl

end
end A357638

theorem oma_root_main_oeis_a357638 : type_of% @OMA.S_oeis_a357638.main :=
  ⟨fun _ _ h => A357638.outside h,A357638.endpoints,fun _ _ h => A357638.palindrome h,
    A357638.column_sum_product⟩

theorem OMA.solution : OMA.R_oeis_a357638_R1.H4 :=
  oma_root_main_oeis_a357638.2.2.2
