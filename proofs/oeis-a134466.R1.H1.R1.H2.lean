import OMAReductions.R_oeis_a134466_R1_H1_R1
import Mathlib

-- Derived from the merged proof proofs/oeis-a134466.lean (helpers copied verbatim; the band bounds are its lemma profile).


namespace OMA.Aux134466
open OMA.S_oeis_a134466
abbrev W := List Bool
def win (w : W) (k i : ℕ) := (w.drop i).take k
def wins (w : W) (k : ℕ) : Finset W :=
  (Finset.range (w.length+1-k)).image (win w k)
def words (k : ℕ) : Finset W := Finset.univ.image (List.ofFn (α:=Bool) (n:=k))
lemma mem_words {v : W} {k : ℕ} : v ∈ words k ↔ v.length=k := by
  classical
  constructor
  · intro h;obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h;simp
  · intro h;subst k;apply Finset.mem_image.mpr
    exact ⟨fun i => v[i],Finset.mem_univ _,List.ofFn_getElem⟩
lemma size_words (k : ℕ) : (words k).card=2^k := by
  rw [words,Finset.card_image_of_injective _ List.ofFn_injective]
  simp
lemma win_len {w : W} {k i : ℕ} (h : i+k≤w.length) : (win w k i).length=k := by
  simp [win];omega
lemma mem_wins {w v : W} {k : ℕ} : v∈wins w k ↔ ∃ i, i+k≤w.length ∧ win w k i=v := by
  simp only [wins,Finset.mem_image,Finset.mem_range]
  constructor <;> rintro ⟨i,hi,e⟩ <;> exact ⟨i,by omega,e⟩
lemma wins_sub (w : W) (k : ℕ) : wins w k ⊆ words k := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_wins.mp hv;exact mem_words.mpr (win_len hi)
lemma wins_bound (w : W) (k : ℕ) : (wins w k).card ≤ min (2^k) (w.length+1-k) := by
  apply le_min
  · rw [← size_words];exact Finset.card_le_card (wins_sub ..)
  · simpa [wins] using (Finset.card_image_le (s:=Finset.range (w.length+1-k)) (f:=win w k))
lemma blocks_split (w : W) :
    blocks w=(Finset.range (w.length+1)).biUnion (wins w) := by
  ext v
  simp only [blocks,Finset.mem_image,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
    Finset.mem_biUnion,mem_wins]
  constructor
  · rintro ⟨⟨i,j⟩,⟨hm,hij⟩,e⟩;obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm;simp only [Finset.mem_range] at hi hj;exact ⟨j-i,by omega,i,by omega,e⟩
  · rintro ⟨k,hk,i,hi,rfl⟩;exact ⟨(i,i+k),⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,by omega⟩,by simp [win]⟩
lemma counts (w : W) : nblocks w=∑ k∈Finset.range (w.length+1),(wins w k).card := by
  rw [nblocks,blocks_split,Finset.card_biUnion]
  intro i hi j hj hn;apply Finset.disjoint_left.mpr
  intro x h1 h2
  exact hn ((mem_words.mp (wins_sub _ _ h1)).symm.trans (mem_words.mp (wins_sub _ _ h2)))
def bound (n : ℕ) := ∑ k∈Finset.range (n+1),min (2^k) (n+1-k)
lemma total_bound (w : W) : nblocks w ≤ bound w.length := by
  rw [counts];exact Finset.sum_le_sum (fun k _ => wins_bound w k)
lemma tight_iff (w : W) : nblocks w=bound w.length ↔
    ∀ k≤w.length, (wins w k).card=min (2^k) (w.length+1-k) := by
  rw [counts,bound,Finset.sum_eq_sum_iff_of_le (fun i _ => wins_bound w i)]
  simp [Nat.lt_succ_iff]
def covers (w : W) (k : ℕ) := ∀ v : W, v.length=k → v∈wins w k
def uniqueWin (w : W) (k : ℕ) := ∀ i j, i+k≤w.length → j+k≤w.length →
  win w k i=win w k j → i=j
lemma full_iff (w : W) (k : ℕ) : (wins w k).card=2^k ↔ covers w k := by
  rw [← size_words]
  constructor
  · intro he v hv
    have eq := Finset.eq_of_subset_of_card_le (wins_sub w k) he.ge
    rw [eq];exact mem_words.mpr hv
  · intro h
    congr 1
    exact Finset.Subset.antisymm (wins_sub ..) (fun v hv => h v (mem_words.mp hv))
lemma distinct_iff (w : W) (k : ℕ) : (wins w k).card=w.length+1-k ↔ uniqueWin w k := by
  change ((Finset.range _).image (win w k)).card=_ ↔ _
  conv_lhs => rhs;rw [← Finset.card_range (w.length+1-k)]
  rw [Finset.card_image_iff]
  unfold Set.InjOn uniqueWin
  simp only [Finset.mem_coe,Finset.mem_range,Finset.card_range]
  constructor
  · intro h i j hi hj;exact fun he => h (by omega) (by omega) he
  · intro h i hi j hj;exact h i j (by omega) (by omega)
lemma shorter {w : W} {j k : ℕ} (h : covers w k) (hjk : j≤k) : covers w j := by
  intro v hv
  have he : (v++List.replicate (k-j) false).length=k := by simp [hv];omega
  obtain ⟨i,hi,e⟩ := mem_wins.mp (h _ he)
  refine mem_wins.mpr ⟨i,by omega,?_⟩
  have f := congrArg (List.take j) e
  have hl : v.length ≤ k := by omega
  simpa [win,List.take_take,← hv,Nat.min_eq_left hl] using f
lemma longer {w : W} {j k : ℕ} (h : uniqueWin w k) (hkj : k≤j) : uniqueWin w j := by
  intro i l hi hl he
  apply h i l (by omega) (by omega)
  simpa [win,List.take_take,Nat.min_eq_left hkj] using congrArg (List.take k) he
lemma two_levels {w : W} {k : ℕ} (hc : covers w k) (hu : uniqueWin w (k+1)) :
    nblocks w=bound w.length := by
  apply (tight_iff _).mpr
  intro j _
  have hb := wins_bound w j
  by_cases h : j≤k
  · have e := (full_iff w j).mpr (shorter hc h);omega
  · have e := (distinct_iff w j).mpr (longer hu (by omega));omega
end OMA.Aux134466
namespace OMA.Aux134466
abbrev F (k : ℕ) := GaloisField 2 k
noncomputable def bits {k : ℕ} (g : F k) (l : F k →ₗ[ZMod 2] ZMod 2) (x : F k) (i : Fin k) : Bool :=
  decide (l (g^i.val*x)≠0)
lemma two_cases (s : ZMod 2) : s=0 ∨ s=1 := by decide +revert +kernel
lemma field_encoder (k : ℕ) (hk : 0<k) :
    ∃ (g : F k) (l : F k →ₗ[ZMod 2] ZMod 2),
      IsPrimitiveRoot g (2^k-1) ∧ g≠0 ∧ Function.Bijective (bits g l) ∧
      ∀ i : Fin k, (bits g l 1 i = true ↔ i.val+1=k) := by
  classical
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α:=(F k)ˣ)
  let g : F k := u
  have hgen : IntermediateField.adjoin (ZMod 2) ({g} : Set (F k))=⊤ := by
    apply top_unique
    intro x _
    by_cases h : x=0
    · simpa [h] using (zero_mem (IntermediateField.adjoin (ZMod 2) {g}))
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 x h))
    have ex : g^n=x := by simpa [g,Units.val_pow_eq_pow_val] using congrArg (fun t : (F k)ˣ => (t:F k)) hn
    rw [← ex]
    exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton g)) n
  let pb := (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=ZMod 2) g)).map
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have ed : pb.dim=k := pb.finrank.symm.trans (GaloisField.finrank 2 hk.ne')
  have eg : pb.gen=g := rfl
  let B := pb.basis.reindex (finCongr ed)
  have bp (i : Fin k) : B i=g^i.val := by
    simp [B,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,eg]
  let last : Fin k := ⟨k-1,by omega⟩
  let l := B.coord last
  have cr (i : Fin k) : l (g^i.val) = if i=last then 1 else 0 := by
    rw [← bp];exact B.repr_self_apply i last
  have hn : Nat.card (F k)ˣ=2^k-1 := by rw [Nat.card_units,GaloisField.card 2 k hk.ne']
  have hu' : orderOf u=2^k-1 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hn
  have prim : IsPrimitiveRoot g (2^k-1) := by
    rw [← hu']
    exact (IsPrimitiveRoot.iff_def _ _).mpr ⟨by change (u : F k) ^ orderOf u = 1; rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl,
      fun n e => orderOf_dvd_of_pow_eq_one (by ext;simpa [g] using e : u^n=1)⟩
  have inj : Function.Injective (bits g l) := by
    intro x y he
    have coord (i : Fin k) : l (g^i.val*x)=l (g^i.val*y) := by
      have be := congrFun he i
      change decide (l (g^i.val*x)≠0)=decide (l (g^i.val*y)≠0) at be
      generalize l (g^i.val*x)=s at be ⊢;generalize l (g^i.val*y)=t at be ⊢
      rcases two_cases s with rfl|rfl <;> rcases two_cases t with rfl|rfl <;> simp_all
    have ee : l.comp (LinearMap.mul (ZMod 2) (F k) x)=l.comp (LinearMap.mul (ZMod 2) (F k) y) := by
      apply B.ext
      intro i;simpa [bp,mul_comm] using coord i
    by_contra hxy
    let t := g^last.val/(x-y)
    have E := congrArg (fun t' : F k →ₗ[ZMod 2] ZMod 2 => t' t) ee
    change l (x*t)=l (y*t) at E
    have HH : l ((x-y)*t)=0 := by rw [sub_mul,map_sub,E,sub_self]
    have Ht : (x-y)*t=g^last.val := by dsimp [t];field_simp [sub_ne_zero.mpr hxy]
    rw [Ht,cr,if_pos rfl] at HH;exact one_ne_zero HH
  refine ⟨g,l,prim,u.ne_zero,?_,?_⟩
  · letI := Fintype.ofFinite (F k)
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨inj,by rw [← Nat.card_eq_fintype_card (α:=F k),GaloisField.card 2 k hk.ne'];simp⟩
  · intro i
    simp only [bits,mul_one,cr,decide_eq_true_eq]
    by_cases e : i=last
    · subst i;simp [last];omega
    · rw [if_neg e];simp; intro hh;apply e;apply Fin.ext;dsimp [last];omega
end OMA.Aux134466
namespace OMA.Aux134466
def beta {K : Type} [Field K] (g : K) (i : ℕ) := (1-g^i)/(1-g)
def state {K : Type} [Field K] (g : K) (d i : ℕ) :=
  if i ≤ 1 then 0 else if i ≤ d+1 then g^(i-2) else if i ≤ 2*d+1 then beta g (i-(d+1)) else 0
def useB (d i : ℕ) : Prop := i=1 ∨ d+2 ≤ i ∧ i ≤ 2*d

lemma beta_step {K : Type} [Field K] {g : K} (hne : g≠1) (i : ℕ) :
    beta g (i+1)=g*beta g i+1 := by
  unfold beta;rw [pow_succ];field_simp [sub_ne_zero.mpr (Ne.symm hne)];ring
lemma beta_one {K : Type} [Field K] {g : K} (hne : g≠1) : beta g 1=1 := by
  simp [beta,sub_ne_zero.mpr (Ne.symm hne)]
lemma beta_inj {K : Type} [Field K] {g : K} {d : ℕ} (h : IsPrimitiveRoot g d) (hne : g≠1)
    {i j : ℕ} (hi : i<d) (hj : j<d) (e : beta g i=beta g j) : i=j := by
  unfold beta at e;apply h.pow_inj hi hj
  have h' := (div_left_inj' (sub_ne_zero.mpr (Ne.symm hne))).mp e
  exact sub_right_inj.mp h'

lemma trajectory_step {K : Type} [Field K] {g : K} {d : ℕ} (hd : 2 ≤ d)
    (h : IsPrimitiveRoot g d) (i : ℕ) : state g d (i+1)=
      if i=1 ∨ d+2 ≤ i ∧ i ≤ 2*d then g*state g d i+1 else g*state g d i := by
  have hne : g≠1 := h.ne_one (by omega)
  by_cases ha : i=0
  · subst i;simp [state]
  by_cases hb : i=1
  · subst i;simp [state,show 2 ≤ d+1 by omega]
  by_cases hc : i ≤ d
  · have hh : i+1-2=i-2+1 := by omega
    simp [state,show ¬ i+1 ≤ 1 by omega,show ¬ i ≤ 1 by omega,show i+1 ≤ d+1 by omega,
      show i ≤ d+1 by omega,hb,show ¬ d+2 ≤ i by omega,hh,pow_succ,mul_comm]
  by_cases he : i=d+1
  · subst i
    have hn : g*g^(d-1)=1 := by rw [← pow_succ',show d-1+1=d by omega,h.pow_eq_one]
    simp [state,show ¬ d+1 ≤ 1 by omega,show ¬ d+1+1 ≤ 1 by omega,show d+1+1 ≤ 2*d+1 by omega,
      show d+1-2=d-1 by omega,beta_one hne,hn] <;> omega
  by_cases hi : i ≤ 2*d
  · have eq : i+1-(d+1)=(i-(d+1))+1 := by omega
    simp [state,show ¬ i ≤ 1 by omega,show ¬ i+1 ≤ 1 by omega,show ¬ i ≤ d+1 by omega,
      show ¬ i+1 ≤ d+1 by omega,show i ≤ 2*d+1 by omega,show i+1 ≤ 2*d+1 by omega,
      show d+2 ≤ i by omega,hi,eq,beta_step hne]
  by_cases last : i=2*d+1
  · subst i
    simp [state,show ¬ 2*d+1+1 ≤ 1 by omega,show ¬ 2*d+1 ≤ 1 by omega,
      show ¬ 2*d+1+1 ≤ d+1 by omega,show ¬ 2*d+1 ≤ d+1 by omega,show ¬ 2*d+1=1 by omega,
      show 2*d+1-(d+1)=d by omega,beta,h.pow_eq_one] <;> omega
  · simp [state,show ¬ i+1 ≤ 2*d+1 by omega,show ¬ i ≤ 2*d+1 by omega,show ¬ i ≤ 1 by omega,
      show ¬ i+1 ≤ 1 by omega,show ¬ i+1 ≤ d+1 by omega,show ¬ i ≤ d+1 by omega,hb,hi]

lemma track_a {K : Type} [Field K] (g : K) {d i : ℕ} (hi : i ≤ 2*d) (ha : ¬useB d i) :
    state g d i=if i=0 then 0 else g^(i-2) := by
  unfold useB at ha
  by_cases e : i=0
  · simp [e,state]
  · simp [e,state,show ¬ i ≤ 1 by omega,show i ≤ d+1 by omega]
lemma track_b {K : Type} [Field K] (g : K) {d i : ℕ} (hb : useB d i) :
    state g d i=beta g (if i=1 then 0 else i-(d+1)) := by
  rcases hb with rfl|⟨ha,hb⟩
  · simp [state,beta]
  · simp [state,show ¬ i ≤ 1 by omega,show ¬ i ≤ d+1 by omega,show i ≤ 2*d+1 by omega,show i≠1 by omega]

lemma edges_inj {K : Type} [Field K] {g : K} {d : ℕ} (hd : 2 ≤ d) (hg : g≠0)
    (h : IsPrimitiveRoot g d) {i j : ℕ} (hi : i ≤ 2*d) (hj : j ≤ 2*d)
    (e : state g d i=state g d j) (e' : state g d (i+1)=state g d (j+1)) : i=j := by
  classical
  rw [trajectory_step hd h,trajectory_step hd h,e] at e'
  by_cases ai : useB d i <;> by_cases aj : useB d j
  · rw [track_b g ai,track_b g aj] at e
    unfold useB at ai aj
    have H := beta_inj h (h.ne_one (by omega)) (i:=if i=1 then 0 else i-(d+1))
      (j:=if j=1 then 0 else j-(d+1)) (by split <;> omega) (by split <;> omega) e
    split at H <;> split at H <;> omega
  · unfold useB at ai aj;rw [if_pos ai,if_neg aj] at e';simp at e'
  · unfold useB at ai aj;rw [if_neg ai,if_pos aj] at e';simp at e'
  · rw [track_a g hi ai,track_a g hj aj] at e
    unfold useB at ai aj
    split at e <;> split at e
    · omega
    · exact False.elim (pow_ne_zero _ hg e.symm)
    · exact False.elim (pow_ne_zero _ hg e)
    · have E := h.pow_inj (i:=i-2) (j:=j-2) (by omega) (by omega) e;omega

lemma track_cover {k d : ℕ} {g : F k} (hk : 0<k) (hd : 2 ≤ d) (hn : d+1=2^k)
    (hg : g≠0) (h : IsPrimitiveRoot g d) (x : F k) :
    ∃ i, 1 ≤ i ∧ i ≤ d+1 ∧ state g d i=x := by
  classical
  letI := Fintype.ofFinite (F k)
  let v (i : Fin (d+1)) := state g d (i.val+1)
  have eq (i : Fin (d+1)) : v i=if i.val=0 then 0 else g^(i.val-1) := by
    simp [v,state,show i.val ≤ d by omega]
  have hv : Function.Injective v := by
    intro i j e
    rw [eq,eq] at e
    split at e <;> split at e
    · apply Fin.ext;omega
    · exact False.elim (pow_ne_zero _ hg e.symm)
    · exact False.elim (pow_ne_zero _ hg e)
    · have H := h.pow_inj (i:=i.val-1) (j:=j.val-1) (by omega) (by omega) e;apply Fin.ext;omega
  have bij := (Fintype.bijective_iff_injective_and_card v).mpr ⟨hv,by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,GaloisField.card 2 k hk.ne',hn]⟩
  obtain ⟨i,hi⟩ := bij.2 x
  exact ⟨i.val+1,by omega,by omega,hi⟩
end OMA.Aux134466
namespace OMA.Aux134466
open OMA.S_oeis_a134466
def draw (s : ℕ → Bool) (o n : ℕ) : W := List.ofFn fun i : Fin n => s (o+i.val)
lemma draw_win (s : ℕ → Bool) (o n k i : ℕ) (hi : i+k ≤ n) :
    win (draw s o n) k i = List.ofFn (fun j : Fin k => s (o+i+j.val)) := by
  apply List.ext_getElem
  · simp [win,draw];omega
  · intro j h1 h2;simp [win,draw,Nat.add_assoc]
lemma win_prefix {w : W} {i j k : ℕ} (h : win w (k+1) i=win w (k+1) j) :
    win w k i=win w k j ∧ win w k (i+1)=win w k (j+1) := by
  constructor
  · simpa [win,List.take_take] using congrArg (List.take k) h
  · simpa [win,List.drop_take,List.drop_drop,Nat.add_comm] using congrArg (List.drop 1) h

def zeroPrefix (w : W) (s : ℕ) : Prop := ∀ j<s, w[j]?=some false
lemma zeroPrefix_win {w : W} {k i : ℕ} (h : zeroPrefix w (i+k)) (hlen : i+k ≤ w.length) :
    win w k i=List.replicate k false := by
  apply List.ext_getElem
  · rw [win_len hlen,List.length_replicate]
  · intro j hj hj';have hji : i+j < i+k := by simp at hj';omega
    have e := h _ hji
    rw [List.getElem?_eq_getElem (by omega)] at e
    simpa [win] using Option.some.inj e
lemma no_long_zero {w : W} {k : ℕ} (h : uniqueWin w k) (hk : k+1 ≤ w.length) :
    ¬zeroPrefix w (k+1) := by
  intro hz
  have h0 : zeroPrefix w (0+k) := fun j hj => hz j (by omega)
  have h1 : zeroPrefix w (1+k) := by simpa [Nat.add_comm] using hz
  have e := h 0 1 (by omega) (by omega) ((zeroPrefix_win h0 (by omega)).trans (zeroPrefix_win h1 (by omega)).symm)
  omega

lemma make_word {k d n : ℕ} (hk : 2 ≤ k) (hd : d+1=2^k)
    (hlo : d+k ≤ n) (hhi : n ≤ 2*d+k+1) :
    ∃ w : W, w.length=n ∧ covers w k ∧ uniqueWin w (k+1) ∧
      zeroPrefix w (if n=d+k then k else k+1) := by
  classical
  have dd : 2 ≤ d := by have := Nat.pow_le_pow_right (by decide : 0<2) hk;omega
  obtain ⟨g,l,hroot,hg,hbij,hunit⟩ := field_encoder k (by omega)
  rw [← hd, Nat.add_sub_cancel] at hroot
  let s (i : ℕ) : Bool := decide (l (state g d i)≠0)
  have pulse {j : ℕ} (hj : j+1<k) : l (g^j)=0 := by
    have h := hunit ⟨j,by omega⟩
    simp [bits,show j+1≠k by omega] at h
    exact h
  have obs (i j : ℕ) (hj : j<k) : s (i+j) = bits g l (state g d i) ⟨j,hj⟩ := by
    induction j generalizing i with
    | zero => simp [s,bits]
    | succ j ih =>
      rw [show i+(j+1)=i+1+j by omega,ih (i+1) (by omega)]
      unfold bits
      rw [trajectory_step dd hroot]
      split <;> simp [mul_add,map_add,pulse hj,pow_succ,mul_assoc]
  let o : ℕ := if n=d+k then 1 else 0
  have om : o ≤ 1 := by simp [o];split <;> omega
  have coverRange : d+1+k  ≤  n+o := by simp [o];split <;> omega
  have edgeRange : n+o ≤ 2*d+k+1 := by simp [o];split <;> omega
  let w := draw s o n
  have wl : w.length=n := by simp [w,draw]
  have vw (i : ℕ) (hi : i+k ≤ n) :
      win w k i=List.ofFn (bits g l (state g d (o+i))) := by
    rw [show w=draw s o n from rfl,draw_win _ _ _ _ _ hi]
    congr 1;funext j;exact obs _ _ j.isLt
  refine ⟨w,wl,?_,?_,?_⟩
  · intro v hv
    let a : Fin k → Bool := fun j => v[j.val]'(by omega)
    obtain ⟨x,hx⟩ := hbij.2 a
    obtain ⟨i,i1,id',hi⟩ := track_cover (by omega : 0<k) dd hd hg hroot x
    refine mem_wins.mpr ⟨i-o,by omega,?_⟩
    rw [vw _ (by omega),show o+(i-o)=i by omega,hi,hx]
    apply List.ext_getElem <;> simp [a,hv]
  · intro i j hi hj e
    obtain ⟨e1,e2⟩ := win_prefix e
    rw [vw i (by omega),vw j (by omega)] at e1
    rw [vw (i+1) (by omega),vw (j+1) (by omega)] at e2
    have a := hbij.1 (List.ofFn_injective e1)
    have b := hbij.1 (List.ofFn_injective e2)
    have H := edges_inj dd hg hroot (i:=o+i) (j:=o+j) (by omega) (by omega) a
      (by simpa [Nat.add_assoc] using b)
    omega
  · intro j hj
    have hjo : j<n := by split at hj <;> omega
    rw [List.getElem?_eq_getElem (by omega)]
    change some ((draw s o n)[j]'(by simp [draw,hjo]))=some false
    simp only [draw,List.getElem_ofFn,Option.some.injEq]
    by_cases h : n=d+k
    · simp only [h,if_true] at hj
      rw [obs _ _ hj];simp [o,h,state,bits]
    · simp only [h,if_false] at hj
      by_cases lt : j<k
      · rw [obs _ _ lt];simp [o,h,state,bits]
      · have e : o+j=1+(k-1) := by simp [o,h];omega
        rw [e,obs 1 _ (by omega)];simp [state,bits]
end OMA.Aux134466
namespace OMA.Aux134466
open OMA.S_oeis_a134466
@[simp] lemma word_len (n m : ℕ) : (word n m).length=n := by simp [word]
lemma word_get {n m i : ℕ} (hi : i<n) :
    (word n m)[i]'(by simpa using hi)=m.testBit (n-1-i) := by
  simp [word,Nat.testBit_eq_decide_div_mod_eq,Bool.beq_eq_decide_eq]
lemma word_succ (n m : ℕ) : word (n+1) m=m.testBit n::word n m := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [word_get (by simpa using hi)]
    cases i with
    | zero => simp
    | succ i => simp only [List.getElem_cons_succ];rw [word_get (by simp at hi;omega)]
                congr 1 <;> omega
lemma word_add (n m : ℕ) : word n (2^n+m)=word n m := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i<n := by simpa using hi
    rw [word_get h,word_get h,Nat.testBit_two_pow_add_gt (by omega : n-1-i<n)]
def number : W → ℕ
  | [] => 0
  | b::w => (if b then 2^w.length else 0)+number w
lemma number_lt (w : W) : number w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [number,pow_succ] <;> omega
lemma word_number (w : W) : word w.length (number w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h := number_lt w
    cases b <;> simp [number,word_succ,Nat.testBit_lt_two_pow h,Nat.testBit_two_pow_add_eq,word_add,ih]
lemma prefix_cons {b : Bool} {w : W} {t : ℕ} :
    zeroPrefix (b::w) (t+1) ↔ b=false ∧ zeroPrefix w t := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by omega),fun j hj => by simpa using h (j+1) (by omega)⟩
  · rintro ⟨rfl,h⟩ j hj
    cases j with
    | zero => rfl
    | succ j => simpa using h j (by omega)
lemma prefix_word {n m t : ℕ} (hm : m<2^n) (ht : t ≤ n) :
    zeroPrefix (word n m) t ↔ m<2^(n-t) := by
  induction t generalizing n with
  | zero => simp [zeroPrefix,hm]
  | succ t ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have ht' : t ≤ s := by omega
    have le : 2^(s-t)  ≤  2^s := Nat.pow_le_pow_right (by decide) (by omega)
    rw [word_succ,prefix_cons,Nat.succ_sub_succ_eq_sub]
    by_cases hs : m<2^s
    · simp [Nat.testBit_lt_two_pow hs,ih hs ht']
    · simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega : 2^s ≤ m) hm]
      omega

def best (n r : ℕ) := (List.range r).foldl (scan n) (0,0)
lemma best_succ (n r : ℕ) : best n (r+1)=scan n (best n r) r := by
  simp [best,List.range_succ]
lemma best_spec (n r : ℕ) :
    (best n (r+1)).2  ≤  r ∧ (best n (r+1)).1=nblocks (word n (best n (r+1)).2) ∧
    ∀ i ≤ r, nblocks (word n i) ≤ (best n (r+1)).1 ∧
      (nblocks (word n i)=(best n (r+1)).1 → (best n (r+1)).2 ≤ i) := by
  induction r with
  | zero =>
    rw [best_succ,show best n 0=(0,0) from rfl]
    unfold scan;simp only;split
    · simp
    · rename_i h
      have z : nblocks (word n 0)=0 := by omega
      simp [z]
  | succ r ih =>
    rw [best_succ n (r+1)];unfold scan
    obtain ⟨hr,hs,hi⟩ := ih
    split
    · rename_i hg
      refine ⟨le_rfl,rfl,fun i hi' => ?_⟩
      by_cases e : i=r+1
      · simp [e]
      · obtain ⟨h1,h2⟩ := hi i (by omega)
        exact ⟨by omega,by omega⟩
    · rename_i hg
      refine ⟨by omega,hs,fun i hi' => ?_⟩
      by_cases e : i=r+1
      · subst i;exact ⟨by omega,fun _ => by omega⟩
      · exact hi i (by omega)
lemma argmax (n : ℕ) : a n<2^n ∧ ∀ i<2^n,
    nblocks (word n i) ≤ nblocks (word n (a n)) ∧
    (nblocks (word n i)=nblocks (word n (a n)) → a n ≤ i) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 2^n≠0)
  change 2^n=r+1 at hr
  have h := best_spec n r
  rw [← hr] at h
  change (best n (2^n)).2<2^n ∧ _
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨by omega,fun i hi => ?_⟩
  have H := h3 i (by omega)
  rw [h2] at H
  exact H
lemma optimal {n : ℕ} {w : W} (hw : w.length=n) (he : nblocks w=bound n) :
    nblocks (word n (a n))=bound n ∧ a n ≤ number w := by
  have h := number_lt w
  rw [hw] at h
  have ⟨h1,h2⟩ := (argmax n).2 _ h
  rw [← hw,word_number,hw] at h1 h2
  have hb := total_bound (word n (a n))
  rw [word_len] at hb
  exact ⟨by omega,h2 (by omega)⟩
end OMA.Aux134466
namespace OMA.Aux134466
open OMA.S_oeis_a134466
def level (k : ℕ) := 2^k+k-1
def zeros (k n : ℕ) := if n=level k then k else k+1
lemma level_succ (k : ℕ) : level (k+1)=2*2^k+k := by simp [level,pow_succ];omega
lemma level_add (k : ℕ) : level k+1=2^k+k := by have := Nat.two_pow_pos k;unfold level;omega
lemma level_strict : StrictMono level := by
  apply strictMono_nat_of_lt_succ;intro k
  rw [level_succ];have := level_add k;have := Nat.two_pow_pos k;omega
lemma level_exists {n : ℕ} (hn : 5 ≤ n) : ∃k, 2 ≤ k ∧ level k ≤ n ∧ n<level (k+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨2,by decide,by decide,by decide⟩
  | succ n hn ih =>
    obtain ⟨k,hk,h1,h2⟩ := ih
    by_cases e : n+1=level (k+1)
    · exact ⟨k+1,by omega,by omega,e ▸ level_strict (Nat.lt_succ_self _)⟩
    · exact ⟨k,hk,by omega,by omega⟩

lemma profile {k n : ℕ} (hk : 2 ≤ k) (hl : level k ≤ n) (hu : n<level (k+1)) :
    nblocks (word n (a n))=bound n ∧ covers (word n (a n)) k ∧
    uniqueWin (word n (a n)) (zeros k n) ∧ zeroPrefix (word n (a n)) (zeros k n) ∧
    2^(n-zeros k n-1)  ≤  a n ∧ a n<2^(n-zeros k n) := by
  let d := 2^k-1
  have hpow : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have ed : d+1=2^k := by dsimp [d];omega
  have el : level k=d+k := by have := level_add k;omega
  rw [level_succ] at hu
  obtain ⟨w,hwn,hc,hq,hz⟩ := make_word (n:=n) hk ed (by omega) (by omega)
  have he := optimal hwn (by simpa [← hwn] using two_levels hc hq)
  have hzt : zeros k n+1 ≤ n := by unfold zeros;split <;> omega
  have b := number_lt w
  rw [hwn] at b
  have hz' : zeroPrefix (word n (number w)) (zeros k n) := by
    rw [← hwn,word_number,hwn];simpa only [zeros,el] using hz
  have upper := (prefix_word b (by omega)).mp hz'
  have am := (argmax n).1
  have az := (prefix_word am (by omega : zeros k n ≤ n)).mpr (by omega)
  have heq : nblocks (word n (a n))=bound (word n (a n)).length := by simpa using he.1
  have tight := (tight_iff _).mp heq
  have full := tight k (by simp;omega)
  simp only [word_len] at full
  rw [min_eq_left (by omega)] at full
  have un : uniqueWin (word n (a n)) (zeros k n) := by
    apply (distinct_iff ..).mp
    rw [tight _ (by simp;omega),word_len,min_eq_right]
    unfold zeros
    split
    · omega
    · rw [pow_succ];omega
  have low := no_long_zero un (by simpa using hzt)
  rw [prefix_word am hzt] at low
  have sub : n-(zeros k n+1)=n-zeros k n-1 := by omega
  rw [sub] at low
  exact ⟨he.1,(full_iff ..).mp full,un,az,by omega,by omega⟩

lemma shift_win (b : Bool) (w : W) (k i : ℕ) : win (b::w) k (i+1)=win w k i := by simp [win]
lemma cons_full {w : W} {k : ℕ} (hc : covers w k) : covers (false::w) k := by
  intro v hv
  obtain ⟨i,hi,h⟩ := mem_wins.mp (hc v hv)
  exact mem_wins.mpr ⟨i+1,by simp;omega,(shift_win ..).trans h⟩
lemma cons_distinct {w : W} {k : ℕ} (hu : uniqueWin w k) : uniqueWin (false::w) (k+1) := by
  intro i j hi hj h
  have e := (win_prefix h).2
  rw [shift_win,shift_win] at e
  exact hu i j (by simp at hi;omega) (by simp at hj;omega) e
lemma tail_full {w : W} {k : ℕ} (h : covers (false::w) k)
    (hz : zeroPrefix (false::w) (k+1)) (hk : k ≤ w.length) : covers w k := by
  intro v hv
  obtain ⟨i,hi,e⟩ := mem_wins.mp (h v hv)
  cases i with
  | zero =>
    have h0 := zeroPrefix_win (i:=0) (k:=k) (w:=false::w) (fun j hj => hz j (by omega)) (by simp;omega)
    have h1 := zeroPrefix_win (i:=1) (k:=k) (w:=false::w) (by simpa [Nat.add_comm] using hz) (by simp;omega)
    refine mem_wins.mpr ⟨0,by omega,?_⟩
    exact (shift_win false w k 0).symm.trans (h1.trans (h0.symm.trans e))
  | succ i =>
    exact mem_wins.mpr ⟨i,by simp at hi;omega,(shift_win false w k i).symm.trans e⟩
lemma repeat_at {k : ℕ} (hk : 2 ≤ k) : a (level k+1)=a (level k) := by
  let n := level k
  have hpow : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have en : n+1=2^k+k := level_add _
  have hgap : n+1<level (k+1) := by rw [level_succ];omega
  obtain ⟨he,hc,hu,_,_,_⟩ := profile hk (le_refl n) (by omega)
  rw [show zeros k n=k by simp [zeros,n]] at hu
  have hp := two_levels (cons_full hc) (cons_distinct hu)
  have hm := (argmax n).1
  have sm : a n<2^(n+1) := by rw [pow_succ];omega
  have new : word (n+1) (a n)=false::word n (a n) := by rw [word_succ,Nat.testBit_lt_two_pow hm]
  obtain ⟨ee,hc',_,hz,_,hb⟩ := profile hk (n:=n+1) (by omega) hgap
  have z : zeros k (n+1)=k+1 := by simp [zeros,n]
  rw [z] at hz hb
  have hm' : a (n+1)<2^n := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  have new' : word (n+1) (a (n+1))=false::word n (a (n+1)) := by rw [word_succ,Nat.testBit_lt_two_pow hm']
  rw [new'] at hc' hz
  have ht := tail_full hc' hz (by simp;omega)
  have unique : uniqueWin (word n (a (n+1))) k := by
    apply (distinct_iff ..).mp
    rw [(full_iff ..).mpr ht,word_len];omega
  have htight := two_levels ht (longer unique (by omega))
  apply Nat.le_antisymm
  · apply ((argmax (n+1)).2 _ sm).2
    rw [ee,new];simpa using hp
  · apply ((argmax n).2 _ hm').2
    simpa [he] using htight
end OMA.Aux134466
namespace OMA.Aux134466
open OMA.S_oeis_a134466
lemma same_width {n k l : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (ek : level k ≤ n) (uk : n<level (k+1))
    (el : level l ≤ n+1) (ul : n+1<level (l+1))
    (z : zeros k n=zeros l (n+1)) : a n<a (n+1) := by
  have ⟨_,_,_,_,_,hi⟩ := profile hk ek uk
  have ⟨_,_,_,_,lo,_⟩ := profile hl el ul
  have p : zeros k n ≤ n := by
    have e := level_add k;have h : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
    unfold zeros;split <;> omega
  rw [← z,show n+1-zeros k n-1=n-zeros k n by omega] at lo
  omega
lemma even_when {n : ℕ} (hn : 5 ≤ n) (he : a (n+1)=a n) :
    ∃ k, 1 ≤ k ∧ n+1=2^k+k := by
  obtain ⟨k,hk,el,eu⟩ := level_exists hn
  by_cases e : n=level k
  · exact ⟨k,by omega,by rw [e,level_add]⟩
  by_cases t : n+1=level (k+1)
  · have z : zeros k n=zeros (k+1) (n+1) := by simp [zeros,e,t]
    have h := same_width hn hk (by omega : 2 ≤ k+1) el eu t.ge
      (by rw [t];exact level_strict (Nat.lt_succ_self _)) z
    omega
  · have h := same_width hn hk hk el eu (by omega) (by omega)
      (by simp [zeros,e,show n+1≠level k by omega])
    omega
lemma small_no {n : ℕ} (hn : 2 ≤ n) (hn' : n≤5) (e : a n=a (n-1)) : ∃k, 1≤k ∧ n=2^k+k := by
  interval_cases n
  · exact False.elim ((by decide +kernel : a 2≠a 1) e)
  · exact ⟨1,by decide,by decide⟩
  · exact False.elim ((by decide +kernel : a 4≠a 3) e)
  · exact False.elim ((by decide +kernel : a 5≠a 4) e)
end OMA.Aux134466

open OMA.S_oeis_a134466 OMA.Aux134466 in
theorem OMA.solution : OMA.R_oeis_a134466_R1_H1_R1.H2 := by
  intro n k hn hlo hhi
  by_cases hk : 2 ≤ k
  · have hls := level_succ k
    have hla := level_add k
    rw [pow_succ] at hhi
    by_cases htop : n = level (k+1)
    · have hu : n < level (k+1+1) := by rw [htop]; exact level_strict (Nat.lt_succ_self _)
      have hp := (profile (k:=k+1) (n:=n) (by omega) (le_of_eq htop.symm) hu).2.2.2.2.2
      have hz : zeros (k+1) n = k+1 := by unfold zeros; rw [if_pos htop]
      rw [hz] at hp
      have e1 : n - (k+1) - 1 = n - (k+2) := by omega
      first | (rw [e1] at hp; exact hp) | exact hp
    · have hp := (profile (k:=k) (n:=n) hk (by omega) (by omega)).2.2.2.2.2
      have hne : n ≠ level k := by omega
      have hz : zeros k n = k+1 := by unfold zeros; rw [if_neg hne]
      rw [hz] at hp
      have e1 : n - (k+1) - 1 = n - (k+2) := by omega
      first | (rw [e1] at hp; exact hp) | exact hp
  · have hk' : k = 0 ∨ k = 1 := by omega
    have h5 : n ≤ 5 := by
      rcases hk' with rfl | rfl <;> norm_num at hhi <;> omega
    revert hlo hhi
    interval_cases n <;> rcases hk' with rfl | rfl <;> decide +kernel
