import OMAStatements.S_arxiv_2610_39284
import Mathlib
open scoped BigOperators
open OMA.S_arxiv_2610_39284
namespace ChainProof
variable {s : ℕ} {m : Fin s → ℕ}
private def intCoord (x : ℚ) : Prop := ∃ n : ℤ, x = n
private lemma rootChar (x : RootIdx m → ℚ) : x ∈ rootLattice m ↔ ∀ p, intCoord (x p) := by
  classical
  constructor
  · intro hx p
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨q,rfl⟩ := hy
      by_cases h : p = q
      · subst p; exact ⟨1, by simp [simpleRoot]⟩
      · exact ⟨0, by simp [simpleRoot,h]⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a,ha⟩ := hy
      obtain ⟨b,hb⟩ := hz
      exact ⟨a+b, by rw [Pi.add_apply,ha,hb]; push_cast; ring⟩
    | neg y _ hy =>
      obtain ⟨a,ha⟩ := hy
      exact ⟨-a, by rw [Pi.neg_apply,ha]; push_cast; ring⟩
  · intro h
    choose n hn using h
    have e : x = ∑ p, n p • simpleRoot m p := by
      ext q
      simp [simpleRoot, Finset.sum_apply, Pi.single_apply, hn]
    rw [e]
    exact AddSubgroup.sum_mem _ fun p _ => AddSubgroup.zsmul_mem _
      (show simpleRoot m p ∈ rootLattice m from AddSubgroup.subset_closure ⟨p,rfl⟩) _
private def pad (x : RootIdx m → ℚ) (j : Fin s) (n : ℕ) : ℚ :=
  if h : 0 < n ∧ n ≤ 2*m j-1 then x ⟨j,⟨n-1,by omega⟩⟩ else 0
private lemma pick (x : RootIdx m → ℚ) (j : Fin s) (n : ℕ) :
    (∑ p : RootIdx m, if p.1 = j ∧ p.2.val+1 = n then x p else 0) = pad x j n := by
  classical
  unfold pad
  split_ifs with h
  · let q : RootIdx m := ⟨j,⟨n-1,by omega⟩⟩
    rw [Finset.sum_eq_single q]
    · simp [q, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    · rintro ⟨k,i⟩ _ hn
      split_ifs with hh
      · obtain ⟨hk, hi⟩ := hh
        exfalso
        apply hn
        change k = j at hk
        subst j
        change i.val + 1 = n at hi
        congr 1
        apply Fin.ext
        dsimp [q]
        omega
      · rfl
    · simp
  · apply Finset.sum_eq_zero
    rintro ⟨k,i⟩ _
    split_ifs with hh
    · obtain ⟨rfl,rfl⟩ := hh; have := i.isLt; omega
    · rfl
private lemma pairVal (x : RootIdx m → ℚ) (j : Fin s) (i : Fin (2*m j-1)) :
    form m x (simpleRoot m ⟨j,i⟩) = pad x j i.val + pad x j (i.val+2) - 2*x ⟨j,i⟩ := by
  classical
  rw [form, Matrix.toLinearMap₂'_apply]
  simp only [simpleRoot, Pi.single_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← pick, ← pick]
  have hd : 2*x ⟨j,i⟩ = ∑ p : RootIdx m, if p = ⟨j,i⟩ then 2*x p else 0 := by simp
  rw [hd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨k,l⟩ _
  by_cases h : k = j
  · subst k
    simp only [gram, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  · have hn : (Sigma.mk k l : RootIdx m) ≠ ⟨j,i⟩ := fun e => h (congrArg Sigma.fst e)
    simp [gram, hn,h]
private lemma dualChar (x : RootIdx m → ℚ) : x ∈ dualLattice m ↔
    ∀ j i, intCoord (pad x j i.val + pad x j (i.val+2) - 2*x ⟨j,i⟩) := by
  constructor
  · intro h j i
    rw [← pairVal]
    exact h _ (AddSubgroup.subset_closure ⟨_,rfl⟩)
  · intro h r hr
    induction hr using AddSubgroup.closure_induction with
    | mem y hy => obtain ⟨⟨j,i⟩,rfl⟩ := hy; rw [pairVal]; exact h j i
    | zero => exact ⟨0, by simp [form]⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u+v, by rw [map_add, hu, hv]; push_cast; ring⟩
    | neg a _ ha =>
      obtain ⟨u,hu⟩ := ha
      exact ⟨-u, by rw [map_neg, hu]; push_cast; ring⟩
private def valH (a : ZMod 2) : ℚ := (a.val : ℚ)/2
private def rep (m : Fin s → ℕ) (a : Fin s → ZMod 2) (p : RootIdx m) : ℚ :=
  if p.2.val % 2 = 0 then valH (a p.1) else 0
private lemma padRep (a : Fin s → ZMod 2) (j : Fin s) (n : ℕ) (hn : n ≤ 2*m j) :
    pad (rep m a) j n = if n%2 = 1 then valH (a j) else 0 := by
  unfold pad rep
  split_ifs <;> (try dsimp at *) <;> first | rfl | omega
private lemma repDual (a : Fin s → ZMod 2) : rep m a ∈ dualLattice m := by
  apply (dualChar _).mpr
  intro j i
  have hi := i.isLt
  rw [padRep _ _ _ (by omega), padRep _ _ _ (by omega)]
  simp only [rep]
  by_cases he : i.val % 2 = 0
  · simp only [he, if_true, if_neg (by omega : ¬ (i.val+2)%2=1), zero_ne_one, if_false, zero_add]
    exact ⟨-(a j).val, by unfold valH; push_cast; ring⟩
  · simp only [if_neg he, if_pos (by omega : i.val%2=1), if_pos (by omega : (i.val+2)%2=1)]
    exact ⟨(a j).val, by unfold valH; push_cast; ring⟩
private abbrev cl (x : dualLattice m) : Discr m := QuotientAddGroup.mk x
private lemma clEq (x y : dualLattice m) : cl x = cl y ↔ ∀ p, intCoord (x.val p - y.val p) := by
  rw [cl, cl, QuotientAddGroup.eq_iff_sub_mem]
  exact rootChar _
private def elem (m : Fin s → ℕ) (a : Fin s → ZMod 2) : dualLattice m := ⟨rep m a,repDual a⟩
private lemma vzero : valH 0 = 0 := by change (0:ℚ)/2 = 0; norm_num
private lemma vone : valH 1 = 1/2 := by rfl
private lemma bitAdd (a b : ZMod 2) : intCoord (valH (a+b) - (valH a + valH b)) := by
  have splitBit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases splitBit a with rfl|rfl <;> rcases splitBit b with rfl|rfl <;>
    simp only [zero_add, add_zero, show (1:ZMod 2)+1=0 by decide, vzero,vone]
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
private def phi (m : Fin s → ℕ) : (Fin s → ZMod 2) →+ Discr m where
  toFun a := cl (elem m a)
  map_zero' := by
    change cl (elem m 0) = cl 0
    apply (clEq _ _).mpr
    intro p
    exact ⟨0, by change rep m 0 p - 0 = _; simp [rep,vzero]⟩
  map_add' a b := by
    change cl (elem m (a+b)) = cl (elem m a + elem m b)
    apply (clEq _ _).mpr
    intro p
    change intCoord (rep m (a+b) p - (rep m a p + rep m b p))
    by_cases h : p.2.val%2=0
    · simpa only [rep,if_pos h,Pi.add_apply] using bitAdd (a p.1) (b p.1)
    · exact ⟨0,by simp [rep,h]⟩
private def firstIdx (hm : ∀ j, 1 ≤ m j) (j : Fin s) : RootIdx m := ⟨j,⟨0, by have := hm j; omega⟩⟩
private lemma bitInj (a b : ZMod 2) (h : intCoord (valH a - valH b)) : a = b := by
  obtain ⟨n, hn⟩ := h
  have e : (a.val : ℤ) - b.val = 2*n := by
    exact_mod_cast (show (a.val : ℚ) - b.val = 2*(n : ℚ) by unfold valH at hn; linarith)
  have ha := a.val_lt
  have hb := b.val_lt
  apply ZMod.val_injective
  omega
private lemma phiInj (hm : ∀ j, 1 ≤ m j) : Function.Injective (phi m) := by
  intro a b h
  funext j
  apply bitInj
  exact (clEq _ _).mp h (firstIdx hm j)
private lemma matchBit (x : ℚ) (h : intCoord (2*x)) : ∃ a : ZMod 2, intCoord (x-valH a) := by
  obtain ⟨n,hn⟩ := h
  by_cases e : n%2=0
  · refine ⟨0,n/2,?_⟩
    have hh : n = 2*(n/2) := by omega
    have he : (n:ℚ) = 2*((n/2 : ℤ):ℚ) := by exact_mod_cast hh
    rw [vzero]; linarith
  · refine ⟨1,n/2,?_⟩
    have hh : n = 2*(n/2)+1 := by omega
    have he : (n:ℚ) = 2*((n/2 : ℤ):ℚ)+1 := by exact_mod_cast hh
    rw [vone]; linarith
private lemma padSucc (x : RootIdx m → ℚ) (j : Fin s) (i : Fin (2*m j-1)) : pad x j (i.val+1) = x ⟨j,i⟩ := by
  have := i.isLt
  simp [pad,show i.val+1 ≤ 2*m j-1 by omega]
private lemma propagate (y : dualLattice m) (hm : ∀ j, 1 ≤ m j) (hf : ∀ j, intCoord (y.val (firstIdx hm j))) : ∀ p, intCoord (y.val p) := by
  rintro ⟨j,i⟩
  have recu : ∀ n, n ≤ 2*m j-1 → intCoord (pad y.val j n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 0 => exact ⟨0, by simp [pad]⟩
      | 1 => simpa [pad, hn, firstIdx] using hf j
      | k+2 =>
        let l : Fin (2*m j-1) := ⟨k, by omega⟩
        obtain ⟨a,ha⟩ := (dualChar _).mp y.property j l
        obtain ⟨b,hb⟩ := ih k (by omega) (by omega)
        obtain ⟨c,hc⟩ := ih (k+1) (by omega) (by omega)
        change pad y.val j k + pad y.val j (k+2) - 2*y.val ⟨j,l⟩ = _ at ha
        rw [← padSucc y.val j l] at ha
        change pad y.val j k + pad y.val j (k+2) - 2*pad y.val j (k+1) = _ at ha
        exact ⟨a-b+2*c, by push_cast; linarith⟩
  rw [← padSucc y.val j i]
  exact recu _ i.isLt
private lemma exhaustion (hm : ∀ j, 1 ≤ m j) (x : dualLattice m) (hx : 2 • cl x = 0) : cl x ∈ Set.range (phi m) := by
  have hx' : cl (x+x) = cl 0 := by
    let q := QuotientAddGroup.mk' ((rootLattice m).addSubgroupOf (dualLattice m))
    change q (x+x) = q 0
    rw [map_add,map_zero]
    rw [two_nsmul] at hx
    exact hx
  have hi (p) : intCoord (2*x.val p) := by
    have h := (clEq _ _).mp hx' p
    change intCoord ((x.val p+x.val p)-0) at h
    simpa only [sub_zero,two_mul] using h
  choose a ha using fun j => matchBit _ (hi (firstIdx hm j))
  refine ⟨a, Eq.symm ((clEq x (elem m a)).mpr ?_)⟩
  apply propagate (x-elem m a) hm
  exact ha
end ChainProof
open ChainProof
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main := by
  classical
  intro s m hm
  refine ⟨phi m,phiInj hm,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨a,rfl⟩
      change 2 • phi m a = 0
      rw [← map_nsmul]
      have h : 2 • a = 0 := by ext j; change 2 • a j = 0; simp [nsmul_eq_mul,show (2:ZMod 2)=0 by decide]
      rw [h,map_zero]
    · induction z using QuotientAddGroup.induction_on with
      | H x => exact exhaustion hm x
  · intro j
    have e : rep m (Pi.single j 1) = halfOdd m j := by
      funext p
      by_cases h : p.1=j <;> by_cases he : p.2.val%2=0 <;> simp [rep,halfOdd,h,he,vzero,vone]
    refine ⟨e ▸ repDual (m:=m) (Pi.single j 1),?_⟩
    apply congrArg QuotientAddGroup.mk
    exact Subtype.ext e
