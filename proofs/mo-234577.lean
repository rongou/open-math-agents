import OMAStatements.S_mo_234577
import Mathlib

open OMA.S_mo_234577

namespace OMA.P_mo_234577

def tr (M : C2ChainComplex) {a b : ℤ} (h : a = b) (x : M.obj a) : M.obj b := h ▸ x

lemma tr_zero (M : C2ChainComplex) {a b : ℤ} (h : a = b) : tr M h 0 = 0 := by subst b; rfl
lemma tr_add (M : C2ChainComplex) {a b : ℤ} (h : a = b) (x y : M.obj a) :
    tr M h (x+y) = tr M h x + tr M h y := by subst b; rfl
lemma tr_neg (M : C2ChainComplex) {a b : ℤ} (h : a = b) (x : M.obj a) :
    tr M h (-x) = -tr M h x := by subst b; rfl
lemma tr_tr (M : C2ChainComplex) {a b c : ℤ} (h : a = b) (k : b = c) (x : M.obj a) :
    tr M k (tr M h x) = tr M (h.trans k) x := by subst b; subst c; rfl
lemma tr_w (M : C2ChainComplex) {a b : ℤ} (h : a = b) (p : ℤ) (x : M.obj a) :
    tr M h (tateW M p a x) = tateW M p b (tr M h x) := by subst b; rfl
lemma tr_d (M : C2ChainComplex) {a b : ℤ} (h : a = b) (x : M.obj (a+1)) :
    tr M h (M.d a x) = M.d b (tr M (congrArg (fun q : ℤ => q+1) h) x) := by subst b; rfl

def ah (M : C2ChainComplex) (q : ℤ) : M.obj q →+ M.obj q :=
  ⟨⟨M.act q, M.act_zero q⟩, M.act_add q⟩
def dh (M : C2ChainComplex) (q : ℤ) : M.obj (q+1) →+ M.obj q :=
  ⟨⟨M.d q, M.d_zero q⟩, M.d_add q⟩

lemma an (M : C2ChainComplex) (q : ℤ) (x : M.obj q) : M.act q (-x) = -M.act q x := (ah M q).map_neg x
lemma dn (M : C2ChainComplex) (q : ℤ) (x : M.obj (q+1)) : M.d q (-x) = -M.d q x := (dh M q).map_neg x

lemma diff_eq (M : C2ChainComplex) (n : ℤ) (f : TateProd M n) (p : ℤ) :
    tateDiff M n f p =
    tateW M (p+1) (n-1-p) (tr M (by omega : n-(p+1)=n-1-p) (f (p+1))) +
    if p % 2 = 0 then M.d (n-1-p) (tr M (by omega : n-p=n-1-p+1) (f p))
    else -M.d (n-1-p) (tr M (by omega : n-p=n-1-p+1) (f p)) := rfl

lemma diff_sq (M : C2ChainComplex) (n : ℤ) (f : TateProd M n) (p : ℤ) :
    tateDiff M (n-1) (tateDiff M n f) p = 0 := by
  simp only [diff_eq]
  by_cases hp : p % 2 = 0
  all_goals
    have h1 : ((p+1)%2=0) ↔ ¬ p%2=0 := by omega
    have h2 : ((p+1+1)%2=0) ↔ p%2=0 := by omega
    simp only [h1, h2, hp, if_true, if_false, not_true_eq_false, not_false_eq_true,
      tr_add, tr_neg, tr_w, tr_d, tr_tr]
    simp only [tateW, h1, h2, hp, if_true, if_false, not_true_eq_false, not_false_eq_true,
      sub_eq_add_neg, M.act_add, M.act_inv, an, M.d_add, dn, M.d_equiv, M.d_comp_d]
    abel

lemma az (M : C2ChainComplex) (q : ℤ) : M.act q (0 : M.obj q) = 0 := M.act_zero q
lemma dz (M : C2ChainComplex) (q : ℤ) : M.d q (0 : M.obj (q+1)) = 0 := M.d_zero q

lemma diff_zero (M : C2ChainComplex) (n : ℤ) (f : TateProd M n) (p : ℤ)
    (h : f p = 0) (k : f (p+1) = 0) : tateDiff M n f p = 0 := by
  simp only [diff_eq, h, k, tr_zero, tateW, az, dz, add_zero, sub_zero, neg_zero, ite_self]

lemma selfzero (x : ZMod 2) : x + x = 0 := by
  nth_rw 2 [← ZMod.neg_eq_self_mod_two x]
  exact add_neg_cancel x

lemma tr_f2 {a b : ℤ} (h : a = b) (x : ZMod 2 × ZMod 2) :
    (tr W_F2 h x : ZMod 2 × ZMod 2) = x := by subst b; rfl

lemma f2calc (x y : ZMod 2 × ZMod 2) (s t : Bool) :
    (if s then x + (x.1,x.1+x.2) else x - (x.1,x.1+x.2)) +
    (if t then ((0:ZMod 2),y.1) else -((0:ZMod 2),y.1)) = (0,x.1+y.1) := by
  revert x y s t
  decide

lemma f2diff (n : ℤ) (f : TateProd W_F2 n) (p : ℤ) :
    tateDiff W_F2 n f p = (0, (f (p+1)).1 + (f p).1) := by
  let x : ZMod 2 × ZMod 2 := f (p+1)
  let y : ZMod 2 × ZMod 2 := f p
  let h : n-(p+1)=n-1-p := by omega
  let k : n-p=n-1-p+1 := by omega
  let F : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) :=
    fun u v => (if (p+1)%2=0 then u + (u.1,u.1+u.2) else u - (u.1,u.1+u.2)) +
      (if p%2=0 then ((0:ZMod 2),v.1) else -((0:ZMod 2),v.1))
  have e : F (tr W_F2 h x) (tr W_F2 k y) = F x y :=
    congrArg₂ F (tr_f2 h x) (tr_f2 k y)
  have hh : F x y = (0,x.1+y.1) := by
    dsimp only [F]
    split <;> split
    · exact f2calc x y true true
    · exact f2calc x y true false
    · exact f2calc x y false true
    · exact f2calc x y false false
  exact e.trans hh

lemma zadd (a b : ZMod 2) (h : a+b=0) : a=b := by
  rw [← ZMod.neg_eq_self_mod_two b] at h
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg]
  exact h

lemma downzero (a : ℤ → ZMod 2) (L B : ℤ) (hz : a B = 0)
    (hs : ∀ p, L ≤ p → p < B → a (p+1) = a p) : ∀ p ≤ B, L ≤ p → a p = 0 := by
  apply Int.leInductionDown
  · exact fun _ => hz
  · intro p hp ih hL
    rw [← hs (p-1) hL (by omega), show p-1+1=p by omega, ih (by omega)]

lemma upzero (a : ℤ → ZMod 2) (A : ℤ) (hz : a A = 0)
    (hs : ∀ p < 0, a (p+1) = a p) (hA : A ≤ 0) : a 0 = 0 := by
  have h : ∀ p ≥ A, p ≤ 0 → a p = 0 := by
    apply Int.leInduction
    · exact fun _ => hz
    · intro p hp ih hp'
      rw [hs p (by omega), ih (by omega)]
  exact h 0 hA (by omega)

end OMA.P_mo_234577

open OMA.P_mo_234577

theorem OMA.solution : type_of% @OMA.S_mo_234577.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M n
    refine ⟨diff_sq M n, ?_, ?_⟩
    · intro f
      obtain ⟨B,hB⟩ := f.2
      exact ⟨B, fun p hp => diff_zero M n f.1 p (hB p hp) (hB (p+1) (by omega))⟩
    · intro f
      obtain ⟨A,B,h⟩ := f.2
      exact ⟨A-1,B, fun p hp => diff_zero M n f.1 p (h p (by omega)) (h (p+1) (by omega))⟩
  · intro M ⟨A,B,h⟩ n
    have hf (f : TateProd M n) : ∀ p, p < n-B ∨ n-A < p → f p = 0 :=
      fun p hp => h (n-p) (by omega) (f p)
    constructor
    · refine ⟨fun x y e => Subtype.ext (congrArg (fun z : TateHalf M n => z.1) e), ?_⟩
      intro g
      exact ⟨⟨g.1,n-B,n-A,hf g.1⟩, Subtype.ext rfl⟩
    · exact ⟨fun x y e => Subtype.ext e, fun g => ⟨⟨g,n-A,fun p hp => hf g p (Or.inr hp)⟩,rfl⟩⟩
  · intro q x hx
    have h0 : x.1 = 0 := congrArg Prod.snd hx
    exact ⟨(x.2,0), Prod.ext h0.symm rfl⟩
  · intro n
    constructor
    · let g : TateProd W_F2 (n-1) := fun p => (0,if p=0 then 1 else 0)
      refine ⟨⟨g,0,0,?_⟩, ?_, ?_⟩
      · intro p hp
        change (0, if p=0 then (1:ZMod 2) else 0) = (0,0)
        rw [if_neg (by omega : p≠0)]
      · intro p
        change tateDiff W_F2 (n-1) g p = 0
        rw [f2diff]
        change (0, (0:ZMod 2)+0) = ((0:ZMod 2),0)
        rw [zero_add]
      · intro f he
        obtain ⟨A,B,h⟩ := f.2
        let a : ℤ → ZMod 2 := fun p => (f.1 p).1
        have hs (p : ℤ) : a (p+1) + a p = if p=0 then 1 else 0 := by
          have hh := congrArg (fun k : TateProd W_F2 (n-1) => (k p).2) he
          rw [f2diff] at hh
          exact hh
        have hz (p : ℤ) (hp : p<A ∨ B<p) : a p = 0 := congrArg Prod.fst (h p hp)
        have h0 : a 0 = 0 := upzero a (min A 0 - 1) (hz _ (Or.inl (by omega))) (fun p hp => zadd _ _ (by simpa [show p≠0 from by omega] using hs p)) (by omega)
        have h1 : a 1 = 0 := downzero a 1 (max B 1 + 1) (hz _ (Or.inr (by omega)))
          (fun p hp _ => zadd _ _ (by simpa [show p≠0 from by omega] using hs p)) 1 (by omega) (by omega)
        have hh := hs 0
        simp [h0,h1] at hh
    · let g : TateProd W_F2 (n-1) := fun _ => (1,0)
      refine ⟨g, ?_, ?_⟩
      · intro p
        rw [f2diff]
        change (0, (1:ZMod 2)+1) = ((0:ZMod 2),0)
        rw [selfzero]
      · intro f he
        have h := congrArg (fun k : TateProd W_F2 (n-1) => (k 0).1) he
        rw [f2diff] at h
        exact zero_ne_one h
  · intro n g hg
    obtain ⟨N,hN⟩ := g.2
    let a : ℤ → ZMod 2 := fun p => (g.1 p).1
    have hs (p : ℤ) : a (p+1) = a p := by
      apply zadd
      have h := hg p
      rw [f2diff] at h
      exact congrArg Prod.snd h
    have hz (p : ℤ) (hp : N < p) : a p = 0 := congrArg Prod.fst (hN p hp)
    have ha (p : ℤ) : a p = 0 := by
      by_cases hp : N < p
      · exact hz p hp
      · exact downzero a p (N+1) (hz _ (by omega)) (fun q _ _ => hs q) p (by omega) (by omega)
    let s : ℕ → ZMod 2 := fun k => Nat.rec 0 (fun j v => v + (g.1 (N-j)).2) k
    let f : TateProd W_F2 n := fun p => (s (N+1-p).toNat,0)
    refine ⟨⟨f,N,?_⟩, ?_⟩
    · intro p hp
      change (s (N+1-p).toNat,0) = (0,0)
      rw [show (N+1-p).toNat=0 by omega]
      rfl
    · funext p
      rw [f2diff]
      apply Prod.ext
      · exact (ha p).symm
      · change s (N+1-(p+1)).toNat + s (N+1-p).toNat = (g.1 p).2
        by_cases hp : N < p
        · rw [hN p hp]
          rw [show (N+1-(p+1)).toNat=0 by omega,show (N+1-p).toNat=0 by omega]
          rfl
        · rw [show (N+1-p).toNat = (N+1-(p+1)).toNat+1 by omega]
          change s _ + (s _ + (g.1 (N-((N+1-(p+1)).toNat : ℤ))).2) = _
          rw [show N-((N+1-(p+1)).toNat : ℤ)=p by omega, ← add_assoc, selfzero, zero_add]
