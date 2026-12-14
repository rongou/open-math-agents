import OMAStatements.S_mo_307095
import Mathlib

-- Problem: mo-307095
-- Upstream: https://mathoverflow.net/questions/307095
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_307095
open OMA.S_mo_307095

theorem neg_add_cancel_right {G : Type} (g : AbGroup G) (a b : G) :
    g.add (g.add a (g.neg b)) b = a := by
  rw [g.add_assoc, g.add_left_neg, g.add_zero]

theorem add_cancel_left {G : Type} (g : AbGroup G) {a b c : G}
    (h : g.add a b = g.add a c) : b = c := by
  have h' := congrArg (g.add (g.neg a)) h
  simpa only [← g.add_assoc, g.add_left_neg, g.zero_add] using h'

theorem add_neg_self {G : Type} (g : AbGroup G) (a : G) :
    g.add a (g.neg a) = g.zero := by
  rw [g.add_comm, g.add_left_neg]

theorem hom_neg {G H : Type} {g : AbGroup G} {h : AbGroup H}
    (f : AbHom g h) (a : G) : f.toFun (g.neg a) = h.neg (f.toFun a) := by
  apply add_cancel_left h (a := f.toFun a)
  rw [← f.map_add, add_neg_self, f.map_zero, add_neg_self]

theorem cob_succ (X : CochainComplex) (n : Int) (x : X.obj (n+1)) :
    IsCoboundary X (n+1) x ↔ ∃ y : X.obj n, (X.d n).toFun y = x := by
  have aux (m : Int) (h : m+1 = n+1) :
      (∃ y : X.obj m, (h ▸ (X.d m).toFun y) = x) ↔
        ∃ y : X.obj n, (X.d n).toFun y = x := by
    have hm : m = n := by omega
    subst m
    rfl
  exact aux ((n+1)-1) (Int.sub_add_cancel (n+1) 1)

theorem cast_zero (X : CochainComplex) (m n : Int) (h : m = n) :
    (h ▸ (X.ab m).zero) = (X.ab n).zero := by
  subst n
  rfl

theorem cob_zero (X : CochainComplex) (n : Int) :
    IsCoboundary X n (X.ab n).zero := by
  unfold IsCoboundary
  refine ⟨(X.ab (n-1)).zero, ?_⟩
  rw [(X.d (n-1)).map_zero]
  exact cast_zero X _ _ _

theorem cast_comm (B C : CochainComplex) (v : ChainMap B C) (m n : Int)
    (h : m+1 = n) (a : B.obj m) :
    (v.f n).toFun (h ▸ (B.d m).toFun a) =
      (h ▸ (C.d m).toFun ((v.f m).toFun a)) := by
  subst n
  exact v.comm m a

theorem cast_dsq (B : CochainComplex) (m n : Int)
    (h : m+1 = n) (a : B.obj m) :
    (B.d n).toFun (h ▸ (B.d m).toFun a) = (B.ab (n+1)).zero := by
  subst n
  exact B.d_sq m a

theorem surj (K A I : CochainComplex) (u : ChainMap K A) (p : ChainMap A I)
    (n : Int) (hex : IsShortExact K A I u p) (hv : VanishesH K (n+1)) :
    HSurjective A I p n := by
  intro y hy
  obtain ⟨a, ha⟩ := (hex n).2.1 y
  have hda : (p.f (n+1)).toFun ((A.d n).toFun a) = (I.ab (n+1)).zero := by
    rw [p.comm, ha]
    exact hy
  obtain ⟨k, hk⟩ := ((hex (n+1)).2.2 _).1 hda
  have hkc : IsCocycle K (n+1) k := by
    apply (hex ((n+1)+1)).1
    rw [u.comm, hk, A.d_sq, (u.f ((n+1)+1)).map_zero]
  obtain ⟨b, hb⟩ := (cob_succ K n k).1 (hv k hkc)
  refine ⟨(A.ab n).add a ((A.ab n).neg ((u.f n).toFun b)), ?_, ?_⟩
  · unfold IsCocycle
    rw [(A.d n).map_add, hom_neg, ← u.comm, hb, hk, add_neg_self]
  · unfold CohomEq
    have hp : (p.f n).toFun ((u.f n).toFun b) = (I.ab n).zero :=
      ((hex n).2.2 _).2 ⟨b, rfl⟩
    rw [(p.f n).map_add, hom_neg, ha, hp]
    have hz : (I.ab n).neg (I.ab n).zero = (I.ab n).zero := by
      simpa only [(I.ab n).add_zero] using (I.ab n).add_left_neg (I.ab n).zero
    rw [hz, (I.ab n).add_zero, add_neg_self]
    exact cob_zero I n

theorem inj_succ (I B C : CochainComplex) (q : ChainMap I B) (v : ChainMap B C)
    (n : Int) (hex : IsShortExact I B C q v) (hv : VanishesH C n) :
    HInjective I B q (n+1) := by
  intro x _ hx
  obtain ⟨b, hb⟩ := (cob_succ B n _).1 hx
  have hvc : IsCocycle C n ((v.f n).toFun b) := by
    unfold IsCocycle
    rw [← v.comm, hb]
    exact ((hex (n+1)).2.2 _).2 ⟨x, rfl⟩
  have hvb := hv _ hvc
  obtain ⟨c, hc⟩ := hvb
  obtain ⟨a, ha⟩ := (hex (n-1)).2.1 c
  let z : B.obj n := Int.sub_add_cancel n 1 ▸ (B.d (n-1)).toFun a
  have hz : (v.f n).toFun z = (v.f n).toFun b := by
    dsimp [z]
    rw [← hc]
    rw [cast_comm B C v, ha]
  have hdz : (B.d n).toFun z = (B.ab (n+1)).zero :=
    cast_dsq B _ _ _ a
  have hker : (v.f n).toFun ((B.ab n).add b ((B.ab n).neg z)) = (C.ab n).zero := by
    rw [(v.f n).map_add, hom_neg, hz, add_neg_self]
  obtain ⟨i, hi⟩ := ((hex n).2.2 _).1 hker
  apply (cob_succ I n x).2
  refine ⟨i, (hex (n+1)).1 _ _ ?_⟩
  rw [q.comm, hi, (B.d n).map_add, hom_neg, hdz, hb]
  have hz' : (B.ab (n+1)).neg (B.ab (n+1)).zero = (B.ab (n+1)).zero := by
    simpa only [(B.ab (n+1)).add_zero] using (B.ab (n+1)).add_left_neg (B.ab (n+1)).zero
  rw [hz', (B.ab (n+1)).add_zero]

theorem inj (I B C : CochainComplex) (q : ChainMap I B) (v : ChainMap B C)
    (n : Int) (hex : IsShortExact I B C q v) (hv : VanishesH C (n-1)) :
    HInjective I B q n := by
  simpa only [Int.sub_add_cancel] using inj_succ I B C q v (n-1) hex hv

theorem map_cob (I B : CochainComplex) (q : ChainMap I B) (n : Int) (x : I.obj n)
    (h : IsCoboundary I n x) : IsCoboundary B n ((q.f n).toFun x) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(q.f (n-1)).toFun y, ?_⟩
  rw [← hy]
  exact (cast_comm I B q _ _ _ y).symm

theorem criterion (K A I B C : CochainComplex)
    (u : ChainMap K A) (p : ChainMap A I) (q : ChainMap I B) (v : ChainMap B C) (n : Int)
    (h1 : IsShortExact K A I u p) (h2 : IsShortExact I B C q v) :
      (VanishesH K (n + 1) → HSurjective A I p n) ∧
      (VanishesH C (n - 1) → HInjective I B q n) ∧
      (VanishesH K (n + 1) → VanishesH C (n - 1) → HImageMatches A I B p q n) := by
  refine ⟨surj K A I u p n h1, inj I B C q v n h2, ?_⟩
  intro hk hc
  refine ⟨?_, inj I B C q v n h2 hc⟩
  intro y hy
  obtain ⟨a, ha, he⟩ := surj K A I u p n h1 hk y hy
  use a, ha
  unfold CohomEq at *
  have hh := map_cob I B q n _ he
  rwa [(q.f n).map_add, hom_neg] at hh
end OMA.Aux_mo_307095

namespace OMA.Aux_mo_307095
open OMA.S_mo_307095

def bitType (b : Bool) : Type := if b then Int else Unit
def bitAb (b : Bool) : AbGroup (bitType b) := by
  cases b
  · exact zeroAb
  · exact intAb

def bitHom (b c : Bool) : AbHom (bitAb b) (bitAb c) := by
  cases b <;> cases c
  · exact ⟨fun _ => (), fun _ _ => rfl, rfl⟩
  · exact ⟨fun _ => (0 : Int), fun _ _ => rfl, rfl⟩
  · exact ⟨fun _ => (), fun _ _ => rfl, rfl⟩
  · exact ⟨id, fun _ _ => rfl, rfl⟩

theorem bit_zero (b : Bool) (h : b = false) (x : bitType b) :
    x = (bitAb b).zero := by
  subst b
  cases x
  rfl

theorem bit_exact (b c d : Bool) (h : c = (b || d)) (hd : ¬ (b = true ∧ d = true)) :
    (∀ x y, (bitHom b c).toFun x = (bitHom b c).toFun y → x = y) ∧
    (∀ z, ∃ a, (bitHom c d).toFun a = z) ∧
    (∀ a, (bitHom c d).toFun a = (bitAb d).zero ↔ ∃ k, (bitHom b c).toFun k = a) := by
  cases b <;> cases c <;> cases d <;> simp at h hd
  · refine ⟨?_, ?_, ?_⟩
    · intro x y _
      cases x; cases y; rfl
    · intro z
      cases z
      exact ⟨(), rfl⟩
    · intro a
      cases a
      exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x y _
      cases x; cases y; rfl
    · intro z
      exact ⟨z, rfl⟩
    · intro a
      change a = (0 : Int) ↔ ∃ _ : Unit, (0 : Int) = a
      exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x y h
      exact h
    · intro z
      cases z
      exact ⟨(0 : Int), rfl⟩
    · intro a
      exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩

def kAct (n : Int) : Bool := n == 0
def iAct (n : Int) : Bool := n == -1 || n == 1
def aAct (n : Int) : Bool := n == -1 || n == 0 || n == 1

theorem inactive_comm (X Y : CochainComplex) (f : ∀ n, AbHom (X.ab n) (Y.ab n))
    (n : Int) (x : X.obj n) (h : x = (X.ab n).zero) :
    (f (n+1)).toFun ((X.d n).toFun x) = (Y.d n).toFun ((f n).toFun x) := by
  rw [h, (X.d n).map_zero, (f (n+1)).map_zero, (f n).map_zero, (Y.d n).map_zero]

def p1u : ChainMap p1K p1A where
  f n := bitHom (kAct n) (aAct n)
  comm n x := by
    by_cases h : n = 0
    · subst n; rfl
    · apply inactive_comm p1K p1A (fun k => bitHom (kAct k) (aAct k)) n x
      exact bit_zero (kAct n) (by simp [kAct, h]) x

def p1p : ChainMap p1A p1I where
  f n := bitHom (aAct n) (iAct n)
  comm n x := by
    by_cases h : n = -1
    · subst n; rfl
    by_cases h' : n = 0
    · subst n; rfl
    by_cases h'' : n = 1
    · subst n; rfl
    · apply inactive_comm p1A p1I (fun k => bitHom (aAct k) (iAct k)) n x
      exact bit_zero (aAct n) (by simp [aAct, h, h', h'']) x

def p1q : ChainMap p1I p1B where
  f n := bitHom (iAct n) (aAct n)
  comm n x := by
    by_cases h : n = -1
    · subst n; rfl
    by_cases h' : n = 1
    · subst n; rfl
    · apply inactive_comm p1I p1B (fun k => bitHom (iAct k) (aAct k)) n x
      exact bit_zero (iAct n) (by simp [iAct, h, h']) x

def p1v : ChainMap p1B p1K where
  f n := bitHom (aAct n) (kAct n)
  comm n x := by
    by_cases h : n = -1
    · subst n; rfl
    by_cases h' : n = 0
    · subst n; rfl
    by_cases h'' : n = 1
    · subst n; rfl
    · apply inactive_comm p1B p1K (fun k => bitHom (aAct k) (kAct k)) n x
      exact bit_zero (aAct n) (by simp [aAct, h, h', h'']) x

theorem p1Exact1 : IsShortExact p1K p1A p1I p1u p1p := by
  intro n
  apply bit_exact (kAct n) (aAct n) (iAct n)
  all_goals by_cases h : n = 0 <;> by_cases h' : n = -1 <;> by_cases h'' : n = 1 <;>
    simp [kAct, aAct, iAct, h, h', h''] at *
  all_goals ac_rfl

theorem p1Exact2 : IsShortExact p1I p1B p1K p1q p1v := by
  intro n
  apply bit_exact (iAct n) (aAct n) (kAct n)
  all_goals by_cases h : n = 0 <;> by_cases h' : n = -1 <;> by_cases h'' : n = 1 <;>
    simp [kAct, aAct, iAct, h, h', h''] at *
  all_goals ac_rfl

end OMA.Aux_mo_307095

namespace OMA.Aux_mo_307095
open OMA.S_mo_307095

theorem not_match_target (A I B : CochainComplex) (p : ChainMap A I) (q : ChainMap I B)
    (n : Int) (hi : NonzeroH I n) (hb : VanishesH B n) :
    ¬ HImageMatches A I B p q n := by
  intro h
  obtain ⟨x, hx, hn⟩ := hi
  apply hn
  apply h.2 x hx
  apply hb
  unfold IsCocycle at *
  rw [← q.comm, hx, (q.f (n+1)).map_zero]

theorem p1Avanish : VanishesH p1A (-1) := by
  intro x hx
  have hz : x = (0 : Int) := hx
  subst x
  exact cob_zero p1A (-1)

theorem p1Bvanish : VanishesH p1B 1 := by
  intro x _
  have h := (cob_succ p1B 0 x).2
  exact h ⟨x, rfl⟩

theorem p1Inonneg : NonzeroH p1I (-1) := by
  refine ⟨(1 : Int), rfl, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := h
  change (0 : Int) = 1 at hy
  omega

theorem p1Inonpos : NonzeroH p1I 1 := by
  refine ⟨(1 : Int), rfl, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := h
  change (0 : Int) = 1 at hy
  omega

theorem p1noMatch : ¬ HImageMatches p1A p1I p1B p1p p1q (-1) := by
  intro h
  obtain ⟨a, hac, he⟩ := h.1 (1 : Int) rfl
  have hz : a = (0 : Int) := hac
  subst a
  obtain ⟨y, hy⟩ := he
  change (0 : Int) = -1 at hy
  omega

def zeroHom {G H : Type} (g : AbGroup G) (h : AbGroup H) : AbHom g h :=
  ⟨fun _ => h.zero, fun _ _ => (h.zero_add h.zero).symm, rfl⟩

def bitDiff (act δ : Int → Bool) (n : Int) : AbHom (bitAb (act n)) (bitAb (act (n+1))) :=
  if δ n then bitHom (act n) (act (n+1)) else zeroHom _ _

def bitComplex (act δ : Int → Bool) (h : ∀ n, δ n = true → δ (n+1) = false) : CochainComplex where
  obj n := bitType (act n)
  ab n := bitAb (act n)
  d n := bitDiff act δ n
  d_sq n x := by
    by_cases hn : δ n = true
    · simp [bitDiff, h n hn, zeroHom]
    · have hn' : δ n = false := by simpa using hn
      change (bitDiff act δ (n+1)).toFun ((bitDiff act δ n).toFun x) = _
      rw [show (bitDiff act δ n).toFun x = (bitAb (act (n+1))).zero by simp [bitDiff, hn', zeroHom]]
      exact (bitDiff act δ (n+1)).map_zero

def zeroComplex (act : Int → Bool) : CochainComplex :=
  bitComplex act (fun _ => false) (by simp)

def cAct (n : Int) : Bool := n == -1
def bAct (n : Int) : Bool := n == -1 || n == 0
def zAct (_ : Int) : Bool := false

def smallK := zeroComplex zAct
def smallA := p1K
def smallI := p1K
def smallB := bitComplex bAct cAct (by
  intro n hn
  have he : n = -1 := by simpa [cAct] using hn
  subst n
  rfl)
def smallC := zeroComplex cAct

def smallu : ChainMap smallK smallA where
  f n := bitHom (zAct n) (kAct n)
  comm n x := by
    apply inactive_comm smallK smallA (fun k => bitHom (zAct k) (kAct k)) n x
    exact bit_zero (zAct n) rfl x

def smallp : ChainMap smallA smallI where
  f n := bitHom (kAct n) (kAct n)
  comm n x := by
    by_cases h : n = 0
    · subst n; rfl
    · apply inactive_comm smallA smallI (fun k => bitHom (kAct k) (kAct k)) n x
      exact bit_zero (kAct n) (by simp [kAct, h]) x

def smallq : ChainMap smallI smallB where
  f n := bitHom (kAct n) (bAct n)
  comm n x := by
    by_cases h : n = 0
    · subst n; rfl
    · apply inactive_comm smallI smallB (fun k => bitHom (kAct k) (bAct k)) n x
      exact bit_zero (kAct n) (by simp [kAct, h]) x

def smallv : ChainMap smallB smallC where
  f n := bitHom (bAct n) (cAct n)
  comm n x := by
    by_cases h : n = -1
    · subst n; rfl
    by_cases h' : n = 0
    · subst n; rfl
    · apply inactive_comm smallB smallC (fun k => bitHom (bAct k) (cAct k)) n x
      exact bit_zero (bAct n) (by simp [bAct, h, h']) x

theorem smallExact1 : IsShortExact smallK smallA smallI smallu smallp := by
  intro n
  apply bit_exact (zAct n) (kAct n) (kAct n)
  all_goals simp [zAct]

theorem smallExact2 : IsShortExact smallI smallB smallC smallq smallv := by
  intro n
  apply bit_exact (kAct n) (bAct n) (cAct n)
  · simp [kAct, bAct, cAct, Bool.or_comm]
  · simp [kAct, cAct]
    omega

theorem smallAvanish (n : Int) (hn : n ≠ 0) : VanishesH smallA n := by
  intro x _
  have hx := bit_zero (kAct n) (by simp [kAct, hn]) x
  change x = (smallA.ab n).zero at hx
  rw [hx]
  exact cob_zero smallA n

theorem smallBvanish (n : Int) (hn : n ≠ 0) : VanishesH smallB n := by
  intro x hx
  by_cases h : n = -1
  · subst n
    have hz : x = (0 : Int) := hx
    subst x
    exact cob_zero smallB (-1)
  · have he := bit_zero (bAct n) (by simp [bAct, h, hn]) x
    change x = (smallB.ab n).zero at he
    rw [he]
    exact cob_zero smallB n

theorem smallBvanishZero : VanishesH smallB 0 := by
  intro x _
  exact ⟨x, rfl⟩

theorem smallInonzero : NonzeroH smallI 0 := by
  refine ⟨(1 : Int), rfl, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := h
  change (0 : Int) = 1 at hy
  omega

end OMA.Aux_mo_307095

open OMA.S_mo_307095 OMA.Aux_mo_307095 in
theorem OMA.solution : type_of% @OMA.S_mo_307095.main := by
  refine ⟨criterion, ?_, ?_⟩
  · exact ⟨p1u, p1p, p1q, p1v, p1Exact1, p1Exact2, p1Avanish,
      p1Inonneg, p1noMatch, p1Bvanish, p1Inonpos,
      not_match_target _ _ _ _ _ _ p1Inonpos p1Bvanish⟩
  · exact ⟨smallK, smallA, smallI, smallB, smallC, smallu, smallp, smallq, smallv,
      smallExact1, smallExact2, smallAvanish, smallBvanish, smallInonzero,
      not_match_target _ _ _ _ _ _ smallInonzero smallBvanishZero⟩
