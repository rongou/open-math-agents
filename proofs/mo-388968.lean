import OMAStatements.S_mo_388968
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_388968

namespace OMA.P_mo_388968

lemma complex (M : C4ModF2) (p : Nat) (v : M.ty) :
    c4Diff M (p+1) (c4Diff M p v) = M.zero := by
  letI : Std.Associative M.add := ⟨M.add_assoc⟩
  letI : Std.Commutative M.add := ⟨M.add_comm⟩
  by_cases h : p % 2 = 0
  · have h' : (p+1)%2 ≠ 0 := by omega
    simp only [c4Diff, if_pos h, if_neg h', M.act_add, M.act_pow4]
    calc
      _ = M.add (M.add (M.add v v) (M.add (M.act v) (M.act v)))
          (M.add (M.add (M.act (M.act v)) (M.act (M.act v)))
            (M.add (M.act (M.act (M.act v))) (M.act (M.act (M.act v))))) := by ac_rfl
      _ = M.zero := by simp only [M.add_self, M.zero_add]
  · have h' : (p+1)%2 = 0 := by omega
    simp only [c4Diff, if_neg h, if_pos h', M.act_add, M.act_pow4]
    calc
      _ = M.add (M.add (M.add v v) (M.add (M.act v) (M.act v)))
          (M.add (M.add (M.act (M.act v)) (M.act (M.act v)))
            (M.add (M.act (M.act (M.act v))) (M.act (M.act (M.act v))))) := by ac_rfl
      _ = M.zero := by simp only [M.add_self, M.zero_add]

lemma triv_zero (p : Nat) (b : Bool) : c4Diff trivF2 p b = false := by
  unfold c4Diff
  split <;> cases b <;> rfl

lemma triv_equiv (p : Nat) (x y : C4Cocycle trivF2 p) :
    C4CohEq trivF2 p x y ↔ x.val = y.val := by
  cases p with
  | zero => rfl
  | succ q =>
    change (∃ u : Bool, xor x.val y.val = c4Diff trivF2 q u) ↔ x.val = y.val
    simp only [triv_zero]
    have h : ∀ a b : Bool, (∃ u : Bool, xor a b = false) ↔ a = b := by decide
    exact h x.val y.val

lemma ind_even (p : Nat) (h : p%2 = 0) (v : Bool × Bool) :
    c4Diff indM1 p v = (xor v.2 v.1, xor v.1 v.2) := by
  simp only [c4Diff, if_pos h]
  rfl

lemma ind_odd (p : Nat) (h : p%2 ≠ 0) (v : Bool × Bool) :
    c4Diff indM1 p v = (false,false) := by
  simp only [c4Diff, if_neg h]
  rcases v with ⟨a,b⟩
  cases a <;> cases b <;> rfl

lemma ind_diag (p : Nat) (h : p%2 = 0) (x : C4Cocycle indM1 p) :
    x.val.1 = x.val.2 := by
  have hx := x.property
  change c4Diff indM1 p x.val = (false,false) at hx
  have hx2 := (ind_even p h x.val).symm.trans hx
  have hh : ∀ a b : Bool, (xor b a, xor a b) = (false,false) → a = b := by decide
  exact hh x.val.1 x.val.2 hx2

lemma ind_even_equiv (p : Nat) (h : p%2 = 0) (x y : C4Cocycle indM1 p) :
    C4CohEq indM1 p x y ↔ x.val.1 = y.val.1 := by
  have he : C4CohEq indM1 p x y ↔ x.val = y.val := by
    cases p with
    | zero => rfl
    | succ q =>
      have hq : q%2 ≠ 0 := by omega
      change (∃ u : Bool × Bool, (xor x.val.1 y.val.1, xor x.val.2 y.val.2) =
        c4Diff indM1 q u) ↔ x.val = y.val
      simp only [ind_odd q hq]
      have hh : ∀ x y : Bool × Bool,
          (∃ u : Bool × Bool, (xor x.1 y.1, xor x.2 y.2) = (false,false)) ↔ x = y := by decide
      exact hh x.val y.val
  refine he.trans ⟨fun hh => congrArg Prod.fst hh, fun hh => Prod.ext hh ?_⟩
  exact (ind_diag p h x).symm.trans (hh.trans (ind_diag p h y))

lemma ind_odd_equiv (p : Nat) (h : p%2 ≠ 0) (x y : C4Cocycle indM1 p) :
    C4CohEq indM1 p x y ↔ xor x.val.1 x.val.2 = xor y.val.1 y.val.2 := by
  cases p with
  | zero => omega
  | succ q =>
    have hq : q%2 = 0 := by omega
    change (∃ u : Bool × Bool, (xor x.val.1 y.val.1, xor x.val.2 y.val.2) =
      c4Diff indM1 q u) ↔ _
    simp only [ind_even q hq]
    have hh : ∀ x y : Bool × Bool,
        (∃ u : Bool × Bool, (xor x.1 y.1, xor x.2 y.2) = (xor u.2 u.1, xor u.1 u.2)) ↔
          xor x.1 x.2 = xor y.1 y.2 := by decide
    exact hh x.val y.val

lemma diff_pair (M N : C4ModF2) (p : Nat) (v : (c4Sum M N).ty) :
    c4Diff (c4Sum M N) p v = (c4Diff M p v.1, c4Diff N p v.2) := by
  unfold c4Diff
  split <;> rfl

lemma fst_cocycle (M N : C4ModF2) (p : Nat) (x : C4Cocycle (c4Sum M N) p) :
    c4Diff M p x.val.1 = M.zero := by
  have h := x.property
  rw [diff_pair] at h
  exact congrArg Prod.fst h

lemma snd_cocycle (M N : C4ModF2) (p : Nat) (x : C4Cocycle (c4Sum M N) p) :
    c4Diff N p x.val.2 = N.zero := by
  have h := x.property
  rw [diff_pair] at h
  exact congrArg Prod.snd h

end OMA.P_mo_388968

open OMA.P_mo_388968

theorem OMA.solution : type_of% @OMA.S_mo_388968.main := by
  refine ⟨complex, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨fun b => ⟨b, triv_zero p b⟩, ?_, ?_⟩
    · intro x
      exact ⟨x.val, (triv_equiv p _ _).2 rfl⟩
    · intro a b
      exact triv_equiv p _ _
  · intro p
    by_cases h : p%2 = 0
    · refine ⟨fun x => x.val.1, fun b => ⟨(b,b), ?_⟩, fun b => rfl, ind_even_equiv p h⟩
      rw [ind_even p h]
      cases b <;> rfl
    · refine ⟨fun x => xor x.val.1 x.val.2, fun b => ⟨(b,false), ind_odd p h _⟩, ?_, ind_odd_equiv p h⟩
      intro b
      cases b <;> rfl
  · intro M N p x y
    refine ⟨⟨x.val.1, fst_cocycle M N p x⟩, ⟨y.val.1, fst_cocycle M N p y⟩,
      ⟨x.val.2, snd_cocycle M N p x⟩, ⟨y.val.2, snd_cocycle M N p y⟩,
      rfl, rfl, rfl, rfl, ?_⟩
    cases p with
    | zero =>
      exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
    | succ q =>
      simp only [C4CohEq, diff_pair]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨⟨u.1, congrArg Prod.fst hu⟩, ⟨u.2, congrArg Prod.snd hu⟩⟩
      · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        exact ⟨(u,v), Prod.ext hu hv⟩
  · refine ⟨fun x => (x,x), fun y => xor y.1 y.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rfl
    · change ∀ y : Bool × Bool, xor y.1 y.2 = xor y.2 y.1
      decide
    · change ∀ x y : Bool, (x,x) = (y,y) → x = y
      decide
    · change ∀ x : Bool, xor x x = false
      decide
    · change ∀ y : Bool × Bool, xor y.1 y.2 = false → ∃ x : Bool, (x,x) = y
      decide
    · change ∀ z : Bool, ∃ y : Bool × Bool, xor y.1 y.2 = z
      decide
    · intro k
      rw [ind_even _ (by omega)]
      exact ⟨rfl, by change (true,true) ≠ (false,false); decide⟩
    · intro k
      rw [ind_odd _ (by omega)]
