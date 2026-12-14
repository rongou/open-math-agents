import OMAStatements.S_mo_258234
import Mathlib

open OMA.S_mo_258234

namespace OMA.P_mo_258234

variable {A B C : AbGroup}

theorem cancel (x y z : A.Carrier) (h : A.add x z = A.add y z) : x = y := by
  have h' := congrArg (fun t => A.add t (A.neg z)) h
  simpa only [A.add_assoc, A.add_comm z (A.neg z), A.add_left_neg, A.add_zero] using h'

theorem shuffle (a b c d : A.Carrier) : A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  simp only [A.add_assoc]
  rw [← A.add_assoc b c d, A.add_comm b c, A.add_assoc]

theorem mapneg (f : AbHom A B) (x : A.Carrier) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply cancel (z := f.toFun x)
  rw [← f.map_add, A.add_left_neg, f.map_zero, B.add_left_neg]

def fromInv (f : AbHom A B) (g : B.Carrier → A.Carrier)
    (l : ∀ x, g (f.toFun x) = x) (r : ∀ y, f.toFun (g y) = y) : AbIso A B where
  fwd := f
  bwd := ⟨g, by rw [← f.map_zero, l], fun x y => by
    apply_fun f.toFun using (fun a b h => by rw [← l a, ← l b, h])
    rw [r, f.map_add, r, r]⟩
  left_inv := l
  right_inv := r

def sym (e : AbIso A B) : AbIso B A := ⟨e.bwd, e.fwd, e.right_inv, e.left_inv⟩

def trans (e : AbIso A B) (f : AbIso B C) : AbIso A C :=
  ⟨f.fwd.comp e.fwd, e.bwd.comp f.bwd,
    fun x => by change e.bwd.toFun (f.bwd.toFun (f.fwd.toFun (e.fwd.toFun x))) = x; rw [f.left_inv, e.left_inv],
    fun y => by change f.fwd.toFun (e.fwd.toFun (e.bwd.toFun (f.bwd.toFun y))) = y; rw [e.right_inv, f.right_inv]⟩

def red (S : ChernSuspensionSystem) : AbIso (AbKernel S.iK) (AbKernel S.iH) :=
  fromInv
    ⟨fun x => ⟨S.ch_SM.fwd.toFun x.val, by rw [S.nat_i, x.property, S.ch_pt.fwd.map_zero]⟩,
      Subtype.ext S.ch_SM.fwd.map_zero, fun x y => Subtype.ext (S.ch_SM.fwd.map_add x.val y.val)⟩
    (fun y => ⟨S.ch_SM.bwd.toFun y.val, by
      have h := S.nat_i (S.ch_SM.bwd.toFun y.val)
      rw [S.ch_SM.right_inv, y.property] at h
      have hh := congrArg S.ch_pt.bwd.toFun (h.symm.trans S.ch_pt.fwd.map_zero.symm)
      simpa only [S.ch_pt.left_inv] using hh⟩)
    (fun x => Subtype.ext (S.ch_SM.left_inv x.val))
    (fun y => Subtype.ext (S.ch_SM.right_inv y.val))

def odd (S : ChernSuspensionSystem) : AbIso S.K1_M S.H_odd_M :=
  trans (trans S.suspK (red S)) (sym S.suspH)

def cut (i : AbHom A B) (r : AbHom B A) (h : ∀ u, i.toFun (r.toFun u) = u) (x : A.Carrier) : (AbKernel i).Carrier :=
  ⟨A.add x (A.neg (r.toFun (i.toFun x))), by rw [i.map_add, mapneg, h, B.add_comm, B.add_left_neg]⟩

def split (i : AbHom A B) (r : AbHom B A) (h : ∀ u, i.toFun (r.toFun u) = u)
    (s : AbIso C (AbKernel i)) : AbIso A (AbProd C B) :=
  sym (fromInv
    ⟨fun p => A.add (s.fwd.toFun p.1).val (r.toFun p.2), by
       change A.add (s.fwd.toFun C.zero).val (r.toFun B.zero) = A.zero
       rw [s.fwd.map_zero, r.map_zero]; exact A.zero_add _,
     fun p q => by
       change A.add (s.fwd.toFun (C.add p.1 q.1)).val (r.toFun (B.add p.2 q.2)) = _
       rw [s.fwd.map_add, r.map_add]
       exact shuffle _ _ _ _⟩
    (fun x => (s.bwd.toFun (cut i r h x), i.toFun x))
    (fun p => by
      have hp : i.toFun (A.add (s.fwd.toFun p.1).val (r.toFun p.2)) = p.2 := by
        rw [i.map_add, (s.fwd.toFun p.1).property, h, B.zero_add]
      apply Prod.ext
      · change s.bwd.toFun (cut i r h (A.add (s.fwd.toFun p.1).val (r.toFun p.2))) = p.1
        apply Eq.trans _ (s.left_inv p.1)
        apply congrArg s.bwd.toFun
        apply Subtype.ext
        change A.add (A.add (s.fwd.toFun p.1).val (r.toFun p.2)) (A.neg (r.toFun (i.toFun (A.add (s.fwd.toFun p.1).val (r.toFun p.2))))) = _
        rw [hp, A.add_assoc, A.add_comm (r.toFun p.2), A.add_left_neg, A.add_zero]
      · exact hp)
    (fun x => by
      change A.add (s.fwd.toFun (s.bwd.toFun (cut i r h x))).val (r.toFun (i.toFun x)) = x
      rw [s.right_inv]
      change A.add (A.add x (A.neg (r.toFun (i.toFun x)))) (r.toFun (i.toFun x)) = x
      rw [A.add_assoc, A.add_left_neg, A.add_zero]))

def idIso (A : AbGroup) : AbIso A A := ⟨AbHom.id A, AbHom.id A, fun _ => rfl, fun _ => rfl⟩

end OMA.P_mo_258234

open OMA.P_mo_258234

theorem OMA.solution : type_of% @OMA.S_mo_258234.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨red S, odd S, fun _ => rfl, fun _ => rfl⟩
  · intro S
    refine ⟨split S.iK S.rK S.iK_rK S.suspK, split S.iH S.rH S.iH_rH S.suspH, odd S, fun _ => rfl, fun _ => rfl, ?_⟩
    intro x
    apply Prod.ext
    · change S.suspH.bwd.toFun (cut S.iH S.rH S.iH_rH (S.ch_SM.fwd.toFun x)) = S.suspH.bwd.toFun ((red S).fwd.toFun (S.suspK.fwd.toFun (S.suspK.bwd.toFun (cut S.iK S.rK S.iK_rK x))))
      rw [S.suspK.right_inv]
      congr 1
      apply Subtype.ext
      change S.H_ev_SM.add (S.ch_SM.fwd.toFun x) (S.H_ev_SM.neg (S.rH.toFun (S.iH.toFun (S.ch_SM.fwd.toFun x)))) = S.ch_SM.fwd.toFun (S.K0_SM.add x (S.K0_SM.neg (S.rK.toFun (S.iK.toFun x))))
      rw [S.ch_SM.fwd.map_add, mapneg, S.nat_r, S.nat_i]
    · exact S.nat_i x
  · intro S T φ c d hc hd x
    have h := φ.comm_suspH (c.fwd.toFun x)
    rw [hc, φ.comm_ch, ← φ.comm_suspK, ← hd] at h
    have hh := congrArg T.suspH.bwd.toFun (Subtype.ext h)
    simpa only [T.suspH.left_inv] using hh
  · refine ⟨⟨idIso intAb, rfl, by decide⟩, ?_⟩
    rintro ⟨e⟩
    let a : Int := e.fwd.toFun (1,0)
    let b : Int := e.fwd.toFun (0,1)
    have hom : ∀ x y : Int, e.fwd.toFun (x,y) = x*a + y*b := by
      intro x y
      have hx : ∀ n : Int, e.fwd.toFun (n,0) = n*a := by
        intro n
        induction n using Int.inductionOn' (b := 0) with
        | zero => rw [Int.zero_mul]; exact e.fwd.map_zero
        | succ n hn ih =>
          have h := e.fwd.map_add (n,0) (1,0)
          change e.fwd.toFun (n+1,0) = e.fwd.toFun (n,0) + a at h
          rw [h, ih, Int.add_mul, Int.one_mul]
        | pred n hn ih =>
          have h := e.fwd.map_add (n-1,0) (1,0)
          change e.fwd.toFun (n-1+1,0) = e.fwd.toFun (n-1,0) + a at h
          rw [Int.sub_add_cancel, ih] at h
          rw [Int.sub_mul, Int.one_mul, h, Int.add_sub_cancel]
      have hy : ∀ n : Int, e.fwd.toFun (0,n) = n*b := by
        intro n
        induction n using Int.inductionOn' (b := 0) with
        | zero => rw [Int.zero_mul]; exact e.fwd.map_zero
        | succ n hn ih =>
          have h := e.fwd.map_add (0,n) (0,1)
          change e.fwd.toFun (0,n+1) = e.fwd.toFun (0,n) + b at h
          rw [h, ih, Int.add_mul, Int.one_mul]
        | pred n hn ih =>
          have h := e.fwd.map_add (0,n-1) (0,1)
          change e.fwd.toFun (0,n-1+1) = e.fwd.toFun (0,n-1) + b at h
          rw [Int.sub_add_cancel, ih] at h
          rw [Int.sub_mul, Int.one_mul, h, Int.add_sub_cancel]
      have h := e.fwd.map_add (x,0) (0,y)
      change e.fwd.toFun (x+0,0+y) = e.fwd.toFun (x,0) + e.fwd.toFun (0,y) at h
      rw [Int.add_zero, Int.zero_add, hx, hy] at h
      exact h
    have hz : e.fwd.toFun (b,-a) = e.fwd.toFun (0,0) := by
      rw [hom, hom, Int.zero_mul, Int.zero_mul, Int.zero_add, Int.neg_mul, Int.mul_comm b a, Int.add_right_neg]
    have h : (b,-a) = ((0,0) : Int × Int) := (e.left_inv (b,-a)).symm.trans ((congrArg e.bwd.toFun hz).trans (e.left_inv (0,0)))
    have ha : a = 0 := by have := congrArg Prod.snd h; exact Int.neg_eq_zero.mp this
    have h' : e.fwd.toFun (1,0) = e.fwd.toFun (0,0) := ha.trans e.fwd.map_zero.symm
    have hh : ((1,0) : Int × Int) = (0,0) := (e.left_inv (1,0)).symm.trans ((congrArg e.bwd.toFun h').trans (e.left_inv (0,0)))
    exact (by decide : ((1,0) : Int × Int) ≠ (0,0)) hh
  · refine ⟨⟨idIso zeroAb⟩, ?_⟩
    rintro ⟨e⟩
    have h : e.fwd.toFun (0 : Int) = e.fwd.toFun (1 : Int) := Subsingleton.elim _ _
    have h' : (0 : Int) = 1 := (e.left_inv 0).symm.trans ((congrArg e.bwd.toFun h).trans (e.left_inv 1))
    exact (by decide : (0 : Int) ≠ 1) h'
