import OMAStatements.S_mo_245460
import Mathlib

open OMA.S_mo_245460
namespace OMA.P_mo_245460

instance (G : AbGroup) : AddCommGroup G.Carrier := by
  letI : Zero G.Carrier := ⟨G.zero⟩
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  exact {
    add := G.add
    zero := G.zero
    neg := G.neg
    add_assoc := G.add_assoc
    zero_add := G.zero_add
    add_zero := G.add_zero
    neg_add_cancel := G.add_left_neg
    add_comm := G.add_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

@[simp] lemma az (G : AbGroup) : G.zero = (0 : G.Carrier) := rfl
@[simp] lemma aa (G : AbGroup) (x y : G.Carrier) : G.add x y = x + y := rfl
@[simp] lemma an (G : AbGroup) (x : G.Carrier) : G.neg x = -x := rfl
@[simp] lemma asub (G : AbGroup) (x y : G.Carrier) : abSub G x y = x + -y := rfl

@[simp] lemma hz {G H : AbGroup} (f : AddHom G H) : f.toFun 0 = 0 := f.map_zero
@[simp] lemma ha {G H : AbGroup} (f : AddHom G H) (x y : G.Carrier) :
    f.toFun (x+y) = f.toFun x + f.toFun y := f.map_add x y
@[simp] lemma hn {G H : AbGroup} (f : AddHom G H) (x : G.Carrier) :
    f.toFun (-x) = -f.toFun x := f.map_neg x

variable (D : CyclicCochainData)
@[simp] lemma la (n : Nat) (x y : (D.C n).Carrier) :
    oneSubLam D n (x+y) = oneSubLam D n x + oneSubLam D n y := by
  simp [oneSubLam]; abel
@[simp] lemma ln (n : Nat) (x : (D.C n).Carrier) :
    oneSubLam D n (-x) = -oneSubLam D n x := by
  simp [oneSubLam]; abel
@[simp] lemma lz (n : Nat) : oneSubLam D n 0 = 0 := by simp [oneSubLam]
@[simp] lemma lb (n : Nat) (x : (D.C n).Carrier) :
    oneSubLam D (n+1) ((D.b n).toFun x) = (D.b' n).toFun (oneSubLam D n x) :=
  D.one_sub_lam_b n x
@[simp] lemma bn (n : Nat) (x : (D.C n).Carrier) :
    (D.b n).toFun ((D.norm n).toFun x) = (D.norm (n+1)).toFun ((D.b' n).toFun x) :=
  (D.norm_b' n x).symm
@[simp] lemma lN (n : Nat) (x : (D.C n).Carrier) :
    oneSubLam D n ((D.norm n).toFun x) = 0 := D.one_sub_lam_norm n x
@[simp] lemma Nl (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun (oneSubLam D n x) = 0 := D.norm_one_sub_lam n x
@[simp] lemma bb (n : Nat) (x : (D.C n).Carrier) :
    (D.b (n+1)).toFun ((D.b n).toFun x) = 0 := D.b_sq n x
@[simp] lemma bb' (n : Nat) (x : (D.C n).Carrier) :
    (D.b' (n+1)).toFun ((D.b' n).toFun x) = 0 := D.b'_sq n x
@[simp] lemma sbz (x : (D.C 0).Carrier) :
    (D.s 0).toFun ((D.b' 0).toFun x) = x := D.s_b'_zero x
@[simp] lemma sb (n : Nat) (x : (D.C (n+1)).Carrier) :
    (D.s (n+1)).toFun ((D.b' (n+1)).toFun x) =
      x + -((D.b' n).toFun ((D.s n).toFun x)) := by
  have h : (D.b' n).toFun ((D.s n).toFun x) + (D.s (n+1)).toFun ((D.b' (n+1)).toFun x) = x :=
    D.b'_s_add_s_b' n x
  calc
    _ = ((D.b' n).toFun ((D.s n).toFun x) + (D.s (n+1)).toFun ((D.b' (n+1)).toFun x)) +
      -((D.b' n).toFun ((D.s n).toFun x)) := by abel
    _ = _ := by rw [h]

lemma cols (p : Nat) : p = 0 ∨ (∃ r, p = 2*r+1) ∨ (∃ r, p = 2*r+2) := by
  by_cases h : p = 0
  · exact Or.inl h
  · by_cases he : p % 2 = 0
    · exact Or.inr (Or.inr ⟨p/2-1, by omega⟩)
    · exact Or.inr (Or.inl ⟨p/2, by omega⟩)

@[simp] lemma m0 (r : Nat) : (2*r)%2 = 0 := by omega
@[simp] lemma m1 (r : Nat) : (2*r+1)%2 = 1 := by omega
@[simp] lemma m2 (r : Nat) : (2*r+2)%2 = 0 := by omega
@[simp] lemma d0 (r : Nat) : (2*r)/2 = r := by omega
@[simp] lemma d1 (r : Nat) : (2*r+1)/2 = r := by omega
@[simp] lemma d2 (r : Nat) : (2*r+2)/2 = r+1 := by omega

@[simp] lemma m3 (r : Nat) : (2*r+2+1)%2 = 1 := by omega
@[simp] lemma m4 (r : Nat) : (2*r+2+2)%2 = 0 := by omega
@[simp] lemma d3 (r : Nat) : (2*r+2+1)/2 = r+1 := by omega
@[simp] lemma d4 (r : Nat) : (2*r+2+2)/2 = r+1+1 := by omega

@[simp] lemma dplus (r k : Nat) : (2*r+k)/2 = r+k/2 := by omega
@[simp] lemma mplus (r k : Nat) : (2*r+k)%2 = k%2 := by omega

@[simp] lemma mi0 (D : CyclicCochainData) (n q : Nat) (x : TotB D n)
    (h : 0+q=n) : mapI D n x 0 q h = x 0 q (by omega) := by rfl
@[simp] lemma mi1 (D : CyclicCochainData) (n q r : Nat) (x : TotB D n)
    (h : 2*r+1+q=n) : mapI D n x (2*r+1) q h = B0op D q (x r (q+1) (by omega)) := by
  unfold TotB at x
  simp [mapI]
@[simp] lemma mi2 (D : CyclicCochainData) (n q r : Nat) (x : TotB D n)
    (h : 2*r+2+q=n) : mapI D n x (2*r+2) q h = x (r+1) q (by omega) := by
  unfold TotB at x
  simp [mapI]
@[simp] lemma mie (D : CyclicCochainData) (n q r : Nat) (x : TotB D n)
    (h : 2*r+q=n) : mapI D n x (2*r) q h = x r q (by omega) := by
  unfold TotB at x
  simp [mapI]

def ihom (k : Int) : AddHom intAbGroup intAbGroup where
  toFun := fun x : Int => k*x
  map_zero := by change k * 0 = (0:Int); simp
  map_add := by intro a b; change Int at a b; exact mul_add k a b
  map_neg := by intro a; change Int at a; exact mul_neg k a

def ev (n : Nat) : Int := if n%2=0 then 1 else 0
def od (n : Nat) : Int := if n%2=0 then 0 else 1
def lm (n : Nat) : Int := if n%2=0 then 1 else -1

def witness : CyclicCochainData where
  C := fun _ => intAbGroup
  b := fun n => ihom (od n)
  b' := fun n => ihom (ev n)
  lam := fun n => ihom (lm n)
  norm := fun n => ihom (ev n)
  s := fun _ => ihom 1
  b_sq := by
    intro n x
    change Int at x
    change od (n+1) * (od n * x) = (0:Int)
    by_cases h : n%2=0 <;> have h' : (n+1)%2=0 ↔ ¬ n%2=0 := by omega
    all_goals simp [od,h,h']
  b'_sq := by
    intro n x
    change Int at x
    change ev (n+1) * (ev n * x) = (0:Int)
    by_cases h : n%2=0 <;> have h' : (n+1)%2=0 ↔ ¬ n%2=0 := by omega
    all_goals simp [ev,h,h']
  one_sub_lam_b := by
    intro n x
    change Int at x
    change od n*x + -(lm (n+1)*(od n*x)) = ev n*(x + -(lm n*x))
    by_cases h : n%2=0 <;> have h' : (n+1)%2=0 ↔ ¬ n%2=0 := by omega
    all_goals simp [od,ev,lm,h,h']
  norm_b' := by
    intro n x
    change Int at x
    change ev (n+1)*(ev n*x) = od n*(ev n*x)
    by_cases h : n%2=0 <;> have h' : (n+1)%2=0 ↔ ¬ n%2=0 := by omega
    all_goals simp [od,ev,h,h']
  one_sub_lam_norm := by
    intro n x
    change Int at x
    change ev n*x + -(lm n*(ev n*x)) = (0:Int)
    by_cases h : n%2=0 <;> simp [ev,lm,h]
  norm_one_sub_lam := by
    intro n x
    change Int at x
    change ev n*(x + -(lm n*x)) = (0:Int)
    by_cases h : n%2=0 <;> simp [ev,lm,h]
  s_b'_zero := by intro x; change Int at x; change (1:Int)*(1*x)=x; simp
  b'_s_add_s_b' := by
    intro n x
    change Int at x
    change ev n*(1*x) + 1*(ev (n+1)*x) = x
    by_cases h : n%2=0 <;> have h' : (n+1)%2=0 ↔ ¬ n%2=0 := by omega
    all_goals simp [ev,h,h']

end OMA.P_mo_245460

open OMA.P_mo_245460

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_245460.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y z
      unfold TotC at y z
      funext p q h
      rcases cols p with rfl | ⟨r,rfl⟩ | ⟨r,rfl⟩ <;>
        cases q <;> simp [deltaC, totCAdd] at * <;> (try omega) <;> abel
    · intro y
      unfold TotC at y
      funext p q h
      rcases cols p with rfl | ⟨r,rfl⟩ | ⟨r,rfl⟩ <;>
        (try cases r) <;> (rcases q with _ | _ | q) <;>
        simp [deltaC, totCZero, Nat.mul_succ, Nat.add_assoc] at * <;> (try omega) <;> abel
    · intro x z
      unfold TotB at x z
      funext r m h
      cases r <;> cases m <;> simp [deltaB, totBAdd, B0op, Bop] at * <;> (try omega) <;> abel
    · intro x
      unfold TotB at x
      funext r m h
      cases r with
      | zero => rcases m with _ | _ | m <;> simp [deltaB, totBZero] at * <;> (try omega)
      | succ r =>
        cases r <;> (rcases m with _ | _ | m) <;>
          simp [deltaB, totBZero, Bop, B0op] at * <;> (try omega) <;> abel
  · intro D n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x z
      unfold TotB at x z
      funext p q h
      rcases cols p with rfl | ⟨r,rfl⟩ | ⟨r,rfl⟩ <;>
        simp [mapI, totCAdd, totBAdd, B0op]
    · intro x
      unfold TotB at x
      funext p q h
      rcases cols p with rfl | ⟨r,rfl⟩ | ⟨r,rfl⟩ <;>
        cases q <;> (try omega) <;> simp only [mi0, mi1, mi2, mie]
      all_goals (try cases r)
      all_goals simp [deltaC, deltaB, mapI, Bop, B0op, Nat.mul_succ, Nat.add_assoc] at * <;> (try omega) <;> abel
    · intro y z
      unfold TotC at y z
      funext r m h
      cases r <;> simp [mapJ, totCAdd, totBAdd] <;> abel
    · intro y
      unfold TotC at y
      funext r m h
      cases r with
      | zero => cases m <;> (try omega) <;> simp [deltaB, deltaC, mapJ]
      | succ r => cases r <;> cases m <;>
        simp [deltaB, deltaC, mapJ, Bop, B0op, Nat.mul_succ, Nat.add_assoc] at * <;> (try omega) <;> abel
  · intro D
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y
      unfold TotC at y
      funext p q h
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst p; subst q
      simp [mapI, mapJ, totCAdd, homotopyH]
    · intro n y
      unfold TotC at y
      funext p q h
      rcases cols p with rfl | ⟨r,rfl⟩ | ⟨r,rfl⟩ <;>
        cases q <;> (try omega) <;> simp only [mi0,mi1,mi2,mie]
      all_goals (try cases r)
      all_goals simp [mapI, mapJ, deltaC, totCAdd, homotopyH, B0op, Nat.mul_succ, Nat.add_assoc] at * <;> (try omega) <;> abel
    · intro x
      unfold TotB at x
      funext r m h
      have hr : r = 0 := by omega
      subst r
      simp [mapI, mapJ, totBAdd, homotopyG]
    · intro n x
      unfold TotB at x
      funext r m h
      cases r with
      | zero => cases m <;> (try omega) <;> simp [deltaB, mapJ, mapI, homotopyG, totBAdd]
      | succ r => cases r <;> cases m <;>
        simp [mapI, mapJ, deltaB, homotopyG, totBAdd, Bop, B0op, Nat.mul_succ, Nat.add_assoc] at * <;> (try omega) <;> abel
  · refine ⟨witness, fun _ => rfl, ⟨(1:Int), by simp [Bop, B0op, oneSubLam, abSub, witness, ihom, ev, lm, intAbGroup] <;> decide⟩,
      ⟨(1:Int), by simp [witness, ihom, intAbGroup]⟩, ?_, ?_, ?_⟩
    · refine ⟨fun _ _ _ => (1:Int), ?_, ?_⟩
      · intro he
        have h := congrArg (fun f : TotB witness 0 => f 0 0 rfl) he
        change (1:Int) = 0 at h
        omega
      · funext r m h
        have hr : r = 0 := by omega
        have hm : m = 1 := by omega
        subst r; subst m
        simp [deltaB, totBZero, witness, ihom, od, intAbGroup]
    · refine ⟨fun _ _ _ => (1:Int), ?_⟩
      intro he
      have h := congrArg (fun f : TotC witness 2 => f 1 1 rfl) he
      simp [deltaC, deltaB, mapINaive, witness, ihom, od, ev, lm, oneSubLam, abSub, intAbGroup] at h
    · refine ⟨fun _ _ _ => (1:Int), ?_⟩
      intro he
      have h := congrArg (fun f : TotC witness 1 => f 0 1 rfl) he
      simp [mapI, mapJ, totCAdd, homotopyHAll, deltaC, witness, ihom, od, intAbGroup] at h
