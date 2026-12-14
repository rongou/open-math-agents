import OMAStatements.S_mo_304248
import Mathlib

-- Problem: mo-304248
-- Upstream: https://mathoverflow.net/questions/304248
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304248
open OMA.S_mo_304248

abbrev groupOf (G : RawAbGrp) (h : IsAbGrp G) : AddCommGroup G.car := by
  letI : Add G.car := ⟨G.add⟩
  letI : Zero G.car := ⟨G.zero⟩
  letI : Neg G.car := ⟨G.neg⟩
  letI : AddGroup G.car := AddGroup.ofLeftAxioms h.add_assoc h.zero_add
    (fun x => (h.add_comm _ _).trans (h.add_neg x))
  exact AddCommGroup.mk h.add_comm

theorem add_zero' {G : RawAbGrp} (h : IsAbGrp G) (x : G.car) :
    G.add x G.zero = x := (h.add_comm _ _).trans (h.zero_add _)

theorem neg_zero' {G : RawAbGrp} (h : IsAbGrp G) : G.neg G.zero = G.zero := by
  have hh := h.add_neg G.zero
  rwa [h.zero_add] at hh

theorem hom_zero' {G H : RawAbGrp} (hH : IsAbGrp H) (f : AbHom G H)
    (hf : IsAbHom f) (hG : IsAbGrp G) : f.fn G.zero = H.zero := by
  have hh := hf G.zero G.zero
  rw [hG.zero_add] at hh
  let _ := groupOf H hH
  change f.fn G.zero = f.fn G.zero + f.fn G.zero at hh
  change f.fn G.zero = 0
  exact add_left_cancel (a := f.fn G.zero) (by simpa only [add_zero] using hh.symm)

theorem hom_neg' {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    (f : AbHom G H) (hf : IsAbHom f) (x : G.car) :
    f.fn (G.neg x) = H.neg (f.fn x) := by
  have hh := hf x (G.neg x)
  rw [hG.add_neg, hom_zero' hH f hf hG] at hh
  let _ := groupOf H hH
  change 0 = f.fn x + f.fn (G.neg x) at hh
  change f.fn (G.neg x) = -f.fn x
  exact eq_neg_of_add_eq_zero_right hh.symm

theorem totAb' (K : DoubleCpx) (n : Nat) : IsAbGrp (totGrp K n) := by
  constructor
  · intro x y z
    funext p q h
    exact (K.isAb p q).add_assoc _ _ _
  · intro x
    funext p q h
    exact (K.isAb p q).zero_add _
  · intro x
    funext p q h
    exact (K.isAb p q).add_neg _
  · intro x y
    funext p q h
    exact (K.isAb p q).add_comm _ _

theorem signed_add' (G : RawAbGrp) (h : IsAbGrp G) (p : Nat) (x y : G.car) :
    signedApply G p (G.add x y) = G.add (signedApply G p x) (signedApply G p y) := by
  unfold signedApply
  split
  · rfl
  · let _ := groupOf G h
    change -(x+y) = -x + -y
    exact neg_add _ _

theorem signed_zero' (G : RawAbGrp) (h : IsAbGrp G) (p : Nat) :
    signedApply G p G.zero = G.zero := by
  unfold signedApply
  split
  · rfl
  · exact neg_zero' h

theorem signed_hom' {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    (f : AbHom G H) (hf : IsAbHom f) (p : Nat) (x : G.car) :
    f.fn (signedApply G p x) = signedApply H p (f.fn x) := by
  unfold signedApply
  split
  · rfl
  · exact hom_neg' hG hH f hf x

theorem signed_opp' (G : RawAbGrp) (h : IsAbGrp G) (p : Nat) (x : G.car) :
    G.add (signedApply G p x) (signedApply G (p+1) x) = G.zero := by
  unfold signedApply
  split <;> split
  · omega
  · exact h.add_neg x
  · rw [h.add_comm]
    exact h.add_neg x
  · omega

theorem interchange' (G : RawAbGrp) (h : IsAbGrp G) (a b c d : G.car) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  let _ := groupOf G h
  change a+b+(c+d) = a+c+(b+d)
  abel

theorem dh_add' (K : DoubleCpx) (p q : Nat) (x y : (K.obj p q).car) :
    (K.dh p q).fn ((K.obj p q).add x y) =
      (K.obj (p+1) q).add ((K.dh p q).fn x) ((K.dh p q).fn y) :=
  K.dh_hom p q x y

theorem dv_add' (K : DoubleCpx) (p q : Nat) (x y : (K.obj p q).car) :
    (K.dv p q).fn ((K.obj p q).add x y) =
      (K.obj p (q+1)).add ((K.dv p q).fn x) ((K.dv p q).fn y) :=
  K.dv_hom p q x y

theorem totHom' (K : DoubleCpx) (n : Nat) : IsAbHom (totDiff K n) := by
  intro x y
  funext p q h
  cases p <;> cases q <;>
    simp only [totDiff, totDiffFn, totGrp, (K.isAb _ _).zero_add,
      add_zero' (K.isAb _ _), dh_add', dv_add', signed_add' _ (K.isAb _ _),
      interchange' _ (K.isAb _ _)]

theorem totSq' (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) :
    (totDiff K (n+1)).fn ((totDiff K n).fn x) = (totGrp K (n+2)).zero := by
  funext p q h
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;>
    simp only [totDiff, totDiffFn, totGrp, (K.isAb _ _).zero_add,
      add_zero' (K.isAb _ _), dh_add', dv_add',
      signed_hom' (K.isAb _ _) (K.isAb _ _) _ (K.dh_hom _ _),
      signed_hom' (K.isAb _ _) (K.isAb _ _) _ (K.dv_hom _ _),
      hom_zero' (K.isAb _ _) _ (K.dh_hom _ _) (K.isAb _ _),
      hom_zero' (K.isAb _ _) _ (K.dv_hom _ _) (K.isAb _ _),
      K.dh_sq, K.dv_sq, K.comm, signed_zero' _ (K.isAb _ _),
      signed_opp' _ (K.isAb _ _)]

theorem preserves' (K L : DoubleCpx) (Φ : DoubleCpxMap K L)
    (hAbK : ∀ n, IsAbGrp (totGrp K n))
    (hHomK : ∀ n, IsAbHom (totDiff K n))
    (hSqK : ∀ n x, (totDiff K (n+1)).fn ((totDiff K n).fn x) = (totGrp K (n+2)).zero)
    (hAbL : ∀ n, IsAbGrp (totGrp L n))
    (hHomL : ∀ n, IsAbHom (totDiff L n))
    (hSqL : ∀ n x, (totDiff L (n+1)).fn ((totDiff L n).fn x) = (totGrp L (n+2)).zero)
    (n : Nat) (β : Cohom (mkTotCpx K hAbK hHomK hSqK) n →
      Cohom (mkTotCpx L hAbL hHomL hSqL) n)
    (hb : InducesOnCohom Φ hAbK hHomK hSqK hAbL hHomL hSqL n β)
    (p : Nat) (c : Cohom (mkTotCpx K hAbK hHomK hSqK) n)
    (hc : InLerayFilt K hAbK hHomK hSqK p n c) :
      InLerayFilt L hAbL hHomL hSqL p n (β c) := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨hz, he⟩ := hb x
  refine ⟨⟨_, hz⟩, ?_, he.symm⟩
  intro i j hij hi
  change (Φ.f i j).fn (x.val i j hij) = _
  rw [hx i j hij hi]
  exact hom_zero' (L.isAb i j) _ (Φ.f_hom i j) (K.isAb i j)

theorem part1' : part1_leray_filtration_and_functoriality := by
  refine ⟨?_, ?_, preserves'⟩
  · intro X1 Y1 X2 Y2 f1 f2 gX gY h
    refine ⟨fun U => ⟨fun s x => s ⟨gX.fn x.val, ?_⟩⟩, ?_, ?_⟩
    · rw [h]
      exact x.property
    · intro U x y
      rfl
    · intros
      rfl
  · intro K
    refine ⟨totAb' K, totHom' K, totSq' K, ?_, ?_⟩
    · intro n c
      induction c using Quot.inductionOn with
      | _ x => exact ⟨x, fun i _ _ hi => (Nat.not_lt_zero i hi).elim, rfl⟩
    · intro p n c hc
      obtain ⟨x,hx,he⟩ := hc
      exact ⟨x, fun i j hij hi => hx i j hij (by omega), he⟩

theorem fnAb' (X : Type) : IsAbGrp (fnAbGrp X) := by
  constructor
  · intro x y z
    funext u
    exact add_assoc (x u) (y u) (z u)
  · intro x
    funext u
    exact zero_add (x u)
  · intro x
    funext u
    exact add_neg_cancel (x u)
  · intro x y
    funext u
    exact add_comm (x u) (y u)

def zeroK (S : Nat → Nat → Prop) : DoubleCpx where
  obj p q := fnAbGrp {u : Unit // S p q}
  isAb _ _ := fnAb' _
  dh _ _ := ⟨fun _ _ => 0⟩
  dv _ _ := ⟨fun _ _ => 0⟩
  dh_hom _ _ := by intro x y; rfl
  dv_hom _ _ := by intro x y; rfl
  dh_sq _ _ _ := rfl
  dv_sq _ _ _ := rfl
  comm _ _ _ := rfl

theorem zeroK_tot_d (S : Nat → Nat → Prop) (n : Nat)
    (x : (totGrp (zeroK S) n).car) :
    (totDiff (zeroK S) n).fn x = (totGrp (zeroK S) (n+1)).zero := by
  funext p q h
  cases p <;> cases q <;>
    simp only [totDiff, totDiffFn]
  all_goals
    first | rfl | unfold signedApply; split <;> rfl

abbrev T (S : Nat → Nat → Prop) := mkTotCpx (zeroK S)
    (totAb' _) (totHom' _) (totSq' _)

theorem T_d (S : Nat → Nat → Prop) (n : Nat) (x : ((T S).obj n).car) :
    ((T S).d n).fn x = ((T S).obj (n+1)).zero := zeroK_tot_d S n x

def cohomEquiv (A : CochainCpx)
    (hd : ∀ n x, (A.d n).fn x = (A.obj (n+1)).zero) (n : Nat) :
    Cohom A n ≃ (A.obj n).car where
  toFun := Quot.lift Subtype.val (by
    intro x y h
    cases h with
    | coboundary x y b h =>
      rw [hd] at h
      rename_i k
      let _ := groupOf (A.obj (k+1)) (A.isAb (k+1))
      change x.val + -y.val = 0 at h
      exact sub_eq_zero.mp h)
  invFun x := cohomClass A n ⟨x, hd n x⟩
  left_inv := by
    intro c
    induction c using Quot.inductionOn with
    | _ x => rfl
  right_inv _ := rfl

def te (S : Nat → Nat → Prop) (n : Nat) :=
    cohomEquiv (T S) (T_d S) n

theorem te_class (S : Nat → Nat → Prop) (n : Nat) (x : Cocycle (T S) n) :
    te S n (cohomClass (T S) n x) = x.val := rfl

theorem filt_iff (S : Nat → Nat → Prop) (p n : Nat) (c : Cohom (T S) n) :
    InLerayFilt (zeroK S) (totAb' _) (totHom' _) (totSq' _) p n c ↔
      IsFilteredElem (zeroK S) p n (te S n c) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro h
    refine ⟨⟨te S n c, T_d S n _⟩, h, ?_⟩
    exact (te S n).symm_apply_apply c

abbrev R (S : Nat → Nat → Prop) := row0Cpx (zeroK S)

def zc (S : Nat → Nat → Prop) (n : Nat) : Cohom (T S) n :=
  (te S n).symm ((totGrp (zeroK S) n).zero)

theorem zc_eval (S : Nat → Nat → Prop) (n : Nat) :
    te S n (zc S n) = (totGrp (zeroK S) n).zero := (te S n).apply_symm_apply _

theorem edge_spec (S : Nat → Nat → Prop) (hS : ∀ p, ¬ S p 0)
    (n : Nat) (z : Cocycle (R S) n) :
    ∃ hz : IsCocycle (T S) n
      (fun p q h => match q, h with
        | 0, h => Eq.rec (motive := fun r _ => ((zeroK S).obj r 0).car) z.1
            (Eq.trans (Nat.add_zero p).symm h).symm
        | _+1, _ => ((zeroK S).obj p _).zero),
      zc S n = cohomClass (T S) n ⟨_, hz⟩ := by
  refine ⟨T_d S n _, ?_⟩
  apply (te S n).injective
  rw [zc_eval]
  change (totGrp (zeroK S) n).zero = _
  funext p q h u
  cases q with
  | zero => exact (hS p u.property).elim
  | succ q => rfl

abbrev rowUnique (S : Nat → Nat → Prop) (hS : ∀ p, ¬ S p 0) (n : Nat) :
    Unique (Cohom (R S) n) := by
  let e := cohomEquiv (R S) (fun _ _ => rfl) n
  refine ⟨⟨e.symm (fun _ => 0)⟩, ?_⟩
  intro x
  apply e.injective
  funext u
  exact (hS n u.property).elim

def SA (p q : Nat) : Prop := (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2)
def S1 (p q : Nat) : Prop := p = 1 ∧ q = 1
def S2 (p q : Nat) : Prop := p = 0 ∧ q = 2

theorem SA_row (p : Nat) : ¬ SA p 0 := by simp [SA]
theorem S1_row (p : Nat) : ¬ S1 p 0 := by simp [S1]
theorem S2_row (p : Nat) : ¬ S2 p 0 := by simp [S2]

def oc (S : Nat → Nat → Prop) (k : Nat) : Cohom (T S) 2 :=
  (te S 2).symm (fun p _ _ _ => if p = k then 1 else 0)

theorem oc_eval (S : Nat → Nat → Prop) (k : Nat) :
    te S 2 (oc S k) = (fun p _ _ _ => if p = k then 1 else 0) :=
  (te S 2).apply_symm_apply _

theorem oc_filt (S : Nat → Nat → Prop) :
    InLerayFilt (zeroK S) (totAb' _) (totHom' _) (totSq' _) 1 2 (oc S 1) := by
  rw [filt_iff, oc_eval]
  intro i j h hi
  have : i = 0 := by omega
  subst i
  rfl

theorem oc_not_filt (S : Nat → Nat → Prop) (hS : S 0 2) :
    ¬ InLerayFilt (zeroK S) (totAb' _) (totHom' _) (totSq' _) 1 2 (oc S 0) := by
  rw [filt_iff, oc_eval]
  intro h
  have he := congrFun (h 0 2 rfl (by decide)) ⟨(), hS⟩
  change (1 : Int) = 0 at he
  omega

theorem oc_ne_zc (S : Nat → Nat → Prop) (p q : Nat) (h : p+q = 2) (hs : S p q) :
    oc S p ≠ zc S 2 := by
  intro he
  have he' := congrArg (te S 2) he
  rw [oc_eval, zc_eval] at he'
  have hh := congrFun (congrFun (congrFun (congrFun he' p) q) h) ⟨(), hs⟩
  change (if p = p then (1 : Int) else 0) = 0 at hh
  simp at hh

noncomputable def betaA (n : Nat) : Cohom (T SA) n ≃ Cohom (T SA) n := by
  classical
  by_cases h : n = 2
  · subst n
    exact Equiv.swap (oc SA 1) (oc SA 0)
  · exact Equiv.refl _

open scoped Classical in
theorem betaA_two : betaA 2 = Equiv.swap (oc SA 1) (oc SA 0) := by
  classical
  simp [betaA]

theorem betaA_zero (n : Nat) : betaA n (zc SA n) = zc SA n := by
  classical
  by_cases hn : n = 2
  · subst n
    rw [betaA_two]
    exact Equiv.swap_apply_of_ne_of_ne
      (Ne.symm (oc_ne_zc SA 1 1 rfl (Or.inl ⟨rfl,rfl⟩)))
      (Ne.symm (oc_ne_zc SA 0 2 rfl (Or.inr ⟨rfl,rfl⟩)))
  · simp [betaA, hn]

theorem betaA_break : ¬ InLerayFilt (zeroK SA) (totAb' _) (totHom' _) (totSq' _) 1 2
    (betaA 2 (oc SA 1)) := by
  classical
  rw [betaA_two, Equiv.swap_apply_left]
  exact oc_not_filt SA (Or.inr ⟨rfl,rfl⟩)

def totalB (n : Nat) : ((T S1).obj n).car ≃ ((T S2).obj n).car where
  toFun x i j h u := x 1 1 (by have hu := u.property; change i = 0 ∧ j = 2 at hu; omega)
    ⟨(), ⟨rfl,rfl⟩⟩
  invFun y i j h u := y 0 2 (by have hu := u.property; change i = 1 ∧ j = 1 at hu; omega)
    ⟨(), ⟨rfl,rfl⟩⟩
  left_inv := by
    intro x
    funext i j h u
    obtain ⟨hi,hj⟩ := u.property
    subst i
    subst j
    have hu : u = ⟨(), ⟨rfl,rfl⟩⟩ := Subsingleton.elim _ _
    subst u
    rfl
  right_inv := by
    intro x
    funext i j h u
    obtain ⟨hi,hj⟩ := u.property
    subst i
    subst j
    have hu : u = ⟨(), ⟨rfl,rfl⟩⟩ := Subsingleton.elim _ _
    subst u
    rfl

def betaB (n : Nat) : Cohom (T S1) n ≃ Cohom (T S2) n :=
  (te S1 n).trans ((totalB n).trans (te S2 n).symm)

theorem betaB_zero (n : Nat) : betaB n (zc S1 n) = zc S2 n := by
  unfold betaB zc
  simp only [Equiv.trans_apply]
  rfl

theorem betaB_oc : betaB 2 (oc S1 1) = oc S2 0 := by
  unfold betaB oc
  simp only [Equiv.trans_apply]
  congr 1
  funext i j h u
  obtain ⟨hi,hj⟩ := u.property
  subst i
  rfl

theorem S2_filt_zero (c : Cohom (T S2) 2)
    (hc : InLerayFilt (zeroK S2) (totAb' _) (totHom' _) (totSq' _) 1 2 c) :
    c = zc S2 2 := by
  rw [filt_iff] at hc
  apply (te S2 2).injective
  rw [zc_eval]
  funext i j h u
  obtain ⟨hi,hj⟩ := u.property
  subst i
  subst j
  exact congrFun (hc 0 2 h (by decide)) u

def alphaB (n : Nat) : Cohom (R S1) n ≃ Cohom (R S2) n := by
  letI := rowUnique S1 S1_row n
  letI := rowUnique S2 S2_row n
  exact Equiv.ofUnique _ _

theorem part2' : part2_global_cohomology_does_not_preserve_leray_filtration := by
  constructor
  · refine ⟨zeroK SA, totAb' _, totHom' _, totSq' _, fun n _ => zc SA n,
      fun _ => Equiv.refl _, betaA, edge_spec SA SA_row, ?_,
      ⟨oc SA 1, oc_filt SA, betaA_break⟩, ?_⟩
    · intro n y
      exact betaA_zero n
    · intro Φ hΦ
      exact betaA_break (preserves' _ _ Φ _ _ _ _ _ _ 2 _ hΦ 1 _ (oc_filt SA))
  · refine ⟨zeroK S1, zeroK S2, totAb' _, totHom' _, totSq' _,
      totAb' _, totHom' _, totSq' _, fun n _ => zc S1 n, fun n _ => zc S2 n,
      alphaB, betaB, T_d S2 2 _, edge_spec S1 S1_row, edge_spec S2 S2_row,
      ?_, ?_, ?_, ?_⟩
    · intro n y
      exact betaB_zero n
    · exact S2_filt_zero
    · refine ⟨oc S1 1, oc_filt S1, ?_⟩
      rw [betaB_oc]
      exact oc_ne_zc S2 0 2 rfl ⟨rfl,rfl⟩
    · intro Φ hΦ
      have h := S2_filt_zero _ (preserves' _ _ Φ _ _ _ _ _ _ 2 _ hΦ 1 _ (oc_filt S1))
      rw [betaB_oc] at h
      exact oc_ne_zc S2 0 2 rfl ⟨rfl,rfl⟩ h

def fone : ContMap (discreteTop (Fin 3)) (discreteTop Bool) :=
  ⟨fun (i : Fin 3) => decide (i = 2), fun _ _ => trivial⟩
def ftwo : ContMap (discreteTop (Fin 3)) (discreteTop Bool) :=
  ⟨fun (i : Fin 3) => decide (i ≠ 0), fun _ _ => trivial⟩
def Ufalse : OpenSet (discreteTop Bool) :=
  ⟨fun b => b = false, trivial⟩

def aid : AbIso (globalH0 (discreteTop Bool)) (globalH0 (discreteTop Bool)) where
  toHom := ⟨id⟩
  invHom := ⟨id⟩
  to_isHom := by intro x y; rfl
  inv_isHom := by intro x y; rfl
  left_inv _ := rfl
  right_inv _ := rfl

def bforward (s : Fin 3 → Int) (i : Fin 3) : Int :=
  if i = 1 then s 1 - s 0 + s 2 else s i
def bback (s : Fin 3 → Int) (i : Fin 3) : Int :=
  if i = 1 then s 1 + s 0 - s 2 else s i

def biso : AbIso (globalH0 (discreteTop (Fin 3))) (globalH0 (discreteTop (Fin 3))) where
  toHom := ⟨bforward⟩
  invHom := ⟨bback⟩
  to_isHom := by
    intro x y
    funext i
    change bforward (fun j => x j + y j) i = bforward x i + bforward y i
    unfold bforward
    split <;> ring
  inv_isHom := by
    intro x y
    funext i
    change bback (fun j => x j + y j) i = bback x i + bback y i
    unfold bback
    split <;> ring
  left_inv := by
    intro x
    funext i
    change bback (bforward x) i = x i
    change Fin 3 at i
    fin_cases i <;> simp [bback, bforward]
    ring
  right_inv := by
    intro x
    funext i
    change bforward (bback x) i = x i
    change Fin 3 at i
    fin_cases i <;> simp [bback, bforward]
    ring

theorem square3 (s : (globalH0 (discreteTop Bool)).car) :
    biso.toHom.fn ((globalPullbackH0 fone).fn s) =
      (globalPullbackH0 ftwo).fn (aid.toHom.fn s) := by
  funext i
  change Fin 3 at i
  change Bool → Int at s
  change bforward (fun j => s (decide (j = 2))) i = s (decide (i ≠ 0))
  fin_cases i <;> simp [bforward]

theorem noIso3 : IsEmpty (AbIso (lerayPresheaf0 fone Ufalse) (lerayPresheaf0 ftwo Ufalse)) := by
  constructor
  intro e
  let A := {i : Fin 3 // decide (i = 2) = false}
  let B := {i : Fin 3 // decide (i ≠ 0) = false}
  let _ : Fintype A := inferInstanceAs (Fintype {i : Fin 3 // decide (i = 2) = false})
  let _ : Fintype B := inferInstanceAs (Fintype {i : Fin 3 // decide (i ≠ 0) = false})
  let E : (A → Int) ≃+ (B → Int) :=
    { toFun := e.toHom.fn
      invFun := e.invHom.fn
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.to_isHom }
  have h := E.toIntLinearEquiv.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi] at h
  have hA : Fintype.card A = 2 := by decide
  have hB : Fintype.card B = 1 := by decide
  omega

theorem part3' : part3_topological_leray_presheaf_counterexample :=
  ⟨fone, ftwo, aid, biso, Ufalse, fun _ => rfl, square3, noIso3⟩

end OMA.Aux_mo_304248

theorem OMA.solution : type_of% @OMA.S_mo_304248.main := by
  exact ⟨OMA.Aux_mo_304248.part1', OMA.Aux_mo_304248.part2', OMA.Aux_mo_304248.part3'⟩
