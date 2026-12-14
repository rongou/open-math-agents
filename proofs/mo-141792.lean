import OMAStatements.S_mo_141792
import Mathlib

-- Problem: mo-141792
-- Upstream: https://mathoverflow.net/questions/141792
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_141792

open OMA.S_mo_141792

theorem hom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

abbrev ag (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)

theorem sub_zero_iff (A : AbGroup) (x y : A.Carrier) :
    abSub A x y = A.zero ↔ x = y := by
  let := ag A
  exact sub_eq_zero

theorem sub_eq_of_eq (A : AbGroup) (x y z : A.Carrier) :
    abSub A x y = z ↔ x = A.add z y := by
  let := ag A
  exact sub_eq_iff_eq_add

theorem map_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (abSub A x y) = abSub B (f.toFun x) (f.toFun y) := by
  unfold abSub
  rw [f.map_add, f.map_neg]

theorem trans_self (S : DirectSystem) (m : Nat) :
    sysTrans S m m (Nat.le_refl m) = idCochainMap (S.obj m) := by
  cases m <;> simp [sysTrans]

theorem trans_succ (S : DirectSystem) (m N : Nat) (h : m ≤ N) :
    sysTrans S m (N+1) (by omega) =
      compCochainMap (S.step N) (sysTrans S m N h) := by
  have hn : m ≠ N+1 := by omega
  simp [sysTrans, hn]

theorem trans_comp (S : DirectSystem) (m n N : Nat) (hm : m ≤ n) (hn : n ≤ N)
    (k : Int) (x : ((S.obj m).obj k).Carrier) :
    ((sysTrans S m N (hm.trans hn)).f k).toFun x =
    ((sysTrans S n N hn).f k).toFun (((sysTrans S m n hm).f k).toFun x) := by
  induction N, hn using Nat.le_induction with
  | base => rw [trans_self]; rfl
  | succ N hn ih =>
    rw [trans_succ S m N (hm.trans hn), trans_succ S n N hn]
    exact congrArg ((S.step N).f k).toFun ih

theorem cocone_trans {S : DirectSystem} {L : CochainComplex} (c : DirectCocone S L)
    (m N : Nat) (h : m ≤ N) (k : Int) (x : ((S.obj m).obj k).Carrier) :
    ((c.inj N).f k).toFun (((sysTrans S m N h).f k).toFun x) =
    ((c.inj m).f k).toFun x := by
  induction N, h using Nat.le_induction with
  | base => rw [trans_self]; rfl
  | succ N h ih =>
    rw [trans_succ S m N h]
    exact (c.comm N k _).trans ih

theorem sysmap_trans {S T : DirectSystem} (f : DirectSystemMap S T)
    (m N : Nat) (h : m ≤ N) (k : Int) (x : ((S.obj m).obj k).Carrier) :
    ((f.level N).f k).toFun (((sysTrans S m N h).f k).toFun x) =
    ((sysTrans T m N h).f k).toFun (((f.level m).f k).toFun x) := by
  induction N, h using Nat.le_induction with
  | base => rw [trans_self, trans_self]; rfl
  | succ N h ih =>
    rw [trans_succ S m N h, trans_succ T m N h]
    exact (f.comm N k _).symm.trans (congrArg ((T.step N).f k).toFun ih)

theorem kill_later {S : DirectSystem} (m n N : Nat) (hm : m ≤ n) (hn : n ≤ N)
    (k : Int) (x : ((S.obj m).obj k).Carrier)
    (hx : ((sysTrans S m n hm).f k).toFun x = ((S.obj n).obj k).zero) :
    ((sysTrans S m N (hm.trans hn)).f k).toFun x = ((S.obj N).obj k).zero := by
  rw [trans_comp S m n N hm hn, hx, ((sysTrans S n N hn).f k).map_zero]

theorem equal_later {S : DirectSystem} {L : CochainComplex} (c : DirectCocone S L)
    (hc : IsDirectColimit c) (m : Nat) (k : Int)
    (x y : ((S.obj m).obj k).Carrier)
    (hxy : ((c.inj m).f k).toFun x = ((c.inj m).f k).toFun y) :
    ∃ N, ∃ h : m ≤ N,
      ((sysTrans S m N h).f k).toFun x = ((sysTrans S m N h).f k).toFun y := by
  obtain ⟨N,h,hz⟩ := (hc k).2 m (abSub _ x y) (by rw [map_sub, hxy, sub_zero_iff])
  exact ⟨N,h, (sub_zero_iff _ _ _).mp (by rwa [map_sub] at hz)⟩

end OMA.Aux_mo_141792

namespace OMA.Aux_mo_141792
open OMA.S_mo_141792

def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add _).symm
  map_zero := rfl
  map_neg := fun _ => by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

theorem free_ext (r : Nat) (B : AbGroup) (f g : AbHom (finFreeAb r) B)
    (h : ∀ j : Fin r, f.toFun (Pi.single j 1) = g.toFun (Pi.single j 1)) : f = g := by
  let := ag B
  let F : (Fin r → Int) →+ B.Carrier :=
    { toFun := f.toFun, map_zero' := f.map_zero, map_add' := f.map_add }
  let G : (Fin r → Int) →+ B.Carrier :=
    { toFun := g.toFun, map_zero' := g.map_zero, map_add' := g.map_add }
  apply hom_ext
  intro x
  change F x = G x
  change Fin r → Int at x
  have he : x = ∑ j : Fin r, x j • Pi.single j (1 : Int) := by
    funext j
    change x j = (∑ l : Fin r, x l • (Pi.single l (1 : Int) : Fin r → Int)) j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  rw [map_sum, map_sum]
  simp only [map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun a : B.Carrier => x j • a) (h j)

def free_lift (r : Nat) (B : AbGroup) (b : Fin r → B.Carrier) :
    AbHom (finFreeAb r) B := by
  letI := ag B
  exact {
    toFun := fun x => ∑ j, x j • b j
    map_add := fun x y => by
      change (∑ j, (x j + y j) • b j) = (∑ j, x j • b j) + (∑ j, y j • b j)
      simp [add_zsmul, Finset.sum_add_distrib]
    map_zero := by change (∑ j : Fin r, (0 : Int) • b j) = 0; simp
    map_neg := fun x => by
      change (∑ j, (-x j) • b j) = -(∑ j, x j • b j)
      simp [Finset.sum_neg_distrib] }

theorem free_lift_basis (r : Nat) (B : AbGroup) (b : Fin r → B.Carrier) (j : Fin r) :
    (free_lift r B b).toFun (Pi.single j 1) = b j := by
  let := ag B
  change (∑ l : Fin r, ((Pi.single j (1 : Int) : Fin r → Int) l) • b l) = b j
  simp [Pi.single_apply, ite_smul]

end OMA.Aux_mo_141792

namespace OMA.Aux_mo_141792
open OMA.S_mo_141792

def abComp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_zero := by rw [f.map_zero, g.map_zero]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]

theorem free_stage_lift {A : AbGroup} (hA : ∃ r, A = finFreeAb r)
    {S : DirectSystem} {L : CochainComplex} (c : DirectCocone S L)
    (hc : IsDirectColimit c) (k : Int) (y : AbHom A (L.obj k)) :
    ∃ n, ∃ x : AbHom A ((S.obj n).obj k), abComp ((c.inj n).f k) x = y := by
  classical
  obtain ⟨r,rfl⟩ := hA
  choose n x hx using fun j : Fin r => (hc k).1 (y.toFun (Pi.single j 1))
  let N := Finset.univ.sup n
  have hN (j : Fin r) : n j ≤ N := Finset.le_sup (Finset.mem_univ j)
  let b (j : Fin r) := ((sysTrans S (n j) N (hN j)).f k).toFun (x j)
  refine ⟨N, free_lift r _ b, free_ext r _ _ _ fun j => ?_⟩
  change ((c.inj N).f k).toFun ((free_lift r _ b).toFun (Pi.single j 1)) = _
  rw [free_lift_basis, cocone_trans, hx]

theorem free_stage_kill {A : AbGroup} (hA : ∃ r, A = finFreeAb r)
    {S : DirectSystem} {L : CochainComplex} (c : DirectCocone S L)
    (hc : IsDirectColimit c) (k : Int) (n : Nat) (x : AbHom A ((S.obj n).obj k))
    (hx : abComp ((c.inj n).f k) x = zeroHom _ _) :
    ∃ N, ∃ h : n ≤ N, abComp ((sysTrans S n N h).f k) x = zeroHom _ _ := by
  classical
  obtain ⟨r,rfl⟩ := hA
  have hz (j : Fin r) : ((c.inj n).f k).toFun (x.toFun (Pi.single j 1)) = (L.obj k).zero :=
    congrArg (fun f => f.toFun (Pi.single j 1)) hx
  choose N h hN using fun j : Fin r => (hc k).2 n _ (hz j)
  let M := max n (Finset.univ.sup N)
  have hM (j : Fin r) : N j ≤ M := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  refine ⟨M, le_max_left _ _, free_ext r _ _ _ fun j => ?_⟩
  exact kill_later n (N j) M (h j) (hM j) k _ (hN j)

theorem hom_zero_domain {A B : AbGroup} (h : ∀ x : A.Carrier, x = A.zero) (f : AbHom A B) :
    f = zeroHom A B := by
  apply hom_ext
  intro x
  rw [h x, f.map_zero]
  rfl

theorem hom_zero_target {A B : AbGroup} (h : ∀ x : B.Carrier, x = B.zero) (f : AbHom A B) :
    f = zeroHom A B := hom_ext fun x => h (f.toFun x)

theorem hom_colimit (P : CochainComplex) (S : DirectSystem) (L : CochainComplex)
    (c : DirectCocone S L) (hP : IsBoundedAboveFinFree P)
    (hS : IsUniformlyBoundedBelow S) (hc : IsDirectColimit c) : IsHomColimit P c := by
  classical
  obtain ⟨⟨BP,hBP⟩,hr⟩ := hP
  obtain ⟨BF,hBF⟩ := hS
  have hL (j : Int) (hj : j < BF) (y : (L.obj j).Carrier) : y = (L.obj j).zero := by
    obtain ⟨n,x,rfl⟩ := (hc j).1 y
    rw [hBF n j hj x, ((c.inj n).f j).map_zero]
  intro k
  let I := Finset.Icc (BF-k) BP
  have hout (i : Int) (hi : i ∉ I) : BP < i ∨ i+k < BF := by
    simp [I] at hi
    omega
  constructor
  · intro y
    choose n x hx using fun i : Int => free_stage_lift (hr i) c hc (i+k) (y i)
    let N := I.sup n
    let z : (homObj P (S.obj N) k).Carrier := fun i =>
      if hi : i ∈ I then abComp ((sysTrans S (n i) N (Finset.le_sup hi)).f (i+k)) (x i)
      else zeroHom _ _
    refine ⟨N,z,funext fun i => hom_ext fun a => ?_⟩
    change ((c.inj N).f (i+k)).toFun ((z i).toFun a) = (y i).toFun a
    by_cases hi : i ∈ I
    · simp only [z, dif_pos hi, abComp]
      rw [cocone_trans]
      exact congrArg (fun f => f.toFun a) (hx i)
    · rw [show z i = zeroHom _ _ by simp [z,hi]]
      rw [show (zeroHom (P.obj i) ((S.obj N).obj (i+k))).toFun a =
        ((S.obj N).obj (i+k)).zero from rfl, ((c.inj N).f (i+k)).map_zero]
      rcases hout i hi with h | h
      · rw [hBP i h a, (y i).map_zero]
      · exact (hL _ h _).symm
  · intro n x hx
    have hz (i : Int) : abComp ((c.inj n).f (i+k)) (x i) = zeroHom _ _ := by
      exact congrFun hx i
    choose N hN hkill using fun i : Int => free_stage_kill (hr i) c hc (i+k) n (x i) (hz i)
    let M := max n (I.sup N)
    have hn : n ≤ M := le_max_left _ _
    refine ⟨M, hn, funext fun i => hom_ext fun a => ?_⟩
    change ((sysTrans S n M hn).f (i+k)).toFun ((x i).toFun a) = ((S.obj M).obj (i+k)).zero
    by_cases hi : i ∈ I
    · exact kill_later n (N i) M (hN i) ((Finset.le_sup hi).trans (le_max_right _ _)) _
        _ (congrArg (fun f => f.toFun a) (hkill i))
    · rcases hout i hi with h | h
      · rw [hBP i h a, (x i).map_zero, ((sysTrans S n M hn).f (i+k)).map_zero]
      · exact hBF M _ h _

end OMA.Aux_mo_141792

namespace OMA.Aux_mo_141792
open OMA.S_mo_141792

theorem trans_cycle {S : DirectSystem} (m N : Nat) (h : m ≤ N) (k : Int)
    (x : ((S.obj m).obj k).Carrier) (hx : ((S.obj m).d k).toFun x = ((S.obj m).obj (k+1)).zero) :
    ((S.obj N).d k).toFun (((sysTrans S m N h).f k).toFun x) =
      ((S.obj N).obj (k+1)).zero := by
  rw [(sysTrans S m N h).comm, hx, ((sysTrans S m N h).f (k+1)).map_zero]

theorem lift_cycle {S : DirectSystem} {L : CochainComplex} (c : DirectCocone S L)
    (hc : IsDirectColimit c) (k : Int) (x : (L.obj k).Carrier)
    (hx : (L.d k).toFun x = (L.obj (k+1)).zero) :
    ∃ m, ∃ a : ((S.obj m).obj k).Carrier,
      ((c.inj m).f k).toFun a = x ∧
      ((S.obj m).d k).toFun a = ((S.obj m).obj (k+1)).zero := by
  obtain ⟨n,b,hb⟩ := (hc k).1 x
  obtain ⟨N,h,hN⟩ := (hc (k+1)).2 n ((S.obj n).d k |>.toFun b) (by
    rw [← (c.inj n).comm, hb, hx])
  refine ⟨N, ((sysTrans S n N h).f k).toFun b, ?_, ?_⟩
  · rw [cocone_trans, hb]
  · rw [(sysTrans S n N h).comm, hN]

theorem colimit_quasi {S T : DirectSystem} {LS LT : CochainComplex}
    (cS : DirectCocone S LS) (cT : DirectCocone T LT)
    (phi : DirectSystemMap S T) (Phi : CochainMap LS LT)
    (hs : IsDirectColimit cS) (ht : IsDirectColimit cT)
    (hPhi : IsColimitMap cS cT phi Phi) (hq : ∀ n, IsQuasiIso (phi.level n)) :
    IsQuasiIso Phi := by
  intro k
  constructor
  · intro x hx hbound
    obtain ⟨u,hu⟩ := hbound
    obtain ⟨m,a,ha,hac⟩ := lift_cycle cS hs (k+1) x hx
    obtain ⟨n,b,hb⟩ := (ht k).1 u
    let M := max m n
    have hm : m ≤ M := le_max_left _ _
    have hn : n ≤ M := le_max_right _ _
    let A := ((sysTrans S m M hm).f (k+1)).toFun a
    let B := ((sysTrans T n M hn).f k).toFun b
    have hA : ((cS.inj M).f (k+1)).toFun A = x := (cocone_trans cS m M hm _ _).trans ha
    have hB : ((cT.inj M).f k).toFun B = u := (cocone_trans cT n M hn _ _).trans hb
    have hAc := trans_cycle m M hm (k+1) a hac
    have heq : ((cT.inj M).f (k+1)).toFun (((T.obj M).d k).toFun B) =
        ((cT.inj M).f (k+1)).toFun (((phi.level M).f (k+1)).toFun A) := by
      rw [← (cT.inj M).comm, hB, hu, ← hPhi, hA]
    obtain ⟨N,hMN,hN⟩ := equal_later cT ht M (k+1) _ _ heq
    let A' := ((sysTrans S M N hMN).f (k+1)).toFun A
    let B' := ((sysTrans T M N hMN).f k).toFun B
    have hA' := trans_cycle M N hMN (k+1) A hAc
    have hB' : ((T.obj N).d k).toFun B' = ((phi.level N).f (k+1)).toFun A' := by
      change ((T.obj N).d k).toFun (((sysTrans T M N hMN).f k).toFun B) =
        ((phi.level N).f (k+1)).toFun (((sysTrans S M N hMN).f (k+1)).toFun A)
      rw [(sysTrans T M N hMN).comm, sysmap_trans, hN]
    obtain ⟨z,hz⟩ := (hq N k).1 A' hA' ⟨B',hB'⟩
    refine ⟨((cS.inj N).f k).toFun z, ?_⟩
    rw [(cS.inj N).comm, hz]
    exact (cocone_trans cS M N hMN _ _).trans hA
  · intro y hy
    obtain ⟨m,b,hb,hbc⟩ := lift_cycle cT ht (k+1) y hy
    obtain ⟨a,u,ha,hu⟩ := (hq m k).2 b hbc
    refine ⟨((cS.inj m).f (k+1)).toFun a, ((cT.inj m).f k).toFun u, ?_, ?_⟩
    · rw [(cS.inj m).comm, ha, ((cS.inj m).f (k+1+1)).map_zero]
    · rw [(cT.inj m).comm, hu, map_sub, hb, ← hPhi]

theorem homPost_trans (P : CochainComplex) {S T : DirectSystem} (e : ∀ n k,
    AbHom ((T.obj n).obj k) (homObj P (S.obj n) k))
    (he : ∀ n k x, (e (n+1) k).toFun (((T.step n).f k).toFun x) =
        (homPostCompObj P (S.step n) k).toFun ((e n k).toFun x))
    (m N : Nat) (h : m ≤ N) (k : Int) (x : ((T.obj m).obj k).Carrier) :
    (e N k).toFun (((sysTrans T m N h).f k).toFun x) =
        (homPostCompObj P (sysTrans S m N h) k).toFun ((e m k).toFun x) := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [trans_self, trans_self]
    rfl
  | succ N h ih =>
    rw [trans_succ T m N h, trans_succ S m N h]
    change (e (N+1) k).toFun (((T.step N).f k).toFun _) = _
    rw [he, ih]
    rfl

theorem hom_transport (P : CochainComplex) {S T : DirectSystem} {L K : CochainComplex}
    (c : DirectCocone S L) (d : DirectCocone T K)
    (e : ∀ n k, AbHom ((T.obj n).obj k) (homObj P (S.obj n) k))
    (E : ∀ k, AbHom (K.obj k) (homObj P L k))
    (he : ∀ n k, Function.Injective (e n k).toFun ∧ Function.Surjective (e n k).toFun)
    (hE : ∀ k, Function.Injective (E k).toFun ∧ Function.Surjective (E k).toFun)
    (hs : ∀ n k x, (e (n+1) k).toFun (((T.step n).f k).toFun x) =
        (homPostCompObj P (S.step n) k).toFun ((e n k).toFun x))
    (hd : ∀ n k x, (E k).toFun (((d.inj n).f k).toFun x) =
        (homPostCompObj P (c.inj n) k).toFun ((e n k).toFun x))
    (hc : IsHomColimit P c) : IsDirectColimit d := by
  intro k
  constructor
  · intro y
    obtain ⟨n,x,hx⟩ := (hc k).1 ((E k).toFun y)
    obtain ⟨z,rfl⟩ := (he n k).2 x
    exact ⟨n,z,(hE k).1 ((hd n k z).trans hx)⟩
  · intro n x hx
    have hz : (homPostCompObj P (c.inj n) k).toFun ((e n k).toFun x) = (homObj P L k).zero := by
      rw [← hd, hx, (E k).map_zero]
    obtain ⟨N,h,hN⟩ := (hc k).2 n _ hz
    refine ⟨N,h,(he N k).1 ?_⟩
    rw [homPost_trans P e hs, hN, (e N k).map_zero]

end OMA.Aux_mo_141792

namespace OMA.Aux_mo_141792
open OMA.S_mo_141792

theorem sub_cycle (C : CochainComplex) (k : Int) (x y : (C.obj k).Carrier)
    (hx : (C.d k).toFun x = (C.obj (k+1)).zero)
    (hy : (C.d k).toFun y = (C.obj (k+1)).zero) :
    (C.d k).toFun (abSub _ x y) = (C.obj (k+1)).zero := by
  rw [map_sub, hx, hy, sub_zero_iff]

theorem sub_chain (A : AbGroup) (x y z : A.Carrier) :
    A.add (abSub A x y) (abSub A y z) = abSub A x z := by
  let := ag A
  exact sub_add_sub_cancel x y z

theorem cocycle_map {C D : CochainComplex} (f : CochainMap C D)
    (k : Int) (x : (C.obj k).Carrier) (hx : (C.d k).toFun x = (C.obj (k+1)).zero) :
    (D.d k).toFun ((f.f k).toFun x) = (D.obj (k+1)).zero := by
  rw [f.comm, hx, (f.f (k+1)).map_zero]

theorem quasi_comp {C D E : CochainComplex} (f : CochainMap C D) (g : CochainMap D E)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) : IsQuasiIso (compCochainMap g f) := by
  intro k
  constructor
  · intro x hx h
    apply (hf k).1 x hx
    exact (hg k).1 _ (cocycle_map f (k+1) x hx) h
  · intro y hy
    obtain ⟨b,u,hb,hu⟩ := (hg k).2 y hy
    obtain ⟨a,w,ha,hw⟩ := (hf k).2 b hb
    refine ⟨a, (E.obj k).add u ((g.f k).toFun w), ha, ?_⟩
    rw [(E.d k).map_add, hu, g.comm, hw, map_sub]
    exact sub_chain _ _ _ _

theorem quasi_cancel_left {C D E : CochainComplex} (f : CochainMap C D) (g : CochainMap D E)
    (hg : IsQuasiIso g) (hgf : IsQuasiIso (compCochainMap g f)) : IsQuasiIso f := by
  intro k
  constructor
  · intro x hx h
    obtain ⟨u,hu⟩ := h
    apply (hgf k).1 x hx
    exact ⟨(g.f k).toFun u, by rw [g.comm, hu]; rfl⟩
  · intro y hy
    obtain ⟨a,w,ha,hw⟩ := (hgf k).2 ((g.f (k+1)).toFun y) (cocycle_map g (k+1) y hy)
    obtain ⟨z,hz⟩ := (hg k).1 (abSub _ y ((f.f (k+1)).toFun a))
      (sub_cycle D (k+1) y _ hy (cocycle_map f (k+1) a ha))
      ⟨w, by rw [map_sub]; exact hw⟩
    exact ⟨a,z,ha,hz⟩

def sysComp {S T U : DirectSystem} (g : DirectSystemMap T U) (f : DirectSystemMap S T) :
    DirectSystemMap S U where
  level := fun n => compCochainMap (g.level n) (f.level n)
  comm := fun n k x => by
    change ((U.step n).f k).toFun (((g.level n).f k).toFun (((f.level n).f k).toFun x)) = _
    rw [g.comm, f.comm]
    rfl

theorem descent {S T U : DirectSystem} {L M ML K : CochainComplex}
    (c : DirectCocone S L) (d : DirectCocone T M) (dl : DirectCocone T ML)
    (e : DirectCocone U K)
    (f : DirectSystemMap S T) (u : DirectSystemMap T U)
    (g : CochainMap L M) (q : CochainMap ML M) (v : CochainMap M K)
    (hc : IsDirectColimit c) (hdl : IsDirectColimit dl) (he : IsDirectColimit e)
    (hq : ∀ n k x, (q.f k).toFun (((dl.inj n).f k).toFun x) = ((d.inj n).f k).toFun x)
    (hg : IsColimitMap c d f g) (hv : IsColimitMap d e u v)
    (hf : ∀ n, IsQuasiIso (f.level n)) (hu : ∀ n, IsQuasiIso (u.level n))
    (hV : IsQuasiIso v) : IsQuasiIso q ∧ IsQuasiIso g := by
  constructor
  · apply quasi_cancel_left q v hV
    apply colimit_quasi dl e u _ hdl he _ hu
    intro n k x
    change (v.f k).toFun ((q.f k).toFun (((dl.inj n).f k).toFun x)) = _
    rw [hq, hv]
  · apply quasi_cancel_left g v hV
    apply colimit_quasi c e (sysComp u f) _ hc he
    · intro n k x
      change (v.f k).toFun ((g.f k).toFun (((c.inj n).f k).toFun x)) = _
      rw [hg, hv]
      rfl
    · intro n
      exact quasi_comp (f.level n) (u.level n) (hf n) (hu n)

end OMA.Aux_mo_141792

namespace OMA.Aux_mo_141792
open OMA.S_mo_141792

def zeroComplex (A : Int → AbGroup) : CochainComplex where
  obj := A
  d := fun n => zeroHom (A n) (A (n+1))
  d_sq := fun _ _ => rfl

def zeroMap {A B : Int → AbGroup} (f : ∀ k, AbHom (A k) (B k)) :
    CochainMap (zeroComplex A) (zeroComplex B) where
  f := f
  comm := fun n _ => (f (n+1)).map_zero.symm

def supported (p : Prop) : AbGroup where
  Carrier := {a : Int // ¬ p → a = 0}
  add := fun x y => ⟨x.val+y.val, fun h => by rw [x.property h,y.property h]; rfl⟩
  zero := ⟨0, fun _ => rfl⟩
  neg := fun x => ⟨-x.val, fun h => by rw [x.property h]; rfl⟩
  add_assoc := fun x y z => Subtype.ext (Int.add_assoc x.val y.val z.val)
  zero_add := fun x => Subtype.ext (Int.zero_add x.val)
  add_zero := fun x => Subtype.ext (Int.add_zero x.val)
  add_left_neg := fun x => Subtype.ext (Int.add_left_neg x.val)
  add_comm := fun x y => Subtype.ext (Int.add_comm x.val y.val)

def suppIncl {p q : Prop} (h : p → q) : AbHom (supported p) (supported q) where
  toFun := fun x => ⟨x.val, fun hn => x.property (fun hp => hn (h hp))⟩
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

def stages (n : Nat) (j : Int) : AbGroup := supported (0 ≤ j ∧ j < (n : Int))
def limitGroups (j : Int) : AbGroup := supported (0 ≤ j)

def sampleSys : DirectSystem where
  obj := fun n => zeroComplex (stages n)
  step := fun n => zeroMap (fun j => suppIncl (by omega))

def sampleLimit : CochainComplex := zeroComplex limitGroups

def sampleCone : DirectCocone sampleSys sampleLimit where
  inj := fun _n => zeroMap (fun _j => suppIncl And.left)
  comm := fun _ _ _ => rfl

theorem sampleBound : IsUniformlyBoundedBelow sampleSys := by
  refine ⟨0, ?_⟩
  intro n j hj x
  apply Subtype.ext
  exact x.property (fun h => (not_le_of_gt hj) h.1)

theorem sampleColimit : IsDirectColimit sampleCone := by
  intro k
  constructor
  · intro y
    by_cases hk : 0 ≤ k
    · refine ⟨k.toNat + 1, ⟨y.val, fun h => ?_⟩, ?_⟩
      · exfalso
        apply h
        constructor <;> omega
      · rfl
    · refine ⟨0, ((sampleSys.obj 0).obj k).zero, ?_⟩
      apply Subtype.ext
      exact (y.property hk).symm
  · intro n x hx
    have hxx : x = ((sampleSys.obj n).obj k).zero := Subtype.ext
      (congrArg (fun a : (sampleLimit.obj k).Carrier => a.val) hx)
    refine ⟨n, le_refl _, ?_⟩
    rw [trans_self]
    exact hxx

theorem sampleStrict :
    ∃ (n : Nat) (k : Int) (y : ((sampleSys.obj (n+1)).obj k).Carrier),
      ∀ x : ((sampleSys.obj n).obj k).Carrier, ((sampleSys.step n).f k).toFun x ≠ y := by
  refine ⟨0,0,⟨1,fun h => False.elim (h (by decide))⟩,?_⟩
  intro x hx
  have he : x.val = 1 := congrArg Subtype.val hx
  have hz : x.val = 0 := x.property (by decide)
  omega

def boundedP : CochainComplex := zeroComplex (fun j => finFreeAb (if j = 0 then 1 else 0))

theorem boundedP_bound : IsBoundedAboveFinFree boundedP := by
  constructor
  · refine ⟨0, ?_⟩
    intro i hi
    have h : boundedP.obj i = finFreeAb 0 := by simp [boundedP,zeroComplex,ne_of_gt hi]
    rw [h]
    intro x
    funext j
    exact Fin.elim0 j
  · intro i
    exact ⟨_,rfl⟩

def homZero (P F : CochainComplex) : CochainComplex := zeroComplex (homObj P F)

def homZeroMap (P : CochainComplex) {F G : CochainComplex} (f : CochainMap F G) :
    CochainMap (homZero P F) (homZero P G) := zeroMap (homPostCompObj P f)

def homSys (P : CochainComplex) (S : DirectSystem) : DirectSystem where
  obj := fun n => homZero P (S.obj n)
  step := fun n => homZeroMap P (S.step n)

def homCone (P : CochainComplex) {S : DirectSystem} {L : CochainComplex}
    (c : DirectCocone S L) : DirectCocone (homSys P S) (homZero P L) where
  inj := fun n => homZeroMap P (c.inj n)
  comm := fun n k x => funext fun i => hom_ext fun a => c.comm n (i+k) ((x i).toFun a)

def abId (A : AbGroup) : AbHom A A where
  toFun := id
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

def sysId (S : DirectSystem) : DirectSystemMap S S where
  level := fun n => idCochainMap (S.obj n)
  comm := fun _ _ _ => rfl

theorem identity_quasi (C : CochainComplex) : IsQuasiIso (idCochainMap C) := by
  intro k
  constructor
  · intro x _ hx
    exact hx
  · intro y hy
    refine ⟨y, (C.obj k).zero, hy, ?_⟩
    rw [(C.d k).map_zero]
    exact ((sub_zero_iff _ y y).mpr rfl).symm

theorem homConeColimit (P : CochainComplex) {S : DirectSystem} {L : CochainComplex}
    (c : DirectCocone S L) (hc : IsHomColimit P c) : IsDirectColimit (homCone P c) := by
  apply hom_transport P c (homCone P c) (fun n k => abId _) (fun k => abId _)
  · intro n k
    exact ⟨fun _ _ h => h, fun y => ⟨y,rfl⟩⟩
  · intro k
    exact ⟨fun _ _ h => h, fun y => ⟨y,rfl⟩⟩
  · intros
    rfl
  · intros
    rfl
  · exact hc

def oneSample : (sampleLimit.obj 0).Carrier := ⟨1,fun h => False.elim (h (by decide))⟩

theorem boundedHomNonzero : ∃ x : (homZero boundedP sampleLimit |>.obj 0).Carrier,
    x ≠ (homZero boundedP sampleLimit |>.obj 0).zero := by
  let a : AbHom (boundedP.obj 0) (sampleLimit.obj (0+0)) :=
    free_lift 1 _ (fun _ => oneSample)
  let x : (homZero boundedP sampleLimit |>.obj 0).Carrier := fun i =>
    if hi : i = 0 then hi.symm ▸ a else zeroHom _ _
  refine ⟨x,?_⟩
  intro hx
  have hx0 : a = zeroHom _ _ := by
    have h := congrFun hx (0 : Int)
    change x 0 = zeroHom _ _ at h
    simpa [x] using h
  have he : oneSample = (sampleLimit.obj 0).zero := by
    have h := congrArg (fun f => f.toFun (Pi.single (0 : Fin 1) 1)) hx0
    change (free_lift 1 _ (fun _ => oneSample)).toFun (Pi.single (0 : Fin 1) 1) = _ at h
    rw [free_lift_basis] at h
    exact h
  have hh : (1 : Int) = 0 := congrArg Subtype.val he
  omega

end OMA.Aux_mo_141792

namespace OMA.Aux_mo_141792
open OMA.S_mo_141792

def unboundedP : CochainComplex := zeroComplex (fun _ => finFreeAb 1)

def unboundedY : (homObj unboundedP sampleLimit 0).Carrier := fun i =>
  if hi : 0 ≤ i then
    { toFun := fun a => ⟨a 0,fun h => False.elim (h (by omega))⟩
      map_add := fun _ _ => rfl
      map_zero := rfl
      map_neg := fun _ => rfl }
  else zeroHom _ _

theorem unboundedFails : ¬ IsHomColimit unboundedP sampleCone := by
  intro h
  obtain ⟨n,x,hx⟩ := (h 0).1 unboundedY
  let a : (unboundedP.obj (n : Int)).Carrier := fun _ => 1
  have he := congrArg (fun f : (homObj unboundedP sampleLimit 0).Carrier =>
    (f (n : Int)).toFun a) hx
  have hv := congrArg (fun b : (sampleLimit.obj ((n : Int)+0)).Carrier => b.val) he
  have hz : ((x (n : Int)).toFun a).val = 0 :=
    ((x (n : Int)).toFun a).property (by omega)
  change ((x (n : Int)).toFun a).val = ((unboundedY (n : Int)).toFun a).val at hv
  rw [hz] at hv
  have hn : 0 ≤ (n : Int) := by omega
  simp [unboundedY, hn, a] at hv

end OMA.Aux_mo_141792

open OMA.S_mo_141792 OMA.Aux_mo_141792 in
theorem OMA.solution : type_of% @OMA.S_mo_141792.main := by
  refine ⟨hom_colimit, ?_, ?_, ?_⟩
  · intro P S1 S2 S3 L1 L2 L2lim L3 c1 c2 c2lim c3 f g qlim Hsys HL cH u v eH eHL
      hP hS3 hc1 hc2lim hc3 heH heHL heStep heCocone hq hg hv hf hu hV
    have hcH := hom_transport P c3 cH eH eHL heH heHL heStep heCocone
      (hom_colimit P S3 L3 c3 hP hS3 hc3)
    exact descent c1 c2 c2lim cH f u g qlim v hc1 hc2lim hcH hq hg hv hf hu hV
  · let H := homSys boundedP sampleSys
    let K := homZero boundedP sampleLimit
    let C : DirectCocone H K := homCone boundedP sampleCone
    have hC : IsDirectColimit C := homConeColimit boundedP sampleCone
      (hom_colimit boundedP sampleSys sampleLimit sampleCone boundedP_bound sampleBound sampleColimit)
    refine ⟨boundedP,H,H,sampleSys,K,K,K,sampleLimit,C,C,C,sampleCone,
      sysId H,idCochainMap K,idCochainMap K,H,K,C,sysId H,idCochainMap K,
      fun n k => abId _,fun k => abId _,
      boundedP_bound,sampleBound,hC,hC,sampleColimit,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      identity_quasi K,sampleStrict,?_,identity_quasi K,identity_quasi K⟩
    · intros
      exact ⟨fun _ _ h => h, fun y => ⟨y,rfl⟩⟩
    · intros
      exact ⟨fun _ _ h => h, fun y => ⟨y,rfl⟩⟩
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intro n k x
      rfl
    · intro n k x
      rfl
    · intro n
      exact identity_quasi _
    · intro n
      exact identity_quasi _
    · obtain ⟨x,hx⟩ := boundedHomNonzero
      exact ⟨0,x,hx⟩
  · exact ⟨unboundedP,sampleSys,sampleLimit,sampleCone,fun _ => ⟨1,rfl⟩,
      sampleBound,sampleColimit,unboundedFails⟩
