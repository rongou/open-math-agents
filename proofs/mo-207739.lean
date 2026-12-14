import OMAStatements.S_mo_207739
import Mathlib

open OMA.S_mo_207739

namespace OMA.P_mo_207739

abbrev std {M : Type} (ab : AddAbGrp M) : AddCommGroup M where
  add := ab.add
  zero := ab.zero
  neg := ab.neg
  add_assoc := ab.add_assoc
  add_comm := ab.add_comm
  zero_add := ab.zero_add
  add_zero := ab.add_zero
  neg_add_cancel x := (ab.add_comm _ _).trans (ab.add_neg x)
  nsmul := nsmul ab
  nsmul_succ n x := ab.add_comm x (nsmul ab n x)
  zsmul := fun z x => match z with
    | Int.ofNat n => nsmul ab n x
    | Int.negSucc n => ab.neg (nsmul ab (n+1) x)
  zsmul_succ' n x := ab.add_comm x (nsmul ab n x)

abbrev hom {G M N : Type} {grp : Grp G} {m : GModule grp M} {n : GModule grp N}
    (f : GModHom m n) : @AddMonoidHom M N (std m.ab).toAddZero (std n.ab).toAddZero := by
  letI := std m.ab
  letI := std n.ab
  exact { toFun := f.toFun, map_zero' := f.map_zero, map_add' := f.map_add }

abbrev action {G M : Type} {grp : Grp G} (m : GModule grp M) (g : G) :
    @AddMonoidHom M M (std m.ab).toAddZero (std m.ab).toAddZero := by
  letI := std m.ab
  exact { toFun := m.act g, map_zero' := m.act_zero g, map_add' := m.act_add g }

set_option maxHeartbeats 0 in
theorem abstractParts (G : Type) (grp : Grp G) (N CH H : Type) (ses : CycleSES grp N CH H) :
      ((∀ Γ : CH, IsQuasiInvariant ses Γ →
        ∃ c : G → N, IsCocycle ses.modN c ∧ IsConnectingCocycle ses Γ c ∧
          (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) ∧
          (IsCoboundary ses.modN c ↔
            ∃ Γ' : CH, IsGInv ses.modCH Γ' ∧ ses.cl.toFun Γ' = ses.cl.toFun Γ) ∧
          (IsCoboundary ses.modN c →
            ∃ (Γ' : CH) (Δ : N), IsGInv ses.modCH Γ' ∧ InDivisibleKernel ses Δ ∧
              Γ = ses.modCH.ab.add Γ' (ses.ι.toFun Δ) ∧
              (IsGInv ses.modCH Γ ↔ IsGInv ses.modN Δ))) ∧
      (∀ Δ : N, InDivisibleKernel ses Δ →
        IsQuasiInvariant ses (ses.ι.toFun Δ) ∧
        (∀ c, IsConnectingCocycle ses (ses.ι.toFun Δ) c → IsCoboundary ses.modN c) ∧
        (IsGInv ses.modCH (ses.ι.toFun Δ) ↔ IsGInv ses.modN Δ)) ∧
      ((∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ) ↔
        (∀ Δ : N, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
        (∀ Γ c, IsQuasiInvariant ses Γ → IsConnectingCocycle ses Γ c →
          IsCoboundary ses.modN c))) ∧
      ((IsTorsionFree ses.modCH.ab →
        ∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ) ∧
      (IsTorsionFree ses.modN.ab →
        (∀ Δ : N, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
        ((∀ c : G → N, IsCocycle ses.modN c →
            (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) →
            IsCoboundary ses.modN c) →
          ∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ))) := by
  classical
  letI : AddCommGroup N := std ses.modN.ab
  letI : AddCommGroup CH := std ses.modCH.ab
  letI : AddCommGroup H := std ses.modH.ab
  let I : N →+ CH := hom ses.ι
  let L : CH →+ H := hom ses.cl
  let A : G → CH →+ CH := action ses.modCH
  let B : G → N →+ N := action ses.modN
  let C : G → H →+ H := action ses.modH
  have inj : Function.Injective I := fun _ _ => ses.ι_inj _ _
  have ker (x : CH) : L x = 0 ↔ ∃ y, I y = x := ses.exact_ker x
  have hz (y : N) : L (I y) = 0 := (ker _).mpr ⟨y, rfl⟩
  have hI (g : G) (y : N) : I (B g y) = A g (I y) := ses.ι.map_act g y
  have hL (g : G) (x : CH) : L (A g x) = C g (L x) := ses.cl.map_act g x
  have invadd (x : CH) (y : N) (hx : IsGInv ses.modCH x) :
      IsGInv ses.modCH (x + I y) ↔ IsGInv ses.modN y := by
    constructor
    · intro h g
      apply inj
      change I (B g y) = I y
      have e : A g (x + I y) = x + I y := h g
      rw [map_add, show A g x = x from hx g, ← hI] at e
      exact add_left_cancel e
    · intro h g
      change A g (x + I y) = x + I y
      rw [map_add, show A g x = x from hx g, ← hI, show B g y = y from h g]
  have invI (y : N) : IsGInv ses.modCH (I y) ↔ IsGInv ses.modN y := by
    simpa using invadd 0 y (fun g => map_zero (A g))
  have invmul (x : CH) (hx : IsGInv ses.modCH x) (k : Nat) :
      IsGInv ses.modCH (k • x) := by
    intro g
    change A g (k • x) = k • x
    rw [map_nsmul, show A g x = x from hx g]
  have core (x : CH) (hq : IsQuasiInvariant ses x) :
      ∃ c : G → N, IsCocycle ses.modN c ∧ IsConnectingCocycle ses x c ∧
        (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) ∧
        (IsCoboundary ses.modN c ↔ ∃ y : CH, IsGInv ses.modCH y ∧ L y = L x) ∧
        (IsCoboundary ses.modN c → ∃ (y : CH) (d : N), IsGInv ses.modCH y ∧
          InDivisibleKernel ses d ∧ x = y + I d ∧
            (IsGInv ses.modCH x ↔ IsGInv ses.modN d)) := by
    obtain ⟨hh, k, hk, hkk⟩ := hq
    have hx (g : G) : ∃ a, I a = A g x - x := by
      apply (ker _).mp
      rw [map_sub, hL, show C g (L x) = L x from hh g, sub_self]
    choose c hc using hx
    have coc : IsCocycle ses.modN c := by
      intro g h
      apply inj
      change I (c (grp.mul g h)) = I (c g + B g (c h))
      rw [map_add, hI, hc, hc, hc, map_sub,
        show A (grp.mul g h) x = A g (A h x) from ses.modCH.act_mul g h x]
      abel
    have tor : ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero := by
      intro g
      apply inj
      change I (k • c g) = I 0
      rw [map_nsmul, map_zero, hc, nsmul_sub, ← map_nsmul,
        show A g (k • x) = k • x from hkk g, sub_self]
    have decomp (hb : IsCoboundary ses.modN c) :
        ∃ (y : CH) (d : N), IsGInv ses.modCH y ∧ InDivisibleKernel ses d ∧
          x = y + I d ∧ (IsGInv ses.modCH x ↔ IsGInv ses.modN d) := by
      obtain ⟨d, hd⟩ := hb
      let y := x - I d
      have hy : IsGInv ses.modCH y := by
        intro g
        change A g (x - I d) = x - I d
        rw [map_sub, ← hI]
        have e := hc g
        rw [show c g = B g d - d from hd g, map_sub] at e
        calc
          A g x - I (B g d) = (A g x - x) + x - I (B g d) := by abel
          _ = x - I d := by rw [← e]; abel
      have he : x = y + I d := by dsimp [y]; abel
      have heK : k • x = k • y + I (k • d) := by
        calc
          k • x = k • (y + I d) := congrArg (fun z : CH => k • z) he
          _ = k • y + I (k • d) := by rw [nsmul_add, map_nsmul]
      refine ⟨y, d, hy, ⟨k, hk, (invadd _ _ (invmul y hy k)).mp ?_⟩, he, ?_⟩
      · change IsGInv ses.modCH (k • y + I (k • d))
        rw [← heK]; exact hkk
      · rw [he]; exact invadd _ _ hy
    refine ⟨c, coc, hc, ⟨k, hk, tor⟩, ⟨?_, ?_⟩, decomp⟩
    · intro hb
      obtain ⟨y, d, hy, _, he, _⟩ := decomp hb
      refine ⟨y, hy, ?_⟩
      calc L y = L y + 0 := by simp
        _ = L (y + I d) := by rw [map_add, hz]
        _ = L x := congrArg L he.symm
    · rintro ⟨y, hy, he⟩
      obtain ⟨d, hd⟩ := (ker (x - y)).mp (by rw [map_sub, he, sub_self])
      refine ⟨d, fun g => inj ?_⟩
      change I (c g) = I (B g d - d)
      rw [map_sub, hI, hc, hd, map_sub, show A g y = y from hy g]
      abel
  have kQ (d : N) (hd : InDivisibleKernel ses d) : IsQuasiInvariant ses (I d) := by
    obtain ⟨k, hk, hkd⟩ := hd
    refine ⟨?_, k, hk, ?_⟩
    · intro g
      change C g (L (I d)) = L (I d)
      rw [hz, map_zero]
    · change IsGInv ses.modCH (k • I d)
      rw [← map_nsmul]
      exact (invI _).mpr hkd
  have kcb (d : N) (c : G → N) (hc : IsConnectingCocycle ses (I d) c) :
      IsCoboundary ses.modN c := by
    refine ⟨d, fun g => inj ?_⟩
    change I (c g) = I (B g d - d)
    rw [show I (c g) = A g (I d) - I d from hc g, map_sub, hI]
  have zeroCb (x : CH) (c : G → N) (hx : IsGInv ses.modCH x)
      (hc : IsConnectingCocycle ses x c) : IsCoboundary ses.modN c := by
    refine ⟨0, fun g => inj ?_⟩
    change I (c g) = I (B g 0 - 0)
    rw [show I (c g) = A g x - x from hc g, show A g x = x from hx g]
    simp
  have rigidN (hf : IsTorsionFree ses.modN.ab) (d : N) (hd : InDivisibleKernel ses d) :
      IsGInv ses.modN d := by
    obtain ⟨k, hk, hkd⟩ := hd
    intro g
    change B g d = d
    apply sub_eq_zero.mp
    apply hf k _ hk
    change k • (B g d - d) = 0
    rw [nsmul_sub, ← map_nsmul, show B g (k • d) = k • d from hkd g, sub_self]
  refine ⟨⟨core, fun d hd => ⟨kQ d hd, kcb d, invI d⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · intro hf
    exact ⟨fun d hd => (invI d).mp (hf _ (kQ d hd)), fun x c hq hc => zeroCb x c (hf x hq) hc⟩
  · rintro ⟨hD, hC⟩ x hq
    obtain ⟨c, _, hc, _, _, hd⟩ := core x hq
    obtain ⟨y, d, hy, hdd, he, hi⟩ := hd (hC x c hq hc)
    exact hi.mpr (hD d hdd)
  · intro hf x hq g
    obtain ⟨_, k, hk, hkk⟩ := hq
    change A g x = x
    apply sub_eq_zero.mp
    apply hf k _ hk
    change k • (A g x - x) = 0
    rw [nsmul_sub, ← map_nsmul, show A g (k • x) = k • x from hkk g, sub_self]
  · intro hf
    refine ⟨rigidN hf, ?_⟩
    intro _ x hq
    obtain ⟨c, _, hc, ⟨k, hk, ht⟩, _, _⟩ := core x hq
    intro g
    have hzC : c g = 0 := hf k _ hk (ht g)
    have e : I (c g) = A g x - x := hc g
    rw [hzC, map_zero] at e
    exact sub_eq_zero.mp e.symm

def fromStd (M : Type) [AddCommGroup M] : AddAbGrp M :=
  ⟨0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero, add_neg_cancel, add_comm⟩

def boolAb : AddAbGrp Bool :=
  ⟨false, xor, id, by decide, by decide, by decide, by decide, by decide⟩

def prodAb {M N : Type} (m : AddAbGrp M) (n : AddAbGrp N) : AddAbGrp (M × N) where
  zero := (m.zero, n.zero)
  add x y := (m.add x.1 y.1, n.add x.2 y.2)
  neg x := (m.neg x.1, n.neg x.2)
  add_assoc x y z := Prod.ext (m.add_assoc x.1 y.1 z.1) (n.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (m.zero_add x.1) (n.zero_add x.2)
  add_zero x := Prod.ext (m.add_zero x.1) (n.add_zero x.2)
  add_neg x := Prod.ext (m.add_neg x.1) (n.add_neg x.2)
  add_comm x y := Prod.ext (m.add_comm x.1 y.1) (n.add_comm x.2 y.2)

def triv {M : Type} (ab : AddAbGrp M) : GModule z2Grp M :=
  ⟨ab, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def pts : List EPoint := [EPoint.inf,
  EPoint.aff ⟨0, 0⟩ ⟨0, 0⟩ (by decide),
  EPoint.aff ⟨0, 1⟩ ⟨1, 2⟩ (by decide),
  EPoint.aff ⟨0, 1⟩ ⟨2, 1⟩ (by decide),
  EPoint.aff ⟨0, 2⟩ ⟨1, 1⟩ (by decide),
  EPoint.aff ⟨0, 2⟩ ⟨2, 2⟩ (by decide),
  EPoint.aff ⟨1, 0⟩ ⟨0, 0⟩ (by decide),
  EPoint.aff ⟨1, 1⟩ ⟨1, 2⟩ (by decide),
  EPoint.aff ⟨1, 1⟩ ⟨2, 1⟩ (by decide),
  EPoint.aff ⟨1, 2⟩ ⟨1, 1⟩ (by decide),
  EPoint.aff ⟨1, 2⟩ ⟨2, 2⟩ (by decide),
  EPoint.aff ⟨2, 0⟩ ⟨0, 0⟩ (by decide),
  EPoint.aff ⟨2, 1⟩ ⟨1, 2⟩ (by decide),
  EPoint.aff ⟨2, 1⟩ ⟨2, 1⟩ (by decide),
  EPoint.aff ⟨2, 2⟩ ⟨1, 1⟩ (by decide),
  EPoint.aff ⟨2, 2⟩ ⟨2, 2⟩ (by decide)]

set_option maxHeartbeats 0 in
theorem ptsMem (p : EPoint) : p ∈ pts := by
  cases p with
  | inf => decide
  | aff x y h =>
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact False.elim (Bool.noConfusion h) | decide +revert

instance : Fintype EPoint := Fintype.ofList pts ptsMem

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def ellAb : AddAbGrp EPoint :=
  ⟨EPoint.inf, eAdd, eNeg, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def ellMod : GModule z2Grp EPoint where
  ab := ellAb
  act g x := if g then eFrob x else x
  act_one := by decide +kernel
  act_mul := by decide +kernel
  act_zero := by decide +kernel
  act_add := by decide +kernel

def ellCH : GModule z2Grp (EPoint × Int) where
  ab := prodAb ellAb (fromStd Int)
  act g x := (ellMod.act g x.1, x.2)
  act_one x := Prod.ext (ellMod.act_one x.1) rfl
  act_mul g h x := Prod.ext (ellMod.act_mul g h x.1) rfl
  act_zero g := Prod.ext (ellMod.act_zero g) rfl
  act_add g x y := Prod.ext (ellMod.act_add g x.1 y.1) rfl

def ellSES : CycleSES z2Grp EPoint (EPoint × Int) Int where
  modN := ellMod
  modCH := ellCH
  modH := triv (fromStd Int)
  ι := ⟨fun p => (p,0), rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  cl := ⟨Prod.snd, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  ι_inj _a _b h := congrArg Prod.fst h
  cl_surj h := ⟨(EPoint.inf,h), rfl⟩
  exact_ker x := ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, fun ⟨_a,h⟩ => (congrArg Prod.snd h).symm⟩

def twistCH : GModule z2Grp (Int × Bool) where
  ab := prodAb (fromStd Int) boolAb
  act := twistedAct
  act_one := fun _ => rfl
  act_mul := by
    intro g h ⟨n,b⟩
    cases g <;> cases h <;> cases b <;> simp [z2Grp, twistedAct] <;> rfl
  act_zero := by decide
  act_add := by
    intro g ⟨n,b⟩ ⟨m,c⟩
    have h (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by omega
    cases g <;> cases b <;> cases c <;>
      rcases h n with hn|hn <;> rcases h m with hm|hm <;>
      have hp : (n+m)%2 = (n%2+m%2)%2 := Int.add_emod _ _ _ <;>
      simp [prodAb, fromStd, boolAb, twistedAct, hn, hm, hp]

def twistSES : CycleSES z2Grp Bool (Int × Bool) Int where
  modN := triv boolAb
  modCH := twistCH
  modH := triv (fromStd Int)
  ι := ⟨fun b => (0,b), rfl, fun _ _ => rfl, by decide⟩
  cl := ⟨Prod.fst, rfl, fun _ _ => rfl, by intro g x; cases g <;> cases x <;> rfl⟩
  ι_inj _a _b h := congrArg Prod.snd h
  cl_surj h := ⟨(h,false), rfl⟩
  exact_ker x := ⟨fun h => ⟨x.2, Prod.ext h.symm rfl⟩, fun ⟨_a,h⟩ => (congrArg Prod.fst h).symm⟩

end OMA.P_mo_207739

open OMA.P_mo_207739

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_207739.main := by
  refine ⟨fun G g N CH H s => (abstractParts G g N CH H s).1,
    fun G g N CH H s => (abstractParts G g N CH H s).2, ?_, ?_⟩
  · refine ⟨ellSES, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro d _
      exact ⟨(EPoint.inf,d), fun g => by cases g <;> rfl, rfl⟩
    · exact ⟨fun g => by cases g <;> rfl, 2, by decide, fun g => by cases g <;> rfl⟩
    · intro g; cases g <;> rfl
    · rfl
    · intro h; have := h true; exact (by decide : eFrob ptP ≠ ptP) (congrArg Prod.fst this)
  · refine ⟨twistSES, rfl, rfl, rfl, fun _ _ _ => rfl, ?_, ?_, ?_, id, ?_, ?_, ?_⟩
    · exact ⟨fun g => by cases g <;> rfl, 2, by decide, fun g => by cases g <;> rfl⟩
    · intro g; cases g <;> rfl
    · intro h; have := h true; cases this
    · intro g h; cases g <;> cases h <;> rfl
    · intro g; cases g <;> rfl
    · rintro ⟨a, ha⟩
      cases a <;> have := ha true <;> cases this
