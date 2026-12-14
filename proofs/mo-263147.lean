import OMAStatements.S_mo_263147
import Mathlib

-- Problem: mo-263147
-- Upstream: https://mathoverflow.net/questions/263147
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_263147
open OMA.S_mo_263147

theorem fz {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hf 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)

theorem fneg {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) (x : M) : f (-x) = -f x := by
  have h : f x + f (-x) = 0 := by rw [← hf, add_neg_cancel, fz f hf]
  exact (neg_eq_of_add_eq_zero_right h).symm

theorem fsub {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : M) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, fneg f hf]

theorem L1 {A : Type} [AddCommGroup A] (a b c d : A) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, add_assoc a b,
    add_assoc a (-c), add_comm (-d) (-c), ← add_assoc b (-c), add_comm b (-c), add_assoc (-c)]

theorem L2 {A : Type} [AddCommGroup A] (x y z : A) : (x - y) + (y - z) = x - z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y),
    neg_add_cancel, zero_add]

theorem negsub {A : Type} [AddCommGroup A] (a b : A) : -(a - b) = b - a :=
  neg_eq_of_add_eq_zero_right (by rw [L2, sub_self])

theorem L4 {A : Type} [AddCommGroup A] {a b c d : A} (h : a - b = c - d) : b - d = a - c :=
  calc b - d = (b - c) + (c - d) := (L2 b c d).symm
    _ = (c - d) + (b - c) := add_comm _ _
    _ = (a - b) + (b - c) := by rw [h]
    _ = a - c := L2 a b c

theorem L5 {A : Type} [AddCommGroup A] (a k : A) : (a + k) - a = k := by
  rw [sub_eq_add_neg, add_comm a k, add_assoc, add_neg_cancel, add_zero]

theorem act_neg' {G M : Type} [Group G] [AddCommGroup M] (GM : GaloisModule G M) (g : G) (x : M) :
    GM.act g (-x) = -GM.act g x := fneg (GM.act g) (GM.act_add g) x

theorem act_sub' {G M : Type} [Group G] [AddCommGroup M] (GM : GaloisModule G M) (g : G) (x y : M) :
    GM.act g (x - y) = GM.act g x - GM.act g y := fsub (GM.act g) (GM.act_add g) x y

theorem act_inv_act {G M : Type} [Group G] [AddCommGroup M] (GM : GaloisModule G M) (g : G) (x : M) :
    GM.act g (GM.act g⁻¹ x) = x := by
  rw [← GM.act_mul, mul_inv_cancel, GM.act_one]

theorem act_act_inv {G M : Type} [Group G] [AddCommGroup M] (GM : GaloisModule G M) (g : G) (x : M) :
    GM.act g⁻¹ (GM.act g x) = x := by
  rw [← GM.act_mul, inv_mul_cancel, GM.act_one]

theorem hom_sub {G : Type} [Group G] {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {GM : GaloisModule G M} {GN : GaloisModule G N} (f : GaloisHom GM GN) (x y : M) :
    f.toFun (x - y) = f.toFun x - f.toFun y := fsub f.toFun f.map_add x y

theorem hom_neg {G : Type} [Group G] {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {GM : GaloisModule G M} {GN : GaloisModule G N} (f : GaloisHom GM GN) (x : M) :
    f.toFun (-x) = -f.toFun x := fneg f.toFun f.map_add x

theorem addMap_ext {Q K : Type} [AddCommGroup Q] [AddCommGroup K] (f g : AddMap Q K)
    (h : ∀ q, f.toFun q = g.toFun q) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have e : f = g := funext h
  subst e
  rfl

theorem part1 {G : Type} [Group G] {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
    (S : GaloisSES GK GE GQ) (σ : AbelianSection S) :
    ∃ c : G → AddMap Q K, IsCocycle (homGaloisModule GQ GK) c ∧
      (IsGaloisSplit S ↔ IsCoboundary (homGaloisModule GQ GK) c) := by
  have pre : ∀ e : E, S.proj.toFun e = 0 → ∃ k, S.inj.toFun k = e :=
    fun e h => (S.exact_im_ker e).mp h
  let d : G → Q → E := fun g q => GE.act g (σ.sec (GQ.act g⁻¹ q)) - σ.sec q
  have hd : ∀ g q, S.proj.toFun (d g q) = 0 := by
    intro g q
    simp only [d, hom_sub, S.proj.map_act, σ.proj_sec, act_inv_act, sub_self]
  let cf : G → Q → K := fun g q => Classical.choose (pre _ (hd g q))
  have hcf : ∀ g q, S.inj.toFun (cf g q) = d g q :=
    fun g q => Classical.choose_spec (pre _ (hd g q))
  have inj_eq : ∀ a b : K, S.inj.toFun a = S.inj.toFun b → a = b := S.inj_injective
  have cadd : ∀ g x y, cf g (x + y) = cf g x + cf g y := by
    intro g x y
    apply inj_eq
    rw [S.inj.map_add, hcf, hcf, hcf]
    simp only [d, GQ.act_add, σ.sec_add, GE.act_add]
    exact L1 _ _ _ _
  let c : G → AddMap Q K := fun g => ⟨cf g, cadd g⟩
  refine ⟨c, ?_, ?_⟩
  · intro g h
    apply addMap_ext
    intro q
    apply inj_eq
    change S.inj.toFun (cf (g * h) q) =
      S.inj.toFun (GK.act g (cf h (GQ.act g⁻¹ q)) + cf g q)
    rw [S.inj.map_add, S.inj.map_act, hcf, hcf, hcf]
    simp only [d, act_sub', mul_inv_rev, GQ.act_mul, GE.act_mul]
    exact (L2 _ _ _).symm
  · constructor
    · rintro ⟨s, hs⟩
      have hd2 : ∀ q, S.proj.toFun (σ.sec q - s.toFun q) = 0 := by
        intro q
        rw [hom_sub, σ.proj_sec, hs, sub_self]
      let mf : Q → K := fun q => Classical.choose (pre _ (hd2 q))
      have hmf : ∀ q, S.inj.toFun (mf q) = σ.sec q - s.toFun q :=
        fun q => Classical.choose_spec (pre _ (hd2 q))
      have madd : ∀ x y, mf (x + y) = mf x + mf y := by
        intro x y
        apply inj_eq
        rw [S.inj.map_add, hmf, hmf, hmf, σ.sec_add, s.map_add]
        exact L1 _ _ _ _
      refine ⟨⟨mf, madd⟩, fun g => ?_⟩
      apply addMap_ext
      intro q
      apply inj_eq
      change S.inj.toFun (cf g q) = S.inj.toFun (GK.act g (mf (GQ.act g⁻¹ q)) + -mf q)
      rw [S.inj.map_add, hom_neg, S.inj.map_act, hcf, hmf, hmf, act_sub']
      have e := s.map_act g (GQ.act g⁻¹ q)
      rw [act_inv_act] at e
      rw [← e]
      simp only [d]
      rw [negsub, L2]
    · rintro ⟨m, hm⟩
      refine ⟨⟨fun q => σ.sec q - S.inj.toFun (m.toFun q), ?_, ?_⟩, ?_⟩
      · intro x y
        show σ.sec (x + y) - S.inj.toFun (m.toFun (x + y)) =
          (σ.sec x - S.inj.toFun (m.toFun x)) + (σ.sec y - S.inj.toFun (m.toFun y))
        rw [σ.sec_add, m.map_add, S.inj.map_add]
        exact L1 _ _ _ _
      · intro g x
        have h := congrArg (fun f : AddMap Q K => S.inj.toFun (f.toFun (GQ.act g x))) (hm g)
        change S.inj.toFun (cf g (GQ.act g x)) = S.inj.toFun
          (GK.act g (m.toFun (GQ.act g⁻¹ (GQ.act g x))) + -m.toFun (GQ.act g x)) at h
        rw [hcf, S.inj.map_add, hom_neg, S.inj.map_act, ← sub_eq_add_neg] at h
        simp only [d, act_act_inv] at h
        change σ.sec (GQ.act g x) - S.inj.toFun (m.toFun (GQ.act g x)) =
          GE.act g (σ.sec x - S.inj.toFun (m.toFun x))
        rw [act_sub']
        exact L4 h
      · intro q
        change S.proj.toFun (σ.sec q - S.inj.toFun (m.toFun q)) = q
        rw [hom_sub, σ.proj_sec, (S.exact_im_ker _).mpr ⟨_, rfl⟩, sub_eq_add_neg,
          neg_eq_of_add_eq_zero_right (add_zero (0 : Q)), add_zero]

theorem part2 {G : Type} [Group G] {E μ : Type} [AddCommGroup E] [AddCommGroup μ]
    {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
    (W : WeilPairingSystem GE Gμ) (k : Nat) (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j)) :
    @IsGaloisSplit G _ (Fin k → μ) (GenJacTotal μ E k) E (finFunGroup k μ)
      (@prodGroup (Fin k → μ) E (finFunGroup k μ) _) _ _ _ _ (genJacSES W k κ hκ) ↔
      ∀ j : Fin k, IsCoboundary GE (κ j) := by
  let i1 : AddCommGroup (Fin k → μ) := finFunGroup k μ
  let i2 : AddCommGroup (GenJacTotal μ E k) := @prodGroup (Fin k → μ) E (finFunGroup k μ) _
  let i3 : AddCommGroup ((Fin k → μ) × E) := @prodGroup (Fin k → μ) E (finFunGroup k μ) _
  constructor
  · rintro ⟨s, hs⟩ j
    have hs2 : ∀ x, (s.toFun x).2 = x := hs
    let f : AddMap E μ := ⟨fun x => (s.toFun x).1 j, fun x y => by rw [s.map_add]; rfl⟩
    obtain ⟨y, hy⟩ := W.nondeg_surj f
    refine ⟨-y, fun g => ?_⟩
    have key : y = GE.act g y + κ j g := by
      apply W.nondeg_inj
      intro z
      have e := congrArg (fun p => p.1 j) (s.map_act g (GE.act g⁻¹ z))
      change (s.toFun (GE.act g (GE.act g⁻¹ z))).1 j = Gμ.act g ((s.toFun (GE.act g⁻¹ z)).1 j)
        + W.pair (GE.act g (s.toFun (GE.act g⁻¹ z)).2) (κ j g) at e
      rw [hs2, act_inv_act] at e
      have e1 := hy z
      have e2 := hy (GE.act g⁻¹ z)
      change W.pair z y = (s.toFun z).1 j at e1
      change W.pair (GE.act g⁻¹ z) y = (s.toFun (GE.act g⁻¹ z)).1 j at e2
      rw [W.pair_add_right, e1, e, ← e2, W.pair_equiv, act_inv_act]
    have hk : κ j g = y - GE.act g y := by
      calc κ j g = (GE.act g y + κ j g) - GE.act g y := (L5 _ _).symm
        _ = y - GE.act g y := by rw [← key]
    rw [act_neg', hk, sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
  · intro h
    let m : Fin k → E := fun j => Classical.choose (h j)
    have hm : ∀ j g, κ j g = GE.act g (m j) - m j := fun j => Classical.choose_spec (h j)
    refine ⟨⟨fun x => (fun j => W.pair x (-(m j)), x), ?_, ?_⟩, fun q => rfl⟩
    · intro x y
      apply Prod.ext
      · funext j
        exact W.pair_add_left x y _
      · rfl
    · intro g x
      apply Prod.ext
      · funext j
        change W.pair (GE.act g x) (-(m j)) =
          Gμ.act g (W.pair x (-(m j))) + W.pair (GE.act g x) (κ j g)
        rw [W.pair_equiv, hm j g, ← W.pair_add_right, act_neg']
        congr 1
        rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
      · rfl

theorem natMul_zero' {A : Type} [AddCommGroup A] (n : Nat) : natMul n (0 : A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show natMul n 0 + 0 = 0
    rw [ih, add_zero]

theorem part3 (s : Nat) (T : Type) [AddCommGroup T] (M : Nat) (hM : 0 < M)
    (hT : ∀ t : T, natMul M t = 0) (p : (Fin s → Int) × T) :
    (∀ n : Nat, 0 < n → ∃ q : (Fin s → Int) × T,
          (∀ i, p.1 i = (n : Int) * q.1 i) ∧ p.2 = natMul n q.2) ↔
        (∀ i, p.1 i = 0) ∧ p.2 = 0 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨q, hq1, _⟩ := h ((p.1 i).natAbs + 1) (Nat.succ_pos _)
      have e := congrArg Int.natAbs (hq1 i)
      rw [Int.natAbs_mul] at e
      change (p.1 i).natAbs = ((p.1 i).natAbs + 1) * (q.1 i).natAbs at e
      rcases Nat.eq_zero_or_pos (q.1 i).natAbs with h0 | h0
      · rw [h0, Nat.mul_zero] at e
        exact Int.natAbs_eq_zero.mp e
      · have := Nat.le_mul_of_pos_right ((p.1 i).natAbs + 1) h0
        omega
    · obtain ⟨q, _, hq2⟩ := h M hM
      rw [hq2, hT]
  · rintro ⟨h1, h2⟩ n _
    refine ⟨(fun _ => 0, 0), fun i => ?_, ?_⟩
    · rw [h1 i]
      show (0 : Int) = (n : Int) * 0
      rw [Int.mul_zero]
    · rw [h2]
      exact (natMul_zero' n).symm

inductive Z2 where
  | o : Z2
  | i : Z2
deriving DecidableEq

def Z2.add : Z2 → Z2 → Z2
  | Z2.o, x => x
  | Z2.i, Z2.o => Z2.i
  | Z2.i, Z2.i => Z2.o

def Z2.and : Z2 → Z2 → Z2
  | Z2.o, _ => Z2.o
  | Z2.i, x => x

instance z2Zero : Zero Z2 := ⟨Z2.o⟩
instance z2Add : Add Z2 := ⟨Z2.add⟩
instance z2Neg : Neg Z2 := ⟨fun x => x⟩
instance z2One : One Z2 := ⟨Z2.o⟩
instance z2Mul : Mul Z2 := ⟨Z2.add⟩
instance z2Inv : Inv Z2 := ⟨fun x => x⟩

instance z2AddGroup : AddCommGroup Z2 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := fun _ _ => rfl

instance z2Group : Group Z2 where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

def pr (x y : Z2 × Z2) : Z2 := Z2.add (Z2.and x.1 y.2) (Z2.and x.2 y.1)

def trivE : GaloisModule Z2 (Z2 × Z2) :=
  ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def trivμ : GaloisModule Z2 Z2 :=
  ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def W2 : WeilPairingSystem trivE trivμ where
  pair := pr
  pair_add_left := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  pair_add_right := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  pair_alt := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  pair_equiv := fun _ _ _ => rfl
  nondeg_inj := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 := h (Z2.i, Z2.o)
    have h2 := h (Z2.o, Z2.i)
    revert h1 h2
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  nondeg_surj := by
    intro f
    refine ⟨(f.toFun (Z2.o, Z2.i), f.toFun (Z2.i, Z2.o)), ?_⟩
    have h0 := f.map_add (Z2.o, Z2.o) (Z2.o, Z2.o)
    have h11 := f.map_add (Z2.i, Z2.o) (Z2.o, Z2.i)
    change f.toFun (Z2.o, Z2.o) = f.toFun (Z2.o, Z2.o) + f.toFun (Z2.o, Z2.o) at h0
    change f.toFun (Z2.i, Z2.i) = f.toFun (Z2.i, Z2.o) + f.toFun (Z2.o, Z2.i) at h11
    rintro ⟨a, b⟩
    revert h0 h11
    cases a <;> cases b <;>
      generalize f.toFun (Z2.o, Z2.o) = w <;> generalize f.toFun (Z2.i, Z2.o) = x <;>
      generalize f.toFun (Z2.o, Z2.i) = y <;> generalize f.toFun (Z2.i, Z2.i) = z <;>
      cases w <;> cases x <;> cases y <;> cases z <;> decide

def κn : Fin 1 → Z2 → Z2 × Z2 := fun _ g => (g, Z2.o)
def κs : Fin 1 → Z2 → Z2 × Z2 := fun _ _ => (Z2.o, Z2.o)

theorem hn : ∀ j, IsCocycle trivE (κn j) := by
  intro j g h
  cases g <;> cases h <;> rfl

theorem hs : ∀ j, IsCocycle trivE (κs j) := by
  intro j g h
  rfl

end OMA.P_mo_263147

theorem OMA.solution : type_of% @OMA.S_mo_263147.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · refine ⟨OMA.P_mo_263147.Z2, inferInstance, OMA.P_mo_263147.Z2 × OMA.P_mo_263147.Z2,
      inferInstance, OMA.P_mo_263147.Z2, inferInstance, OMA.P_mo_263147.trivE,
      OMA.P_mo_263147.trivμ, OMA.P_mo_263147.W2, OMA.P_mo_263147.κn, OMA.P_mo_263147.κs,
      OMA.P_mo_263147.hn, OMA.P_mo_263147.hs, ?_, ?_⟩
    · rw [OMA.P_mo_263147.part2]
      intro h
      obtain ⟨m, hm⟩ := h 0
      have e := hm OMA.P_mo_263147.Z2.i
      change (OMA.P_mo_263147.Z2.i, OMA.P_mo_263147.Z2.o) = m - m at e
      rw [sub_self] at e
      exact absurd e (by decide)
    · rw [OMA.P_mo_263147.part2]
      intro j
      refine ⟨(OMA.P_mo_263147.Z2.o, OMA.P_mo_263147.Z2.o), fun g => ?_⟩
      exact (sub_self _).symm
  · intro G _ K E Q _ _ _ GK GE GQ S σ
    exact OMA.P_mo_263147.part1 S σ
  · intro G _ E μ _ _ GE Gμ W k κ hκ
    let i1 : AddCommGroup (Fin k → μ) := OMA.S_mo_263147.finFunGroup k μ
    let i2 : AddCommGroup ((Fin k → μ) × E) :=
      @OMA.S_mo_263147.prodGroup (Fin k → μ) E (OMA.S_mo_263147.finFunGroup k μ) _
    refine ⟨⟨⟨fun q => (fun _ => 0, q), fun a b => Prod.ext (funext fun _ => (add_zero 0).symm) rfl,
      fun q => rfl⟩⟩, ?_, OMA.P_mo_263147.part2 W k κ hκ⟩
    intro hk
    subst hk
    exact (OMA.P_mo_263147.part2 W 0 κ hκ).mpr (fun j => j.elim0)
  · intro s T _ M hM hT p
    exact OMA.P_mo_263147.part3 s T M hM hT p
