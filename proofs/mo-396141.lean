import OMAStatements.S_mo_396141
import Mathlib
namespace OMA.S_mo_396141
instance GMod.instAdd {G : GrpData} (M : GMod G) : Add M.Carrier := ⟨M.add⟩
instance GMod.instZero {G : GrpData} (M : GMod G) : Zero M.Carrier := ⟨M.zero⟩
instance GMod.instNeg {G : GrpData} (M : GMod G) : Neg M.Carrier := ⟨M.neg⟩
instance GMod.instACG {G : GrpData} (M : GMod G) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero a := (M.add_comm a M.zero).trans (M.zero_add a)
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

section
variable {G : GrpData} (M : GMod G)
@[simp] lemma GMod.add_eq (a b : M.Carrier) : M.add a b = a + b := rfl
@[simp] lemma GMod.neg_eq (a : M.Carrier) : M.neg a = -a := rfl
@[simp] lemma GMod.zero_eq : M.zero = (0 : M.Carrier) := rfl
@[simp] lemma GMod.sub_eq (a b : M.Carrier) : M.sub a b = a - b := by
  show M.add a (M.neg b) = a - b
  simp [sub_eq_add_neg]
lemma GMod.act_add' (g : G.Carrier) (a b : M.Carrier) : M.act g (a + b) = M.act g a + M.act g b :=
  M.act_add g a b
def GMod.actHom (g : G.Carrier) : M.Carrier →+ M.Carrier where
  toFun := M.act g
  map_zero' := by
    have h := M.act_add g 0 0
    simpa using h
  map_add' := M.act_add g
lemma GMod.act_zero (g : G.Carrier) : M.act g 0 = 0 := (GMod.actHom M g).map_zero
lemma GMod.act_neg (g : G.Carrier) (a : M.Carrier) : M.act g (-a) = - M.act g a :=
  (GMod.actHom M g).map_neg a
lemma GMod.act_sub (g : G.Carrier) (a b : M.Carrier) : M.act g (a - b) = M.act g a - M.act g b :=
  (GMod.actHom M g).map_sub a b
end

def GModHom.hom {G : GrpData} {A B : GMod G} (d : GModHom A B) : A.Carrier →+ B.Carrier where
  toFun := d.toFun
  map_zero' := by
    have h := d.map_add 0 0
    simpa using h
  map_add' := d.map_add
lemma GModHom.map_zero' {G : GrpData} {A B : GMod G} (d : GModHom A B) : d.toFun 0 = 0 := d.hom.map_zero
lemma GModHom.map_neg' {G : GrpData} {A B : GMod G} (d : GModHom A B) (a) : d.toFun (-a) = - d.toFun a := d.hom.map_neg a
lemma GModHom.map_sub' {G : GrpData} {A B : GMod G} (d : GModHom A B) (a b) : d.toFun (a - b) = d.toFun a - d.toFun b := d.hom.map_sub a b
lemma GModHom.map_add'' {G : GrpData} {A B : GMod G} (d : GModHom A B) (a b) : d.toFun (a + b) = d.toFun a + d.toFun b := d.map_add a b



theorem part1a {G : GrpData} (A B : GMod G) (d : GModHom A B) :
    IsShortExactCpx (oneMotiveInl d) (oneMotiveProj d) := by
  intro n
  rcases n with k | k
  · rcases k with _ | k
    · exact ⟨fun _ _ h => h, fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩, fun z => ⟨B.zero, rfl⟩⟩
    · exact ⟨fun _ _ _ => rfl, fun y => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩, fun z => ⟨(), rfl⟩⟩
  · rcases k with _ | k
    · exact ⟨fun _ _ _ => rfl, fun y => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩, fun z => ⟨z, rfl⟩⟩
    · exact ⟨fun _ _ _ => rfl, fun y => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩, fun z => ⟨(), rfl⟩⟩



def coneToMotive {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    CpxHom (mappingCone (deg0Map d)) (oneMotiveCpx d) where
  f
    | (-1 : Int) => ⟨fun p => p.1, fun _ _ => rfl, fun _ _ => rfl⟩
    | (0 : Int) => ⟨fun p => p.2, fun _ _ => rfl, fun _ _ => rfl⟩
    | _ => GModHom.zero _ _
  comm n x := by
    rcases n with k | k
    · rcases k with _ | k
      · rfl
      · rfl
    · rcases k with _ | _ | k
      · show d.toFun x.1 = B.add (d.toFun x.1) B.zero
        exact (add_zero (d.toFun x.1)).symm
      · show A.zero = A.neg A.zero
        exact neg_zero.symm
      · rfl

def motiveToCone {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    CpxHom (oneMotiveCpx d) (mappingCone (deg0Map d)) where
  f
    | (-1 : Int) => ⟨fun a => (a, ()), fun _ _ => rfl, fun _ _ => rfl⟩
    | (0 : Int) => ⟨fun b => ((), b), fun _ _ => rfl, fun _ _ => rfl⟩
    | _ => GModHom.zero _ _
  comm n x := by
    rcases n with k | k
    · rcases k with _ | k
      · rfl
      · rfl
    · rcases k with _ | _ | k
      · exact Prod.ext rfl (add_zero (d.toFun x))
      · exact Prod.ext neg_zero rfl
      · rfl


theorem part1 {G : GrpData} (A B : GMod G) (d : GModHom A B) :
    IsShortExactCpx (oneMotiveInl d) (oneMotiveProj d) ∧
      ∃ e : CpxIso (mappingCone (deg0Map d)) (oneMotiveCpx d),
        CpxHom.eqv (CpxHom.comp e.hom (coneInl (deg0Map d))) (oneMotiveInl d) ∧
        CpxHom.eqv (CpxHom.comp (oneMotiveProj d) e.hom) (coneProj (deg0Map d)) := by
  refine ⟨part1a A B d, ⟨⟨coneToMotive d, motiveToCone d, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro n x
    rcases n with k | k <;> rcases k with _ | k <;> rfl
  · intro n x
    rcases n with k | k <;> rcases k with _ | k <;> rfl
  · intro n x
    rcases n with k | k <;> rcases k with _ | k <;> rfl
  · intro n x
    rcases n with k | k <;> rcases k with _ | k <;> rfl

theorem quot_mk_eq {α : Type} {r : α → α → Prop} (hr : Equivalence r) {a b : α}
    (h : Quot.mk r a = Quot.mk r b) : r a b :=
  (Equivalence.eqvGen_iff hr).1 (Quot.eqvGen_exact h)

section coh
variable {G : GrpData} (M : GMod G)

theorem delta0_eq (m : M.Carrier) (g : G.Carrier) : delta0 M m g = M.act g m - m := by
  simp [delta0]

theorem delta1_eq (f : G.Carrier → M.Carrier) (g h : G.Carrier) :
    delta1 M f g h = M.act g (f h) - f (G.mul g h) + f g := by
  simp [delta1]

theorem delta2_eq (c : G.Carrier → G.Carrier → M.Carrier) (g h k : G.Carrier) :
    delta2 M c g h k = M.act g (c h k) - c (G.mul g h) k + c g (G.mul h k) - c g h := by
  simp [delta2]

theorem delta1_add (f f' : G.Carrier → M.Carrier) (g h : G.Carrier) :
    delta1 M (fun x => f x + f' x) g h = delta1 M f g h + delta1 M f' g h := by
  simp only [delta1_eq, GMod.act_add']
  abel

theorem delta1_neg (f : G.Carrier → M.Carrier) (g h : G.Carrier) :
    delta1 M (fun x => - f x) g h = - delta1 M f g h := by
  simp only [delta1_eq, GMod.act_neg]
  abel

theorem delta1_zero (g h : G.Carrier) :
    delta1 M (fun _ => (0 : M.Carrier)) g h = 0 := by
  simp only [delta1_eq, GMod.act_zero]
  abel

theorem z1rel_equiv : Equivalence (Z1Rel G M) where
  refl z := ⟨0, fun g => by simp [GMod.act_zero, delta0_eq]⟩
  symm := by
    rintro z1 z2 ⟨m, hm⟩
    refine ⟨-m, fun g => ?_⟩
    have := hm g
    simp only [GMod.sub_eq, delta0_eq] at this ⊢
    rw [GMod.act_neg]
    have h2 : z2.fn g - z1.fn g = -(z1.fn g - z2.fn g) := by abel
    rw [h2, this]; abel
  trans := by
    rintro z1 z2 z3 ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun g => ?_⟩
    have h1 := hm g
    have h2 := hm' g
    simp only [GMod.sub_eq, delta0_eq] at h1 h2 ⊢
    rw [GMod.act_add']
    have : z1.fn g - z3.fn g = (z1.fn g - z2.fn g) + (z2.fn g - z3.fn g) := by abel
    rw [this, h1, h2]; abel

theorem z2rel_equiv : Equivalence (Z2Rel G M) where
  refl z := ⟨fun _ => 0, fun g h => by
    have := delta1_zero M g h
    simp only [GMod.sub_eq]
    rw [this]; abel⟩
  symm := by
    rintro z1 z2 ⟨f, hf⟩
    refine ⟨fun x => - f x, fun g h => ?_⟩
    have := hf g h
    rw [delta1_neg, ← this]
    simp only [GMod.sub_eq]
    abel
  trans := by
    rintro z1 z2 z3 ⟨f, hf⟩ ⟨f', hf'⟩
    refine ⟨fun x => f x + f' x, fun g h => ?_⟩
    have h1 := hf g h
    have h2 := hf' g h
    rw [delta1_add, ← h1, ← h2]
    simp only [GMod.sub_eq]
    abel

end coh

section hyp
variable {G : GrpData} {A B : GMod G} (d : GModHom A B)

theorem delta1_map (f : G.Carrier → A.Carrier) (g h : G.Carrier) :
    d.toFun (delta1 A f g h) = delta1 B (fun x => d.toFun (f x)) g h := by
  simp only [delta1_eq, GModHom.map_add'', GModHom.map_sub', d.map_act]

theorem hyper_add (x y : HyperH1 d) :
    hyperProj d (HyperH1.add x y) = H2.add (hyperProj d x) (hyperProj d y) := by
  induction x using Quot.ind with
  | _ z1 =>
    induction y using Quot.ind with
    | _ z2 => rfl

theorem hyper_ker (x : HyperH1 d) :
    hyperProj d x = H2.zero G A ↔ ∃ b : H1 G B, hyperInl d b = x := by
  constructor
  · induction x using Quot.ind with
    | _ z =>
      intro h
      have h' : Z2Rel G A z.α (Z2.zero G A) := quot_mk_eq (z2rel_equiv A) h
      obtain ⟨a, ha⟩ := h'
      have ha' : ∀ g h, z.α.fn g h = delta1 A a g h := fun g h => by
        have := ha g h
        simpa [Z2.zero] using this
      have e1 : ∀ g h, delta1 B z.β g h + d.toFun (z.α.fn g h) = 0 := fun g h => z.compat g h
      have hcoc : ∀ g h, delta1 B (fun x => z.β x + d.toFun (a x)) g h = 0 := by
        intro g h
        rw [delta1_add, ← delta1_map, ← ha']
        exact e1 g h
      refine ⟨Quot.mk _ ⟨fun x => z.β x + d.toFun (a x), hcoc⟩, ?_⟩
      apply Quot.sound
      refine ⟨fun x => - a x, 0, fun g h => ?_, fun g => ?_⟩
      · rw [delta1_neg, ← ha']
        simp [Z2.zero]
      · simp [delta0_eq, GModHom.map_neg', GMod.act_zero]
  · rintro ⟨b, rfl⟩
    induction b using Quot.ind with
    | _ w => rfl

end hyp

section hyp2
variable {G : GrpData} {A B : GMod G} (d : GModHom A B)

theorem hyper_im (c : H2 G A) :
    H2.map d c = H2.zero G B ↔ ∃ x : HyperH1 d, hyperProj d x = c := by
  constructor
  · induction c using Quot.ind with
    | _ α =>
      intro h
      have h' : Z2Rel G B (Z2.map d α) (Z2.zero G B) := quot_mk_eq (z2rel_equiv B) h
      obtain ⟨f, hf⟩ := h'
      have hf' : ∀ g h, d.toFun (α.fn g h) = delta1 B f g h := fun g h => by
        have := hf g h
        simpa [Z2.zero, Z2.map] using this
      refine ⟨Quot.mk _ ⟨α, fun x => - f x, fun g h => ?_⟩, rfl⟩
      rw [delta1_neg, hf']
      simp
  · rintro ⟨x, rfl⟩
    induction x using Quot.ind with
    | _ z =>
      apply Quot.sound
      refine ⟨fun x => - z.β x, fun g h => ?_⟩
      have e1 : delta1 B z.β g h + d.toFun (z.α.fn g h) = 0 := z.compat g h
      rw [delta1_neg]
      simp only [Z2.map, Z2.zero, GMod.sub_eq, GMod.zero_eq, sub_zero]
      have : d.toFun (z.α.fn g h) = - delta1 B z.β g h := eq_neg_of_add_eq_zero_right e1
      exact this

theorem hyper_inj (hB : ∀ z : Z1 G B, IsB1 G B z) (x₁ x₂ : HyperH1 d)
    (h : hyperProj d x₁ = hyperProj d x₂) : x₁ = x₂ := by
  induction x₁ using Quot.ind with
  | _ z1 =>
    induction x₂ using Quot.ind with
    | _ z2 =>
      have h' : Z2Rel G A z1.α z2.α := quot_mk_eq (z2rel_equiv A) h
      obtain ⟨a, ha⟩ := h'
      have ha' : ∀ g h, z1.α.fn g h - z2.α.fn g h = delta1 A a g h := fun g h => by
        simpa using ha g h
      have e1 : ∀ g h, delta1 B z1.β g h + d.toFun (z1.α.fn g h) = 0 := fun g h => z1.compat g h
      have e2 : ∀ g h, delta1 B z2.β g h + d.toFun (z2.α.fn g h) = 0 := fun g h => z2.compat g h
      have hcoc : ∀ g h, delta1 B (fun x => z1.β x - z2.β x + d.toFun (a x)) g h = 0 := by
        intro g h
        have s : (fun x => z1.β x - z2.β x + d.toFun (a x)) =
            fun x => (z1.β x + - z2.β x) + d.toFun (a x) := by
          funext x; rw [sub_eq_add_neg]
        rw [s, delta1_add, delta1_add, delta1_neg, ← delta1_map, ← ha']
        have := e1 g h
        have := e2 g h
        rw [GModHom.map_sub']
        have e3 : delta1 B z1.β g h = - d.toFun (z1.α.fn g h) := eq_neg_of_add_eq_zero_left (e1 g h)
        have e4 : delta1 B z2.β g h = - d.toFun (z2.α.fn g h) := eq_neg_of_add_eq_zero_left (e2 g h)
        rw [e3, e4]; abel
      obtain ⟨m, hm⟩ := hB ⟨fun x => z1.β x - z2.β x + d.toFun (a x), hcoc⟩
      apply Quot.sound
      refine ⟨a, m, ha', fun g => ?_⟩
      have := hm g
      simp only [GMod.sub_eq]
      rw [delta0_eq] at this ⊢
      have t : z1.β g - z2.β g = (z1.β g - z2.β g + d.toFun (a g)) - d.toFun (a g) := by abel
      rw [t]
      exact congrArg (fun y => y - d.toFun (a g)) this

end hyp2

theorem sol_aux {M : Type} [AddCommGroup M] {a b c : M} (h : a - b + c = 0) : b = a + c := by
  have : b - (a + c) = -(a - b + c) := by abel
  rw [h, neg_zero] at this
  exact sub_eq_zero.1 this

section shap
variable {G : GrpData} (H : Subgrp G) (N : GMod H.toGrp)

theorem coind_cocycle (F : Z1 G (coindMod H N)) (g1 g2 y : G.Carrier) :
    (F.fn g2).1 (G.mul y g1) - (F.fn (G.mul g1 g2)).1 y + (F.fn g1).1 y = 0 := by
  have h0 := F.cocycle g1 g2
  rw [delta1_eq] at h0
  exact congrArg (fun φ => φ.1 y) h0

theorem coind_key (F : Z1 G (coindMod H N)) (g y : G.Carrier) :
    (F.fn (G.mul y g)).1 G.one = (F.fn g).1 y + (F.fn y).1 G.one := by
  have k1 := coind_cocycle H N F y g G.one
  rw [G.one_mul] at k1
  exact sol_aux k1

theorem coind_h (F : Z1 G (coindMod H N)) (x : G.Carrier) (h : H.toGrp.Carrier) :
    (F.fn x).1 (Subgrp.val h) = N.act h ((F.fn x).1 G.one) := by
  have := (F.fn x).2 h G.one
  rw [G.mul_one] at this
  exact this

theorem shapiro_inj (x₁ x₂ : H1 G (coindMod H N))
    (h : shapiroH1 H N x₁ = shapiroH1 H N x₂) : x₁ = x₂ := by
  induction x₁ using Quot.ind with
  | _ F1 =>
    induction x₂ using Quot.ind with
    | _ F2 =>
      have h' := quot_mk_eq (z1rel_equiv N) h
      obtain ⟨m, hm⟩ := h'
      have hm' : ∀ h : H.toGrp.Carrier, (F1.fn (Subgrp.val h)).1 G.one - (F2.fn (Subgrp.val h)).1 G.one
          = N.act h m - m := fun h => by simpa [delta0_eq] using hm h
      let ψ : G.Carrier → N.Carrier := fun x => (F1.fn x).1 G.one - (F2.fn x).1 G.one
      have key : ∀ g y, ψ (G.mul y g) = (F1.fn g).1 y - (F2.fn g).1 y + ψ y := by
        intro g y
        show (F1.fn (G.mul y g)).1 G.one - (F2.fn (G.mul y g)).1 G.one = _
        rw [coind_key H N F1, coind_key H N F2]
        show _ = _ + ((F1.fn y).1 G.one - (F2.fn y).1 G.one)
        abel
      have mem : ∀ (h : H.toGrp.Carrier) (x : G.Carrier),
          (ψ (G.mul (Subgrp.val h) x) + m) = N.act h (ψ x + m) := by
        intro h x
        rw [key, coind_h H N F1 x h, coind_h H N F2 x h, GMod.act_add']
        have e := hm' h
        have e2 : ψ (Subgrp.val h) = N.act h m - m := e
        rw [e2]
        have : N.act h ((F1.fn x).1 G.one) - N.act h ((F2.fn x).1 G.one) = N.act h (ψ x) := by
          show _ = N.act h ((F1.fn x).1 G.one - (F2.fn x).1 G.one)
          rw [GMod.act_sub]
        rw [← this]
        abel
      apply Quot.sound
      refine ⟨⟨fun x => ψ x + m, mem⟩, fun g => ?_⟩
      apply Subtype.ext
      funext y
      change (F1.fn g).1 y - (F2.fn g).1 y = (ψ (G.mul y g) + m) - (ψ y + m)
      rw [key]
      abel

end shap

theorem int_hom_pow {K : GrpData} (f : K.Carrier → Int)
    (hf : ∀ g h, f (K.mul g h) = f h + f g) (g : K.Carrier) (n : Nat) :
    f (K.pow g n) = (n : Int) * f g := by
  induction n with
  | zero =>
    have h := hf K.one K.one
    rw [K.mul_one] at h
    show f K.one = _
    simp only [Nat.cast_zero, zero_mul]
    omega
  | succ n ih =>
    show f (K.mul (K.pow g n) g) = _
    rw [hf, ih]
    push_cast
    ring

theorem h1_int_torsion {K : GrpData} (hK : IsTorsion K) (z : Z1 K (intTrivMod K)) :
    IsB1 K (intTrivMod K) z := by
  let f : K.Carrier → Int := z.fn
  have hf : ∀ g h, f (K.mul g h) = f h + f g := by
    intro g h
    have h0 := z.cocycle g h
    rw [delta1_eq] at h0
    have h1 : f h - f (K.mul g h) + f g = 0 := h0
    omega
  refine ⟨0, fun g => ?_⟩
  obtain ⟨n, hn, hg⟩ := hK g
  have h1 := int_hom_pow f hf g n
  rw [hg] at h1
  have h0 : f K.one = 0 := by
    have h := hf K.one K.one
    rw [K.mul_one] at h
    omega
  rw [h0] at h1
  have : f g = 0 := by
    have : (n : Int) * f g = 0 := h1.symm
    rcases mul_eq_zero.1 this with h | h
    · omega
    · exact h
  have e : z.fn g = 0 := this
  rw [e, delta0_eq]
  simp [GMod.act_zero]

section shap2
variable {G : GrpData} (H : Subgrp G) (N : GMod H.toGrp)

def shapiroZ (F : Z1 G (coindMod H N)) : Z1 H.toGrp N where
  fn := fun h => (F.fn (Subgrp.val h)).1 G.one
  cocycle := fun h₁ h₂ => by
    have hc := congrArg (fun φ => φ.1 G.one) (F.cocycle (Subgrp.val h₁) (Subgrp.val h₂))
    change N.add (N.add (N.act h₁ ((F.fn (Subgrp.val h₂)).1 G.one))
        (N.neg ((F.fn (G.mul (Subgrp.val h₁) (Subgrp.val h₂))).1 G.one)))
        ((F.fn (Subgrp.val h₁)).1 G.one) = N.zero
    have heq : N.act h₁ ((F.fn (Subgrp.val h₂)).1 G.one) =
        (F.fn (Subgrp.val h₂)).1 (G.mul G.one (Subgrp.val h₁)) := by
      rw [G.one_mul, ← (F.fn (Subgrp.val h₂)).2 h₁ G.one, G.mul_one]
    rw [heq]
    exact hc

def zeroZ1 (G : GrpData) (M : GMod G) : Z1 G M where
  fn := fun _ => 0
  cocycle := fun g h => by
    have := delta1_zero M g h
    exact this

theorem coind_vanish (hH : IsTorsion H.toGrp) (z : Z1 G (coindMod H (intTrivMod H.toGrp))) :
    IsB1 G (coindMod H (intTrivMod H.toGrp)) z := by
  have hb := h1_int_torsion hH (shapiroZ H (intTrivMod H.toGrp) z)
  obtain ⟨m, hm⟩ := hb
  have hs : shapiroH1 H (intTrivMod H.toGrp) (Quot.mk _ z) =
      shapiroH1 H (intTrivMod H.toGrp) (Quot.mk _ (zeroZ1 G _)) := by
    apply Quot.sound
    refine ⟨m, fun h => ?_⟩
    have := hm h
    change (z.fn (Subgrp.val h)).1 G.one - 0 = _
    rw [sub_zero]
    exact this
  have := quot_mk_eq (z1rel_equiv _) (shapiro_inj H _ _ _ hs)
  obtain ⟨m', hm'⟩ := this
  refine ⟨m', fun g => ?_⟩
  have := hm' g
  have e : (zeroZ1 G (coindMod H (intTrivMod H.toGrp))).fn g = 0 := rfl
  rw [e, GMod.sub_eq, sub_zero] at this
  exact this

theorem pi_vanish {I : Type} (M : I → GMod G) (hM : ∀ i, ∀ z : Z1 G (M i), IsB1 G (M i) z)
    (z : Z1 G (piMod M)) : IsB1 G (piMod M) z := by
  let zi : ∀ i, Z1 G (M i) := fun i =>
    ⟨fun g => z.fn g i, fun g h => congrFun (z.cocycle g h) i⟩
  refine ⟨fun i => (hM i (zi i)).choose, fun g => funext fun i => ?_⟩
  exact (hM i (zi i)).choose_spec g

end shap2

def mkReg (φ : Bool → Int) : z2RegPerm.Carrier :=
  ⟨φ, fun h g => by
    have e : (Subgrp.val h) = false := h.2
    show φ (Bool.xor (Subgrp.val h) g) = φ g
    rw [e]; cases g <;> rfl⟩

theorem part4a : ∃ y : z2RegPerm.Carrier, ∀ x : (intTrivMod z2Grp).Carrier, z2DiagMap.toFun x ≠ y := by
  refine ⟨mkReg (fun b => if b then 1 else 0), fun x hx => ?_⟩
  have h0 := congrFun (congrArg Subtype.val hx) false
  have h1 := congrFun (congrArg Subtype.val hx) true
  have h0' : (show Int from x) = 0 := h0
  have h1' : (show Int from x) = 1 := h1
  omega

def alpha4 : Z2 z2Grp (intTrivMod z2Grp) where
  fn g h := if g && h then (1 : Int) else 0
  cocycle g h k := by cases g <;> cases h <;> cases k <;> rfl

def beta4 (g : Bool) : z2RegPerm.Carrier :=
  mkReg (fun x => if g then (if x then (-1 : Int) else 0) else 0)

def hz4 : HyperZ1 z2DiagMap where
  α := alpha4
  β := beta4
  compat g h := by
    apply Subtype.ext
    funext x
    cases g <;> cases h <;> cases x <;> rfl

theorem alpha4_ne : (Quot.mk _ alpha4 : H2 z2Grp (intTrivMod z2Grp)) ≠ H2.zero z2Grp (intTrivMod z2Grp) := by
  intro h
  obtain ⟨f, hf⟩ := quot_mk_eq (z2rel_equiv _) h
  have h1 : (1 : Int) - 0 = f true - f false + f true := hf true true
  have h2 : (0 : Int) - 0 = f false - f false + f false := hf false false
  omega

theorem part4b : ∃ x : HyperH1 z2DiagMap,
        x ≠ HyperH1.zero z2DiagMap ∧
        hyperProj z2DiagMap x ≠ H2.zero z2Grp (intTrivMod z2Grp) ∧
        H2.map z2DiagMap (hyperProj z2DiagMap x) = H2.zero z2Grp z2RegPerm := by
  refine ⟨Quot.mk _ hz4, ?_, alpha4_ne, (hyper_im z2DiagMap _).2 ⟨_, rfl⟩⟩
  intro hx
  apply alpha4_ne
  have := congrArg (hyperProj z2DiagMap) hx
  exact this

def sgn4 : HyperZ1 (GModHom.zero (zeroMod z2Grp) z2SignMod) where
  α := Z2.zero z2Grp (zeroMod z2Grp)
  β g := (if (show Bool from g) = true then 1 else 0 : Int)
  compat g h := by cases g <;> cases h <;> rfl

theorem part4c : ∃ x : HyperH1 (GModHom.zero (zeroMod z2Grp) z2SignMod),
        x ≠ HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod) ∧
        hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod) x =
          hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod)
            (HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod)) := by
  refine ⟨Quot.mk _ sgn4, ?_, rfl⟩
  intro hx
  let Φ : HyperZ1 (GModHom.zero (zeroMod z2Grp) z2SignMod) → Int := fun z => (show Int from z.β true) % 2
  have hΦ : ∀ a b, HyperZ1Rel (GModHom.zero (zeroMod z2Grp) z2SignMod) a b → Φ a = Φ b := by
    rintro a b ⟨a1, b0, _, hβ⟩
    have h := hβ true
    have h' : (show Int from a.β true) - (show Int from b.β true) = ((-(show Int from b0)) - (show Int from b0)) - 0 := h
    show (show Int from a.β true) % 2 = (show Int from b.β true) % 2
    omega
  have := congrArg (Quot.lift Φ hΦ) hx
  have h2 : (1 : Int) % 2 = (0 : Int) % 2 := this
  omega

theorem main_proof : type_of% @OMA.S_mo_396141.main := by
  refine ⟨fun G A B d => part1 A B d, fun G A B d => ?_, ?_, ?_⟩
  · exact ⟨hyper_add d, hyper_ker d, hyper_im d, fun hB => ⟨hyper_inj d hB, fun c hc => (hyper_im d c).1 hc⟩⟩
  · refine ⟨fun G H N x₁ x₂ h => shapiro_inj H N x₁ x₂ h, fun G H hH => ⟨h1_int_torsion hH, coind_vanish H hH⟩, ?_⟩
    intro G I H hH A d
    have hv : ∀ z : Z1 G (permProdMod H), IsB1 G (permProdMod H) z :=
      pi_vanish _ (fun i => coind_vanish (H i) (hH i))
    exact ⟨hyper_inj d hv, fun c hc => (hyper_im d c).1 hc⟩
  · exact ⟨part4a, part4b, part4c⟩

end OMA.S_mo_396141

theorem OMA.solution : type_of% @OMA.S_mo_396141.main := OMA.S_mo_396141.main_proof
