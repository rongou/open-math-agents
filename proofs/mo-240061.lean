import OMAStatements.S_mo_240061
import Mathlib

-- Problem: mo-240061
-- Upstream: https://mathoverflow.net/questions/240061
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_240061
open OMA.S_mo_240061

abbrev groupE (E : MinimalAInfAlg) : AddCommGroup E.A := by
  letI : Add E.A := ⟨E.add⟩
  letI : Zero E.A := ⟨E.zero⟩
  letI : Neg E.A := ⟨E.neg⟩
  exact { AddGroup.ofLeftAxioms E.add_assoc E.zero_add
      (fun x => (E.add_comm _ _).trans (E.add_neg x)) with
    add_comm := E.add_comm }

abbrev ringE (E : MinimalAInfAlg) : Ring E.A := by
  letI := groupE E
  have hzL (x : E.A) : E.m2 E.zero x = E.zero := by
    have h := E.m2_add_left E.zero E.zero x
    rw [E.zero_add] at h
    change E.m2 E.zero x = E.m2 E.zero x + E.m2 E.zero x at h
    have := congrArg (fun a : E.A => - E.m2 E.zero x + a) h
    change E.m2 E.zero x = (0 : E.A)
    simpa [← add_assoc] using this.symm
  have hzR (x : E.A) : E.m2 x E.zero = E.zero := by
    have h := E.m2_add_right x E.zero E.zero
    rw [E.zero_add] at h
    change E.m2 x E.zero = E.m2 x E.zero + E.m2 x E.zero at h
    have := congrArg (fun a : E.A => - E.m2 x E.zero + a) h
    change E.m2 x E.zero = (0 : E.A)
    simpa [← add_assoc] using this.symm
  exact { groupE E with
    mul := E.m2
    one := E.one
    mul_assoc := E.m2_assoc
    one_mul := E.m2_one_left
    mul_one := E.m2_one_right
    left_distrib := E.m2_add_right
    right_distrib := E.m2_add_left
    zero_mul := hzL
    mul_zero := hzR }

end OMA.Aux_mo_240061

namespace OMA.Aux_mo_240061
open OMA.S_mo_240061

theorem cocycle (E : MinimalAInfAlg) (g : DegNeg1Map E) (p q : Nat) (a b c d : E.A) :
      E.add (E.m2 (deltaHH E g p a b c) d) (signAct E.neg p (E.m2 a (deltaHH E g q b c d))) =
      E.add (E.add (deltaHH E g (p + q) (E.m2 a b) c d)
                   (E.neg (deltaHH E g p a (E.m2 b c) d)))
            (deltaHH E g p a b (E.m2 c d)) := by
  let := ringE E
  let G := g.toFun
  have h1 : (p + q) % 2 = 0 ↔ (p % 2 = 0 ↔ q % 2 = 0) := by omega
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  all_goals
    simp only [deltaHH, MinimalAInfAlg.sub, signAct, hp, hq, h1, iff_self, iff_true,
      iff_false, not_true_eq_false, if_true, if_false]
    first
    | change ((a * G b c - G (a*b) c + G a (b*c) - G a b * c) * d +
        a * (b * G c d - G (b*c) d + G b (c*d) - G b c*d)) =
        ((a*b)*G c d - G ((a*b)*c) d + G (a*b) (c*d) - G (a*b) c*d) -
        (a*G (b*c) d - G (a*(b*c)) d + G a ((b*c)*d) - G a (b*c)*d) +
        (a*G b (c*d) - G (a*b) (c*d) + G a (b*(c*d)) - G a b*(c*d))
    | change ((a * G b c - G (a*b) c + G a (b*c) - G a b * c) * d +
        a * (-(b * G c d) - G (b*c) d + G b (c*d) - G b c*d)) =
        (-( (a*b)*G c d) - G ((a*b)*c) d + G (a*b) (c*d) - G (a*b) c*d) -
        (a*G (b*c) d - G (a*(b*c)) d + G a ((b*c)*d) - G a (b*c)*d) +
        (a*G b (c*d) - G (a*b) (c*d) + G a (b*(c*d)) - G a b*(c*d))
    | change ((-(a * G b c) - G (a*b) c + G a (b*c) - G a b * c) * d -
        a * (b * G c d - G (b*c) d + G b (c*d) - G b c*d)) =
        (-((a*b)*G c d) - G ((a*b)*c) d + G (a*b) (c*d) - G (a*b) c*d) -
        (-(a*G (b*c) d) - G (a*(b*c)) d + G a ((b*c)*d) - G a (b*c)*d) +
        (-(a*G b (c*d)) - G (a*b) (c*d) + G a (b*(c*d)) - G a b*(c*d))
    | change ((-(a * G b c) - G (a*b) c + G a (b*c) - G a b * c) * d -
        a * (-(b * G c d) - G (b*c) d + G b (c*d) - G b c*d)) =
        ((a*b)*G c d - G ((a*b)*c) d + G (a*b) (c*d) - G (a*b) c*d) -
        (-(a*G (b*c) d) - G (a*(b*c)) d + G a ((b*c)*d) - G a (b*c)*d) +
        (-(a*G b (c*d)) - G (a*b) (c*d) + G a (b*(c*d)) - G a b*(c*d))
    simp only [mul_assoc]
    noncomm_ring

end OMA.Aux_mo_240061

namespace OMA.Aux_mo_240061
open OMA.S_mo_240061

def erased (E : MinimalAInfAlg) : MinimalAInfAlg := by
  letI := ringE E
  exact { E with
    m3 := fun _ _ _ => E.zero
    m3_add_1 := fun _ _ _ _ => (E.zero_add _).symm
    m3_add_2 := fun _ _ _ _ => (E.zero_add _).symm
    m3_add_3 := fun _ _ _ _ => (E.zero_add _).symm
    m3_one_1 := fun _ _ => rfl
    m3_one_2 := fun _ _ => rfl
    m3_one_3 := fun _ _ => rfl
    m3_hom := fun _ _ _ _ _ _ _ _ _ _ => E.hom_zero _
    m3_deg0 := fun _ _ _ _ _ _ => rfl
    stasheff4 := by
      intro p a b c d _
      change (0 : E.A) * d + signAct (fun x => -x) p (a*0) =
        0 + -0 + 0
      simp [signAct]
    stasheff5 := by
      intro p q a b c d e _ _
      change (0 : E.A) + signAct (fun x => -x) p 0 +
        signAct (fun x => -x) (p+q) 0 = 0
      simp [signAct] }

theorem formal_iff (E : MinimalAInfAlg) :
    IsFormal E ↔
        ∃ g : DegNeg1Map E, ∀ p : Nat, ∀ a b c : E.A,
          E.isHom p a → E.m3 a b c = deltaHH E g p a b c := by
  constructor
  · rintro ⟨B, hB, ⟨f⟩⟩
    let := ringE E
    let := ringE B
    let F : E.A ≃+ B.A := { f.f1 with map_add' := f.f1_add }
    let g : DegNeg1Map E := {
      toFun := fun a b => F.symm (f.f2 a b)
      map_add_left := by
        intro a b c
        change F.symm (f.f2 (a+b) c) = F.symm (f.f2 a c) + F.symm (f.f2 b c)
        have h : f.f2 (a+b) c = f.f2 a c + f.f2 b c := f.f2_add_left a b c
        rw [h, map_add]
      map_add_right := by
        intro a b c
        change F.symm (f.f2 a (b+c)) = F.symm (f.f2 a b) + F.symm (f.f2 a c)
        have h : f.f2 a (b+c) = f.f2 a b + f.f2 a c := f.f2_add_right a b c
        rw [h, map_add]
      map_hom := fun p q a b ha hb h => f.f1_inv_hom _ _ (f.f2_hom p q a b ha hb h)
      map_deg0 := by
        intro a b ha hb
        change F.symm (f.f2 a b) = 0
        rw [f.f2_deg0 a b ha hb]
        exact map_zero F.symm }
    refine ⟨g, ?_⟩
    intro p a b c ha
    have hm : ∀ x y : E.A, F (x*y) = F x * F y := f.map_m2
    apply F.injective
    have h := f.map_m3 p a b c ha
    rw [hB] at h
    change F (E.m3 a b c) + f.f2 (a*b) c - f.f2 a (b*c) =
      0 + signAct (fun x => -x) p (F a * f.f2 b c) - f.f2 a b * F c at h
    change F (E.m3 a b c) = F (signAct (fun x => -x) p (a * F.symm (f.f2 b c)) -
      F.symm (f.f2 (a*b) c) + F.symm (f.f2 a (b*c)) - F.symm (f.f2 a b) * c)
    by_cases hp : p % 2 = 0 <;>
      simp only [signAct, hp, if_true, if_false, map_sub, map_add, map_neg, hm, AddEquiv.apply_symm_apply,
        zero_add] at h ⊢ <;>
      (linear_combination (norm := abel) h)
  · rintro ⟨g, hg⟩
    let := ringE E
    refine ⟨erased E, fun _ _ _ => rfl, ⟨?_⟩⟩
    exact {
      f1 := Equiv.refl _
      f2 := g.toFun
      f1_add := fun _ _ => rfl
      f1_hom := fun _ _ h => h
      f1_inv_hom := fun _ _ h => h
      f2_add_left := g.map_add_left
      f2_add_right := g.map_add_right
      f2_hom := g.map_hom
      f2_deg0 := g.map_deg0
      map_m2 := fun _ _ => rfl
      map_m3 := by
        intro p a b c ha
        change E.m3 a b c + g.toFun (a*b) c - g.toFun a (b*c) =
          0 + signAct (fun x => -x) p (a*g.toFun b c) - g.toFun a b*c
        rw [hg p a b c ha]
        change (signAct (fun x => -x) p (a*g.toFun b c) - g.toFun (a*b) c +
          g.toFun a (b*c) - g.toFun a b*c) + g.toFun (a*b) c - g.toFun a (b*c) = _
        abel }

end OMA.Aux_mo_240061

namespace OMA.Aux_mo_240061
open OMA.S_mo_240061

abbrev V := ℤ × ℤ × ℤ × ℤ × ℤ

def unitV : V := (1,0,0,0,0)
def epsV : V := (0,1,0,0,0)
def xV : V := (0,0,1,0,0)
def yV : V := (0,0,0,1,0)
def zV : V := (0,0,0,0,1)

def mulV (a b : V) : V :=
  (a.1*b.1, a.1*b.2.1+a.2.1*b.1, a.1*b.2.2.1+a.2.2.1*b.1,
    a.1*b.2.2.2.1+a.2.2.2.1*b.1, a.1*b.2.2.2.2+a.2.2.2.2*b.1)

def triV (a b c : V) : V := (0,0,0,0,a.2.1*b.2.2.1*c.2.2.2.1)

def homV (p : Nat) (a : V) : Prop :=
  (p ≠ 0 → a.1 = 0) ∧ (p ≠ 0 → a.2.1 = 0) ∧
  (p ≠ 1 → a.2.2.1 = 0) ∧ (p ≠ 3 → a.2.2.2.1 = 0) ∧
  (p ≠ 3 → a.2.2.2.2 = 0)

theorem homV_add (p : Nat) (a b : V) (ha : homV p a) (hb : homV p b) : homV p (a+b) := by
  rcases ha with ⟨ha0,hae,hax,hay,haz⟩
  rcases hb with ⟨hb0,hbe,hbx,hby,hbz⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> simp_all

theorem homV_neg (p : Nat) (a : V) (ha : homV p a) : homV p (-a) := by
  rcases ha with ⟨ha0,hae,hax,hay,haz⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> simp_all

theorem homV_mul (p q : Nat) (a b : V) (ha : homV p a) (hb : homV q b) : homV (p+q) (mulV a b) := by
  rcases ha with ⟨ha0,hae,hax,hay,haz⟩
  rcases hb with ⟨hb0,hbe,hbx,hby,hbz⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> simp only [mulV]
  all_goals
    by_cases hp : p = 0 <;> by_cases hq : q = 0
    all_goals
      first
      | omega
      | simp_all

theorem homV_tri (p q r : Nat) (a b c : V) (ha : homV p a) (hb : homV q b) (hc : homV r c) :
    homV (p+q+r-1) (triV a b c) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro h
  change a.2.1 * b.2.2.1 * c.2.2.2.1 = 0
  by_cases hp : p = 0
  · by_cases hq : q = 1
    · have hr : r ≠ 3 := by omega
      rw [hc.2.2.2.1 hr, mul_zero]
    · rw [hb.2.2.1 hq, mul_zero, zero_mul]
  · rw [ha.2.1 hp, zero_mul, zero_mul]

theorem stasheffV4 (p : Nat) (a b c d : V) (ha : homV p a) :
    mulV (triV a b c) d + signAct Neg.neg p (mulV a (triV b c d)) =
    triV (mulV a b) c d + -triV a (mulV b c) d + triV a b (mulV c d) := by
  by_cases hp : p % 2 = 0
  · simp only [signAct, hp, if_true]
    ext <;> simp [mulV, triV] ; ring
  · have hz : a.1 = 0 := ha.1 (by omega)
    simp only [signAct, hp, if_false]
    ext <;> simp [mulV, triV, hz] ; ring

theorem stasheffV5 (p q : Nat) (a b c d e : V) :
    triV (triV a b c) d e + signAct Neg.neg p (triV a (triV b c d) e) +
      signAct Neg.neg (p+q) (triV a b (triV c d e)) = 0 := by
  simp [triV, signAct]

abbrev counter : MinimalAInfAlg where
  A := V
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  one := unitV
  isHom := homV
  m2 := mulV
  m3 := triV
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  hom_zero := by intro n; simp [homV]
  hom_add := homV_add
  hom_neg := homV_neg
  hom_one := by simp [homV, unitV]
  m2_add_left := by intro a b c; ext <;> simp [mulV] <;> ring
  m2_add_right := by intro a b c; ext <;> simp [mulV] <;> ring
  m2_assoc := by intro a b c; ext <;> simp [mulV] <;> ring
  m2_one_left := by intro a; ext <;> simp [mulV, unitV]
  m2_one_right := by intro a; ext <;> simp [mulV, unitV]
  m2_hom := homV_mul
  m3_add_1 := by intro a b c d; ext <;> simp [triV] ; ring
  m3_add_2 := by intro a b c d; ext <;> simp [triV] ; ring
  m3_add_3 := by intro a b c d; ext <;> simp [triV] ; ring
  m3_one_1 := by intro a b; simp [triV, unitV]
  m3_one_2 := by intro a b; simp [triV, unitV]
  m3_one_3 := by intro a b; simp [triV, unitV]
  m3_hom := fun p q r a b c ha hb hc _ => homV_tri p q r a b c ha hb hc
  m3_deg0 := by
    intro a b c _ hb _
    simp [triV, hb.2.2.1 (by decide : (0 : Nat) ≠ 1)]
  stasheff4 := stasheffV4
  stasheff5 := fun p q a b c d e _ _ => stasheffV5 p q a b c d e

end OMA.Aux_mo_240061

namespace OMA.Aux_mo_240061
open OMA.S_mo_240061

theorem counter012 : VanishesOnDeg012 counter := by
  intro p q r hp hq hr a b c ha hb hc
  have hz := hc.2.2.2.1 (by omega : r ≠ 3)
  change triV a b c = (0 : V)
  simp [triV, hz]

theorem counterPos : VanishesOnPosDeg counter := by
  intro p q r hp hq hr a b c ha hb hc
  have hz := ha.2.1 (by omega : p ≠ 0)
  change triV a b c = (0 : V)
  simp [triV, hz]

theorem counterNonzero : ∃ a b c : counter.A,
    counter.isHom 0 a ∧ counter.isHom 1 b ∧ counter.isHom 3 c ∧
      counter.m3 a b c ≠ counter.zero := by
  refine ⟨epsV, xV, yV, ?_, ?_, ?_, ?_⟩
  · change homV 0 epsV
    simp [homV, epsV]
  · change homV 1 xV
    simp [homV, xV]
  · change homV 3 yV
    simp [homV, yV]
  · change triV epsV xV yV ≠ (0 : V)
    decide

theorem counterNotFormal : ¬ IsFormal counter := by
  intro hf
  obtain ⟨g, hg⟩ := (formal_iff counter).mp hf
  have hL (a : V) : g.toFun 0 a = (0 : V) := by
    have h := g.map_add_left 0 0 a
    change g.toFun ((0 : V) + 0) a = g.toFun 0 a + g.toFun 0 a at h
    rw [zero_add] at h
    have hh := congrArg (fun x : V => -g.toFun 0 a + x) h
    simpa [← add_assoc] using hh.symm
  have hR (a : V) : g.toFun a 0 = (0 : V) := by
    have h := g.map_add_right a 0 0
    change g.toFun a ((0 : V) + 0) = g.toFun a 0 + g.toFun a 0 at h
    rw [zero_add] at h
    have hh := congrArg (fun x : V => -g.toFun a 0 + x) h
    simpa [← add_assoc] using hh.symm
  have h := hg 0 epsV xV yV (by change homV 0 epsV; simp [homV, epsV])
  change triV epsV xV yV =
    mulV epsV (g.toFun xV yV) - g.toFun (mulV epsV xV) yV +
      g.toFun epsV (mulV xV yV) - mulV (g.toFun epsV xV) yV at h
  have hx : mulV epsV xV = 0 := by decide
  have hy : mulV xV yV = 0 := by decide
  rw [hx, hy, hL, hR, sub_zero, add_zero] at h
  have hh := congrArg (fun x : V => x.2.2.2.2) h
  simp [triV, mulV, epsV, xV, yV] at hh

theorem formalExists : ∃ E : MinimalAInfAlg,
    VanishesOnDeg012 E ∧ VanishesOnPosDeg E ∧ IsFormal E := by
  refine ⟨erased counter, ?_, ?_, ?_⟩
  · intro p q r hp hq hr a b c ha hb hc
    rfl
  · intro p q r hp hq hr a b c ha hb hc
    rfl
  · apply (formal_iff _).mpr
    refine ⟨{
      toFun := fun _ _ => (erased counter).zero
      map_add_left := by intros; rfl
      map_add_right := by intros; rfl
      map_hom := fun _ _ _ _ _ _ _ => (erased counter).hom_zero _
      map_deg0 := by intros; rfl }, ?_⟩
    intro p a b c ha
    change (0 : V) = (mulV a 0 |> signAct Neg.neg p) - 0 + 0 - mulV 0 c
    have hL : mulV a 0 = 0 := by ext <;> simp [mulV]
    have hR : mulV 0 c = 0 := by ext <;> simp [mulV]
    simp [hL, hR, signAct]

theorem triZeroL (E : MinimalAInfAlg) (b c : E.A) : E.m3 E.zero b c = E.zero := by
  let := groupE E
  have h := E.m3_add_1 E.zero E.zero b c
  rw [E.zero_add] at h
  change E.m3 E.zero b c = E.m3 E.zero b c + E.m3 E.zero b c at h
  have hh := congrArg (fun x : E.A => -E.m3 E.zero b c + x) h
  change E.m3 E.zero b c = (0 : E.A)
  simpa [← add_assoc] using hh.symm

theorem triZeroR (E : MinimalAInfAlg) (a b : E.A) : E.m3 a b E.zero = E.zero := by
  let := groupE E
  have h := E.m3_add_3 a b E.zero E.zero
  rw [E.zero_add] at h
  change E.m3 a b E.zero = E.m3 a b E.zero + E.m3 a b E.zero at h
  have hh := congrArg (fun x : E.A => -E.m3 a b E.zero + x) h
  change E.m3 a b E.zero = (0 : E.A)
  simpa [← add_assoc] using hh.symm

theorem generation (E : MinimalAInfAlg) (h012 : VanishesOnDeg012 E) (hPos : VanishesOnPosDeg E) :
      (∀ a b c : E.A, E.isHom 0 a → E.isHom 1 b → GenByMul E 1 2 c → E.m3 a b c = E.zero) ∧
      (∀ a b c : E.A, GenByMul E 2 1 a → E.isHom 1 b → E.isHom 0 c → E.m3 a b c = E.zero) := by
  let := ringE E
  constructor
  · intro a b c ha hb hc
    induction hc with
    | zero => exact triZeroR E a b
    | prod u v hu hv =>
      have h := E.stasheff4 0 a b u v ha
      have h1 := h012 0 1 1 (by decide) (by decide) (by decide) a b u ha hb hu
      have h2 := hPos 1 1 2 (by decide) (by decide) (by decide) b u v hb hu hv
      have h3 := hPos 1 1 2 (by decide) (by decide) (by decide) (E.m2 a b) u v (E.m2_hom 0 1 a b ha hb) hu hv
      have h4 := h012 0 2 2 (by decide) (by decide) (by decide) a (E.m2 b u) v ha (E.m2_hom 1 1 b u hb hu) hv
      rw [h1, h2, h3, h4] at h
      change 0 * v + a * 0 = 0 + -(0 : E.A) + E.m3 a b (u*v) at h
      change E.m3 a b (u*v) = (0 : E.A)
      simpa using h.symm
    | add hx hy ihx ihy => rw [E.m3_add_3, ihx, ihy, E.zero_add]
  · intro a b c ha hb hc
    induction ha with
    | zero => exact triZeroL E b c
    | prod u v hu hv =>
      have h := E.stasheff4 2 u v b c hu
      have h1 := hPos 2 1 1 (by decide) (by decide) (by decide) u v b hu hv hb
      have h2 := h012 1 1 0 (by decide) (by decide) (by decide) v b c hv hb hc
      have h3 := h012 2 2 0 (by decide) (by decide) (by decide) u (E.m2 v b) c hu (E.m2_hom 1 1 v b hv hb) hc
      have h4 := hPos 2 1 1 (by decide) (by decide) (by decide) u v (E.m2 b c) hu hv (E.m2_hom 1 0 b c hb hc)
      rw [h1, h2, h3, h4] at h
      change 0 * c + u * 0 = E.m3 (u*v) b c + -(0 : E.A) + 0 at h
      change E.m3 (u*v) b c = (0 : E.A)
      simpa using h.symm
    | add hx hy ihx ihy => rw [E.m3_add_1, ihx, ihy, E.zero_add]

end OMA.Aux_mo_240061

open OMA.S_mo_240061 OMA.Aux_mo_240061 in
theorem OMA.solution : type_of% @OMA.S_mo_240061.main := by
  refine ⟨?_, formal_iff, ⟨counter, counter012, counterPos, counterNonzero, counterNotFormal⟩,
    formalExists, generation⟩
  intro E g p q a b c d _ _
  exact cocycle E g p q a b c d
