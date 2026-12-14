import OMAStatements.S_mo_457011
import Mathlib

-- Problem: mo-457011
-- Upstream: https://mathoverflow.net/questions/457011
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_457011
open OMA.S_mo_457011

section
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (E : GroupExtension G A)
local instance : Group E.Γ := E.instGroup

lemma pi_i (a : A) : E.π (E.ι a) = 1 := (E.exact _).2 ⟨a, rfl⟩

lemma commute (x : E.Γ) (a : A) : x * E.ι a = E.ι (E.π x • a) * x := by
  rw [← E.conj_action, inv_mul_cancel_right]

lemma section_exists : ∃ s : G → E.Γ, (∀ g, E.π (s g) = g) ∧ s 1 = 1 := by
  classical
  choose t ht using E.π_surj
  refine ⟨fun g => if g = 1 then 1 else t g, ?_, by simp⟩
  intro g
  dsimp only
  split_ifs with h
  · simp [h]
  · exact ht g

variable (s : G → E.Γ) (hs : ∀ g, E.π (s g) = g)
include hs

lemma repr_exists (x : E.Γ) : ∃ a, x = E.ι a * s (E.π x) := by
  obtain ⟨a, ha⟩ := (E.exact (x * (s (E.π x))⁻¹)).1 (by simp [hs])
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

noncomputable def coord (x : E.Γ) : A := Classical.choose (repr_exists E s hs x)

lemma coord_spec (x : E.Γ) : x = E.ι (coord E s hs x) * s (E.π x) :=
  Classical.choose_spec (repr_exists E s hs x)

lemma coord_eq {x : E.Γ} {a : A} (h : x = E.ι a * s (E.π x)) :
    coord E s hs x = a := by
  apply E.ι_inj
  exact mul_right_cancel ((coord_spec E s hs x).symm.trans h)

noncomputable def factor (g h : G) : A := coord E s hs (s g * s h)

lemma factor_spec (g h : G) : s g * s h = E.ι (factor E s hs g h) * s (g*h) := by
  simpa [factor, hs] using coord_spec E s hs (s g * s h)

lemma factor_cocycle (g h k : G) :
    g • factor E s hs h k - factor E s hs (g*h) k +
      factor E s hs g (h*k) - factor E s hs g h = 0 := by
  have he : E.ι (factor E s hs g h + factor E s hs (g*h) k) * s (g*h*k) =
      E.ι (g • factor E s hs h k + factor E s hs g (h*k)) * s (g*h*k) := by
    calc
      _ = E.ι (factor E s hs g h) * (E.ι (factor E s hs (g*h) k) * s (g*h*k)) := by
        rw [E.ι_add, mul_assoc]
      _ = (s g * s h) * s k := by
        rw [← factor_spec E s hs (g*h) k, ← mul_assoc, ← factor_spec E s hs g h]
      _ = s g * (s h * s k) := mul_assoc ..
      _ = s g * (E.ι (factor E s hs h k) * s (h*k)) := by rw [← factor_spec]
      _ = (s g * E.ι (factor E s hs h k)) * s (h*k) := by rw [mul_assoc]
      _ = _ := by
        rw [commute E, hs, mul_assoc, factor_spec E s hs g (h*k), ← mul_assoc, ← E.ι_add, mul_assoc g]
  have he' := E.ι_inj (mul_right_cancel he)
  calc
    _ = (g • factor E s hs h k + factor E s hs g (h*k)) -
          (factor E s hs g h + factor E s hs (g*h) k) := by abel
    _ = 0 := sub_eq_zero.mpr he'.symm

noncomputable def euler : TwoCocycle G A where
  toFun := factor E s hs
  cocycle := factor_cocycle E s hs

lemma euler_ok : IsEulerCocycle E s (euler E s hs) :=
  ⟨hs, factor_spec E s hs⟩

lemma coord_mul (c : TwoCocycle G A) (hc : IsEulerCocycle E s c) (x y : E.Γ) :
    coord E s hs (x*y) = coord E s hs x + E.π x • coord E s hs y + c.toFun (E.π x) (E.π y) := by
  apply coord_eq
  conv_lhs => rw [coord_spec E s hs x, coord_spec E s hs y]
  rw [map_mul, E.ι_add, E.ι_add]
  calc
    _ = E.ι (coord E s hs x) * (s (E.π x) * E.ι (coord E s hs y)) * s (E.π y) := by group
    _ = _ := by
      rw [commute E, hs, ← mul_assoc, mul_assoc (E.ι (coord E s hs x) * E.ι _),
        hc.2 (E.π x) (E.π y)]
      group

lemma trans_exists (φ : GEquivEnd G A) (h1 : s 1 = 1)
    (c : TwoCocycle G A) (hc : IsEulerCocycle E s c) :
    Transgresses E φ (negTwoCocycle (pushforwardTwoCocycle φ c)) := by
  refine ⟨fun x => φ.toAddMonoidHom (coord E s hs x), ?_, ?_⟩
  · intro a
    have h : coord E s hs (E.ι a) = a := coord_eq E s hs (by rw [pi_i E, h1, mul_one])
    exact congrArg φ.toAddMonoidHom h
  · intro x y
    dsimp [negTwoCocycle, pushforwardTwoCocycle]
    rw [coord_mul E s hs c hc, map_add, map_add, φ.map_smul']
    abel

lemma trans_formula (c : TwoCocycle G A) (hc : IsEulerCocycle E s c)
    (φ : GEquivEnd G A) (τ : TwoCocycle G A) (ht : Transgresses E φ τ) :
    Cohomologous τ (negTwoCocycle (pushforwardTwoCocycle φ c)) := by
  obtain ⟨f, hf, hδ⟩ := ht
  have hn : ∀ g, τ.toFun 1 g = 0 := by
    intro g
    have h := hδ (E.ι 0) (s g)
    have h0 : f 1 = 0 := by simpa [E.ι_zero] using hf 0
    simpa [E.ι_zero, hs, h0] using h.symm
  have hadd (a : A) (x : E.Γ) : f (E.ι a * x) = f x + φ.toAddMonoidHom a := by
    have h := hδ (E.ι a) x
    rw [pi_i E, one_smul, hf, hn] at h
    calc
      _ = (f x + φ.toAddMonoidHom a) - (f x - f (E.ι a * x) + φ.toAddMonoidHom a) := by abel
      _ = _ := by rw [h, sub_zero]

  refine ⟨fun g => f (s g), ?_⟩
  intro g h
  have hh := hδ (s g) (s h)
  rw [hs, hs, hc.2, hadd] at hh
  dsimp [negTwoCocycle, pushforwardTwoCocycle, coboundary1]
  rw [← hh]
  abel


lemma coord_left (a : A) (x : E.Γ) :
    coord E s hs (E.ι a * x) = a + coord E s hs x := by
  apply coord_eq
  rw [map_mul, pi_i E, one_mul, E.ι_add, mul_assoc]
  exact congrArg (fun t => E.ι a * t) (coord_spec E s hs x)

lemma euler_compare (t : G → E.Γ) (c d : TwoCocycle G A)
    (hc : IsEulerCocycle E s c) (hd : IsEulerCocycle E t d) :
    Cohomologous d c := by
  refine ⟨fun g => coord E s hs (t g), ?_⟩
  intro g h
  have he := coord_mul E s hs c hc (t g) (t h)
  rw [hd.1, hd.1, hd.2, coord_left] at he
  dsimp [coboundary1]
  calc
    _ = (d.toFun g h + coord E s hs (t (g*h))) - c.toFun g h -
          coord E s hs (t (g*h)) := by abel
    _ = _ := by rw [he]; abel

lemma split_iff (c : TwoCocycle G A) (hc : IsEulerCocycle E s c) :
    Splits E ↔ Cohomologous c (zeroTwoCocycle G A) := by
  constructor
  · rintro ⟨t, ht⟩
    have hz : IsEulerCocycle E t (zeroTwoCocycle G A) := ⟨ht, by
      intro g h
      simp [zeroTwoCocycle, E.ι_zero]⟩
    exact euler_compare E t ht s (zeroTwoCocycle G A) c hz hc
  · rintro ⟨b, hb⟩
    have hb' (g h : G) : c.toFun g h = g • b h - b (g*h) + b g := by
      simpa [zeroTwoCocycle, coboundary1] using hb g h
    let t (g : G) := E.ι (-b g) * s g
    have ht (g : G) : E.π (t g) = g := by simp [t, pi_i E, hs]
    have tm (g h : G) : t g * t h = t (g*h) := by
      dsimp [t]
      calc
        _ = E.ι (-b g) * (s g * E.ι (-b h)) * s h := by group
        _ = E.ι (-b g + g • (-b h) + c.toFun g h) * s (g*h) := by
          rw [commute E, hs, ← mul_assoc, mul_assoc (E.ι (-b g) * E.ι _), hc.2,
            ← mul_assoc, ← E.ι_add, ← E.ι_add]
        _ = _ := by rw [hb', smul_neg]; congr 2; abel
    have t1 : t 1 = 1 := by
      have h := tm 1 1
      rw [one_mul] at h
      exact mul_left_cancel (h.trans (mul_one _).symm)
    exact ⟨{ toFun := t, map_one' := t1, map_mul' := fun g h => (tm g h).symm }, ht⟩

lemma inflation (c : TwoCocycle G A) (hc : IsEulerCocycle E s c) :
    ∃ f : E.Γ → A, ∀ x y, E.π x • f y - f (x*y) + f x = c.toFun (E.π x) (E.π y) := by
  refine ⟨fun x => -coord E s hs x, ?_⟩
  intro x y
  dsimp only
  rw [coord_mul E s hs c hc, smul_neg]
  abel

end

section
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

lemma cohom_symm {c d : TwoCocycle G A} (h : Cohomologous c d) : Cohomologous d c := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun g => -b g, ?_⟩
  intro g k
  dsimp [coboundary1] at *
  rw [smul_neg]
  calc
    _ = -(c.toFun g k - d.toFun g k) := by abel
    _ = _ := by rw [hb]; abel

lemma cohom_trans {c d e : TwoCocycle G A} (h : Cohomologous c d) (h' : Cohomologous d e) :
    Cohomologous c e := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  refine ⟨fun g => b g + b' g, ?_⟩
  intro g k
  dsimp [coboundary1] at *
  calc
    _ = (c.toFun g k - d.toFun g k) + (d.toFun g k - e.toFun g k) := by abel
    _ = _ := by rw [hb, hb', smul_add]; abel

lemma neg_zero_iff (c : TwoCocycle G A) :
    Cohomologous (negTwoCocycle c) (zeroTwoCocycle G A) ↔
    Cohomologous c (zeroTwoCocycle G A) := by
  constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨fun g => -b g, ?_⟩ <;> intro g k <;>
    dsimp [negTwoCocycle, zeroTwoCocycle, coboundary1] at * <;> rw [smul_neg]
  · calc
      _ = -(-c.toFun g k - 0) := by abel
      _ = _ := by rw [hb]; abel
  · calc
      _ = -(c.toFun g k - 0) := by abel
      _ = _ := by rw [hb]; abel

end
end OMA.Aux_mo_457011

namespace OMA.Aux_mo_457011
open OMA.S_mo_457011

def exI (a : ZMod 3) : Multiplicative (ZMod 9) :=
  Multiplicative.ofAdd (3 * (a.val : ZMod 9))

def exP : Multiplicative (ZMod 9) →* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd (x.toAdd.val : ZMod 3)
  map_one' := by decide
  map_mul' := by decide

def exE : GroupExtension (Multiplicative (ZMod 3)) (ZMod 3) where
  Γ := Multiplicative (ZMod 9)
  instGroup := inferInstance
  ι := exI
  ι_zero := by decide
  ι_add := by decide
  ι_inj := by decide
  π := exP
  π_surj := by decide
  exact := by decide
  conj_action := by decide

def exS (g : Multiplicative (ZMod 3)) : Multiplicative (ZMod 9) :=
  Multiplicative.ofAdd (g.toAdd.val : ZMod 9)

def exCarry (g h : Multiplicative (ZMod 3)) : ZMod 3 :=
  ((g.toAdd.val + h.toAdd.val) / 3 : ℕ)

def exC : TwoCocycle (Multiplicative (ZMod 3)) (ZMod 3) where
  toFun := exCarry
  cocycle := by decide

lemma exOk : IsEulerCocycle exE exS exC := by
  constructor
  · change ∀ g, exP (exS g) = g
    decide
  · change ∀ g h, exS g * exS h = exI (exCarry g h) * exS (g*h)
    decide

lemma exNot : ¬ Cohomologous (negTwoCocycle exC) exC := by
  intro h
  obtain ⟨b, hb⟩ := h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let k : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
  have h0 := hb 1 1
  have h1 := hb g g
  have h2 := hb k g
  have hg : g * g = k := by decide
  have hk : k * g = 1 := by decide
  have h00 : -exCarry 1 1 - exCarry 1 1 = 0 := by decide
  have h11 : -exCarry g g - exCarry g g = 0 := by decide
  have h22 : -exCarry k g - exCarry k g = 1 := by decide
  change -exCarry 1 1 - exCarry 1 1 = b 1 - b (1*1) + b 1 at h0
  change -exCarry g g - exCarry g g = b g - b (g*g) + b g at h1
  change -exCarry k g - exCarry k g = b g - b (k*g) + b k at h2
  rw [h00, one_mul] at h0
  rw [h11, hg] at h1
  rw [h22, hk] at h2
  have h0' : b 1 = 0 := by simpa using h0.symm
  rw [h0', sub_zero] at h2
  have hz : b g + b g + b g = 0 := by
    calc
      _ = (3 : ℕ) • b g := by abel
      _ = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (R := ZMod 3)]
        have hz3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [hz3, zero_smul]
  have hk' : b k = b g + b g := by
    calc
      _ = (b g + b g) - (b g - b k + b g) := by abel
      _ = _ := by rw [← h1, sub_zero]
  rw [hk', ← add_assoc, hz] at h2
  exact one_ne_zero h2

lemma id_push {G A : Type} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (c : TwoCocycle G A) :
    pushforwardTwoCocycle (idGEquivEnd G A) c = c := by
  cases c
  rfl

end OMA.Aux_mo_457011

open OMA.S_mo_457011 OMA.Aux_mo_457011

theorem OMA.solution : type_of% @OMA.S_mo_457011.main := by
  constructor
  · intro G A _ _ _ E
    obtain ⟨s, hs, h1⟩ := section_exists E
    let c := euler E s hs
    have hc : IsEulerCocycle E s c := euler_ok E s hs
    refine ⟨⟨s, c, hc⟩, ?_, ?_, ?_⟩
    · intro s₁ c₁ s₂ c₂ h₁ h₂
      exact euler_compare E s₂ h₂.1 s₁ c₂ c₁ h₂ h₁
    · intro φ
      refine ⟨⟨_, trans_exists E s hs φ h1 c hc⟩, ?_, ?_⟩
      · intro τ₁ τ₂ h₁ h₂
        exact cohom_trans (trans_formula E s hs c hc φ τ₁ h₁)
          (cohom_symm (trans_formula E s hs c hc φ τ₂ h₂))
      · intro t d τ hd ht
        exact trans_formula E t hd.1 d hd φ τ ht
    · intro t d τ hd ht
      have h := trans_formula E t hd.1 d hd (idGEquivEnd G A) τ ht
      rw [id_push] at h
      refine ⟨h, inflation E t hd.1 d hd, split_iff E t hd.1 d hd, ?_⟩
      rw [split_iff E t hd.1 d hd, ← neg_zero_iff d]
      exact ⟨fun hz => cohom_trans h hz, fun hz => cohom_trans (cohom_symm h) hz⟩
  · have h1 : exS 1 = 1 := by decide
    have ht := trans_exists exE exS exOk.1 (idGEquivEnd _ _) h1 exC exOk
    rw [id_push] at ht
    refine ⟨exE, exS, exC, negTwoCocycle exC, exOk, ht, ?_, exNot⟩
    exact ⟨fun _ => 0, by intro g h; simp [coboundary1]⟩
