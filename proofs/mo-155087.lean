import OMAStatements.S_mo_155087
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_155087

namespace OMA.P155087

lemma dvd_pp (p : ℕ) (hp : p ≠ 0) (z : ℤ) :
    (((p * p : ℕ) : ℤ) ∣ (p : ℤ) * z) ↔ ((z : ZMod p) = 0) := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hp)

lemma val_cast (p : ℕ) [NeZero p] (x : ZMod p) : (((x.val : ℤ)) : ZMod p) = x := by
  simp

lemma part1a (p : ℕ) (x : ZMod p) : InGamma0 p (leftCosetRep p x) := by
  unfold InGamma0 leftCosetRep
  exact ⟨-(x.val : ℤ), by ring⟩

lemma part1b (p : ℕ) (hp : p.Prime) (g : SL2Z) (hg : InGamma0 p g) :
    ∃! x : ZMod p, InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases g with ⟨a, b, c, d, hdet⟩
  obtain ⟨c', rfl⟩ := hg
  have hdet' : (a : ZMod p) * d = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_one]
      at this
    linear_combination this
  have hx : ∀ x : ZMod p, InGamma0 (p * p)
      (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) ⟨a, b, p * c', d, hdet⟩) ↔
      x * a + c' = 0 := by
    intro x
    unfold InGamma0 SL2Z.mul SL2Z.inv leftCosetRep
    dsimp only
    rw [show -(-(p : ℤ) * (x.val : ℤ)) * a + 1 * (p * c') = p * ((x.val : ℤ) * a + c') by ring,
      dvd_pp p hp.ne_zero]
    push_cast
    simp
  refine ⟨-(c' : ZMod p) * d, (hx _).2 ?_, fun y hy => ?_⟩
  · linear_combination (-(c' : ZMod p)) * hdet'
  · have h := (hx y).1 hy
    linear_combination (d : ZMod p) * h - y * hdet'

/-- the scale unit -/
def scaleUnit (p : ℕ) (a d : ℤ) (h : (a : ZMod p) * d = 1) : (ZMod p)ˣ :=
  ⟨(d : ZMod p) ^ 2, (a : ZMod p) ^ 2, by linear_combination ((a : ZMod p) * d + 1) * h,
    by linear_combination ((a : ZMod p) * d + 1) * h⟩

lemma det_cast (p : ℕ) (g : SL2Z) (hg : (p : ℤ) ∣ g.c) : (g.a : ZMod p) * g.d = 1 := by
  obtain ⟨c', hc⟩ := hg
  have := congrArg (fun z : ℤ => (z : ZMod p)) g.det_eq
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hc, Int.cast_natCast,
    ZMod.natCast_self] at this
  linear_combination this

/-- the monodromy map -/
def Phi (p : ℕ) (g : SL2Z) : AGL1 p :=
  if h : (p : ℤ) ∣ g.c then
    ⟨scaleUnit p g.a g.d (det_cast p g h), -((g.c / p : ℤ) : ZMod p) * g.d⟩
  else AGL1.one p

lemma Phi_scale (p : ℕ) (g : SL2Z) (h : InGamma0 p g) :
    ((Phi p g).scale : ZMod p) = (g.d : ZMod p) ^ 2 := by
  unfold Phi; unfold InGamma0 at h; rw [dif_pos h]; rfl

lemma Phi_shift (p : ℕ) (g : SL2Z) (h : InGamma0 p g) :
    (Phi p g).shift = -((g.c / p : ℤ) : ZMod p) * g.d := by
  unfold Phi; unfold InGamma0 at h; rw [dif_pos h]

lemma agl_ext {p : ℕ} (x y : AGL1 p) (h1 : (x.scale : ZMod p) = y.scale)
    (h2 : x.shift = y.shift) : x = y := by
  rcases x with ⟨xs, xt⟩
  rcases y with ⟨ys, yt⟩
  have : xs = ys := Units.ext h1
  simp_all

lemma Phi_one (p : ℕ) [NeZero p] : Phi p SL2Z.one = AGL1.one p := by
  have h : InGamma0 p SL2Z.one := ⟨0, by simp [SL2Z.one]⟩
  apply agl_ext
  · rw [Phi_scale p _ h]; simp [SL2Z.one, AGL1.one]
  · rw [Phi_shift p _ h]; simp [SL2Z.one, AGL1.one]

lemma mul_mem (p : ℕ) (g₁ g₂ : SL2Z) (h1 : InGamma0 p g₁) (h2 : InGamma0 p g₂) :
    InGamma0 p (SL2Z.mul g₁ g₂) := by
  unfold InGamma0 SL2Z.mul at *
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

lemma Phi_mul (p : ℕ) (hp : p.Prime) (g₁ g₂ : SL2Z) (h1 : InGamma0 p g₁) (h2 : InGamma0 p g₂) :
    Phi p (SL2Z.mul g₁ g₂) = AGL1.mul (Phi p g₁) (Phi p g₂) := by
  have h12 := mul_mem p g₁ g₂ h1 h2
  have hd2 := det_cast p g₂ h2
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e1 : g₁.c / p = c1 := by rw [hc1]; exact Int.mul_ediv_cancel_left _ hp0
  have e2 : g₂.c / p = c2 := by rw [hc2]; exact Int.mul_ediv_cancel_left _ hp0
  have e12 : (SL2Z.mul g₁ g₂).c / p = c1 * g₂.a + g₁.d * c2 := by
    show (g₁.c * g₂.a + g₁.d * g₂.c) / p = _
    rw [hc1, hc2, show (p : ℤ) * c1 * g₂.a + g₁.d * (p * c2) = p * (c1 * g₂.a + g₁.d * c2) by
      ring]
    exact Int.mul_ediv_cancel_left _ hp0
  have hc1' : (g₁.c : ZMod p) = 0 := by rw [hc1]; simp
  apply agl_ext
  · rw [Phi_scale p _ h12]
    show _ = ((Phi p g₁).scale : ZMod p) * ((Phi p g₂).scale : ZMod p)
    rw [Phi_scale p _ ⟨c1, hc1⟩, Phi_scale p _ ⟨c2, hc2⟩]
    show ((g₁.c * g₂.b + g₁.d * g₂.d : ℤ) : ZMod p) ^ 2 = _
    push_cast
    rw [hc1']; ring
  · rw [Phi_shift p _ h12, e12]
    show _ = ((Phi p g₁).scale : ZMod p) * (Phi p g₂).shift + (Phi p g₁).shift
    rw [Phi_scale p _ ⟨c1, hc1⟩, Phi_shift p _ ⟨c1, hc1⟩, Phi_shift p _ ⟨c2, hc2⟩, e1, e2]
    show -((c1 * g₂.a + g₁.d * c2 : ℤ) : ZMod p) * ((g₁.c * g₂.b + g₁.d * g₂.d : ℤ) : ZMod p) = _
    push_cast
    rw [hc1']
    linear_combination (-(c1 : ZMod p) * g₁.d) * hd2

lemma Phi_act (p : ℕ) (hp : p.Prime) (g : SL2Z) (hg : InGamma0 p g) (x : ZMod p) :
    InGamma0 (p * p)
      (SL2Z.mul (SL2Z.inv (leftCosetRep p (AGL1.act (Phi p g) x)))
        (SL2Z.mul g (leftCosetRep p x))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hs := Phi_scale p g hg
  have ht := Phi_shift p g hg
  have hdet := det_cast p g hg
  set y := AGL1.act (Phi p g) x with hy
  unfold AGL1.act at hy
  rw [hs, ht] at hy
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases g with ⟨a, b, c, d, hdet0⟩
  obtain ⟨c', rfl⟩ := hg
  simp only [Int.mul_ediv_cancel_left _ hp0] at hy
  unfold InGamma0 SL2Z.mul SL2Z.inv leftCosetRep
  dsimp only
  rw [show -(-(p : ℤ) * (y.val : ℤ)) * (a * 1 + b * (-(p : ℤ) * (x.val : ℤ))) +
      1 * (p * c' * 1 + d * (-(p : ℤ) * (x.val : ℤ))) =
      p * ((y.val : ℤ) * (a - b * p * x.val) + c' - d * x.val) by ring, dvd_pp p hp.ne_zero]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, ZMod.natCast_self]
  rw [hy]
  simp only at hdet
  linear_combination (d * x - c') * hdet

lemma Phi_ker (p : ℕ) (hp : p.Prime) (g : SL2Z) (hg : InGamma0 p g) :
    (Phi p g = AGL1.one p ↔
      ∀ h : SL2Z, InGamma0 p h → InGamma0 (p * p) (SL2Z.mul (SL2Z.inv h) (SL2Z.mul g h))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hs := Phi_scale p g hg
  have ht := Phi_shift p g hg
  have hdet := det_cast p g hg
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hone : ∀ z : AGL1 p, z = AGL1.one p ↔ ((z.scale : ZMod p) = 1 ∧ z.shift = 0) := by
    intro z
    constructor
    · rintro rfl; simp [AGL1.one]
    · rintro ⟨h1, h2⟩; apply agl_ext <;> simp [AGL1.one, h1, h2]
  rw [hone, hs, ht]
  rcases g with ⟨a, b, c, d, hdet0⟩
  obtain ⟨c', rfl⟩ := hg
  simp only [Int.mul_ediv_cancel_left _ hp0] at ⊢
  simp only at hdet
  have hcond : ∀ h : SL2Z, InGamma0 p h →
      (InGamma0 (p * p) (SL2Z.mul (SL2Z.inv h) (SL2Z.mul ⟨a, b, p * c', d, hdet0⟩ h)) ↔
      ∃ γ : ℤ, h.c = p * γ ∧
        ((h.a : ZMod p) * γ * (d - a) + (h.a : ZMod p) ^ 2 * c' = 0)) := by
    intro h hh
    obtain ⟨γ, hγ⟩ := hh
    unfold InGamma0 SL2Z.mul SL2Z.inv
    dsimp only
    rw [hγ, show -(p * γ) * (a * h.a + b * (p * γ)) + h.a * (p * c' * h.a + d * (p * γ)) =
        (p : ℤ) * (h.a * γ * (d - a) + h.a ^ 2 * c' - b * p * γ ^ 2) by ring,
      dvd_pp p hp.ne_zero]
    push_cast
    simp only [ZMod.natCast_self, mul_zero, zero_mul, sub_zero]
    constructor
    · intro h0; exact ⟨γ, rfl, h0⟩
    · rintro ⟨γ', hγ', h0⟩
      have : γ = γ' := by
        exact mul_left_cancel₀ hp0 hγ'
      subst this; exact h0
  constructor
  · rintro ⟨h1, h2⟩ h hh
    have hc0 : (c' : ZMod p) = 0 := by
      have : (c' : ZMod p) = -(-(c' : ZMod p) * d) * a := by linear_combination (-(c' : ZMod p)) * hdet
      rw [this, h2]; ring
    have hda : (d : ZMod p) = a := by linear_combination (a : ZMod p) * h1 - d * hdet
    obtain ⟨γ, hγ⟩ := hh
    exact (hcond h ⟨γ, hγ⟩).2 ⟨γ, hγ, by rw [hc0, hda]; ring⟩
  · intro H
    have k1 := (hcond SL2Z.one ⟨0, by simp [SL2Z.one]⟩).1 (H _ ⟨0, by simp [SL2Z.one]⟩)
    obtain ⟨γ1, hγ1, e1⟩ := k1
    simp only [SL2Z.one] at hγ1 e1
    have hc0 : (c' : ZMod p) = 0 := by
      have : γ1 = 0 := by
        have : (p : ℤ) * γ1 = 0 := hγ1.symm
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hp0
        · exact h
      subst this; simpa using e1
    let h0 : SL2Z := ⟨1, 0, p, 1, by ring⟩
    have k2 := (hcond h0 ⟨1, by simp [h0]⟩).1 (H _ ⟨1, by simp [h0]⟩)
    obtain ⟨γ2, hγ2, e2⟩ := k2
    have : γ2 = 1 := by
      have : (p : ℤ) * γ2 = p * 1 := by rw [← hγ2]; simp [h0]
      exact mul_left_cancel₀ hp0 this
    subst this
    simp only [h0, Int.cast_one, one_mul, one_pow, hc0, add_zero] at e2
    refine ⟨?_, by rw [hc0]; ring⟩
    linear_combination (d : ZMod p) * e2 + hdet

lemma comm_scale {p : ℕ} (g h : AGL1 p) : (AGL1.comm g h).scale = 1 := by
  simp only [AGL1.comm, AGL1.mul, AGL1.inv]
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul]

lemma comm_trans {p : ℕ} (u v : AGL1 p) (hu : u.scale = 1) (hv : v.scale = 1) :
    AGL1.comm u v = AGL1.one p := by
  rcases u with ⟨us, ut⟩
  rcases v with ⟨vs, vt⟩
  simp only at hu hv
  subst hu hv
  simp only [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one, inv_one, mul_one, Units.val_one, one_mul,
    AGL1.mk.injEq, true_and]
  ring

/-- equivalence with a product -/
def aglEquiv (p : ℕ) : AGL1 p ≃ (ZMod p)ˣ × ZMod p where
  toFun g := (g.scale, g.shift)
  invFun x := ⟨x.1, x.2⟩
  left_inv g := by cases g; rfl
  right_inv x := by cases x; rfl

lemma part3c (p : ℕ) (hp : p.Prime) : ∃ e : AGL1 p ≃ Fin (p * (p - 1)), Function.Bijective e := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card ((ZMod p)ˣ × ZMod p) = p * (p - 1) := by
    rw [Fintype.card_prod, ZMod.card_units, ZMod.card, mul_comm]
  exact ⟨(aglEquiv p).trans (Fintype.equivFinOfCardEq hc), Equiv.bijective _⟩

/-! ## SL2(F5) -/

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma sl_ext (g h : SL2F5) (h1 : g.a = h.a) (h2 : g.b = h.b) (h3 : g.c = h.c) (h4 : g.d = h.d) :
    g = h := by
  rcases g with ⟨a, b, c, d, _⟩
  rcases h with ⟨a', b', c', d', _⟩
  simp_all

/-- upper elementary -/
def Eu (x : ZMod 5) : SL2F5 := ⟨1, x, 0, 1, by ring⟩
/-- lower elementary -/
def El (x : ZMod 5) : SL2F5 := ⟨1, 0, x, 1, by ring⟩
/-- diagonal -/
def Dg : SL2F5 := ⟨2, 0, 0, 3, by decide⟩

lemma Eu_comm (y : ZMod 5) : SL2F5.comm Dg (Eu (2 * y)) = Eu y := by
  apply sl_ext <;> simp only [SL2F5.comm, SL2F5.mul, SL2F5.inv, Dg, Eu] <;> revert y <;> decide

lemma El_comm (y : ZMod 5) : SL2F5.comm Dg (El (2 * y)) = El y := by
  apply sl_ext <;> simp only [SL2F5.comm, SL2F5.mul, SL2F5.inv, Dg, El] <;> revert y <;> decide

lemma part4 : (∃ g : SL2F5, g ≠ SL2F5.one) ∧
      ∀ (H : SL2F5 → Prop),
        (∀ g h : SL2F5, H (SL2F5.comm g h)) →
        (∀ g h : SL2F5, H g → H h → H (SL2F5.mul g h)) →
        ∀ g : SL2F5, H g := by
  refine ⟨⟨Eu 1, fun h => ?_⟩, ?_⟩
  · have := congrArg SL2F5.b h
    simp [Eu, SL2F5.one] at this
  intro H hc hm
  have hE : ∀ y, H (Eu y) := fun y => by rw [← Eu_comm]; exact hc _ _
  have hL : ∀ y, H (El y) := fun y => by rw [← El_comm]; exact hc _ _
  have hcase : ∀ g : SL2F5, g.c ≠ 0 → H g := by
    intro g hg
    have : g = SL2F5.mul (SL2F5.mul (Eu ((g.a - 1) / g.c)) (El g.c)) (Eu ((g.d - 1) / g.c)) := by
      have hdet := g.det_eq
      apply sl_ext <;> simp only [SL2F5.mul, Eu, El] <;> field_simp <;>
        first | ring1 | linear_combination hdet | linear_combination (-1 : ZMod 5) * hdet
    rw [this]
    exact hm _ _ (hm _ _ (hE _) (hL _)) (hE _)
  intro g
  by_cases hg : g.c = 0
  · have hdet := g.det_eq
    rw [hg, mul_zero, sub_zero] at hdet
    have ha : g.a ≠ 0 := by rintro h; rw [h, zero_mul] at hdet; exact zero_ne_one hdet
    let g' : SL2F5 := SL2F5.mul (El 1) g
    have hg' : g'.c ≠ 0 := by
      show 1 * g.a + 1 * g.c ≠ 0
      rw [hg]; simpa using ha
    have : g = SL2F5.mul (El (-1)) g' := by
      apply sl_ext <;> simp only [g', SL2F5.mul, El] <;> ring
    rw [this]
    exact hm _ _ (hL _) (hcase _ hg')
  · exact hcase g hg

lemma part5 (p : ℕ) (hp : p.Prime) :
    (genusX0Prime p = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13) := by
  by_cases hlt : p < 30
  · interval_cases p <;> first | (exfalso; norm_num at hp; done) | decide
  · have : genusX0Prime p ≠ 0 := by
      unfold genusX0Prime
      split_ifs <;> omega
    constructor
    · intro h; exact absurd h this
    · intro h; omega

theorem full : type_of% @OMA.S_mo_155087.main := by
  refine ⟨fun p hp => ⟨part1a p, part1b p hp⟩, fun p hp => ?_, fun p hp => ?_, part4, part5⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact ⟨Phi p, Phi_one p, Phi_mul p hp, Phi_act p hp, Phi_ker p hp⟩
  · exact ⟨comm_scale, fun g₁ h₁ g₂ h₂ => comm_trans _ _ (comm_scale _ _) (comm_scale _ _),
      part3c p hp⟩

end OMA.P155087

theorem OMA.solution : type_of% @OMA.S_mo_155087.main := OMA.P155087.full
