import OMAStatements.S_mo_304096
import Mathlib

namespace LabS
open OMA.S_mo_304096

/-- scalar multiple of a point -/
def sc (c : ℝ) (X : Four) : Four := ⟨c * X.x, c * X.y, c * X.u, c * X.v⟩

/-- two by two determinant -/
def dt (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- point of the first conic with parameter p -/
def pa (A B C k l : ℝ) (p : ℝ × ℝ) : Four :=
  ⟨(k * p.1 + l * p.2) * p.1, (k * p.1 + l * p.2) * p.2, -(binary A B C p.1 p.2), 0⟩

/-- point of the second conic with parameter q -/
def pb (A B C m n : ℝ) (q : ℝ × ℝ) : Four :=
  ⟨(m * q.1 + n * q.2) * q.1, (m * q.1 + n * q.2) * q.2, 0, -(binary A B C q.1 q.2)⟩

/-- the linear map matching the two families of lines -/
def ph (A B C k l m n : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  ((A * l * n - B * k * n + C * k * m) * r.1 + C * (l * m - k * n) * r.2,
   A * (k * n - l * m) * r.1 + (A * l * n - B * l * m + C * k * m) * r.2)

/-- the bilinear plane -/
def dd (A B C k l m n : ℝ) (p r : ℝ × ℝ) : Four :=
  ⟨A * k * p.1 * r.1 + A * l * (p.1 * r.2 + p.2 * r.1) + (B * l - C * k) * p.2 * r.2,
   (B * k - A * l) * p.1 * r.1 + C * k * (p.1 * r.2 + p.2 * r.1) + C * l * p.2 * r.2,
   (k * p.1 + l * p.2) * (k * r.1 + l * r.2),
   (k * r.1 + l * r.2) * (m * p.1 + n * p.2)⟩

/-- linear combination of two planes -/
def cb (s t : ℝ) (X Y : Four) : Four :=
  ⟨s * X.x + t * Y.x, s * X.y + t * Y.y, s * X.u + t * Y.u, s * X.v + t * Y.v⟩

end LabS

namespace LabR
open OMA.S_mo_304096

theorem val_sc :
    ∀ (H X : Four) (c : ℝ), val H (LabS.sc c X) = c * val H X := by
  intro H X c
  simp only [val, LabS.sc]
  ring

theorem val_cb :
    ∀ (s t : ℝ) (X Y Z : Four), val (LabS.cb s t X Y) Z = s * val X Z + t * val Y Z := by
  intro s t X Y Z
  simp only [val, LabS.cb]
  ring

theorem d1 :
    ∀ (A B C k l m n : ℝ) (p r s : ℝ × ℝ),
      val (LabS.dd A B C k l m n p r) (LabS.pa A B C k l s) = -(binary A B C (-l) k) * LabS.dt p s * LabS.dt r s := by
  intro A B C k l m n p r s
  simp only [val, LabS.dd, LabS.pa, LabS.dt, binary]
  ring

theorem d2 :
    ∀ (A B C k l m n : ℝ) (p r q : ℝ × ℝ),
      val (LabS.dd A B C k l m n p r) (LabS.pb A B C m n q) = -(LabS.dt p q * LabS.dt (LabS.ph A B C k l m n r) q) := by
  intro A B C k l m n p r q
  simp only [val, LabS.dd, LabS.pb, LabS.ph, LabS.dt, binary]
  ring

theorem ph_al :
    ∀ (A B C k l m n : ℝ), LabS.dt (LabS.ph A B C k l m n (-l, k)) (-n, m) = 0 := by
  intro A B C k l m n
  simp only [LabS.ph, LabS.dt]
  ring

theorem ph_ne :
    ∀ (A B C k l m n : ℝ) (r : ℝ × ℝ), binary A B C (-l) k ≠ 0 → binary A B C (-n) m ≠ 0 → r ≠ 0 →
      LabS.ph A B C k l m n r ≠ 0 := by
  intro A B C k l m n r hfa hfb hr hph
  apply hr
  have h1 : (A * l * n - B * k * n + C * k * m) * r.1 + C * (l * m - k * n) * r.2 = 0 :=
    congrArg Prod.fst hph
  have h2 : A * (k * n - l * m) * r.1 + (A * l * n - B * l * m + C * k * m) * r.2 = 0 :=
    congrArg Prod.snd hph
  have e1 : binary A B C (-l) k * binary A B C (-n) m * r.1 = 0 := by
    simp only [binary]
    linear_combination (A * l * n - B * l * m + C * k * m) * h1 - C * (l * m - k * n) * h2
  have e2 : binary A B C (-l) k * binary A B C (-n) m * r.2 = 0 := by
    simp only [binary]
    linear_combination (A * l * n - B * k * n + C * k * m) * h2 - A * (k * n - l * m) * h1
  have hne : binary A B C (-l) k * binary A B C (-n) m ≠ 0 := mul_ne_zero hfa hfb
  have r1 : r.1 = 0 := (mul_eq_zero.mp e1).resolve_left hne
  have r2 : r.2 = 0 := (mul_eq_zero.mp e2).resolve_left hne
  exact Prod.ext r1 r2

theorem ten25 :
    ∀ (A B C k l m n : ℝ) (a1 a2 a3 a4 a5 a6 : ℝ × ℝ) (X : Four),
      LabS.dt a4 a6 * LabS.dt a5 a3 * val (LabS.dd A B C k l m n a2 a1) X + -(LabS.dt a2 a6 * LabS.dt a1 a3) * val (LabS.dd A B C k l m n a4 a5) X
      = -(LabS.dt a1 a5 * LabS.dt a4 a6) * val (LabS.dd A B C k l m n a2 a3) X + -(LabS.dt a1 a3 * LabS.dt a2 a4) * val (LabS.dd A B C k l m n a6 a5) X := by
  intro A B C k l m n a1 a2 a3 a4 a5 a6 X
  simp only [val, LabS.dd, LabS.dt]
  ring

theorem ten36 :
    ∀ (A B C k l m n : ℝ) (a1 a2 a3 a4 a5 a6 : ℝ × ℝ) (X : Four),
      LabS.dt a4 a6 * LabS.dt a5 a3 * val (LabS.dd A B C k l m n a2 a1) X + -(LabS.dt a2 a6 * LabS.dt a1 a3) * val (LabS.dd A B C k l m n a4 a5) X
      = -(LabS.dt a1 a5 * LabS.dt a2 a6) * val (LabS.dd A B C k l m n a4 a3) X + LabS.dt a2 a4 * LabS.dt a3 a5 * val (LabS.dd A B C k l m n a6 a1) X := by
  intro A B C k l m n a1 a2 a3 a4 a5 a6 X
  simp only [val, LabS.dd, LabS.dt]
  ring

end LabR

namespace LabG
open OMA.S_mo_304096

theorem dt_swap :
    ∀ (u v : ℝ × ℝ), LabS.dt u v = -(LabS.dt v u) := by
  intro u v
  unfold LabS.dt
  ring

theorem dt_key1 (u v w : ℝ × ℝ) :
    u.1 * LabS.dt v w = v.1 * LabS.dt u w - w.1 * LabS.dt u v := by
  unfold LabS.dt
  ring

theorem dt_key2 (u v w : ℝ × ℝ) :
    u.2 * LabS.dt v w = v.2 * LabS.dt u w - w.2 * LabS.dt u v := by
  unfold LabS.dt
  ring

theorem dt_par :
    ∀ (u v w : ℝ × ℝ), u ≠ 0 → LabS.dt u v = 0 → LabS.dt u w = 0 → LabS.dt v w = 0 := by
  intro u v w hu huv huw
  have h1 : u.1 * LabS.dt v w = 0 := by
    rw [dt_key1, huv, huw]
    ring
  have h2 : u.2 * LabS.dt v w = 0 := by
    rw [dt_key2, huv, huw]
    ring
  by_contra hne
  apply hu
  have e1 : u.1 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hne
  have e2 : u.2 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hne
  exact Prod.ext e1 e2

theorem dt_ne :
    ∀ (u v w : ℝ × ℝ), u ≠ 0 → LabS.dt u v = 0 → LabS.dt v w ≠ 0 → LabS.dt u w ≠ 0 := by
  intro u v w hu huv hvw huw
  exact hvw (dt_par u v w hu huv huw)

theorem val_sc' (H X : Four) (c : ℝ) : val H (LabS.sc c X) = c * val H X := by
  unfold val LabS.sc
  ring

theorem on_sc :
    ∀ (H X : Four) (c : ℝ), c ≠ 0 → (onPlane H (LabS.sc c X) ↔ onPlane H X) := by
  intro H X c hc
  unfold onPlane
  rw [val_sc']
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hc
    · exact h'
  · intro h
    rw [h, mul_zero]

theorem par_ex (p q : ℝ × ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (h : LabS.dt p q = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ q = (t * p.1, t * p.2) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  unfold LabS.dt at h
  simp only at h
  simp only [ne_eq, Prod.mk_eq_zero, not_and_or] at hp hq
  simp only [Prod.mk.injEq]
  by_cases h1 : p1 = 0
  · have hp2 : p2 ≠ 0 := by
      rcases hp with h' | h'
      · exact absurd h1 h'
      · exact h'
    have hq1 : q1 = 0 := by
      subst h1
      have : p2 * q1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hp2
      · exact h'
    have hq2 : q2 ≠ 0 := by
      rcases hq with h' | h'
      · exact absurd hq1 h'
      · exact h'
    refine ⟨q2 / p2, div_ne_zero hq2 hp2, ?_, ?_⟩
    · rw [hq1, h1, mul_zero]
    · field_simp
  · have hq1 : q1 ≠ 0 := by
      intro hq1
      subst hq1
      have : p1 * q2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact h1 h'
      · rcases hq with h'' | h''
        · exact h'' rfl
        · exact h'' h'
    refine ⟨q1 / p1, div_ne_zero hq1 h1, ?_, ?_⟩
    · field_simp
    · field_simp
      linarith

theorem pa_scale (A B C k l t : ℝ) (p : ℝ × ℝ) :
    LabS.pa A B C k l (t * p.1, t * p.2) = LabS.sc (t ^ 2) (LabS.pa A B C k l p) := by
  unfold LabS.pa LabS.sc binary
  simp only [Four.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem pb_scale (A B C m n t : ℝ) (p : ℝ × ℝ) :
    LabS.pb A B C m n (t * p.1, t * p.2) = LabS.sc (t ^ 2) (LabS.pb A B C m n p) := by
  unfold LabS.pb LabS.sc binary
  simp only [Four.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem ne_pa :
    ∀ (A B C k l : ℝ) (p q : ℝ × ℝ) (c d : ℝ), p ≠ 0 → q ≠ 0 → c ≠ 0 → d ≠ 0 →
      ¬ samePoint (LabS.sc c (LabS.pa A B C k l p)) (LabS.sc d (LabS.pa A B C k l q)) → LabS.dt p q ≠ 0 := by
  intro A B C k l p q c d hp hq hc hd hns hdt
  apply hns
  obtain ⟨t, ht, rfl⟩ := par_ex p q hp hq hdt
  intro L
  rw [pa_scale, on_sc L _ c hc, on_sc L _ d hd, on_sc L _ (t ^ 2) (pow_ne_zero 2 ht)]

theorem ne_pb :
    ∀ (A B C m n : ℝ) (p q : ℝ × ℝ) (c d : ℝ), p ≠ 0 → q ≠ 0 → c ≠ 0 → d ≠ 0 →
      ¬ samePoint (LabS.sc c (LabS.pb A B C m n p)) (LabS.sc d (LabS.pb A B C m n q)) → LabS.dt p q ≠ 0 := by
  intro A B C m n p q c d hp hq hc hd hns hdt
  apply hns
  obtain ⟨t, ht, rfl⟩ := par_ex p q hp hq hdt
  intro L
  rw [pb_scale, on_sc L _ c hc, on_sc L _ d hd, on_sc L _ (t ^ 2) (pow_ne_zero 2 ht)]

end LabG

namespace LabP
open OMA.S_mo_304096

theorem mk_eq (a b c d a' b' c' d' : ℝ) (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (⟨a, b, c, d⟩ : Four) = ⟨a', b', c', d'⟩ := by
  subst h1 h2 h3 h4
  rfl

theorem pack_false (x y z : ℝ) : pack false x y z = ⟨x, y, z, 0⟩ := rfl

theorem pack_true (x y z : ℝ) : pack true x y z = ⟨x, y, 0, z⟩ := rfl

theorem pair_ne (x y : ℝ) (h : ¬ (x = 0 ∧ y = 0)) : ((x, y) : ℝ × ℝ) ≠ 0 := by
  intro h0
  rw [Prod.mk_eq_zero] at h0
  exact h h0

theorem fa_ne :
    ∀ (A B C k l : ℝ), smoothSection A B C k l → binary A B C (-l) k ≠ 0 := by
  intro A B C k l h
  obtain ⟨h1, h2⟩ := h
  refine h2 (-l) k ?_ ?_
  · rcases h1 with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (neg_ne_zero.mpr h1)
  · ring

theorem al_ne :
    ∀ (A B C k l : ℝ), smoothSection A B C k l → ((-l, k) : ℝ × ℝ) ≠ 0 := by
  intro A B C k l h
  obtain ⟨h1, _⟩ := h
  intro h0
  rw [Prod.mk_eq_zero] at h0
  obtain ⟨ha, hb⟩ := h0
  rcases h1 with h1 | h1
  · exact h1 hb
  · exact h1 (neg_eq_zero.mp ha)

theorem eu_a :
    ∀ (A B C k l : ℝ), smoothSection A B C k l →
      ∃ c : ℝ, c ≠ 0 ∧ (⟨0, 0, 1, 0⟩ : Four) = LabS.sc c (LabS.pa A B C k l (-l, k)) := by
  intro A B C k l h
  have hf := fa_ne A B C k l h
  refine ⟨-(binary A B C (-l) k)⁻¹, neg_ne_zero.mpr (inv_ne_zero hf), ?_⟩
  simp only [LabS.sc, LabS.pa]
  refine mk_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · ring
  · ring
  · rw [neg_mul_neg, inv_mul_cancel₀ hf]
  · ring

theorem ev_b :
    ∀ (A B C m n : ℝ), smoothSection A B C m n →
      ∃ c : ℝ, c ≠ 0 ∧ (⟨0, 0, 0, 1⟩ : Four) = LabS.sc c (LabS.pb A B C m n (-n, m)) := by
  intro A B C m n h
  have hf := fa_ne A B C m n h
  refine ⟨-(binary A B C (-n) m)⁻¹, neg_ne_zero.mpr (inv_ne_zero hf), ?_⟩
  simp only [LabS.sc, LabS.pb]
  refine mk_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · rw [neg_mul_neg, inv_mul_cancel₀ hf]

theorem par_a :
    ∀ (A B C k l : ℝ) (P : Four), smoothSection A B C k l → conic false A B C k l P →
      ∃ (p : ℝ × ℝ) (c : ℝ), p ≠ 0 ∧ c ≠ 0 ∧ P = LabS.sc c (LabS.pa A B C k l p) := by
  intro A B C k l P h hc
  have hf := fa_ne A B C k l h
  have hal := al_ne A B C k l h
  obtain ⟨_, h2⟩ := h
  obtain ⟨x, y, z, hP, hne, heq⟩ := hc
  rw [pack_false] at hP
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨hx, hy⟩ := hxy
    have hz : z ≠ 0 := by
      rcases hne with h0 | h0 | h0
      · exact absurd hx h0
      · exact absurd hy h0
      · exact h0
    refine ⟨(-l, k), -(z * (binary A B C (-l) k)⁻¹),
      hal, neg_ne_zero.mpr (mul_ne_zero hz (inv_ne_zero hf)), ?_⟩
    rw [hP, hx, hy]
    simp only [LabS.sc, LabS.pa]
    refine mk_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · ring
    · ring
    · rw [neg_mul_neg, mul_assoc, inv_mul_cancel₀ hf, mul_one]
    · ring
  · have hl : k * x + l * y ≠ 0 := by
      intro h0
      have hxy' : x ≠ 0 ∨ y ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact hxy hcon
      have hb := h2 x y hxy' h0
      rw [h0, mul_zero, add_zero] at heq
      exact hb heq
    have hF : binary A B C x y = -(z * (k * x + l * y)) := by linarith
    refine ⟨(x, y), (k * x + l * y)⁻¹, pair_ne x y hxy, inv_ne_zero hl, ?_⟩
    rw [hP]
    simp only [LabS.sc, LabS.pa]
    refine mk_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [inv_mul_cancel_left₀ hl]
    · rw [inv_mul_cancel_left₀ hl]
    · rw [hF, neg_neg, mul_comm z, inv_mul_cancel_left₀ hl]
    · ring

theorem par_b :
    ∀ (A B C m n : ℝ) (P : Four), smoothSection A B C m n → conic true A B C m n P →
      ∃ (q : ℝ × ℝ) (c : ℝ), q ≠ 0 ∧ c ≠ 0 ∧ P = LabS.sc c (LabS.pb A B C m n q) := by
  intro A B C m n P h hc
  have hf := fa_ne A B C m n h
  have hal := al_ne A B C m n h
  obtain ⟨_, h2⟩ := h
  obtain ⟨x, y, z, hP, hne, heq⟩ := hc
  rw [pack_true] at hP
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨hx, hy⟩ := hxy
    have hz : z ≠ 0 := by
      rcases hne with h0 | h0 | h0
      · exact absurd hx h0
      · exact absurd hy h0
      · exact h0
    refine ⟨(-n, m), -(z * (binary A B C (-n) m)⁻¹),
      hal, neg_ne_zero.mpr (mul_ne_zero hz (inv_ne_zero hf)), ?_⟩
    rw [hP, hx, hy]
    simp only [LabS.sc, LabS.pb]
    refine mk_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · ring
    · ring
    · ring
    · rw [neg_mul_neg, mul_assoc, inv_mul_cancel₀ hf, mul_one]
  · have hl : m * x + n * y ≠ 0 := by
      intro h0
      have hxy' : x ≠ 0 ∨ y ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact hxy hcon
      have hb := h2 x y hxy' h0
      rw [h0, mul_zero, add_zero] at heq
      exact hb heq
    have hF : binary A B C x y = -(z * (m * x + n * y)) := by linarith
    refine ⟨(x, y), (m * x + n * y)⁻¹, pair_ne x y hxy, inv_ne_zero hl, ?_⟩
    rw [hP]
    simp only [LabS.sc, LabS.pb]
    refine mk_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [inv_mul_cancel_left₀ hl]
    · rw [inv_mul_cancel_left₀ hl]
    · ring
    · rw [hF, neg_neg, mul_comm z, inv_mul_cancel_left₀ hl]

theorem b_last :
    ∀ (A B C m n : ℝ) (q : ℝ × ℝ) (c : ℝ), smoothSection A B C m n → q ≠ 0 → c ≠ 0 →
      LabS.dt (-n, m) q = 0 → samePoint (LabS.sc c (LabS.pb A B C m n q)) ⟨0, 0, 0, 1⟩ := by
  intro A B C m n q c h hq hc hd
  obtain ⟨_, h2⟩ := h
  have hl : m * q.1 + n * q.2 = 0 := by
    have hdt : LabS.dt (-n, m) q = -(m * q.1 + n * q.2) := by
      simp only [LabS.dt]
      ring
    rw [hdt] at hd
    exact neg_eq_zero.mp hd
  have hq' : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hq (Prod.ext hcon.1 hcon.2)
  have hF : binary A B C q.1 q.2 ≠ 0 := h2 q.1 q.2 hq' hl
  intro L
  have hv : val L (LabS.sc c (LabS.pb A B C m n q)) = L.v * (c * (-(binary A B C q.1 q.2))) := by
    simp only [val, LabS.sc, LabS.pb]
    linear_combination (L.x * c * q.1 + L.y * c * q.2) * hl
  have hv2 : val L ⟨0, 0, 0, 1⟩ = L.v := by
    simp only [val]
    ring
  simp only [onPlane]
  rw [hv, hv2]
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact h3
    · exfalso
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact hc h4
      · exact hF (neg_eq_zero.mp h4)
  · intro h0
    rw [h0, zero_mul]

end LabP

namespace LabC
open OMA.S_mo_304096

theorem kVsc (H X : Four) (c : ℝ) : val H (LabS.sc c X) = c * val H X := by
  simp only [val, LabS.sc]
  ring

theorem kE1 (A B C k l m n : ℝ) (p r s : ℝ × ℝ) :
    val (LabS.dd A B C k l m n p r) (LabS.pa A B C k l s) =
      -(binary A B C (-l) k) * LabS.dt p s * LabS.dt r s := by
  simp only [val, LabS.dd, LabS.pa, LabS.dt, binary]
  ring

theorem kE2 (A B C k l m n : ℝ) (p r q : ℝ × ℝ) :
    val (LabS.dd A B C k l m n p r) (LabS.pb A B C m n q) =
      -(LabS.dt p q * LabS.dt (LabS.ph A B C k l m n r) q) := by
  simp only [val, LabS.dd, LabS.pb, LabS.dt, LabS.ph, binary]
  ring

theorem kNorm (p : ℝ × ℝ) (hp : p ≠ 0) : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
  intro h
  apply hp
  have h1' : p.1 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
  have h2' : p.2 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
  have h1 : p.1 = 0 := (pow_eq_zero_iff (two_ne_zero)).mp h1'
  have h2 : p.2 = 0 := (pow_eq_zero_iff (two_ne_zero)).mp h2'
  exact Prod.ext (by rw [h1, Prod.fst_zero]) (by rw [h2, Prod.snd_zero])

theorem kDtne (u v w : ℝ × ℝ) (hu : u ≠ 0) (h1 : LabS.dt u v = 0) (h2 : LabS.dt v w ≠ 0) :
    LabS.dt u w ≠ 0 := by
  intro h3
  apply hu
  have k1 : u.1 * LabS.dt v w = 0 := by
    unfold LabS.dt at h1 h3 ⊢
    linear_combination v.1 * h3 - w.1 * h1
  have k2 : u.2 * LabS.dt v w = 0 := by
    unfold LabS.dt at h1 h3 ⊢
    linear_combination v.2 * h3 - w.2 * h1
  have e1 : u.1 = 0 := (mul_eq_zero.mp k1).resolve_right h2
  have e2 : u.2 = 0 := (mul_eq_zero.mp k2).resolve_right h2
  exact Prod.ext (by rw [e1, Prod.fst_zero]) (by rw [e2, Prod.snd_zero])

theorem kPhne (A B C k l m n : ℝ) (r : ℝ × ℝ) (hfa : binary A B C (-l) k ≠ 0)
    (hfb : binary A B C (-n) m ≠ 0) (hr : r ≠ 0) : LabS.ph A B C k l m n r ≠ 0 := by
  intro h
  apply hr
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [LabS.ph, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have k1 : binary A B C (-l) k * binary A B C (-n) m * r.1 = 0 := by
    unfold binary
    linear_combination (A * l * n - B * l * m + C * k * m) * h1 - (C * (l * m - k * n)) * h2
  have k2 : binary A B C (-l) k * binary A B C (-n) m * r.2 = 0 := by
    unfold binary
    linear_combination (A * l * n - B * k * n + C * k * m) * h2 - (A * (k * n - l * m)) * h1
  have e1 : r.1 = 0 := (mul_eq_zero.mp k1).resolve_left (mul_ne_zero hfa hfb)
  have e2 : r.2 = 0 := (mul_eq_zero.mp k2).resolve_left (mul_ne_zero hfa hfb)
  exact Prod.ext (by rw [e1, Prod.fst_zero]) (by rw [e2, Prod.snd_zero])

theorem kCommon (P D A1 A2 B1 B2 : Four) (hs : step P A1 A2 B1 B2) (hD : proper D)
    (h1 : onPlane D A1) (h2 : onPlane D A2) (h3 : onPlane D B1) :
    (∀ X, onPlane P X ↔ onPlane D X) ∧ onPlane D B2 := by
  unfold step at hs
  obtain ⟨_, _, _, hB, _, hU⟩ := hs
  have hS : ∀ X, onPlane P X ↔ onPlane D X := hU D hD h1 h2 h3
  exact ⟨hS, (hS B2).mp hB⟩

theorem dd_proper :
    ∀ (A B C k l m n : ℝ) (p r : ℝ × ℝ), binary A B C (-l) k ≠ 0 → p ≠ 0 → r ≠ 0 →
      proper (LabS.dd A B C k l m n p r) := by
  intro A B C k l m n p r hfa hp hr
  unfold proper
  by_cases h : LabS.dt p r = 0
  · refine ⟨LabS.pa A B C k l (-p.2, p.1), ?_⟩
    rw [kE1]
    have hs := kNorm p hp
    have hp' : LabS.dt p (-p.2, p.1) = p.1 ^ 2 + p.2 ^ 2 := by
      simp only [LabS.dt]
      ring
    have hq : LabS.dt r (-p.2, p.1) ≠ 0 := by
      intro hq
      apply hr
      simp only [LabS.dt] at h hq
      have k1 : (p.1 ^ 2 + p.2 ^ 2) * r.1 = 0 := by linear_combination p.1 * hq - p.2 * h
      have k2 : (p.1 ^ 2 + p.2 ^ 2) * r.2 = 0 := by linear_combination p.2 * hq + p.1 * h
      have e1 : r.1 = 0 := (mul_eq_zero.mp k1).resolve_left hs
      have e2 : r.2 = 0 := (mul_eq_zero.mp k2).resolve_left hs
      exact Prod.ext (by rw [e1, Prod.fst_zero]) (by rw [e2, Prod.snd_zero])
    rw [hp']
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hfa) hs) hq
  · refine ⟨LabS.pa A B C k l (p.1 + r.1, p.2 + r.2), ?_⟩
    rw [kE1]
    have h1 : LabS.dt p (p.1 + r.1, p.2 + r.2) = LabS.dt p r := by
      simp only [LabS.dt]
      ring
    have h2 : LabS.dt r (p.1 + r.1, p.2 + r.2) = -LabS.dt p r := by
      simp only [LabS.dt]
      ring
    rw [h1, h2]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hfa) h) (neg_ne_zero.mpr h)

theorem step_odd :
    ∀ (A B C k l m n : ℝ) (P : Four) (p1 p2 q1 q2 : ℝ × ℝ) (c1 c2 d1 d2 : ℝ),
      binary A B C (-l) k ≠ 0 → binary A B C (-n) m ≠ 0 → p1 ≠ 0 → p2 ≠ 0 →
      c1 ≠ 0 → c2 ≠ 0 → d1 ≠ 0 → d2 ≠ 0 →
      step P (LabS.sc c1 (LabS.pa A B C k l p1)) (LabS.sc c2 (LabS.pa A B C k l p2)) (LabS.sc d1 (LabS.pb A B C m n q1)) (LabS.sc d2 (LabS.pb A B C m n q2)) →
      LabS.dt (LabS.ph A B C k l m n p1) q1 = 0 → LabS.dt q1 q2 ≠ 0 →
      (∀ X, onPlane P X ↔ onPlane (LabS.dd A B C k l m n p2 p1) X) ∧ LabS.dt p2 q2 = 0 := by
  intro A B C k l m n P p1 p2 q1 q2 c1 c2 d1 d2 hfa hfb hp1 hp2 _ _ _ hd2 hs hinv hq
  have hD := dd_proper A B C k l m n p2 p1 hfa hp2 hp1
  have h1 : onPlane (LabS.dd A B C k l m n p2 p1) (LabS.sc c1 (LabS.pa A B C k l p1)) := by
    unfold onPlane
    rw [kVsc, kE1]
    simp only [LabS.dt]
    ring
  have h2 : onPlane (LabS.dd A B C k l m n p2 p1) (LabS.sc c2 (LabS.pa A B C k l p2)) := by
    unfold onPlane
    rw [kVsc, kE1]
    simp only [LabS.dt]
    ring
  have h3 : onPlane (LabS.dd A B C k l m n p2 p1) (LabS.sc d1 (LabS.pb A B C m n q1)) := by
    unfold onPlane
    rw [kVsc, kE2, hinv]
    ring
  obtain ⟨hS, h4⟩ := kCommon _ _ _ _ _ _ hs hD h1 h2 h3
  refine ⟨hS, ?_⟩
  unfold onPlane at h4
  rw [kVsc, kE2] at h4
  have hne : LabS.dt (LabS.ph A B C k l m n p1) q2 ≠ 0 :=
    kDtne _ _ _ (kPhne A B C k l m n p1 hfa hfb hp1) hinv hq
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hd2
  · rcases mul_eq_zero.mp (neg_eq_zero.mp h) with h' | h'
    · exact h'
    · exact absurd h' hne

theorem step_even :
    ∀ (A B C k l m n : ℝ) (P : Four) (p1 p2 q1 q2 : ℝ × ℝ) (c1 c2 d1 d2 : ℝ),
      binary A B C (-l) k ≠ 0 → binary A B C (-n) m ≠ 0 → p1 ≠ 0 → p2 ≠ 0 →
      c1 ≠ 0 → c2 ≠ 0 → d1 ≠ 0 → d2 ≠ 0 →
      step P (LabS.sc c1 (LabS.pa A B C k l p1)) (LabS.sc c2 (LabS.pa A B C k l p2)) (LabS.sc d1 (LabS.pb A B C m n q1)) (LabS.sc d2 (LabS.pb A B C m n q2)) →
      LabS.dt p1 q1 = 0 → LabS.dt q1 q2 ≠ 0 →
      (∀ X, onPlane P X ↔ onPlane (LabS.dd A B C k l m n p1 p2) X) ∧ LabS.dt (LabS.ph A B C k l m n p2) q2 = 0 := by
  intro A B C k l m n P p1 p2 q1 q2 c1 c2 d1 d2 hfa _ hp1 hp2 _ _ _ hd2 hs hinv hq
  have hD := dd_proper A B C k l m n p1 p2 hfa hp1 hp2
  have h1 : onPlane (LabS.dd A B C k l m n p1 p2) (LabS.sc c1 (LabS.pa A B C k l p1)) := by
    unfold onPlane
    rw [kVsc, kE1]
    simp only [LabS.dt]
    ring
  have h2 : onPlane (LabS.dd A B C k l m n p1 p2) (LabS.sc c2 (LabS.pa A B C k l p2)) := by
    unfold onPlane
    rw [kVsc, kE1]
    simp only [LabS.dt]
    ring
  have h3 : onPlane (LabS.dd A B C k l m n p1 p2) (LabS.sc d1 (LabS.pb A B C m n q1)) := by
    unfold onPlane
    rw [kVsc, kE2, hinv]
    ring
  obtain ⟨hS, h4⟩ := kCommon _ _ _ _ _ _ hs hD h1 h2 h3
  refine ⟨hS, ?_⟩
  unfold onPlane at h4
  rw [kVsc, kE2] at h4
  have hne : LabS.dt p1 q2 ≠ 0 := kDtne _ _ _ hp1 hinv hq
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hd2
  · rcases mul_eq_zero.mp (neg_eq_zero.mp h) with h' | h'
    · exact absurd h' hne
    · exact h'

end LabC

namespace LabA
open OMA.S_mo_304096

theorem result :
    type_of% @OMA.S_mo_304096.main := by
  intro A B C k l m n A₂ A₃ A₄ A₅ A₆ B₂ B₃ B₄ B₅ B₆ B₇ P₁ P₂ P₃ P₄ P₅ P₆ smA smB as bs av axz
    different distinctPlanes e₁ e₂ e₃ e₄ e₅ e₆
  have fa := LabP.fa_ne A B C k l smA
  have fb := LabP.fa_ne A B C m n smB
  have ha1 := LabP.al_ne A B C k l smA
  have hb1 := LabP.al_ne A B C m n smB
  have hA2 := as A₂ (by simp only [List.mem_cons, true_or])
  have hA3 := as A₃ (by simp only [List.mem_cons, true_or, or_true])
  have hA4 := as A₄ (by simp only [List.mem_cons, true_or, or_true])
  have hA5 := as A₅ (by simp only [List.mem_cons, true_or, or_true])
  have hA6 := as A₆ (by simp only [List.mem_cons, true_or, or_true])
  have hB2 := bs B₂ (by simp only [List.mem_cons, true_or])
  have hB3 := bs B₃ (by simp only [List.mem_cons, true_or, or_true])
  have hB4 := bs B₄ (by simp only [List.mem_cons, true_or, or_true])
  have hB5 := bs B₅ (by simp only [List.mem_cons, true_or, or_true])
  have hB6 := bs B₆ (by simp only [List.mem_cons, true_or, or_true])
  have hB7 := bs B₇ (by simp only [List.mem_cons, true_or, or_true])
  clear as bs
  obtain ⟨a2, c2, ha2, hc2, rfl⟩ := LabP.par_a A B C k l A₂ smA hA2
  obtain ⟨a3, c3, ha3, hc3, rfl⟩ := LabP.par_a A B C k l A₃ smA hA3
  obtain ⟨a4, c4, ha4, hc4, rfl⟩ := LabP.par_a A B C k l A₄ smA hA4
  obtain ⟨a5, c5, ha5, hc5, rfl⟩ := LabP.par_a A B C k l A₅ smA hA5
  obtain ⟨a6, c6, ha6, hc6, rfl⟩ := LabP.par_a A B C k l A₆ smA hA6
  obtain ⟨b2, d2, hb2, hd2, rfl⟩ := LabP.par_b A B C m n B₂ smB hB2
  obtain ⟨b3, d3, hb3, hd3, rfl⟩ := LabP.par_b A B C m n B₃ smB hB3
  obtain ⟨b4, d4, hb4, hd4, rfl⟩ := LabP.par_b A B C m n B₄ smB hB4
  obtain ⟨b5, d5, hb5, hd5, rfl⟩ := LabP.par_b A B C m n B₅ smB hB5
  obtain ⟨b6, d6, hb6, hd6, rfl⟩ := LabP.par_b A B C m n B₆ smB hB6
  obtain ⟨b7, d7, hb7, hd7, rfl⟩ := LabP.par_b A B C m n B₇ smB hB7
  obtain ⟨c1, hc1, hu⟩ := LabP.eu_a A B C k l smA
  obtain ⟨d1, hd1, hv⟩ := LabP.ev_b A B C m n smB
  obtain ⟨df1, df2, df3, df4, df5, df6⟩ := different
  rw [hu] at av e₁ e₆
  rw [hv] at df1 e₁
  have db12 := LabG.ne_pb A B C m n (-n, m) b2 d1 d2 hb1 hb2 hd1 hd2 df1
  have db23 := LabG.ne_pb A B C m n b2 b3 d2 d3 hb2 hb3 hd2 hd3 df2
  have db34 := LabG.ne_pb A B C m n b3 b4 d3 d4 hb3 hb4 hd3 hd4 df3
  have db45 := LabG.ne_pb A B C m n b4 b5 d4 d5 hb4 hb5 hd4 hd5 df4
  have db56 := LabG.ne_pb A B C m n b5 b6 d5 d6 hb5 hb6 hd5 hd6 df5
  have db67 := LabG.ne_pb A B C m n b6 b7 d6 d7 hb6 hb7 hd6 hd7 df6
  have da26 := LabG.ne_pa A B C k l a2 a6 c2 c6 ha2 ha6 hc2 hc6 axz
  have da31 := LabG.ne_pa A B C k l a3 (-l, k) c3 c1 ha3 ha1 hc3 hc1 av
  have da13 : LabS.dt (-l, k) a3 ≠ 0 := by
    rw [LabG.dt_swap]
    exact neg_ne_zero.mpr da31
  have i1 := LabR.ph_al A B C k l m n
  obtain ⟨s1, i2⟩ := LabC.step_odd A B C k l m n P₁ (-l, k) a2 (-n, m) b2 c1 c2 d1 d2
    fa fb ha1 ha2 hc1 hc2 hd1 hd2 e₁ i1 db12
  obtain ⟨s2, i3⟩ := LabC.step_even A B C k l m n P₂ a2 a3 b2 b3 c2 c3 d2 d3
    fa fb ha2 ha3 hc2 hc3 hd2 hd3 e₂ i2 db23
  obtain ⟨s3, i4⟩ := LabC.step_odd A B C k l m n P₃ a3 a4 b3 b4 c3 c4 d3 d4
    fa fb ha3 ha4 hc3 hc4 hd3 hd4 e₃ i3 db34
  obtain ⟨s4, i5⟩ := LabC.step_even A B C k l m n P₄ a4 a5 b4 b5 c4 c5 d4 d5
    fa fb ha4 ha5 hc4 hc5 hd4 hd5 e₄ i4 db45
  obtain ⟨s5, i6⟩ := LabC.step_odd A B C k l m n P₅ a5 a6 b5 b6 c5 c6 d5 d6
    fa fb ha5 ha6 hc5 hc6 hd5 hd6 e₅ i5 db56
  obtain ⟨s6, i7⟩ := LabC.step_even A B C k l m n P₆ a6 (-l, k) b6 b7 c6 c1 d6 d7
    fa fb ha6 ha1 hc6 hc1 hd6 hd7 e₆ i6 db67
  have hph := LabR.ph_ne A B C k l m n (-l, k) fa fb ha1
  have hb17 := LabG.dt_par (LabS.ph A B C k l m n (-l, k)) (-n, m) b7 hph i1 i7
  refine ⟨LabP.b_last A B C m n b7 d7 smB hb7 hd7 hb17, ?_⟩
  refine ⟨LabS.cb (LabS.dt a4 a6 * LabS.dt a5 a3) (-(LabS.dt a2 a6 * LabS.dt (-l, k) a3))
    (LabS.dd A B C k l m n a2 (-l, k)) (LabS.dd A B C k l m n a4 a5), ?_, ?_⟩
  · obtain ⟨X, hX1, hX4⟩ := distinctPlanes
    refine ⟨X, ?_⟩
    have h1 : val (LabS.dd A B C k l m n a2 (-l, k)) X = 0 := (s1 X).1 hX1
    have h4 : val (LabS.dd A B C k l m n a4 a5) X ≠ 0 := fun h => hX4 ((s4 X).2 h)
    rw [LabR.val_cb, h1, mul_zero, zero_add]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero da26 da13)) h4
  · intro X hX
    show val _ X = 0
    rw [LabR.val_cb]
    rcases hX with ⟨h1, h4⟩ | ⟨h2, h5⟩ | ⟨h3, h6⟩
    · have q1 : val (LabS.dd A B C k l m n a2 (-l, k)) X = 0 := (s1 X).1 h1
      have q4 : val (LabS.dd A B C k l m n a4 a5) X = 0 := (s4 X).1 h4
      rw [q1, q4, mul_zero, mul_zero, add_zero]
    · have q2 : val (LabS.dd A B C k l m n a2 a3) X = 0 := (s2 X).1 h2
      have q5 : val (LabS.dd A B C k l m n a6 a5) X = 0 := (s5 X).1 h5
      rw [LabR.ten25 A B C k l m n (-l, k) a2 a3 a4 a5 a6 X, q2, q5, mul_zero, mul_zero, add_zero]
    · have q3 : val (LabS.dd A B C k l m n a4 a3) X = 0 := (s3 X).1 h3
      have q6 : val (LabS.dd A B C k l m n a6 (-l, k)) X = 0 := (s6 X).1 h6
      rw [LabR.ten36 A B C k l m n (-l, k) a2 a3 a4 a5 a6 X, q3, q6, mul_zero, mul_zero, add_zero]

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_304096.main := LabA.result
