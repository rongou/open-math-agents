import OMAStatements.S_mo_361991

namespace OMA.S_mo_361991.Proof

open OMA.S_mo_361991 Polynomial

section PolyHelpers

variable {R : Type*} [CommRing R]

private theorem coeff_add' (p q : Polynomial R) (k : ℕ) :
    (p + q).coeff k = p.coeff k + q.coeff k := by
  cases p; cases q; rfl

private theorem coeff_X_mul' (p : Polynomial R) (n : ℕ) :
    (X * p).coeff (n + 1) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, coeff_add', coeff_add', ihp, ihq]
  | monomial m a =>
    have hmul : X * monomial m a = monomial (m + 1) a := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
      ring
    rw [hmul, coeff_monomial, coeff_monomial]
    simp

private theorem X_mul_inj {p q : Polynomial R} (h : X * p = X * q) : p = q := by
  apply Polynomial.ext
  intro n
  have hn := congrArg (fun f : Polynomial R => f.coeff (n + 1)) h
  rw [coeff_X_mul', coeff_X_mul'] at hn
  exact hn

private theorem eval_zero_split (p : Polynomial R) :
    ∃ h : Polynomial R, p = C (p.eval 0) + X * h := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨hp, hpeq⟩
    rcases ihq with ⟨hq, hqeq⟩
    refine ⟨hp + hq, ?_⟩
    rw [eval_add, map_add, mul_add]
    calc
      p + q = (C (p.eval 0) + X * hp) + (C (q.eval 0) + X * hq) := by rw [← hpeq, ← hqeq]
      _ = C (p.eval 0) + C (q.eval 0) + (X * hp + X * hq) := by ring
  | monomial m a =>
    cases m with
    | zero =>
      refine ⟨0, ?_⟩
      rw [← C_mul_X_pow_eq_monomial]
      simp
    | succ k =>
      refine ⟨monomial k a, ?_⟩
      have hmul : monomial (k + 1) a = X * monomial k a := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
        ring
      have hev : (monomial (k + 1) a).eval 0 = 0 := by
        rw [hmul, eval_mul, eval_X, zero_mul]
      rw [hev, map_zero, zero_add, hmul]

private theorem exists_X_mul_of_eval_zero {p : Polynomial R} (hp : p.eval 0 = 0) :
    ∃ h : Polynomial R, p = X * h := by
  rcases eval_zero_split p with ⟨h, heq⟩
  rw [hp, map_zero, zero_add] at heq
  exact ⟨h, heq⟩

private theorem lin_poly_eq_iff {K : Type*} [CommRing K] {a₁ b₁ a₂ b₂ : K} :
    C a₁ + C b₁ * X = C a₂ + C b₂ * X ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Polynomial K => f.coeff 0) h
    have h1 := congrArg (fun f : Polynomial K => f.coeff 1) h
    rw [coeff_add', coeff_add', coeff_C, coeff_C,
      ← pow_one X, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial] at h0 h1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end PolyHelpers

section MainParts

variable {K : Type*} [CommRing K]

private theorem exactness_U0 :
    (∀ α₁ β₁ α₂ β₂ : ChartRing K, dBeta0 α₁ β₁ = dBeta0 α₂ β₂ → α₁ = α₂ ∧ β₁ = β₂) ∧
    (∀ p : Polynomial K, ∃ fg : ChartRing K × ChartRing K, q0 fg = p) ∧
    (∀ fg : ChartRing K × ChartRing K, q0 fg = 0 ↔ ∃ α β : ChartRing K, dBeta0 α β = fg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α₁ β₁ α₂ β₂ h
    unfold dBeta0 at h
    have h1 : α₁ = α₂ := congrArg Prod.fst h
    have h2 : C (X : Polynomial K) * α₁ + X * β₁ = C (X : Polynomial K) * α₂ + X * β₂ :=
      congrArg Prod.snd h
    subst h1
    have hX : X * β₁ = X * β₂ := add_left_cancel h2
    exact ⟨rfl, X_mul_inj hX⟩
  · intro p
    refine ⟨(0, C p), ?_⟩
    unfold q0
    simp
  · rintro ⟨f, g⟩
    constructor
    · intro hq
      unfold q0 at hq
      have hev : (g - C (X : Polynomial K) * f).eval 0 = 0 := by
        rw [eval_sub, eval_mul, eval_C]
        exact hq
      rcases exists_X_mul_of_eval_zero hev with ⟨β, hβ⟩
      refine ⟨f, β, ?_⟩
      unfold dBeta0
      refine Prod.ext rfl ?_
      calc
        C (X : Polynomial K) * f + X * β = C (X : Polynomial K) * f + (g - C (X : Polynomial K) * f) := by
          rw [← hβ]
        _ = g := by ring
    · rintro ⟨α, β, h⟩
      unfold dBeta0 at h
      have hf : α = f := congrArg Prod.fst h
      have hg : C (X : Polynomial K) * α + X * β = g := congrArg Prod.snd h
      unfold q0
      rw [← hg, ← hf, eval_add, eval_mul, eval_mul, eval_C, eval_X, zero_mul, add_zero, sub_self]

private theorem exactness_U1 :
    (∀ γ₁ δ₁ γ₂ δ₂ : ChartRing K, dBeta1 γ₁ δ₁ = dBeta1 γ₂ δ₂ → γ₁ = γ₂ ∧ δ₁ = δ₂) ∧
    (∀ p : Polynomial K, ∃ fg : ChartRing K × ChartRing K, q1 fg = p) ∧
    (∀ fg : ChartRing K × ChartRing K, q1 fg = 0 ↔ ∃ γ δ : ChartRing K, dBeta1 γ δ = fg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ₁ δ₁ γ₂ δ₂ h
    unfold dBeta1 at h
    have h1 : γ₁ = γ₂ := congrArg Prod.snd h
    have h2 : C (X : Polynomial K) * γ₁ + X * δ₁ = C (X : Polynomial K) * γ₂ + X * δ₂ :=
      congrArg Prod.fst h
    subst h1
    have hX : X * δ₁ = X * δ₂ := add_left_cancel h2
    exact ⟨rfl, X_mul_inj hX⟩
  · intro p
    refine ⟨(-C p, 0), ?_⟩
    unfold q1
    simp
  · rintro ⟨f, g⟩
    constructor
    · intro hq
      unfold q1 at hq
      have hev : (f - C (X : Polynomial K) * g).eval 0 = 0 := by
        rw [eval_sub, eval_mul, eval_C]
        have : (X : Polynomial K) * g.eval 0 = f.eval 0 := sub_eq_zero.mp hq
        rw [this, sub_self]
      rcases exists_X_mul_of_eval_zero hev with ⟨δ, hδ⟩
      refine ⟨g, δ, ?_⟩
      unfold dBeta1
      refine Prod.ext ?_ rfl
      calc
        C (X : Polynomial K) * g + X * δ = C (X : Polynomial K) * g + (f - C (X : Polynomial K) * g) := by
          rw [← hδ]
        _ = f := by ring
    · rintro ⟨γ, δ, h⟩
      unfold dBeta1 at h
      have hg : γ = g := congrArg Prod.snd h
      have hf : C (X : Polynomial K) * γ + X * δ = f := congrArg Prod.fst h
      unfold q1
      rw [← hf, ← hg, eval_add, eval_mul, eval_mul, eval_C, eval_X, zero_mul, add_zero, sub_self]

private theorem overlap_compat (f g u v X Y : K) (hY : Y = u * X) (hvu : v * u = 1) :
    (v * g - f) * Y = (g - u * f) * X := by
  rw [hY]
  calc
    (v * g - f) * (u * X) = (v * u) * g * X - u * f * X := by ring
    _ = 1 * g * X - u * f * X := by rw [hvu]
    _ = (g - u * f) * X := by ring

private theorem unique_lift (a b c d : K) :
    (q0 (constVec c d) = sectionU0 a b ∧ q1 (constVec c d) = sectionU1 a b) ↔
      (c = -b ∧ d = a) := by
  have hq0 : q0 (constVec c d) = C d + C (-c) * X := by
    unfold q0 constVec
    simp only [eval_C, map_neg]
    ring
  have hq1 : q1 (constVec c d) = C (-c) + C d * X := by
    unfold q1 constVec
    simp only [eval_C, map_neg]
    ring
  have hs0 : sectionU0 a b = C a + C b * X := rfl
  have hs1 : sectionU1 a b = C b + C a * X := by
    unfold sectionU1; ring
  rw [hq0, hq1, hs0, hs1, lin_poly_eq_iff, lin_poly_eq_iff]
  constructor
  · rintro ⟨⟨hd, hnc⟩, _⟩
    exact ⟨by rw [← hnc]; ring, hd⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, by ring⟩, ⟨by ring, rfl⟩⟩

private theorem dual_deformation_props :
    (∀ c₁ d₁ c₂ d₂ : K, ∀ p : DualNum K × DualNum K,
        infTranslate c₁ d₁ (infTranslate c₂ d₂ p) = infTranslate (c₁ + c₂) (d₁ + d₂) p) ∧
    (∀ c d : K, ∀ p : DualNum K × DualNum K,
        infTranslate c d (infTranslate (-c) (-d) p) = p ∧
        infTranslate (-c) (-d) (infTranslate c d p) = p) ∧
    (∀ c d : K, ∀ x' y' X Y : DualNum K,
        movingBlowupEq c d (infTranslate c d (x', y')).1 (infTranslate c d (x', y')).2 X Y ↔
          trivialBlowupEq x' y' X Y) ∧
    (∀ c d : K, ∀ x y X Y : DualNum K,
        movingBlowupEq c d x y X Y → x.re * Y.re = y.re * X.re) ∧
    (∀ a b x y u v : K,
        (movingBlowupEq (-b) a ⟨x, 0⟩ ⟨y, a + b * u⟩ (dualOfBase 1) (dualOfBase u) ↔ y = x * u) ∧
        (movingBlowupEq (-b) a ⟨x, -(a * v + b)⟩ ⟨y, 0⟩ (dualOfBase v) (dualOfBase 1) ↔
          x = y * v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ d₁ c₂ d₂ ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
    unfold infTranslate dualAdd dualEps
    refine Prod.ext (DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩)
      (DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩)
  · intro c d ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
    unfold infTranslate dualAdd dualEps
    constructor
    · refine Prod.ext (DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩)
        (DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩)
    · refine Prod.ext (DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩)
        (DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩)
  · intro c d ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨X1, X2⟩ ⟨Y1, Y2⟩
    unfold movingBlowupEq trivialBlowupEq infTranslate dualAdd dualSub dualEps
    have hx : (⟨x1 + 0 - 0, x2 + c - c⟩ : DualNum K) = ⟨x1, x2⟩ := by
      exact DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩
    have hy : (⟨y1 + 0 - 0, y2 + d - d⟩ : DualNum K) = ⟨y1, y2⟩ := by
      exact DualNum.mk.injEq .. |>.mpr ⟨by ring, by ring⟩
    rw [hx, hy]
  · intro c d ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨X1, X2⟩ ⟨Y1, Y2⟩ h
    unfold movingBlowupEq dualMul dualSub dualEps at h
    have hre := congrArg DualNum.re h
    dsimp only at hre
    calc
      x1 * Y1 = (x1 - 0) * Y1 := by ring
      _ = (y1 - 0) * X1 := hre
      _ = y1 * X1 := by ring
  · intro a b x y u v
    constructor
    · unfold movingBlowupEq dualMul dualSub dualEps dualOfBase
      rw [DualNum.mk.injEq]
      constructor
      · rintro ⟨hre, _⟩
        calc
          y = (y - 0) * 1 := by ring
          _ = (x - 0) * u := hre.symm
          _ = x * u := by ring
      · intro h
        rw [h]
        exact ⟨by ring, by ring⟩
    · unfold movingBlowupEq dualMul dualSub dualEps dualOfBase
      rw [DualNum.mk.injEq]
      constructor
      · rintro ⟨hre, _⟩
        calc
          x = (x - 0) * 1 := by ring
          _ = (y - 0) * v := hre
          _ = y * v := by ring
      · intro h
        rw [h]
        exact ⟨by ring, by ring⟩

private theorem constVec_in_tangent_iff (c d : K) :
    (∃ α β : ChartRing K, dBeta0 α β = constVec c d) ↔ (c = 0 ∧ d = 0) := by
  rw [← exactness_U0.2.2 (constVec c d)]
  have hq0 : q0 (constVec c d) = C d + C (-c) * X := by
    unfold q0 constVec
    simp only [eval_C, map_neg]
    ring
  have h0 : (0 : Polynomial K) = C 0 + C 0 * X := by simp
  rw [hq0, h0, lin_poly_eq_iff]
  constructor
  · rintro ⟨hd, hnc⟩
    exact ⟨by rw [← neg_neg c, hnc, neg_zero], hd⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, neg_zero⟩

end MainParts

end OMA.S_mo_361991.Proof

theorem OMA.solution : type_of% @OMA.S_mo_361991.main := by
  intro K _
  exact ⟨⟨OMA.S_mo_361991.Proof.exactness_U0,
          OMA.S_mo_361991.Proof.exactness_U1,
          OMA.S_mo_361991.Proof.overlap_compat⟩,
         OMA.S_mo_361991.Proof.unique_lift,
         OMA.S_mo_361991.Proof.dual_deformation_props,
         OMA.S_mo_361991.Proof.constVec_in_tangent_iff⟩
