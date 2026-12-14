import OMAStatements.S_mo_405861
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_405861

/-! ### Section 1: Normalization & Group-Conjugation Helpers -/

private lemma conj_one {G : Type*} [Group G] (g : G) : g⁻¹ * 1 * g = 1 := by group

private lemma conj_mul {G : Type*} [Group G] (g x y : G) :
    g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group

private lemma conj_comp {G : Type*} [Group G] (g h x : G) :
    (g * h)⁻¹ * x * (g * h) = h⁻¹ * (g⁻¹ * x * g) * h := by group

private lemma conj_eq_iff {G : Type*} [Group G] (g x y : G) :
    g⁻¹ * x * g = y ↔ x = g * y * g⁻¹ := by
  constructor <;> intro h
  · rw [← h]; group
  · rw [h]; group

private lemma dprTheta_one_left {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (x h : G) :
    dprTheta ω x 1 h = 1 := by
  unfold dprTheta
  simp only [one_mul, inv_one, mul_one, (hω.2 _ _).1, (hω.2 _ _).2.1, inv_one]

private lemma dprTheta_one_right {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (x g : G) :
    dprTheta ω x g 1 = 1 := by
  unfold dprTheta
  simp only [mul_one, (hω.2 _ _).2.1, (hω.2 _ _).2.2, inv_one]

private lemma dprTheta_x_one {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (g h : G) :
    dprTheta ω 1 g h = 1 := by
  unfold dprTheta
  simp only [conj_one, (hω.2 _ _).1, (hω.2 _ _).2.1, (hω.2 _ _).2.2, one_mul, inv_one]

private lemma dprGamma_one {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (x y : G) :
    dprGamma ω 1 x y = 1 := by
  unfold dprGamma
  simp only [inv_one, one_mul, mul_one, (hω.2 _ _).1, (hω.2 _ _).2.1, (hω.2 _ _).2.2, inv_one]

private lemma dprGamma_x_one {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (g y : G) :
    dprGamma ω g 1 y = 1 := by
  unfold dprGamma
  simp only [conj_one, (hω.2 _ _).1, (hω.2 _ _).2.1, one_mul, inv_one]

private lemma dprGamma_y_one {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (g x : G) :
    dprGamma ω g x 1 = 1 := by
  unfold dprGamma
  simp only [mul_one, inv_mul_cancel, (hω.2 _ _).2.1, (hω.2 _ _).2.2, inv_one]

/-! ### Section 2: Core 3-Cocycle Identities in `Kˣ` -/

/-- Associativity 2-cocycle identity for `dprTheta` (4 shuffle 3-cocycles). -/
private lemma dprTheta_cocycle {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (x g h k : G) :
    dprTheta ω x g h * dprTheta ω x (g * h) k =
      dprTheta ω (g⁻¹ * x * g) h k * dprTheta ω x g (h * k) := by
  let x1 := g⁻¹ * x * g
  let x2 := (g * h)⁻¹ * x * (g * h)
  let x3 := (g * h * k)⁻¹ * x * (g * h * k)
  have hx2 : h⁻¹ * x1 * h = x2 := by dsimp only [x1, x2]; group
  have hx3a : (h * k)⁻¹ * x1 * (h * k) = x3 := by dsimp only [x1, x3]; group
  have hx3b : (g * (h * k))⁻¹ * x * (g * (h * k)) = x3 := by dsimp only [x3]; group
  have hgx1 : g * x1 = x * g := by dsimp only [x1]; group
  have hghx2 : g * h * x2 = x * (g * h) := by dsimp only [x2]; group
  have hhx2 : h * x2 = x1 * h := by dsimp only [x1, x2]; group
  have hkx3 : k * x3 = x2 * k := by dsimp only [x2, x3]; group
  have hhkx3 : h * k * x3 = x1 * (h * k) := by dsimp only [x1, x3]; group
  have c1 := hω.1 x g h k
  have c2 := hω.1 g x1 h k
  have c3 := hω.1 g h x2 k
  have c4 := hω.1 g h k x3
  rw [hgx1] at c2
  rw [hhx2] at c3
  rw [hkx3] at c4
  have hcomb :
      (ω g h k * ω x (g * h) k * ω x g h) *
      (ω (x * g) h k * ω g x1 (h * k)) *
      (ω h x2 k * ω g (x1 * h) k * ω g h x2) *
      (ω (g * h) k x3 * ω g h (x2 * k)) =
      (ω (x * g) h k * ω x g (h * k)) *
      (ω x1 h k * ω g (x1 * h) k * ω g x1 h) *
      (ω (g * h) x2 k * ω g h (x2 * k)) *
      (ω h k x3 * ω g (h * k) x3 * ω g h k) := by
    rw [c1, ← c2, c3, ← c4]
  unfold dprTheta
  rw [show g⁻¹ * x * g = x1 from rfl,
      show (g * h)⁻¹ * x * (g * h) = x2 from rfl,
      show (g * h * k)⁻¹ * x * (g * h * k) = x3 from rfl,
      hx2, hx3a, hx3b]
  apply mul_right_cancel (b :=
    ω g x1 h * ω (g * h) x2 k * ω h x2 k * ω g x1 (h * k) *
    ω g h k * ω (x * g) h k * ω g (x1 * h) k * ω g h (x2 * k))
  apply Units.ext
  have hc := congrArg Units.val hcomb
  simp only [Units.val_mul] at hc ⊢
  have inv1 : ((ω g x1 h)⁻¹ : Kˣ).val * (ω g x1 h).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have inv2 : ((ω (g * h) x2 k)⁻¹ : Kˣ).val * (ω (g * h) x2 k).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have inv3 : ((ω h x2 k)⁻¹ : Kˣ).val * (ω h x2 k).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have inv4 : ((ω g x1 (h * k))⁻¹ : Kˣ).val * (ω g x1 (h * k)).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  calc
    (ω x g h).val * (ω g h x2).val * ((ω g x1 h)⁻¹ : Kˣ).val *
        ((ω x (g * h) k).val * (ω (g * h) k x3).val * ((ω (g * h) x2 k)⁻¹ : Kˣ).val) *
        ((ω g x1 h).val * (ω (g * h) x2 k).val * (ω h x2 k).val * (ω g x1 (h * k)).val *
          (ω g h k).val * (ω (x * g) h k).val * (ω g (x1 * h) k).val * (ω g h (x2 * k)).val)
      = (((ω g x1 h)⁻¹ : Kˣ).val * (ω g x1 h).val) *
        (((ω (g * h) x2 k)⁻¹ : Kˣ).val * (ω (g * h) x2 k).val) *
        ((ω g h k).val * (ω x (g * h) k).val * (ω x g h).val *
          ((ω (x * g) h k).val * (ω g x1 (h * k)).val) *
          ((ω h x2 k).val * (ω g (x1 * h) k).val * (ω g h x2).val) *
          ((ω (g * h) k x3).val * (ω g h (x2 * k)).val)) := by ring
    _ = 1 * 1 *
        ((ω (x * g) h k).val * (ω x g (h * k)).val *
          ((ω x1 h k).val * (ω g (x1 * h) k).val * (ω g x1 h).val) *
          ((ω (g * h) x2 k).val * (ω g h (x2 * k)).val) *
          ((ω h k x3).val * (ω g (h * k) x3).val * (ω g h k).val)) := by rw [inv1, inv2, hc]
    _ = (((ω h x2 k)⁻¹ : Kˣ).val * (ω h x2 k).val) *
        (((ω g x1 (h * k))⁻¹ : Kˣ).val * (ω g x1 (h * k)).val) *
        ((ω (x * g) h k).val * (ω x g (h * k)).val *
          ((ω x1 h k).val * (ω g (x1 * h) k).val * (ω g x1 h).val) *
          ((ω (g * h) x2 k).val * (ω g h (x2 * k)).val) *
          ((ω h k x3).val * (ω g (h * k) x3).val * (ω g h k).val)) := by rw [inv3, inv4]
    _ = (ω x1 h k).val * (ω h k x3).val * ((ω h x2 k)⁻¹ : Kˣ).val *
        ((ω x g (h * k)).val * (ω g (h * k) x3).val * ((ω g x1 (h * k))⁻¹ : Kˣ).val) *
        ((ω g x1 h).val * (ω (g * h) x2 k).val * (ω h x2 k).val * (ω g x1 (h * k)).val *
          (ω g h k).val * (ω (x * g) h k).val * (ω g (x1 * h) k).val * (ω g h (x2 * k)).val) := by ring

/-- Compatibility of `dprTheta` and `dprGamma` for multiplicativity of `Δ` (6 shuffle 3-cocycles). -/
private lemma dprTheta_dprGamma_compat {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (g h u v : G) :
    dprTheta ω (u * v) g h * dprGamma ω (g * h) u v =
      dprGamma ω g u v * dprGamma ω h (g⁻¹ * u * g) (g⁻¹ * v * g) *
        dprTheta ω u g h * dprTheta ω v g h := by
  let u1 := g⁻¹ * u * g
  let v1 := g⁻¹ * v * g
  let u2 := (g * h)⁻¹ * u * (g * h)
  let v2 := (g * h)⁻¹ * v * (g * h)
  have hu2 : h⁻¹ * u1 * h = u2 := by dsimp only [u1, u2]; group
  have hv2 : h⁻¹ * v1 * h = v2 := by dsimp only [v1, v2]; group
  have huv1 : g⁻¹ * (u * v) * g = u1 * v1 := by dsimp only [u1, v1]; group
  have huv2 : (g * h)⁻¹ * (u * v) * (g * h) = u2 * v2 := by dsimp only [u2, v2]; group
  have hgu1 : g * u1 = u * g := by dsimp only [u1]; group
  have hgv1 : g * v1 = v * g := by dsimp only [v1]; group
  have hhv2 : h * v2 = v1 * h := by dsimp only [v1, v2]; group
  have hhu2 : h * u2 = u1 * h := by dsimp only [u1, u2]; group
  have c1 := hω.1 u v g h
  have c2 := hω.1 u g v1 h
  have c3 := hω.1 u g h v2
  have c4 := hω.1 g u1 v1 h
  have c5 := hω.1 g u1 h v2
  have c6 := hω.1 g h u2 v2
  rw [hgv1] at c2
  rw [hhv2] at c3
  rw [hgu1] at c4
  rw [hgu1, hhv2] at c5
  rw [hhu2] at c6
  have hcomb :
      (ω (u * v) g h * ω u v (g * h)) *
      (ω g v1 h * ω u (v * g) h * ω u g v1) *
      (ω (u * g) h v2 * ω u g (v1 * h)) *
      (ω (u * g) v1 h * ω g u1 (v1 * h)) *
      (ω u1 h v2 * ω g (u1 * h) v2 * ω g u1 h) *
      (ω (g * h) u2 v2 * ω g h (u2 * v2)) =
      (ω v g h * ω u (v * g) h * ω u v g) *
      (ω (u * g) v1 h * ω u g (v1 * h)) *
      (ω g h v2 * ω u (g * h) v2 * ω u g h) *
      (ω u1 v1 h * ω g (u1 * v1) h * ω g u1 v1) *
      (ω (u * g) h v2 * ω g u1 (v1 * h)) *
      (ω h u2 v2 * ω g (u1 * h) v2 * ω g h u2) := by
    rw [← c1, c2, ← c3, ← c4, c5, ← c6]
  unfold dprTheta dprGamma
  rw [huv1, huv2, hu2, hv2,
      show g⁻¹ * u * g = u1 from rfl, show g⁻¹ * v * g = v1 from rfl,
      show (g * h)⁻¹ * u * (g * h) = u2 from rfl, show (g * h)⁻¹ * v * (g * h) = v2 from rfl]
  apply mul_right_cancel (b :=
    ω g (u1 * v1) h * ω u (g * h) v2 * ω u g v1 * ω u1 h v2 * ω g u1 h * ω g v1 h *
    ω u (v * g) h * ω (u * g) h v2 * ω u g (v1 * h) * ω (u * g) v1 h * ω g u1 (v1 * h) *
    ω g (u1 * h) v2)
  apply Units.ext
  have hc := congrArg Units.val hcomb
  simp only [Units.val_mul] at hc ⊢
  have i1 : ((ω g (u1 * v1) h)⁻¹ : Kˣ).val * (ω g (u1 * v1) h).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i2 : ((ω u (g * h) v2)⁻¹ : Kˣ).val * (ω u (g * h) v2).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i3 : ((ω u g v1)⁻¹ : Kˣ).val * (ω u g v1).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i4 : ((ω u1 h v2)⁻¹ : Kˣ).val * (ω u1 h v2).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i5 : ((ω g u1 h)⁻¹ : Kˣ).val * (ω g u1 h).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i6 : ((ω g v1 h)⁻¹ : Kˣ).val * (ω g v1 h).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  calc
    (ω (u * v) g h).val * (ω g h (u2 * v2)).val * ((ω g (u1 * v1) h)⁻¹ : Kˣ).val *
        ((ω u v (g * h)).val * (ω (g * h) u2 v2).val * ((ω u (g * h) v2)⁻¹ : Kˣ).val) *
        ((ω g (u1 * v1) h).val * (ω u (g * h) v2).val * (ω u g v1).val * (ω u1 h v2).val *
          (ω g u1 h).val * (ω g v1 h).val * (ω u (v * g) h).val * (ω (u * g) h v2).val *
          (ω u g (v1 * h)).val * (ω (u * g) v1 h).val * (ω g u1 (v1 * h)).val * (ω g (u1 * h) v2).val)
      = (((ω g (u1 * v1) h)⁻¹ : Kˣ).val * (ω g (u1 * v1) h).val) *
        (((ω u (g * h) v2)⁻¹ : Kˣ).val * (ω u (g * h) v2).val) *
        ((ω (u * v) g h).val * (ω u v (g * h)).val *
          ((ω g v1 h).val * (ω u (v * g) h).val * (ω u g v1).val) *
          ((ω (u * g) h v2).val * (ω u g (v1 * h)).val) *
          ((ω (u * g) v1 h).val * (ω g u1 (v1 * h)).val) *
          ((ω u1 h v2).val * (ω g (u1 * h) v2).val * (ω g u1 h).val) *
          ((ω (g * h) u2 v2).val * (ω g h (u2 * v2)).val)) := by ring
    _ = 1 * 1 *
        ((ω v g h).val * (ω u (v * g) h).val * (ω u v g).val *
          ((ω (u * g) v1 h).val * (ω u g (v1 * h)).val) *
          ((ω g h v2).val * (ω u (g * h) v2).val * (ω u g h).val) *
          ((ω u1 v1 h).val * (ω g (u1 * v1) h).val * (ω g u1 v1).val) *
          ((ω (u * g) h v2).val * (ω g u1 (v1 * h)).val) *
          ((ω h u2 v2).val * (ω g (u1 * h) v2).val * (ω g h u2).val)) := by rw [i1, i2, hc]
    _ = (((ω u g v1)⁻¹ : Kˣ).val * (ω u g v1).val) *
        (((ω u1 h v2)⁻¹ : Kˣ).val * (ω u1 h v2).val) *
        (((ω g u1 h)⁻¹ : Kˣ).val * (ω g u1 h).val) *
        (((ω g v1 h)⁻¹ : Kˣ).val * (ω g v1 h).val) *
        ((ω v g h).val * (ω u (v * g) h).val * (ω u v g).val *
          ((ω (u * g) v1 h).val * (ω u g (v1 * h)).val) *
          ((ω g h v2).val * (ω u (g * h) v2).val * (ω u g h).val) *
          ((ω u1 v1 h).val * (ω g (u1 * v1) h).val * (ω g u1 v1).val) *
          ((ω (u * g) h v2).val * (ω g u1 (v1 * h)).val) *
          ((ω h u2 v2).val * (ω g (u1 * h) v2).val * (ω g h u2).val)) := by rw [i3, i4, i5, i6]; ring
    _ = (ω u v g).val * (ω g u1 v1).val * ((ω u g v1)⁻¹ : Kˣ).val *
        ((ω u1 v1 h).val * (ω h u2 v2).val * ((ω u1 h v2)⁻¹ : Kˣ).val) *
        ((ω u g h).val * (ω g h u2).val * ((ω g u1 h)⁻¹ : Kˣ).val) *
        ((ω v g h).val * (ω g h v2).val * ((ω g v1 h)⁻¹ : Kˣ).val) *
        ((ω g (u1 * v1) h).val * (ω u (g * h) v2).val * (ω u g v1).val * (ω u1 h v2).val *
          (ω g u1 h).val * (ω g v1 h).val * (ω u (v * g) h).val * (ω (u * g) h v2).val *
          (ω u g (v1 * h)).val * (ω (u * g) v1 h).val * (ω g u1 (v1 * h)).val * (ω g (u1 * h) v2).val) := by ring

/-- Quasi-coassociativity identity for `dprGamma` and `ω⁻¹` (4 shuffle 3-cocycles). -/
private lemma dprGamma_quasi_coassoc {G K : Type*} [Group G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (g u v w : G) :
    dprGamma ω g u (v * w) * dprGamma ω g v w * (ω (g⁻¹ * u * g) (g⁻¹ * v * g) (g⁻¹ * w * g))⁻¹ =
      (ω u v w)⁻¹ * dprGamma ω g (u * v) w * dprGamma ω g u v := by
  let u1 := g⁻¹ * u * g
  let v1 := g⁻¹ * v * g
  let w1 := g⁻¹ * w * g
  have hgu1 : g * u1 = u * g := by dsimp only [u1]; group
  have hgv1 : g * v1 = v * g := by dsimp only [v1]; group
  have hgw1 : g * w1 = w * g := by dsimp only [w1]; group
  have hvw1 : g⁻¹ * (v * w) * g = v1 * w1 := by dsimp only [v1, w1]; group
  have huv1 : g⁻¹ * (u * v) * g = u1 * v1 := by dsimp only [u1, v1]; group
  have c1 := hω.1 u v w g
  have c2 := hω.1 u v g w1
  have c3 := hω.1 u g v1 w1
  have c4 := hω.1 g u1 v1 w1
  rw [hgw1] at c2
  rw [hgv1] at c3
  rw [hgu1] at c4
  have hcomb :
      (ω v w g * ω u (v * w) g * ω u v w) *
      (ω (u * v) g w1 * ω u v (w * g)) *
      (ω g v1 w1 * ω u (v * g) w1 * ω u g v1) *
      (ω (u * g) v1 w1 * ω g u1 (v1 * w1)) =
      (ω (u * v) w g * ω u v (w * g)) *
      (ω v g w1 * ω u (v * g) w1 * ω u v g) *
      (ω (u * g) v1 w1 * ω u g (v1 * w1)) *
      (ω u1 v1 w1 * ω g (u1 * v1) w1 * ω g u1 v1) := by
    rw [c1, ← c2, c3, ← c4]
  unfold dprGamma
  rw [hvw1, huv1,
      show g⁻¹ * u * g = u1 from rfl, show g⁻¹ * v * g = v1 from rfl,
      show g⁻¹ * w * g = w1 from rfl]
  apply mul_right_cancel (b :=
    ω u g (v1 * w1) * ω v g w1 * ω u1 v1 w1 * ω u v w * ω (u * v) g w1 * ω u g v1 *
    ω u v (w * g) * ω u (v * g) w1 * ω (u * g) v1 w1)
  apply Units.ext
  have hc := congrArg Units.val hcomb
  simp only [Units.val_mul] at hc ⊢
  have i1 : ((ω u g (v1 * w1))⁻¹ : Kˣ).val * (ω u g (v1 * w1)).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i2 : ((ω v g w1)⁻¹ : Kˣ).val * (ω v g w1).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i3 : ((ω u1 v1 w1)⁻¹ : Kˣ).val * (ω u1 v1 w1).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i4 : ((ω u v w)⁻¹ : Kˣ).val * (ω u v w).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i5 : ((ω (u * v) g w1)⁻¹ : Kˣ).val * (ω (u * v) g w1).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i6 : ((ω u g v1)⁻¹ : Kˣ).val * (ω u g v1).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  calc
    (ω u (v * w) g).val * (ω g u1 (v1 * w1)).val * ((ω u g (v1 * w1))⁻¹ : Kˣ).val *
        ((ω v w g).val * (ω g v1 w1).val * ((ω v g w1)⁻¹ : Kˣ).val) * ((ω u1 v1 w1)⁻¹ : Kˣ).val *
        ((ω u g (v1 * w1)).val * (ω v g w1).val * (ω u1 v1 w1).val * (ω u v w).val *
          (ω (u * v) g w1).val * (ω u g v1).val * (ω u v (w * g)).val * (ω u (v * g) w1).val *
          (ω (u * g) v1 w1).val)
      = (((ω u g (v1 * w1))⁻¹ : Kˣ).val * (ω u g (v1 * w1)).val) *
        (((ω v g w1)⁻¹ : Kˣ).val * (ω v g w1).val) *
        (((ω u1 v1 w1)⁻¹ : Kˣ).val * (ω u1 v1 w1).val) *
        ((ω v w g).val * (ω u (v * w) g).val * (ω u v w).val *
          ((ω (u * v) g w1).val * (ω u v (w * g)).val) *
          ((ω g v1 w1).val * (ω u (v * g) w1).val * (ω u g v1).val) *
          ((ω (u * g) v1 w1).val * (ω g u1 (v1 * w1)).val)) := by ring
    _ = 1 * 1 * 1 *
        ((ω (u * v) w g).val * (ω u v (w * g)).val *
          ((ω v g w1).val * (ω u (v * g) w1).val * (ω u v g).val) *
          ((ω (u * g) v1 w1).val * (ω u g (v1 * w1)).val) *
          ((ω u1 v1 w1).val * (ω g (u1 * v1) w1).val * (ω g u1 v1).val)) := by rw [i1, i2, i3, hc]
    _ = (((ω u v w)⁻¹ : Kˣ).val * (ω u v w).val) *
        (((ω (u * v) g w1)⁻¹ : Kˣ).val * (ω (u * v) g w1).val) *
        (((ω u g v1)⁻¹ : Kˣ).val * (ω u g v1).val) *
        ((ω (u * v) w g).val * (ω u v (w * g)).val *
          ((ω v g w1).val * (ω u (v * g) w1).val * (ω u v g).val) *
          ((ω (u * g) v1 w1).val * (ω u g (v1 * w1)).val) *
          ((ω u1 v1 w1).val * (ω g (u1 * v1) w1).val * (ω g u1 v1).val)) := by rw [i4, i5, i6]
    _ = ((ω u v w)⁻¹ : Kˣ).val *
        ((ω (u * v) w g).val * (ω g (u1 * v1) w1).val * ((ω (u * v) g w1)⁻¹ : Kˣ).val) *
        ((ω u v g).val * (ω g u1 v1).val * ((ω u g v1)⁻¹ : Kˣ).val) *
        ((ω u g (v1 * w1)).val * (ω v g w1).val * (ω u1 v1 w1).val * (ω u v w).val *
          (ω (u * v) g w1).val * (ω u g v1).val * (ω u v (w * g)).val * (ω u (v * g) w1).val *
          (ω (u * g) v1 w1).val) := by ring

/-- Exact scalar cancellation for quasi-cocommutativity `R · Δ(f) = Δ^op(f) · R`. -/
private lemma dprGamma_dprTheta_comm {G K : Type*} [Group G] [CommRing K]
    (ω : G → G → G → Kˣ) (g u v : G) :
    dprGamma ω g u v * dprTheta ω (u * v * u⁻¹) u g =
      dprGamma ω g (u * v * u⁻¹) u * dprTheta ω (u * v * u⁻¹) g (g⁻¹ * u * g) := by
  unfold dprGamma dprTheta
  have h1 : u⁻¹ * (u * v * u⁻¹) * u = v := by group
  have h2 : (u * g)⁻¹ * (u * v * u⁻¹) * (u * g) = g⁻¹ * v * g := by group
  have h3 : (g * (g⁻¹ * u * g))⁻¹ * (u * v * u⁻¹) * (g * (g⁻¹ * u * g)) = g⁻¹ * v * g := by group
  rw [h1, h2, h3]
  have h4 : ω (u * v * u⁻¹) u g * (ω (u * v * u⁻¹) u g)⁻¹ = 1 := mul_inv_cancel _
  have h5 : ω u g (g⁻¹ * v * g) * (ω u g (g⁻¹ * v * g))⁻¹ = 1 := mul_inv_cancel _
  have h6 : ω (u * v * u⁻¹) g (g⁻¹ * u * g) * (ω (u * v * u⁻¹) g (g⁻¹ * u * g))⁻¹ = 1 := mul_inv_cancel _
  have h7 : ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g) *
      (ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g))⁻¹ = 1 := mul_inv_cancel _
  apply mul_right_cancel (b := ω u g (g⁻¹ * v * g) * ω (u * v * u⁻¹) g (g⁻¹ * u * g) *
    ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g))
  apply Units.ext
  simp only [Units.val_mul]
  have i1 : ((ω u g (g⁻¹ * v * g))⁻¹ : Kˣ).val * (ω u g (g⁻¹ * v * g)).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i2 : ((ω (u * v * u⁻¹) g (g⁻¹ * u * g))⁻¹ : Kˣ).val * (ω (u * v * u⁻¹) g (g⁻¹ * u * g)).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have i3 : ((ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g))⁻¹ : Kˣ).val *
      (ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g)).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hstep1 :
      (ω u v g).val * (ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val * ((ω u g (g⁻¹ * v * g))⁻¹ : Kˣ).val *
        ((ω (u * v * u⁻¹) u g).val * (ω u g (g⁻¹ * v * g)).val * ((ω u v g)⁻¹ : Kˣ).val) =
      (ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) u g).val := by
    have iu : ((ω u v g)⁻¹ : Kˣ).val * (ω u v g).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    calc
      (ω u v g).val * (ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val * ((ω u g (g⁻¹ * v * g))⁻¹ : Kˣ).val *
          ((ω (u * v * u⁻¹) u g).val * (ω u g (g⁻¹ * v * g)).val * ((ω u v g)⁻¹ : Kˣ).val)
        = (((ω u g (g⁻¹ * v * g))⁻¹ : Kˣ).val * (ω u g (g⁻¹ * v * g)).val) *
          (((ω u v g)⁻¹ : Kˣ).val * (ω u v g).val) *
          ((ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) u g).val) := by ring
      _ = (ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) u g).val := by rw [i1, iu]; ring
  rw [hstep1]
  calc
    (ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) u g).val *
        ((ω u g (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) g (g⁻¹ * u * g)).val *
          (ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g)).val)
      = (((ω (u * v * u⁻¹) g (g⁻¹ * u * g))⁻¹ : Kˣ).val * (ω (u * v * u⁻¹) g (g⁻¹ * u * g)).val) *
        (((ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g))⁻¹ : Kˣ).val *
          (ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g)).val) *
        ((ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) u g).val *
          ((ω u g (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) g (g⁻¹ * u * g)).val *
            (ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g)).val)) := by rw [i2, i3]; ring
    _ = (ω (u * v * u⁻¹) u g).val * (ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g)).val *
          ((ω (u * v * u⁻¹) g (g⁻¹ * u * g))⁻¹ : Kˣ).val *
        ((ω (u * v * u⁻¹) g (g⁻¹ * u * g)).val * (ω g (g⁻¹ * u * g) (g⁻¹ * v * g)).val *
          ((ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g))⁻¹ : Kˣ).val) *
        ((ω u g (g⁻¹ * v * g)).val * (ω (u * v * u⁻¹) g (g⁻¹ * u * g)).val *
          (ω g (g⁻¹ * (u * v * u⁻¹) * g) (g⁻¹ * u * g)).val) := by ring

/-! ### Section 3: Algebra, Comultiplication & Counit Axioms for `D^ω(G)` -/

private lemma dprMul_assoc {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (f g h : G × G → K) :
    dprMul ω (dprMul ω f g) h = dprMul ω f (dprMul ω g h) := by
  funext ⟨k, x⟩
  unfold dprMul
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun b => ?_
  have he : (Equiv.mulLeft a⁻¹) b = a⁻¹ * b := rfl
  rw [he]
  have h2 : (a⁻¹ * b)⁻¹ * (a⁻¹ * k) = b⁻¹ * k := by group
  have h3 : (a⁻¹ * b)⁻¹ * (a⁻¹ * x * a) * (a⁻¹ * b) = b⁻¹ * x * b := by group
  have h4 : a * (a⁻¹ * b) = b := by group
  have h5 : (a⁻¹ * b) * (b⁻¹ * k) = a⁻¹ * k := by group
  rw [h2, h3]
  have hth := congrArg Units.val (dprTheta_cocycle hω x a (a⁻¹ * b) (b⁻¹ * k))
  rw [h4, h5] at hth
  simp only [Units.val_mul] at hth
  calc
    f (a, x) * g (a⁻¹ * b, a⁻¹ * x * a) * (dprTheta ω x a (a⁻¹ * b) : K) *
        h (b⁻¹ * k, b⁻¹ * x * b) * (dprTheta ω x b (b⁻¹ * k) : K)
      = f (a, x) * g (a⁻¹ * b, a⁻¹ * x * a) * h (b⁻¹ * k, b⁻¹ * x * b) *
          ((dprTheta ω x a (a⁻¹ * b) : K) * (dprTheta ω x b (b⁻¹ * k) : K)) := by ring
    _ = f (a, x) * g (a⁻¹ * b, a⁻¹ * x * a) * h (b⁻¹ * k, b⁻¹ * x * b) *
          ((dprTheta ω (a⁻¹ * x * a) (a⁻¹ * b) (b⁻¹ * k) : K) * (dprTheta ω x a (a⁻¹ * k) : K)) := by
        rw [hth]
    _ = f (a, x) * (g (a⁻¹ * b, a⁻¹ * x * a) * h (b⁻¹ * k, b⁻¹ * x * b) *
          (dprTheta ω (a⁻¹ * x * a) (a⁻¹ * b) (b⁻¹ * k) : K)) * (dprTheta ω x a (a⁻¹ * k) : K) := by ring

private lemma dprMul_one {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (f : G × G → K) :
    dprMul ω dprOne f = f ∧ dprMul ω f dprOne = f := by
  constructor
  · funext ⟨k, x⟩
    unfold dprMul dprOne
    rw [Finset.sum_eq_single (1 : G)]
    · simp only [↓reduceIte, inv_one, one_mul, mul_one, dprTheta_one_left hω, Units.val_one]
    · intro g _ hg; simp [hg]
    · intro hmem; exact absurd (Finset.mem_univ 1) hmem
  · funext ⟨k, x⟩
    unfold dprMul dprOne
    rw [Finset.sum_eq_single k]
    · simp only [inv_mul_cancel, ↓reduceIte, mul_one, dprTheta_one_right hω, Units.val_one]
    · intro g _ hg
      have hne : g⁻¹ * k ≠ 1 := by
        intro h1; exact hg (by rw [← mul_one g, ← h1]; group)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma dprDelta_mul {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (f₁ f₂ : G × G → K) :
    dprDelta ω (dprMul ω f₁ f₂) = dprMul2 ω (dprDelta ω f₁) (dprDelta ω f₂) := by
  funext ⟨⟨k₁, u⟩, ⟨k₂, v⟩⟩
  unfold dprDelta dprMul dprMul2
  by_cases hk : k₁ = k₂
  · subst hk
    rw [if_pos rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single g]
    · dsimp only
      have heq : g⁻¹ * k₁ = g⁻¹ * k₁ := rfl
      rw [if_pos rfl, if_pos heq, ← conj_mul g u v]
      have hc := congrArg Units.val (dprTheta_dprGamma_compat hω g (g⁻¹ * k₁) u v)
      have hgk : g * (g⁻¹ * k₁) = k₁ := by group
      rw [hgk] at hc
      simp only [Units.val_mul] at hc
      calc
        f₁ (g, u * v) * f₂ (g⁻¹ * k₁, g⁻¹ * (u * v) * g) * (dprTheta ω (u * v) g (g⁻¹ * k₁) : K) *
            (dprGamma ω k₁ u v : K)
          = f₁ (g, u * v) * f₂ (g⁻¹ * k₁, g⁻¹ * (u * v) * g) *
              ((dprTheta ω (u * v) g (g⁻¹ * k₁) : K) * (dprGamma ω k₁ u v : K)) := by ring
        _ = f₁ (g, u * v) * f₂ (g⁻¹ * k₁, g⁻¹ * (u * v) * g) *
              ((dprGamma ω g u v : K) * (dprGamma ω (g⁻¹ * k₁) (g⁻¹ * u * g) (g⁻¹ * v * g) : K) *
                (dprTheta ω u g (g⁻¹ * k₁) : K) * (dprTheta ω v g (g⁻¹ * k₁) : K)) := by rw [hc]
        _ = f₁ (g, u * v) * (dprGamma ω g u v : K) *
              (f₂ (g⁻¹ * k₁, g⁻¹ * (u * v) * g) * (dprGamma ω (g⁻¹ * k₁) (g⁻¹ * u * g) (g⁻¹ * v * g) : K)) *
              (dprTheta ω u g (g⁻¹ * k₁) : K) * (dprTheta ω v g (g⁻¹ * k₁) : K) := by ring
    · intro g₂ _ hg₂
      dsimp only; rw [if_neg (Ne.symm hg₂)]; simp
    · intro hmem; exact absurd (Finset.mem_univ g) hmem
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro g₁ _
    apply Finset.sum_eq_zero
    intro g₂ _
    by_cases hg : g₁ = g₂
    · subst hg
      have hne : g₁⁻¹ * k₁ ≠ g₁⁻¹ * k₂ := fun h => hk (mul_left_cancel h)
      dsimp only; rw [if_neg hne]; simp
    · dsimp only; rw [if_neg hg]; simp

private lemma dprDelta_one {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) :
    dprDelta ω (dprOne : G × G → K) = dprOne2 := by
  funext ⟨⟨k₁, u⟩, ⟨k₂, v⟩⟩
  unfold dprDelta dprOne dprOne2
  by_cases h1 : k₁ = 1 <;> by_cases h2 : k₂ = 1
  · subst h1; subst h2; simp [dprGamma_one hω]
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1]
  · by_cases hk : k₁ = k₂ <;> simp [h1, h2, hk]

private lemma dprEps_mul {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (f₁ f₂ : G × G → K) :
    dprEps (dprMul ω f₁ f₂) = dprEps f₁ * dprEps f₂ := by
  unfold dprEps dprMul
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, dprTheta_x_one hω, Units.val_one, mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun k => ?_
  simp

private lemma dprEps_one {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K] :
    dprEps (dprOne : G × G → K) = 1 := by
  unfold dprEps dprOne
  rw [Finset.sum_eq_single (1 : G)]
  · simp
  · intro g _ hg; simp [hg]
  · intro hmem; exact absurd (Finset.mem_univ 1) hmem

private lemma dprEps_counital {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (f : G × G → K) :
    dprEpsLeft ω f = f ∧ dprEpsRight ω f = f := by
  constructor
  · funext ⟨k, x⟩
    unfold dprEpsLeft dprDelta
    rw [Finset.sum_eq_single k]
    · simp [dprGamma_x_one hω]
    · intro g _ hg; simp [hg]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  · funext ⟨k, x⟩
    unfold dprEpsRight dprDelta
    rw [Finset.sum_eq_single k]
    · simp [dprGamma_y_one hω]
    · intro g _ hg; simp [Ne.symm hg]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-! ### Section 4: Tensor-Cube Helpers for `Φ`, `R`, Quasi-Coassociativity, Hexagons & qYBE -/

private lemma dprMul3_phiPerm_left {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω)
    (perm : G × G × G → G × G × G) (T : (G × G) × (G × G) × (G × G) → K)
    (t : (G × G) × (G × G) × (G × G)) :
    dprMul3 ω (dprPhiPerm ω perm) T t =
      (let q := perm (t.1.2, t.2.1.2, t.2.2.2); ((ω q.1 q.2.1 q.2.2)⁻¹ : Kˣ) : K) * T t := by
  unfold dprMul3 dprPhiPerm
  rw [Finset.sum_eq_single (1 : G)]
  · rw [Finset.sum_eq_single (1 : G)]
    · rw [Finset.sum_eq_single (1 : G)]
      · simp only [true_and, ↓reduceIte, inv_one, one_mul, mul_one,
          dprTheta_one_left hω, Units.val_one]
      · intro g₃ _ hg₃; simp [hg₃]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro g₂ _ hg₂
      apply Finset.sum_eq_zero; intro g₃ _; simp [hg₂]
    · intro h; exact absurd (Finset.mem_univ 1) h
  · intro g₁ _ hg₁
    apply Finset.sum_eq_zero; intro g₂ _
    apply Finset.sum_eq_zero; intro g₃ _; simp [hg₁]
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma dprMul3_phiInvPerm_left {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω)
    (perm : G × G × G → G × G × G) (T : (G × G) × (G × G) × (G × G) → K)
    (t : (G × G) × (G × G) × (G × G)) :
    dprMul3 ω (dprPhiInvPerm ω perm) T t =
      (let q := perm (t.1.2, t.2.1.2, t.2.2.2); (ω q.1 q.2.1 q.2.2 : K)) * T t := by
  unfold dprMul3 dprPhiInvPerm
  rw [Finset.sum_eq_single (1 : G)]
  · rw [Finset.sum_eq_single (1 : G)]
    · rw [Finset.sum_eq_single (1 : G)]
      · simp only [true_and, ↓reduceIte, inv_one, one_mul, mul_one,
          dprTheta_one_left hω, Units.val_one]
      · intro g₃ _ hg₃; simp [hg₃]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro g₂ _ hg₂
      apply Finset.sum_eq_zero; intro g₃ _; simp [hg₂]
    · intro h; exact absurd (Finset.mem_univ 1) h
  · intro g₁ _ hg₁
    apply Finset.sum_eq_zero; intro g₂ _
    apply Finset.sum_eq_zero; intro g₃ _; simp [hg₁]
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma dprMul3_phiPerm_right {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω)
    (perm : G × G × G → G × G × G) (T : (G × G) × (G × G) × (G × G) → K)
    (t : (G × G) × (G × G) × (G × G)) :
    dprMul3 ω T (dprPhiPerm ω perm) t =
      T t * (let q := perm (t.1.1⁻¹ * t.1.2 * t.1.1, t.2.1.1⁻¹ * t.2.1.2 * t.2.1.1,
        t.2.2.1⁻¹ * t.2.2.2 * t.2.2.1); ((ω q.1 q.2.1 q.2.2)⁻¹ : Kˣ) : K) := by
  unfold dprMul3 dprPhiPerm
  rw [Finset.sum_eq_single t.1.1]
  · rw [Finset.sum_eq_single t.2.1.1]
    · rw [Finset.sum_eq_single t.2.2.1]
      · simp only [inv_mul_cancel, true_and, ↓reduceIte,
          dprTheta_one_right hω, Units.val_one, mul_one]
      · intro g₃ _ hg₃
        have hne : g₃⁻¹ * t.2.2.1 ≠ 1 := fun h => hg₃ (by rw [← mul_one g₃, ← h]; group)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ t.2.2.1) h
    · intro g₂ _ hg₂
      apply Finset.sum_eq_zero; intro g₃ _
      have hne : g₂⁻¹ * t.2.1.1 ≠ 1 := fun h => hg₂ (by rw [← mul_one g₂, ← h]; group)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ t.2.1.1) h
  · intro g₁ _ hg₁
    apply Finset.sum_eq_zero; intro g₂ _
    apply Finset.sum_eq_zero; intro g₃ _
    have hne : g₁⁻¹ * t.1.1 ≠ 1 := fun h => hg₁ (by rw [← mul_one g₁, ← h]; group)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ t.1.1) h

private lemma dprMul3_phiInvPerm_right {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω)
    (perm : G × G × G → G × G × G) (T : (G × G) × (G × G) × (G × G) → K)
    (t : (G × G) × (G × G) × (G × G)) :
    dprMul3 ω T (dprPhiInvPerm ω perm) t =
      T t * (let q := perm (t.1.1⁻¹ * t.1.2 * t.1.1, t.2.1.1⁻¹ * t.2.1.2 * t.2.1.1,
        t.2.2.1⁻¹ * t.2.2.2 * t.2.2.1); (ω q.1 q.2.1 q.2.2 : K)) := by
  unfold dprMul3 dprPhiInvPerm
  rw [Finset.sum_eq_single t.1.1]
  · rw [Finset.sum_eq_single t.2.1.1]
    · rw [Finset.sum_eq_single t.2.2.1]
      · simp only [inv_mul_cancel, true_and, ↓reduceIte,
          dprTheta_one_right hω, Units.val_one, mul_one]
      · intro g₃ _ hg₃
        have hne : g₃⁻¹ * t.2.2.1 ≠ 1 := fun h => hg₃ (by rw [← mul_one g₃, ← h]; group)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ t.2.2.1) h
    · intro g₂ _ hg₂
      apply Finset.sum_eq_zero; intro g₃ _
      have hne : g₂⁻¹ * t.2.1.1 ≠ 1 := fun h => hg₂ (by rw [← mul_one g₂, ← h]; group)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ t.2.1.1) h
  · intro g₁ _ hg₁
    apply Finset.sum_eq_zero; intro g₂ _
    apply Finset.sum_eq_zero; intro g₃ _
    have hne : g₁⁻¹ * t.1.1 ≠ 1 := fun h => hg₁ (by rw [← mul_one g₁, ← h]; group)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ t.1.1) h

private lemma dprMul3_R12_left {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω)
    (T : (G × G) × (G × G) × (G × G) → K) (t : (G × G) × (G × G) × (G × G)) :
    dprMul3 ω dprR12 T t =
      T (t.1, (t.1.2⁻¹ * t.2.1.1, t.1.2⁻¹ * t.2.1.2 * t.1.2), t.2.2) *
        (dprTheta ω t.2.1.2 t.1.2 (t.1.2⁻¹ * t.2.1.1) : K) := by
  unfold dprMul3 dprR12
  rw [Finset.sum_eq_single (1 : G)]
  · rw [Finset.sum_eq_single t.1.2]
    · rw [Finset.sum_eq_single (1 : G)]
      · simp only [true_and, ↓reduceIte, inv_one, one_mul, mul_one,
          dprTheta_one_left hω, Units.val_one]
      · intro g₃ _ hg₃; simp [hg₃]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro g₂ _ hg₂
      apply Finset.sum_eq_zero; intro g₃ _; simp [hg₂]
    · intro h; exact absurd (Finset.mem_univ t.1.2) h
  · intro g₁ _ hg₁
    apply Finset.sum_eq_zero; intro g₂ _
    apply Finset.sum_eq_zero; intro g₃ _; simp [hg₁]
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma dprMul3_R13_left {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω)
    (T : (G × G) × (G × G) × (G × G) → K) (t : (G × G) × (G × G) × (G × G)) :
    dprMul3 ω dprR13 T t =
      T (t.1, t.2.1, (t.1.2⁻¹ * t.2.2.1, t.1.2⁻¹ * t.2.2.2 * t.1.2)) *
        (dprTheta ω t.2.2.2 t.1.2 (t.1.2⁻¹ * t.2.2.1) : K) := by
  unfold dprMul3 dprR13
  rw [Finset.sum_eq_single (1 : G)]
  · rw [Finset.sum_eq_single (1 : G)]
    · rw [Finset.sum_eq_single t.1.2]
      · simp only [true_and, ↓reduceIte, inv_one, one_mul, mul_one,
          dprTheta_one_left hω, Units.val_one]
      · intro g₃ _ hg₃; simp [hg₃]
      · intro h; exact absurd (Finset.mem_univ t.1.2) h
    · intro g₂ _ hg₂
      apply Finset.sum_eq_zero; intro g₃ _; simp [hg₂]
    · intro h; exact absurd (Finset.mem_univ 1) h
  · intro g₁ _ hg₁
    apply Finset.sum_eq_zero; intro g₂ _
    apply Finset.sum_eq_zero; intro g₃ _; simp [hg₁]
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma dprMul3_R23_left {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω)
    (T : (G × G) × (G × G) × (G × G) → K) (t : (G × G) × (G × G) × (G × G)) :
    dprMul3 ω dprR23 T t =
      T (t.1, t.2.1, (t.2.1.2⁻¹ * t.2.2.1, t.2.1.2⁻¹ * t.2.2.2 * t.2.1.2)) *
        (dprTheta ω t.2.2.2 t.2.1.2 (t.2.1.2⁻¹ * t.2.2.1) : K) := by
  unfold dprMul3 dprR23
  rw [Finset.sum_eq_single (1 : G)]
  · rw [Finset.sum_eq_single (1 : G)]
    · rw [Finset.sum_eq_single t.2.1.2]
      · simp only [true_and, ↓reduceIte, inv_one, one_mul, mul_one,
          dprTheta_one_left hω, Units.val_one]
      · intro g₃ _ hg₃; simp [hg₃]
      · intro h; exact absurd (Finset.mem_univ t.2.1.2) h
    · intro g₂ _ hg₂
      apply Finset.sum_eq_zero; intro g₃ _; simp [hg₂]
    · intro h; exact absurd (Finset.mem_univ 1) h
  · intro g₁ _ hg₁
    apply Finset.sum_eq_zero; intro g₂ _
    apply Finset.sum_eq_zero; intro g₃ _; simp [hg₁]
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma dprPhi_inverses {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) :
    dprMul3 ω (dprPhiPerm ω id) (dprPhiInvPerm ω id) = dprOne3 ∧
    dprMul3 ω (dprPhiInvPerm ω id) (dprPhiPerm ω id) = dprOne3 := by
  constructor
  · funext t
    rw [dprMul3_phiPerm_left hω]
    unfold dprPhiInvPerm dprOne3
    by_cases h : t.1.1 = 1 ∧ t.2.1.1 = 1 ∧ t.2.2.1 = 1
    · simp only [h, and_self, ↓reduceIte, id_eq]
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    · simp [h]
  · funext t
    rw [dprMul3_phiInvPerm_left hω]
    unfold dprPhiPerm dprOne3
    by_cases h : t.1.1 = 1 ∧ t.2.1.1 = 1 ∧ t.2.2.1 = 1
    · simp only [h, and_self, ↓reduceIte, id_eq]
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    · simp [h]

private lemma dpr_quasi_coassoc {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (f : G × G → K) :
    dprMul3 ω (dprDeltaR ω f) (dprPhiPerm ω id) =
      dprMul3 ω (dprPhiPerm ω id) (dprDeltaL ω f) := by
  funext ⟨⟨g₁, u⟩, ⟨g₂, v⟩, ⟨g₃, w⟩⟩
  rw [dprMul3_phiPerm_right hω, dprMul3_phiPerm_left hω]
  unfold dprDeltaR dprDeltaL dprDelta
  simp only [id_eq]
  by_cases h12 : g₁ = g₂ <;> by_cases h23 : g₂ = g₃
  · subst h12; subst h23
    simp only [↓reduceIte]
    have hc := congrArg Units.val (dprGamma_quasi_coassoc hω g₁ u v w)
    simp only [Units.val_mul] at hc
    calc
      f (g₁, u * (v * w)) * (dprGamma ω g₁ u (v * w) : K) * (dprGamma ω g₁ v w : K) *
          ((ω (g₁⁻¹ * u * g₁) (g₁⁻¹ * v * g₁) (g₁⁻¹ * w * g₁))⁻¹ : Kˣ).val
        = f (g₁, u * (v * w)) *
            ((dprGamma ω g₁ u (v * w) : K) * (dprGamma ω g₁ v w : K) *
              ((ω (g₁⁻¹ * u * g₁) (g₁⁻¹ * v * g₁) (g₁⁻¹ * w * g₁))⁻¹ : Kˣ).val) := by ring
      _ = f (g₁, u * (v * w)) *
            (((ω u v w)⁻¹ : Kˣ).val * (dprGamma ω g₁ (u * v) w : K) * (dprGamma ω g₁ u v : K)) := by rw [hc]
      _ = ((ω u v w)⁻¹ : Kˣ).val *
            (f (g₁, u * v * w) * (dprGamma ω g₁ (u * v) w : K) * (dprGamma ω g₁ u v : K)) := by
          rw [show u * (v * w) = u * v * w by group]; ring
  · subst h12; simp [h23]
  · subst h23; simp [h12]
  · simp [h12, h23]

private lemma dpr_quasi_cocomm {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) (f : G × G → K) :
    dprMul2 ω dprR (dprDelta ω f) = dprMul2 ω (dprDeltaOp ω f) dprR := by
  funext ⟨⟨g, u⟩, ⟨h, w⟩⟩
  unfold dprMul2 dprR dprDeltaOp dprDelta
  -- LHS collapses at g₁ = 1, g₂ = u
  have hLHS :
      (∑ g₁ : G, ∑ g₂ : G,
        (if g₁ = 1 ∧ g₂ = u then (1 : K) else 0) *
        (if g₁⁻¹ * g = g₂⁻¹ * h then
          f (g₁⁻¹ * g, (g₁⁻¹ * u * g₁) * (g₂⁻¹ * w * g₂)) *
            (dprGamma ω (g₁⁻¹ * g) (g₁⁻¹ * u * g₁) (g₂⁻¹ * w * g₂) : K)
        else 0) *
        (dprTheta ω u g₁ (g₁⁻¹ * g) : K) *
        (dprTheta ω w g₂ (g₂⁻¹ * h) : K)) =
      if g = u⁻¹ * h then
        f (g, u * (u⁻¹ * w * u)) *
          (dprGamma ω g u (u⁻¹ * w * u) : K) *
          (dprTheta ω w u (u⁻¹ * h) : K)
      else 0 := by
    rw [Finset.sum_eq_single (1 : G)]
    · rw [Finset.sum_eq_single u]
      · simp only [true_and, ↓reduceIte, inv_one, one_mul, mul_one, dprTheta_one_left hω,
          Units.val_one]
        split_ifs <;> ring
      · intro g₂ _ hg₂; simp [hg₂]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    · intro g₁ _ hg₁
      apply Finset.sum_eq_zero; intro g₂ _; simp [hg₁]
    · intro hm; exact absurd (Finset.mem_univ 1) hm
  -- RHS collapses at g₁ = g, g₂ = g
  have hRHS :
      (∑ g₁ : G, ∑ g₂ : G,
        (if g₂ = g₁ then f (g₂, w * u) * (dprGamma ω g₂ w u : K) else 0) *
        (if g₁⁻¹ * g = 1 ∧ g₂⁻¹ * h = g₁⁻¹ * u * g₁ then (1 : K) else 0) *
        (dprTheta ω u g₁ (g₁⁻¹ * g) : K) *
        (dprTheta ω w g₂ (g₂⁻¹ * h) : K)) =
      if g⁻¹ * h = g⁻¹ * u * g then
        f (g, w * u) * (dprGamma ω g w u : K) * (dprTheta ω w g (g⁻¹ * h) : K)
      else 0 := by
    rw [Finset.sum_eq_single g]
    · rw [Finset.sum_eq_single g]
      · simp only [inv_mul_cancel, true_and, ↓reduceIte, dprTheta_one_right hω, Units.val_one,
          mul_one]
        split_ifs <;> ring
      · intro g₂ _ hg₂; simp [hg₂]
      · intro hm; exact absurd (Finset.mem_univ g) hm
    · intro g₁ _ hg₁
      apply Finset.sum_eq_zero; intro g₂ _
      have hne : g₁⁻¹ * g ≠ 1 := fun h1 => hg₁ (by rw [← mul_one g₁, ← h1]; group)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ g) hm
  rw [hLHS, hRHS]
  have hcond : g = u⁻¹ * h ↔ g⁻¹ * h = g⁻¹ * u * g := by
    constructor <;> intro hc
    · rw [hc]; group
    · have : h = u * g := by rw [← mul_inv_cancel_left g h, hc]; group
      rw [this]; group
  by_cases hc : g = u⁻¹ * h
  · rw [if_pos hc, if_pos (hcond.mp hc)]
    have hh : u⁻¹ * h = g := hc.symm
    have hgh : g⁻¹ * h = g⁻¹ * u * g := hcond.mp hc
    have hwu : u * (u⁻¹ * w * u) = w * u := by group
    have hw_eq : u * (u⁻¹ * w * u) * u⁻¹ = w := by group
    have hsc := congrArg Units.val (dprGamma_dprTheta_comm ω g u (u⁻¹ * w * u))
    rw [hw_eq] at hsc
    simp only [Units.val_mul] at hsc
    rw [hh, hgh, hwu]
    calc
      f (g, w * u) * (dprGamma ω g u (u⁻¹ * w * u) : K) * (dprTheta ω w u g : K)
        = f (g, w * u) * ((dprGamma ω g u (u⁻¹ * w * u) : K) * (dprTheta ω w u g : K)) := by ring
      _ = f (g, w * u) * ((dprGamma ω g w u : K) * (dprTheta ω w g (g⁻¹ * u * g) : K)) := by rw [hsc]
      _ = f (g, w * u) * (dprGamma ω g w u : K) * (dprTheta ω w g (g⁻¹ * u * g) : K) := by ring
  · rw [if_neg hc, if_neg (mt hcond.mpr hc)]

private lemma dpr_hexagon1 {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) :
    dprDeltaL_R ω =
      dprMul3 ω (dprPhiPerm ω (fun t => (t.2.2, t.1, t.2.1)))
        (dprMul3 ω dprR13
          (dprMul3 ω (dprPhiInvPerm ω (fun t => (t.1, t.2.2, t.2.1)))
            (dprMul3 ω dprR23 (dprPhiPerm ω id)))) := by
  funext ⟨⟨g₁, u⟩, ⟨g₂, v⟩, ⟨g₃, w⟩⟩
  rw [dprMul3_phiPerm_left hω, dprMul3_R13_left hω, dprMul3_phiInvPerm_left hω,
      dprMul3_R23_left hω]
  unfold dprDeltaL_R dprR dprPhiPerm
  simp only [id_eq]
  have h1 : g₃ = u * v ↔ v⁻¹ * (u⁻¹ * g₃) = 1 := by
    constructor <;> intro h
    · rw [h]; group
    · rw [← mul_one (u * v), ← h]; group
  by_cases hg1 : g₁ = 1 <;> by_cases hg2 : g₂ = 1
  · subst hg1; subst hg2
    by_cases hg3 : g₃ = u * v
    · subst hg3
      simp only [↓reduceIte, true_and, dprGamma_one hω, Units.val_one, mul_one]
      have ha : u⁻¹ * (u * v) = v := by group
      have hc : (u * v)⁻¹ * w * (u * v) = v⁻¹ * (u⁻¹ * w * u) * v := by group
      rw [ha, inv_mul_cancel, dprTheta_one_right hω]
      unfold dprTheta
      rw [hc]
      simp only [↓reduceIte, Units.val_mul, Units.val_one, mul_one]
      have i1 : ((ω w u v)⁻¹ : Kˣ).val * (ω w u v).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
      have i2 : ((ω u (u⁻¹ * w * u) v)⁻¹ : Kˣ).val * (ω u (u⁻¹ * w * u) v).val = 1 := by
        rw [← Units.val_mul, inv_mul_cancel]; rfl
      have i3 : ((ω u v (v⁻¹ * (u⁻¹ * w * u) * v))⁻¹ : Kˣ).val *
          (ω u v (v⁻¹ * (u⁻¹ * w * u) * v)).val = 1 := by
        rw [← Units.val_mul, inv_mul_cancel]; rfl
      calc
        (1 : K) = (((ω w u v)⁻¹ : Kˣ).val * (ω w u v).val) *
            (((ω u (u⁻¹ * w * u) v)⁻¹ : Kˣ).val * (ω u (u⁻¹ * w * u) v).val) *
            (((ω u v (v⁻¹ * (u⁻¹ * w * u) * v))⁻¹ : Kˣ).val *
              (ω u v (v⁻¹ * (u⁻¹ * w * u) * v)).val) := by rw [i1, i2, i3]; ring
        _ = ((ω w u v)⁻¹ : Kˣ).val *
            ((ω u (u⁻¹ * w * u) v).val *
              ((ω u v (v⁻¹ * (u⁻¹ * w * u) * v))⁻¹ : Kˣ).val *
              ((ω w u v).val * (ω u v (v⁻¹ * (u⁻¹ * w * u) * v)).val *
                ((ω u (u⁻¹ * w * u) v)⁻¹ : Kˣ).val)) := by ring
    · have hne : v⁻¹ * (u⁻¹ * g₃) ≠ 1 := mt h1.mpr hg3
      simp [hg3, hne]
  · simp [hg1, hg2, Ne.symm hg2]
  · simp [hg1, hg2]
  · by_cases heq : g₁ = g₂ <;> simp [hg1, hg2, heq]

private lemma dpr_hexagon2 {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) :
    dprDeltaR_R ω =
      dprMul3 ω (dprPhiInvPerm ω (fun t => (t.2.1, t.2.2, t.1)))
        (dprMul3 ω dprR13
          (dprMul3 ω (dprPhiPerm ω (fun t => (t.2.1, t.1, t.2.2)))
            (dprMul3 ω dprR12 (dprPhiInvPerm ω id)))) := by
  funext ⟨⟨g₁, a⟩, ⟨g₂, y⟩, ⟨g₃, z⟩⟩
  rw [dprMul3_phiInvPerm_left hω, dprMul3_R13_left hω, dprMul3_phiPerm_left hω,
      dprMul3_R12_left hω]
  unfold dprDeltaR_R dprR dprPhiInvPerm
  simp only [id_eq]
  have h1 : g₃ = a ↔ a⁻¹ * g₃ = 1 := by
    constructor <;> intro h
    · rw [h]; group
    · rw [← mul_one a, ← h]; group
  have h2 : g₂ = a ↔ a⁻¹ * g₂ = 1 := by
    constructor <;> intro h
    · rw [h]; group
    · rw [← mul_one a, ← h]; group
  by_cases hg1 : g₁ = 1 <;> by_cases hg2 : g₂ = a <;> by_cases hg3 : g₃ = a
  · subst g₁; subst g₂; subst g₃
    simp only [↓reduceIte, true_and, inv_mul_cancel, dprTheta_one_right hω, Units.val_one,
      one_mul, mul_one]
    unfold dprGamma
    simp only [Units.val_mul]
    ring
  · subst g₁; subst g₂
    have hne3 : a⁻¹ * g₃ ≠ 1 := mt h1.mpr hg3
    simp [Ne.symm hg3, hne3]
  · subst g₁; subst g₃
    have hne2 : a⁻¹ * g₂ ≠ 1 := mt h2.mpr hg2
    simp [hg2, hne2]
  · subst g₁
    have hne3 : a⁻¹ * g₃ ≠ 1 := mt h1.mpr hg3
    by_cases h23 : g₂ = g₃ <;> simp [hg3, hne3, h23]
  · simp [hg1]
  · simp [hg1]
  · simp [hg1]
  · by_cases h23 : g₂ = g₃ <;> simp [hg1, h23]

private lemma dpr_qYBE {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    {ω : G → G → G → Kˣ} (hω : IsNormThreeCocycle ω) :
    dprMul3 ω dprR12
      (dprMul3 ω (dprPhiPerm ω (fun t => (t.2.2, t.1, t.2.1)))
        (dprMul3 ω dprR13
          (dprMul3 ω (dprPhiInvPerm ω (fun t => (t.1, t.2.2, t.2.1)))
            (dprMul3 ω dprR23 (dprPhiPerm ω id))))) =
    dprMul3 ω (dprPhiPerm ω (fun t => (t.2.2, t.2.1, t.1)))
      (dprMul3 ω dprR23
        (dprMul3 ω (dprPhiInvPerm ω (fun t => (t.2.1, t.2.2, t.1)))
          (dprMul3 ω dprR13
            (dprMul3 ω (dprPhiPerm ω (fun t => (t.2.1, t.1, t.2.2))) dprR12)))) := by
  rw [← dpr_hexagon1 hω]
  funext ⟨⟨g₁, x₁⟩, ⟨g₂, x₂⟩, ⟨g₃, x₃⟩⟩
  rw [dprMul3_R12_left hω, dprMul3_phiPerm_left hω, dprMul3_R23_left hω,
      dprMul3_phiInvPerm_left hω, dprMul3_R13_left hω, dprMul3_phiPerm_left hω]
  unfold dprDeltaL_R dprR dprR12
  dsimp only
  by_cases hg1 : g₁ = 1
  · subst hg1
    have h2 : g₂ = x₁ ↔ x₁⁻¹ * g₂ = 1 := by
      constructor <;> intro h
      · rw [h]; group
      · rw [← mul_one x₁, ← h]; group
    by_cases hg2 : g₂ = x₁
    · subst g₂
      have hprod : x₁ * (x₁⁻¹ * x₂ * x₁) = x₂ * x₁ := by group
      by_cases hg3 : g₃ = x₂ * x₁
      · subst hg3
        have ha : x₁⁻¹ * x₁ = 1 := by group
        have hb : x₂⁻¹ * (x₂ * x₁) = x₁ := by group
        have hd : x₁⁻¹ * (x₂⁻¹ * x₃ * x₂) * x₁ = (x₂ * x₁)⁻¹ * x₃ * (x₂ * x₁) := by group
        rw [hprod, hb, ha, dprGamma_one hω, dprTheta_one_right hω, dprTheta_one_right hω]
        simp only [↓reduceIte, true_and, Units.val_one, mul_one]
        unfold dprTheta
        rw [hd]
        simp only [Units.val_mul]
        have i1 : ((ω x₃ x₂ x₁)⁻¹ : Kˣ).val * (ω x₃ x₂ x₁).val = 1 := by
          rw [← Units.val_mul, inv_mul_cancel]; rfl
        have i2 : ((ω x₂ (x₂⁻¹ * x₃ * x₂) x₁)⁻¹ : Kˣ).val * (ω x₂ (x₂⁻¹ * x₃ * x₂) x₁).val = 1 := by
          rw [← Units.val_mul, inv_mul_cancel]; rfl
        have i3 : ((ω x₂ x₁ ((x₂ * x₁)⁻¹ * x₃ * (x₂ * x₁)))⁻¹ : Kˣ).val *
            (ω x₂ x₁ ((x₂ * x₁)⁻¹ * x₃ * (x₂ * x₁))).val = 1 := by
          rw [← Units.val_mul, inv_mul_cancel]; rfl
        calc
          (1 : K) = (((ω x₃ x₂ x₁)⁻¹ : Kˣ).val * (ω x₃ x₂ x₁).val) *
              (((ω x₂ (x₂⁻¹ * x₃ * x₂) x₁)⁻¹ : Kˣ).val * (ω x₂ (x₂⁻¹ * x₃ * x₂) x₁).val) *
              (((ω x₂ x₁ ((x₂ * x₁)⁻¹ * x₃ * (x₂ * x₁)))⁻¹ : Kˣ).val *
                (ω x₂ x₁ ((x₂ * x₁)⁻¹ * x₃ * (x₂ * x₁))).val) := by rw [i1, i2, i3]; ring
          _ = ((ω x₃ x₂ x₁)⁻¹ : Kˣ).val *
              ((ω x₂ (x₂⁻¹ * x₃ * x₂) x₁).val *
                ((ω x₂ x₁ ((x₂ * x₁)⁻¹ * x₃ * (x₂ * x₁)))⁻¹ : Kˣ).val *
                ((ω x₃ x₂ x₁).val * (ω x₂ x₁ ((x₂ * x₁)⁻¹ * x₃ * (x₂ * x₁))).val *
                  ((ω x₂ (x₂⁻¹ * x₃ * x₂) x₁)⁻¹ : Kˣ).val)) := by ring
      · have ha : x₁⁻¹ * x₁ = 1 := by group
        have hne : x₁⁻¹ * (x₂⁻¹ * g₃) ≠ 1 := by
          intro h; apply hg3; rw [← mul_one (x₂ * x₁), ← h]; group
        rw [ha, hprod]
        simp [hg3, hne]
    · have hne : x₁⁻¹ * g₂ ≠ 1 := mt h2.mpr hg2
      simp [hg2, Ne.symm hne]
  · simp [hg1]

/-! ### Section 5: Concrete Non-Trivial Witness on `ℤˣ` (`≅ ℤ/2ℤ`) -/

private lemma z2Cocycle_isNorm : IsNormThreeCocycle z2Cocycle := by
  constructor
  · intro x y z w
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;>
    decide
  · intro x y
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    decide

private lemma z2_witnesses :
    dprPhiPerm z2Cocycle id ≠ dprOne3 ∧
    dprDeltaL_R z2Cocycle ≠ dprMul3 z2Cocycle dprR13 dprR23 ∧
    dprDeltaR_R z2Cocycle ≠ dprMul3 z2Cocycle dprR13 dprR12 ∧
    dprMul z2Cocycle
      (dprBasis (K := ℤ) (-1 : ℤˣ) (-1 : ℤˣ))
      (dprBasis (K := ℤ) (-1 : ℤˣ) (-1 : ℤˣ)) =
      fun p => -dprBasis (K := ℤ) (1 : ℤˣ) (-1 : ℤˣ) p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hpt := congrFun h (((1 : ℤˣ), (-1 : ℤˣ)), ((1 : ℤˣ), (-1 : ℤˣ)), ((1 : ℤˣ), (-1 : ℤˣ)))
    revert hpt; decide
  · intro h
    have hpt := congrFun h (((1 : ℤˣ), (-1 : ℤˣ)), ((1 : ℤˣ), (-1 : ℤˣ)), ((1 : ℤˣ), (-1 : ℤˣ)))
    revert hpt; decide
  · intro h
    have hpt := congrFun h (((1 : ℤˣ), (-1 : ℤˣ)), ((-1 : ℤˣ), (-1 : ℤˣ)), ((-1 : ℤˣ), (-1 : ℤˣ)))
    revert hpt; decide
  · funext ⟨g, x⟩
    rcases Int.units_eq_one_or g with rfl | rfl <;>
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    decide

/-! ### Section 6: Final Assembly -/

private theorem main_proved : type_of% @OMA.S_mo_405861.main := by
  refine ⟨?_, z2Cocycle_isNorm, z2_witnesses⟩
  intro G K _ _ _ _ ω hω
  exact ⟨dprMul_assoc hω, dprMul_one hω, dprDelta_mul hω, dprDelta_one hω,
    dprEps_mul hω, dprEps_one, dprEps_counital hω, dprPhi_inverses hω,
    dpr_quasi_coassoc hω, dpr_quasi_cocomm hω, dpr_hexagon1 hω, dpr_hexagon2 hω,
    dpr_qYBE hω⟩

end OMA.S_mo_405861

theorem OMA.solution : type_of% @OMA.S_mo_405861.main :=
  OMA.S_mo_405861.main_proved
