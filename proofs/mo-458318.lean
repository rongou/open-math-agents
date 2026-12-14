import OMAStatements.S_mo_458318
import Mathlib

namespace OMA.MO458318

open OMA.S_mo_458318

open OMA.S_mo_458318

theorem c2_eq : ∀ a b : Bool, c2Mul a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => absurd h (by decide)
  | false, true, h => absurd h (by decide)

theorem c2_self : ∀ a : Bool, c2Mul a a = true
  | true => rfl
  | false => rfl

theorem c2_true : ∀ a : Bool, c2Mul a true = a
  | true => rfl
  | false => rfl

theorem bcase : ∀ b : Bool, b = true ∨ b = false
  | true => Or.inl rfl
  | false => Or.inr rfl

theorem tau_inv {Ks Es : Type} [CommGroup Ks] [CommGroup Es] (D : QuadExtCharData Ks Es)
    (χ : Es → Bool) (hχ : IsQuadChar χ) (hn : ∀ y, χ (D.iota (D.norm y)) = true) :
    ∀ y, χ (D.tau y) = χ y := by
  intro y
  have h := hn y
  rw [D.iota_norm, hχ.2] at h
  exact (c2_eq _ _ h).symm

theorem norm_triv {Ks Es : Type} [CommGroup Ks] [CommGroup Es] (D : QuadExtCharData Ks Es)
    (χ : Es → Bool) (hχ : IsQuadChar χ) (ht : ∀ y, χ (D.tau y) = χ y) :
    ∀ y, χ (D.iota (D.norm y)) = true := by
  intro y
  rw [D.iota_norm, hχ.2, ht]
  exact c2_self _

theorem coset {Ks Es : Type} [CommGroup Ks] [CommGroup Es] (D : QuadExtCharData Ks Es)
    (χ : Es → Bool) (hχ : IsQuadChar χ) (hn : ∀ y, χ (D.iota (D.norm y)) = true)
    (x x0 : Ks) (hx : D.chiEK x = false) (hx0 : D.chiEK x0 = false) :
    χ (D.iota x) = χ (D.iota x0) := by
  have h1 : D.chiEK (x * x0) = true := by
    rw [D.chiEK_char.2, hx, hx0, c2_self]
  obtain ⟨y, hy⟩ := (D.chiEK_ker _).mp h1
  have h2 := hn y
  rw [hy, D.iota_mul, hχ.2] at h2
  exact c2_eq _ _ h2

theorem part1b {Ks Es : Type} [CommGroup Ks] [CommGroup Es] (D : QuadExtCharData Ks Es)
    (χ : Es → Bool) (hχ : IsQuadChar χ) :
    (∀ y, χ (D.tau y) = χ y) ↔
      (∀ x, χ (D.iota x) = true) ∨ (∀ x, χ (D.iota x) = D.chiEK x) := by
  constructor
  · intro ht
    have hn := norm_triv D χ hχ ht
    obtain ⟨x0, hx0⟩ := D.chiEK_nontriv
    have key : ∀ x, D.chiEK x = true → χ (D.iota x) = true := by
      intro x hx
      obtain ⟨y, hy⟩ := (D.chiEK_ker x).mp hx
      rw [← hy]
      exact hn y
    rcases bcase (χ (D.iota x0)) with h0 | h0
    · left
      intro x
      rcases bcase (D.chiEK x) with hx | hx
      · exact key x hx
      · rw [coset D χ hχ hn x x0 hx hx0]
        exact h0
    · right
      intro x
      rcases bcase (D.chiEK x) with hx | hx
      · rw [hx]
        exact key x hx
      · rw [hx, coset D χ hχ hn x x0 hx hx0]
        exact h0
  · intro h
    rcases h with h | h
    · exact tau_inv D χ hχ (fun _ => h _)
    · exact tau_inv D χ hχ (fun y => by rw [h]; exact (D.chiEK_ker _).mpr ⟨y, rfl⟩)

theorem symK_mul {Ks Es : Type} [CommGroup Ks] [CommGroup Es] {D : QuadExtCharData Ks Es} {d : Ks}
    (H : HilbertSymbolData D d) (a y y' : Ks) :
    H.symK a (y * y') = c2Mul (H.symK a y) (H.symK a y') :=
  (H.symK_right a).2 y y'

theorem symK_one {Ks Es : Type} [CommGroup Ks] [CommGroup Es] {D : QuadExtCharData Ks Es} {d : Ks}
    (H : HilbertSymbolData D d) (a : Ks) : H.symK a 1 = true :=
  (H.symK_right a).1

theorem symK_inv {Ks Es : Type} [CommGroup Ks] [CommGroup Es] {D : QuadExtCharData Ks Es} {d : Ks}
    (H : HilbertSymbolData D d) (a t : Ks) : H.symK a t⁻¹ = H.symK a t := by
  have h := symK_mul H a t t⁻¹
  rw [mul_inv_cancel, symK_one H a] at h
  exact (c2_eq _ _ h.symm).symm

theorem p1b_sym {Ks Es : Type} [CommGroup Ks] [CommGroup Es] (D : QuadExtCharData Ks Es) (d : Ks)
    (H : HilbertSymbolData D d) (α : Es) :
    (∀ y, H.symE (D.tau y) α = H.symE y α) ↔
      (∀ x, H.symE (D.iota x) α = true) ∨ (∀ x, H.symE (D.iota x) α = D.chiEK x) :=
  part1b D (fun y => H.symE y α) (H.symE_left α)

theorem p2b {Ks Es : Type} [CommGroup Ks] [CommGroup Es] (D : QuadExtCharData Ks Es) (d : Ks)
    (H : HilbertSymbolData D d) (α : Es) :
    (∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : Ks, D.norm α = c * c := by
  constructor
  · intro h
    apply (H.symK_nondeg _).mp
    intro x
    rw [← H.proj_formula]
    exact h x
  · intro h x
    rw [H.proj_formula]
    exact (H.symK_nondeg _).mpr h x

theorem p2a {Ks Es : Type} [CommGroup Ks] [CommGroup Es] (D : QuadExtCharData Ks Es) (d : Ks)
    (H : HilbertSymbolData D d) (α : Es) :
    (∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c : Ks, D.norm α = d * (c * c) := by
  constructor
  · intro h
    have hsq : ∃ c : Ks, D.norm α * d⁻¹ = c * c := by
      apply (H.symK_nondeg _).mp
      intro x
      rw [symK_mul H, symK_inv H, ← H.proj_formula, h, H.chiEK_eq_symK]
      exact c2_self _
    obtain ⟨c, hc⟩ := hsq
    refine ⟨c, ?_⟩
    rw [← hc, mul_comm d, inv_mul_cancel_right]
  · rintro ⟨c, hc⟩ x
    have hs : H.symK x (c * c) = true := (H.symK_nondeg (c * c)).mpr ⟨c, rfl⟩ x
    rw [H.proj_formula, hc, symK_mul H, H.chiEK_eq_symK, hs, c2_true]

theorem qext {K : Type} {d : K} (x y : QuadExt K d) (h1 : x.re = y.re) (h2 : x.im = y.im) :
    x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

theorem norm_ne {K : Type} [Field K] (d : K) (hd : ∀ c : K, c * c ≠ d) (a b : K)
    (hab : a ≠ 0 ∨ b ≠ 0) : a * a - d * (b * b) ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · rw [hb] at h
    rcases hab with ha | hb'
    · apply ha
      have h' : a * a = 0 := by linear_combination h
      exact mul_self_eq_zero.mp h'
    · exact hb' hb
  · apply hd (a / b)
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hb hb)]
    linear_combination h

theorem ne_zero_comp {K : Type} [Field K] {d : K} (a b : K)
    (h : (⟨a, b⟩ : QuadExt K d) ≠ QuadExt.zero) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  apply h
  have ha : a = 0 := by
    by_contra ha
    exact hc (Or.inl ha)
  have hb : b = 0 := by
    by_contra hb
    exact hc (Or.inr hb)
  subst ha
  subst hb
  rfl

theorem nz_of_norm {K : Type} [Field K] {d : K} (p q : K) (h : p * p + d * (q * -q) ≠ 0) :
    (⟨p, q⟩ : QuadExt K d) ≠ QuadExt.zero := by
  intro h0
  apply h
  have r : p = 0 := by
    have t := congrArg QuadExt.re h0
    exact t
  have i : q = 0 := by
    have t := congrArg QuadExt.im h0
    exact t
  rw [r, i]
  ring

theorem fwd_one {K : Type} [Field K] (d : K) (h2 : (2 : K) ≠ 0) (a b p q : K)
    (r1 : a = a * (p * p + d * (q * q)) + d * (b * (p * q + q * p)))
    (r2 : -b = a * (p * q + q * p) + b * (p * p + d * (q * q)))
    (r3 : p * p + d * (q * -q) = 1) :
    a * a - d * (b * b) = (a * p + d * (b * q)) * (a * p + d * (b * q)) := by
  have T1 : 2 * ((d * q) * (a * q + b * p)) = 0 := by
    linear_combination (-1 : K) * r1 - a * r3
  have T2 : 2 * (p * (a * q + b * p)) = 0 := by
    linear_combination (-1 : K) * r2 + b * r3
  have hs : a * q + b * p = 0 := by
    by_contra hs
    have hdq : d * q = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp T1).resolve_left h2)).resolve_right hs
    have hp : p = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp T2).resolve_left h2)).resolve_right hs
    have h10 : (1 : K) = 0 := by
      linear_combination (-1 : K) * r3 + p * hp - q * hdq
    exact one_ne_zero h10
  linear_combination (-(a * a - d * (b * b))) * r3 - d * (a * q + b * p) * hs

theorem fwd_neg {K : Type} [Field K] (d : K) (h2 : (2 : K) ≠ 0) (a b p q : K)
    (r1 : a = a * (p * p + d * (q * q)) + d * (b * (p * q + q * p)))
    (r2 : -b = a * (p * q + q * p) + b * (p * p + d * (q * q)))
    (r3 : p * p + d * (q * -q) = -1) :
    a * a - d * (b * b) = d * ((a * q + b * p) * (a * q + b * p)) := by
  have U1 : 2 * (p * (a * p + d * (b * q))) = 0 := by
    linear_combination (-1 : K) * r1 + a * r3
  have U2 : 2 * (q * (a * p + d * (b * q))) = 0 := by
    linear_combination (-1 : K) * r2 - b * r3
  have hs : a * p + d * (b * q) = 0 := by
    by_contra hs
    have hp : p = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp U1).resolve_left h2)).resolve_right hs
    have hq : q = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp U2).resolve_left h2)).resolve_right hs
    have h10 : (1 : K) = 0 := by
      linear_combination r3 - p * hp + d * q * hq
    exact one_ne_zero h10
  linear_combination (a * a - d * (b * b)) * r3 - (a * p + d * (b * q)) * hs

theorem back_one {K : Type} [Field K] (a b d c e P Q : K) (hce : c * e = 1)
    (hN : a * a - d * (b * b) = c * c) (hP : P = a * e) (hQ : Q = -(b * e)) :
    a = a * (P * P + d * (Q * Q)) + d * (b * (P * Q + Q * P)) ∧
    -b = a * (P * Q + Q * P) + b * (P * P + d * (Q * Q)) ∧
    P * P + d * (Q * -Q) = 1 ∧
    P * -Q + Q * P = 0 := by
  subst hP
  subst hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-(a * (c * e + 1))) * hce - (a * e ^ 2) * hN
  · linear_combination (b * (c * e + 1)) * hce + (b * e ^ 2) * hN
  · linear_combination (c * e + 1) * hce + (e ^ 2) * hN
  · ring

theorem back_neg {K : Type} [Field K] (a b d c e f P Q : K) (hce : c * e = 1) (hdf : d * f = 1)
    (hN : a * a - d * (b * b) = d * (c * c)) (hP : P = -(b * e)) (hQ : Q = a * f * e) :
    a = a * (P * P + d * (Q * Q)) + d * (b * (P * Q + Q * P)) ∧
    -b = a * (P * Q + Q * P) + b * (P * P + d * (Q * Q)) ∧
    P * P + d * (Q * -Q) = -1 ∧
    P * -Q + Q * P = 0 := by
  subst hP
  subst hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-(a * (c * e + 1))) * hce +
      (a * b ^ 2 * e ^ 2 - a ^ 3 * f * e ^ 2 - a * e ^ 2 * c ^ 2) * hdf - (a * f * e ^ 2) * hN
  · linear_combination (b * (c * e + 1)) * hce +
      (b * e ^ 2 * c ^ 2 + b ^ 3 * e ^ 2 - a ^ 2 * b * f * e ^ 2) * hdf + (b * f * e ^ 2) * hN
  · linear_combination (-(c * e + 1)) * hce -
      (e ^ 2 * c ^ 2 + a ^ 2 * f * e ^ 2 + b ^ 2 * e ^ 2) * hdf - (f * e ^ 2) * hN
  · ring

theorem p3neg {K : Type} [Field K] (d : K) (h2 : (2 : K) ≠ 0) (hd : ∀ c : K, c * c ≠ d) (a b : K)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
        QuadExt.conj (⟨a, b⟩ : QuadExt K d) = QuadExt.mul ⟨a, b⟩ (QuadExt.mul β β) ∧
        QuadExt.mul β β.conj = QuadExt.negOne) ↔
      (∃ c : K, c ≠ 0 ∧ QuadExt.norm (⟨a, b⟩ : QuadExt K d) = d * (c * c)) := by
  constructor
  · rintro ⟨⟨p, q⟩, -, e1, e2⟩
    have r1 : a = a * (p * p + d * (q * q)) + d * (b * (p * q + q * p)) := by
      have t := congrArg QuadExt.re e1
      exact t
    have r2 : -b = a * (p * q + q * p) + b * (p * p + d * (q * q)) := by
      have t := congrArg QuadExt.im e1
      exact t
    have r3 : p * p + d * (q * -q) = -1 := by
      have t := congrArg QuadExt.re e2
      exact t
    have hN := fwd_neg d h2 a b p q r1 r2 r3
    refine ⟨a * q + b * p, ?_, hN⟩
    intro hc0
    apply norm_ne d hd a b hab
    linear_combination hN + d * (a * q + b * p) * hc0
  · rintro ⟨c, hc, hN⟩
    have hN' : a * a - d * (b * b) = d * (c * c) := hN
    have hd0 : d ≠ 0 := by
      intro h0
      apply hd 0
      rw [h0]
      exact mul_zero 0
    obtain ⟨g1, g2, g3, g4⟩ :=
      back_neg a b d c c⁻¹ d⁻¹ _ _ (mul_inv_cancel₀ hc) (mul_inv_cancel₀ hd0) hN' rfl rfl
    refine ⟨⟨-(b * c⁻¹), a * d⁻¹ * c⁻¹⟩,
      nz_of_norm _ _ (ne_of_eq_of_ne g3 (neg_ne_zero.mpr one_ne_zero)), ?_, ?_⟩
    · exact qext _ _ g1 g2
    · exact qext _ _ g3 g4

theorem p3one {K : Type} [Field K] (d : K) (h2 : (2 : K) ≠ 0) (hd : ∀ c : K, c * c ≠ d) (a b : K)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
        QuadExt.conj (⟨a, b⟩ : QuadExt K d) = QuadExt.mul ⟨a, b⟩ (QuadExt.mul β β) ∧
        QuadExt.mul β β.conj = QuadExt.one) ↔
      (∃ c : K, c ≠ 0 ∧ QuadExt.norm (⟨a, b⟩ : QuadExt K d) = c * c) := by
  constructor
  · rintro ⟨⟨p, q⟩, -, e1, e2⟩
    have r1 : a = a * (p * p + d * (q * q)) + d * (b * (p * q + q * p)) := by
      have t := congrArg QuadExt.re e1
      exact t
    have r2 : -b = a * (p * q + q * p) + b * (p * p + d * (q * q)) := by
      have t := congrArg QuadExt.im e1
      exact t
    have r3 : p * p + d * (q * -q) = 1 := by
      have t := congrArg QuadExt.re e2
      exact t
    have hN := fwd_one d h2 a b p q r1 r2 r3
    refine ⟨a * p + d * (b * q), ?_, hN⟩
    intro hc0
    apply norm_ne d hd a b hab
    linear_combination hN + (a * p + d * (b * q)) * hc0
  · rintro ⟨c, hc, hN⟩
    have hN' : a * a - d * (b * b) = c * c := hN
    obtain ⟨g1, g2, g3, g4⟩ := back_one a b d c c⁻¹ _ _ (mul_inv_cancel₀ hc) hN' rfl rfl
    refine ⟨⟨a * c⁻¹, -(b * c⁻¹)⟩, nz_of_norm _ _ (ne_of_eq_of_ne g3 one_ne_zero), ?_, ?_⟩
    · exact qext _ _ g1 g2
    · exact qext _ _ g3 g4

theorem p4 {K : Type} [Field K] :
    QuadExt.norm (⟨2, 1⟩ : QuadExt K 2) = 2 * (1 * 1) ∧
    QuadExt.conj (⟨2, 1⟩ : QuadExt K 2) = QuadExt.mul ⟨2, 1⟩ (QuadExt.mul ⟨-1, 1⟩ ⟨-1, 1⟩) ∧
    QuadExt.mul (⟨-1, 1⟩ : QuadExt K 2) (QuadExt.conj ⟨-1, 1⟩) = QuadExt.negOne ∧
    QuadExt.norm (⟨3, 2⟩ : QuadExt K 2) = 1 * 1 ∧
    QuadExt.conj (⟨3, 2⟩ : QuadExt K 2) = QuadExt.mul ⟨3, 2⟩ (QuadExt.mul ⟨3, -2⟩ ⟨3, -2⟩) ∧
    QuadExt.mul (⟨3, -2⟩ : QuadExt K 2) (QuadExt.conj ⟨3, -2⟩) = QuadExt.one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [QuadExt.norm]
    ring
  · apply qext
    · simp only [QuadExt.conj, QuadExt.mul]
      ring
    · simp only [QuadExt.conj, QuadExt.mul]
      ring
  · apply qext
    · simp only [QuadExt.mul, QuadExt.conj, QuadExt.negOne]
      ring
    · simp only [QuadExt.mul, QuadExt.conj, QuadExt.negOne]
      ring
  · simp only [QuadExt.norm]
    ring
  · apply qext
    · simp only [QuadExt.conj, QuadExt.mul]
      ring
    · simp only [QuadExt.conj, QuadExt.mul]
      ring
  · apply qext
    · simp only [QuadExt.mul, QuadExt.conj, QuadExt.one]
      ring
    · simp only [QuadExt.mul, QuadExt.conj, QuadExt.one]
      ring

theorem main' : 
    (∀ (Kstar Estar : Type) [CommGroup Kstar] [CommGroup Estar]
      (D : QuadExtCharData Kstar Estar) (χ : Estar → Bool),
      IsQuadChar χ →
      ((∀ x, χ (D.iota x) = D.chiEK x) →
        (∃ y, χ y = false) ∧ (∀ y, χ (D.tau y) = χ y)) ∧
      ((∀ y, χ (D.tau y) = χ y) ↔
        (∀ x, χ (D.iota x) = true) ∨ (∀ x, χ (D.iota x) = D.chiEK x))) ∧
    (∀ (Kstar Estar : Type) [CommGroup Kstar] [CommGroup Estar]
      (D : QuadExtCharData Kstar Estar) (d : Kstar)
      (H : HilbertSymbolData D d) (α : Estar),
      ((∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c : Kstar, D.norm α = d * (c * c)) ∧
      ((∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : Kstar, D.norm α = c * c) ∧
      ((∀ y, H.symE (D.tau y) α = H.symE y α) ↔
        (∃ c : Kstar, D.norm α = c * c) ∨ (∃ c : Kstar, D.norm α = d * (c * c)))) ∧
    (∀ (K : Type) [Field K] (d : K),
      (2 : K) ≠ 0 → (∀ c : K, c * c ≠ d) →
      ∀ (α : QuadExt K d), α ≠ QuadExt.zero →
        ((∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
            α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
            QuadExt.mul β β.conj = QuadExt.negOne) ↔
          (∃ c : K, c ≠ 0 ∧ α.norm = d * (c * c))) ∧
        ((∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
            α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
            QuadExt.mul β β.conj = QuadExt.one) ↔
          (∃ c : K, c ≠ 0 ∧ α.norm = c * c))) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (∀ c : K, c * c ≠ 2) →
      let α : QuadExt K 2 := ⟨2, 1⟩
      let β : QuadExt K 2 := ⟨-1, 1⟩
      let α' : QuadExt K 2 := ⟨3, 2⟩
      let β' : QuadExt K 2 := ⟨3, -2⟩
      α.norm = 2 * (1 * 1) ∧
      α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
      QuadExt.mul β β.conj = QuadExt.negOne ∧
      α'.norm = 1 * 1 ∧
      α'.conj = QuadExt.mul α' (QuadExt.mul β' β') ∧
      QuadExt.mul β' β'.conj = QuadExt.one)
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ks Es _ _ D χ hχ
    refine ⟨?_, part1b D χ hχ⟩
    intro hι
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := D.chiEK_nontriv
      exact ⟨D.iota x, by rw [hι, hx]⟩
    · exact tau_inv D χ hχ (fun y => by rw [hι]; exact (D.chiEK_ker _).mpr ⟨y, rfl⟩)
  · intro Ks Es _ _ D d H α
    exact ⟨p2a D d H α, p2b D d H α,
      (p1b_sym D d H α).trans (or_congr (p2b D d H α) (p2a D d H α))⟩
  · intro K _ d h2 hd α hα
    obtain ⟨a, b⟩ := α
    have hab : a ≠ 0 ∨ b ≠ 0 := ne_zero_comp a b hα
    exact ⟨p3neg d h2 hd a b hab, p3one d h2 hd a b hab⟩
  · intro K _ _ _
    exact p4

end OMA.MO458318

theorem OMA.solution : type_of% @OMA.S_mo_458318.main := by
  exact OMA.MO458318.main'
