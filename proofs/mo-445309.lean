import OMAStatements.S_mo_445309

/-
Crux. For all s, v, w, A in ℂ[m]⟦t⟧ with constant terms 0, 1, 0, 1,
respectively, writing D = ∂/∂t, if D s = v, D v = -(1+m)*s+2*m*s^3, D w = -m*s^2,
and D A = w*A, then, writing δ = 4*m*(1-m)*∂/∂m and B = A*s,
D² A + δ A + 2*m*t*D A + m*t²*A = 0 and
D² B + δ B + 2*m*t*D B + (1-m+m*t²)*B = 0.
-/

namespace OMA.MO445309

open scoped BigOperators
open PowerSeries (coeff)
open OMA.S_mo_445309

private abbrev R := Polynomial ℂ
private abbrev P := PowerSeries R
private noncomputable abbrev D := PowerSeries.derivative R
private noncomputable abbrev m : P := PowerSeries.C Polynomial.X
private noncomputable abbrev t : P := PowerSeries.X
private noncomputable abbrev cc : P →+* R := PowerSeries.constantCoeff

private theorem coeff_zero (f : P) : coeff 0 f = cc f := PowerSeries.coeff_zero_eq_constantCoeff_apply f

private theorem natUnit (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
  rw [← Polynomial.C_eq_natCast]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)).map Polynomial.C

private theorem coeff_D (f : P) (n : ℕ) :
    coeff n (D f) = coeff (n+1) f * (↑(n+1) : R) := by
  simpa [mul_comm] using PowerSeries.coeff_derivative f n

private def Agree (n : ℕ) (f g : P) : Prop := ∀ i < n, coeff i f = coeff i g

private theorem agree_refl (n : ℕ) (f : P) : Agree n f f := fun _ _ => rfl

private theorem agree_add {n : ℕ} {f g r q : P} (h : Agree n f g) (h' : Agree n r q) :
    Agree n (f+r) (g+q) := by
  intro i hi
  simpa only [map_add] using congrArg₂ (· + ·) (h i hi) (h' i hi)

private theorem agree_mul {n : ℕ} {f g r q : P} (h : Agree n f g) (h' : Agree n r q) :
    Agree n (f*r) (g*q) := by
  intro i hi
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hh : ij.1 + ij.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h _ (by omega), h' _ (by omega)]

private theorem agree_pow {n : ℕ} {f g : P} (h : Agree n f g) (j : ℕ) :
    Agree n (f^j) (g^j) := by
  induction j with
  | zero => simpa using agree_refl n 1
  | succ j ih => simpa only [pow_succ] using agree_mul ih h

private theorem agree_of_D {n : ℕ} {f g : P} (h0 : cc f = cc g)
    (h : Agree n (D f) (D g)) : Agree (n+1) f g := by
  intro i hi
  cases i with
  | zero => simpa only [coeff_zero] using h0
  | succ i =>
    have hh := h i (by omega)
    rw [coeff_D, coeff_D] at hh
    exact (natUnit _ (by omega)).mul_right_cancel hh

private noncomputable def integrate (c : R) (f : P) : P :=
  PowerSeries.mk fun
    | 0 => c
    | n+1 => coeff n f * Polynomial.C ((↑(n+1) : ℂ)⁻¹)

private theorem cc_integrate (c : R) (f : P) : cc (integrate c f) = c := rfl

private theorem D_integrate (c : R) (f : P) : D (integrate c f) = f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_D]
  simp only [integrate, PowerSeries.coeff_mk, mul_assoc]
  rw [← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀, map_one, mul_one]
  exact Nat.cast_ne_zero.mpr (by omega)

private theorem integrate_agree {n : ℕ} (c : R) {f g : P} (h : Agree n f g) :
    Agree (n+1) (integrate c f) (integrate c g) :=
  agree_of_D (by simp only [cc_integrate]) (by simpa only [D_integrate])

-- Formal integration gains one coefficient of agreement, so the iterates stabilize.
private theorem system_exists {ι : Type} (rhs : (ι → P) → ι → P) (init : ι → R)
    (hr : ∀ n f g, (∀ i, Agree n (f i) (g i)) → ∀ i, Agree n (rhs f i) (rhs g i)) :
    ∃ y : ι → P, (∀ i, cc (y i) = init i) ∧ (∀ i, D (y i) = rhs y i) := by
  let step : (ι → P) → ι → P := fun f i => integrate (init i) (rhs f i)
  let pic : ℕ → ι → P := fun n => (step^[n]) (fun _ => 0)
  have hp (n : ℕ) : pic (n+1) = step (pic n) := Function.iterate_succ_apply' _ _ _
  have hs (n : ℕ) (i : ι) : Agree n (pic n i) (pic (n+1) i) := by
    induction n generalizing i with
    | zero => exact fun j hj => (Nat.not_lt_zero j hj).elim
    | succ n ih =>
      rw [hp (n+1), hp n]
      exact integrate_agree _ (hr n _ _ (fun j => by rw [← hp n]; exact ih j) i)
  let y : ι → P := fun i => PowerSeries.mk fun j => coeff j (pic (j+1) i)
  have hy (n : ℕ) (i : ι) : Agree n (y i) (pic n i) := by
    induction n with
    | zero => exact fun j hj => (Nat.not_lt_zero j hj).elim
    | succ n ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
      · subst j
        exact PowerSeries.coeff_mk _ _
      · exact (ih j hl).trans (hs n i j hl)
  have hy' (i : ι) : y i = step y i := by
    apply PowerSeries.ext
    intro n
    have ha := integrate_agree (init i) (hr n y (pic n) (hy n) i)
    exact (hy (n+1) i n (by omega)).trans (by
      rw [hp n]
      exact (ha n (by omega)).symm)
  refine ⟨y, ?_, ?_⟩
  · intro i
    rw [hy' i]
    exact cc_integrate _ _
  · intro i
    exact (congrArg (fun f : P => D f) (hy' i)).trans (D_integrate _ _)

private theorem jacobi_exists :
    ∃ s v w A : P, cc s = 0 ∧ cc v = 1 ∧ cc w = 0 ∧ cc A = 1 ∧
      D s = v ∧ D v = -(1+m)*s+2*m*s^3 ∧ D w = -m*s^2 ∧ D A = w*A := by
  let rhs (y : Fin 4 → P) : Fin 4 → P :=
    ![y 1, -(1+m)*y 0+2*m*(y 0)^3, -m*(y 0)^2, y 2*y 3]
  let init : Fin 4 → R := ![0,1,0,1]
  obtain ⟨y, hy, hd⟩ := system_exists rhs init (by
    intro n f g h i
    fin_cases i
    · exact h 1
    · exact agree_add (agree_mul (agree_refl _ _) (h 0))
        (agree_mul (agree_refl _ _) (agree_pow (h 0) 3))
    · exact agree_mul (agree_refl _ _) (agree_pow (h 0) 2)
    · exact agree_mul (h 2) (h 3))
  exact ⟨y 0, y 1, y 2, y 3, hy 0, hy 1, hy 2, hy 3, hd 0, hd 1, hd 2, hd 3⟩

private noncomputable def deltaCoeff (f : R) : R :=
  4 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative f

private theorem dc_add (f g : R) : deltaCoeff (f+g) = deltaCoeff f + deltaCoeff g := by
  simp only [deltaCoeff, map_add, mul_add]

private theorem dc_mul (f g : R) : deltaCoeff (f*g) = f * deltaCoeff g + g * deltaCoeff f := by
  simp only [deltaCoeff, Polynomial.derivative_mul]
  ring

private theorem dc_const (c : ℂ) : deltaCoeff (Polynomial.C c) = 0 := by
  simp [deltaCoeff]

private theorem dc_nat (n : ℕ) : deltaCoeff (n : R) = 0 := by
  rw [← Polynomial.C_eq_natCast, dc_const]

private noncomputable def delta : P →+ P where
  toFun f := PowerSeries.mk fun n => deltaCoeff (coeff n f)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp [deltaCoeff]
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, map_add, dc_add]

private theorem coeff_delta (f : P) (n : ℕ) :
    coeff n (delta f) = deltaCoeff (coeff n f) := by
  change coeff n (PowerSeries.mk (fun j => deltaCoeff (coeff j f))) = _
  rw [PowerSeries.coeff_mk]

private theorem cc_delta (f : P) : cc (delta f) = deltaCoeff (cc f) := by
  simpa only [coeff_zero] using coeff_delta f 0

private theorem dc_sum {ι : Type*} (S : Finset ι) (f : ι → R) :
    deltaCoeff (∑ i ∈ S, f i) = ∑ i ∈ S, deltaCoeff (f i) := by
  simp only [deltaCoeff, Polynomial.derivative_sum, Finset.mul_sum]

private theorem delta_mul (f g : P) : delta (f*g) = f * delta g + g * delta f := by
  apply PowerSeries.ext
  intro n
  rw [mul_comm g (delta f)]
  simp only [coeff_delta, PowerSeries.coeff_mul, map_add, dc_sum, dc_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  ring

private theorem D_delta (f : P) : D (delta f) = delta (D f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_D, coeff_delta, dc_mul, dc_nat, mul_zero, zero_mul, zero_add, add_zero, mul_comm]

private theorem delta_C (c : R) : delta (PowerSeries.C c) = PowerSeries.C (deltaCoeff c) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_delta, PowerSeries.coeff_C]
  split_ifs
  · rfl
  · simp [deltaCoeff]

private theorem delta_one : delta (1 : P) = 0 := by
  rw [← (PowerSeries.C (R := R)).map_one, delta_C]
  simp [deltaCoeff]

private theorem delta_two : delta (2 : P) = 0 := by
  rw [← map_ofNat (PowerSeries.C (R := R)) 2, delta_C]
  simp [deltaCoeff]

private theorem delta_m : delta m = 4*m*(1-m) := by
  rw [delta_C]
  simp only [deltaCoeff, Polynomial.derivative_X, mul_one, map_mul, map_sub, map_one, map_ofNat]

private theorem delta_sq (f : P) : delta (f^2) = 2*f*delta f := by
  simp only [pow_two, delta_mul]
  ring

private theorem delta_cube (f : P) : delta (f^3) = 3*f^2*delta f := by
  rw [show f^3 = f^2*f by ring, delta_mul, delta_sq]
  ring

private theorem D_mul (f g : P) : D (f*g) = f * D g + g * D f := by
  simp only [Derivation.leibniz, smul_eq_mul]

private theorem D_one : D (1 : P) = 0 := PowerSeries.derivative_one

private theorem D_nat (n : ℕ) : D (n : P) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := R)), PowerSeries.derivative_C]

private theorem D_two : D (2 : P) = 0 := D_nat 2

private theorem D_sq (f : P) : D (f^2) = 2*f*D f := by
  simp only [pow_two, D_mul]
  ring

private theorem D_cube (f : P) : D (f^3) = 3*f^2*D f := by
  rw [show f^3 = f^2*f by ring, D_mul, D_sq]
  ring

private theorem linear_first {f g p q : P} (h0 : cc f = cc g)
    (hf : D f = p*f+q) (hg : D g = p*g+q) : f = g := by
  have h (n : ℕ) : Agree n f g := by
    induction n with
    | zero => exact fun j hj => (Nat.not_lt_zero j hj).elim
    | succ n ih =>
      apply agree_of_D h0
      rw [hf, hg]
      exact agree_add (agree_mul (agree_refl _ _) ih) (agree_refl _ _)
  exact PowerSeries.ext fun n => h (n+1) n (by omega)

private theorem linear_second {f g p q : P} (h0 : cc f = cc g) (h1 : cc (D f) = cc (D g))
    (hf : D (D f) = p*f+q) (hg : D (D g) = p*g+q) : f = g := by
  have h (n : ℕ) : Agree n f g ∧ Agree n (D f) (D g) := by
    induction n with
    | zero => exact ⟨fun j hj => (Nat.not_lt_zero j hj).elim, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ n ih =>
      refine ⟨agree_of_D h0 ih.2, agree_of_D h1 ?_⟩
      rw [hf, hg]
      exact agree_add (agree_mul (agree_refl _ _) ih.1) (agree_refl _ _)
  exact PowerSeries.ext fun n => (h (n+1)).1 n (by omega)

private theorem jacobi_pde {s v w A : P}
    (hs0 : cc s = 0) (hv0 : cc v = 1) (hw0 : cc w = 0) (hA0 : cc A = 1)
    (hs : D s = v) (hv : D v = -(1+m)*s+2*m*s^3) (hw : D w = -m*s^2)
    (hA : D A = w*A) :
    D (D A) + delta A + 2*m*t*D A + m*t^2*A = 0 ∧
      D (D (A*s)) + delta (A*s) + 2*m*t*D (A*s) + (1-m+m*t^2)*(A*s) = 0 := by
  have hm : D m = 0 := PowerSeries.derivative_C
  have ht : D t = 1 := PowerSeries.derivative_X
  have ht0 : cc t = 0 := PowerSeries.constantCoeff_X
  -- The Jacobi first integral is constant by the differential system.
  have he : v^2 = 1-(1+m)*s^2+m*s^4 := by
    apply PowerSeries.derivative.ext
    · simp only [D_sq, map_add, map_sub, D_one, D_mul, hm, hs, hv,
        PowerSeries.derivative_pow]
      ring
    · simp [hs0, hv0]
  let W := w+m*t
  have hW : D W = m*(1-s^2) := by
    simp only [W, map_add, D_mul, hw, hm, ht]
    ring
  have hW0 : cc W = 0 := by simp [W, hw0, ht0]
  let L := -(1+m)+6*m*s^2
  let Q := 4*m*(1-m)*(-s+2*s^3)
  let p := 2*m*s*(1-s^2)-2*W*v
  have hp : D p = -4*m*s^2*v-2*W*D v := by
    simp only [p, map_sub, D_mul, D_sq, D_one, D_two, hm, hW, hs]
    ring
  have hvv : D (D v) = L*v := by
    rw [hv]
    simp only [map_add, map_neg, D_mul, D_one, D_two, hm, hs, D_cube, L]
    ring
  -- The modulus derivative and p have the same linearized equation and initial data.
  have hds : delta s = p := by
    apply linear_second (p := L) (q := Q)
    · simp [cc_delta, hs0, deltaCoeff, p, hW0]
    · rw [D_delta, hs, cc_delta, hv0, hp]
      simp [deltaCoeff, hs0, hW0]
    · rw [D_delta, D_delta, hs, hv]
      simp only [map_add, map_neg, delta_one, delta_two, delta_m, delta_mul,
        delta_cube, L, Q]
      ring
    · rw [hp]
      simp only [map_sub, map_neg, D_mul, D_sq, D_two, hm, hW, hvv, hs]
      rw [show D (4 : P) = 0 by exact D_nat 4, hv]
      dsimp only [L, Q, p]
      linear_combination -8*m*s * he
  let F := m*s^2-W^2-m*(1-m)*t^2
  have hF : D F = 2*m*s*v-2*m*(1-s^2)*W-2*m*(1-m)*t := by
    simp only [F, map_sub, D_mul, D_sq, D_one, hm, hs, hW, ht]
    ring
  have hdw : delta w = D F := by
    apply PowerSeries.derivative.ext
    · rw [D_delta, hw, hF]
      simp only [map_neg, delta_mul, delta_m, delta_sq, hds, map_sub, D_mul, D_sq,
        D_one, D_two, hm, hs, hv, hW, ht, p]
      linear_combination -2*m * he
    · rw [cc_delta, hw0, hF]
      simp [deltaCoeff, hs0, ht0, hW0]
  have hdA : delta A = A*F := by
    apply linear_first (p := w) (q := A*D F)
    · rw [cc_delta, hA0]
      simp [F, hs0, ht0, hW0, deltaCoeff]
    · rw [D_delta, hA, delta_mul, hdw]
    · rw [D_mul, hA]
      ring
  constructor
  · rw [hdA]
    conv_lhs => rw [hA, D_mul, hw, hA]
    dsimp only [F, W]
    ring
  · simp only [delta_mul, map_add, D_mul, hA, hs, hw, hv, hdA, hds]
    dsimp only [F, p, W]
    ring

-- Multiplying by the factorial gives the coefficients of the exponential series.
private noncomputable def jet (n : ℕ) (f : P) : R := (n.factorial : R) * coeff n f

private theorem jet_zero (f : P) : jet 0 f = cc f := by
  simp [jet, coeff_zero]

private theorem jet_add (n : ℕ) (f g : P) : jet n (f+g) = jet n f + jet n g := by
  simp only [jet, map_add, mul_add]

private theorem jet_C_mul (n : ℕ) (c : R) (f : P) :
    jet n (PowerSeries.C c * f) = c * jet n f := by
  simp only [jet, PowerSeries.coeff_C_mul]
  ring

private theorem jet_D (n : ℕ) (f : P) : jet n (D f) = jet (n+1) f := by
  rw [jet, coeff_D, jet, Nat.factorial_succ, Nat.cast_mul]
  ring

private theorem jet_delta (n : ℕ) (f : P) : jet n (delta f) = deltaCoeff (jet n f) := by
  simp only [jet, coeff_delta, dc_mul, dc_nat, mul_zero, add_zero]

private theorem jet_tD (n : ℕ) (f : P) :
    jet (n+1) (t*D f) = ((n+1 : ℕ) : R) * jet (n+1) f := by
  rw [jet, PowerSeries.coeff_succ_X_mul, coeff_D, jet]
  ring

private theorem jet_tt (n : ℕ) (f : P) :
    jet (n+2) (t^2*f) = ((n+2 : ℕ) : R) * ((n+1 : ℕ) : R) * jet n f := by
  rw [jet, PowerSeries.coeff_X_pow_mul, jet, show n+2=(n+1)+1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  ring

private def SatisfiesPDE (c : R) (f : P) : Prop :=
  D (D f) + delta f + PowerSeries.C (2*Polynomial.X)*(t*D f) +
    m*(t^2*f) + PowerSeries.C c*f = 0

private noncomputable def nextJet (c : R) (n : ℕ) (u v : R) : R :=
  -deltaCoeff v - (2*Polynomial.X*((n+2 : ℕ) : R)+c)*v -
    Polynomial.X*((n+2 : ℕ) : R)*((n+1 : ℕ) : R)*u

private theorem jet_rec {f : P} {c : R} (h : SatisfiesPDE c f) (n : ℕ) :
    jet (n+4) f = nextJet c n (jet n f) (jet (n+2) f) := by
  have hh := congrArg (jet (n+2)) h
  simp only [jet_add, jet_D, jet_delta, jet_C_mul, jet_tt,
    show n+2=(n+1)+1 by omega, jet_tD] at hh
  dsimp only [nextJet]
  have hz : jet (n+1+1) (0 : P) = 0 := by simp [jet]
  rw [hz] at hh
  linear_combination hh

private theorem matchJets {f : P} {c : R} (h : SatisfiesPDE c f)
    (even odd : ℕ → R)
    (h0 : jet 0 f = even 0) (h1 : jet 1 f = odd 0)
    (h2 : jet 2 f = even 1) (h3 : jet 3 f = odd 1)
    (he : ∀ n, even (n+2) = nextJet c (2*n) (even n) (even (n+1)))
    (ho : ∀ n, odd (n+2) = nextJet c (2*n+1) (odd n) (odd (n+1)))
    (n : ℕ) : jet (2*n) f = even n ∧ jet (2*n+1) f = odd n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨h0, h1⟩
  | one => exact ⟨h2, h3⟩
  | more n ih ih' =>
    constructor
    · rw [show 2*(n+2)=2*n+4 by omega, jet_rec h, ih.1,
        show 2*n+2=2*(n+1) by omega, ih'.1, he]
    · rw [show 2*(n+2)+1=(2*n+1)+4 by omega, jet_rec h, ih.2,
        show 2*n+1+2=2*(n+1)+1 by omega, ih'.2, ho]

private noncomputable abbrev liftInt := Polynomial.mapRingHom (Int.castRingHom ℂ)

private noncomputable def aJet (n : ℕ) : R := -(-1 : R)^n * liftInt (a n)
private noncomputable def bJet (n : ℕ) : R := (-1 : R)^n * liftInt (b n)

private theorem dc_scale (n : ℕ) (f : R) :
    deltaCoeff ((-1 : R)^n * f) = (-1 : R)^n * deltaCoeff f := by
  have hn : Polynomial.C ((-1 : ℂ)^n) = (-1 : R)^n := by
    rw [map_pow, map_neg, map_one]
  rw [dc_mul, ← hn, dc_const, mul_zero, add_zero]

private theorem dc_neg (f : R) : deltaCoeff (-f) = -deltaCoeff f := by
  simp only [deltaCoeff, map_neg, mul_neg]

private theorem aJet_rec (n : ℕ) :
    aJet (n+2) = nextJet 0 (2*n) (aJet n) (aJet (n+1)) := by
  have ha :
      liftInt (a (n+2)) = deltaCoeff (liftInt (a (n+1))) +
        (↑(4*(n+1) : ℕ) : R)*Polynomial.X*liftInt (a (n+1)) -
        (↑((2*n+2)*(2*n+1) : ℕ) : R)*Polynomial.X*liftInt (a n) := by
    rw [a]
    simp only [liftInt, Polynomial.coe_mapRingHom, Polynomial.map_X, map_add, map_sub, map_mul,
      map_natCast, map_one, map_ofNat, deltaCoeff, Polynomial.derivative_map]
  simp only [aJet, nextJet, ha, neg_mul, dc_neg, dc_scale]
  simp only [pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul]
  ring

private theorem bJet_rec (n : ℕ) :
    bJet (n+2) = nextJet (1-Polynomial.X) (2*n+1) (bJet n) (bJet (n+1)) := by
  have hb :
      liftInt (b (n+2)) = deltaCoeff (liftInt (b (n+1))) +
        (1+(↑(4*n+5 : ℕ) : R)*Polynomial.X)*liftInt (b (n+1)) -
        (↑((2*n+3)*(2*n+2) : ℕ) : R)*Polynomial.X*liftInt (b n) := by
    rw [b]
    simp only [liftInt, Polynomial.coe_mapRingHom, Polynomial.map_X, map_add, map_sub, map_mul,
      map_natCast, map_one, map_ofNat, deltaCoeff, Polynomial.derivative_map]
  simp only [bJet, nextJet, hb, dc_scale]
  simp only [pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul]
  ring

private theorem identifyJets {s v w A : P}
    (hs0 : cc s = 0) (hv0 : cc v = 1) (hw0 : cc w = 0) (hA0 : cc A = 1)
    (hs : D s = v) (hv : D v = -(1+m)*s+2*m*s^3) (hw : D w = -m*s^2)
    (hA : D A = w*A) :
    (∀ n, jet (2*n) A = aJet n ∧ jet (2*n+1) A = 0) ∧
    (∀ n, jet (2*n) (A*s) = 0 ∧ jet (2*n+1) (A*s) = bJet n) := by
  obtain ⟨eA, eB⟩ := jacobi_pde hs0 hv0 hw0 hA0 hs hv hw hA
  have hm : D m = 0 := PowerSeries.derivative_C
  have eA' : SatisfiesPDE 0 A := by
    unfold SatisfiesPDE
    simp only [map_zero, zero_mul, add_zero, map_mul, map_ofNat]
    linear_combination eA
  have eB' : SatisfiesPDE (1-Polynomial.X) (A*s) := by
    unfold SatisfiesPDE
    simp only [map_sub, map_one, map_mul, map_ofNat]
    linear_combination eB
  constructor
  · apply matchJets eA' aJet (fun _ => 0)
    · simp [jet_zero, hA0, aJet, a]
    · rw [← jet_D 0, jet_zero, hA]
      simp [hw0]
    · rw [← jet_D 1, ← jet_D 0, jet_zero]
      simp [hA, D_mul, hw, hs0, hw0, aJet, a]
    · rw [← jet_D 2, ← jet_D 1, ← jet_D 0, jet_zero]
      simp [hA, D_mul, hw, D_sq, hm, hs, hs0, hw0]
    · exact aJet_rec
    · intro n
      simp [nextJet, deltaCoeff]
  · apply matchJets eB' (fun _ => 0) bJet
    · simp [jet_zero, hs0]
    · rw [← jet_D 0, jet_zero]
      simp [D_mul, hs, hA, hA0, hv0, hs0, bJet, b]
    · rw [← jet_D 1, ← jet_D 0, jet_zero]
      simp [D_mul, hs, hv, hw, hA, hA0, hv0, hs0, hw0]
    · rw [← jet_D 2, ← jet_D 1, ← jet_D 0, jet_zero]
      simp [D_mul, D_sq, D_cube, D_one, D_two, hm, hs, hv, hA, hw, hA0, hv0, hs0, hw0,
        bJet, b]
    · intro n
      simp [nextJet, deltaCoeff]
    · exact bJet_rec

private noncomputable def specialize (k : ℂ) : P →+* PowerSeries ℂ :=
  PowerSeries.map (Polynomial.evalRingHom (k^2))

private theorem specialize_D (k : ℂ) (f : P) :
    specialize k (D f) = PowerSeries.derivative ℂ (specialize k f) := by
  apply PowerSeries.ext
  intro n
  simp only [specialize, PowerSeries.coeff_map, coeff_D, PowerSeries.coeff_derivative,
    map_mul, map_natCast, map_add, map_one]

private theorem specialize_m (k : ℂ) : specialize k m = PowerSeries.C (k^2) := by
  simp [specialize]

private theorem coeff_specialize (k : ℂ) (f : P) (n : ℕ) :
    coeff n (specialize k f) = Polynomial.evalRingHom (k^2) (jet n f) / (n.factorial : ℂ) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).2
  simp only [jet, specialize, PowerSeries.coeff_map, map_mul, map_natCast]
  ring

private theorem specialize_A (k : ℂ) (A : P)
    (hA : ∀ n, jet (2*n) A = aJet n ∧ jet (2*n+1) A = 0) :
    specialize k A = denominator k := by
  apply PowerSeries.ext
  intro n
  rw [coeff_specialize, denominator, PowerSeries.coeff_mk]
  obtain ⟨he, ho⟩ := hA (n/2)
  by_cases hp : n%2 = 0
  · rw [show 2*(n/2)=n by omega] at he
    rw [if_pos hp, he]
    simp only [aJet, map_mul, map_neg, map_pow, map_one, liftInt, Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom, Polynomial.eval_map]
  · rw [show 2*(n/2)+1=n by omega] at ho
    rw [if_neg hp, ho]
    simp

private theorem specialize_B (k : ℂ) (B : P)
    (hB : ∀ n, jet (2*n) B = 0 ∧ jet (2*n+1) B = bJet n) :
    specialize k B = numerator k := by
  apply PowerSeries.ext
  intro n
  rw [coeff_specialize, numerator, PowerSeries.coeff_mk]
  obtain ⟨he, ho⟩ := hB (n/2)
  by_cases hp : n%2 = 1
  · rw [show 2*(n/2)+1=n by omega] at ho
    rw [if_pos hp, ho]
    simp only [bJet, map_mul, map_neg, map_pow, map_one, liftInt, Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom, Polynomial.eval_map]
  · rw [show 2*(n/2)=n by omega] at he
    rw [if_neg hp, he]
    simp

theorem expansion (k : ℂ) : IsWeierstrassExpansion k (denominator k) (numerator k) := by
  obtain ⟨s, v, w, A, hs0, hv0, hw0, hA0, hs, hv, hw, hA⟩ := jacobi_exists
  obtain ⟨jA, jB⟩ := identifyJets hs0 hv0 hw0 hA0 hs hv hw hA
  have hA' := specialize_A k A jA
  have hB' := specialize_B k (A*s) jB
  have hbil : A*D (D A) - (D A)^2 = -m*(A*s)^2 := by
    conv_lhs => rw [hA, D_mul, hw, hA]
    ring
  have hODE := congrArg (specialize k) (show D (D s) = -(1+m)*s+2*m*s^3 by rw [hs, hv])
  have hbil' := congrArg (specialize k) hbil
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
    specialize_D] at hODE hbil'
  rw [specialize_m] at hODE hbil'
  rw [← map_mul (specialize k) A s] at hbil'
  rw [← hA', ← hB']
  refine ⟨specialize k s, ?_, ?_, hODE, ?_, ?_, map_mul _ _ _, hbil'⟩
  · rw [coeff_specialize, jet_zero, hs0]
    simp
  · rw [coeff_specialize, ← jet_D 0, jet_zero, hs, hv0]
    simp
  · rw [coeff_specialize, jet_zero, hA0]
    simp
  · rw [coeff_specialize, ← jet_D 0, jet_zero, hA]
    simp [hw0]

end OMA.MO445309

theorem OMA.solution : type_of% @OMA.S_mo_445309.main := by
  exact OMA.MO445309.expansion
