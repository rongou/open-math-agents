import OMAStatements.S_mo_264451
import Mathlib
-- Credit: @pankajarm

namespace OMA.X264451

open OMA.S_mo_264451

theorem r_add_zero {K : Type} (R : CommRingHalf K) (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem r_neg_add {K : Type} (R : CommRingHalf K) (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

theorem r_mul_one {K : Type} (R : CommRingHalf K) (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem r_right_distrib {K : Type} (R : CommRingHalf K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem r_cancel {K : Type} (R : CommRingHalf K) (x : K) (h : R.add x x = x) : x = R.zero := by
  have h2 : R.add (R.add x x) (R.neg x) = R.add x (R.neg x) := by rw [h]
  rw [R.add_assoc, R.add_neg, r_add_zero] at h2
  exact h2

theorem r_mul_zero {K : Type} (R : CommRingHalf K) (a : K) : R.mul a R.zero = R.zero :=
  r_cancel R _ (by rw [← R.left_distrib, R.zero_add])

theorem r_zero_mul {K : Type} (R : CommRingHalf K) (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

abbrev toAGK {K : Type} (R : CommRingHalf K) : AddCommGroup K where
  add := R.add
  zero := R.zero
  neg := R.neg
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := r_add_zero R
  add_comm := R.add_comm
  neg_add_cancel := r_neg_add R
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

abbrev toCR {K : Type} (R : CommRingHalf K) : CommRing K :=
  letI := toAGK R
  { toAGK R with
    mul := R.mul
    one := R.one
    mul_assoc := R.mul_assoc
    one_mul := R.one_mul
    mul_one := r_mul_one R
    mul_comm := R.mul_comm
    left_distrib := R.left_distrib
    right_distrib := r_right_distrib R
    zero_mul := r_zero_mul R
    mul_zero := r_mul_zero R }

theorem v_add_zero {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (a : V) :
    E.add a E.zero = a := by
  rw [E.add_comm, E.zero_add]

theorem v_neg_add {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (a : V) :
    E.add (E.neg a) a = E.zero := by
  rw [E.add_comm, E.add_neg]

theorem v_cancel {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (x : V)
    (h : E.add x x = x) : x = E.zero := by
  have h2 : E.add (E.add x x) (E.neg x) = E.add x (E.neg x) := by rw [h]
  rw [E.add_assoc, E.add_neg, v_add_zero] at h2
  exact h2

theorem v_smul_zero {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (a : K) :
    E.smul a E.zero = E.zero :=
  v_cancel E _ (by rw [← E.smul_add, E.zero_add])

theorem v_zero_smul {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (v : V) :
    E.smul R.zero v = E.zero :=
  v_cancel E _ (by rw [← E.add_smul, R.zero_add])

abbrev toAG {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) : AddCommGroup V where
  add := E.add
  zero := E.zero
  neg := E.neg
  add_assoc := E.add_assoc
  zero_add := E.zero_add
  add_zero := v_add_zero E
  add_comm := E.add_comm
  neg_add_cancel := v_neg_add E
  nsmul := @nsmulRec _ ⟨E.zero⟩ ⟨E.add⟩
  zsmul := @zsmulRec _ ⟨E.zero⟩ ⟨E.add⟩ ⟨E.neg⟩ (@nsmulRec _ ⟨E.zero⟩ ⟨E.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

abbrev toMod {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) :
    letI := toCR R; letI := toAG E; Module K V :=
  letI := toCR R; letI := toAG E
  { smul := E.smul
    one_smul := E.smul_one
    mul_smul := E.smul_mul
    smul_zero := v_smul_zero E
    smul_add := E.smul_add
    add_smul := E.add_smul
    zero_smul := v_zero_smul E }

theorem p3 : ∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X nablaXX : V),
      E.g X X = R.one →
      reflect E X nablaXX = nablaXX →
      IsPerp E X nablaXX →
      nablaXX = E.zero := by
  intro K V R E X n hXX hF hP
  let _ := toCR R; let _ := toAG E; let _ := toMod E
  have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
  have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
  have en : ∀ a : K, R.neg a = -a := fun _ => rfl
  have e0 : R.zero = (0 : K) := rfl
  have e1 : R.one = (1 : K) := rfl
  have hh : (1 + 1) * R.half = (1 : K) := R.two_mul_half
  have va : ∀ a b : V, E.add a b = a + b := fun _ _ => rfl
  have vn : ∀ a : V, E.neg a = -a := fun _ => rfl
  have vs : ∀ (a : K) (b : V), E.smul a b = a • b := fun _ _ => rfl
  have v0 : E.zero = (0 : V) := rfl
  have vsub' : ∀ a b : V, vsub E a b = a - b := fun _ _ => rfl
  have gadd : ∀ u v w, E.g (u + v) w = E.g u w + E.g v w := E.g_add_left
  have gsm : ∀ (a : K) u v, E.g (a • u) v = a * E.g u v := E.g_smul_left
  have gsy : ∀ u v, E.g u v = E.g v u := E.g_symm
  have gneg : ∀ u v, E.g (-u) v = - E.g u v := by
    intro u v
    have h := gadd u (-u) v
    rw [add_neg_cancel, ← zero_smul K (0 : V), gsm, zero_mul] at h
    linear_combination -h
  have gsub : ∀ u v w, E.g (u - v) w = E.g u w - E.g v w := by
    intro u v w; rw [sub_eq_add_neg, gadd, gneg]; ring
  have gsubr : ∀ u v w, E.g w (u - v) = E.g w u - E.g w v := by
    intro u v w; rw [gsy, gsub, gsy u, gsy v]
  have gsmr : ∀ (a : K) u v, E.g v (a • u) = a * E.g v u := by
    intro a u v; rw [gsy, gsm, gsy]
  have half_k : ∀ c : K, (1 + 1) * c = 0 → c = 0 := by
    intro c hc
    calc c = R.half * ((1 + 1) * c) := by rw [← mul_assoc, mul_comm R.half, hh, one_mul]
      _ = 0 := by rw [hc, mul_zero]
  unfold reflect IsPerp at *
  simp only [ea, em, e0, e1, va, vn, vs, v0, vsub'] at *
  rw [hP, mul_zero, zero_smul, zero_sub] at hF
  have h2 : n + n = 0 := by
    calc n + n = n + -n := by rw [hF]
      _ = 0 := add_neg_cancel n
  calc n = ((1 + 1) * R.half) • n := by rw [hh, one_smul]
    _ = R.half • (n + n) := by rw [mul_comm, mul_smul, add_smul, one_smul]
    _ = 0 := by rw [h2, smul_zero]

theorem p1 : ∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X : V),
      E.g X X = R.one →
      reflect E X X = X ∧
      (∀ Y, IsPerp E X Y → reflect E X Y = E.neg Y) ∧
      (∀ u v, reflect E X (E.add u v) = E.add (reflect E X u) (reflect E X v)) ∧
      (∀ a v, reflect E X (E.smul a v) = E.smul a (reflect E X v)) ∧
      (∀ v, reflect E X (reflect E X v) = v) ∧
      (∀ u v, E.g (reflect E X u) (reflect E X v) = E.g u v) ∧
      (∀ v, reflect E X v = v ↔ v = E.smul (E.g v X) X) ∧
      (∀ v, reflect E X v = E.neg v ↔ IsPerp E X v) := by
  intro K V R E X hXX
  let _ := toCR R; let _ := toAG E; let _ := toMod E
  have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
  have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
  have en : ∀ a : K, R.neg a = -a := fun _ => rfl
  have e0 : R.zero = (0 : K) := rfl
  have e1 : R.one = (1 : K) := rfl
  have hh : (1 + 1) * R.half = (1 : K) := R.two_mul_half
  have va : ∀ a b : V, E.add a b = a + b := fun _ _ => rfl
  have vn : ∀ a : V, E.neg a = -a := fun _ => rfl
  have vs : ∀ (a : K) (b : V), E.smul a b = a • b := fun _ _ => rfl
  have v0 : E.zero = (0 : V) := rfl
  have vsub' : ∀ a b : V, vsub E a b = a - b := fun _ _ => rfl
  have gadd : ∀ u v w, E.g (u + v) w = E.g u w + E.g v w := E.g_add_left
  have gsm : ∀ (a : K) u v, E.g (a • u) v = a * E.g u v := E.g_smul_left
  have gsy : ∀ u v, E.g u v = E.g v u := E.g_symm
  have gneg : ∀ u v, E.g (-u) v = - E.g u v := by
    intro u v
    have h := gadd u (-u) v
    rw [add_neg_cancel, ← zero_smul K (0 : V), gsm, zero_mul] at h
    linear_combination -h
  have gsub : ∀ u v w, E.g (u - v) w = E.g u w - E.g v w := by
    intro u v w; rw [sub_eq_add_neg, gadd, gneg]; ring
  have gsubr : ∀ u v w, E.g w (u - v) = E.g w u - E.g w v := by
    intro u v w; rw [gsy, gsub, gsy u, gsy v]
  have gsmr : ∀ (a : K) u v, E.g v (a • u) = a * E.g v u := by
    intro a u v; rw [gsy, gsm, gsy]
  have half_k : ∀ c : K, (1 + 1) * c = 0 → c = 0 := by
    intro c hc
    calc c = R.half * ((1 + 1) * c) := by rw [← mul_assoc, mul_comm R.half, hh, one_mul]
      _ = 0 := by rw [hc, mul_zero]
  unfold reflect IsPerp
  simp only [ea, em, en, e0, e1, va, vn, vs, v0, vsub'] at *
  have gF : ∀ v, E.g (((1 + 1) * E.g v X) • X - v) X = E.g v X := by
    intro v; rw [gsub, gsm, hXX]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hXX, mul_one, add_smul, one_smul, add_sub_cancel_right]
  · intro Y hY; rw [hY, mul_zero, zero_smul, zero_sub]
  · intro u v; rw [gadd, mul_add, add_smul]; abel
  · intro a v; rw [gsm, smul_sub, smul_smul]; congr 2; ring
  · intro v; rw [gF, sub_sub_cancel]
  · intro u v
    rw [gsub, gsubr, gsubr, gsm, gsm, gsmr, gsmr, hXX, gsy X v]
    ring
  · intro v
    constructor
    · intro h
      have h2 : ((1 + 1) * E.g v X) • X = (1 + 1 : K) • v := by
        rw [add_smul, one_smul]; rw [sub_eq_iff_eq_add] at h; exact h
      calc v = ((1 + 1) * R.half) • v := by rw [hh, one_smul]
        _ = R.half • ((1 + 1 : K) • v) := by rw [mul_comm, mul_smul]
        _ = R.half • (((1 + 1) * E.g v X) • X) := by rw [h2]
        _ = (E.g v X) • X := by rw [smul_smul, ← mul_assoc, mul_comm R.half, hh, one_mul]
    · intro hv
      calc ((1 + 1) * E.g v X) • X - v = ((1 + 1) * E.g v X) • X - (E.g v X) • X := by
            rw [← hv]
        _ = ((1 + 1) * E.g v X - E.g v X) • X := (sub_smul _ _ _).symm
        _ = (E.g v X) • X := by congr 1; ring
        _ = v := hv.symm
  · intro v
    constructor
    · intro h
      have h2 : ((1 + 1) * E.g v X) • X = 0 := by
        rw [sub_eq_iff_eq_add, neg_add_cancel] at h; exact h
      have h3 := congrArg (fun w => E.g w X) h2
      simp only [gsm, hXX, mul_one] at h3
      rw [← zero_smul K (0 : V), gsm, zero_mul] at h3
      exact half_k _ h3
    · intro h; rw [h, mul_zero, zero_smul, zero_sub]

theorem r_neg_neg {K : Type} (R : CommRingHalf K) (a : K) : R.neg (R.neg a) = a := by
  let _ := toCR R
  exact neg_neg (G := K) a

theorem r_neg_self {K : Type} (R : CommRingHalf K) (x : K) (h : R.neg x = x) : x = R.zero := by
  let _ := toCR R
  have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
  have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
  have en : ∀ a : K, R.neg a = -a := fun _ => rfl
  have e0 : R.zero = (0 : K) := rfl
  have e1 : R.one = (1 : K) := rfl
  have hh := R.two_mul_half
  simp only [ea, em, en, e0, e1] at *
  calc x = R.half * ((1 + 1) * x) := by rw [← mul_assoc, mul_comm R.half, hh, one_mul]
    _ = 0 := by rw [show (1 + 1) * x = 0 by linear_combination -h, mul_zero]

theorem ksum_zero {K : Type} (R : CommRingHalf K) :
    ∀ (n : Nat) (f : Fin n → K), (∀ i, f i = R.zero) → ksum R f = R.zero := by
  intro n
  induction n with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hf
    show R.add (ksum R (fun i => f i.castSucc)) (f (Fin.last _)) = R.zero
    rw [ih _ (fun i => hf _), hf, R.zero_add]

theorem p2 : ∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X : V),
      E.g X X = R.one →
      (∀ (Rm : AlgCurvature E), CurvInv (reflect E X) Rm →
        (∀ Y₁ Y₂ Y₃, IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ →
          Rm.eval Y₁ Y₂ Y₃ X = R.zero ∧
          Rm.eval Y₁ Y₂ X Y₃ = R.zero ∧
          Rm.eval Y₁ X Y₂ Y₃ = R.zero ∧
          Rm.eval X Y₁ Y₂ Y₃ = R.zero) ∧
        (∀ (n : Nat) (e : Fin (n + 1) → V),
          e ⟨0, by omega⟩ = X →
          (∀ i : Fin n, IsPerp E X (e i.succ)) →
          ∀ Y, IsPerp E X Y → ricci e Rm X Y = R.zero)) ∧
      (∀ (DR : CovCurvDeriv E), DerivInv (reflect E X) DR →
        ∀ Y₀ Y₁ Y₂ Y₃ Y₄,
          IsPerp E X Y₀ → IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ → IsPerp E X Y₄ →
          DR.eval Y₀ Y₁ Y₂ Y₃ Y₄ = R.zero ∧
          DR.eval X Y₁ Y₂ Y₃ X = R.zero ∧
          DR.eval Y₀ Y₁ X X Y₂ = R.zero) := by
  intro K V R E X hXX
  obtain ⟨hFX, hFY, -⟩ := p1 K V R E X hXX
  refine ⟨?_, ?_⟩
  · intro Rm hinv
    have h2a : ∀ Y₁ Y₂ Y₃, IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ →
          Rm.eval Y₁ Y₂ Y₃ X = R.zero ∧
          Rm.eval Y₁ Y₂ X Y₃ = R.zero ∧
          Rm.eval Y₁ X Y₂ Y₃ = R.zero ∧
          Rm.eval X Y₁ Y₂ Y₃ = R.zero := by
      intro Y₁ Y₂ Y₃ h1 h2 h3
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hinv Y₁ Y₂ Y₃ X
        rw [hFY Y₁ h1, hFY Y₂ h2, hFY Y₃ h3, hFX, Rm.neg_1, Rm.neg_2, Rm.neg_3, r_neg_neg] at h
        exact r_neg_self R _ h
      · have h := hinv Y₁ Y₂ X Y₃
        rw [hFY Y₁ h1, hFY Y₂ h2, hFY Y₃ h3, hFX, Rm.neg_1, Rm.neg_2, Rm.neg_4, r_neg_neg] at h
        exact r_neg_self R _ h
      · have h := hinv Y₁ X Y₂ Y₃
        rw [hFY Y₁ h1, hFY Y₂ h2, hFY Y₃ h3, hFX, Rm.neg_1, Rm.neg_3, Rm.neg_4, r_neg_neg] at h
        exact r_neg_self R _ h
      · have h := hinv X Y₁ Y₂ Y₃
        rw [hFY Y₁ h1, hFY Y₂ h2, hFY Y₃ h3, hFX, Rm.neg_2, Rm.neg_3, Rm.neg_4, r_neg_neg] at h
        exact r_neg_self R _ h
    refine ⟨h2a, ?_⟩
    intro n e he0 hperp Y hY
    apply ksum_zero
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show Rm.eval (e ⟨0, by omega⟩) X Y (e ⟨0, by omega⟩) = R.zero
      rw [he0]
      exact r_neg_self R _ (Rm.skew_12 X X Y X).symm
    · exact (h2a _ _ _ (hperp j) hY (hperp j)).2.2.1
  · intro DR hinv Y₀ Y₁ Y₂ Y₃ Y₄ h0 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_⟩
    · have h := hinv Y₀ Y₁ Y₂ Y₃ Y₄
      rw [hFY Y₀ h0, hFY Y₁ h1, hFY Y₂ h2, hFY Y₃ h3, hFY Y₄ h4, DR.neg_1, DR.neg_2, DR.neg_3,
        DR.neg_4, DR.neg_5, r_neg_neg, r_neg_neg] at h
      exact r_neg_self R _ h
    · have h := hinv X Y₁ Y₂ Y₃ X
      rw [hFY Y₁ h1, hFY Y₂ h2, hFY Y₃ h3, hFX, DR.neg_2, DR.neg_3, DR.neg_4, r_neg_neg] at h
      exact r_neg_self R _ h
    · have h := hinv Y₀ Y₁ X X Y₂
      rw [hFY Y₀ h0, hFY Y₁ h1, hFY Y₂ h2, hFX, DR.neg_1, DR.neg_2, DR.neg_5, r_neg_neg] at h
      exact r_neg_self R _ h

def g3 {K : Type} (R : CommRingHalf K) (u v : Vec3 K) : K :=
  R.add (R.add (R.mul u.x v.x) (R.mul u.y v.y)) (R.mul u.z v.z)

def gyz {K : Type} (R : CommRingHalf K) (u v : Vec3 K) : K :=
  R.add (R.mul u.y v.y) (R.mul u.z v.z)

def curv0 {K : Type} (R : CommRingHalf K) : AlgCurvature (vec3Space R) where
  eval := fun _ _ _ _ => R.zero
  neg_1 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_2 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_3 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_4 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  skew_12 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  skew_34 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  pair_symm := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    try ring
  bianchi := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring

theorem curv0_inv {K : Type} (R : CommRingHalf K) :
    CurvInv (reflect (vec3Space R) (vec3E0 R)) (curv0 R) := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [curv0, reflect, vsub, vec3E0, vec3Space, g3, gyz, ea, em, en, e0, e1]
    try ring

def curv1 {K : Type} (R : CommRingHalf K) : AlgCurvature (vec3Space R) where
  eval := fun u v w z => R.add (R.mul (g3 R u z) (g3 R v w)) (R.neg (R.mul (g3 R u w) (g3 R v z)))
  neg_1 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_2 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_3 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_4 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  skew_12 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  skew_34 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  pair_symm := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  bianchi := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring

theorem curv1_inv {K : Type} (R : CommRingHalf K) :
    CurvInv (reflect (vec3Space R) (vec3E0 R)) (curv1 R) := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [curv1, reflect, vsub, vec3E0, vec3Space, g3, gyz, ea, em, en, e0, e1]
    try ring

def curvP {K : Type} (R : CommRingHalf K) : AlgCurvature (vec3Space R) where
  eval := fun u v w z => R.add (R.mul (gyz R u z) (gyz R v w)) (R.neg (R.mul (gyz R u w) (gyz R v z)))
  neg_1 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_2 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_3 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  neg_4 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  skew_12 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  skew_34 := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  pair_symm := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring
  bianchi := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [vec3Space, g3, gyz, ea, em, en, e0, e1]
    ring

theorem curvP_inv {K : Type} (R : CommRingHalf K) :
    CurvInv (reflect (vec3Space R) (vec3E0 R)) (curvP R) := by
    intro u v w z
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨z1, z2, z3⟩ := z
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [curvP, reflect, vsub, vec3E0, vec3Space, g3, gyz, ea, em, en, e0, e1]
    try ring

theorem p4 : ∀ (K : Type) (R : CommRingHalf K),
      R.one ≠ R.zero →
      ∃ (Rm0 Rm1 RmProd : AlgCurvature (vec3Space R)),
        CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm0 ∧
        CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm1 ∧
        CurvInv (reflect (vec3Space R) (vec3E0 R)) RmProd ∧
        Rm0.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
        Rm0.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.zero ∧
        Rm1.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.one ∧
        Rm1.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
        RmProd.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
        RmProd.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
        Rm0 ≠ Rm1 ∧ Rm0 ≠ RmProd ∧ Rm1 ≠ RmProd := by
  intro K R hne
  have a1 : (curv0 R).eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero := rfl
  have a2 : (curv0 R).eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.zero := rfl
  have a3 : (curv1 R).eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.one := by
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [curv0, curv1, curvP, vec3E0, vec3E1, vec3E2, g3, gyz, ea, em, en, e0, e1]
    ring
  have a4 : (curv1 R).eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one := by
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [curv0, curv1, curvP, vec3E0, vec3E1, vec3E2, g3, gyz, ea, em, en, e0, e1]
    ring
  have a5 : (curvP R).eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero := by
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [curv0, curv1, curvP, vec3E0, vec3E1, vec3E2, g3, gyz, ea, em, en, e0, e1]
    ring
  have a6 : (curvP R).eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one := by
    let _ := toCR R
    have ea : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : K, R.neg a = -a := fun _ => rfl
    have e0 : R.zero = (0 : K) := rfl
    have e1 : R.one = (1 : K) := rfl
    simp only [curv0, curv1, curvP, vec3E0, vec3E1, vec3E2, g3, gyz, ea, em, en, e0, e1]
    ring
  refine ⟨curv0 R, curv1 R, curvP R, curv0_inv R, curv1_inv R, curvP_inv R, a1, a2, a3, a4, a5, a6,
    ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun r : AlgCurvature (vec3Space R) =>
      r.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R)) h
    simp only [a1, a3] at this
    exact hne this.symm
  · intro h
    have := congrArg (fun r : AlgCurvature (vec3Space R) =>
      r.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R)) h
    simp only [a2, a6] at this
    exact hne this.symm
  · intro h
    have := congrArg (fun r : AlgCurvature (vec3Space R) =>
      r.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R)) h
    simp only [a3, a5] at this
    exact hne this

end OMA.X264451

theorem OMA.solution : type_of% @OMA.S_mo_264451.main :=
  ⟨OMA.X264451.p1, OMA.X264451.p2, OMA.X264451.p3, OMA.X264451.p4⟩
