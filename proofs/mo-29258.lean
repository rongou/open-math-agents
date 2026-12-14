import OMAStatements.S_mo_29258
import Mathlib

namespace OMA.Sol29258
open OMA.S_mo_29258

theorem ext' {x y : Eisenstein} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp_all


theorem L1 (x y z : Eisenstein) : addE (addE x y) z = addE x (addE y z) := by cases x; cases y; cases z; simp only [addE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L2 (x : Eisenstein) : addE zeroE x = x := by cases x; simp only [addE, zeroE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L3 (x : Eisenstein) : addE x zeroE = x := by cases x; simp only [addE, zeroE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L4 (x : Eisenstein) : (⟨((0 : ℕ) : ℤ) * x.a, ((0 : ℕ) : ℤ) * x.b⟩ : Eisenstein) = zeroE := by cases x; simp only [zeroE, Eisenstein.mk.injEq]; constructor <;> push_cast <;> ring
theorem L5 (n : ℕ) (x : Eisenstein) : (⟨((n + 1 : ℕ) : ℤ) * x.a, ((n + 1 : ℕ) : ℤ) * x.b⟩ : Eisenstein) =
    addE ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩ x := by cases x; simp only [addE, Eisenstein.mk.injEq]; constructor <;> push_cast <;> ring
theorem L6 (x y : Eisenstein) : addE x y = addE y x := by cases x; cases y; simp only [addE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L7 (x y z : Eisenstein) : mulE (mulE x y) z = mulE x (mulE y z) := by cases x; cases y; cases z; simp only [mulE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L8 (x : Eisenstein) : mulE oneE x = x := by cases x; simp only [mulE, oneE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L9 (x : Eisenstein) : mulE x oneE = x := by cases x; simp only [mulE, oneE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L10 (x : Eisenstein) : mulE zeroE x = zeroE := by cases x; simp only [mulE, zeroE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L11 (x : Eisenstein) : mulE x zeroE = zeroE := by cases x; simp only [mulE, zeroE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L12 (x y z : Eisenstein) : mulE x (addE y z) = addE (mulE x y) (mulE x z) := by cases x; cases y; cases z; simp only [mulE, addE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L13 (x y z : Eisenstein) : mulE (addE x y) z = addE (mulE x z) (mulE y z) := by cases x; cases y; cases z; simp only [mulE, addE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L14 (x : Eisenstein) : addE (negE x) x = zeroE := by cases x; simp only [addE, negE, zeroE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L15 (x y : Eisenstein) : subE x y = addE x (negE y) := by cases x; cases y; simp only [subE, addE, negE, Eisenstein.mk.injEq]; constructor <;> ring
theorem L16 (x : Eisenstein) : (⟨((0 : ℤ)) * x.a, ((0 : ℤ)) * x.b⟩ : Eisenstein) = zeroE := by cases x; simp only [zeroE, Eisenstein.mk.injEq]; constructor <;> push_cast <;> ring
theorem L17 (n : ℕ) (x : Eisenstein) : (⟨((n.succ : ℤ)) * x.a, ((n.succ : ℤ)) * x.b⟩ : Eisenstein) =
    addE ⟨((n : ℤ)) * x.a, ((n : ℤ)) * x.b⟩ x := by cases x; simp only [addE, Eisenstein.mk.injEq]; constructor <;> push_cast <;> ring
theorem L18 (n : ℕ) (x : Eisenstein) : (⟨((Int.negSucc n)) * x.a, ((Int.negSucc n)) * x.b⟩ : Eisenstein) =
    negE ⟨((n.succ : ℤ)) * x.a, ((n.succ : ℤ)) * x.b⟩ := by
  cases x; simp only [negE, Eisenstein.mk.injEq, Int.negSucc_eq]; constructor <;> push_cast <;> ring
theorem L19 (x y : Eisenstein) : mulE x y = mulE y x := by cases x; cases y; simp only [mulE, Eisenstein.mk.injEq]; constructor <;> ring

instance eisCR : CommRing Eisenstein where
  add := addE
  zero := zeroE
  neg := negE
  mul := mulE
  one := oneE
  sub := subE
  nsmul n x := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩
  zsmul n x := ⟨n * x.a, n * x.b⟩
  add_assoc := L1
  zero_add := L2
  add_zero := L3
  nsmul_zero := L4
  nsmul_succ := L5
  add_comm := L6
  mul_assoc := L7
  one_mul := L8
  mul_one := L9
  zero_mul := L10
  mul_zero := L11
  left_distrib := L12
  right_distrib := L13
  neg_add_cancel := L14
  sub_eq_add_neg := L15
  zsmul_zero' := L16
  zsmul_succ' := L17
  zsmul_neg' := L18
  mul_comm := L19

theorem mul_def (x y : Eisenstein) : mulE x y = x * y := rfl
theorem add_def (x y : Eisenstein) : addE x y = x + y := rfl
theorem sub_def (x y : Eisenstein) : subE x y = x - y := rfl
theorem one_def : oneE = 1 := rfl
theorem zero_def : zeroE = 0 := rfl

theorem neg_def (x : Eisenstein) : negE x = -x := rfl

theorem dvd3 (x : Eisenstein) : DividesE threeE x ↔ 3 ∣ x.a ∧ 3 ∣ x.b := by
  constructor
  · rintro ⟨⟨c, d⟩, rfl⟩; simp only [mulE, threeE]; omega
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨u, v⟩, ext' (by simp only [mulE, threeE]; omega) (by simp only [mulE, threeE]; omega)⟩

theorem dvdPi (x : Eisenstein) : DividesE piE x ↔ 3 ∣ x.a + x.b := by
  constructor
  · rintro ⟨⟨c, d⟩, rfl⟩; simp only [mulE, piE]; omega
  · rintro ⟨u, hu⟩
    exact ⟨⟨x.a - u, u⟩, ext' (by simp only [mulE, piE]; omega) (by simp only [mulE, piE]; omega)⟩

theorem dvdPi2 (x : Eisenstein) : DividesE (mulE piE piE) x ↔ 3 ∣ x.a ∧ 3 ∣ x.b := by
  constructor
  · rintro ⟨⟨c, d⟩, rfl⟩; simp only [mulE, piE]; omega
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨u - v, u⟩, ext' (by simp only [mulE, piE]; omega) (by simp only [mulE, piE]; omega)⟩

theorem dvdPi3 (x : Eisenstein) : DividesE piCubeE x ↔ 3 ∣ x.a ∧ 3 ∣ x.b ∧ 9 ∣ x.a + x.b := by
  constructor
  · rintro ⟨⟨c, d⟩, rfl⟩; simp only [mulE, piE, piCubeE]; omega
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨⟨(x.a - 2 * x.b) / 9, (2 * x.a - x.b) / 9⟩, ext' ?_ ?_⟩ <;>
      simp only [mulE, piE, piCubeE] <;> omega

theorem prim_iff (y : Eisenstein) : IsPrimary y ↔ 3 ∣ y.a - 2 ∧ 3 ∣ y.b := by
  unfold IsPrimary CongMod; rw [dvd3]; simp [subE, twoE]

theorem cop_pi (q : Eisenstein) (h : CoprimeE q threeE) : ¬ 3 ∣ q.a + q.b := by
  intro hd
  obtain ⟨s, t, h⟩ := h
  obtain ⟨k, hk⟩ := (dvdPi q).mpr hd
  have h3 : mulE piE ⟨2, 1⟩ = threeE := by decide
  have : DividesE piE oneE := ⟨addE (mulE s k) (mulE t ⟨2, 1⟩), by
    rw [← h, ← hk, ← h3]
    simp only [mul_def, add_def]; ring⟩
  rw [dvdPi] at this
  simp [oneE] at this

end OMA.Sol29258

/-- `ℤ[ω]` is made a commutative ring; divisibility by `3`, `π`, `π²`, `π³` is read off integer
coordinates (`omega`); units are the six norm-one elements (bounded search); primary
associates are found by residue cases mod 3; CRT via a Bezout relation `sq + 3t = 1`; the
density identities follow from the refinement laws applied to explicit residues. -/
theorem OMA.solution : type_of% @OMA.S_mo_29258.main := by
  open OMA.S_mo_29258 OMA.Sol29258 in
  have unit_iff : ∀ u : Eisenstein, IsUnitE u ↔ normE u = 1 := by
    intro u
    constructor
    · rintro ⟨v, hv⟩
      have hn : normE u * normE v = 1 := by
        have := congrArg normE hv
        rw [show normE (mulE u v) = normE u * normE v by
          obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v; simp only [normE, mulE]; ring] at this
        simpa [normE, oneE] using this
      have h1 : 0 ≤ normE u := by
        obtain ⟨a, b⟩ := u; simp only [normE]; nlinarith [sq_nonneg (a - b)]
      have h2 : 0 ≤ normE v := by
        obtain ⟨a, b⟩ := v; simp only [normE]; nlinarith [sq_nonneg (a - b)]
      exact Int.eq_one_of_mul_eq_one_right h1 hn
    · intro h
      refine ⟨conjE u, ext' ?_ ?_⟩
      · obtain ⟨a, b⟩ := u; simp only [normE] at h; simp only [mulE, conjE, oneE]; linarith
      · obtain ⟨a, b⟩ := u; simp only [mulE, conjE, oneE]; ring
  have crt : ∀ q beta gamma : Eisenstein, CoprimeE q threeE →
      ∃ alpha : Eisenstein,
        CongMod q alpha beta ∧ CongMod threeE alpha gamma ∧
        ∀ alpha' : Eisenstein,
          CongMod q alpha' beta → CongMod threeE alpha' gamma →
          CongMod (mulE q threeE) alpha' alpha := by
    rintro q β γ ⟨s, t, h⟩
    simp only [mul_def, add_def, one_def] at h
    have hA : CongMod q (β * (t * threeE) + γ * (s * q)) β :=
      ⟨s * (γ - β), by simp only [mul_def, sub_def]; linear_combination (-β) * h⟩
    have hB : CongMod threeE (β * (t * threeE) + γ * (s * q)) γ :=
      ⟨t * (β - γ), by simp only [mul_def, sub_def]; linear_combination (-γ) * h⟩
    refine ⟨β * (t * threeE) + γ * (s * q), hA, hB, ?_⟩
    rintro α' ⟨k1, e1⟩ ⟨k2, e2⟩
    obtain ⟨k1', e3⟩ := hA
    obtain ⟨k2', e4⟩ := hB
    simp only [mul_def, sub_def] at e1 e2 e3 e4 ⊢
    refine ⟨s * (k2 - k2') + t * (k1 - k1'), ?_⟩
    simp only [mul_def, sub_def]
    linear_combination (q * s) * (e2 - e4) + (threeE * t) * (e1 - e3) +
      (α' - (β * (t * threeE) + γ * (s * q))) * h
  refine ⟨by decide, ?_, ⟨by decide, by decide, fun x => by rw [dvd3, dvdPi2]⟩, unit_iff, ?_,
    fun u v h => by cases u <;> cases v <;> first | rfl | exact absurd h (by decide), ?_, ?_, ?_, ?_, crt, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
    refine ⟨ext' (by simp [addE, negE, zeroE]) (by simp [addE, negE, zeroE]),
      L19 _ _, by simp only [normE, mulE]; ring, by simp only [normE]; nlinarith [sq_nonneg (a - b)],
      ?_, ext' (by simp [conjE]) (by simp [conjE]),
      ext' (by simp only [conjE, mulE]; ring) (by simp only [conjE, mulE]; ring),
      by simp only [normE, conjE]; ring⟩
    constructor
    · intro h; simp only [normE] at h
      have ha : a = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by subst ha; nlinarith [sq_nonneg b]
      subst ha; subst hb; rfl
    · intro h; rw [h]; rfl
  · intro x
    rw [unit_iff]
    constructor
    · intro h
      obtain ⟨a, b⟩ := x
      simp only [normE] at h
      have hb1 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
      have hb2 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a - b)]
      have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
      have ha2 : -1 ≤ a := by nlinarith [sq_nonneg (2 * b - a)]
      interval_cases a <;> interval_cases b <;> simp at h
      · exact ⟨.uW2, rfl⟩
      · exact ⟨.uNeg1, rfl⟩
      · exact ⟨.uNegW, rfl⟩
      · exact ⟨.uW, rfl⟩
      · exact ⟨.u1, rfl⟩
      · exact ⟨.uNegW2, rfl⟩
    · rintro ⟨u, rfl⟩; cases u <;> rfl
  · intro x hx u v h
    obtain ⟨a, b⟩ := x
    cases u <;> cases v <;> first | rfl | (exfalso; apply hx; simp only [mulE, Unit6.toE, Eisenstein.mk.injEq] at h; exact ext' (by simp only [zeroE]; omega) (by simp only [zeroE]; omega))
  · intro u v h
    unfold CongMod at h; rw [dvd3] at h
    cases u <;> cases v <;> simp [subE, Unit6.toE] at h <;> first | rfl | omega
  · intro x hx
    unfold CoprimeToPi at hx; rw [dvdPi] at hx
    obtain ⟨a, b⟩ := x
    simp only at hx
    have hcase : (a % 3 = 2 ∧ b % 3 = 0) ∨ (a % 3 = 1 ∧ b % 3 = 0) ∨ (a % 3 = 1 ∧ b % 3 = 1) ∨
        (a % 3 = 2 ∧ b % 3 = 2) ∨ (a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 0 ∧ b % 3 = 1) := by omega
    have key : ∀ v : Unit6, IsPrimary (mulE v.toE ⟨a, b⟩) ↔
        3 ∣ (mulE v.toE ⟨a, b⟩).a - 2 ∧ 3 ∣ (mulE v.toE ⟨a, b⟩).b := fun v => prim_iff _
    rcases hcase with h | h | h | h | h | h
    · refine ⟨.u1, by rw [key]; simp [mulE, Unit6.toE]; omega, fun v hv => ?_⟩
      rw [key] at hv; cases v <;> simp [mulE, Unit6.toE] at hv <;> first | rfl | omega
    · refine ⟨.uNeg1, by rw [key]; simp [mulE, Unit6.toE]; omega, fun v hv => ?_⟩
      rw [key] at hv; cases v <;> simp [mulE, Unit6.toE] at hv <;> first | rfl | omega
    · refine ⟨.uW, by rw [key]; simp [mulE, Unit6.toE]; omega, fun v hv => ?_⟩
      rw [key] at hv; cases v <;> simp [mulE, Unit6.toE] at hv <;> first | rfl | omega
    · refine ⟨.uNegW, by rw [key]; simp [mulE, Unit6.toE]; omega, fun v hv => ?_⟩
      rw [key] at hv; cases v <;> simp [mulE, Unit6.toE] at hv <;> first | rfl | omega
    · refine ⟨.uW2, by rw [key]; simp [mulE, Unit6.toE]; omega, fun v hv => ?_⟩
      rw [key] at hv; cases v <;> simp [mulE, Unit6.toE] at hv <;> first | rfl | omega
    · refine ⟨.uNegW2, by rw [key]; simp [mulE, Unit6.toE]; omega, fun v hv => ?_⟩
      rw [key] at hv; cases v <;> simp [mulE, Unit6.toE] at hv <;> first | rfl | omega
  · intro x hx
    unfold CoprimeToPi at hx; rw [dvdPi] at hx
    refine ⟨fun k => ⟨?_, ?_⟩, fun k1 k2 h => ?_, fun y hy => ?_⟩
    · unfold CoprimeToPi; rw [dvdPi]; simp [liftModPiCube, addE, mulE, threeE]; omega
    · unfold CongMod; rw [dvd3]; simp [liftModPiCube, addE, mulE, threeE, subE]
    · unfold CongMod at h; rw [dvdPi3] at h
      simp [liftModPiCube, addE, mulE, threeE, subE] at h
      apply Fin.ext; omega
    · unfold CongMod at hy; rw [dvd3] at hy
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hy
      simp only [subE] at hm hn
      refine ⟨⟨((m + n) % 3).toNat, by omega⟩, ?_⟩
      unfold CongMod; rw [dvdPi3]
      simp [liftModPiCube, addE, mulE, threeE, subE]
      omega
  · intro L q β hq hβ
    refine ⟨fun u => ?_, ?_⟩
    · obtain ⟨α, h1, h2, _⟩ := crt q β (mulE u.toE twoE) hq
      refine ⟨α, h1, h2, L.refine_three q β (mulE u.toE twoE) hq hβ ?_ α h1 h2⟩
      unfold CoprimeToPi; rw [dvdPi]
      cases u <;> simp [mulE, Unit6.toE, twoE]
    · obtain ⟨a0, h1, h2, _⟩ := crt q β twoE hq
      have hqp := cop_pi q hq
      have prim_cop : ∀ y, IsPrimary y → CoprimeToPi y := by
        intro y hy; rw [prim_iff] at hy; unfold CoprimeToPi; rw [dvdPi]; omega
      have refl3 : ∀ y, CongMod piCubeE y y := fun y => ⟨0, by
        simp only [mul_def, sub_def, mul_zero, sub_self]⟩
      set a1 := addE a0 (mulE q threeE)
      set a2 := addE a0 (mulE q (mulE threeE ⟨2, 0⟩))
      have c1 : CongMod q a1 β := by
        obtain ⟨k, hk⟩ := h1
        exact ⟨addE k threeE, by simp only [a1, mul_def, add_def, sub_def] at hk ⊢; linear_combination hk⟩
      have c2 : CongMod q a2 β := by
        obtain ⟨k, hk⟩ := h1
        exact ⟨addE k (mulE threeE ⟨2, 0⟩), by
          simp only [a2, mul_def, add_def, sub_def] at hk ⊢; linear_combination hk⟩
      have p0 : IsPrimary a0 := h2
      have p1 : IsPrimary a1 := by
        rw [prim_iff] at p0 ⊢; simp only [a1, addE, mulE, threeE]; omega
      have p2 : IsPrimary a2 := by
        rw [prim_iff] at p0 ⊢; simp only [a2, addE, mulE, threeE]; omega
      have d1 := L.refine_piCube q β a0 hq hβ (prim_cop _ p0) a0 h1 (refl3 _)
      have d2 := L.refine_piCube q β a1 hq hβ (prim_cop _ p1) a1 c1 (refl3 _)
      have d3 := L.refine_piCube q β a2 hq hβ (prim_cop _ p2) a2 c2 (refl3 _)
      refine ⟨a0, a1, a2, h1, p0, c1, p1, c2, p2, ?_, ?_, ?_, by omega⟩
      · unfold CongMod; rw [dvdPi3]; simp only [a1, addE, mulE, threeE, subE]; omega
      · unfold CongMod; rw [dvdPi3]; simp only [a2, addE, mulE, threeE, subE]; omega
      · unfold CongMod; rw [dvdPi3]; simp only [a1, a2, addE, mulE, threeE, subE]; omega
  · intro x ⟨h1, h2, h3⟩
    obtain ⟨a, b⟩ := x
    simp only [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE] at *
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · intro q β x hq hβ
    have cmul : ∀ y z : Eisenstein, conjE (y * z) = conjE y * conjE z := fun y z =>
      ext' (by simp only [conjE]; show _ = _; simp only [← mul_def, mulE]; ring)
        (by simp only [conjE]; show _ = _; simp only [← mul_def, mulE]; ring)
    have csub : ∀ y z : Eisenstein, conjE (y - z) = conjE y - conjE z := fun y z =>
      ext' (by simp only [conjE]; show _ = _; simp only [← sub_def, subE]; ring)
        (by simp only [conjE]; show _ = _; simp only [← sub_def, subE]; ring)
    have cc : ∀ y : Eisenstein, conjE (conjE y) = y := fun y =>
      ext' (by simp [conjE]) (by simp [conjE])
    have creal : ∀ y : Eisenstein, IsRealE y → conjE y = y := fun y hy => by
      unfold IsRealE at hy
      exact ext' (by simp only [conjE, hy, sub_zero]) (by simp only [conjE, hy, neg_zero])
    have tr : ∀ y, CongMod q y β → CongMod q (conjE y) β := by
      rintro y ⟨k, hk⟩
      refine ⟨conjE k, ?_⟩
      simp only [mul_def, sub_def] at hk ⊢
      rw [← creal q hq, ← cmul, hk, csub, creal β hβ]
    refine ⟨?_, ?_, ⟨tr x, fun h => by simpa [cc] using tr _ h⟩, by simp only [normE, conjE]; ring⟩
    · simp [InUpperHalfPlane, InLowerHalfPlane, conjE]
    · rw [prim_iff, prim_iff]; simp only [conjE]; omega
  · intro r1 r2 h
    simp only [dirichletUnitRank]
    constructor <;> omega
