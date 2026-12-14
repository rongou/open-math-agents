import OMAStatements.S_mo_373839

namespace OMA.P_mo_373839

open OMA.S_mo_373839

/-! ### Part 1: Evaluation, norm multiplicativity, and cofactor scaling -/

private theorem eval_and_mul :
    ∀ D : Int, ∀ u v : Vec3, ∀ x y : Int,
      evalCubic (sliceForm D u v) x y = norm3 D (linComb3 x u y v) ∧
      norm3 D (mulRing D u v) = norm3 D u * norm3 D v := by
  intro D ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ x y
  constructor
  · unfold evalCubic sliceForm norm3 linComb3; grind
  · unfold norm3 mulRing; grind

private def adjRing (D : Int) (u : Vec3) : Vec3 :=
  (u.1 * u.1 - D * u.2.1 * u.2.2,
   D * u.2.2 * u.2.2 - u.1 * u.2.1,
   u.2.1 * u.2.1 - u.1 * u.2.2)

private theorem scale_disc (k : Int) (F : BinCubic) :
    binDisc { a := k * F.a, b := k * F.b, c := k * F.c, d := k * F.d } =
      k * k * k * k * binDisc F := by
  unfold binDisc
  grind

private theorem slice_mul_adj (D : Int) (u v : Vec3) :
    let A := norm3 D u
    let p := mulRing D v (adjRing D u)
    let F := sliceForm D u v
    A * A * F.a = A * A * A ∧
    A * A * F.b = 3 * A * A * p.1 ∧
    A * A * F.c = 3 * A * (p.1 * p.1 - D * p.2.1 * p.2.2) ∧
    A * A * F.d = norm3 D p := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · dsimp only [sliceForm, mulRing, adjRing, norm3]; grind
  · dsimp only [sliceForm, mulRing, adjRing, norm3]; grind
  · have hmul := (eval_and_mul D (v1, v2, v3) (adjRing D (u1, u2, u3)) 0 0).2
    have hadj : norm3 D (adjRing D (u1, u2, u3)) = norm3 D (u1, u2, u3) * norm3 D (u1, u2, u3) := by
      unfold norm3 adjRing; grind
    dsimp only [sliceForm]
    rw [hmul, hadj]
    grind

private theorem disc_canonical (D A p1 p2 p3 : Int) :
    binDisc { a := A * A * A
              b := 3 * A * A * p1
              c := 3 * A * (p1 * p1 - D * p2 * p3)
              d := norm3 D (p1, p2, p3) } =
      -27 * D * D * (A * A * A) * (A * A * A) *
        (p2 * p2 * p2 - D * p3 * p3 * p3) * (p2 * p2 * p2 - D * p3 * p3 * p3) := by
  unfold binDisc norm3
  grind

private theorem cofactor_dual_norm (D : Int) (u v : Vec3) :
    let p := mulRing D v (adjRing D u)
    p.2.1 * p.2.1 * p.2.1 - D * p.2.2 * p.2.2 * p.2.2 =
      norm3 D u * norm3 D (rev3 (cross3 u v)) := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  dsimp only [mulRing, adjRing, norm3, rev3, cross3]
  grind

/-! ### Part 2: Master Slicing Discriminant Formula -/

private theorem master_slice_disc :
    ∀ D : Int, ∀ u v : Vec3, norm3 D u ≠ 0 →
      let m := norm3 D (rev3 (cross3 u v))
      binDisc (sliceForm D u v) = -27 * D * D * (m * m) := by
  intro D u v hA
  let A := norm3 D u
  let p := mulRing D v (adjRing D u)
  let F := sliceForm D u v
  let m := norm3 D (rev3 (cross3 u v))
  have ⟨ha, hb, hc, hd⟩ := slice_mul_adj D u v
  have hsc := scale_disc (A * A) F
  have hF : ({ a := A * A * F.a, b := A * A * F.b, c := A * A * F.c, d := A * A * F.d } : BinCubic) =
      { a := A * A * A
        b := 3 * A * A * p.1
        c := 3 * A * (p.1 * p.1 - D * p.2.1 * p.2.2)
        d := norm3 D p } := by
    rw [ha, hb, hc, hd]
  rw [hF] at hsc
  have hcan := disc_canonical D A p.1 p.2.1 p.2.2
  have hdual := cofactor_dual_norm D u v
  have h8 : (A * A * A * A) * (A * A * A * A) * binDisc F =
      (A * A * A * A) * (A * A * A * A) * (-27 * D * D * (m * m)) := by
    have h1 : (A * A) * (A * A) * (A * A) * (A * A) * binDisc F =
        -27 * D * D * (A * A * A) * (A * A * A) *
          (p.2.1 * p.2.1 * p.2.1 - D * p.2.2 * p.2.2 * p.2.2) *
          (p.2.1 * p.2.1 * p.2.1 - D * p.2.2 * p.2.2 * p.2.2) := by
      rw [← hsc]; exact hcan
    rw [hdual] at h1
    grind
  have hA8 : (A * A * A * A) * (A * A * A * A) ≠ 0 := by
    have hA2 : A * A ≠ 0 := Int.mul_ne_zero hA hA
    have hA4 : A * A * A * A ≠ 0 := by
      have : A * A * A * A = (A * A) * (A * A) := by grind
      rw [this]; exact Int.mul_ne_zero hA2 hA2
    exact Int.mul_ne_zero hA4 hA4
  exact Int.eq_of_mul_eq_mul_left hA8 h8

/-! ### Part 3: 2-adic infinite descent for `ℚ(∛2)` and unconditional `GL₃(ℤ)` slicing -/

private theorem int_even_of_cube_even (x : Int) (h : (x * x * x) % 2 = 0) : x % 2 = 0 := by
  have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact h0
  · exfalso
    let k := x / 2
    have h2 : x = 2 * k + 1 := by omega
    have h3 : x * x * x = 2 * (4 * k * k * k + 6 * k * k + 3 * k) + 1 := by
      rw [h2]; grind
    omega

private theorem norm2_zero_aux :
    ∀ n : Nat, ∀ x1 x2 x3 : Int,
      x1.natAbs + x2.natAbs + x3.natAbs ≤ n →
      norm3 2 (x1, x2, x3) = 0 →
      x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  intro n
  induction n with
  | zero =>
    intro x1 x2 x3 hle _
    omega
  | succ n ih =>
    intro x1 x2 x3 hle hnorm
    unfold norm3 at hnorm
    have h1eq : x1 * x1 * x1 = 2 * (3 * x1 * x2 * x3 - x2 * x2 * x2 - 2 * x3 * x3 * x3) := by
      grind
    have h1mod : (x1 * x1 * x1) % 2 = 0 := by omega
    have h1e : x1 % 2 = 0 := int_even_of_cube_even x1 h1mod
    let y1 := x1 / 2
    have hx1 : x1 = 2 * y1 := by omega
    have h2eq : x2 * x2 * x2 = 2 * (3 * y1 * x2 * x3 - 2 * y1 * y1 * y1 - x3 * x3 * x3) := by
      rw [hx1] at hnorm; grind
    have h2mod : (x2 * x2 * x2) % 2 = 0 := by omega
    have h2e : x2 % 2 = 0 := int_even_of_cube_even x2 h2mod
    let y2 := x2 / 2
    have hx2 : x2 = 2 * y2 := by omega
    have h3eq : x3 * x3 * x3 = 2 * (3 * y1 * y2 * x3 - y1 * y1 * y1 - 2 * y2 * y2 * y2) := by
      rw [hx1, hx2] at hnorm; grind
    have h3mod : (x3 * x3 * x3) % 2 = 0 := by omega
    have h3e : x3 % 2 = 0 := int_even_of_cube_even x3 h3mod
    let y3 := x3 / 2
    have hx3 : x3 = 2 * y3 := by omega
    have hy8 : 8 * norm3 2 (y1, y2, y3) = 0 := by
      rw [hx1, hx2, hx3] at hnorm
      unfold norm3
      grind
    have hy_norm : norm3 2 (y1, y2, y3) = 0 := by omega
    by_cases hall0 : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
    · exact hall0
    · have hlt : y1.natAbs + y2.natAbs + y3.natAbs ≤ n := by omega
      have ⟨hy1, hy2, hy3⟩ := ih y1 y2 y3 hlt hy_norm
      omega

private theorem norm2_zero_iff :
    ∀ u : Vec3, norm3 2 u = 0 ↔ u = (0, 0, 0) := by
  rintro ⟨x1, x2, x3⟩
  constructor
  · intro h
    have ⟨h1, h2, h3⟩ := norm2_zero_aux (x1.natAbs + x2.natAbs + x3.natAbs) x1 x2 x3 (Nat.le_refl _) h
    subst h1; subst h2; subst h3; rfl
  · intro h
    rw [h]; rfl

private theorem gl3z_norm2_slicing :
    (∀ u : Vec3, norm3 2 u = 0 ↔ u = (0, 0, 0)) ∧
      ∀ A : Mat3, isGL3Z A →
        let m := norm3 2 (rev3 (cross3 A.c1 A.c2))
        m ≠ 0 ∧
        binDisc (sliceForm 2 A.c1 A.c2) =
          binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0)) * (m * m) := by
  refine ⟨norm2_zero_iff, ?_⟩
  intro A hgl
  have hc1ne : A.c1 ≠ (0, 0, 0) := by
    intro h0
    unfold isGL3Z det3 at hgl
    rw [h0] at hgl
    grind
  have hn1 : norm3 2 A.c1 ≠ 0 := by
    intro h
    exact hc1ne ((norm2_zero_iff A.c1).mp h)
  have hwne : rev3 (cross3 A.c1 A.c2) ≠ (0, 0, 0) := by
    intro h0
    have hcw : cross3 A.c1 A.c2 = (0, 0, 0) := by
      have h1 : (cross3 A.c1 A.c2).2.2 = 0 := congrArg (fun p => p.1) h0
      have h2 : (cross3 A.c1 A.c2).2.1 = 0 := congrArg (fun p => p.2.1) h0
      have h3 : (cross3 A.c1 A.c2).1 = 0 := congrArg (fun p => p.2.2) h0
      exact Prod.ext h3 (Prod.ext h2 h1)
    have hdet0 : det3 A = 0 := by
      have hswap : det3 A =
          A.c3.1 * (cross3 A.c1 A.c2).1 +
          A.c3.2.1 * (cross3 A.c1 A.c2).2.1 +
          A.c3.2.2 * (cross3 A.c1 A.c2).2.2 := by
        unfold det3 cross3; grind
      rw [hswap, hcw]
      grind
    unfold isGL3Z at hgl
    omega
  have hmne : norm3 2 (rev3 (cross3 A.c1 A.c2)) ≠ 0 := by
    intro h
    exact hwne ((norm2_zero_iff _).mp h)
  have hdisc := master_slice_disc 2 A.c1 A.c2 hn1
  have hstd : binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0)) = -108 := rfl
  refine ⟨hmne, ?_⟩
  rw [hdisc, hstd]
  grind

/-! ### Part 4: `GL₂(ℤ)`-invariance on a fixed 2-plane -/

private theorem gl2z_plane_invariance :
    ∀ D p q r s : Int, ∀ u v : Vec3,
      (p * s - q * r = 1 ∨ p * s - q * r = -1) →
      let u' := linComb3 p u r v
      let v' := linComb3 q u s v
      norm3 D u ≠ 0 → norm3 D u' ≠ 0 →
      binDisc (sliceForm D u' v') = binDisc (sliceForm D u v) := by
  intro D p q r s ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hdet u' v' hu hu'
  have h1 := master_slice_disc D (u1, u2, u3) (v1, v2, v3) hu
  have h2 := master_slice_disc D u' v' hu'
  rw [h1, h2]
  have hcr : norm3 D (rev3 (cross3 (linComb3 p (u1, u2, u3) r (v1, v2, v3))
      (linComb3 q (u1, u2, u3) s (v1, v2, v3)))) =
      (p * s - q * r) * (p * s - q * r) * (p * s - q * r) *
        norm3 D (rev3 (cross3 (u1, u2, u3) (v1, v2, v3))) := by
    unfold norm3 rev3 cross3 linComb3
    grind
  rw [hcr]
  rcases hdet with hp | hm
  · rw [hp]; grind
  · rw [hm]; grind

/-! ### Part 5: Explicit `GL₃(ℤ)` non-equivalence and imprimitivity witnesses -/

private theorem explicit_gl3z_witnesses :
    binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0)) = -108 ∧
      (∃ A1 : Mat3, isGL3Z A1 ∧
        binDisc (sliceForm 2 A1.c1 A1.c2) = -432 ∧
        binDisc (sliceForm 2 A1.c1 A1.c2) ≠ binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0))) ∧
      (∃ A2 : Mat3, isGL3Z A2 ∧
        binDisc (sliceForm 2 A2.c1 A2.c2) = -1728 ∧
        ∀ x y : Int, 2 ∣ evalCubic (sliceForm 2 A2.c1 A2.c2) x y) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨{ c1 := (1, 0, 0), c2 := (0, 0, 1), c3 := (0, -1, 0) }, Or.inl rfl, rfl, ?_⟩
    intro h
    change (-432 : Int) = -108 at h
    omega
  · refine ⟨{ c1 := (0, 1, 0), c2 := (0, 0, 1), c3 := (1, 0, 0) }, Or.inl rfl, rfl, ?_⟩
    intro x y
    refine ⟨x * x * x + 2 * y * y * y, ?_⟩
    unfold evalCubic sliceForm norm3
    grind

end OMA.P_mo_373839

open OMA.S_mo_373839 OMA.P_mo_373839 in
theorem OMA.solution : type_of% @OMA.S_mo_373839.main :=
  ⟨eval_and_mul, master_slice_disc, gl3z_norm2_slicing, gl2z_plane_invariance, explicit_gl3z_witnesses⟩
