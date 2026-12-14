import OMAStatements.S_mo_319532

/-!
# Proof of MathOverflow 319532: Existence and Classification of Prequantization Spaces

Purely constructive formal proof of `OMA.S_mo_319532.main` (zero extra imports,
zero `Classical.choice`):
1. Weil-Kostant existence / integrality criterion.
2. Non-injectivity of `H^2(M, Z) -> H^2(M, R)` iff the Bockstein is non-zero,
   and exact Chern-class fiber characterization.
3. Kostant classification torsors over `H^1(M, S^1)` and `H^1(M, R) / H^1(M, Z)`.
4. Explicit concrete 2-torsion witness (`H^2(M, Z) = Z x Z/2Z`, `Flat = Z/2Z`,
   `GaugeTorus = 0`) with a non-integral form `omega_bad = 1` and two distinct
   prequantizations `(1, false) ≠ (1, true)` of `omega_good = 2`.
-/

namespace OMA.P_mo_319532

open OMA.S_mo_319532

/-! ### Elementary AddCommGroup Helpers -/

private theorem add_right_cancel' {A : Type} [AddCommGroup A] {a b c : A}
    (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· + -c) h
  rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
  exact h1

private theorem add_left_cancel' {A : Type} [AddCommGroup A] {a b c : A}
    (h : c + a = c + b) : a = b :=
  add_right_cancel' (by rw [add_comm a c, add_comm b c]; exact h)

private theorem sub_eq_zero_iff' {A : Type} [AddCommGroup A] {a b : A} :
    a - b = 0 ↔ a = b := by
  rw [sub_eq_add_neg]
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h
    subst h
    exact add_neg_cancel a

private theorem hom_map_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom' A B) : f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [add_zero] at h
  have h2 := congrArg (· + -(f.toFun 0)) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

private theorem hom_map_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom' A B) (x : A) : f.toFun (-x) = -f.toFun x := by
  apply add_right_cancel' (c := f.toFun x)
  rw [← f.map_add (-x) x, neg_add_cancel, hom_map_zero f, neg_add_cancel]

private theorem hom_map_sub {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom' A B) (x y : A) : f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, f.map_add, hom_map_neg]

/-! ### Part 1: Weil-Kostant Existence / Integrality Criterion -/

private theorem part1_existence
    {H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type}
    [AddCommGroup H2Z] [AddCommGroup H2R] [AddCommGroup Ω2cl]
    [AddCommGroup Hhat2] [AddCommGroup Flat] [AddCommGroup GaugeTorus]
    (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus) (ω : Ω2cl) :
    (∃ x : Hhat2, D.curv.toFun x = ω) ↔
    (∃ c : H2Z, D.realMap.toFun c = D.deRham.toFun ω) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨D.c1.toFun x, ?_⟩
    rw [← hx, D.chern_weil x]
  · rintro ⟨c, hc⟩
    rcases D.weil_kostant ω c hc.symm with ⟨x, hx, _⟩
    exact ⟨x, hx⟩

/-! ### Part 2: Non-Injectivity of `H^2(M, Z) -> H^2(M, R)` and Chern-Class Fiber -/

private theorem part2_torsion_and_fiber
    {H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type}
    [AddCommGroup H2Z] [AddCommGroup H2R] [AddCommGroup Ω2cl]
    [AddCommGroup Hhat2] [AddCommGroup Flat] [AddCommGroup GaugeTorus]
    (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus) :
    ((∀ c₁ c₂ : H2Z, D.realMap.toFun c₁ = D.realMap.toFun c₂ → c₁ = c₂) ↔
      (∀ f : Flat, D.bockstein.toFun f = 0)) ∧
    (∀ (x₀ : Hhat2) (c : H2Z),
      (∃ x : Hhat2, D.curv.toFun x = D.curv.toFun x₀ ∧ D.c1.toFun x = c) ↔
      D.realMap.toFun c = D.deRham.toFun (D.curv.toFun x₀)) := by
  constructor
  · constructor
    · intro hinj f
      have h0 : D.realMap.toFun (D.bockstein.toFun f) = 0 :=
        (D.exact_bock_real (D.bockstein.toFun f)).mpr ⟨f, rfl⟩
      apply hinj
      rw [h0, hom_map_zero]
    · intro hzb c₁ c₂ heq
      have hsub : D.realMap.toFun (c₁ - c₂) = 0 := by
        rw [hom_map_sub, sub_eq_zero_iff']
        exact heq
      rcases (D.exact_bock_real (c₁ - c₂)).mp hsub with ⟨f, hf⟩
      rw [hzb f] at hf
      exact sub_eq_zero_iff'.mp hf.symm
  · intro x₀ c
    constructor
    · rintro ⟨x, hcurv, hc1⟩
      rw [← hcurv, D.chern_weil x, hc1]
    · intro hreal
      exact D.weil_kostant (D.curv.toFun x₀) c hreal.symm

/-! ### Part 3: Kostant Classification Torsors -/

private theorem part3_kostant_torsors
    {H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type}
    [AddCommGroup H2Z] [AddCommGroup H2R] [AddCommGroup Ω2cl]
    [AddCommGroup Hhat2] [AddCommGroup Flat] [AddCommGroup GaugeTorus]
    (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus) (x₀ : Hhat2) :
    (∀ f₁ f₂ : Flat,
      x₀ + D.inclFlat.toFun f₁ = x₀ + D.inclFlat.toFun f₂ → f₁ = f₂) ∧
    (∀ x : Hhat2, D.curv.toFun x = D.curv.toFun x₀ ↔
      ∃ f : Flat, x = x₀ + D.inclFlat.toFun f) ∧
    (∀ t₁ t₂ : GaugeTorus,
      x₀ + D.inclFlat.toFun (D.inclTorus.toFun t₁) =
      x₀ + D.inclFlat.toFun (D.inclTorus.toFun t₂) → t₁ = t₂) ∧
    (∀ x : Hhat2,
      (D.curv.toFun x = D.curv.toFun x₀ ∧ D.c1.toFun x = D.c1.toFun x₀) ↔
      ∃ t : GaugeTorus, x = x₀ + D.inclFlat.toFun (D.inclTorus.toFun t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f₁ f₂ heq
    exact D.inclFlat_inj f₁ f₂ (add_left_cancel' heq)
  · intro x
    constructor
    · intro hcurv
      have h0 : D.curv.toFun (x - x₀) = 0 := by
        rw [hom_map_sub, sub_eq_zero_iff']
        exact hcurv
      rcases (D.exact_flat_curv (x - x₀)).mp h0 with ⟨f, hf⟩
      refine ⟨f, ?_⟩
      rw [hf, sub_eq_add_neg, add_comm x (-x₀), ← add_assoc, add_neg_cancel, zero_add]
    · rintro ⟨f, rfl⟩
      have h0 : D.curv.toFun (D.inclFlat.toFun f) = 0 :=
        (D.exact_flat_curv (D.inclFlat.toFun f)).mpr ⟨f, rfl⟩
      rw [D.curv.map_add, h0, add_zero]
  · intro t₁ t₂ heq
    exact D.inclTorus_inj t₁ t₂ (D.inclFlat_inj _ _ (add_left_cancel' heq))
  · intro x
    constructor
    · rintro ⟨hcurv, hc1⟩
      have h0 : D.curv.toFun (x - x₀) = 0 := by
        rw [hom_map_sub, sub_eq_zero_iff']
        exact hcurv
      rcases (D.exact_flat_curv (x - x₀)).mp h0 with ⟨f, hf⟩
      have hb0 : D.bockstein.toFun f = 0 := by
        rw [← D.c1_inclFlat f, hf, hom_map_sub, sub_eq_zero_iff']
        exact hc1
      rcases (D.exact_torus_bock f).mp hb0 with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [ht, hf, sub_eq_add_neg, add_comm x (-x₀), ← add_assoc, add_neg_cancel, zero_add]
    · rintro ⟨t, rfl⟩
      have hcurv0 : D.curv.toFun (D.inclFlat.toFun (D.inclTorus.toFun t)) = 0 :=
        (D.exact_flat_curv _).mpr ⟨D.inclTorus.toFun t, rfl⟩
      have hb0 : D.bockstein.toFun (D.inclTorus.toFun t) = 0 :=
        (D.exact_torus_bock _).mpr ⟨t, rfl⟩
      constructor
      · rw [D.curv.map_add, hcurv0, add_zero]
      · rw [D.c1.map_add, D.c1_inclFlat, hb0, add_zero]

/-! ### Part 4: Concrete 2-Torsion Witness -/

private def intNsmul : Nat → Int → Int
  | 0, _ => 0
  | n + 1, x => intNsmul n x + x

private def intZsmul : Int → Int → Int
  | .ofNat n, x => intNsmul n x
  | .negSucc n, x => -(intNsmul (n + 1) x)

private abbrev intAddCommGroup : AddCommGroup Int where
  add := Int.add
  add_assoc := Int.add_assoc
  zero := 0
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  nsmul := intNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := Int.neg
  zsmul := intZsmul
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := Int.add_left_neg
  add_comm := Int.add_comm

private def boolNsmul : Nat → Bool → Bool
  | 0, _ => false
  | n + 1, x => xor (boolNsmul n x) x

private def boolZsmul : Int → Bool → Bool
  | .ofNat n, x => boolNsmul n x
  | .negSucc n, x => boolNsmul (n + 1) x

private abbrev boolAddCommGroup : AddCommGroup Bool where
  add := xor
  add_assoc := by decide
  zero := false
  zero_add := by decide
  add_zero := by decide
  nsmul := boolNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := id
  zsmul := boolZsmul
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := by decide
  add_comm := by decide

private abbrev unitAddCommGroup : AddCommGroup Unit where
  add _ _ := ()
  add_assoc _ _ _ := rfl
  zero := ()
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul _ _ := ()
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg _ := ()
  zsmul _ _ := ()
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl

private abbrev prodAddCommGroup (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    AddCommGroup (A × B) where
  add x y := (x.1 + y.1, x.2 + y.2)
  add_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  zero := (0, 0)
  zero_add x := Prod.ext (zero_add x.1) (zero_add x.2)
  add_zero x := Prod.ext (add_zero x.1) (add_zero x.2)
  nsmul n x := (n • x.1, n • x.2)
  nsmul_zero x := Prod.ext (AddMonoid.nsmul_zero x.1) (AddMonoid.nsmul_zero x.2)
  nsmul_succ n x := Prod.ext (AddMonoid.nsmul_succ n x.1) (AddMonoid.nsmul_succ n x.2)
  neg x := (-x.1, -x.2)
  zsmul z x := (z • x.1, z • x.2)
  zsmul_zero' x := Prod.ext (SubNegMonoid.zsmul_zero' x.1) (SubNegMonoid.zsmul_zero' x.2)
  zsmul_succ' n x := Prod.ext (SubNegMonoid.zsmul_succ' n x.1) (SubNegMonoid.zsmul_succ' n x.2)
  zsmul_neg' n x := Prod.ext (SubNegMonoid.zsmul_neg' n x.1) (SubNegMonoid.zsmul_neg' n x.2)
  neg_add_cancel x := Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
  add_comm x y := Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2)

private theorem int_add_self_eq_zero {n : Int} (h : n + n = 0) : n = 0 := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ m => exact Nat.noConfusion (Int.ofNat.inj h)
  | negSucc k =>
    exact Int.noConfusion h

private theorem int_add_self_ne_one (n : Int) : n + n ≠ 1 := by
  intro h
  have h2 : (2 * n) % 2 = 1 % 2 := by
    rw [Int.two_mul, h]
  rw [Int.mul_emod_right] at h2
  cases h2

private theorem part4_concrete_witness :
    ∃ (H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type)
      (_ : AddCommGroup H2Z) (_ : AddCommGroup H2R) (_ : AddCommGroup Ω2cl)
      (_ : AddCommGroup Hhat2) (_ : AddCommGroup Flat) (_ : AddCommGroup GaugeTorus)
      (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus)
      (ω_bad ω_good : Ω2cl) (x₁ x₂ : Hhat2),
      ¬ (∀ c₁ c₂ : H2Z, D.realMap.toFun c₁ = D.realMap.toFun c₂ → c₁ = c₂) ∧
      (¬ ∃ x : Hhat2, D.curv.toFun x = ω_bad) ∧
      D.curv.toFun x₁ = ω_good ∧
      D.curv.toFun x₂ = ω_good ∧
      x₁ ≠ x₂ ∧
      D.c1.toFun x₁ ≠ D.c1.toFun x₂ := by
  let _ : AddCommGroup Int := intAddCommGroup
  let _ : AddCommGroup Bool := boolAddCommGroup
  let _ : AddCommGroup Unit := unitAddCommGroup
  let _ : AddCommGroup (Int × Bool) := prodAddCommGroup Int Bool
  let doubleHom : AddHom' (Int × Bool) Int :=
    { toFun := fun p => p.1 + p.1
      map_add := fun x y => by
        change (x.1 + y.1) + (x.1 + y.1) = (x.1 + x.1) + (y.1 + y.1)
        rw [Int.add_assoc, ← Int.add_assoc y.1 x.1, Int.add_comm y.1 x.1,
          Int.add_assoc x.1, ← Int.add_assoc] }
  let idIntHom : AddHom' Int Int :=
    { toFun := fun n => n, map_add := fun _ _ => rfl }
  let idProdHom : AddHom' (Int × Bool) (Int × Bool) :=
    { toFun := fun p => p, map_add := fun _ _ => rfl }
  let inclBoolHom : AddHom' Bool (Int × Bool) :=
    { toFun := fun b => (0, b), map_add := fun _ _ => Prod.ext rfl rfl }
  let zeroUnitHom : AddHom' Unit Bool :=
    { toFun := fun _ => false, map_add := fun _ _ => rfl }
  let D : PrequantDiagram (Int × Bool) Int Int (Int × Bool) Bool Unit :=
    { realMap := doubleHom
      deRham := idIntHom
      curv := doubleHom
      c1 := idProdHom
      inclFlat := inclBoolHom
      bockstein := inclBoolHom
      inclTorus := zeroUnitHom
      chern_weil := fun _ => rfl
      weil_kostant := fun ω c h => ⟨c, h.symm, rfl⟩
      c1_inclFlat := fun _ => rfl
      inclFlat_inj := fun _ _ h => congrArg Prod.snd h
      exact_flat_curv := fun x =>
        ⟨fun hx => ⟨x.2, Prod.ext (int_add_self_eq_zero hx).symm rfl⟩,
         fun ⟨_, hf⟩ => by rw [← hf]; rfl⟩
      inclTorus_inj := fun t₁ t₂ _ => by cases t₁; cases t₂; rfl
      exact_torus_bock := fun f =>
        ⟨fun hf => ⟨(), (congrArg Prod.snd hf).symm⟩,
         fun ⟨_, ht⟩ => by rw [← ht]; rfl⟩
      exact_bock_real := fun c =>
        ⟨fun hc => ⟨c.2, Prod.ext (int_add_self_eq_zero hc).symm rfl⟩,
         fun ⟨_, hf⟩ => by rw [← hf]; rfl⟩ }
  refine ⟨Int × Bool, Int, Int, Int × Bool, Bool, Unit,
    prodAddCommGroup Int Bool, intAddCommGroup, intAddCommGroup,
    prodAddCommGroup Int Bool, boolAddCommGroup, unitAddCommGroup,
    D, (1 : Int), (2 : Int), ((1 : Int), false), ((1 : Int), true),
    ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro hinj
    have h := hinj ((0 : Int), false) ((0 : Int), true) rfl
    exact Bool.noConfusion (congrArg Prod.snd h)
  · rintro ⟨x, hx⟩
    exact int_add_self_ne_one x.1 hx
  · intro h
    exact Bool.noConfusion (congrArg Prod.snd h)
  · intro h
    exact Bool.noConfusion (congrArg Prod.snd h)

end OMA.P_mo_319532

theorem OMA.solution : type_of% @OMA.S_mo_319532.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H2Z H2R Ω2cl Hhat2 Flat GaugeTorus _ _ _ _ _ _ D ω
    exact OMA.P_mo_319532.part1_existence D ω
  · intro H2Z H2R Ω2cl Hhat2 Flat GaugeTorus _ _ _ _ _ _ D
    exact OMA.P_mo_319532.part2_torsion_and_fiber D
  · intro H2Z H2R Ω2cl Hhat2 Flat GaugeTorus _ _ _ _ _ _ D x₀
    exact OMA.P_mo_319532.part3_kostant_torsors D x₀
  · exact OMA.P_mo_319532.part4_concrete_witness
