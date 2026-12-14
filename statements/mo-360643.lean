import Mathlib.Data.Rat.Defs

/-!
# OMA Statement: mo-360643 (Cohomology and higher structures)

We formalize the classification of higher Lie algebras by Chevalley-Eilenberg cohomology
and its connection to classical Lie algebra extension theory over `ℚ`:

1. **Chevalley-Eilenberg cochain complex**: For any Lie algebra `g` over `ℚ`, any
   `g`-module `M`, and any degree `k : Nat`, the Chevalley-Eilenberg differential
   `ceDiffFun` maps alternating `k`-cochains into alternating `(k+1)`-cochains and
   satisfies `d_CE ∘ d_CE = 0`.
2. **Classical extension theory (`H²`)**: Equivalence classes of abelian Lie algebra
   extensions `0 → M → E → g → 0` (with a `ℚ`-linear section) are in canonical bijection
   with `H²_CE(g, M)`.
3. **Higher Lie `n`-algebras (`H^{n+1}` for all `n ≥ 2`)**: For every `n ≥ 2`,
   equivalence classes of skeletal 2-stage Lie `n`-algebras on `(g, M)` (concentrated
   in homological degrees `0` and `n - 1` with `L_∞` bracket `ℓ_{n+1} : Λ^{n+1} g → M`)
   are in canonical bijection with `H^{n+1}_CE(g, M)` (generalizing Baez-Crans `n = 2`).
4. **Connection to classical 2-fold extensions (`H³` and crossed modules)**: Every
   crossed module of Lie algebras representing a 4-term exact sequence
   `0 → M → H → E → g → 0` with linear sections induces a canonical Chevalley-Eilenberg
   3-cocycle in `Z³_CE(g, M)` (hence a skeletal Lie 2-algebra), whose cohomology class
   is independent of the choice of lift `r`.
5. **Non-trivial witness (string Lie 2-algebra `string(sl_2)`)**: The Cartan 3-cochain
   on `sl_2(ℚ)` with coefficients in the trivial module `ℚ` is a non-coboundary 3-cocycle,
   witnessing `H³_CE(sl_2(ℚ), ℚ) ≠ 0`.
6. **Obstruction for general Lie `n`-algebras (`n ≥ 3`)**: General multi-stage skeletal
   Lie 3-algebras `(L_0 = g, L_1 = M_1, L_2 = M_2)` are not classified by `H⁴_CE(g, M_2)`
   alone: for `(sl_2(ℚ), ℚ, 0)`, `H⁴_CE(sl_2(ℚ), 0)` is trivial while two non-equivalent
   general skeletal Lie 3-algebras exist (distinguished by `H³_CE(sl_2(ℚ), ℚ)`).
-/

namespace OMA.S_mo_360643

/-! ## 1. Vector spaces, Lie algebras, and Lie modules over ℚ -/

/-- A vector space over `ℚ`. -/
structure QSpace where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : ℚ → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x

/-- A `ℚ`-linear map between `ℚ`-vector spaces. -/
structure QLin (A B : QSpace) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (A.smul c x) = B.smul c (toFun x)

/-- A Lie algebra over `ℚ`. -/
structure LieAlg where
  V : QSpace
  bracket : V.Carrier → V.Carrier → V.Carrier
  bracket_add_left : ∀ x y z, bracket (V.add x y) z = V.add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z, bracket x (V.add y z) = V.add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ c x y, bracket (V.smul c x) y = V.smul c (bracket x y)
  bracket_self : ∀ x, bracket x x = V.zero
  jacobi : ∀ x y z,
    V.add (V.add (bracket x (bracket y z)) (bracket y (bracket z x))) (bracket z (bracket x y)) =
    V.zero

/-- A Lie algebra homomorphism over `ℚ`. -/
structure LieHom (g h : LieAlg) where
  toLin : QLin g.V h.V
  map_bracket : ∀ x y, toLin.toFun (g.bracket x y) = h.bracket (toLin.toFun x) (toLin.toFun y)

/-- A Lie module (linear representation) over a Lie algebra `g`. -/
structure LieMod (g : LieAlg) where
  V : QSpace
  act : g.V.Carrier → V.Carrier → V.Carrier
  act_add_left : ∀ x y v, act (g.V.add x y) v = V.add (act x v) (act y v)
  act_smul_left : ∀ c x v, act (g.V.smul c x) v = V.smul c (act x v)
  act_add_right : ∀ x v w, act x (V.add v w) = V.add (act x v) (act x w)
  act_smul_right : ∀ x c v, act x (V.smul c v) = V.smul c (act x v)
  act_bracket : ∀ x y v,
    act (g.bracket x y) v = V.add (act x (act y v)) (V.neg (act y (act x v)))

/-! ## 2. Chevalley-Eilenberg cochain complex in arbitrary degree -/

/-- Update a tuple `Fin n → α` at a single coordinate `i`. -/
def finUpdate {α : Type} {n : Nat} (xs : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else xs j

/-- Delete the `i`-th entry from a `(k + 1)`-tuple. -/
def finDelete {α : Type} {k : Nat} (i : Fin (k + 1)) (xs : Fin (k + 1) → α) : Fin k → α :=
  fun r =>
    if r.1 < i.1 then xs ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩
    else xs ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩

/-- Prepend an element `x` at index `0` of a `k`-tuple. -/
def finCons {α : Type} {k : Nat} (x : α) (xs : Fin k → α) : Fin (k + 1) → α :=
  fun r =>
    match r with
    | ⟨0, _⟩ => x
    | ⟨m + 1, hm⟩ => xs ⟨m, Nat.lt_of_succ_lt_succ hm⟩

/-- Alternating sign `(-1)^n ∈ ℚ`. -/
def signQ (n : Nat) : ℚ :=
  if n % 2 = 0 then 1 else -1

/-- Finite sum over `Fin n` in a `ℚ`-vector space. -/
def finSum (V : QSpace) : (n : Nat) → (Fin n → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | n + 1, f =>
    V.add (finSum V n (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Alternating `ℚ`-multilinear `k`-cochains `C^k_CE(g, M)`. -/
structure CECochain (g : LieAlg) (M : LieMod g) (k : Nat) where
  toFun : (Fin k → g.V.Carrier) → M.V.Carrier
  map_add : ∀ (i : Fin k) (xs : Fin k → g.V.Carrier) (x y : g.V.Carrier),
    toFun (finUpdate xs i (g.V.add x y)) =
    M.V.add (toFun (finUpdate xs i x)) (toFun (finUpdate xs i y))
  map_smul : ∀ (i : Fin k) (xs : Fin k → g.V.Carrier) (c : ℚ) (x : g.V.Carrier),
    toFun (finUpdate xs i (g.V.smul c x)) =
    M.V.smul c (toFun (finUpdate xs i x))
  map_alt : ∀ (xs : Fin k → g.V.Carrier) (i j : Fin k),
    i ≠ j → xs i = xs j → toFun xs = M.V.zero

/-- Zero `k`-cochain in `C^k_CE(g, M)`. -/
def zeroCochain (g : LieAlg) (M : LieMod g) (k : Nat) : CECochain g M k where
  toFun _ := M.V.zero
  map_add _ _ _ _ := (M.V.add_zero M.V.zero).symm
  map_smul _ _ c _ :=
    have h0 : M.V.add (M.V.smul c M.V.zero) (M.V.smul c M.V.zero) = M.V.smul c M.V.zero := by
      rw [← M.V.smul_add, M.V.add_zero]
    have h1 := congrArg (fun z => M.V.add z (M.V.neg (M.V.smul c M.V.zero))) h0
    have h2 : M.V.smul c M.V.zero = M.V.zero := by
      rw [M.V.add_assoc, M.V.add_neg, M.V.add_zero] at h1
      exact h1
    h2.symm
  map_alt _ _ _ _ _ := rfl

/-- Action part of the Chevalley-Eilenberg differential. -/
def ceDiffAct {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (xs : Fin (k + 1) → g.V.Carrier) : M.V.Carrier :=
  finSum M.V (k + 1) (fun i =>
    M.V.smul (signQ i.1) (M.act (xs i) (ω.toFun (finDelete i xs))))

/-- Bracket part of the Chevalley-Eilenberg differential. -/
def ceDiffBrk {g : LieAlg} {M : LieMod g} : {k : Nat} →
    CECochain g M k → (Fin (k + 1) → g.V.Carrier) → M.V.Carrier
  | 0, _, _ => M.V.zero
  | k' + 1, ω, xs =>
    finSum M.V (k' + 2) (fun j =>
      finSum M.V (k' + 1) (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (ω.toFun (finCons
              (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 1))⟩) (xs j))
              (finDelete i (finDelete j xs))))
        else M.V.zero))

/-- The Chevalley-Eilenberg differential `(d_CE ω)(x_0, ..., x_k)`. -/
def ceDiffFun {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (xs : Fin (k + 1) → g.V.Carrier) : M.V.Carrier :=
  M.V.add (ceDiffAct ω xs) (ceDiffBrk ω xs)

/-- A `k`-cochain `ω` is a Chevalley-Eilenberg `k`-cocycle if `d_CE ω = 0`. -/
def IsCECocycle {g : LieAlg} {M : LieMod g} {k : Nat} (ω : CECochain g M k) : Prop :=
  ∀ xs : Fin (k + 1) → g.V.Carrier, ceDiffFun ω xs = M.V.zero

/-- Two `(k + 1)`-cochains are cohomologous in `H^{k+1}_CE(g, M)` if their difference
    is a Chevalley-Eilenberg coboundary `d_CE η`. -/
def Cohomologous {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω₁ ω₂ : CECochain g M (k + 1)) : Prop :=
  ∃ η : CECochain g M k, ∀ xs : Fin (k + 1) → g.V.Carrier,
    M.V.add (ω₁.toFun xs) (M.V.neg (ω₂.toFun xs)) = ceDiffFun η xs

/-! ## 3. Classical abelian Lie algebra extensions (`H²`) -/

/-- An abelian extension `0 → M → E → g → 0` of a Lie algebra `g` by a `g`-module `M`,
    equipped with a `ℚ`-linear section `s : g → E` and a constructive kernel lift. -/
structure AbelianLieExt (g : LieAlg) (M : LieMod g) where
  E : LieAlg
  iota : QLin M.V E.V
  pi : LieHom E g
  sec : QLin g.V E.V
  kerLift : ∀ e : E.V.Carrier, pi.toLin.toFun e = g.V.zero → M.V.Carrier
  iota_inj : ∀ u v, iota.toFun u = iota.toFun v → u = v
  pi_iota : ∀ v, pi.toLin.toFun (iota.toFun v) = g.V.zero
  kerLift_spec : ∀ e (he : pi.toLin.toFun e = g.V.zero), iota.toFun (kerLift e he) = e
  pi_sec : ∀ x, pi.toLin.toFun (sec.toFun x) = x
  abelian_ker : ∀ u v, E.bracket (iota.toFun u) (iota.toFun v) = E.V.zero
  act_compat : ∀ e v, E.bracket e (iota.toFun v) = iota.toFun (M.act (pi.toLin.toFun e) v)

/-- Equivalence of abelian extensions `0 → M → E₁ → g → 0` and `0 → M → E₂ → g → 0`. -/
structure AbelianLieExtEquiv {g : LieAlg} {M : LieMod g}
    (E₁ E₂ : AbelianLieExt g M) where
  toHom : LieHom E₁.E E₂.E
  invHom : LieHom E₂.E E₁.E
  left_inv : ∀ e, invHom.toLin.toFun (toHom.toLin.toFun e) = e
  right_inv : ∀ e, toHom.toLin.toFun (invHom.toLin.toFun e) = e
  comm_iota : ∀ v, toHom.toLin.toFun (E₁.iota.toFun v) = E₂.iota.toFun v
  comm_pi : ∀ e, E₂.pi.toLin.toFun (toHom.toLin.toFun e) = E₁.pi.toLin.toFun e

/-- Underlying 2-cochain curvature `(x, y) ↦ kerLift ([s x, s y] - s [x, y])` of an
    abelian extension `E`. -/
def extCurvature {g : LieAlg} {M : LieMod g} (E : AbelianLieExt g M)
    (x y : g.V.Carrier) : M.V.Carrier :=
  E.kerLift
    (E.E.V.add (E.E.bracket (E.sec.toFun x) (E.sec.toFun y))
      (E.E.V.neg (E.sec.toFun (g.bracket x y))))
    (by
      rw [E.pi.toLin.map_add, E.pi.map_bracket, E.pi_sec, E.pi_sec]
      have hneg : E.pi.toLin.toFun (E.E.V.neg (E.sec.toFun (g.bracket x y))) =
          g.V.neg (E.pi.toLin.toFun (E.sec.toFun (g.bracket x y))) := by
        have h0 := E.pi.toLin.map_add (E.sec.toFun (g.bracket x y))
          (E.E.V.neg (E.sec.toFun (g.bracket x y)))
        rw [E.E.V.add_neg] at h0
        have hz : E.pi.toLin.toFun E.E.V.zero = g.V.zero := by
          have hz0 := E.pi.toLin.map_add E.E.V.zero E.E.V.zero
          rw [E.E.V.add_zero] at hz0
          have hz1 := congrArg (fun z => g.V.add z (g.V.neg (E.pi.toLin.toFun E.E.V.zero))) hz0
          rw [g.V.add_assoc, g.V.add_neg, g.V.add_zero] at hz1
          exact hz1.symm
        rw [hz] at h0
        have h1 := congrArg (fun z => g.V.add (g.V.neg (E.pi.toLin.toFun (E.sec.toFun (g.bracket x y)))) z) h0
        rw [g.V.add_zero, ← g.V.add_assoc, g.V.add_comm (g.V.neg _), g.V.add_neg, g.V.zero_add] at h1
        exact h1.symm
      rw [hneg, E.pi_sec, g.V.add_neg])

/-! ## 4. Higher skeletal Lie `n`-algebras (`n ≥ 2`) and crossed modules (`n = 2`) -/

/-- A skeletal 2-stage Lie `n`-algebra (`n ≥ 2`) on `(g, M)`, concentrated in homological
    degrees `0` (`L_0 = g`) and `n - 1` (`L_{n-1} = M`), with `(n+1)`-ary `L_∞` bracket
    `ℓ_{n+1} : Λ^{n+1} g → M` satisfying the generalized Jacobi identity `d_CE ℓ_{n+1} = 0`. -/
structure SkeletalLieNAlg (g : LieAlg) (M : LieMod g) (n : Nat) where
  bracket : CECochain g M (n + 1)
  jacobi : IsCECocycle bracket

/-- An `L_∞`-isomorphism (strictly identity in degrees `0` and `n - 1`) between two
    skeletal 2-stage Lie `n`-algebras on `(g, M)`. -/
structure LieNAlgIso {g : LieAlg} {M : LieMod g} {n : Nat}
    (L₁ L₂ : SkeletalLieNAlg g M n) where
  homotopy : CECochain g M n
  compat : ∀ xs : Fin (n + 1) → g.V.Carrier,
    M.V.add (L₁.bracket.toFun xs) (M.V.neg (L₂.bracket.toFun xs)) = ceDiffFun homotopy xs

/-- A crossed module of Lie algebras representing a 4-term exact sequence
    `0 → M → H → E → g → 0` (a strict Lie 2-algebra with `π_0 = g` and `π_1 = M`),
    equipped with linear sections `s : g → E`, `r : E → H` (splitting `∂` on `ker π`),
    and a constructive lift of `ker ∂` into `M`. -/
structure CrossedModuleExt (g : LieAlg) (M : LieMod g) where
  H : LieAlg
  E : LieAlg
  del : LieHom H E
  act : E.V.Carrier → H.V.Carrier → H.V.Carrier
  act_add_left : ∀ e₁ e₂ h, act (E.V.add e₁ e₂) h = H.V.add (act e₁ h) (act e₂ h)
  act_smul_left : ∀ c e h, act (E.V.smul c e) h = H.V.smul c (act e h)
  act_add_right : ∀ e h₁ h₂, act e (H.V.add h₁ h₂) = H.V.add (act e h₁) (act e h₂)
  act_smul_right : ∀ e c h, act e (H.V.smul c h) = H.V.smul c (act e h)
  act_bracket : ∀ e₁ e₂ h,
    act (E.bracket e₁ e₂) h = H.V.add (act e₁ (act e₂ h)) (H.V.neg (act e₂ (act e₁ h)))
  act_deriv : ∀ e h₁ h₂,
    act e (H.bracket h₁ h₂) = H.V.add (H.bracket (act e h₁) h₂) (H.bracket h₁ (act e h₂))
  equivar : ∀ e h, del.toLin.toFun (act e h) = E.bracket e (del.toLin.toFun h)
  peiffer : ∀ h₁ h₂, act (del.toLin.toFun h₁) h₂ = H.bracket h₁ h₂
  iota : QLin M.V H.V
  pi : LieHom E g
  sec : QLin g.V E.V
  lift : QLin E.V H.V
  kerLift : ∀ h : H.V.Carrier, del.toLin.toFun h = E.V.zero → M.V.Carrier
  iota_inj : ∀ u v, iota.toFun u = iota.toFun v → u = v
  del_iota : ∀ v, del.toLin.toFun (iota.toFun v) = E.V.zero
  kerLift_spec : ∀ h (hh : del.toLin.toFun h = E.V.zero), iota.toFun (kerLift h hh) = h
  pi_del : ∀ h, pi.toLin.toFun (del.toLin.toFun h) = g.V.zero
  pi_sec : ∀ x, pi.toLin.toFun (sec.toFun x) = x
  del_lift : ∀ e, pi.toLin.toFun e = g.V.zero → del.toLin.toFun (lift.toFun e) = e
  act_compat : ∀ e v, act e (iota.toFun v) = iota.toFun (M.act (pi.toLin.toFun e) v)

/-- Gerstenhaber-Wagemann 3-cocycle value in `H` associated to a crossed module
    extension `C` and linear lift `r : QLin C.E.V C.H.V`. -/
def cmTripleInH {g : LieAlg} {M : LieMod g} (C : CrossedModuleExt g M)
    (r : QLin C.E.V C.H.V) (x y z : g.V.Carrier) : C.H.V.Carrier :=
  let γ (a b : g.V.Carrier) : C.H.V.Carrier :=
    r.toFun (C.E.V.add (C.E.bracket (C.sec.toFun a) (C.sec.toFun b))
      (C.E.V.neg (C.sec.toFun (g.bracket a b))))
  let t1 := C.H.V.add
    (C.H.V.add (C.act (C.sec.toFun x) (γ y z)) (C.H.V.neg (C.act (C.sec.toFun y) (γ x z))))
    (C.act (C.sec.toFun z) (γ x y))
  let t2 := C.H.V.add
    (C.H.V.add (C.H.V.neg (γ (g.bracket x y) z)) (γ (g.bracket x z) y))
    (C.H.V.neg (γ (g.bracket y z) x))
  C.H.V.add t1 t2

/-! ## 5. General multi-stage skeletal Lie 3-algebras and `sl_2(ℚ)` witness -/

/-- A general 3-term skeletal Lie 3-algebra `(L_0 = g, L_1 = M_1, L_2 = M_2)` carrying
    both a degree-3 bracket `ℓ_3 ∈ Z³_CE(g, M_1)` and a degree-4 bracket
    `ℓ_4 ∈ C⁴_CE(g, M_2)`. -/
structure GeneralSkeletalLie3Alg (g : LieAlg) (M₁ M₂ : LieMod g) where
  ell3 : CECochain g M₁ 3
  ell3_cocycle : IsCECocycle ell3
  ell4 : CECochain g M₂ 4

/-- `L_∞`-equivalence of general 3-term skeletal Lie 3-algebras (strictly identity on
    `g`, `M_1`, `M_2`), requiring in particular cohomology equivalence in `H³_CE(g, M_1)`. -/
structure GeneralLie3Iso {g : LieAlg} {M₁ M₂ : LieMod g}
    (L₁ L₂ : GeneralSkeletalLie3Alg g M₁ M₂) where
  f2 : CECochain g M₁ 2
  compat3 : ∀ xs : Fin 3 → g.V.Carrier,
    M₁.V.add (L₁.ell3.toFun xs) (M₁.V.neg (L₂.ell3.toFun xs)) = ceDiffFun f2 xs

/-- One-dimensional `ℚ`-vector space. -/
def ratSpace : QSpace where
  Carrier := ℚ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_neg := Rat.add_neg_cancel
  add_comm := Rat.add_comm
  smul_add := Rat.mul_add
  add_smul := Rat.add_mul
  mul_smul := Rat.mul_assoc
  one_smul := Rat.one_mul

/-- Zero `ℚ`-vector space. -/
def zeroSpace : QSpace where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

/-- Three-dimensional `ℚ`-vector space `ℚ × ℚ × ℚ` underlying `sl_2(ℚ)` in basis `(e, f, h)`. -/
def rat3Space : QSpace where
  Carrier := ℚ × ℚ × ℚ
  zero := (0, 0, 0)
  add u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg u := (-u.1, -u.2.1, -u.2.2)
  smul c u := (c * u.1, c * u.2.1, c * u.2.2)
  add_assoc u v w := by
    apply Prod.ext
    · exact Rat.add_assoc u.1 v.1 w.1
    · apply Prod.ext
      · exact Rat.add_assoc u.2.1 v.2.1 w.2.1
      · exact Rat.add_assoc u.2.2 v.2.2 w.2.2
  zero_add u := by
    apply Prod.ext
    · exact Rat.zero_add u.1
    · apply Prod.ext
      · exact Rat.zero_add u.2.1
      · exact Rat.zero_add u.2.2
  add_zero u := by
    apply Prod.ext
    · exact Rat.add_zero u.1
    · apply Prod.ext
      · exact Rat.add_zero u.2.1
      · exact Rat.add_zero u.2.2
  add_neg u := by
    apply Prod.ext
    · exact Rat.add_neg_cancel u.1
    · apply Prod.ext
      · exact Rat.add_neg_cancel u.2.1
      · exact Rat.add_neg_cancel u.2.2
  add_comm u v := by
    apply Prod.ext
    · exact Rat.add_comm u.1 v.1
    · apply Prod.ext
      · exact Rat.add_comm u.2.1 v.2.1
      · exact Rat.add_comm u.2.2 v.2.2
  smul_add c u v := by
    apply Prod.ext
    · exact Rat.mul_add c u.1 v.1
    · apply Prod.ext
      · exact Rat.mul_add c u.2.1 v.2.1
      · exact Rat.mul_add c u.2.2 v.2.2
  add_smul a b u := by
    apply Prod.ext
    · exact Rat.add_mul a b u.1
    · apply Prod.ext
      · exact Rat.add_mul a b u.2.1
      · exact Rat.add_mul a b u.2.2
  mul_smul a b u := by
    apply Prod.ext
    · exact Rat.mul_assoc a b u.1
    · apply Prod.ext
      · exact Rat.mul_assoc a b u.2.1
      · exact Rat.mul_assoc a b u.2.2
  one_smul u := by
    apply Prod.ext
    · exact Rat.one_mul u.1
    · apply Prod.ext
      · exact Rat.one_mul u.2.1
      · exact Rat.one_mul u.2.2

/-- Explicit bracket on `sl_2(ℚ)` in basis `(e, f, h)` with `[h, e] = 2e`, `[h, f] = -2f`,
    `[e, f] = h`. -/
def sl2Bracket (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (2 * (u.2.2 * v.1 - u.1 * v.2.2),
   2 * (u.2.1 * v.2.2 - u.2.2 * v.2.1),
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Trivial `g`-module structure on any `ℚ`-vector space `V`. -/
def trivialMod (g : LieAlg) (V : QSpace) : LieMod g where
  V := V
  act _ _ := V.zero
  act_add_left _ _ _ := (V.add_zero V.zero).symm
  act_smul_left c _ _ :=
    have h0 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
      rw [← V.smul_add, V.add_zero]
    have h1 := congrArg (fun z => V.add z (V.neg (V.smul c V.zero))) h0
    have h2 : V.smul c V.zero = V.zero := by
      rw [V.add_assoc, V.add_neg, V.add_zero] at h1
      exact h1
    h2.symm
  act_add_right _ _ _ := (V.add_zero V.zero).symm
  act_smul_right _ c _ :=
    have h0 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
      rw [← V.smul_add, V.add_zero]
    have h1 := congrArg (fun z => V.add z (V.neg (V.smul c V.zero))) h0
    have h2 : V.smul c V.zero = V.zero := by
      rw [V.add_assoc, V.add_neg, V.add_zero] at h1
      exact h1
    h2.symm
  act_bracket _ _ _ := (V.add_neg V.zero).symm

/-- Normalized trace form `κ(u, v) = u_e v_f + u_f v_e + 2 u_h v_h` on `sl_2(ℚ)`. -/
def sl2TraceForm (u v : ℚ × ℚ × ℚ) : ℚ :=
  u.1 * v.2.1 + u.2.1 * v.1 + 2 * (u.2.2 * v.2.2)

/-! ## 6. Main theorem -/

theorem main :
    -- (1) Chevalley-Eilenberg differential `d_CE : C^k → C^{k+1}` with `d_CE ∘ d_CE = 0` for all `k`
    (∀ (g : LieAlg) (M : LieMod g) (k : Nat) (ω : CECochain g M k),
      ∃ dω : CECochain g M (k + 1),
        (∀ xs, dω.toFun xs = ceDiffFun ω xs) ∧ IsCECocycle dω) ∧
    -- (2) Classical extension theory: `H²_CE(g, M)` classifies abelian extensions `0 → M → E → g → 0`
    (∀ (g : LieAlg) (M : LieMod g),
      (∀ E : AbelianLieExt g M,
        ∃ ω : CECochain g M 2,
          (∀ xs, ω.toFun xs = extCurvature E (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)) ∧
          IsCECocycle ω) ∧
      (∀ ω : CECochain g M 2, IsCECocycle ω →
        ∃ E : AbelianLieExt g M,
          ∀ xs : Fin 2 → g.V.Carrier,
            extCurvature E (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) = ω.toFun xs) ∧
      (∀ (E₁ E₂ : AbelianLieExt g M) (ω₁ ω₂ : CECochain g M 2),
        (∀ xs, ω₁.toFun xs = extCurvature E₁ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)) →
        (∀ xs, ω₂.toFun xs = extCurvature E₂ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)) →
        (Nonempty (AbelianLieExtEquiv E₁ E₂) ↔ Cohomologous ω₁ ω₂))) ∧
    -- (3) Higher Lie `n`-algebras: for every `n ≥ 2`, `H^{n+1}_CE(g, M)` classifies skeletal
    --     2-stage Lie `n`-algebras on `(g, M)`
    (∀ (g : LieAlg) (M : LieMod g) (n : Nat), n ≥ 2 →
      (∀ L : SkeletalLieNAlg g M n, Nonempty (LieNAlgIso L L)) ∧
      (∀ L₁ L₂ : SkeletalLieNAlg g M n,
        Nonempty (LieNAlgIso L₁ L₂) → Nonempty (LieNAlgIso L₂ L₁)) ∧
      (∀ L₁ L₂ L₃ : SkeletalLieNAlg g M n,
        Nonempty (LieNAlgIso L₁ L₂) → Nonempty (LieNAlgIso L₂ L₃) → Nonempty (LieNAlgIso L₁ L₃)) ∧
      (∀ ω : CECochain g M (n + 1), IsCECocycle ω →
        ∃ L : SkeletalLieNAlg g M n, L.bracket = ω) ∧
      (∀ L₁ L₂ : SkeletalLieNAlg g M n,
        Nonempty (LieNAlgIso L₁ L₂) ↔ Cohomologous L₁.bracket L₂.bracket)) ∧
    -- (4) Crossed module 2-fold extensions `0 → M → H → E → g → 0` induce canonical classes
    --     in `H³_CE(g, M)` (and skeletal Lie 2-algebras), independent of the choice of lift `r`
    (∀ (g : LieAlg) (M : LieMod g) (C : CrossedModuleExt g M),
      (∃ L : SkeletalLieNAlg g M 2,
        ∀ xs : Fin 3 → g.V.Carrier,
          C.iota.toFun (L.bracket.toFun xs) =
            cmTripleInH C C.lift (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)) ∧
      (∀ (r₁ r₂ : QLin C.E.V C.H.V) (L₁ L₂ : SkeletalLieNAlg g M 2),
        (∀ e, C.pi.toLin.toFun e = g.V.zero → C.del.toLin.toFun (r₁.toFun e) = e) →
        (∀ e, C.pi.toLin.toFun e = g.V.zero → C.del.toLin.toFun (r₂.toFun e) = e) →
        (∀ xs, C.iota.toFun (L₁.bracket.toFun xs) =
          cmTripleInH C r₁ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)) →
        (∀ xs, C.iota.toFun (L₂.bracket.toFun xs) =
          cmTripleInH C r₂ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)) →
        Nonempty (LieNAlgIso L₁ L₂))) ∧
    -- (5) & (6) Non-trivial witness (`string(sl_2)` with `H³_CE(sl_2(ℚ), ℚ) ≠ 0`) and
    --     obstruction for general multi-stage skeletal Lie 3-algebras (`H⁴_CE(sl_2(ℚ), 0) = 0`)
    (∃ (h_add : ∀ x y z, sl2Bracket (rat3Space.add x y) z =
          rat3Space.add (sl2Bracket x z) (sl2Bracket y z))
       (h_add_r : ∀ x y z, sl2Bracket x (rat3Space.add y z) =
          rat3Space.add (sl2Bracket x y) (sl2Bracket x z))
       (h_smul : ∀ c x y, sl2Bracket (rat3Space.smul c x) y =
          rat3Space.smul c (sl2Bracket x y))
       (h_self : ∀ x, sl2Bracket x x = rat3Space.zero)
       (h_jac : ∀ x y z,
          rat3Space.add (rat3Space.add (sl2Bracket x (sl2Bracket y z))
            (sl2Bracket y (sl2Bracket z x))) (sl2Bracket z (sl2Bracket x y)) =
          rat3Space.zero),
      let sl2 : LieAlg := {
        V := rat3Space
        bracket := sl2Bracket
        bracket_add_left := h_add
        bracket_add_right := h_add_r
        bracket_smul_left := h_smul
        bracket_self := h_self
        jacobi := h_jac
      }
      (∃ L : SkeletalLieNAlg sl2 (trivialMod sl2 ratSpace) 2,
        (∀ xs : Fin 3 → ℚ × ℚ × ℚ,
          L.bracket.toFun xs =
            sl2TraceForm (sl2Bracket (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩))
              (xs ⟨2, by decide⟩)) ∧
        ¬ Cohomologous L.bracket (zeroCochain sl2 (trivialMod sl2 ratSpace) 3)) ∧
      (∀ ω : CECochain sl2 (trivialMod sl2 zeroSpace) 4,
        Cohomologous ω (zeroCochain sl2 (trivialMod sl2 zeroSpace) 4)) ∧
      (∃ L₁ L₂ : GeneralSkeletalLie3Alg sl2 (trivialMod sl2 ratSpace) (trivialMod sl2 zeroSpace),
        ¬ Nonempty (GeneralLie3Iso L₁ L₂))) := by
  sorry

end OMA.S_mo_360643
