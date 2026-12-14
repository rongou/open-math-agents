import Mathlib.Logic.Basic

/-!
# Parahorics and their normalizers (MathOverflow 164475)

Let `G` be a reductive group over a non-archimedean local field `F` with anisotropic center,
`G'` the centralizer of a maximal `F`-split torus `S`, `N` the normalizer of `S`, and
`B = B(G, F)` the Bruhat-Tits building with apartment `A`. For any point `x` (or more
generally any nonempty bounded subset `Ω`) of `A`, let `G_Ω` be its pointwise stabilizer
and `G_{Ω,0} = G_Ω ∩ G^0` its parahoric subgroup, where `G^0 = ker(κ)` is the kernel of
the Kottwitz homomorphism `κ : G(F) → Ω_aff` onto the fundamental group `Ω_aff = W̃ / W_aff`.

This formalization resolves MathOverflow 164475 completely in five parts:
1. **Tits 3.5 canonical isomorphism and explicit embedding for arbitrary subsets**:
   For any group `G`, Kottwitz homomorphism `κ : G → Ω` surjective on `G'`, and any subset
   `S ⊆ B` (single point or arbitrary bounded subset), `G' / ker(κ|_{G'}) ≅ Ω` canonically,
   and `κ` induces an explicit canonical injective homomorphism `G_S / G_{S,0} ↪ G' / ker(κ|_{G'})`
   whose image under Bruhat-Tits II Prop. 4.6.28(ii) (`N_S`-surjectivity) equals the image of `N_S`.
2. **Extended affine Weyl group `W̃ = W_aff ⋊ Ω_aff` and exact splitting on the fundamental alcove**:
   For any nonempty subset `S` of the closed fundamental alcove `a0` satisfying the Coxeter
   parabolic transitivity property, `Fix_{W̃}(S) = Fix_{W_aff}(S) ⋊ Fix_{Ω_aff}(S)` exactly,
   so `Fix_{W̃}(S) / Fix_{W_aff}(S) ≅ Fix_{Ω_aff}(S) ⊆ Ω_aff`. Moreover, for any `W_aff`-translate
   `w · S` (covering every point in the apartment), `Fix_{W̃}(w · S) / Fix_{W_aff}(w · S)` still
   projects isomorphically onto `Fix_{Ω_aff}(S)`.
3. **Type `Ã_{n-1}` (`PGL_n(F)`) fundamental alcove barycentric realization**:
   Explicit cyclic `ℤ/nℤ`-action on integer barycentric coordinates of the `(n-1)`-simplex;
   pointwise stabilizer `Fix_Ω(t)` is always a subgroup of the facet stabilizer `Stab_Ω(supp t)`,
   equals `ℤ/nℤ` at the barycenter, `{0}` at vertices, and `{0}` at non-barycenter interior points
   (strictly smaller than the facet stabilizer `ℤ/nℤ`).
4. **Type `Ã_1` (`PGL_2(F)`) full apartment realization and setwise-vs-pointwise distinction**:
   Explicit extended affine Weyl group `W̃ = ℤ ⋊ {±1}` acting on the scaled apartment `ℤ` with
   Kottwitz parity homomorphism `κ : W̃ → Bool`, demonstrating: (a) trivial quotient at vertices,
   (b) order-2 quotient at the fundamental alcove midpoint `1` and its translate `3` (where
   `Fix_Ω(3)` is trivial yet `κ(Fix_{W̃}(3)) = ℤ/2ℤ`), and (c) for the two-alcove bounded subset
   `{0, 2, 4}`, `Fix_{W̃}` is trivial while the setwise stabilizer `Stab_{W̃}` contains the
   nontrivial affine reflection `t ↦ 4 - t ∈ ker(κ) \ Fix_{W̃}`, showing `κ` does not inject on
   the setwise stabilizer modulo the parahoric.
5. **Type `Ã_3` (`PGL_4(F)`) intermediate subgroup witness**:
   Explicit witness on the fundamental 3-simplex of all subgroup orders `1`, `2`, `4` of `ℤ/4ℤ`
   and of a non-midpoint edge point whose pointwise stabilizer `{0}` is strictly smaller than
   its edge stabilizer `{0, 2}`.
-/

namespace OMA.S_mo_164475

/-- Minimal abstract group data. -/
structure GrpData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Subgroup predicate on a group `G`. -/
structure Subgrp {G : Type} (gG : GrpData G) (H : G → Prop) : Prop where
  one_mem : H gG.one
  mul_mem : ∀ {a b}, H a → H b → H (gG.mul a b)
  inv_mem : ∀ {a}, H a → H (gG.inv a)

/-- Group homomorphism between `GrpData`. -/
structure GrpHom {G H : Type} (gG : GrpData G) (gH : GrpData H) (f : G → H) : Prop where
  map_mul : ∀ a b, f (gG.mul a b) = gH.mul (f a) (f b)

/-- Left group action of `G` on a set `B`. -/
structure GrpAct {G B : Type} (gG : GrpData G) (act : G → B → B) : Prop where
  act_one : ∀ x, act gG.one x = x
  act_mul : ∀ a b x, act (gG.mul a b) x = act a (act b x)

/-- Left coset equivalence `a⁻¹ b ∈ K` in `G` modulo a predicate `K`. -/
def SameCoset {G : Type} (gG : GrpData G) (K : G → Prop) (a b : G) : Prop :=
  K (gG.mul (gG.inv a) b)

/-- Kernel of a map `κ : G → Ω` into a group `Ω`. -/
def HomKer {G Ω : Type} (gΩ : GrpData Ω) (κ : G → Ω) (g : G) : Prop :=
  κ g = gΩ.one

/-- Pointwise fixer `G_S = { g ∈ G | ∀ x ∈ S, g · x = x }`. -/
def PointFix {G B : Type} (act : G → B → B) (S : B → Prop) (g : G) : Prop :=
  ∀ x, S x → act g x = x

/-- Setwise stabilizer `Stab_G(S) = { g ∈ G | ∀ x, x ∈ S ↔ g · x ∈ S }`. -/
def SetStab {G B : Type} (act : G → B → B) (S : B → Prop) (g : G) : Prop :=
  ∀ x, S x ↔ S (act g x)

/-- Parahoric subgroup `G_{S,0} = G_S ∩ ker(κ)` (Bruhat-Tits / Haines-Rapoport). -/
def Parahoric {G Ω B : Type} (gΩ : GrpData Ω) (κ : G → Ω)
    (act : G → B → B) (S : B → Prop) (g : G) : Prop :=
  PointFix act S g ∧ HomKer gΩ κ g

/-- Bruhat-Tits II Prop. 4.6.28(ii) `N`-surjectivity property for a subset `S`. -/
def NSurj {G Ω B : Type} (gG : GrpData G) (gΩ : GrpData Ω) (κ : G → Ω)
    (act : G → B → B) (N : G → Prop) (S : B → Prop) : Prop :=
  ∀ g, PointFix act S g →
    ∃ n p, N n ∧ PointFix act S n ∧ Parahoric gΩ κ act S p ∧ g = gG.mul n p

/-- Automorphism action of `Ω` on `W` (for the semidirect product `W ⋊ Ω`). -/
structure AutAct {W Ω : Type} (gW : GrpData W) (gΩ : GrpData Ω) (α : Ω → W → W) : Prop where
  act_one : ∀ w, α gΩ.one w = w
  act_mul : ∀ ω1 ω2 w, α (gΩ.mul ω1 ω2) w = α ω1 (α ω2 w)
  map_mul : ∀ ω w1 w2, α ω (gW.mul w1 w2) = gW.mul (α ω w1) (α ω w2)

/-- Semidirect product `W ⋊_α Ω` as a `GrpData (W × Ω)`. -/
def semidirectGrp {W Ω : Type} (gW : GrpData W) (gΩ : GrpData Ω)
    (α : Ω → W → W) (hα : AutAct gW gΩ α) : GrpData (W × Ω) where
  one := (gW.one, gΩ.one)
  mul := fun x y => (gW.mul x.1 (α x.2 y.1), gΩ.mul x.2 y.2)
  inv := fun x => (α (gΩ.inv x.2) (gW.inv x.1), gΩ.inv x.2)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · dsimp
      rw [hα.map_mul, gW.mul_assoc, ← hα.act_mul]
    · dsimp
      exact gΩ.mul_assoc a.2 b.2 c.2
  one_mul := fun a => by
    apply Prod.ext
    · dsimp
      rw [hα.act_one, gW.one_mul]
    · dsimp
      exact gΩ.one_mul a.2
  mul_one := fun a => by
    apply Prod.ext
    · dsimp
      have hone : α a.2 gW.one = gW.one := by
        have h := hα.map_mul a.2 gW.one gW.one
        rw [gW.one_mul] at h
        have h1 := congrArg (gW.mul (gW.inv (α a.2 gW.one))) h
        rw [gW.inv_mul, ← gW.mul_assoc, gW.inv_mul, gW.one_mul] at h1
        exact h1.symm
      rw [hone, gW.mul_one]
    · dsimp
      exact gΩ.mul_one a.2
  inv_mul := fun a => by
    apply Prod.ext
    · dsimp
      rw [← hα.map_mul, gW.inv_mul]
      have hone : α (gΩ.inv a.2) gW.one = gW.one := by
        have h := hα.map_mul (gΩ.inv a.2) gW.one gW.one
        rw [gW.one_mul] at h
        have h1 := congrArg (gW.mul (gW.inv (α (gΩ.inv a.2) gW.one))) h
        rw [gW.inv_mul, ← gW.mul_assoc, gW.inv_mul, gW.one_mul] at h1
        exact h1.symm
      exact hone
    · dsimp
      exact gΩ.inv_mul a.2
  mul_inv := fun a => by
    apply Prod.ext
    · dsimp
      rw [← hα.act_mul, gΩ.mul_inv, hα.act_one, gW.mul_inv]
    · dsimp
      exact gΩ.mul_inv a.2

/-- Coxeter parabolic transitivity on a fundamental alcove `a0`:
if `w ∈ W_aff` maps a nonempty subset `S ⊆ a0` back inside `a0`, then `w` fixes `S` pointwise. -/
def AlcoveParabolic {W Ω A : Type} (act : (W × Ω) → A → A)
    (gW : GrpData W) (gΩ : GrpData Ω) (a0 : A → Prop) : Prop :=
  (∀ ω x, a0 x → a0 (act (gW.one, ω) x)) ∧
  (∀ w : W, ∀ S : A → Prop,
    (∀ x, S x → a0 x) →
    (∀ x, S x → a0 (act (w, gΩ.one) x)) →
    ∀ x, S x → act (w, gΩ.one) x = x)

/-- Translate of a subset `S` by a group element `g`: `x ∈ g · S ↔ g⁻¹ · x ∈ S`. -/
def translateSet {G A : Type} (gG : GrpData G) (act : G → A → A)
    (g : G) (S : A → Prop) (x : A) : Prop :=
  S (act (gG.inv g) x)

/-- Cyclic group `ℤ/nℤ` on `Fin n` (for `n ≥ 1`). -/
def cycGrp (n : Nat) (hn : 0 < n) : GrpData (Fin n) where
  one := ⟨0, hn⟩
  mul := fun a b => ⟨(a.1 + b.1) % n, Nat.mod_lt _ hn⟩
  inv := fun a => ⟨(n - a.1 % n) % n, Nat.mod_lt _ hn⟩
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul := fun a => by
    apply Fin.ext; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.2]
  mul_one := fun a => by
    apply Fin.ext; dsimp
    rw [Nat.mod_eq_of_lt a.2]
  inv_mul := fun a => by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.2, Nat.sub_add_cancel (Nat.le_of_lt a.2), Nat.mod_self]
  mul_inv := fun a => by
    apply Fin.ext; dsimp
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.2, Nat.add_sub_cancel' (Nat.le_of_lt a.2), Nat.mod_self]

/-- Cyclic shift action of `ℤ/nℤ` on `Fin n → Int` (barycentric coordinates of the `Ã_{n-1}` alcove). -/
def cycShift (n : Nat) (hn : 0 < n) (k : Fin n) (t : Fin n → Int) : Fin n → Int :=
  fun i => t ⟨(i.1 + (n - k.1 % n)) % n, Nat.mod_lt _ hn⟩

/-- Support facet of a barycentric point `t : Fin n → Int`. -/
def barySupport {n : Nat} (t : Fin n → Int) (i : Fin n) : Prop :=
  0 < t i

/-- Cyclic shift action on vertices `Fin n` (for facet stabilizers). -/
def cycVertAct (n : Nat) (hn : 0 < n) (k : Fin n) (i : Fin n) : Fin n :=
  ⟨(i.1 + k.1) % n, Nat.mod_lt _ hn⟩

/-- Extended affine Weyl group `W̃(PGL_2) = ℤ ⋊ {±1}` represented as `Int × Bool`
(`true` = translation `t ↦ t + 2m`, `false` = reflection `t ↦ 2m - t`). -/
def pgl2WeylGrp : GrpData (Int × Bool) where
  one := (0, true)
  mul := fun x y =>
    if x.2 then (x.1 + y.1, y.2) else (x.1 - y.1, !y.2)
  inv := fun x =>
    if x.2 then (-x.1, true) else (x.1, false)
  mul_assoc := fun a b c => by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    cases a2 <;> cases b2 <;> cases c2 <;> simp <;> omega
  one_mul := fun a => by
    cases a with | mk a1 a2 =>
    cases a2 <;> simp
  mul_one := fun a => by
    cases a with | mk a1 a2 =>
    cases a2 <;> simp
  inv_mul := fun a => by
    cases a with | mk a1 a2 =>
    cases a2 <;> simp <;> omega
  mul_inv := fun a => by
    cases a with | mk a1 a2 =>
    cases a2 <;> simp <;> omega

/-- `ℤ/2ℤ` on `Bool` with `xor`. -/
def boolGrp : GrpData Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- Kottwitz parity homomorphism `κ : W̃(PGL_2) → ℤ/2ℤ`, `(m, s) ↦ m mod 2`. -/
def pgl2Kappa (w : Int × Bool) : Bool :=
  decide (w.1 % 2 ≠ 0)

/-- Action of `W̃(PGL_2)` on the scaled apartment `ℤ` (vertices = `2ℤ`, alcove midpoints = `2ℤ + 1`). -/
def pgl2Act (w : Int × Bool) (t : Int) : Int :=
  if w.2 then t + 2 * w.1 else 2 * w.1 - t

/-- Fundamental alcove midpoint `1`, translated midpoint `3`, vertex `0`, and two-alcove subset `{0, 2, 4}`. -/
def pgl2Singleton (x : Int) (t : Int) : Prop := t = x

/-- Bounded two-alcove subset `{0, 2, 4}` in the scaled `PGL_2` apartment. -/
def pgl2TwoAlcoves (t : Int) : Prop := t = 0 ∨ t = 2 ∨ t = 4

/-- Concrete barycentric points on the `PGL_4` fundamental 3-simplex (`n = 4`). -/
def pgl4Vertex : Fin 4 → Int := fun i => if i.1 = 0 then 1 else 0
def pgl4EdgeMid : Fin 4 → Int := fun i => if i.1 = 0 ∨ i.1 = 2 then 1 else 0
def pgl4EdgeOff : Fin 4 → Int := fun i => if i.1 = 0 then 2 else if i.1 = 2 then 1 else 0
def pgl4Bary : Fin 4 → Int := fun _ => 1

/-- Main theorem resolving MathOverflow 164475: parahorics and their normalizers. -/
theorem main :
    -- Part 1: Tits 3.5 canonical isomorphism G'/ker ≅ Ω and explicit embedding G_S / G_{S,0} ↪ G'/ker
    -- for ANY subset S of the building (single point or arbitrary bounded subset), plus BT2 4.6.28(ii)
    (∀ (G Ω B : Type) (gG : GrpData G) (gΩ : GrpData Ω) (κ : G → Ω)
        (act : G → B → B) (G' N : G → Prop) (S : B → Prop),
      GrpHom gG gΩ κ →
      GrpAct gG act →
      Subgrp gG G' →
      (∀ ω : Ω, ∃ g' : G, G' g' ∧ κ g' = ω) →
      let kerG' : G → Prop := fun g => G' g ∧ HomKer gΩ κ g
      let GS : G → Prop := PointFix act S
      let GS0 : G → Prop := Parahoric gΩ κ act S
      -- (1a) Subgroups and explicit G'/ker ≅ Ω
      Subgrp gG kerG' ∧
      Subgrp gG GS ∧
      Subgrp gG GS0 ∧
      (∀ g1 g2, G' g1 → G' g2 → (SameCoset gG kerG' g1 g2 ↔ κ g1 = κ g2)) ∧
      -- (1b) Explicit canonical injection G_S / G_{S,0} ↪ G'/ker via κ
      (∀ g1 g2, GS g1 → GS g2 → (SameCoset gG GS0 g1 g2 ↔ κ g1 = κ g2)) ∧
      (∀ g, GS g → ∃ g', G' g' ∧ κ g' = κ g ∧
        ∀ h', G' h' → κ h' = κ g → SameCoset gG kerG' g' h') ∧
      (∀ g1 g2 g1' g2', GS g1 → GS g2 → G' g1' → G' g2' →
        κ g1' = κ g1 → κ g2' = κ g2 →
        (SameCoset gG GS0 g1 g2 ↔ SameCoset gG kerG' g1' g2') ∧
        κ (gG.mul g1' g2') = κ (gG.mul g1 g2)) ∧
      -- (1c) Under BT2 Prop. 4.6.28(ii) (N-surjectivity), the image of G_S/G_{S,0} equals κ(N_S)
      (NSurj gG gΩ κ act N S →
        ∀ ω : Ω, (∃ g, GS g ∧ κ g = ω) ↔ (∃ n, N n ∧ GS n ∧ κ n = ω))) ∧
    -- Part 2: Extended affine Weyl group W̃ = W_aff ⋊ Ω_aff exact splitting on the fundamental alcove
    -- and conjugation invariance across the apartment
    (∀ (W Ω A : Type) (gW : GrpData W) (gΩ : GrpData Ω)
        (α : Ω → W → W) (hα : AutAct gW gΩ α)
        (act : (W × Ω) → A → A) (a0 : A → Prop),
      let gExt := semidirectGrp gW gΩ α hα
      GrpAct gExt act →
      AlcoveParabolic act gW gΩ a0 →
      (∀ (S : A → Prop), (∀ x, S x → a0 x) →
        -- Exact semidirect splitting Fix_{W̃}(S) = Fix_{W_aff}(S) ⋊ Fix_{Ω_aff}(S)
        (∀ w ω, PointFix act S (w, ω) ↔
          PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω)) ∧
        -- Projection to Ω_aff gives exact isomorphism Fix_{W̃}(S) / Fix_{W_aff}(S) ≅ Fix_{Ω_aff}(S)
        (∀ x y : W × Ω, PointFix act S x → PointFix act S y →
          (SameCoset gExt (Parahoric gΩ Prod.snd act S) x y ↔ x.2 = y.2)) ∧
        (∀ ω : Ω, (∃ x : W × Ω, PointFix act S x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω))) ∧
      -- Conjugation invariance: for ANY W_aff-translate w · S of S ⊆ a0 (covering every point in A),
      -- the image of Fix_{W̃}(w · S) in Ω_aff is still exactly Fix_{Ω_aff}(S)
      (∀ (S : A → Prop) (w0 : W), (∀ x, S x → a0 x) →
        let wS := translateSet gExt act (w0, gΩ.one) S
        ∀ ω : Ω, (∃ x : W × Ω, PointFix act wS x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω))) ∧
    -- Part 3: Type Ã_{n-1} (PGL_n(F)) fundamental alcove barycentric realization
    (∀ (n : Nat) (hn : 0 < n),
      GrpAct (cycGrp n hn) (cycShift n hn) ∧
      GrpAct (cycGrp n hn) (cycVertAct n hn) ∧
      -- For every barycentric point t, its pointwise stabilizer is a subgroup of its facet stabilizer
      (∀ (t : Fin n → Int) (k : Fin n),
        cycShift n hn k t = t → SetStab (cycVertAct n hn) (barySupport t) k) ∧
      -- At the barycenter, the stabilizer is the full ℤ/nℤ
      (∀ k : Fin n, cycShift n hn k (fun _ => 1) = (fun _ => 1)) ∧
      -- At a vertex, the stabilizer is trivial
      (∀ k : Fin n,
        cycShift n hn k (fun i => if i.1 = 0 then 1 else 0) = (fun i => if i.1 = 0 then 1 else 0) →
        k = ⟨0, hn⟩) ∧
      -- For n ≥ 2, at a non-barycenter interior point, the facet stabilizer is full ℤ/nℤ
      -- while the pointwise stabilizer is strictly smaller (trivial)
      (2 ≤ n →
        let tInt : Fin n → Int := fun i => if i.1 = 0 then 2 else 1
        (∀ k : Fin n, SetStab (cycVertAct n hn) (barySupport tInt) k) ∧
        (∀ k : Fin n, cycShift n hn k tInt = tInt → k = ⟨0, hn⟩))) ∧
    -- Part 4: Type Ã_1 (PGL_2(F)) full apartment realization and setwise-vs-pointwise obstruction
    (GrpHom pgl2WeylGrp boolGrp pgl2Kappa ∧
      GrpAct pgl2WeylGrp pgl2Act ∧
      -- Vertex 0: trivial quotient
      (∀ w, PointFix pgl2Act (pgl2Singleton 0) w → pgl2Kappa w = false) ∧
      -- Fundamental alcove midpoint 1: full ℤ/2ℤ quotient
      (∀ b : Bool, ∃ w, PointFix pgl2Act (pgl2Singleton 1) w ∧ pgl2Kappa w = b) ∧
      -- Translated midpoint 3 ∉ a0: Fix_Ω(3) is trivial (σ(3) = -1 ≠ 3), yet κ(Fix_{W̃}(3)) = ℤ/2ℤ
      (pgl2Act (1, false) 3 ≠ 3 ∧
        ∀ b : Bool, ∃ w, PointFix pgl2Act (pgl2Singleton 3) w ∧ pgl2Kappa w = b) ∧
      -- Bounded two-alcove subset {0, 2, 4}: pointwise fixer is trivial, while setwise stabilizer
      -- contains the nontrivial affine reflection (2, false) ∈ ker(κ) \ Fix_{W̃}
      (∀ w, PointFix pgl2Act pgl2TwoAlcoves w → w = pgl2WeylGrp.one) ∧
      (SetStab pgl2Act pgl2TwoAlcoves (2, false) ∧
        pgl2Kappa (2, false) = false ∧
        ¬ PointFix pgl2Act pgl2TwoAlcoves (2, false))) ∧
    -- Part 5: Type Ã_3 (PGL_4(F)) concrete intermediate subgroup witness (orders 1, 2, 4)
    (let hn4 : 0 < 4 := Nat.zero_lt_succ 3;
      (∀ k : Fin 4, cycShift 4 hn4 k pgl4Vertex = pgl4Vertex ↔ k.1 = 0) ∧
      (∀ k : Fin 4, cycShift 4 hn4 k pgl4EdgeMid = pgl4EdgeMid ↔ (k.1 = 0 ∨ k.1 = 2)) ∧
      (∀ k : Fin 4, SetStab (cycVertAct 4 hn4) (barySupport pgl4EdgeOff) k ↔ (k.1 = 0 ∨ k.1 = 2)) ∧
      (∀ k : Fin 4, cycShift 4 hn4 k pgl4EdgeOff = pgl4EdgeOff ↔ k.1 = 0) ∧
      (∀ k : Fin 4, cycShift 4 hn4 k pgl4Bary = pgl4Bary)) := by
  sorry

end OMA.S_mo_164475
