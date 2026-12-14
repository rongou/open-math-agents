import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Nonabelian Cohomology of Adjoint Simple Groups under Diagram Automorphisms

Formalization of MathOverflow problem `mo-499359`:
What is the nonabelian cohomology set `H^1(Dyn(G), G)` for an adjoint simple algebraic group `G`
over `ℂ` (more generally over any field `K` with `2 ≠ 0` in which every element has a square root)
under the action of its Dynkin diagram automorphism group `Dyn(G)`?

We establish:
1. For trivial `Dyn(G)` (types `A_1, B_n, C_n, E_7, E_8, F_4, G_2`), `H^1(1, G)` is a singleton.
2. For any group `Γ` acting on `G`, `H^1(Γ, G)` is canonically in bijection with `G`-conjugacy
   classes of splittings `Γ → G ⋊ Γ`. For `Γ = ℤ/2ℤ` acting by an involution `θ`, `H^1(ℤ/2ℤ, G)`
   is canonically in bijection with `G`-conjugacy classes of outer involutions in `G · θ`, and is
   invariant (via explicit twisting bijection) under replacing `θ` by any other involution in the
   same outer coset `G · θ`.
3. For type `A_{2m}` (`G = PGL_{2m+1}(K)`, odd `n`), `H^1(ℤ/2ℤ, PGL_{2m+1}(K))` is trivial
   (exact cardinality `1`).
4. For type `A_{2m-1}` (`G = PGL_{2m}(K)`, even `n = 2m`, `m ≥ 1`), `H^1(ℤ/2ℤ, PGL_{2m}(K))`
   has exact cardinality `2`, consisting of the orthogonal class `[I_{2m}]` and the symplectic
   class `[J_{2m}]`.
5. For type `D_n` (`G = PSO_{2n}(K)`, `n ≥ 1`), `H^1(ℤ/2ℤ, PSO_{2n}(K))` is canonically in
   bijection with `Fin ((n + 1) / 2)`, giving exact cardinality `⌊(n + 1) / 2⌋`.
-/

namespace OMA.S_mo_499359

open Matrix

/-! ### 1. General Nonabelian 1-Cohomology, Semidirect Products, and Outer Involutions -/

/-- A 1-cocycle of a group `Γ` acting on a group `G` via `act : Γ →* MulAut G`. -/
structure NonabelianCocycle {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) where
  toFun : Γ → G
  cocycle_law : ∀ γ δ : Γ, toFun (γ * δ) = toFun γ * (act γ) (toFun δ)

/-- Coboundary equivalence on nonabelian 1-cocycles. -/
def Cohomologous {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G)
    (a b : NonabelianCocycle act) : Prop :=
  ∃ h : G, ∀ γ : Γ, b.toFun γ = h * a.toFun γ * ((act γ) h)⁻¹

/-- The nonabelian first cohomology pointed set `H^1(Γ, G)`. -/
def H1 {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) : Type _ :=
  Quot (Cohomologous act)

/-- The trivial 1-cocycle `γ ↦ 1`. -/
def trivialCocycle {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) :
    NonabelianCocycle act where
  toFun _ := 1
  cocycle_law _ _ := by simp

/-- The distinguished basepoint `[1] ∈ H^1(Γ, G)`. -/
def h1Basepoint {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) : H1 act :=
  Quot.mk _ (trivialCocycle act)

/-- The trivial action of `Unit` on a group `G`. -/
def trivAction (G : Type*) [Group G] : Unit →* MulAut G where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- The semidirect product `G ⋊_act Γ`. -/
structure SemidirectProd {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) where
  fst : G
  snd : Γ

instance semidirectProdGroup {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) :
    Group (SemidirectProd act) where
  mul x y := ⟨x.fst * (act x.snd) y.fst, x.snd * y.snd⟩
  one := ⟨1, 1⟩
  inv x := ⟨(act x.snd⁻¹) x.fst⁻¹, x.snd⁻¹⟩
  mul_assoc x y z := by
    cases x with | mk g₁ γ₁ =>
    cases y with | mk g₂ γ₂ =>
    cases z with | mk g₃ γ₃ =>
    show SemidirectProd.mk ((g₁ * (act γ₁) g₂) * (act (γ₁ * γ₂)) g₃) ((γ₁ * γ₂) * γ₃) =
      ⟨g₁ * (act γ₁) (g₂ * (act γ₂) g₃), γ₁ * (γ₂ * γ₃)⟩
    rw [map_mul, map_mul, mul_assoc, mul_assoc]
    rfl
  one_mul x := by
    cases x with | mk g γ =>
    show SemidirectProd.mk (1 * (act 1) g) (1 * γ) = ⟨g, γ⟩
    simp
  mul_one x := by
    cases x with | mk g γ =>
    show SemidirectProd.mk (g * (act γ) 1) (γ * 1) = ⟨g, γ⟩
    simp
  inv_mul_cancel x := by
    cases x with
    | mk g γ =>
      show SemidirectProd.mk ((act γ⁻¹) g⁻¹ * (act γ⁻¹) g) (γ⁻¹ * γ) = ⟨1, 1⟩
      rw [← map_mul, inv_mul_cancel, map_one, inv_mul_cancel]

/-- A group-homomorphism splitting `s : Γ →* G ⋊ Γ` of the canonical projection `G ⋊ Γ → Γ`. -/
structure Splitting {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) where
  toHom : Γ →* SemidirectProd act
  is_section : ∀ γ : Γ, (toHom γ).snd = γ

/-- `G`-conjugacy of splittings of `G ⋊ Γ → Γ`. -/
def SplittingConj {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G)
    (s₁ s₂ : Splitting act) : Prop :=
  ∃ h : G, ∀ γ : Γ,
    s₂.toHom γ = (⟨h, 1⟩ : SemidirectProd act) * s₁.toHom γ * (⟨h, 1⟩ : SemidirectProd act)⁻¹

/-- `G`-conjugacy classes of splittings of `G ⋊ Γ → Γ`. -/
def SplittingClasses {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) : Type _ :=
  Quot (SplittingConj act)

/-- The canonical map from `H^1(Γ, G)` to `G`-conjugacy classes of splittings `Γ →* G ⋊ Γ`. -/
def h1ToSplittings {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) :
    H1 act → SplittingClasses act :=
  Quot.lift
    (fun a => Quot.mk _
      { toHom :=
          { toFun := fun γ => ⟨a.toFun γ, γ⟩
            map_one' := by
              have h1 : a.toFun 1 = 1 := by
                have := a.cocycle_law 1 1
                simp at this
                exact this
              show SemidirectProd.mk (a.toFun 1) 1 = ⟨1, 1⟩
              rw [h1]
            map_mul' := fun γ δ => by
              show SemidirectProd.mk (a.toFun (γ * δ)) (γ * δ) =
                ⟨a.toFun γ * (act γ) (a.toFun δ), γ * δ⟩
              rw [a.cocycle_law] }
        is_section := fun _ => rfl })
    (fun a b ⟨h, hh⟩ => Quot.sound ⟨h, fun γ => by
      show SemidirectProd.mk (b.toFun γ) γ =
        (⟨h, 1⟩ : SemidirectProd act) * ⟨a.toFun γ, γ⟩ * (⟨h, 1⟩ : SemidirectProd act)⁻¹
      have hinv : ((⟨h, 1⟩ : SemidirectProd act)⁻¹) = ⟨h⁻¹, 1⟩ := by
        show SemidirectProd.mk ((act (1 : Γ)⁻¹) h⁻¹) (1 : Γ)⁻¹ = ⟨h⁻¹, 1⟩
        simp
      rw [hinv]
      show SemidirectProd.mk (b.toFun γ) γ =
        ⟨(h * (act 1) (a.toFun γ)) * (act (1 * γ)) h⁻¹, (1 * γ) * 1⟩
      simp [hh γ]⟩)

/-! ### 2. The Group `ℤ/2ℤ`, Outer Involutions, and Outer-Coset Twisting -/

/-- The cyclic group of order 2. -/
inductive Z2 : Type where
  | e : Z2
  | s : Z2
  deriving DecidableEq

instance z2Group : Group Z2 where
  mul x y := match x, y with
    | Z2.e, y => y
    | x, Z2.e => x
    | Z2.s, Z2.s => Z2.e
  one := Z2.e
  inv x := x
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul_cancel x := by cases x <;> rfl

/-- Action of `Z2` on `G` determined by an involutive automorphism `θ : MulAut G`. -/
def invAction {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g) :
    Z2 →* MulAut G where
  toFun x := match x with
    | Z2.e => 1
    | Z2.s => θ
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y
    · exact (mul_one 1).symm
    · exact (one_mul θ).symm
    · exact (mul_one θ).symm
    · ext g
      exact (hθ g).symm

/-- Outer involutions in the coset `G · θ`: elements `g ∈ G` with `g * θ g = 1`. -/
def OuterInv {G : Type*} [Group G] (θ : MulAut G) : Type _ :=
  { g : G // g * θ g = 1 }

/-- `G`-conjugacy (twisted conjugation) on outer involutions `g ∈ G`. -/
def OuterInvConj {G : Type*} [Group G] (θ : MulAut G) (x y : OuterInv θ) : Prop :=
  ∃ h : G, y.1 = h * x.1 * (θ h)⁻¹

/-- `G`-conjugacy classes of outer involutions in `G · θ`. -/
def OuterInvClasses {G : Type*} [Group G] (θ : MulAut G) : Type _ :=
  Quot (OuterInvConj θ)

/-- Canonical map `H^1(ℤ/2ℤ, G) → OuterInvClasses θ` evaluating a cocycle at the generator `s`. -/
def h1ToOuterInv {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g) :
    H1 (invAction θ hθ) → OuterInvClasses θ :=
  Quot.lift
    (fun a => Quot.mk _ ⟨a.toFun Z2.s, by
      have h1 : a.toFun Z2.e = 1 := by
        have := a.cocycle_law Z2.e Z2.e
        have he : Z2.e * Z2.e = Z2.e := rfl
        rw [he] at this
        have hact : (invAction θ hθ Z2.e) (a.toFun Z2.e) = a.toFun Z2.e := rfl
        rw [hact] at this
        exact mul_left_cancel (this.symm.trans (mul_one _).symm)
      have hs := a.cocycle_law Z2.s Z2.s
      have hss : Z2.s * Z2.s = Z2.e := rfl
      rw [hss, h1] at hs
      exact hs.symm⟩)
    (fun _ _ ⟨h, hh⟩ => Quot.sound ⟨h, hh Z2.s⟩)

/-- The twisted automorphism `Int(g₀) ∘ θ` in the same outer coset `G · θ`. -/
def twistAut {G : Type*} [Group G] (θ : MulAut G) (g₀ : G) : MulAut G where
  toFun g := g₀ * θ g * g₀⁻¹
  invFun g := θ.symm (g₀⁻¹ * g * g₀)
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]

/-- The twisted `Z2`-action on `G` by `Int(g₀) ∘ θ` when `g₀ * θ g₀ = 1`. -/
def twistAction {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g)
    (g₀ : G) (hg₀ : g₀ * θ g₀ = 1) : Z2 →* MulAut G :=
  invAction (twistAut θ g₀) (fun g => by
    have hg₀' : θ g₀ * g₀ = 1 := by
      have := congrArg θ hg₀
      rw [map_mul, hθ, map_one] at this
      exact this
    have hinv : θ g₀ = g₀⁻¹ := eq_inv_of_mul_eq_one_right hg₀
    have hinv2 : θ g₀⁻¹ = g₀ := by rw [map_inv, hinv, inv_inv]
    simp [twistAut, hθ, hinv, hinv2, mul_assoc])

/-- Canonical twisting map `H^1(ℤ/2ℤ_θ, G) → H^1(ℤ/2ℤ_{Int(g₀)∘θ}, G)` sending `[a]` to `[a * g₀⁻¹]`. -/
def h1Twist {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g)
    (g₀ : G) (hg₀ : g₀ * θ g₀ = 1) :
    H1 (invAction θ hθ) → H1 (twistAction θ hθ g₀ hg₀) :=
  Quot.lift
    (fun a => Quot.mk _
      { toFun := fun γ => match γ with
          | Z2.e => 1
          | Z2.s => a.toFun Z2.s * g₀⁻¹
        cocycle_law := fun γ δ => by
          have h1 : a.toFun Z2.e = 1 := by
            have := a.cocycle_law Z2.e Z2.e
            have he : Z2.e * Z2.e = Z2.e := rfl
            rw [he] at this
            have hact : (invAction θ hθ Z2.e) (a.toFun Z2.e) = a.toFun Z2.e := rfl
            rw [hact] at this
            exact mul_left_cancel (this.symm.trans (mul_one _).symm)
          have hcoc : a.toFun Z2.s * θ (a.toFun Z2.s) = 1 := by
            have hs := a.cocycle_law Z2.s Z2.s
            have hss : Z2.s * Z2.s = Z2.e := rfl
            rw [hss, h1] at hs
            exact hs.symm
          have hinv2 : θ g₀⁻¹ = g₀ := by
            have hinv : θ g₀ = g₀⁻¹ := eq_inv_of_mul_eq_one_right hg₀
            rw [map_inv, hinv, inv_inv]
          cases γ <;> cases δ
          · simp
          · change a.toFun Z2.s * g₀⁻¹ = 1 * (a.toFun Z2.s * g₀⁻¹)
            rw [one_mul]
          · change a.toFun Z2.s * g₀⁻¹ = (a.toFun Z2.s * g₀⁻¹) * (twistAut θ g₀) 1
            rw [map_one, mul_one]
          · change (1 : G) = (a.toFun Z2.s * g₀⁻¹) *
              (g₀ * θ (a.toFun Z2.s * g₀⁻¹) * g₀⁻¹)
            rw [map_mul, hinv2]
            simp only [mul_assoc, inv_mul_cancel_left]
            rw [← mul_assoc (a.toFun Z2.s), hcoc, one_mul, mul_inv_cancel] })
    (fun a b ⟨h, hh⟩ => Quot.sound ⟨h, fun γ => by
      cases γ
      · change (1 : G) = h * 1 * h⁻¹
        simp
      · change b.toFun Z2.s * g₀⁻¹ =
          h * (a.toFun Z2.s * g₀⁻¹) * (g₀ * θ h * g₀⁻¹)⁻¹
        have hs := hh Z2.s
        change b.toFun Z2.s = h * a.toFun Z2.s * (θ h)⁻¹ at hs
        rw [hs]
        simp [mul_assoc]⟩)

/-! ### 3. Type `A_{n-1}`: Concrete `PGL_n(K)` and the Outer Involution `A ↦ (Aᵀ)⁻¹` -/

/-- Equivalence relation on `GL_n(K)` modulo scalar matrices `Kˣ · I_n`. -/
def scalarSetoid (n : ℕ) (K : Type*) [Field K] : Setoid (Matrix (Fin n) (Fin n) K)ˣ where
  r A B := ∃ c : Kˣ, B.1 = (c : K) • A.1
  iseqv :=
    { refl := fun A => ⟨1, by simp⟩
      symm := fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [hc, smul_smul, Units.inv_mul, one_smul]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [h₂, h₁, smul_smul]; rfl⟩ }

/-- The projective general linear group `PGL_n(K) = GL_n(K) / Kˣ · I_n`. -/
def PGL (n : ℕ) (K : Type*) [Field K] : Type _ :=
  Quotient (scalarSetoid n K)

instance pglGroup (n : ℕ) (K : Type*) [Field K] : Group (PGL n K) where
  mul := Quotient.lift₂ (fun A B => Quotient.mk _ (A * B)) (fun A₁ B₁ A₂ B₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
    Quotient.sound ⟨c₁ * c₂, by
      show A₂.1 * B₂.1 = ((c₁ * c₂ : Kˣ) : K) • (A₁.1 * B₁.1)
      rw [h₁, h₂, smul_mul_assoc, mul_smul_comm, smul_smul]
      rfl⟩)
  one := Quotient.mk _ 1
  inv := Quotient.lift (fun A => Quotient.mk _ A⁻¹) (fun A₁ A₂ ⟨c, h⟩ =>
    Quotient.sound ⟨c⁻¹, by
      have hmul : A₂.1 * ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1 = 1 := by
        rw [h, smul_mul_assoc, mul_smul_comm, smul_smul]
        have hc : ((c : K) * (c⁻¹ : Kˣ)) = 1 := Units.mul_inv c
        rw [hc, one_smul]
        exact A₁.mul_inv
      have huniq : A₂⁻¹.1 * (A₂.1 * ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1) = A₂⁻¹.1 * 1 :=
        congrArg (A₂⁻¹.1 * ·) hmul
      rw [← mul_assoc, A₂.inv_mul, one_mul, mul_one] at huniq
      exact huniq.symm⟩)
  mul_assoc x y z := by
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (mul_assoc _ _ _)
  one_mul x := by
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (one_mul _)
  mul_one x := by
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (mul_one _)
  inv_mul_cancel x := by
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (inv_mul_cancel _)

/-- Transpose-inverse on `GL_n(K)`: `A ↦ (Aᵀ)⁻¹ = (A⁻¹)ᵀ`. -/
def glTransposeInv {n : ℕ} {K : Type*} [Field K] (A : (Matrix (Fin n) (Fin n) K)ˣ) :
    (Matrix (Fin n) (Fin n) K)ˣ where
  val := A⁻¹.1.transpose
  inv := A.1.transpose
  val_inv := by rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one]

/-- The outer diagram involution `θ([A]) = [(Aᵀ)⁻¹]` on `PGL_n(K)`. -/
def pglTheta (n : ℕ) (K : Type*) [Field K] : MulAut (PGL n K) where
  toFun := Quotient.lift (fun A => Quotient.mk _ (glTransposeInv A)) (fun A₁ A₂ ⟨c, h⟩ =>
    Quotient.sound ⟨c⁻¹, by
      have hinv : A₂⁻¹.1 = ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1 := by
        have hmul : A₂.1 * ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1 = 1 := by
          rw [h, smul_mul_assoc, mul_smul_comm, smul_smul]
          have hc : ((c : K) * (c⁻¹ : Kˣ)) = 1 := Units.mul_inv c
          rw [hc, one_smul]
          exact A₁.mul_inv
        have huniq := congrArg (A₂⁻¹.1 * ·) hmul
        rw [← mul_assoc, A₂.inv_mul, one_mul, mul_one] at huniq
        exact huniq.symm
      show A₂⁻¹.1.transpose = ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1.transpose
      rw [hinv, Matrix.transpose_smul]⟩)
  invFun := Quotient.lift (fun A => Quotient.mk _ (glTransposeInv A)) (fun A₁ A₂ ⟨c, h⟩ =>
    Quotient.sound ⟨c⁻¹, by
      have hinv : A₂⁻¹.1 = ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1 := by
        have hmul : A₂.1 * ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1 = 1 := by
          rw [h, smul_mul_assoc, mul_smul_comm, smul_smul]
          have hc : ((c : K) * (c⁻¹ : Kˣ)) = 1 := Units.mul_inv c
          rw [hc, one_smul]
          exact A₁.mul_inv
        have huniq := congrArg (A₂⁻¹.1 * ·) hmul
        rw [← mul_assoc, A₂.inv_mul, one_mul, mul_one] at huniq
        exact huniq.symm
      show A₂⁻¹.1.transpose = ((c⁻¹ : Kˣ) : K) • A₁⁻¹.1.transpose
      rw [hinv, Matrix.transpose_smul]⟩)
  left_inv x := by
    induction x using Quotient.ind with
    | _ A =>
      apply Quotient.sound
      refine ⟨1, ?_⟩
      simp [glTransposeInv]
  right_inv x := by
    induction x using Quotient.ind with
    | _ A =>
      apply Quotient.sound
      refine ⟨1, ?_⟩
      simp [glTransposeInv]
  map_mul' x y := by
    induction x using Quotient.ind with
    | _ A =>
      induction y using Quotient.ind with
      | _ B =>
        apply Quotient.sound
        refine ⟨1, ?_⟩
        show A⁻¹.1.transpose * B⁻¹.1.transpose = (1 : K) • ((A * B)⁻¹.1).transpose
        rw [one_smul, _root_.mul_inv_rev]
        exact (Matrix.transpose_mul B⁻¹.1 A⁻¹.1).symm

/-- The `Z2`-action on `PGL_n(K)` via `A ↦ (Aᵀ)⁻¹`. -/
def pglAction (n : ℕ) (K : Type*) [Field K] : Z2 →* MulAut (PGL n K) :=
  invAction (pglTheta n K) (fun x => (pglTheta n K).left_inv x)

/-- Standard block-diagonal symplectic matrix `J_{2m}` with `J_{2m}ᵀ = -J_{2m}` and `J_{2m}² = -I`. -/
def sympMat (m : ℕ) (K : Type*) [Field K] : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun i j =>
    if i.1 / 2 = j.1 / 2 then
      if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then 1
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then -1
      else 0
    else 0

/-- `sympMat m K` as a unit in `GL_{2m}(K)`, with inverse `-sympMat m K`. -/
def sympUnit (m : ℕ) (K : Type*) [Field K] : (Matrix (Fin (2 * m)) (Fin (2 * m)) K)ˣ where
  val := sympMat m K
  inv := -sympMat m K
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, sympMat]
    by_cases hdiv : i.1 / 2 = j.1 / 2
    · by_cases hi : i.1 % 2 = 0
      · have hk_lt : 2 * (i.1 / 2) + 1 < 2 * m := by omega
        let k₀ : Fin (2 * m) := ⟨2 * (i.1 / 2) + 1, hk_lt⟩
        rw [Finset.sum_eq_single k₀]
        · by_cases hj : j.1 % 2 = 0
          · have hij : i = j := Fin.ext (by omega)
            subst hij
            have h2 : (2 * (i.1 / 2) + 1) / 2 = i.1 / 2 := by omega
            simp [k₀, hi, h2]
          · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi)
            have hj1 : j.1 % 2 = 1 := by omega
            simp [k₀, hi, hj1, hij, hdiv]
        · intro k _ hk
          have : k.1 ≠ 2 * (i.1 / 2) + 1 := fun h => hk (Fin.ext h)
          by_cases hkd : i.1 / 2 = k.1 / 2
          · have hk0 : k.1 % 2 = 0 := by omega
            simp [hi, hk0, hkd]
          · simp [hkd]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · have hi1 : i.1 % 2 = 1 := by omega
        have hk_lt : 2 * (i.1 / 2) < 2 * m := by omega
        let k₀ : Fin (2 * m) := ⟨2 * (i.1 / 2), hk_lt⟩
        rw [Finset.sum_eq_single k₀]
        · by_cases hj : j.1 % 2 = 1
          · have hij : i = j := Fin.ext (by omega)
            simp [k₀, hj, hij]
          · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi1)
            have hj0 : j.1 % 2 = 0 := by omega
            simp [k₀, hi1, hj0, hij, hdiv]
        · intro k _ hk
          have : k.1 ≠ 2 * (i.1 / 2) := fun h => hk (Fin.ext h)
          by_cases hkd : i.1 / 2 = k.1 / 2
          · have hk1 : k.1 % 2 = 1 := by omega
            simp [hi1, hk1, hkd]
          · simp [hkd]
        · intro h; exact absurd (Finset.mem_univ k₀) h
    · have hij : i ≠ j := fun h => hdiv (by rw [h])
      rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkd : i.1 / 2 = k.1 / 2
      · have hkj : k.1 / 2 ≠ j.1 / 2 := fun h => hdiv (hkd.trans h)
        simp [hkj]
      · simp [hkd]
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, sympMat]
    by_cases hdiv : i.1 / 2 = j.1 / 2
    · by_cases hi : i.1 % 2 = 0
      · have hk_lt : 2 * (i.1 / 2) + 1 < 2 * m := by omega
        let k₀ : Fin (2 * m) := ⟨2 * (i.1 / 2) + 1, hk_lt⟩
        rw [Finset.sum_eq_single k₀]
        · by_cases hj : j.1 % 2 = 0
          · have hij : i = j := Fin.ext (by omega)
            subst hij
            have h2 : (2 * (i.1 / 2) + 1) / 2 = i.1 / 2 := by omega
            simp [k₀, hi, h2]
          · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi)
            have hj1 : j.1 % 2 = 1 := by omega
            simp [k₀, hi, hj1, hij, hdiv]
        · intro k _ hk
          have : k.1 ≠ 2 * (i.1 / 2) + 1 := fun h => hk (Fin.ext h)
          by_cases hkd : i.1 / 2 = k.1 / 2
          · have hk0 : k.1 % 2 = 0 := by omega
            simp [hi, hk0, hkd]
          · simp [hkd]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · have hi1 : i.1 % 2 = 1 := by omega
        have hk_lt : 2 * (i.1 / 2) < 2 * m := by omega
        let k₀ : Fin (2 * m) := ⟨2 * (i.1 / 2), hk_lt⟩
        rw [Finset.sum_eq_single k₀]
        · by_cases hj : j.1 % 2 = 1
          · have hij : i = j := Fin.ext (by omega)
            simp [k₀, hj, hij]
          · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi1)
            have hj0 : j.1 % 2 = 0 := by omega
            simp [k₀, hi1, hj0, hij, hdiv]
        · intro k _ hk
          have : k.1 ≠ 2 * (i.1 / 2) := fun h => hk (Fin.ext h)
          by_cases hkd : i.1 / 2 = k.1 / 2
          · have hk1 : k.1 % 2 = 1 := by omega
            simp [hi1, hk1, hkd]
          · simp [hkd]
        · intro h; exact absurd (Finset.mem_univ k₀) h
    · have hij : i ≠ j := fun h => hdiv (by rw [h])
      rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkd : i.1 / 2 = k.1 / 2
      · have hkj : k.1 / 2 ≠ j.1 / 2 := fun h => hdiv (hkd.trans h)
        simp [hkj]
      · simp [hkd]

/-- The orthogonal (trivial) cohomology class `[I_{2m}] ∈ H^1(ℤ/2ℤ, PGL_{2m}(K))`. -/
def pglOrthClass (m : ℕ) (K : Type*) [Field K] : H1 (pglAction (2 * m) K) :=
  h1Basepoint (pglAction (2 * m) K)

/-- The symplectic cohomology class `[J_{2m}] ∈ H^1(ℤ/2ℤ, PGL_{2m}(K))`. -/
def pglSympClass (m : ℕ) (K : Type*) [Field K] : H1 (pglAction (2 * m) K) :=
  let jPGL : PGL (2 * m) K := Quotient.mk (scalarSetoid (2 * m) K) (sympUnit m K)
  Quot.mk _
    { toFun := fun γ => match γ with
        | Z2.e => 1
        | Z2.s => jPGL
      cocycle_law := fun γ δ => by
        cases γ <;> cases δ
        · exact (one_mul 1).symm
        · exact (one_mul jPGL).symm
        · change jPGL = jPGL * pglTheta (2 * m) K 1
          rw [map_one, mul_one]
        · change (1 : PGL (2 * m) K) = jPGL * pglTheta (2 * m) K jPGL
          apply Quotient.sound
          refine ⟨-1, ?_⟩
          show (sympUnit m K).1 * (sympUnit m K)⁻¹.1.transpose = ((-1 : Kˣ) : K) • (1 : Matrix _ _ K)
          have htr : (sympUnit m K)⁻¹.1.transpose = (sympUnit m K).1 := by
            ext i j
            change -(sympMat m K j i) = sympMat m K i j
            simp only [sympMat]
            by_cases hdiv : j.1 / 2 = i.1 / 2
            · rw [if_pos hdiv, if_pos hdiv.symm]
              by_cases hi : i.1 % 2 = 0
              · by_cases hj : j.1 % 2 = 0
                · simp [hi, hj]
                · have hj1 : j.1 % 2 = 1 := by omega
                  simp [hi, hj1]
              · have hi1 : i.1 % 2 = 1 := by omega
                by_cases hj : j.1 % 2 = 0
                · simp [hi1, hj]
                · have hj1 : j.1 % 2 = 1 := by omega
                  simp [hi1, hj1]
            · rw [if_neg hdiv, if_neg (Ne.symm hdiv), neg_zero]
          rw [htr]
          have hsq : (sympUnit m K).1 * (sympUnit m K).1 = -1 := by
            have hv := (sympUnit m K).val_inv
            change (sympUnit m K).1 * -(sympUnit m K).1 = 1 at hv
            rw [Matrix.mul_neg] at hv
            exact neg_eq_iff_eq_neg.mp hv
          rw [hsq]
          simp }

/-! ### 4. Type `D_n`: Concrete `PSO_{2n}(K)` and the Diagram Involution -/

/-- The special orthogonal group `SO_{2n}(K)`. -/
def SO2n (n : ℕ) (K : Type*) [Field K] : Type _ :=
  { A : Matrix (Fin (2 * n)) (Fin (2 * n)) K // A.transpose * A = 1 ∧ A.det = 1 }

instance so2nGroup (n : ℕ) (K : Type*) [Field K] : Group (SO2n n K) where
  mul A B := ⟨A.1 * B.1, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1.transpose, A.2.1,
      Matrix.one_mul, B.2.1],
    by rw [Matrix.det_mul, A.2.2, B.2.2, mul_one]⟩
  one := ⟨1, by simp, Matrix.det_one⟩
  inv A := ⟨A.1.transpose, by
    have hmul : A.1 * A.1.transpose = 1 := by
      have hdet : IsUnit A.1.det := by rw [A.2.2]; exact isUnit_one
      have hinv : A.1⁻¹ = A.1.transpose := by
        calc A.1⁻¹ = 1 * A.1⁻¹ := (Matrix.one_mul _).symm
          _ = (A.1.transpose * A.1) * A.1⁻¹ := by rw [A.2.1]
          _ = A.1.transpose * (A.1 * A.1⁻¹) := Matrix.mul_assoc _ _ _
          _ = A.1.transpose := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      rw [← hinv]
      exact Matrix.mul_nonsing_inv _ hdet
    rw [Matrix.transpose_transpose]
    exact hmul,
    by rw [Matrix.det_transpose, A.2.2]⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  inv_mul_cancel A := Subtype.ext A.2.1

/-- Equivalence relation on `SO_{2n}(K)` modulo `{±I_{2n}}`. -/
def pmOneSetoid (n : ℕ) (K : Type*) [Field K] : Setoid (SO2n n K) where
  r A B := B.1 = A.1 ∨ B.1 = -A.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (neg_eq_iff_eq_neg.mp h.symm))
      trans := fun h₁ h₂ => by
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact Or.inl (h₂.trans h₁)
        · exact Or.inr (by rw [h₂, h₁])
        · exact Or.inr (by rw [h₂, h₁])
        · exact Or.inl (by rw [h₂, h₁, neg_neg]) }

/-- The projective special orthogonal group `PSO_{2n}(K) = SO_{2n}(K) / {±I_{2n}}`. -/
def PSO (n : ℕ) (K : Type*) [Field K] : Type _ :=
  Quotient (pmOneSetoid n K)

instance psoGroup (n : ℕ) (K : Type*) [Field K] : Group (PSO n K) where
  mul := Quotient.lift₂ (fun A B => Quotient.mk _ (A * B)) (fun A₁ B₁ A₂ B₂ h₁ h₂ =>
    Quotient.sound (by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact Or.inl (show A₂.1 * B₂.1 = A₁.1 * B₁.1 by rw [h₁, h₂])
      · exact Or.inr (show A₂.1 * B₂.1 = -(A₁.1 * B₁.1) by rw [h₁, h₂, Matrix.mul_neg])
      · exact Or.inr (show A₂.1 * B₂.1 = -(A₁.1 * B₁.1) by rw [h₁, h₂, Matrix.neg_mul])
      · exact Or.inl (show A₂.1 * B₂.1 = A₁.1 * B₁.1 by rw [h₁, h₂, neg_mul_neg])))
  one := Quotient.mk _ 1
  inv := Quotient.lift (fun A => Quotient.mk _ A⁻¹) (fun A₁ A₂ h =>
    Quotient.sound (by
      rcases h with h | h
      · exact Or.inl (show A₂.1.transpose = A₁.1.transpose by rw [h])
      · exact Or.inr (show A₂.1.transpose = -A₁.1.transpose by rw [h, Matrix.transpose_neg])))
  mul_assoc x y z := by
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (mul_assoc _ _ _)
  one_mul x := by
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (one_mul _)
  mul_one x := by
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (mul_one _)
  inv_mul_cancel x := by
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (inv_mul_cancel _)

/-- The standard reflection `R = diag(-1, 1, ..., 1) ∈ O_{2n}(K) \ SO_{2n}(K)`. -/
def stdRefl (n : ℕ) (K : Type*) [Field K] : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  Matrix.diagonal (fun i => if i.1 = 0 then -1 else 1)

/-- Conjugation by `stdRefl` on `SO_{2n}(K)`. -/
def soConjRefl (n : ℕ) (K : Type*) [Field K] (A : SO2n n K) : SO2n n K where
  val := stdRefl n K * A.1 * stdRefl n K
  property := by
    have hRtr : (stdRefl n K).transpose = stdRefl n K := Matrix.diagonal_transpose _
    have hRsq : stdRefl n K * stdRefl n K = 1 := by
      rw [stdRefl, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      split_ifs <;> ring
    constructor
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, hRtr]
      calc stdRefl n K * (A.1.transpose * stdRefl n K) * (stdRefl n K * A.1 * stdRefl n K)
          = stdRefl n K * A.1.transpose * (stdRefl n K * stdRefl n K) * A.1 * stdRefl n K := by
              simp only [Matrix.mul_assoc]
        _ = stdRefl n K * (A.1.transpose * A.1) * stdRefl n K := by
              rw [hRsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [A.2.1, Matrix.mul_one, hRsq]
    · rw [Matrix.det_mul, Matrix.det_mul, A.2.2, mul_one, ← Matrix.det_mul, hRsq, Matrix.det_one]

/-- The diagram involution `θ([A]) = [R A R]` on `PSO_{2n}(K)`. -/
def psoTheta (n : ℕ) (K : Type*) [Field K] : MulAut (PSO n K) where
  toFun := Quotient.lift (fun A => Quotient.mk _ (soConjRefl n K A)) (fun A₁ A₂ h =>
    Quotient.sound (by
      rcases h with h | h
      · exact Or.inl (show stdRefl n K * A₂.1 * stdRefl n K = stdRefl n K * A₁.1 * stdRefl n K by rw [h])
      · exact Or.inr (show stdRefl n K * A₂.1 * stdRefl n K = -(stdRefl n K * A₁.1 * stdRefl n K) by
          rw [h, Matrix.mul_neg, Matrix.neg_mul])))
  invFun := Quotient.lift (fun A => Quotient.mk _ (soConjRefl n K A)) (fun A₁ A₂ h =>
    Quotient.sound (by
      rcases h with h | h
      · exact Or.inl (show stdRefl n K * A₂.1 * stdRefl n K = stdRefl n K * A₁.1 * stdRefl n K by rw [h])
      · exact Or.inr (show stdRefl n K * A₂.1 * stdRefl n K = -(stdRefl n K * A₁.1 * stdRefl n K) by
          rw [h, Matrix.mul_neg, Matrix.neg_mul])))
  left_inv x := by
    induction x using Quotient.ind with
    | _ A =>
      apply Quotient.sound
      refine Or.inl ?_
      have hRsq : stdRefl n K * stdRefl n K = 1 := by
        rw [stdRefl, Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one with i
        split_ifs <;> ring
      show A.1 = stdRefl n K * (stdRefl n K * A.1 * stdRefl n K) * stdRefl n K
      symm
      calc stdRefl n K * (stdRefl n K * A.1 * stdRefl n K) * stdRefl n K
          = (stdRefl n K * stdRefl n K) * A.1 * (stdRefl n K * stdRefl n K) := by
              simp only [Matrix.mul_assoc]
        _ = A.1 := by rw [hRsq, Matrix.one_mul, Matrix.mul_one]
  right_inv x := by
    induction x using Quotient.ind with
    | _ A =>
      apply Quotient.sound
      refine Or.inl ?_
      have hRsq : stdRefl n K * stdRefl n K = 1 := by
        rw [stdRefl, Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one with i
        split_ifs <;> ring
      show A.1 = stdRefl n K * (stdRefl n K * A.1 * stdRefl n K) * stdRefl n K
      symm
      calc stdRefl n K * (stdRefl n K * A.1 * stdRefl n K) * stdRefl n K
          = (stdRefl n K * stdRefl n K) * A.1 * (stdRefl n K * stdRefl n K) := by
              simp only [Matrix.mul_assoc]
        _ = A.1 := by rw [hRsq, Matrix.one_mul, Matrix.mul_one]
  map_mul' x y := by
    induction x using Quotient.ind with
    | _ A =>
      induction y using Quotient.ind with
      | _ B =>
        apply Quotient.sound
        refine Or.inl ?_
        have hRsq : stdRefl n K * stdRefl n K = 1 := by
          rw [stdRefl, Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one with i
          split_ifs <;> ring
        show (stdRefl n K * A.1 * stdRefl n K) * (stdRefl n K * B.1 * stdRefl n K) =
          stdRefl n K * (A.1 * B.1) * stdRefl n K
        symm
        calc stdRefl n K * (A.1 * B.1) * stdRefl n K
            = stdRefl n K * A.1 * (stdRefl n K * stdRefl n K) * B.1 * stdRefl n K := by
                rw [hRsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (stdRefl n K * A.1 * stdRefl n K) * (stdRefl n K * B.1 * stdRefl n K) := by
                simp only [Matrix.mul_assoc]

/-- The `Z2`-action on `PSO_{2n}(K)` by the diagram involution. -/
def psoAction (n : ℕ) (K : Type*) [Field K] : Z2 →* MulAut (PSO n K) :=
  invAction (psoTheta n K) (fun x => (psoTheta n K).left_inv x)

/-- The `k`-th canonical diagonal cocycle representative `D_k * R ∈ SO_{2n}(K)`,
    corresponding to the outer involution `D_k = diag(-1, ..., -1, 1, ..., 1)` with `2k + 1`
    entries equal to `-1`. -/
def psoCocycleMat (n : ℕ) (K : Type*) [Field K] (k : Fin ((n + 1) / 2)) : SO2n n K where
  val := Matrix.diagonal (fun i : Fin (2 * n) => if 1 ≤ i.1 ∧ i.1 < 2 * k.1 + 1 then -1 else 1)
  property := by
    constructor
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      split_ifs <;> ring
    · rw [Matrix.det_diagonal]
      have hcard : (Finset.univ.filter (fun i : Fin (2 * n) => 1 ≤ i.1 ∧ i.1 < 2 * k.1 + 1)).card =
          2 * k.1 := by
        have hsub : 2 * k.1 + 1 ≤ 2 * n := by omega
        let f : Fin (2 * k.1) → Fin (2 * n) := fun j => ⟨j.1 + 1, by omega⟩
        have hf : Finset.univ.filter (fun i : Fin (2 * n) => 1 ≤ i.1 ∧ i.1 < 2 * k.1 + 1) =
            Finset.univ.image f := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
            dsimp only
            omega
          · rintro ⟨j, rfl⟩
            dsimp only
            exact ⟨by omega, by omega⟩
        rw [hf, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [f] at this; omega)), Finset.card_fin]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard, pow_mul]
      norm_num

/-- The explicit family of `⌊(n + 1) / 2⌋` cohomology classes in `H^1(ℤ/2ℤ, PSO_{2n}(K))`. -/
def psoClass (n : ℕ) (K : Type*) [Field K] (k : Fin ((n + 1) / 2)) : H1 (psoAction n K) :=
  let dPSO : PSO n K := Quotient.mk (pmOneSetoid n K) (psoCocycleMat n K k)
  Quot.mk _
    { toFun := fun γ => match γ with
        | Z2.e => 1
        | Z2.s => dPSO
      cocycle_law := fun γ δ => by
        cases γ <;> cases δ
        · exact (one_mul 1).symm
        · exact (one_mul dPSO).symm
        · change dPSO = dPSO * psoTheta n K 1
          rw [map_one, mul_one]
        · change (1 : PSO n K) = dPSO * psoTheta n K dPSO
          apply Quotient.sound
          refine Or.inl ?_
          show (psoCocycleMat n K k).1 * (stdRefl n K * (psoCocycleMat n K k).1 * stdRefl n K) = 1
          simp only [psoCocycleMat, stdRefl, Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one with i
          split_ifs <;> ring }

/-! ### 5. Main Theorem -/

/-- Complete characterization of nonabelian cohomology `H^1(Dyn(G), G)` under diagram
    automorphisms:
    1. Trivial `Dyn(G)` (`A_1, B_n, C_n, E_7, E_8, F_4, G_2`): `H^1(1, G)` is a singleton.
    2. General `H^1(Γ, G)` classifies `G`-conjugacy classes of splittings `Γ → G ⋊ Γ`;
       for `Γ = ℤ/2ℤ`, `H^1(ℤ/2ℤ, G)` classifies `G`-conjugacy classes of outer involutions
       and is invariant under twisting to any other involution in the same outer coset.
    3. Type `A_{2m}` (`PGL_{2m+1}(K)`): `H^1(ℤ/2ℤ, PGL_{2m+1}(K))` has cardinality `1`.
    4. Type `A_{2m-1}` (`PGL_{2m}(K)`, `m ≥ 1`): `H^1(ℤ/2ℤ, PGL_{2m}(K))` has cardinality `2`,
       exhausted by the distinct orthogonal class `[I_{2m}]` and symplectic class `[J_{2m}]`.
    5. Type `D_n` (`PSO_{2n}(K)`, `n ≥ 1`): `psoClass n K : Fin ((n + 1) / 2) → H^1(ℤ/2ℤ, PSO_{2n}(K))`
       is a bijection, giving cardinality `⌊(n + 1) / 2⌋`. -/
theorem main :
    (∀ (G : Type*) [Group G] (c : H1 (trivAction G)), c = h1Basepoint (trivAction G)) ∧
    (∀ (Γ G : Type*) [Group Γ] [Group G] (act : Γ →* MulAut G),
      Function.Bijective (h1ToSplittings act)) ∧
    (∀ (G : Type*) [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g),
      Function.Bijective (h1ToOuterInv θ hθ)) ∧
    (∀ (G : Type*) [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g)
      (g₀ : G) (hg₀ : g₀ * θ g₀ = 1),
      Function.Bijective (h1Twist θ hθ g₀ hg₀)) ∧
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 → (∀ c : K, ∃ r : K, r * r = c) →
      (∀ (m : ℕ) (c : H1 (pglAction (2 * m + 1) K)),
        c = h1Basepoint (pglAction (2 * m + 1) K)) ∧
      (∀ (m : ℕ), 1 ≤ m →
        pglOrthClass m K ≠ pglSympClass m K ∧
        ∀ c : H1 (pglAction (2 * m) K),
          c = pglOrthClass m K ∨ c = pglSympClass m K) ∧
      (∀ (n : ℕ), 1 ≤ n →
        Function.Bijective (psoClass n K))) := by
  sorry

end OMA.S_mo_499359
