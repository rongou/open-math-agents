import Mathlib.Init

/-!
# Computing Ext for Toric Divisors (mo-73029)

Formalization of `Ext^i_{O_X}(O_X(F), O_X(G))` for torus-invariant Weil divisors
`F, G` on an affine normal toric variety `X = Spec K[S_sigma]` over a commutative
ring `K`, combining:
1. General `M`-graded toric Cartier vanishing and `Hom` identification;
2. General Cartier-twist invariance and reduction to effective divisors;
3. Concrete 3-dimensional affine normal toric conifold `Spec K[x,y,z,w]/(xy-zw)`:
   non-Cartierness of `D_1`, exact 2-periodic `M`-graded free resolution of
   `O_X(-D_1)`, and exact all-degree `Ext^i` computations for `G = 0`, `G = -D_1`,
   and `G = D_1`.
-/

namespace OMA.S_mo_73029

/-- Minimal commutative ring interface for constructive `M`-graded toric algebra. -/
structure CommRingData where
  E : Type
  zero : E
  one : E
  add : E → E → E
  neg : E → E
  mul : E → E → E
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum over `Fin n`. -/
def sumFin {α : Type} (z : α) (add : α → α → α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => z
  | k + 1, f => add (sumFin z add k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)

/-- Character lattice `M = Z^d` (and cocharacter lattice `N = Z^d`). -/
abbrev Lattice (d : Nat) := Fin d → Int

/-- Addition in `Z^d`. -/
def latAdd {d : Nat} (u v : Lattice d) : Lattice d := fun i => u i + v i

/-- Subtraction in `Z^d`. -/
def latSub {d : Nat} (u v : Lattice d) : Lattice d := fun i => u i - v i

/-- Standard pairing `<m, v>` between `M = Z^d` and `N = Z^d`. -/
def dot {d : Nat} (m v : Lattice d) : Int :=
  sumFin 0 Int.add d (fun i => m i * v i)

/-- Rational polyhedral cone in `N = Z^d` specified by its `r` ray generators. -/
structure ToricCone (d : Nat) where
  r : Nat
  ray : Fin r → Lattice d

/-- Torus-invariant Weil divisor `sum_j a_j D_j` on `X_sigma`. -/
abbrev WeilDiv {d : Nat} (σ : ToricCone d) := Fin σ.r → Int

/-- Addition of torus-invariant Weil divisors. -/
def divAdd {d : Nat} {σ : ToricCone d} (F G : WeilDiv σ) : WeilDiv σ :=
  fun j => F j + G j

/-- Subtraction of torus-invariant Weil divisors. -/
def divSub {d : Nat} {σ : ToricCone d} (F G : WeilDiv σ) : WeilDiv σ :=
  fun j => F j - G j

/-- Negation of a torus-invariant Weil divisor. -/
def divNeg {d : Nat} {σ : ToricCone d} (F : WeilDiv σ) : WeilDiv σ :=
  fun j => - F j

/-- A Weil divisor is effective iff every ray coefficient is nonnegative. -/
def IsEffective {d : Nat} {σ : ToricCone d} (F : WeilDiv σ) : Prop :=
  ∀ j : Fin σ.r, F j ≥ 0

/-- A Weil divisor on an affine toric variety is Cartier iff it is principal. -/
def IsCartier {d : Nat} {σ : ToricCone d} (F : WeilDiv σ) : Prop :=
  ∃ m₀ : Lattice d, ∀ j : Fin σ.r, dot m₀ (σ.ray j) = F j

/-- Strong convexity of `sigma`: existence of a strictly positive dual lattice vector. -/
def IsStrictlyConvex {d : Nat} (σ : ToricCone d) : Prop :=
  ∃ u : Lattice d, ∀ j : Fin σ.r, dot u (σ.ray j) ≥ 1

/-- Dual monoid membership `m in S_sigma = sigma^v cap M`. -/
def InS {d : Nat} (σ : ToricCone d) (m : Lattice d) : Prop :=
  ∀ j : Fin σ.r, dot m (σ.ray j) ≥ 0

/-- Degree-`m` support predicate for the divisorial module `R(F) = H^0(X, O_X(F))`. -/
def InDiv {d : Nat} (σ : ToricCone d) (F : WeilDiv σ) (m : Lattice d) : Prop :=
  ∀ j : Fin σ.r, dot m (σ.ray j) ≥ - F j

/-- An `M`-graded free resolution `... -> F_2 -> F_1 -> F_0 -> R(F)` of finite rank
in each homological degree over `R = K[S_sigma]`. -/
structure GradedFreeRes {d : Nat} (σ : ToricCone d) (K : CommRingData) (F : WeilDiv σ) where
  rk : Nat → Nat
  shift : (n : Nat) → Fin (rk n) → Lattice d
  aug : Fin (rk 0) → K.E
  diff : (n : Nat) → Fin (rk n) → Fin (rk (n + 1)) → K.E
  aug_valid : ∀ α, ¬ InDiv σ F (shift 0 α) → aug α = K.zero
  diff_valid : ∀ n α β, ¬ InS σ (latSub (shift (n + 1) β) (shift n α)) → diff n α β = K.zero
  aug_comp_diff : ∀ β,
    sumFin K.zero K.add (rk 0) (fun α => K.mul (aug α) (diff 0 α β)) = K.zero
  diff_comp_diff : ∀ n α γ,
    sumFin K.zero K.add (rk (n + 1)) (fun β => K.mul (diff n α β) (diff (n + 1) β γ)) = K.zero

/-- Support predicate for a vector in the `M`-degree `m` piece `F_n(m)`. -/
def InFreeDeg {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (n : Nat) (m : Lattice d) (v : Fin (res.rk n) → K.E) : Prop :=
  ∀ α, ¬ InS σ (latSub m (res.shift n α)) → v α = K.zero

/-- Augmentation map `F_0(m) -> R(F)_m`. -/
def augApply {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (v : Fin (res.rk 0) → K.E) : K.E :=
  sumFin K.zero K.add (res.rk 0) (fun α => K.mul (res.aug α) (v α))

/-- Differential `d_{n+1} : F_{n+1}(m) -> F_n(m)`. -/
def diffApply {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (n : Nat) (v : Fin (res.rk (n + 1)) → K.E) :
    Fin (res.rk n) → K.E :=
  fun α => sumFin K.zero K.add (res.rk (n + 1)) (fun β => K.mul (res.diff n α β) (v β))

/-- Exactness of `... -> F_1 -> F_0 -> R(F) -> 0` in every `M`-degree `m`. -/
def IsExactFreeRes {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) : Prop :=
  (∀ m c, InDiv σ F m → ∃ v, InFreeDeg res 0 m v ∧ augApply res v = c) ∧
  (∀ m v, InFreeDeg res 0 m v → augApply res v = K.zero →
    ∃ w, InFreeDeg res 1 m w ∧ diffApply res 0 w = v) ∧
  (∀ n m v, InFreeDeg res (n + 1) m v → diffApply res n v = (fun _ => K.zero) →
    ∃ w, InFreeDeg res (n + 2) m w ∧ diffApply res (n + 1) w = v)

/-- Support predicate for a cochain in `Hom_R(F_n, R(G))_m`. -/
def InHomDeg {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (G : WeilDiv σ) (n : Nat) (m : Lattice d)
    (φ : Fin (res.rk n) → K.E) : Prop :=
  ∀ α, ¬ InDiv σ G (latAdd m (res.shift n α)) → φ α = K.zero

/-- Codifferential `d_{n+1}^* : Hom_R(F_n, R(G))_m -> Hom_R(F_{n+1}, R(G))_m`. -/
def codiffApply {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (n : Nat) (φ : Fin (res.rk n) → K.E) :
    Fin (res.rk (n + 1)) → K.E :=
  fun β => sumFin K.zero K.add (res.rk n) (fun α => K.mul (res.diff n α β) (φ α))

/-- Cocycle condition in `Hom_R(F_n, R(G))_m`. -/
def IsCocycle {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (G : WeilDiv σ) (n : Nat) (m : Lattice d)
    (φ : Fin (res.rk n) → K.E) : Prop :=
  InHomDeg res G n m φ ∧ codiffApply res n φ = (fun _ => K.zero)

/-- Coboundary condition in `Hom_R(F_{n+1}, R(G))_m`. -/
def IsCoboundary {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (G : WeilDiv σ) (n : Nat) (m : Lattice d)
    (φ : Fin (res.rk (n + 1)) → K.E) : Prop :=
  ∃ ψ, InHomDeg res G n m ψ ∧ codiffApply res n ψ = φ

/-- Vanishing of `Ext^i_R(R(F), R(G))_m`. -/
def ExtVanishesAt {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (G : WeilDiv σ) (i : Nat) (m : Lattice d) : Prop :=
  match i with
  | 0 => ∀ φ, IsCocycle res G 0 m φ → φ = (fun _ => K.zero)
  | n + 1 => ∀ φ, IsCocycle res G (n + 1) m φ → IsCoboundary res G n m φ

/-- `Ext^{n+1}_R(R(F), R(G))_m` is free of rank 1 over `K`. -/
def ExtIsoRingAt {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (G : WeilDiv σ) (n : Nat) (m : Lattice d) : Prop :=
  ∃ gen : Fin (res.rk (n + 1)) → K.E,
    IsCocycle res G (n + 1) m gen ∧
    (∀ φ, IsCocycle res G (n + 1) m φ →
      ∃ c : K.E, IsCoboundary res G n m (fun α => K.add (φ α) (K.neg (K.mul c (gen α))))) ∧
    (∀ c : K.E, IsCoboundary res G n m (fun α => K.mul c (gen α)) → c = K.zero)

/-- `Ext^0_R(R(F), R(G))_m` is isomorphic to `R(D)_m`. -/
def Ext0IsoDivAt {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (G : WeilDiv σ) (m : Lattice d) (D : WeilDiv σ) : Prop :=
  (¬ InDiv σ D m → ExtVanishesAt res G 0 m) ∧
  (InDiv σ D m →
    ∃ gen : Fin (res.rk 0) → K.E,
      IsCocycle res G 0 m gen ∧
      (∀ φ, IsCocycle res G 0 m φ → ∃ c : K.E, φ = fun α => K.mul c (gen α)) ∧
      (∀ c : K.E, (fun α => K.mul c (gen α)) = (fun _ => K.zero) → c = K.zero))

/-- Helper for 3-dimensional lattice vectors. -/
def lat3 (a b c : Int) : Lattice 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- The 3-dimensional affine normal toric conifold cone `Spec K[x,y,z,w]/(xy-zw)`
generated by `(1,0,0), (0,1,0), (1,0,1), (0,1,1)` in `Z^3`. -/
def conifoldCone : ToricCone 3 where
  r := 4
  ray
    | ⟨0, _⟩ => lat3 1 0 0
    | ⟨1, _⟩ => lat3 0 1 0
    | ⟨2, _⟩ => lat3 1 0 1
    | ⟨3, _⟩ => lat3 0 1 1

/-- The prime torus-invariant Weil divisor `D_1` on the 3D conifold. -/
def conifoldD1 : WeilDiv conifoldCone
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- Main theorem for `mo-73029`:
1. Cartier vanishing and `Hom_R(R(F), R(G)) = R(G - F)` for any affine toric cone;
2. Cartier-twist invariance of `Ext^i` and effective-divisor reduction for strictly convex cones;
3. Concrete 3D conifold `Spec K[x,y,z,w]/(xy-zw)`: non-Cartierness of `D_1`, exact 2-periodic
   `M`-graded free resolution of `R(-D_1)`, and complete all-degree `Ext^i` formulas for
   `G = 0`, `G = -D_1`, and `G = D_1` over any commutative ring `K`. -/
theorem main :
    -- Part 1: Cartier vanishing and Hom identification
    (∀ (d : Nat) (σ : ToricCone d) (K : CommRingData) (F G : WeilDiv σ),
      IsCartier F →
      ∃ res : GradedFreeRes σ K F,
        IsExactFreeRes res ∧
        (∀ m : Lattice d, Ext0IsoDivAt res G m (divSub G F)) ∧
        (∀ (i : Nat) (m : Lattice d), i ≥ 1 → ExtVanishesAt res G i m)) ∧
    -- Part 2a: Cartier-twist invariance of Ext^i
    (∀ (d : Nat) (σ : ToricCone d) (K : CommRingData) (F G : WeilDiv σ)
       (res : GradedFreeRes σ K F) (m₀ : Lattice d),
      IsExactFreeRes res →
      let H : WeilDiv σ := fun j => dot m₀ (σ.ray j)
      ∃ res' : GradedFreeRes σ K (divAdd F H),
        IsExactFreeRes res' ∧
        (∀ i m, ExtVanishesAt res G i m ↔ ExtVanishesAt res' (divAdd G H) i m) ∧
        (∀ n m, ExtIsoRingAt res G n m ↔ ExtIsoRingAt res' (divAdd G H) n m)) ∧
    -- Part 2b: Reduction to effective divisors by a Cartier twist
    (∀ (d : Nat) (σ : ToricCone d) (F G : WeilDiv σ),
      IsStrictlyConvex σ →
      ∃ H : WeilDiv σ, IsCartier H ∧ IsEffective (divAdd F H) ∧ IsEffective (divAdd G H)) ∧
    -- Part 3a: The 3D conifold is strongly convex and D_1, -D_1 are non-Cartier
    (IsStrictlyConvex conifoldCone ∧ ¬ IsCartier conifoldD1 ∧ ¬ IsCartier (divNeg conifoldD1)) ∧
    -- Part 3b: Complete all-degree Ext^i for the non-Cartier divisor -D_1 on the 3D conifold
    (∀ K : CommRingData,
      ∃ res : GradedFreeRes conifoldCone K (divNeg conifoldD1),
        IsExactFreeRes res ∧
        -- (i) G = 0 (R): Hom = R(D_1), all higher Ext^i vanish (MCM on Gorenstein 3-fold)
        (∀ m, Ext0IsoDivAt res (fun _ => 0) m conifoldD1 ∧
          ∀ i, i ≥ 1 → ExtVanishesAt res (fun _ => 0) i m) ∧
        -- (ii) G = -D_1: Hom = R, odd Ext vanish, even Ext^{2k+2} = K in degree (-k-1, -k-1, 0)
        (∀ m, Ext0IsoDivAt res (divNeg conifoldD1) m (fun _ => 0)) ∧
        (∀ k : Nat,
          (∀ m, ExtVanishesAt res (divNeg conifoldD1) (2 * k + 1) m) ∧
          (∀ m, m ≠ lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0 →
            ExtVanishesAt res (divNeg conifoldD1) (2 * k + 2) m) ∧
          ExtIsoRingAt res (divNeg conifoldD1) (2 * k + 1)
            (lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0)) ∧
        -- (iii) G = D_1: even Ext^{2k+2} vanish, odd Ext^{2k+1} = K in degree (-k-2, -k-1, 1)
        (∀ k : Nat,
          (∀ m, ExtVanishesAt res conifoldD1 (2 * k + 2) m) ∧
          (∀ m, m ≠ lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1 →
            ExtVanishesAt res conifoldD1 (2 * k + 1) m) ∧
          ExtIsoRingAt res conifoldD1 (2 * k)
            (lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1))) := by
  sorry

end OMA.S_mo_73029
