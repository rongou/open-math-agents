import Mathlib.Logic.Basic

/-!
# MathOverflow 442916: Complex Semisimple Lie Algebra Modules with Non-Semisimple Cartan Action

For a complex semisimple Lie algebra `g` (prototypically `g = sl₂`), every finite-dimensional
representation and every ordinary weight/Verma module `M(λ)` has semisimple Cartan action. In the
infinite-dimensional setting, however, representations with non-semisimple Cartan action arise
naturally and abundantly — notably via thick (generalized) Verma modules induced from Jordan blocks
of the Borel subalgebra, and via Nilsson's `U(h)`-free polynomial modules.

We formalize the complete algebraic theory for `sl₂` in four parts:
1. **General `sl₂`-Representations, Weight Shifts & Cartan Semisimplicity**:
   Define `SL2Rep` on a `ℤ`-module `V` (`[H, E] = 2 E`, `[H, F] = -2 F`, `[E, F] = H`) and the
   Cartan semisimplicity predicate `IsCartanSemisimple` (every generalized eigenvector satisfying
   `(H - λ)² v = 0` is a genuine eigenvector `H v = λ • v`). Prove that `E` and `F` shift both
   eigenvectors and rank-2 generalized eigenvectors by `±2`.
2. **Motivating Example 1 — Thick (Generalized) Verma Module `M^{(2)}(λ)`**:
   Induced from a 2-dimensional Jordan block `J₂(λ)` of the Borel subalgebra, `thickVerma λ` on
   `(ℕ → ℤ) × (ℕ → ℤ)` is a genuine `sl₂`-representation in which every weight `λ - 2 k` carries a
   nontrivial rank-2 Jordan block (`(H - (λ - 2 k)) v_k = u_k ≠ 0`, `(H - (λ - 2 k))² v_k = 0`),
   so `¬ IsCartanSemisimple (thickVerma λ)`. Moreover, the short exact sequence
   `0 → M(λ) → M^{(2)}(λ) → M(λ) → 0` is non-split in the category of `sl₂`-modules.
3. **Motivating Example 2 — Nilsson `U(h)`-Free `sl₂`-Module**:
   On `ℤ → ℤ` with `(H p)(t) = 2 t · p(t)`, `(E p)(t) = p(t - 1)`, and
   `(F p)(t) = -t(t + 1) · p(t + 1)`, `nilssonRep` is an exact `sl₂`-representation in which no
   function supported on two or more points (in particular no nonzero constant or polynomial) is
   an `H`-eigenvector for any `λ : ℤ`.
4. **Sharp Contrast with Ordinary Verma Modules `M(λ)`**:
   The ordinary Verma module `stdVerma λ` is an `sl₂`-representation whose Cartan action IS
   semisimple (`IsCartanSemisimple (stdVerma λ)`), strictly separating ordinary weight modules
   from `thickVerma λ` and `nilssonRep`.
-/

namespace OMA.S_mo_442916

/-- `ℤ`-module data. -/
structure ZModData (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : Int → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  smul_one : ∀ x, smul 1 x = x
  smul_mul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)

/-- Representation of `sl₂` on a `ℤ`-module `M`: linear operators `H, E, F` obeying the `sl₂` brackets. -/
structure SL2Rep {V : Type} (M : ZModData V) where
  H : V → V
  E : V → V
  F : V → V
  H_add : ∀ x y, H (M.add x y) = M.add (H x) (H y)
  E_add : ∀ x y, E (M.add x y) = M.add (E x) (E y)
  F_add : ∀ x y, F (M.add x y) = M.add (F x) (F y)
  H_smul : ∀ c x, H (M.smul c x) = M.smul c (H x)
  E_smul : ∀ c x, E (M.smul c x) = M.smul c (E x)
  F_smul : ∀ c x, F (M.smul c x) = M.smul c (F x)
  bracket_HE : ∀ v, M.add (H (E v)) (M.neg (E (H v))) = M.smul 2 (E v)
  bracket_HF : ∀ v, M.add (H (F v)) (M.neg (F (H v))) = M.smul (-2) (F v)
  bracket_EF : ∀ v, M.add (E (F v)) (M.neg (F (E v))) = H v

/-- Shifted Cartan operator `(H - λ · I) v`. -/
def cartanShift {V : Type} {M : ZModData V} (R : SL2Rep M) (lam : Int) (v : V) : V :=
  M.add (R.H v) (M.neg (M.smul lam v))

/-- Cartan semisimplicity (absence of nontrivial Jordan blocks): `(H - λ)² v = 0 → (H - λ) v = 0`. -/
def IsCartanSemisimple {V : Type} {M : ZModData V} (R : SL2Rep M) : Prop :=
  ∀ (lam : Int) (v : V),
    cartanShift R lam (cartanShift R lam v) = M.zero → cartanShift R lam v = M.zero

/-- `sl₂`-module homomorphism between two representations. -/
structure SL2Hom {V W : Type} {M : ZModData V} {N : ZModData W}
    (R₁ : SL2Rep M) (R₂ : SL2Rep N) where
  toFun : V → W
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (M.smul c x) = N.smul c (toFun x)
  map_H : ∀ x, toFun (R₁.H x) = R₂.H (toFun x)
  map_E : ∀ x, toFun (R₁.E x) = R₂.E (toFun x)
  map_F : ∀ x, toFun (R₁.F x) = R₂.F (toFun x)

/-- Sequence `ℤ`-module `ℕ → ℤ`. -/
def natSeqMod : ZModData (Nat → Int) where
  zero := fun _ => 0
  add := fun u v k => u k + v k
  neg := fun u k => -(u k)
  smul := fun c u k => c * u k
  add_assoc := fun u v w => funext fun k => Int.add_assoc (u k) (v k) (w k)
  zero_add := fun u => funext fun k => Int.zero_add (u k)
  add_comm := fun u v => funext fun k => Int.add_comm (u k) (v k)
  add_neg := fun u => funext fun k => Int.add_right_neg (u k)
  smul_one := fun u => funext fun k => Int.one_mul (u k)
  smul_mul := fun a b u => funext fun k => Int.mul_assoc a b (u k)
  smul_add := fun a u v => funext fun k => Int.mul_add a (u k) (v k)
  add_smul := fun a b u => funext fun k => Int.add_mul a b (u k)

/-- Product `ℤ`-module `(ℕ → ℤ) × (ℕ → ℤ)` for thick Verma modules. -/
def thickSeqMod : ZModData ((Nat → Int) × (Nat → Int)) where
  zero := (fun _ => 0, fun _ => 0)
  add := fun p q => (fun k => p.1 k + q.1 k, fun k => p.2 k + q.2 k)
  neg := fun p => (fun k => -(p.1 k), fun k => -(p.2 k))
  smul := fun c p => (fun k => c * p.1 k, fun k => c * p.2 k)
  add_assoc := fun p q r => Prod.ext
    (funext fun k => Int.add_assoc (p.1 k) (q.1 k) (r.1 k))
    (funext fun k => Int.add_assoc (p.2 k) (q.2 k) (r.2 k))
  zero_add := fun p => Prod.ext
    (funext fun k => Int.zero_add (p.1 k))
    (funext fun k => Int.zero_add (p.2 k))
  add_comm := fun p q => Prod.ext
    (funext fun k => Int.add_comm (p.1 k) (q.1 k))
    (funext fun k => Int.add_comm (p.2 k) (q.2 k))
  add_neg := fun p => Prod.ext
    (funext fun k => Int.add_right_neg (p.1 k))
    (funext fun k => Int.add_right_neg (p.2 k))
  smul_one := fun p => Prod.ext
    (funext fun k => Int.one_mul (p.1 k))
    (funext fun k => Int.one_mul (p.2 k))
  smul_mul := fun a b p => Prod.ext
    (funext fun k => Int.mul_assoc a b (p.1 k))
    (funext fun k => Int.mul_assoc a b (p.2 k))
  smul_add := fun a p q => Prod.ext
    (funext fun k => Int.mul_add a (p.1 k) (q.1 k))
    (funext fun k => Int.mul_add a (p.2 k) (q.2 k))
  add_smul := fun a b p => Prod.ext
    (funext fun k => Int.add_mul a b (p.1 k))
    (funext fun k => Int.add_mul a b (p.2 k))

/-- `ℤ`-module of functions `ℤ → ℤ` (ambient space for Nilsson's `U(h)`-free module). -/
def intFunMod : ZModData (Int → Int) where
  zero := fun _ => 0
  add := fun f g t => f t + g t
  neg := fun f t => -(f t)
  smul := fun c f t => c * f t
  add_assoc := fun f g h => funext fun t => Int.add_assoc (f t) (g t) (h t)
  zero_add := fun f => funext fun t => Int.zero_add (f t)
  add_comm := fun f g => funext fun t => Int.add_comm (f t) (g t)
  add_neg := fun f => funext fun t => Int.add_right_neg (f t)
  smul_one := fun f => funext fun t => Int.one_mul (f t)
  smul_mul := fun a b f => funext fun t => Int.mul_assoc a b (f t)
  smul_add := fun a f g => funext fun t => Int.mul_add a (f t) (g t)
  add_smul := fun a b f => funext fun t => Int.add_mul a b (f t)

/-- Standard PBW basis vector `e_n ∈ ℕ → ℤ`. -/
def basisVec (n : Nat) : Nat → Int :=
  fun k => if k = n then 1 else 0

/-- Lowering shift `(F u)_0 = 0`, `(F u)_{k+1} = u_k`. -/
def shiftF (u : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => u k

/-- Ordinary Verma module `M(λ)` on `natSeqMod` (semisimple Cartan action). -/
def stdVerma (lam : Int) : SL2Rep natSeqMod where
  H := fun u k => (lam - 2 * Int.ofNat k) * u k
  E := fun u k => Int.ofNat (k + 1) * (lam - Int.ofNat k) * u (k + 1)
  F := shiftF
  H_add := fun u v => funext fun k => Int.mul_add _ (u k) (v k)
  E_add := fun u v => funext fun k => Int.mul_add _ (u (k + 1)) (v (k + 1))
  F_add := fun u v => funext fun k => by cases k <;> rfl
  H_smul := fun c u => funext fun k => by
    show (lam - 2 * Int.ofNat k) * (c * u k) = c * ((lam - 2 * Int.ofNat k) * u k)
    rw [← Int.mul_assoc, Int.mul_comm (lam - 2 * Int.ofNat k) c, Int.mul_assoc]
  E_smul := fun c u => funext fun k => by
    show Int.ofNat (k + 1) * (lam - Int.ofNat k) * (c * u (k + 1)) =
      c * (Int.ofNat (k + 1) * (lam - Int.ofNat k) * u (k + 1))
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (k + 1) * (lam - Int.ofNat k)) c, Int.mul_assoc]
  F_smul := fun c u => funext fun k => by
    cases k with
    | zero => exact (Int.mul_zero c).symm
    | succ k => rfl
  bracket_HE := fun u => funext fun k => by
    show (lam - 2 * Int.ofNat k) * (Int.ofNat (k + 1) * (lam - Int.ofNat k) * u (k + 1)) +
        -(Int.ofNat (k + 1) * (lam - Int.ofNat k) * ((lam - 2 * Int.ofNat (k + 1)) * u (k + 1))) =
      2 * (Int.ofNat (k + 1) * (lam - Int.ofNat k) * u (k + 1))
    have h1 : Int.ofNat (k + 1) * (lam - Int.ofNat k) *
        ((lam - 2 * Int.ofNat (k + 1)) * u (k + 1)) =
        (lam - 2 * Int.ofNat (k + 1)) *
        (Int.ofNat (k + 1) * (lam - Int.ofNat k) * u (k + 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (k + 1) * (lam - Int.ofNat k)), Int.mul_assoc]
    rw [h1, ← Int.neg_mul, ← Int.add_mul]
    congr 1
    have hof : ∀ n : Nat, Int.ofNat n = (n : Int) := fun _ => rfl
    simp only [hof]
    omega
  bracket_HF := fun u => funext fun k => by
    cases k with
    | zero =>
      show (lam - 2 * Int.ofNat 0) * 0 + -(0 : Int) = (-2) * 0
      rw [Int.mul_zero, Int.mul_zero]; rfl
    | succ k =>
      show (lam - 2 * Int.ofNat (k + 1)) * u k + -((lam - 2 * Int.ofNat k) * u k) = (-2) * u k
      rw [← Int.neg_mul, ← Int.add_mul]
      congr 1
      have hof : ∀ n : Nat, Int.ofNat n = (n : Int) := fun _ => rfl
      simp only [hof]
      omega
  bracket_EF := fun u => funext fun k => by
    cases k with
    | zero =>
      show Int.ofNat 1 * (lam - Int.ofNat 0) * u 0 + -(0 : Int) = (lam - 2 * Int.ofNat 0) * u 0
      rw [Int.neg_zero, Int.add_zero]
      congr 1
      show 1 * (lam - 0) = lam - 2 * 0
      omega
    | succ k =>
      show Int.ofNat (k + 2) * (lam - Int.ofNat (k + 1)) * u (k + 1) +
          -(Int.ofNat (k + 1) * (lam - Int.ofNat k) * u (k + 1)) =
        (lam - 2 * Int.ofNat (k + 1)) * u (k + 1)
      rw [← Int.neg_mul, ← Int.add_mul]
      congr 1
      have hof : ∀ n : Nat, Int.ofNat n = (n : Int) := fun _ => rfl
      have ha : Int.ofNat (k + 2) = Int.ofNat (k + 1) + 1 := by simp only [hof]; omega
      have hb : lam - Int.ofNat (k + 1) = lam - Int.ofNat k - 1 := by simp only [hof]; omega
      rw [ha, hb, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
      simp only [hof]
      omega

/-- Thick (generalized) Verma module `M^{(2)}(λ)` induced from a 2D Jordan block `J₂(λ)`. -/
def thickVerma (lam : Int) : SL2Rep thickSeqMod where
  H := fun p =>
    (fun k => (lam - 2 * Int.ofNat k) * p.1 k + p.2 k,
     fun k => (lam - 2 * Int.ofNat k) * p.2 k)
  E := fun p =>
    (fun k => Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1) +
        Int.ofNat (k + 1) * p.2 (k + 1),
     fun k => Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.2 (k + 1))
  F := fun p => (shiftF p.1, shiftF p.2)
  H_add := fun p q => Prod.ext
    (funext fun k => by
      show (lam - 2 * Int.ofNat k) * (p.1 k + q.1 k) + (p.2 k + q.2 k) =
        ((lam - 2 * Int.ofNat k) * p.1 k + p.2 k) + ((lam - 2 * Int.ofNat k) * q.1 k + q.2 k)
      rw [Int.mul_add]; omega)
    (funext fun k => Int.mul_add _ (p.2 k) (q.2 k))
  E_add := fun p q => Prod.ext
    (funext fun k => by
      show Int.ofNat (k + 1) * (lam - Int.ofNat k) * (p.1 (k + 1) + q.1 (k + 1)) +
          Int.ofNat (k + 1) * (p.2 (k + 1) + q.2 (k + 1)) =
        (Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1) + Int.ofNat (k + 1) * p.2 (k + 1)) +
        (Int.ofNat (k + 1) * (lam - Int.ofNat k) * q.1 (k + 1) + Int.ofNat (k + 1) * q.2 (k + 1))
      rw [Int.mul_add, Int.mul_add]; omega)
    (funext fun k => Int.mul_add _ (p.2 (k + 1)) (q.2 (k + 1)))
  F_add := fun p q => Prod.ext
    (funext fun k => by cases k <;> rfl)
    (funext fun k => by cases k <;> rfl)
  H_smul := fun c p => Prod.ext
    (funext fun k => by
      show (lam - 2 * Int.ofNat k) * (c * p.1 k) + c * p.2 k =
        c * ((lam - 2 * Int.ofNat k) * p.1 k + p.2 k)
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (lam - 2 * Int.ofNat k) c, Int.mul_assoc])
    (funext fun k => by
      show (lam - 2 * Int.ofNat k) * (c * p.2 k) = c * ((lam - 2 * Int.ofNat k) * p.2 k)
      rw [← Int.mul_assoc, Int.mul_comm (lam - 2 * Int.ofNat k) c, Int.mul_assoc])
  E_smul := fun c p => Prod.ext
    (funext fun k => by
      show Int.ofNat (k + 1) * (lam - Int.ofNat k) * (c * p.1 (k + 1)) +
          Int.ofNat (k + 1) * (c * p.2 (k + 1)) =
        c * (Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1) +
          Int.ofNat (k + 1) * p.2 (k + 1))
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (Int.ofNat (k + 1) * (lam - Int.ofNat k)) c,
          Int.mul_assoc, ← Int.mul_assoc (Int.ofNat (k + 1)) c, Int.mul_comm (Int.ofNat (k + 1)) c,
          Int.mul_assoc, Int.mul_assoc])
    (funext fun k => by
      show Int.ofNat (k + 1) * (lam - Int.ofNat k) * (c * p.2 (k + 1)) =
        c * (Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.2 (k + 1))
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (k + 1) * (lam - Int.ofNat k)) c, Int.mul_assoc])
  F_smul := fun c p => Prod.ext
    (funext fun k => by cases k with | zero => exact (Int.mul_zero c).symm | succ _ => rfl)
    (funext fun k => by cases k with | zero => exact (Int.mul_zero c).symm | succ _ => rfl)
  bracket_HE := fun p => Prod.ext
    (funext fun k => by
      have hstd1 := congrFun ((stdVerma lam).bracket_HE p.1) k
      have hstd2 := congrFun ((stdVerma lam).bracket_HE p.2) k
      show ((lam - 2 * Int.ofNat k) *
              (Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1) +
                Int.ofNat (k + 1) * p.2 (k + 1)) +
            Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.2 (k + 1)) +
          -(Int.ofNat (k + 1) * (lam - Int.ofNat k) *
              ((lam - 2 * Int.ofNat (k + 1)) * p.1 (k + 1) + p.2 (k + 1)) +
            Int.ofNat (k + 1) * ((lam - 2 * Int.ofNat (k + 1)) * p.2 (k + 1))) =
        2 * (Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1) +
          Int.ofNat (k + 1) * p.2 (k + 1))
      have h1 : (lam - 2 * Int.ofNat k) * (Int.ofNat (k + 1) * p.2 (k + 1)) +
          -(Int.ofNat (k + 1) * ((lam - 2 * Int.ofNat (k + 1)) * p.2 (k + 1))) =
          2 * (Int.ofNat (k + 1) * p.2 (k + 1)) := by
        have hswap : Int.ofNat (k + 1) * ((lam - 2 * Int.ofNat (k + 1)) * p.2 (k + 1)) =
            (lam - 2 * Int.ofNat (k + 1)) * (Int.ofNat (k + 1) * p.2 (k + 1)) := by
          rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (k + 1)), Int.mul_assoc]
        rw [hswap, ← Int.neg_mul, ← Int.add_mul]
        congr 1
        have hof : ∀ n : Nat, Int.ofNat n = (n : Int) := fun _ => rfl
        simp only [hof]; omega
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      have hstd1' : (lam - 2 * Int.ofNat k) *
            (Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1)) +
          -(Int.ofNat (k + 1) * (lam - Int.ofNat k) *
            ((lam - 2 * Int.ofNat (k + 1)) * p.1 (k + 1))) =
          2 * (Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1)) := hstd1
      omega)
    ((stdVerma lam).bracket_HE p.2)
  bracket_HF := fun p => Prod.ext
    (funext fun k => by
      cases k with
      | zero =>
        show ((lam - 2 * Int.ofNat 0) * 0 + 0) + -(0 : Int) = (-2) * 0
        rw [Int.mul_zero, Int.mul_zero]; rfl
      | succ k =>
        show ((lam - 2 * Int.ofNat (k + 1)) * p.1 k + p.2 k) +
            -((lam - 2 * Int.ofNat k) * p.1 k + p.2 k) = (-2) * p.1 k
        have hstd := congrFun ((stdVerma lam).bracket_HF p.1) (k + 1)
        have hstd' : (lam - 2 * Int.ofNat (k + 1)) * p.1 k + -((lam - 2 * Int.ofNat k) * p.1 k) =
            (-2) * p.1 k := hstd
        omega)
    ((stdVerma lam).bracket_HF p.2)
  bracket_EF := fun p => Prod.ext
    (funext fun k => by
      cases k with
      | zero =>
        show (Int.ofNat 1 * (lam - Int.ofNat 0) * p.1 0 + Int.ofNat 1 * p.2 0) + -(0 : Int) =
          (lam - 2 * Int.ofNat 0) * p.1 0 + p.2 0
        have h1 : Int.ofNat 1 * (lam - Int.ofNat 0) = lam - 2 * Int.ofNat 0 := by
          show 1 * (lam - 0) = lam - 2 * 0; omega
        have h2 : Int.ofNat 1 * p.2 0 = p.2 0 := Int.one_mul _
        rw [h1, h2, Int.neg_zero, Int.add_zero]
      | succ k =>
        show (Int.ofNat (k + 2) * (lam - Int.ofNat (k + 1)) * p.1 (k + 1) +
              Int.ofNat (k + 2) * p.2 (k + 1)) +
            -(Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1) +
              Int.ofNat (k + 1) * p.2 (k + 1)) =
          (lam - 2 * Int.ofNat (k + 1)) * p.1 (k + 1) + p.2 (k + 1)
        have hstd := congrFun ((stdVerma lam).bracket_EF p.1) (k + 1)
        have hstd' : Int.ofNat (k + 2) * (lam - Int.ofNat (k + 1)) * p.1 (k + 1) +
            -(Int.ofNat (k + 1) * (lam - Int.ofNat k) * p.1 (k + 1)) =
            (lam - 2 * Int.ofNat (k + 1)) * p.1 (k + 1) := hstd
        have hdiff : Int.ofNat (k + 2) * p.2 (k + 1) + -(Int.ofNat (k + 1) * p.2 (k + 1)) =
            p.2 (k + 1) := by
          rw [← Int.neg_mul, ← Int.add_mul]
          have hc : Int.ofNat (k + 2) + -Int.ofNat (k + 1) = 1 := by
            have hof : ∀ n : Nat, Int.ofNat n = (n : Int) := fun _ => rfl
            simp only [hof]; omega
          rw [hc, Int.one_mul]
        omega)
    ((stdVerma lam).bracket_EF p.2)

/-- Canonical projection `π : M^{(2)}(λ) → M(λ)`, `(u, v) ↦ v`. -/
def thickProj (lam : Int) : SL2Hom (thickVerma lam) (stdVerma lam) where
  toFun := Prod.snd
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_H := fun _ => rfl
  map_E := fun _ => rfl
  map_F := fun _ => rfl

/-- Nilsson's `U(h)`-free `sl₂`-representation on `ℤ → ℤ`: `H p(t) = 2t p(t)`, `E p(t) = p(t-1)`, `F p(t) = -t(t+1) p(t+1)`. -/
def nilssonRep : SL2Rep intFunMod where
  H := fun p t => 2 * t * p t
  E := fun p t => p (t - 1)
  F := fun p t => (-(t * (t + 1))) * p (t + 1)
  H_add := fun f g => funext fun t => Int.mul_add (2 * t) (f t) (g t)
  E_add := fun _ _ => rfl
  F_add := fun f g => funext fun t => Int.mul_add (-(t * (t + 1))) (f (t + 1)) (g (t + 1))
  H_smul := fun c f => funext fun t => by
    show 2 * t * (c * f t) = c * (2 * t * f t)
    rw [← Int.mul_assoc, Int.mul_comm (2 * t) c, Int.mul_assoc]
  E_smul := fun _ _ => rfl
  F_smul := fun c f => funext fun t => by
    show (-(t * (t + 1))) * (c * f (t + 1)) = c * ((-(t * (t + 1))) * f (t + 1))
    rw [← Int.mul_assoc, Int.mul_comm (-(t * (t + 1))) c, Int.mul_assoc]
  bracket_HE := fun p => funext fun t => by
    show 2 * t * p (t - 1) + -(2 * (t - 1) * p (t - 1)) = 2 * p (t - 1)
    rw [← Int.neg_mul, ← Int.add_mul]
    congr 1; omega
  bracket_HF := fun p => funext fun t => by
    show 2 * t * (-(t * (t + 1)) * p (t + 1)) +
        -(-(t * (t + 1)) * (2 * (t + 1) * p (t + 1))) =
      (-2) * (-(t * (t + 1)) * p (t + 1))
    have h1 : -(t * (t + 1)) * (2 * (t + 1) * p (t + 1)) =
        (2 * (t + 1)) * (-(t * (t + 1)) * p (t + 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm (-(t * (t + 1))), Int.mul_assoc]
    rw [h1, ← Int.neg_mul (2 * (t + 1)), ← Int.add_mul]
    congr 1; omega
  bracket_EF := fun p => funext fun t => by
    show (-((t - 1) * ((t - 1) + 1))) * p ((t - 1) + 1) +
        -((-(t * (t + 1))) * p ((t + 1) - 1)) =
      2 * t * p t
    have h1 : (t - 1) + 1 = t := by omega
    have h2 : (t + 1) - 1 = t := by omega
    rw [h1, h2, ← Int.neg_mul (-(t * (t + 1))), ← Int.add_mul]
    congr 1
    rw [Int.neg_neg, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega

/--
Main Theorem (MathOverflow 442916 — Semisimple Lie Algebra Modules with Non-Semisimple Cartan Action):

1. **General Weight-Shift & Rank-2 Generalized Eigenvector Shift**:
   For any `SL2Rep M`, `E` shifts eigenvectors and rank-2 generalized eigenvectors by `+2`, and `F`
   shifts them by `-2`.
2. **Thick Verma Module `M^{(2)}(λ)` (Jordan Blocks & Non-Split Self-Extension)**:
   For every `λ : ℤ`:
   - Every basis vector `(0, basisVec k)` is a rank-2 Jordan vector of weight `λ - 2 k`:
     `cartanShift (thickVerma λ) (λ - 2 k) (0, basisVec k) = (basisVec k, 0) ≠ 0` and
     `cartanShift (thickVerma λ) (λ - 2 k) (basisVec k, 0) = 0`;
   - `¬ IsCartanSemisimple (thickVerma λ)`;
   - No `sl₂`-module splitting `s : SL2Hom (stdVerma λ) (thickVerma λ)` satisfies
     `∀ u, (thickProj λ).toFun (s.toFun u) = u`.
3. **Nilsson `U(h)`-Free Module `nilssonRep` (Absence of Multi-Point Eigenvectors)**:
   For any `p : ℤ → ℤ`, `λ : ℤ`, and `t₁ ≠ t₂` with `p t₁ ≠ 0` and `p t₂ ≠ 0`,
   `nilssonRep.H p ≠ intFunMod.smul λ p` (in particular, the constant function `1` is not an
   `H`-eigenvector for any `λ`).
4. **Contrast with Ordinary Verma Module `M(λ)`**:
   For every `λ : ℤ`, `IsCartanSemisimple (stdVerma λ)`.
-/
theorem main :
    -- Part 1: Weight shift & rank-2 generalized weight shift for any sl₂-representation
    (∀ {V : Type} {M : ZModData V} (R : SL2Rep M) (lam : Int) (v : V),
      (cartanShift R lam v = M.zero →
        cartanShift R (lam + 2) (R.E v) = M.zero ∧
        cartanShift R (lam - 2) (R.F v) = M.zero) ∧
      (cartanShift R lam (cartanShift R lam v) = M.zero →
        cartanShift R (lam + 2) (cartanShift R (lam + 2) (R.E v)) = M.zero ∧
        cartanShift R (lam - 2) (cartanShift R (lam - 2) (R.F v)) = M.zero)) ∧
    -- Part 2: Thick Verma module M^{(2)}(λ) has Jordan blocks, non-semisimple H, and non-split extension
    (∀ lam : Int,
      (∀ k : Nat,
        cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (fun _ => 0, basisVec k) =
          (basisVec k, fun _ => 0) ∧
        (basisVec k, fun _ => 0) ≠ thickSeqMod.zero ∧
        cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (basisVec k, fun _ => 0) =
          thickSeqMod.zero) ∧
      ¬ IsCartanSemisimple (thickVerma lam) ∧
      ¬ ∃ s : SL2Hom (stdVerma lam) (thickVerma lam),
        ∀ u, (thickProj lam).toFun (s.toFun u) = u) ∧
    -- Part 3: Nilsson U(h)-free module has no eigenvector supported on ≥ 2 points
    ((∀ (p : Int → Int) (lam t₁ t₂ : Int),
        t₁ ≠ t₂ → p t₁ ≠ 0 → p t₂ ≠ 0 → nilssonRep.H p ≠ intFunMod.smul lam p) ∧
      (∀ lam : Int, nilssonRep.H (fun _ => 1) ≠ intFunMod.smul lam (fun _ => 1))) ∧
    -- Part 4: Ordinary Verma module M(λ) has semisimple Cartan action
    (∀ lam : Int, IsCartanSemisimple (stdVerma lam)) := by
  sorry

end OMA.S_mo_442916
