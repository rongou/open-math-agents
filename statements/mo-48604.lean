import Mathlib.Logic.Basic

namespace OMA.S_mo_48604

/-- Concrete commutative ring operations on a carrier type A. -/
structure RingData (A : Type) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A

/-- Ring axioms needed for formal power series A[[t]] and truncated polynomial rings A[t]/(t^m). -/
def IsRing {A : Type} (Rg : RingData A) : Prop :=
  (∀ x : A, Rg.add Rg.zero x = x) ∧
  (∀ x : A, Rg.add x Rg.zero = x) ∧
  (∀ x : A, Rg.add x (Rg.neg x) = Rg.zero) ∧
  (∀ x : A, Rg.mul x Rg.one = x) ∧
  (∀ x : A, Rg.mul Rg.one x = x) ∧
  (∀ x : A, Rg.mul x Rg.zero = Rg.zero)

/-- Bounded finite sum sum_{k=0}^{n-1} f(k) in a ring. -/
def finSum {A : Type} (Rg : RingData A) : (n : Nat) → ((k : Nat) → k < n → A) → A
  | 0, _ => Rg.zero
  | n + 1, f =>
      Rg.add (finSum Rg n (fun k hk => f k (Nat.lt_succ_of_lt hk))) (f n (Nat.lt_succ_self n))

/-- Multiplicative identity 1 in the formal power series ring A[[t]] = (Nat -> A). -/
def fpsOne {A : Type} (Rg : RingData A) : Nat → A :=
  fun n => if n = 0 then Rg.one else Rg.zero

/-- Coefficientwise addition in A[[t]]. -/
def fpsAdd {A : Type} (Rg : RingData A) (f g : Nat → A) : Nat → A :=
  fun n => Rg.add (f n) (g n)

/-- Cauchy product multiplication in A[[t]]: (f * g)_n = sum_{k=0}^n f_k * g_{n-k}. -/
def fpsMul {A : Type} (Rg : RingData A) (f g : Nat → A) : Nat → A :=
  fun n => finSum Rg (n + 1) (fun k _ => Rg.mul (f k) (g (n - k)))

/-- Truncation map A[[t]] -> A[t]/(t^m) zeroing all coefficients of degree >= m. -/
def trunc {A : Type} (Rg : RingData A) (m : Nat) (f : Nat → A) : Nat → A :=
  fun n => if n < m then f n else Rg.zero

/-- Recursive left inverse in A[[t]] of any power series f with constant term f(0) = 1. -/
def fpsInvUnit {A : Type} (Rg : RingData A) (f : Nat → A) : Nat → A
  | 0 => Rg.one
  | n + 1 => Rg.neg (finSum Rg (n + 1) (fun k _ => Rg.mul (fpsInvUnit Rg f k) (f (n + 1 - k))))

/-- Indeterminate t in A[[t]]. -/
def fpsT {A : Type} (Rg : RingData A) : Nat → A :=
  fun n => if n = 1 then Rg.one else Rg.zero

/-- Natural-number power f^m in A[[t]]. -/
def fpsPow {A : Type} (Rg : RingData A) (f : Nat → A) : Nat → (Nat → A)
  | 0 => fpsOne Rg
  | m + 1 => fpsMul Rg (fpsPow Rg f m) f

/-- Concrete ring structure on Int. -/
def intRing : RingData Int :=
  ⟨0, 1, (· + ·), (- ·), (· * ·)⟩

/-- Concrete power series 1 - t in Z[[t]]. -/
def oneMinusT : Nat → Int :=
  fun n => if n = 0 then 1 else if n = 1 then -1 else 0

/-- Concrete geometric series sum_{n >= 0} t^n in Z[[t]]. -/
def geomSeries : Nat → Int :=
  fun _ => 1

/-- Main theorem for mo-48604 (Direct limit colim_m Spec A[t]/(t^m) vs Spec A[[t]]):
    1. Exact universal property in Aff = Ring^op (lim_m A[t]/(t^m) = A[[t]]):
       for any ring A, any ring B, and any compatible system of ring homomorphisms
       phi_m : B -> A[t]/(t^m) (supported in degrees < m and satisfying trunc m (phi_(m+1) b) = phi_m b),
       there exists a unique ring homomorphism Phi : B -> A[[t]] whose truncation at every level m
       is phi_m; moreover, trunc m respects fpsAdd and fpsMul.
    2. Jacobson radical and local/field reduction (why A = k reduces from Sch to Aff):
       (a) every power series f in A[[t]] with constant term f(0) = 1 (in particular 1 + t*g)
           is invertible in A[[t]] via fpsInvUnit (so t lies in the Jacobson radical of A[[t]]);
       (b) the m-th power of t in A[[t]] vanishes under trunc m (t^m = 0 in A[t]/(t^m)),
           showing t is nilpotent in every A[t]/(t^m) (so Spec k[t]/(t^m) has a single point).
    3. Concrete separation witness between Spec Z[[t]] and Spec Z[t]:
       (a) geomSeries * oneMinusT = 1 in Z[[t]] (so 1 - t is a unit in Z[[t]]);
       (b) no polynomial p in Z[t] (finitely supported Nat -> Int) satisfies p * oneMinusT = 1
           (showing Z[[t]] strictly enlarges Z[t] with the formal inverse of 1 - t). -/
theorem main :
    (∀ {A B : Type} (RA : RingData A) (RB : RingData B),
      IsRing RA →
      (∀ (m : Nat) (f g : Nat → A),
        trunc RA m (fpsAdd RA f g) = trunc RA m (fpsAdd RA (trunc RA m f) (trunc RA m g)) ∧
        trunc RA m (fpsMul RA f g) = trunc RA m (fpsMul RA (trunc RA m f) (trunc RA m g))) ∧
      (∀ (phi : Nat → B → (Nat → A)),
        (∀ m b, trunc RA m (phi m b) = phi m b) →
        (∀ m b, trunc RA m (phi (m + 1) b) = phi m b) →
        (∀ m, phi m RB.one = trunc RA m (fpsOne RA)) →
        (∀ m x y, phi m (RB.add x y) = trunc RA m (fpsAdd RA (phi m x) (phi m y))) →
        (∀ m x y, phi m (RB.mul x y) = trunc RA m (fpsMul RA (phi m x) (phi m y))) →
        ∃ Phi : B → (Nat → A),
          (Phi RB.one = fpsOne RA ∧
           (∀ x y, Phi (RB.add x y) = fpsAdd RA (Phi x) (Phi y)) ∧
           (∀ x y, Phi (RB.mul x y) = fpsMul RA (Phi x) (Phi y)) ∧
           (∀ m b, trunc RA m (Phi b) = phi m b)) ∧
          (∀ Psi : B → (Nat → A), (∀ m b, trunc RA m (Psi b) = phi m b) → Psi = Phi))) ∧
    (∀ {A : Type} (RA : RingData A),
      IsRing RA →
      (∀ f : Nat → A, f 0 = RA.one → fpsMul RA (fpsInvUnit RA f) f = fpsOne RA) ∧
      (∀ m : Nat, trunc RA m (fpsPow RA (fpsT RA) m) = fun _ => RA.zero)) ∧
    (fpsMul intRing geomSeries oneMinusT = fpsOne intRing ∧
      ∀ p : Nat → Int, (∃ d : Nat, ∀ n : Nat, d ≤ n → p n = 0) →
        fpsMul intRing p oneMinusT ≠ fpsOne intRing) := by
  sorry

end OMA.S_mo_48604
