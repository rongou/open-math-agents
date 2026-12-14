import Mathlib.Logic.Basic

namespace OMA.S_mo_339279

-- Finite sum of Int-valued functions on {0, ..., n - 1}.
def sumInt : (n : Nat) -> (Nat -> Int) -> Int
  | 0, _ => 0
  | k + 1, f => sumInt k f + f k

-- Concrete split symmetric bilinear form on Z^{2n + 1} = Z^n x Z x Z^n:
--   B((x, y, z), (x', y', z')) = 2 * y * y' + sum_{k=0}^{n-1} (x_k * z'_k + z_k * x'_k).
def splitForm (n : Nat)
    (p q : (Fin n -> Int) × Int × (Fin n -> Int)) : Int :=
  2 * p.2.1 * q.2.1 +
    sumInt n (fun k =>
      if hk : k < n then
        p.1 ⟨k, hk⟩ * q.2.2 ⟨k, hk⟩ + p.2.2 ⟨k, hk⟩ * q.1 ⟨k, hk⟩
      else 0)

-- Concrete row i of the n x (2n + 1) matrix M(A, v) = (I_n | v | A - v * v^T)
-- parametrizing the affine big cell of the orthogonal Grassmannian OG(n, 2n + 1).
def ogRow (n : Nat) (A : Fin n -> Fin n -> Int) (v : Fin n -> Int)
    (i : Fin n) : (Fin n -> Int) × Int × (Fin n -> Int) :=
  (fun j => if j = i then 1 else 0,
   v i,
   fun j => A i j - v i * v j)

-- Skew-symmetry of an n x n integer matrix A: A_{i,j} + A_{j,i} = 0 for all i, j.
def IsSkewSymm (n : Nat) (A : Fin n -> Fin n -> Int) : Prop :=
  forall i j : Fin n, A i j + A j i = 0

-- Explicit 2x2, 3x3, and 4x4 matrix determinants on Fin k -> Fin k -> Int.
def det2 (M : Fin 2 -> Fin 2 -> Int) : Int :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

def det3 (M : Fin 3 -> Fin 3 -> Int) : Int :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

def det4 (M : Fin 4 -> Fin 4 -> Int) : Int :=
  let minor (c0 c1 c2 : Fin 4) : Int :=
    det3 (fun r c =>
      let row : Fin 4 := match r.1 with | 0 => 1 | 1 => 2 | _ => 3
      let col : Fin 4 := match c.1 with | 0 => c0 | 1 => c1 | _ => c2
      M row col)
  M 0 0 * minor 1 2 3 - M 0 1 * minor 0 2 3 + M 0 2 * minor 0 1 3 - M 0 3 * minor 0 1 2

-- Generic 3x3 skew-symmetric matrix and rank-1 perturbation C = A - v * v^T.
def skew3 (a01 a02 a12 : Int) (i j : Fin 3) : Int :=
  match i.1, j.1 with
  | 0, 1 => a01
  | 0, 2 => a02
  | 1, 0 => -a01
  | 1, 2 => a12
  | 2, 0 => -a02
  | 2, 1 => -a12
  | _, _ => 0

def matC3 (a01 a02 a12 : Int) (v : Fin 3 -> Int) : Fin 3 -> Fin 3 -> Int :=
  fun i j => skew3 a01 a02 a12 i j - v i * v j

-- Principal 2x2 submatrix of a 3x3 matrix indexed by {i, j}.
def sub2of3 (M : Fin 3 -> Fin 3 -> Int) (i j : Fin 3) (r c : Fin 2) : Int :=
  match r.1, c.1 with
  | 0, 0 => M i i
  | 0, 1 => M i j
  | 1, 0 => M j i
  | _, _ => M j j

-- Generic 4x4 skew-symmetric matrix and rank-1 perturbation C = A - v * v^T.
def skew4 (a01 a02 a03 a12 a13 a23 : Int) (i j : Fin 4) : Int :=
  match i.1, j.1 with
  | 0, 1 => a01
  | 0, 2 => a02
  | 0, 3 => a03
  | 1, 0 => -a01
  | 1, 2 => a12
  | 1, 3 => a13
  | 2, 0 => -a02
  | 2, 1 => -a12
  | 2, 3 => a23
  | 3, 0 => -a03
  | 3, 1 => -a13
  | 3, 2 => -a23
  | _, _ => 0

def matC4 (a01 a02 a03 a12 a13 a23 : Int) (v : Fin 4 -> Int) : Fin 4 -> Fin 4 -> Int :=
  fun i j => skew4 a01 a02 a03 a12 a13 a23 i j - v i * v j

-- Principal Pfaffian of the 4x4 skew-symmetric matrix skew4.
def pfaff4 (a01 a02 a03 a12 a13 a23 : Int) : Int :=
  a01 * a23 - a02 * a13 + a03 * a12

-- Augmented 4x4 Pfaffian pf_{0,1,2}(A, v) = Pf([[0, -v^T], [v, A]]) for type B_3.
def augPfaff3 (a01 a02 a12 : Int) (v : Fin 3 -> Int) : Int :=
  pfaff4 (-v 0) (-v 1) (-v 2) a01 a02 a12

theorem main :
    -- Part 1 (General type B_n affine chart of OG(n, 2n + 1)):
    -- For every n, A, v: the n rows of M(A, v) = (I_n | v | A - v*v^T) are pairwise
    -- isotropic for the split quadratic form B_{2n+1} iff A is skew-symmetric, and they
    -- are always linearly independent (spanning an n-dimensional subspace).
    (forall (n : Nat) (A : Fin n -> Fin n -> Int) (v : Fin n -> Int),
      ((forall i j : Fin n, splitForm n (ogRow n A v i) (ogRow n A v j) = 0) <->
        IsSkewSymm n A) /\
      (forall c : Fin n -> Int,
        (forall j : Fin n, sumInt n (fun k =>
          if hk : k < n then c ⟨k, hk⟩ * (ogRow n A v ⟨k, hk⟩).1 j else 0) = 0) ->
        forall j : Fin n, c j = 0)) /\
    -- Part 2 (Type B_3 complete realization -- all 2^3 = 8 generalized minors as Pfaffians):
    -- Every maximal minor det((A - v*v^T)_{J,J}) equals (-1)^{|J|} * (p_J(A, v))^2 where
    -- p_J is the principal Pfaffian of A (|J| even) or augmented Pfaffian of [[0,-v^T],[v,A]]
    -- (|J| odd), and the 8 spinor coordinates satisfy the Cartan pure spinor quadric on OG(3,7).
    (forall (a01 a02 a12 : Int) (v : Fin 3 -> Int),
      let C := matC3 a01 a02 a12 v;
      let p123 := augPfaff3 a01 a02 a12 v;
      -(C 0 0) = v 0 * v 0 /\
      -(C 1 1) = v 1 * v 1 /\
      -(C 2 2) = v 2 * v 2 /\
      det2 (sub2of3 C 0 1) = a01 * a01 /\
      det2 (sub2of3 C 0 2) = a02 * a02 /\
      det2 (sub2of3 C 1 2) = a12 * a12 /\
      -(det3 C) = p123 * p123 /\
      1 * p123 + v 0 * a12 - v 1 * a02 + v 2 * a01 = 0) /\
    -- Part 3 (Type B_4 4x4 Pfaffian-square identity in 10 independent variables):
    -- For every 4x4 skew-symmetric matrix A and vector v in Z^4, the 4x4 maximal minor
    -- det(A - v*v^T) is independent of v and equals Pf(A)^2 = (a01*a23 - a02*a13 + a03*a12)^2.
    (forall (a01 a02 a03 a12 a13 a23 : Int) (v : Fin 4 -> Int),
      det4 (matC4 a01 a02 a03 a12 a13 a23 v) =
        pfaff4 a01 a02 a03 a12 a13 a23 * pfaff4 a01 a02 a03 a12 a13 a23) := by
  sorry

end OMA.S_mo_339279
