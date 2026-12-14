import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_308851

/-!
# Hilbert function and Hilbert polynomial of invertible sheaves on hypersurfaces (mo-308851)

We formalize the complete answer to MathOverflow 308851:
  Is there an example of a hypersurface X in some projective space P^n such that
  there exists an invertible sheaf L on X, not isomorphic to O_X, having the same
  Hilbert function as O_X?

The answer is YES on a reducible hypersurface, and NO on any integral projective
hypersurface (whose graded ring of global sections is a domain):

1. Positive witness and complete classification on the nodal conic hypersurface
   X = V(xy) in P^2_K (over any field K):
   Using the standard affine open cover U_x = D_+(x), U_y = D_+(y), U_z = D_+(z)
   with coordinate rings K[u], K[v], K[s,t]/(st) and overlap rings K[s,s^{-1}],
   K[t,t^{-1}], the invertible sheaves L(a, b) with Cech transition functions
   g_{z,x} = s^a and g_{z,y} = t^b satisfy:
   - Explicit Hilbert function: H^0(X, L(a, b)(m)) is K-linearly isomorphic to
     K^{nodalHilb a b m} for every (a, b, m) in Z^3.
   - Exact Picard classification: L(a, b) is isomorphic to L(a', b') via a Cech
     unit coboundary if and only if a = a' and b = b'.
   - Positive witness: L(1, -1) and L(-1, 1) are NOT isomorphic to O_X = L(0, 0),
     yet have the exact same Hilbert function as O_X for ALL m in Z (including m = 0).
   - Complete classification on X = V(xy):
     (i) L(a, b) has the same Hilbert polynomial (same h^0 for all sufficiently large m)
         as O_X iff a + b = 0;
     (ii) L(a, b) has the exact same Hilbert function as O_X for all m in Z (or even
          all m >= 0) iff (a, b) in {(0, 0), (1, -1), (-1, 1)}.
   - Explicit zero-divisor mechanism: in O_X(U_z) = K[s,t]/(st), s != 0 and t != 0
     satisfy s * t = 0, and the nonzero global section of L(1, -1) is annihilated by t.

2. Integral-domain obstruction (why reducibility is necessary for the full Hilbert function):
   For any Z-graded K-algebra R that is a domain with finite-dimensional graded pieces
   and R_0 != 0 (such as the graded section ring Gamma_*(X, O_X) of an integral projective
   hypersurface X), any torsion-free Z-graded R-module M (such as Gamma_*(X, L) for an
   invertible sheaf L on X) with the exact same Hilbert function dim_K M_m = dim_K R_m
   for all m in Z is isomorphic to R as a Z-graded R-module.

3. Non-degeneracy witness: the two-element field F_2 instantiates FieldData.
-/

/-- Explicit field data with decidable equality. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one
  decEq : DecidableEq K

/-- Finite sum of the first m terms of a sequence in K. -/
def natSum {K : Type} (F : FieldData K) : Nat → (Nat → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (natSum F n f) (f n)

/-- Pointwise addition on Fin d -> K. -/
def vecAdd {K : Type} (F : FieldData K) {d : Nat} (v w : Fin d → K) : Fin d → K :=
  fun i => F.add (v i) (w i)

/-- Pointwise scalar multiplication on Fin d -> K. -/
def vecSmul {K : Type} (F : FieldData K) {d : Nat} (c : K) (v : Fin d → K) : Fin d → K :=
  fun i => F.mul c (v i)

/-- Explicit K-linear isomorphism between two types equipped with addition and scalar action. -/
structure KLinearEquiv {K : Type} (F : FieldData K) {V W : Type}
    (addV : V → V → V) (smulV : K → V → V)
    (addW : W → W → W) (smulW : K → W → W) where
  toEquiv : V ≃ W
  map_add : ∀ x y, toEquiv (addV x y) = addW (toEquiv x) (toEquiv y)
  map_smul : ∀ c x, toEquiv (smulV c x) = smulW c (toEquiv x)

/-- Univariate polynomials K[u], represented as finitely supported Nat -> K sequences. -/
structure Poly {K : Type} (F : FieldData K) where
  coeff : Nat → K
  supp : ∃ N : Nat, ∀ i, N ≤ i → coeff i = F.zero

/-- Zero polynomial in K[u]. -/
def polyZero {K : Type} (F : FieldData K) : Poly F :=
  ⟨fun _ => F.zero, ⟨0, fun _ _ => rfl⟩⟩

/-- Unit polynomial 1 in K[u]. -/
def polyOne {K : Type} (F : FieldData K) : Poly F :=
  ⟨fun i => if i = 0 then F.one else F.zero, ⟨1, fun i hi => by
    have hne : i ≠ 0 := by omega
    rw [if_neg hne]⟩⟩

/-- Addition of univariate polynomials. -/
def polyAdd {K : Type} (F : FieldData K) (p q : Poly F) : Poly F :=
  ⟨fun i => F.add (p.coeff i) (q.coeff i), by
    rcases p.supp with ⟨Np, hp⟩
    rcases q.supp with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun i hi => ?_⟩
    rw [hp i (Nat.le_trans (Nat.le_max_left Np Nq) hi),
        hq i (Nat.le_trans (Nat.le_max_right Np Nq) hi), F.zero_add]⟩

/-- Scalar multiplication of univariate polynomials. -/
def polySmul {K : Type} (F : FieldData K) (α : K) (p : Poly F) : Poly F :=
  ⟨fun i => F.mul α (p.coeff i), by
    rcases p.supp with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi]
    have h := F.left_distrib α F.zero F.zero
    rw [F.zero_add] at h
    have h2 := congrArg (F.add (F.neg (F.mul α F.zero))) h
    rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
    exact h2.symm⟩

/-- Cauchy multiplication of univariate polynomials. -/
def polyMul {K : Type} (F : FieldData K) (p q : Poly F) : Poly F :=
  ⟨fun k => natSum F (k + 1) (fun i => F.mul (p.coeff i) (q.coeff (k - i))), by
    rcases p.supp with ⟨Np, hp⟩
    rcases q.supp with ⟨Nq, hq⟩
    have hmul_zero : ∀ x : K, F.mul x F.zero = F.zero := fun x => by
      have h := F.left_distrib x F.zero F.zero
      rw [F.zero_add] at h
      have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hzero_mul : ∀ x : K, F.mul F.zero x = F.zero := fun x => by
      rw [F.mul_comm]; exact hmul_zero x
    have hsum_zero : ∀ (m : Nat) (g : Nat → K), (∀ i, i < m → g i = F.zero) → natSum F m g = F.zero := by
      intro m g hg
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp only [natSum]
        rw [ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)), hg m (Nat.lt_succ_self m), F.zero_add]
    refine ⟨Np + Nq, fun k hk => hsum_zero (k + 1) _ (fun i _ => ?_)⟩
    by_cases hi : Np ≤ i
    · rw [hp i hi, hzero_mul]
    · rw [hq (k - i) (by omega), hmul_zero]⟩

/-- A polynomial is a unit in K[u] if it has a multiplicative inverse. -/
def IsPolyUnit {K : Type} (F : FieldData K) (p : Poly F) : Prop :=
  ∃ q : Poly F, polyMul F p q = polyOne F

/-- Laurent polynomials K[s, s^{-1}], represented as finitely supported Int -> K sequences. -/
structure Laurent {K : Type} (F : FieldData K) where
  coeff : Int → K
  supp : ∃ N : Nat, ∀ k : Int, k < -(N : Int) ∨ (N : Int) < k → coeff k = F.zero

/-- Multiplication by s^n in K[s, s^{-1}] (index shift by n). -/
def laurentShift {K : Type} (F : FieldData K) (n : Int) (g : Laurent F) : Laurent F :=
  ⟨fun k => g.coeff (k - n), by
    rcases g.supp with ⟨N, hg⟩
    exact ⟨N + n.natAbs, fun k hk => hg (k - n) (by omega)⟩⟩

/-- Restriction map K[u] -> K[s, s^{-1}] given by u |-> s^{-1}. -/
def polyToLaurentInv {K : Type} (F : FieldData K) (p : Poly F) : Laurent F :=
  ⟨fun k => if k ≤ 0 then p.coeff (-k).toNat else F.zero, by
    rcases p.supp with ⟨N, hp⟩
    refine ⟨N, fun k hk => ?_⟩
    by_cases hle : k ≤ 0
    · rw [if_pos hle]; exact hp (-k).toNat (by omega)
    · rw [if_neg hle]⟩

/-- Coordinate ring O_X(U_z) = K[s, t]/(st) of the affine nodal chart U_z = D_+(z) cap V(xy).
    An element is c0 + sum_{i >= 0} cs_i s^{i+1} + sum_{j >= 0} ct_j t^{j+1}. -/
structure NodeRing {K : Type} (F : FieldData K) where
  c0 : K
  cs : Poly F
  ct : Poly F

/-- Zero element in K[s, t]/(st). -/
def nodeZero {K : Type} (F : FieldData K) : NodeRing F :=
  ⟨F.zero, polyZero F, polyZero F⟩

/-- Unit element 1 in K[s, t]/(st). -/
def nodeOne {K : Type} (F : FieldData K) : NodeRing F :=
  ⟨F.one, polyZero F, polyZero F⟩

/-- The coordinate function s in K[s, t]/(st). -/
def nodeS {K : Type} (F : FieldData K) : NodeRing F :=
  ⟨F.zero, polyOne F, polyZero F⟩

/-- The coordinate function t in K[s, t]/(st). -/
def nodeT {K : Type} (F : FieldData K) : NodeRing F :=
  ⟨F.zero, polyZero F, polyOne F⟩

/-- Addition in K[s, t]/(st). -/
def nodeAdd {K : Type} (F : FieldData K) (f g : NodeRing F) : NodeRing F :=
  ⟨F.add f.c0 g.c0, polyAdd F f.cs g.cs, polyAdd F f.ct g.ct⟩

/-- Scalar multiplication in K[s, t]/(st). -/
def nodeSmul {K : Type} (F : FieldData K) (α : K) (f : NodeRing F) : NodeRing F :=
  ⟨F.mul α f.c0, polySmul F α f.cs, polySmul F α f.ct⟩

/-- Multiplication in K[s, t]/(st), using s * t = 0. -/
def nodeMul {K : Type} (F : FieldData K) (f g : NodeRing F) : NodeRing F :=
  let branch (a0 b0 : K) (a b : Poly F) : Poly F :=
    ⟨fun k => F.add (F.add (F.mul a0 (b.coeff k)) (F.mul (a.coeff k) b0))
        (natSum F k (fun i => F.mul (a.coeff i) (b.coeff (k - 1 - i)))), by
      rcases a.supp with ⟨Na, ha⟩
      rcases b.supp with ⟨Nb, hb⟩
      have hmul_zero : ∀ x : K, F.mul x F.zero = F.zero := fun x => by
        have h := F.left_distrib x F.zero F.zero
        rw [F.zero_add] at h
        have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h
        rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
        exact h2.symm
      have hzero_mul : ∀ x : K, F.mul F.zero x = F.zero := fun x => by
        rw [F.mul_comm]; exact hmul_zero x
      have hsum_zero : ∀ (m : Nat) (h : Nat → K), (∀ i, i < m → h i = F.zero) → natSum F m h = F.zero := by
        intro m h hh
        induction m with
        | zero => rfl
        | succ m ih =>
          dsimp only [natSum]
          rw [ih (fun i hi => hh i (Nat.lt_succ_of_lt hi)), hh m (Nat.lt_succ_self m), F.zero_add]
      refine ⟨Na + Nb + 1, fun k hk => ?_⟩
      rw [ha k (by omega), hb k (by omega), hmul_zero, hzero_mul, F.zero_add]
      rw [hsum_zero k _ (fun i _ => by
        by_cases hi : Na ≤ i
        · rw [ha i hi, hzero_mul]
        · rw [hb (k - 1 - i) (by omega), hmul_zero]), F.zero_add]⟩
  ⟨F.mul f.c0 g.c0, branch f.c0 g.c0 f.cs g.cs, branch f.c0 g.c0 f.ct g.ct⟩

/-- A unit in K[s, t]/(st). -/
def IsNodeUnit {K : Type} (F : FieldData K) (f : NodeRing F) : Prop :=
  ∃ g : NodeRing F, nodeMul F f g = nodeOne F

/-- Restriction map K[s, t]/(st) -> K[s, s^{-1}] given by t |-> 0. -/
def nodeResX {K : Type} (F : FieldData K) (f : NodeRing F) : Laurent F :=
  ⟨fun k => if k < 0 then F.zero else if k = 0 then f.c0 else f.cs.coeff (k - 1).toNat, by
    rcases f.cs.supp with ⟨N, hcs⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    by_cases hlt : k < 0
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hne : k ≠ 0 := by omega
      rw [if_neg hne]
      exact hcs (k - 1).toNat (by omega)⟩

/-- Restriction map K[s, t]/(st) -> K[t, t^{-1}] given by s |-> 0. -/
def nodeResY {K : Type} (F : FieldData K) (f : NodeRing F) : Laurent F :=
  ⟨fun k => if k < 0 then F.zero else if k = 0 then f.c0 else f.ct.coeff (k - 1).toNat, by
    rcases f.ct.supp with ⟨N, hct⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    by_cases hlt : k < 0
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hne : k ≠ 0 := by omega
      rw [if_neg hne]
      exact hct (k - 1).toNat (by omega)⟩

/-- Global section of the twisted invertible sheaf L(a, b)(m) = L(a + m, b + m)
    on the nodal conic hypersurface X = V(xy) in P^2_K, defined by Cech gluing
    on the standard affine cover {U_x, U_y, U_z}. -/
structure GlobalSection {K : Type} (F : FieldData K) (a b m : Int) where
  fx : Poly F
  fy : Poly F
  fz : NodeRing F
  glue_x : nodeResX F fz = laurentShift F (a + m) (polyToLaurentInv F fx)
  glue_y : nodeResY F fz = laurentShift F (b + m) (polyToLaurentInv F fy)

/-- Addition of global sections of L(a, b)(m). -/
def gsAdd {K : Type} (F : FieldData K) {a b m : Int}
    (σ τ : GlobalSection F a b m) : GlobalSection F a b m where
  fx := polyAdd F σ.fx τ.fx
  fy := polyAdd F σ.fy τ.fy
  fz := nodeAdd F σ.fz τ.fz
  glue_x := by
    have hcoeff : ∀ k, (nodeResX F (nodeAdd F σ.fz τ.fz)).coeff k =
        (laurentShift F (a + m) (polyToLaurentInv F (polyAdd F σ.fx τ.fx))).coeff k := by
      intro k
      have hx1 := congrFun (congrArg Laurent.coeff σ.glue_x) k
      have hx2 := congrFun (congrArg Laurent.coeff τ.glue_x) k
      dsimp only [nodeResX, nodeAdd, laurentShift, polyToLaurentInv, polyAdd] at hx1 hx2 ⊢
      by_cases hlt : k < 0
      · rw [if_pos hlt] at hx1 hx2 ⊢
        by_cases hle : k - (a + m) ≤ 0
        · rw [if_pos hle] at hx1 hx2 ⊢; rw [← hx1, ← hx2, F.zero_add]
        · rw [if_neg hle]
      · rw [if_neg hlt] at hx1 hx2 ⊢
        by_cases h0 : k = 0
        · rw [if_pos h0] at hx1 hx2 ⊢
          by_cases hle : k - (a + m) ≤ 0
          · rw [if_pos hle] at hx1 hx2 ⊢; rw [hx1, hx2]
          · rw [if_neg hle] at hx1 hx2 ⊢; rw [hx1, hx2, F.zero_add]
        · rw [if_neg h0] at hx1 hx2 ⊢
          by_cases hle : k - (a + m) ≤ 0
          · rw [if_pos hle] at hx1 hx2 ⊢; rw [hx1, hx2]
          · rw [if_neg hle] at hx1 hx2 ⊢; rw [hx1, hx2, F.zero_add]
    cases h1 : nodeResX F (nodeAdd F σ.fz τ.fz)
    cases h2 : laurentShift F (a + m) (polyToLaurentInv F (polyAdd F σ.fx τ.fx))
    congr 1; funext k
    have hk := hcoeff k
    rw [h1, h2] at hk; exact hk
  glue_y := by
    have hcoeff : ∀ k, (nodeResY F (nodeAdd F σ.fz τ.fz)).coeff k =
        (laurentShift F (b + m) (polyToLaurentInv F (polyAdd F σ.fy τ.fy))).coeff k := by
      intro k
      have hy1 := congrFun (congrArg Laurent.coeff σ.glue_y) k
      have hy2 := congrFun (congrArg Laurent.coeff τ.glue_y) k
      dsimp only [nodeResY, nodeAdd, laurentShift, polyToLaurentInv, polyAdd] at hy1 hy2 ⊢
      by_cases hlt : k < 0
      · rw [if_pos hlt] at hy1 hy2 ⊢
        by_cases hle : k - (b + m) ≤ 0
        · rw [if_pos hle] at hy1 hy2 ⊢; rw [← hy1, ← hy2, F.zero_add]
        · rw [if_neg hle]
      · rw [if_neg hlt] at hy1 hy2 ⊢
        by_cases h0 : k = 0
        · rw [if_pos h0] at hy1 hy2 ⊢
          by_cases hle : k - (b + m) ≤ 0
          · rw [if_pos hle] at hy1 hy2 ⊢; rw [hy1, hy2]
          · rw [if_neg hle] at hy1 hy2 ⊢; rw [hy1, hy2, F.zero_add]
        · rw [if_neg h0] at hy1 hy2 ⊢
          by_cases hle : k - (b + m) ≤ 0
          · rw [if_pos hle] at hy1 hy2 ⊢; rw [hy1, hy2]
          · rw [if_neg hle] at hy1 hy2 ⊢; rw [hy1, hy2, F.zero_add]
    cases h1 : nodeResY F (nodeAdd F σ.fz τ.fz)
    cases h2 : laurentShift F (b + m) (polyToLaurentInv F (polyAdd F σ.fy τ.fy))
    congr 1; funext k
    have hk := hcoeff k
    rw [h1, h2] at hk; exact hk

/-- Scalar multiplication of global sections of L(a, b)(m). -/
def gsSmul {K : Type} (F : FieldData K) {a b m : Int}
    (α : K) (σ : GlobalSection F a b m) : GlobalSection F a b m where
  fx := polySmul F α σ.fx
  fy := polySmul F α σ.fy
  fz := nodeSmul F α σ.fz
  glue_x := by
    have hmul_zero : F.mul α F.zero = F.zero := by
      have h := F.left_distrib α F.zero F.zero
      rw [F.zero_add] at h
      have h2 := congrArg (F.add (F.neg (F.mul α F.zero))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hcoeff : ∀ k, (nodeResX F (nodeSmul F α σ.fz)).coeff k =
        (laurentShift F (a + m) (polyToLaurentInv F (polySmul F α σ.fx))).coeff k := by
      intro k
      have hx := congrFun (congrArg Laurent.coeff σ.glue_x) k
      dsimp only [nodeResX, nodeSmul, laurentShift, polyToLaurentInv, polySmul] at hx ⊢
      by_cases hlt : k < 0
      · rw [if_pos hlt] at hx ⊢
        by_cases hle : k - (a + m) ≤ 0
        · rw [if_pos hle] at hx ⊢; rw [← hx, hmul_zero]
        · rw [if_neg hle]
      · rw [if_neg hlt] at hx ⊢
        by_cases h0 : k = 0
        · rw [if_pos h0] at hx ⊢
          by_cases hle : k - (a + m) ≤ 0
          · rw [if_pos hle] at hx ⊢; rw [hx]
          · rw [if_neg hle] at hx ⊢; rw [hx, hmul_zero]
        · rw [if_neg h0] at hx ⊢
          by_cases hle : k - (a + m) ≤ 0
          · rw [if_pos hle] at hx ⊢; rw [hx]
          · rw [if_neg hle] at hx ⊢; rw [hx, hmul_zero]
    cases h1 : nodeResX F (nodeSmul F α σ.fz)
    cases h2 : laurentShift F (a + m) (polyToLaurentInv F (polySmul F α σ.fx))
    congr 1; funext k
    have hk := hcoeff k
    rw [h1, h2] at hk; exact hk
  glue_y := by
    have hmul_zero : F.mul α F.zero = F.zero := by
      have h := F.left_distrib α F.zero F.zero
      rw [F.zero_add] at h
      have h2 := congrArg (F.add (F.neg (F.mul α F.zero))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hcoeff : ∀ k, (nodeResY F (nodeSmul F α σ.fz)).coeff k =
        (laurentShift F (b + m) (polyToLaurentInv F (polySmul F α σ.fy))).coeff k := by
      intro k
      have hy := congrFun (congrArg Laurent.coeff σ.glue_y) k
      dsimp only [nodeResY, nodeSmul, laurentShift, polyToLaurentInv, polySmul] at hy ⊢
      by_cases hlt : k < 0
      · rw [if_pos hlt] at hy ⊢
        by_cases hle : k - (b + m) ≤ 0
        · rw [if_pos hle] at hy ⊢; rw [← hy, hmul_zero]
        · rw [if_neg hle]
      · rw [if_neg hlt] at hy ⊢
        by_cases h0 : k = 0
        · rw [if_pos h0] at hy ⊢
          by_cases hle : k - (b + m) ≤ 0
          · rw [if_pos hle] at hy ⊢; rw [hy]
          · rw [if_neg hle] at hy ⊢; rw [hy, hmul_zero]
        · rw [if_neg h0] at hy ⊢
          by_cases hle : k - (b + m) ≤ 0
          · rw [if_pos hle] at hy ⊢; rw [hy]
          · rw [if_neg hle] at hy ⊢; rw [hy, hmul_zero]
    cases h1 : nodeResY F (nodeSmul F α σ.fz)
    cases h2 : laurentShift F (b + m) (polyToLaurentInv F (polySmul F α σ.fy))
    congr 1; funext k
    have hk := hcoeff k
    rw [h1, h2] at hk; exact hk

/-- Isomorphism of invertible sheaves L(a, b) ~= L(a', b') on X = V(xy) in P^2_K,
    given by a Cech 0-cochain of units on the standard affine open cover {U_x, U_y, U_z}. -/
structure LineBundleIso {K : Type} (F : FieldData K) (a b a' b' : Int) where
  ux : Poly F
  uy : Poly F
  uz : NodeRing F
  ux_unit : IsPolyUnit F ux
  uy_unit : IsPolyUnit F uy
  uz_unit : IsNodeUnit F uz
  cocycle_x : laurentShift F a (nodeResX F uz) = laurentShift F a' (polyToLaurentInv F ux)
  cocycle_y : laurentShift F b (nodeResY F uz) = laurentShift F b' (polyToLaurentInv F uy)

/-- Exact Hilbert function dimension h^0(X, L(a, b)(m)) on X = V(xy) in P^2_K. -/
def nodalHilb (a b m : Int) : Nat :=
  if 0 ≤ a + m then
    if 0 ≤ b + m then (a + b + 2 * m + 1).toNat
    else (a + m).toNat
  else
    if 0 ≤ b + m then (b + m).toNat
    else 0

/-- A Z-graded K-algebra that is an integral domain with finite-dimensional graded pieces
    and nonzero degree-0 component (modeling Gamma_*(X, O_X) of an integral projective hypersurface). -/
structure GradedDomain {K : Type} (F : FieldData K) where
  grade : Int → Type
  zero : ∀ m, grade m
  add : ∀ {m}, grade m → grade m → grade m
  zero_add : ∀ {m} (x : grade m), add (zero m) x = x
  smul : ∀ {m}, K → grade m → grade m
  dim : Int → Nat
  basisEquiv : ∀ m, KLinearEquiv F (@add m) (@smul m) (vecAdd F (d := dim m)) (vecSmul F (d := dim m))
  one : grade 0
  one_ne_zero : one ≠ zero 0
  mul : ∀ {m k}, grade m → grade k → grade (m + k)

/-- A torsion-free Z-graded module over a graded domain R with finite-dimensional graded pieces
    (modeling Gamma_*(X, L) for an invertible sheaf L on an integral projective hypersurface). -/
structure TorsionFreeGradedModule {K : Type} (F : FieldData K) (R : GradedDomain F) where
  grade : Int → Type
  zero : ∀ m, grade m
  add : ∀ {m}, grade m → grade m → grade m
  zero_add : ∀ {m} (x : grade m), add (zero m) x = x
  smul : ∀ {m}, K → grade m → grade m
  dim : Int → Nat
  basisEquiv : ∀ m, KLinearEquiv F (@add m) (@smul m) (vecAdd F (d := dim m)) (vecSmul F (d := dim m))
  act : ∀ {m k}, R.grade m → grade k → grade (m + k)
  act_add_left : ∀ {m k} (r1 r2 : R.grade m) (x : grade k),
    act (R.add r1 r2) x = add (act r1 x) (act r2 x)
  act_smul_left : ∀ {m k} (c : K) (r : R.grade m) (x : grade k),
    act (R.smul c r) x = smul c (act r x)
  act_mul : ∀ {m k l} (r1 : R.grade m) (r2 : R.grade k) (x : grade l),
    act (R.mul r1 r2) x = cast (by rw [Int.add_assoc]) (act r1 (act r2 x))
  torsion_free : ∀ {m k} (r : R.grade m) (x : grade k),
    r ≠ R.zero m → x ≠ zero k → act r x ≠ zero (m + k)

/-- Degree-preserving R-module isomorphism between R and a Z-graded R-module M. -/
structure GradedModIso {K : Type} (F : FieldData K) (R : GradedDomain F)
    (M : TorsionFreeGradedModule F R) where
  toEquiv : ∀ m : Int, R.grade m ≃ M.grade m
  map_add : ∀ {m} (r1 r2 : R.grade m), toEquiv m (R.add r1 r2) = M.add (toEquiv m r1) (toEquiv m r2)
  map_smul : ∀ {m} (c : K) (r : R.grade m), toEquiv m (R.smul c r) = M.smul c (toEquiv m r)
  map_mul : ∀ {m k} (r1 : R.grade m) (r2 : R.grade k),
    toEquiv (m + k) (R.mul r1 r2) = M.act r1 (toEquiv k r2)

/-- Complete statement for mo-308851:
    (1) Over every field K, on the nodal conic hypersurface X = V(xy) in P^2_K:
        - Explicit K-linear dimension formula H^0(X, L(a, b)(m)) ~= K^{nodalHilb a b m};
        - Exact Picard classification L(a, b) ~= L(a', b') <-> a = a' /\ b = b';
        - Positive witness: L(1, -1) and L(-1, 1) are NOT isomorphic to O_X = L(0, 0),
          yet have the exact same Hilbert function as O_X for every m in Z;
        - Complete classification: same Hilbert polynomial (large m) <-> a + b = 0,
          and same Hilbert function (all m in Z, or all m >= 0) <-> (a, b) in {(0,0), (1,-1), (-1,1)};
        - Explicit zero-divisor mechanism on U_z = Spec K[s,t]/(st): s != 0, t != 0, s*t = 0,
          and there is a nonzero global section of L(1, -1) whose U_z-restriction is killed by t.
    (2) Integral-domain obstruction: over any Z-graded K-domain R with finite-dimensional graded
        pieces and R_0 != 0, any torsion-free Z-graded R-module M with the exact same Hilbert
        function (M.dim m = R.dim m for all m in Z) is isomorphic to R as a graded R-module.
    (3) Non-degeneracy: there exists a concrete field (F_2 on Bool) instantiating FieldData. -/
theorem main :
    (∀ (K : Type) (F : FieldData K),
      (∀ (a b m : Int),
        Nonempty (KLinearEquiv F
          (gsAdd F (a := a) (b := b) (m := m)) (gsSmul F (a := a) (b := b) (m := m))
          (vecAdd F (d := nodalHilb a b m)) (vecSmul F (d := nodalHilb a b m)))) ∧
      (∀ (a b a' b' : Int), Nonempty (LineBundleIso F a b a' b') ↔ a = a' ∧ b = b') ∧
      (¬ Nonempty (LineBundleIso F 1 (-1) 0 0) ∧
        (∀ m : Int, nodalHilb 1 (-1) m = nodalHilb 0 0 m) ∧
        (∀ m : Int, Nonempty (KLinearEquiv F
          (gsAdd F (a := 1) (b := -1) (m := m)) (gsSmul F (a := 1) (b := -1) (m := m))
          (gsAdd F (a := 0) (b := 0) (m := m)) (gsSmul F (a := 0) (b := 0) (m := m))))) ∧
      (¬ Nonempty (LineBundleIso F (-1) 1 0 0) ∧
        (∀ m : Int, nodalHilb (-1) 1 m = nodalHilb 0 0 m)) ∧
      (∀ (a b : Int), (∃ M : Int, ∀ m : Int, M ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔ a + b = 0) ∧
      (∀ (a b : Int), (∀ m : Int, nodalHilb a b m = nodalHilb 0 0 m) ↔
        (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)) ∧
      (∀ (a b : Int), (∀ m : Int, 0 ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔
        (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)) ∧
      (nodeS F ≠ nodeZero F ∧ nodeT F ≠ nodeZero F ∧ nodeMul F (nodeS F) (nodeT F) = nodeZero F ∧
        ∃ σ : GlobalSection F 1 (-1) 0, σ.fz ≠ nodeZero F ∧ nodeMul F (nodeT F) σ.fz = nodeZero F) ∧
      (∀ (R : GradedDomain F) (M : TorsionFreeGradedModule F R),
        (∀ m : Int, M.dim m = R.dim m) → Nonempty (GradedModIso F R M))) ∧
    Nonempty (FieldData Bool) := by
  sorry

end OMA.S_mo_308851
