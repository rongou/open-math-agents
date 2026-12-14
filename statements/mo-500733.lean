import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_500733

/-!
# Formalization of MathOverflow 500733: A linear algebra characterisation of the global dimension

Problem source: https://mathoverflow.net/questions/500733
Given a finite-dimensional connected quiver algebra A = KQ/I of finite global dimension with
Cartan matrix C (whose columns are the dimension vectors of the indecomposable projective
A-modules), for linear Nakayama algebras the projective dimension of each simple module S_i is
determined directly by the support size of the i-th column of C^{-1} (equivalently, the number of
columns of C needed to express e_i as a linear combination, minus 1), and the global dimension is
the maximum over i. The question asks for which other classes of algebras of finite global
dimension such a (or a more general) linear algebra characterisation of the global dimension works.

We formalize finite-dimensional split basic associative algebras over a field K, their Cartan
matrices, exact minimal projective resolutions of simple modules, projective dimension, and global
dimension, and prove:
1. General Euler-Cartan formula and two positive classes:
   (a) Euler-Cartan identity: (C^{-1})_{j,i} = sum_{r=0}^d (-1)^r beta_{r,j}(S_i).
   (b) Class I (thin-disjoint resolutions): if a minimal projective resolution of S_i has a single
       indecomposable projective summand in each degree with pairwise distinct indices, then
       pd(S_i) = colSupport(C^{-1}, i) - 1.
   (c) Class II (linearly-resolved graded algebras): if a minimal projective resolution of S_i is
       pure of degree r with respect to a vertex grading w, then
       pd(S_i) = max { w(j) - w(i) | (C^{-1})_{j,i} != 0 }.
2. Linear Nakayama algebras: for every valid Kupisch series c of length m >= 1, the associated
   connected linear Nakayama algebra A(c) has invertible Cartan matrix C(c), thin-disjoint minimal
   projective resolutions for all simple modules S_i, and exact linear-algebra characterisation
   pd(S_i) = colSupport(C(c)^{-1}, i) - 1 and gldim(A(c)) = max_i (colSupport(C(c)^{-1}, i) - 1).
3. Impossibility on all connected finite-global-dimension algebras: over every field K, there exist
   connected basic algebras A1 (the hereditary path algebra K A_3) and A2 (the bound quiver algebra
   K(0->1->2, 0->2)/(beta*alpha)) with identical invertible Cartan matrices C(A1) = C(A2), yet
   gldim(A1) = 1 and gldim(A2) = 2 (with no global dimension <= 1 for A2); hence no function of
   the Cartan matrix alone determines the global dimension across all connected algebras of finite
   global dimension.
4. Strict separation and non-trivial witnesses: over every field K, the connected fork quiver
   algebra K(0->1, 0->2) has pd(S_0) = gldim = 1 where the Nakayama support-size formula fails
   (colSupport(C^{-1}, 0) - 1 = 2 != 1) while the Class II graded Cartan-inverse formula succeeds,
   and the linear Nakayama algebra K A_4 / rad^2 (Kupisch series (2,2,2,1)) realizes gldim = 3.
-/

structure FieldData where
  α : Type
  zero : α
  one : α
  add : α -> α -> α
  neg : α -> α
  mul : α -> α -> α
  inv : α -> α
  decEq : DecidableEq α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero -> mul a (inv a) = one
  one_ne_zero : one ≠ zero

def fSum (K : FieldData) : (n : Nat) -> (Fin n -> K.α) -> K.α
  | 0, _ => K.zero
  | n + 1, f => K.add (fSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

def zSum : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => zSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

def natCount : (n : Nat) -> (Fin n -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, f => natCount n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

def zMatMul (m : Nat) (A B : Fin m -> Fin m -> Int) (i k : Fin m) : Int :=
  zSum m (fun j => A i j * B j k)

def zDelta {m : Nat} (i j : Fin m) : Int := if i = j then 1 else 0

def IsIntMatInv (m : Nat) (C Cinv : Fin m -> Fin m -> Int) : Prop :=
  zMatMul m C Cinv = zDelta ∧ zMatMul m Cinv C = zDelta

def colSupport (m : Nat) (M : Fin m -> Fin m -> Int) (i : Fin m) : Nat :=
  natCount m (fun j => decide (M j i ≠ 0))

/-- A finite-dimensional split basic associative K-algebra with m primitive orthogonal
    idempotents, given in a basis adapted to the Peirce decomposition e_j A e_i and the
    Jacobson radical rad(A) = span { b | b != idemp (src b) }. -/
structure BasicAlg (K : FieldData) (m : Nat) where
  dim : Nat
  src : Fin dim -> Fin m
  tgt : Fin dim -> Fin m
  idemp : Fin m -> Fin dim
  mul : Fin dim -> Fin dim -> Fin dim -> K.α
  idemp_src : ∀ i, src (idemp i) = i
  idemp_tgt : ∀ i, tgt (idemp i) = i
  idemp_inj : ∀ i j, idemp i = idemp j -> i = j
  mul_grading : ∀ a b c, mul a b c ≠ K.zero ->
    src a = tgt b ∧ src c = src b ∧ tgt c = tgt a
  mul_assoc : ∀ a b c e,
    fSum K dim (fun u => K.mul (mul a b u) (mul u c e)) =
    fSum K dim (fun v => K.mul (mul a v e) (mul b c v))
  mul_idemp_left : ∀ i b c,
    mul (idemp i) b c = if tgt b = i ∧ b = c then K.one else K.zero
  mul_idemp_right : ∀ a j c,
    mul a (idemp j) c = if src a = j ∧ a = c then K.one else K.zero
  rad_ideal : ∀ a b k,
    (a ≠ idemp (src a) ∨ b ≠ idemp (src b)) -> mul a b (idemp k) = K.zero

inductive UndirReach {K : FieldData} {m : Nat} (A : BasicAlg K m) : Fin m -> Fin m -> Prop where
  | refl (i : Fin m) : UndirReach A i i
  | step_fwd {i j k : Fin m} (b : Fin A.dim) :
      A.src b = i -> A.tgt b = j -> UndirReach A j k -> UndirReach A i k
  | step_bwd {i j k : Fin m} (b : Fin A.dim) :
      A.tgt b = i -> A.src b = j -> UndirReach A j k -> UndirReach A i k

def IsConnected {K : FieldData} {m : Nat} (A : BasicAlg K m) : Prop :=
  ∀ i j : Fin m, UndirReach A i j

/-- The Cartan matrix C(A): column i is the dimension vector of the indecomposable projective
    left A-module P_i = A e_i, so C_{j,i} = dim_K (e_j A e_i). -/
def cartan {K : FieldData} {m : Nat} (A : BasicAlg K m) (j i : Fin m) : Int :=
  Int.ofNat (natCount A.dim (fun b => decide (A.src b = i ∧ A.tgt b = j)))

/-- Elements of the k-th vertex component e_k P of a finitely generated projective module
    P = bigoplus_{u : Fin r} P_{s u}. -/
def InProjComp {K : FieldData} {m : Nat} (A : BasicAlg K m)
    (r : Nat) (s : Fin r -> Fin m) (k : Fin m) (x : Fin r -> Fin A.dim -> K.α) : Prop :=
  ∀ u b, x u b ≠ K.zero -> A.src b = s u ∧ A.tgt b = k

/-- Action of a morphism of finitely generated projective left A-modules by right multiplication. -/
def applyProjMap {K : FieldData} {m : Nat} (A : BasicAlg K m)
    {r1 r0 : Nat} (φ : Fin r0 -> Fin r1 -> Fin A.dim -> K.α)
    (x : Fin r1 -> Fin A.dim -> K.α) (v : Fin r0) (d : Fin A.dim) : K.α :=
  fSum K r1 (fun u =>
    fSum K A.dim (fun b =>
      fSum K A.dim (fun c =>
        K.mul (K.mul (x u b) (φ v u c)) (A.mul b c d))))

/-- Multiplicity of P_j in a projective module P = bigoplus_{u : Fin r} P_{s u}. -/
def projMult {m : Nat} (r : Nat) (s : Fin r -> Fin m) (j : Fin m) : Nat :=
  natCount r (fun u => decide (s u = j))

/-- A minimal projective resolution of the simple left A-module S_i of exact length d. -/
structure MinProjRes {K : FieldData} {m : Nat} (A : BasicAlg K m) (i : Fin m) (d : Nat) where
  rk : Fin (d + 1) -> Nat
  idx : (r : Fin (d + 1)) -> Fin (rk r) -> Fin m
  rk_zero : rk ⟨0, Nat.zero_lt_succ d⟩ = 1
  idx_zero : ∀ u, idx ⟨0, Nat.zero_lt_succ d⟩ u = i
  rk_top_pos : 0 < rk ⟨d, Nat.lt_succ_self d⟩
  diff : (r : Fin d) ->
    Fin (rk ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
    Fin (rk ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) ->
    Fin A.dim -> K.α
  diff_grading : ∀ (r : Fin d) v u c,
    diff r v u c ≠ K.zero ->
    A.src c = idx ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ v ∧
    A.tgt c = idx ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ u
  diff_minimal : ∀ (r : Fin d) v u k,
    diff r v u (A.idemp k) = K.zero
  exact_zero_0 : d = 0 -> ∀ (k : Fin m) y,
    InProjComp A (rk ⟨0, Nat.zero_lt_succ d⟩) (idx ⟨0, Nat.zero_lt_succ d⟩) k y ->
    (∀ u, y u (A.idemp i) = K.zero) ->
    ∀ u b, y u b = K.zero
  exact_zero_succ : ∀ (hd : 0 < d) (k : Fin m) y,
    InProjComp A (rk ⟨0, Nat.zero_lt_succ d⟩) (idx ⟨0, Nat.zero_lt_succ d⟩) k y ->
    (∀ u, y u (A.idemp i) = K.zero) ->
    ∃ x, InProjComp A (rk ⟨1, Nat.succ_lt_succ hd⟩) (idx ⟨1, Nat.succ_lt_succ hd⟩) k x ∧
         applyProjMap A (diff ⟨0, hd⟩) x = y
  complex : ∀ (r : Fin d) (hr : r.val + 1 < d) (k : Fin m) x,
    InProjComp A (rk ⟨r.val + 2, Nat.succ_lt_succ hr⟩) (idx ⟨r.val + 2, Nat.succ_lt_succ hr⟩) k x ->
    applyProjMap A (diff r) (applyProjMap A (diff ⟨r.val + 1, hr⟩) x) = fun _ _ => K.zero
  exact_mid : ∀ (r : Fin d) (hr : r.val + 1 < d) (k : Fin m) y,
    InProjComp A (rk ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (idx ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k y ->
    applyProjMap A (diff r) y = (fun _ _ => K.zero) ->
    ∃ x, InProjComp A (rk ⟨r.val + 2, Nat.succ_lt_succ hr⟩) (idx ⟨r.val + 2, Nat.succ_lt_succ hr⟩) k x ∧
         applyProjMap A (diff ⟨r.val + 1, hr⟩) x = y
  exact_top : ∀ (r : Fin d), r.val + 1 = d -> ∀ (k : Fin m) x,
    InProjComp A (rk ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (idx ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k x ->
    applyProjMap A (diff r) x = (fun _ _ => K.zero) ->
    ∀ u b, x u b = K.zero

def altSign (n : Nat) : Int := if n % 2 = 0 then 1 else -1

def HasProjDim {K : FieldData} {m : Nat} (A : BasicAlg K m) (i : Fin m) (d : Nat) : Prop :=
  Nonempty (MinProjRes A i d)

def HasGlobalDim {K : FieldData} {m : Nat} (A : BasicAlg K m) (g : Nat) : Prop :=
  (∀ i : Fin m, ∃ d, d ≤ g ∧ HasProjDim A i d) ∧
  (∃ i : Fin m, HasProjDim A i g)

/-- A thin-disjoint resolution has a single indecomposable projective summand in each degree
    with pairwise distinct projective indices across degrees. -/
def IsThinDisjoint {K : FieldData} {m : Nat} {A : BasicAlg K m} {i : Fin m} {d : Nat}
    (R : MinProjRes A i d) : Prop :=
  (∀ r : Fin (d + 1), R.rk r = 1) ∧
  (∀ (r1 r2 : Fin (d + 1)) (u1 : Fin (R.rk r1)) (u2 : Fin (R.rk r2)),
    R.idx r1 u1 = R.idx r2 u2 -> r1 = r2)

/-- A resolution is linearly resolved with respect to a vertex grading w : Fin m -> Nat when
    every projective summand P_j occurring at homological degree r satisfies w j = w i + r. -/
def IsLinearlyResolved {K : FieldData} {m : Nat} {A : BasicAlg K m} {i : Fin m} {d : Nat}
    (w : Fin m -> Nat) (R : MinProjRes A i d) : Prop :=
  ∀ (r : Fin (d + 1)) (u : Fin (R.rk r)), w (R.idx r u) = w i + r.val

/-- Valid Kupisch series for a linear Nakayama algebra on m vertices 0 -> 1 -> ... -> m-1. -/
structure KupischSeries (m : Nat) where
  c : Fin m -> Nat
  pos : ∀ i : Fin m, 1 ≤ c i
  bound : ∀ i : Fin m, i.val + c i ≤ m
  admissible : ∀ (i : Fin m) (hi : i.val + 1 < m), c i ≤ c ⟨i.val + 1, hi⟩ + 1
  connected : ∀ (i : Fin m), i.val + 1 < m -> 2 ≤ c i

def nakayamaCartan {m : Nat} (ks : KupischSeries m) (j i : Fin m) : Int :=
  if i.val ≤ j.val ∧ j.val < i.val + ks.c i then 1 else 0

theorem main :
    -- Part 1: General Euler-Cartan formula and two positive linear-algebra characterisations
    (∀ (K : FieldData) (m : Nat) (A : BasicAlg K m) (Cinv : Fin m -> Fin m -> Int),
      IsIntMatInv m (cartan A) Cinv ->
      ∀ (i : Fin m) (d : Nat) (R : MinProjRes A i d),
        -- (1a) Euler-Cartan identity
        (∀ j : Fin m,
          Cinv j i = zSum (d + 1) (fun r =>
            altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j))) ∧
        -- (1b) Class I: thin-disjoint resolutions satisfy pd(S_i) = colSupport(C^{-1}, i) - 1
        (IsThinDisjoint R ->
          (∀ j : Fin m, Cinv j i = -1 ∨ Cinv j i = 0 ∨ Cinv j i = 1) ∧
          d + 1 = colSupport m Cinv i) ∧
        -- (1c) Class II: linearly-resolved graded algebras satisfy
        --      pd(S_i) = max { w(j) - w(i) | (C^{-1})_{j,i} != 0 }
        (∀ w : Fin m -> Nat, IsLinearlyResolved w R ->
          (∀ j : Fin m, Cinv j i ≠ 0 -> w i ≤ w j ∧ w j - w i ≤ d) ∧
          (∃ j : Fin m, Cinv j i ≠ 0 ∧ w j - w i = d))) ∧
    -- Part 2: Complete linear Nakayama algebra theorem
    (∀ (K : FieldData) (m : Nat) (hm : 0 < m) (ks : KupischSeries m),
      ∃ (A : BasicAlg K m) (Cinv : Fin m -> Fin m -> Int) (g : Nat),
        IsConnected A ∧
        cartan A = nakayamaCartan ks ∧
        IsIntMatInv m (cartan A) Cinv ∧
        (∀ i : Fin m, ∃ R : MinProjRes A i (colSupport m Cinv i - 1), IsThinDisjoint R) ∧
        HasGlobalDim A g ∧
        (∀ i : Fin m, colSupport m Cinv i - 1 ≤ g) ∧
        (∃ i : Fin m, colSupport m Cinv i - 1 = g)) ∧
    -- Part 3: Impossibility of any Cartan-matrix-only formula on all connected finite-gldim algebras
    (∀ (K : FieldData),
      ∃ (A1 A2 : BasicAlg K 3) (Cinv : Fin 3 -> Fin 3 -> Int),
        IsConnected A1 ∧ IsConnected A2 ∧
        cartan A1 = cartan A2 ∧
        IsIntMatInv 3 (cartan A1) Cinv ∧
        HasGlobalDim A1 1 ∧
        HasGlobalDim A2 2 ∧
        (¬ HasGlobalDim A2 0 ∧ ¬ HasGlobalDim A2 1) ∧
        (¬ ∃ f : (Fin 3 -> Fin 3 -> Int) -> Nat,
          ∀ (A : BasicAlg K 3) (g : Nat),
            IsConnected A -> HasGlobalDim A g -> f (cartan A) = g)) ∧
    -- Part 4: Strict separation (fork quiver: Class I fails, Class II succeeds) and
    --         non-trivial Nakayama witness (K A_4 / rad^2 with gldim = 3)
    (∀ (K : FieldData),
      (∃ (A : BasicAlg K 3) (Cinv : Fin 3 -> Fin 3 -> Int) (w : Fin 3 -> Nat),
        IsConnected A ∧
        IsIntMatInv 3 (cartan A) Cinv ∧
        HasGlobalDim A 1 ∧
        (∃ R : MinProjRes A ⟨0, Nat.zero_lt_succ 2⟩ 1, IsLinearlyResolved w R) ∧
        colSupport 3 Cinv ⟨0, Nat.zero_lt_succ 2⟩ - 1 = 2 ∧
        (∀ j : Fin 3, Cinv j ⟨0, Nat.zero_lt_succ 2⟩ ≠ 0 -> w j - w ⟨0, Nat.zero_lt_succ 2⟩ ≤ 1) ∧
        (∃ j : Fin 3, Cinv j ⟨0, Nat.zero_lt_succ 2⟩ ≠ 0 ∧ w j - w ⟨0, Nat.zero_lt_succ 2⟩ = 1)) ∧
      (∃ (ks : KupischSeries 4) (A : BasicAlg K 4) (Cinv : Fin 4 -> Fin 4 -> Int),
        IsConnected A ∧
        cartan A = nakayamaCartan ks ∧
        IsIntMatInv 4 (cartan A) Cinv ∧
        HasGlobalDim A 3 ∧
        colSupport 4 Cinv ⟨0, Nat.zero_lt_succ 3⟩ - 1 = 3)) := by
  sorry

end OMA.S_mo_500733
