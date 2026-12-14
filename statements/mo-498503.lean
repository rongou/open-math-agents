import Mathlib.Logic.Basic

namespace OMA.S_mo_498503

-- ============================================================================
-- 1. Integer Lattices, Character Subgroups (G <= T), and Rational Fans
-- ============================================================================

-- Rank-d lattice N = M = Z^d with standard integer pairing <m, u>.
def Lat (d : Nat) : Type := Fin d → Int

def latZero {d : Nat} : Lat d := fun _ => 0
def latAdd {d : Nat} (a b : Lat d) : Lat d := fun i => a i + b i
def latSub {d : Nat} (a b : Lat d) : Lat d := fun i => a i - b i
def latNeg {d : Nat} (a : Lat d) : Lat d := fun i => -a i

def pair {d : Nat} (m u : Lat d) : Int :=
  (List.ofFn (fun i : Fin d => m i * u i)).foldr (· + ·) 0

-- A subgroup K <= M of characters of the torus T = Spec k[M], representing
-- the diagonalizable subgroup G = Spec k[M / K] <= T (so K = ker(X*(T) -> X*(G))).
def IsSubLat {d : Nat} (K : Lat d → Prop) : Prop :=
  K latZero ∧ (∀ a b, K a → K b → K (latAdd a b)) ∧ (∀ a, K a → K (latNeg a))

-- Concrete subgroups: K = {0} (G = T), K = M (G = {1}), and K = 2Z (G = mu_2 <= G_m).
def zeroSubLat (d : Nat) : Lat d → Prop := fun a => a = latZero
def fullSubLat (d : Nat) : Lat d → Prop := fun _ => True
def evenSubLat : Lat 1 → Prop := fun a => ∃ t : Int, a ⟨0, Nat.zero_lt_one⟩ = 2 * t

-- A finite rational polyhedral fan Sigma in N = Z^d with k cones.
structure Fan (d k : Nat) where
  cone : Fin k → List (Lat d)
  inter : Fin k → Fin k → List (Lat d)

def IsFan {d k : Nat} (F : Fan d k) : Prop :=
  ∀ i j u, u ∈ F.inter i j → u ∈ F.cone i ∧ u ∈ F.cone j

-- ============================================================================
-- 2. Support Functions SF(Sigma) and G-Equivariant Toric Line Bundles
-- ============================================================================

-- A piecewise linear (support) function on Sigma is a tuple of characters m_i in M
-- agreeing on every overlap sigma_i cap sigma_j.
def IsSupportFn {d k : Nat} (F : Fan d k) (m : Fin k → Lat d) : Prop :=
  ∀ i j u, u ∈ F.inter i j → pair (m i) u = pair (m j) u

-- Equivalence of support functions modulo sigma_i^perp cap M (same PL function on |Sigma|).
def SFEquiv {d k : Nat} (F : Fan d k) (m₁ m₂ : Fin k → Lat d) : Prop :=
  ∀ i u, u ∈ F.cone i → pair (m₁ i) u = pair (m₂ i) u

def sfZero {d k : Nat} : Fin k → Lat d := fun _ => latZero
def sfAdd {d k : Nat} (m₁ m₂ : Fin k → Lat d) : Fin k → Lat d := fun i => latAdd (m₁ i) (m₂ i)
def sfNeg {d k : Nat} (m : Fin k → Lat d) : Fin k → Lat d := fun i => latNeg (m i)
def constSF {d k : Nat} (c : Lat d) : Fin k → Lat d := fun _ => c

-- Local data of a G-equivariant toric line bundle on the affine cover {U_{sigma_i}}:
--   w i   : G-weight (representative in M) of the local trivialization on U_{sigma_i}
--   g i j : monomial transition function chi^{g i j} on U_{sigma_i cap sigma_j}
structure ToricCocycle (d k : Nat) where
  w : Fin k → Lat d
  g : Fin k → Fin k → Lat d

-- Validity of a G-equivariant toric line bundle (for G = Spec k[M / K] <= T):
-- overlap invertibility, exact Cech 1-cocycle, and G-weight compatibility mod K.
def IsEqvToricBundle {d k : Nat} (F : Fan d k) (K : Lat d → Prop) (B : ToricCocycle d k) : Prop :=
  (∀ i j u, u ∈ F.inter i j → pair (B.g i j) u = 0) ∧
  (∀ i j l, latAdd (B.g i j) (B.g j l) = B.g i l) ∧
  (∀ i j, K (latSub (latSub (B.w i) (B.w j)) (B.g i j)))

-- G-equivariant isomorphism between two G-equivariant toric line bundles:
-- local invertible monomials chi^{h i} in O(U_{sigma_i})^x (so h i in sigma_i^perp cap M)
-- relating both the transition cocycles and the G-weights modulo K.
def EqvIso {d k : Nat} (F : Fan d k) (K : Lat d → Prop)
    (B₁ B₂ : ToricCocycle d k) : Prop :=
  ∃ h : Fin k → Lat d,
    (∀ i u, u ∈ F.cone i → pair (h i) u = 0) ∧
    (∀ i j, B₂.g i j = latSub (latAdd (B₁.g i j) (h i)) (h j)) ∧
    (∀ i, K (latSub (latSub (B₂.w i) (B₁.w i)) (h i)))

-- Canonical map from support functions and group operations (trivial, tensor product, dual).
def toBundle {d k : Nat} (m : Fin k → Lat d) : ToricCocycle d k :=
  ⟨m, fun i j => latSub (m i) (m j)⟩

def zeroBundle {d k : Nat} : ToricCocycle d k :=
  ⟨sfZero, fun _ _ => latZero⟩

def addBundle {d k : Nat} (B₁ B₂ : ToricCocycle d k) : ToricCocycle d k :=
  ⟨sfAdd B₁.w B₂.w, fun i j => latAdd (B₁.g i j) (B₂.g i j)⟩

def negBundle {d k : Nat} (B : ToricCocycle d k) : ToricCocycle d k :=
  ⟨sfNeg B.w, fun i j => latNeg (B.g i j)⟩

-- ============================================================================
-- 3. Concrete Fan of P^1 (d = 1, k = 2, rays +1 and -1)
-- ============================================================================

def P1Fan : Fan 1 2 :=
  ⟨fun i => if i.val = 0 then [fun _ => 1] else [fun _ => -1],
   fun i j => if i = j then (if i.val = 0 then [fun _ => 1] else [fun _ => -1]) else []⟩

def sfP1 (a b : Int) : Fin 2 → Lat 1 :=
  fun i _ => if i.val = 0 then a else b

-- ============================================================================
-- 4. Main Theorem (MO-498503: Classification of G-Equivariant Line Bundles
--    on a Normal Toric Variety X_Sigma for Any Subgroup G <= T)
-- ============================================================================

theorem main :
    -- Part 1 (Main Classification: Pic^G(X_Sigma) ~= SF(Sigma) / lin(K) for any non-empty fan):
    (∀ (d k : Nat) (_hk : 0 < k) (F : Fan d k) (_hF : IsFan F)
       (K : Lat d → Prop) (_hK : IsSubLat K),
      -- (1a) Well-definedness: every support function defines a valid G-equivariant toric bundle
      (∀ m, IsSupportFn F m → IsEqvToricBundle F K (toBundle m)) ∧
      -- (1b) Surjectivity: every G-equivariant toric bundle arises from a support function
      (∀ B, IsEqvToricBundle F K B →
        ∃ m, IsSupportFn F m ∧ EqvIso F K (toBundle m) B) ∧
      -- (1c) Exact kernel: two support functions yield G-equivariantly isomorphic bundles iff
      --      they differ by a global character in K = ker(X*(T) -> X*(G)) modulo sigma_i^perp
      (∀ m₁ m₂, IsSupportFn F m₁ → IsSupportFn F m₂ →
        (EqvIso F K (toBundle m₁) (toBundle m₂) ↔
          ∃ c : Lat d, K c ∧ SFEquiv F m₂ (sfAdd m₁ (constSF c)))) ∧
      -- (1d) Group homomorphism: toBundle preserves trivial bundle, tensor product, and dual
      (∀ m₁ m₂,
        EqvIso F K (toBundle (sfZero : Fin k → Lat d)) zeroBundle ∧
        EqvIso F K (toBundle (sfAdd m₁ m₂)) (addBundle (toBundle m₁) (toBundle m₂)) ∧
        EqvIso F K (toBundle (sfNeg m₁)) (negBundle (toBundle m₁)))) ∧
    -- Part 2 (Special cases G = T, G = {1}, and functorial restriction Pic^{G_2} -> Pic^{G_1}):
    (∀ (d k : Nat) (_hk : 0 < k) (F : Fan d k) (_hF : IsFan F),
      -- (2a) Full torus G = T (K = {0}): Pic^T(X_Sigma) ~= SF(Sigma)
      (∀ m₁ m₂, IsSupportFn F m₁ → IsSupportFn F m₂ →
        (EqvIso F (zeroSubLat d) (toBundle m₁) (toBundle m₂) ↔ SFEquiv F m₁ m₂)) ∧
      -- (2b) Trivial group G = {1} (K = M): Pic(X_Sigma) ~= SF(Sigma) / lin(M)
      (∀ m₁ m₂, IsSupportFn F m₁ → IsSupportFn F m₂ →
        (EqvIso F (fullSubLat d) (toBundle m₁) (toBundle m₂) ↔
          ∃ c : Lat d, SFEquiv F m₂ (sfAdd m₁ (constSF c)))) ∧
      -- (2c) Restriction Pic^{G_2}(X_Sigma) -> Pic^{G_1}(X_Sigma) is surjective for G_1 <= G_2
      (∀ (K₁ K₂ : Lat d → Prop), IsSubLat K₁ → IsSubLat K₂ →
        (∀ a, K₂ a → K₁ a) →
        ∀ B₁, IsEqvToricBundle F K₁ B₁ →
          ∃ B₂, IsEqvToricBundle F K₂ B₂ ∧ EqvIso F K₁ B₂ B₁)) ∧
    -- Part 3 (Concrete non-degeneracy witnesses on P^1 with G = mu_2 <= G_m):
    -- P1Fan is a valid fan; evenSubLat is a valid subgroup;
    -- (3a) sfP1 1 1 is trivial in Pic(P^1), NON-TRIVIAL in Pic^{mu_2}(P^1),
    --      while its tensor square sfP1 2 2 IS trivial in Pic^{mu_2}(P^1).
    -- (3b) O_{P^1}(1) from sfP1 1 0 is non-trivial even in Pic(P^1).
    (IsFan P1Fan ∧ IsSubLat evenSubLat ∧
      IsSupportFn P1Fan (sfP1 1 1) ∧
      IsSupportFn P1Fan (sfP1 2 2) ∧
      IsSupportFn P1Fan (sfP1 1 0) ∧
      EqvIso P1Fan (fullSubLat 1) (toBundle (sfP1 1 1)) zeroBundle ∧
      ¬ EqvIso P1Fan evenSubLat (toBundle (sfP1 1 1)) zeroBundle ∧
      EqvIso P1Fan evenSubLat (toBundle (sfP1 2 2)) zeroBundle ∧
      ¬ EqvIso P1Fan (fullSubLat 1) (toBundle (sfP1 1 0)) zeroBundle) := by
  sorry

end OMA.S_mo_498503
