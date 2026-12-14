import Mathlib.Data.Int.Basic

/-!
# Dwork's theorem for totally ramified extensions via Neukirch's map (MO 220812)

MathOverflow question 220812 asks:
Let `K <= L` be a totally ramified abelian extension of local fields, `pi_L` a uniformizer
of `L`, `F in Gal(L_ur / L)` the Frobenius, and `sigma in Gal(L / K)`. Suppose `y in U(L_ur)`
is a unit of the maximal unramified extension `L_ur` satisfying `y^{F - 1} = pi_L^{sigma - 1}`.
How can one prove Dwork's theorem `r_{L|K}(sigma) = N_{L_ur | K_ur}(y)` (in `K^* / N_{L|K}(L^*)`)
directly from Neukirch's definition of the reciprocity map `r_{L|K}`, without invoking the
norm residue symbol?

The elementary proof uses only the Galois-norm commutation, the valuation on `L_ur^*`, and
the surjectivity of `F - 1` on `U(L_ur)`. We formalize:
1. Dwork's theorem directly from Neukirch's map (under both Frobenius sign conventions:
   `F(pi_Sigma) = sigma(pi_Sigma)` giving `N(pi_Sigma) == N(y) mod N(L^*)`, and
   `sigma(F(pi_Sigma')) = pi_Sigma'` giving `N(pi_Sigma') == N(y)^{-1} mod N(L^*)`).
2. Well-definedness: `N(y)` lies in `K^*`, is independent modulo `N(L^*)` of the choice of
   Dwork unit `y`, and is independent of the choice of uniformizer `pi_L` of `L`.
3. Multiplicativity (homomorphism property): for `sigma, tau in Gal(L/K)`, the product
   `sigma(y_tau) * y_sigma` is a Dwork unit for `sigma * tau` with norm `N(y_sigma) * N(y_tau)`.
4. Congruence properties of equivalence modulo `N_{L|K}(L^*)` (`ModNorm` is an equivalence
   relation compatible with multiplication).
-/

namespace OMA.S_mo_220812

/-- An abelian group (modeling the multiplicative group `L_ur^*`). -/
structure AbGrp where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_inv : ∀ a, mul a (inv a) = one

/-- Algebraic data of the maximal unramified extension `L_ur` of a totally ramified finite
Galois extension `L / K` of local fields:
- `M`: multiplicative group `L_ur^*`
- `val`: discrete valuation `L_ur^* -> Z` (units are elements with `val = 0`)
- `F`: Frobenius automorphism in `Gal(L_ur / L)`
- `G, gmul, act`: action of `Gal(L / K) ~= Gal(L_ur / K_ur)` commuting with `F`
- `norm`: norm map `N_{L_ur | K_ur} : L_ur^* -> L_ur^*`
- `frob_unit_surj`: surjectivity of `u |-> F(u) * u^{-1}` on units `U(L_ur)`. -/
structure DworkExtData where
  M : AbGrp
  val : M.G → Int
  val_mul : ∀ x y, val (M.mul x y) = val x + val y
  val_one : val M.one = 0
  F : M.G → M.G
  F_mul : ∀ x y, F (M.mul x y) = M.mul (F x) (F y)
  F_one : F M.one = M.one
  F_val : ∀ x, val (F x) = val x
  G : Type
  gmul : G → G → G
  act : G → M.G → M.G
  act_mul : ∀ σ x y, act σ (M.mul x y) = M.mul (act σ x) (act σ y)
  act_one : ∀ σ, act σ M.one = M.one
  act_comp : ∀ σ τ x, act (gmul σ τ) x = act σ (act τ x)
  act_comm_F : ∀ σ x, F (act σ x) = act σ (F x)
  act_val : ∀ σ x, val (act σ x) = val x
  norm : M.G → M.G
  norm_mul : ∀ x y, norm (M.mul x y) = M.mul (norm x) (norm y)
  norm_one : norm M.one = M.one
  norm_act : ∀ σ x, norm (act σ x) = norm x
  act_norm : ∀ σ x, act σ (norm x) = norm x
  norm_comm_F : ∀ x, F (norm x) = norm (F x)
  frob_unit_surj : ∀ u : M.G, val u = 0 →
    ∃ c : M.G, val c = 0 ∧ M.mul (F c) (M.inv c) = u

/-- Elements of `L^* = (L_ur^*)^F`. -/
def inL (D : DworkExtData) (x : D.M.G) : Prop :=
  D.F x = x

/-- Elements of `K^* = (L_ur^*)^{F, Gal(L/K)}`. -/
def inK (D : DworkExtData) (x : D.M.G) : Prop :=
  D.F x = x ∧ ∀ σ : D.G, D.act σ x = x

/-- Congruence modulo `N_{L|K}(L^*)`: `a = b * N(l)` for some `l in L^*`. -/
def ModNorm (D : DworkExtData) (a b : D.M.G) : Prop :=
  ∃ l : D.M.G, inL D l ∧ a = D.M.mul b (D.norm l)

/-- Dwork's equation for a unit `y in U(L_ur)`: `val(y) = 0` and
`y^{F - 1} = pi_L^{sigma - 1}`. -/
def IsDworkUnit (D : DworkExtData) (σ : D.G) (piL y : D.M.G) : Prop :=
  D.val y = 0 ∧
  D.M.mul (D.F y) (D.M.inv y) = D.M.mul (D.act σ piL) (D.M.inv piL)

/-- Main theorem for MO 220812:
1. Direct proof of Dwork's theorem from Neukirch's reciprocity map without the norm residue
   symbol (both Frobenius sign conventions).
2. `N(y)` lies in `K^*`, is independent modulo `N(L^*)` of the choice of `y`, and is
   independent of the choice of uniformizer `pi_L` of `L`.
3. Homomorphism property of Dwork's map on `Gal(L / K)`.
4. `ModNorm` is a multiplicative congruence (reflexive, symmetric, transitive, and compatible
   with multiplication). -/
theorem main :
    (∀ (D : DworkExtData) (σ : D.G) (piL y : D.M.G),
      inL D piL → D.val piL = 1 → IsDworkUnit D σ piL y →
      (∀ piSigma : D.M.G, D.val piSigma = 1 → D.F piSigma = D.act σ piSigma →
        ModNorm D (D.norm piSigma) (D.norm y)) ∧
      (∀ piSigma' : D.M.G, D.val piSigma' = 1 → D.act σ (D.F piSigma') = piSigma' →
        ModNorm D (D.norm piSigma') (D.M.inv (D.norm y)))) ∧
    (∀ (D : DworkExtData) (σ : D.G) (piL y1 : D.M.G),
      inL D piL → D.val piL = 1 → IsDworkUnit D σ piL y1 →
      inK D (D.norm y1) ∧
      (∀ y2 : D.M.G, IsDworkUnit D σ piL y2 → ModNorm D (D.norm y1) (D.norm y2)) ∧
      (∀ piL2 : D.M.G, inL D piL2 → D.val piL2 = 1 →
        ∃ y2 : D.M.G, IsDworkUnit D σ piL2 y2 ∧ D.norm y2 = D.norm y1)) ∧
    (∀ (D : DworkExtData) (σ τ : D.G) (piL y1 y2 : D.M.G),
      IsDworkUnit D σ piL y1 → IsDworkUnit D τ piL y2 →
      IsDworkUnit D (D.gmul σ τ) piL (D.M.mul (D.act σ y2) y1) ∧
      D.norm (D.M.mul (D.act σ y2) y1) = D.M.mul (D.norm y1) (D.norm y2)) ∧
    (∀ (D : DworkExtData),
      (∀ a, ModNorm D a a) ∧
      (∀ a b, ModNorm D a b → ModNorm D b a) ∧
      (∀ a b c, ModNorm D a b → ModNorm D b c → ModNorm D a c) ∧
      (∀ a1 b1 a2 b2, ModNorm D a1 b1 → ModNorm D a2 b2 →
        ModNorm D (D.M.mul a1 a2) (D.M.mul b1 b2))) := by
  sorry

end OMA.S_mo_220812
