import Mathlib.Logic.Basic

namespace OMA.S_mo_463592

/-- 2D integer vector used for the lattice N = Z^2, character lattice M = Z^2,
    and the fiber space E = Z^2 of the cotangent bundle Omega_{P^2}. -/
abbrev Vec2 := Int × Int

/-- Standard integer pairing <chi, u> = chi.1 * u.1 + chi.2 * u.2 between M = Z^2 and N = Z^2. -/
def pair2 (chi u : Vec2) : Int :=
  chi.1 * u.1 + chi.2 * u.2

/-- Componentwise addition on Vec2. -/
def add2 (x y : Vec2) : Vec2 :=
  (x.1 + y.1, x.2 + y.2)

/-- Componentwise subtraction on Vec2. -/
def sub2 (x y : Vec2) : Vec2 :=
  (x.1 - y.1, x.2 - y.2)

/-- Primitive ray generators of the complete fan of P^2:
    rho_0 = (1, 0), rho_1 = (0, 1), rho_2 = (-1, -1). -/
def p2Ray : Fin 3 → Vec2
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, -1)

/-- Decreasing Z-filtration on an additive group V (represented by a family of subgroups
    F : Int -> V -> Prop, indexed by the 3 rays of P^2). -/
def IsDecreasingSubgroupFilt {V : Type} (z : V) (add : V → V → V) (neg : V → V)
    (F : Fin 3 → Int → V → Prop) : Prop :=
  ∀ r : Fin 3,
    (∀ i : Int, F r i z) ∧
    (∀ i : Int, ∀ x y : V, F r i x → F r i y → F r i (add x y)) ∧
    (∀ i : Int, ∀ x : V, F r i x → F r i (neg x)) ∧
    (∀ i j : Int, i ≤ j → ∀ x : V, F r j x → F r i x)

/-- Ray space E_{rho_r}(chi) = F_r(<chi, rho_r>) in Klyachko's cohomology complex on P^2. -/
def raySpace {V : Type} (F : Fin 3 → Int → V → Prop) (r : Fin 3) (chi : Vec2) (v : V) : Prop :=
  F r (pair2 chi (p2Ray r)) v

/-- Maximal cone space E_{sigma_k}(chi) = intersection of E_{rho}(chi) over the two rays of sigma_k:
    sigma_0 = Cone(rho_0, rho_1), sigma_1 = Cone(rho_1, rho_2), sigma_2 = Cone(rho_2, rho_0). -/
def coneSpace {V : Type} (F : Fin 3 → Int → V → Prop) (k : Fin 3) (chi : Vec2) (v : V) : Prop :=
  match k with
  | ⟨0, _⟩ => raySpace F (0 : Fin 3) chi v ∧ raySpace F (1 : Fin 3) chi v
  | ⟨1, _⟩ => raySpace F (1 : Fin 3) chi v ∧ raySpace F (2 : Fin 3) chi v
  | ⟨2, _⟩ => raySpace F (2 : Fin 3) chi v ∧ raySpace F (0 : Fin 3) chi v

/-- Degree-0 cochain space C^0(F, chi) = E_{sigma_0}(chi) + E_{sigma_1}(chi) + E_{sigma_2}(chi). -/
def inC0 {V : Type} (F : Fin 3 → Int → V → Prop) (chi : Vec2) (c : V × V × V) : Prop :=
  coneSpace F (0 : Fin 3) chi c.1 ∧
  coneSpace F (1 : Fin 3) chi c.2.1 ∧
  coneSpace F (2 : Fin 3) chi c.2.2

/-- Degree-1 cochain space C^1(F, chi) = E_{rho_1}(chi) + E_{rho_2}(chi) + E_{rho_0}(chi),
    matching the pairwise intersections sigma_0 cap sigma_1 = rho_1,
    sigma_1 cap sigma_2 = rho_2, sigma_2 cap sigma_0 = rho_0. -/
def inC1 {V : Type} (F : Fin 3 → Int → V → Prop) (chi : Vec2) (c : V × V × V) : Prop :=
  raySpace F (1 : Fin 3) chi c.1 ∧
  raySpace F (2 : Fin 3) chi c.2.1 ∧
  raySpace F (0 : Fin 3) chi c.2.2

/-- Cech coboundary d^0 : C^0 -> C^1, (x0, x1, x2) |-> (x1 - x0, x2 - x1, x0 - x2). -/
def d0 {V : Type} (sub : V → V → V) (c : V × V × V) : V × V × V :=
  (sub c.2.1 c.1, sub c.2.2 c.2.1, sub c.1 c.2.2)

/-- Cech coboundary d^1 : C^1 -> C^2 = V, (y1, y2, y0) |-> y1 + y2 + y0. -/
def d1 {V : Type} (add : V → V → V) (c : V × V × V) : V :=
  add (add c.1 c.2.1) c.2.2

/-- Klyachko filtration of the cotangent bundle Omega_{P^2} on E = M = Z^2:
    F_r(i) = Z^2 for i <= -1, rho_r^perp for i = 0, and {0} for i >= 1. -/
def omegaFilt (r : Fin 3) (i : Int) (v : Vec2) : Prop :=
  if i ≤ -1 then True
  else if i = 0 then pair2 v (p2Ray r) = 0
  else v = (0, 0)

/-- Canonical generator map Z -> ker(d^1) cap C^1(Omega_{P^2}, (0, 0)):
    t |-> ((-t, 0), (t, -t), (0, t)). -/
def omegaH1Gen (t : Int) : Vec2 × Vec2 × Vec2 :=
  ((-t, 0), (t, -t), (0, t))

/-- Klyachko filtration of the structure sheaf O_{P^2} on E = Z:
    F_r(i) = Z for i <= 0 and {0} for i >= 1. -/
def structFilt (_r : Fin 3) (i : Int) (v : Int) : Prop :=
  if i ≤ 0 then True else v = 0

/-- Klyachko filtration of the canonical bundle O_{P^2}(-3) = O(-D_0 - D_1 - D_2) on E = Z:
    F_r(i) = Z for i <= -1 and {0} for i >= 0. -/
def canonFilt (_r : Fin 3) (i : Int) (v : Int) : Prop :=
  if i ≤ -1 then True else v = 0

/-- Main theorem for mo-463592 (Klyachko's cohomology complex on P^2 for Omega_{P^2}):
    1. General cochain complex property on P^2 for any Klyachko filtration on Vec2 = Z^2:
       d^0 maps C^0(F, chi) into C^1(F, chi), and d^1 (d^0 c) = (0, 0).
    2. Complete exact cohomology computation of Omega_{P^2} via Klyachko's complex C*(Omega_{P^2}, chi):
       (a) omegaFilt is a valid decreasing subgroup filtration on Z^2;
       (b) at chi = (0, 0): every maximal cone space E_{sigma_k}(0) vanishes (so C^0 = {0} and H^0 = 0),
           d^1 is surjective onto Z^2 (so H^2 = 0), and ker(d^1) cap C^1(Omega_{P^2}, 0) is
           canonically isomorphic to Z via omegaH1Gen (so H^1(P^2, Omega_{P^2})_0 = Z,
           witnessed by omegaH1Gen 1 not in im d^0);
       (c) for every nonzero character chi != (0, 0), C*(Omega_{P^2}, chi) is exact in all degrees:
           d^0 is injective on C^0 (H^0 = 0), ker(d^1) cap C^1 = d^0(C^0) (H^1 = 0), and
           d^1 is surjective onto Z^2 (H^2 = 0).
    3. Concrete non-degeneracy witnesses in degrees 0 and 2 on the same P^2 complex:
       (a) for O_{P^2} at chi = (0, 0): (1, 1, 1) in ker(d^0) cap C^0 witnesses H^0 != 0,
           while H^1 = 0 and H^2 = 0;
       (b) for O_{P^2}(-3) at chi = (0, 0): C^0 = {0} and C^1 = {0} while 1 not in d^1(C^1),
           witnessing H^2 != 0 (Serre duality). -/
theorem main :
    (∀ (F : Fin 3 → Int → Vec2 → Prop),
      IsDecreasingSubgroupFilt (0, 0) add2 (fun x => (-x.1, -x.2)) F →
      ∀ (chi : Vec2) (c : Vec2 × Vec2 × Vec2),
        inC0 F chi c →
        inC1 F chi (d0 sub2 c) ∧ d1 add2 (d0 sub2 c) = (0, 0)) ∧
    (IsDecreasingSubgroupFilt (0, 0) add2 (fun x => (-x.1, -x.2)) omegaFilt ∧
      (∀ (k : Fin 3) (v : Vec2), coneSpace omegaFilt k (0, 0) v → v = (0, 0)) ∧
      (∀ w : Vec2, ∃ y : Vec2 × Vec2 × Vec2, inC1 omegaFilt (0, 0) y ∧ d1 add2 y = w) ∧
      (∀ t : Int, inC1 omegaFilt (0, 0) (omegaH1Gen t) ∧ d1 add2 (omegaH1Gen t) = (0, 0)) ∧
      (∀ y : Vec2 × Vec2 × Vec2,
        inC1 omegaFilt (0, 0) y → d1 add2 y = (0, 0) → ∃ t : Int, y = omegaH1Gen t) ∧
      (∀ t1 t2 : Int, omegaH1Gen t1 = omegaH1Gen t2 → t1 = t2) ∧
      (¬ ∃ c : Vec2 × Vec2 × Vec2, inC0 omegaFilt (0, 0) c ∧ d0 sub2 c = omegaH1Gen 1) ∧
      (∀ chi : Vec2, chi ≠ (0, 0) →
        (∀ c : Vec2 × Vec2 × Vec2,
          inC0 omegaFilt chi c → d0 sub2 c = ((0, 0), (0, 0), (0, 0)) →
          c = ((0, 0), (0, 0), (0, 0))) ∧
        (∀ y : Vec2 × Vec2 × Vec2,
          inC1 omegaFilt chi y → d1 add2 y = (0, 0) →
          ∃ c : Vec2 × Vec2 × Vec2, inC0 omegaFilt chi c ∧ d0 sub2 c = y) ∧
        (∀ w : Vec2, ∃ y : Vec2 × Vec2 × Vec2, inC1 omegaFilt chi y ∧ d1 add2 y = w))) ∧
    (IsDecreasingSubgroupFilt (0 : Int) (· + ·) (- ·) structFilt ∧
      inC0 structFilt (0, 0) (1, 1, 1) ∧
      d0 (· - ·) (1, 1, 1) = (0, 0, 0) ∧
      (∀ y : Int × Int × Int,
        inC1 structFilt (0, 0) y → d1 (· + ·) y = 0 →
        ∃ c : Int × Int × Int, inC0 structFilt (0, 0) c ∧ d0 (· - ·) c = y) ∧
      (∀ w : Int, ∃ y : Int × Int × Int, inC1 structFilt (0, 0) y ∧ d1 (· + ·) y = w) ∧
      IsDecreasingSubgroupFilt (0 : Int) (· + ·) (- ·) canonFilt ∧
      (∀ c : Int × Int × Int, inC0 canonFilt (0, 0) c → c = (0, 0, 0)) ∧
      (∀ y : Int × Int × Int, inC1 canonFilt (0, 0) y → y = (0, 0, 0)) ∧
      (¬ ∃ y : Int × Int × Int, inC1 canonFilt (0, 0) y ∧ d1 (· + ·) y = 1)) := by
  sorry

end OMA.S_mo_463592
