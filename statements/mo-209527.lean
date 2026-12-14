import Mathlib

/-!
# Fixed points in the Bruhat–Tits building
https://mathoverflow.net/questions/209527
Paul Broussous (https://mathoverflow.net/a/209548) suggests projecting
to the fixed set and gives the opposite inequality.

We use a geometric generalization. The field and the group enter only
through the continuous isometric action on a complete Euclidean building
with crystallographic vector Weyl group. Use the reduced relative root
system (indivisible roots in the nonreduced case). The dimension r of
the reduced apartment is the relative semisimple rank.

Here are the apartment conventions in detail. Use fundamental weights b,
rescaling the roots of each component so short roots have squared length
two in the given Euclidean metric. The weights generate the chamber.
The diagonal of the weight Gram matrix is given below in the usual
classification coordinates (component rank n, node k). In particular
the arbitrary metric scale of each factor poses no restriction.
The simple roots are a. For each fundamental weight use its finite
Weyl orbit. The orbit axioms below say that the only dominant member
is the chosen representative, the simple coroot pairings are integral,
and simple reflections preserve the orbit. The proof derives dominance
order and the quantitative angular estimate from these data.

Charts are based at arbitrary points, with arbitrary Weyl orientation.
The germ axiom uses a common apartment for two chamber germs based at
the same point, identifying the first chamber by the identity. Only
the germs need be in this apartment. To specialize to the reduced
Bruhat–Tits building take a reference apartment, translate chart
origins to the base point and use the finite Weyl group for orientation.
Two points lie in an apartment, giving cover. In the spherical residue
at a point any two chambers lie in an apartment. On their germs the
chart changes have linear parts w₁ and w₂ in the vector Weyl group.
Precompose the common chart by w₁, so w = w₁⁻¹w₂ in germs. Translations
of the extended affine Weyl group have no effect on this calculation.
This uses preservation of vector types by G, not preservation of affine
vertex types. In particular elements that switch vertices are allowed.
The orbit data are W bⱼ: the coroot pairing is integral since W permutes
coroots, and each orbit meets the closed dominant chamber in one point.
The metric axioms are the midpoint and common-origin comparison forms
of CAT(0). No properness or local finiteness is required.
-/

noncomputable section
namespace OMA.S_mo_209527
open scoped RealInnerProductSpace
open Matrix

/-- Allowed diagonal entries by component, in order A, B/C/D,
spin weights of D, G₂, F₄, E₆, E₇, E₈. For A use the projection
of the first k coordinate sum onto the zero-sum hyperplane.
For B/C/D use partial coordinate sums and half sums for spin weights.
The exceptional lists are the diagonal of the inverse simple coroot
Gram matrix. Only the rank estimate uses this classification data. -/
def weightTable (r : ℕ) (d : ℝ) : Prop :=
  (∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n ≤ r ∧
    (d = k * ((n : ℝ) + 1 - k) / (n + 1 : ℝ) ∨
     (2 ≤ n ∧ (d = 2 * (k : ℝ) ∨ d = (n : ℝ) / 2 ∨ d = k)) ∨
     (4 ≤ n ∧ d = (n : ℝ) / 4))) ∨
  (2 ≤ r ∧ d ∈ ([2,6] : List ℝ)) ∨
  (4 ≤ r ∧ d ∈ ([4,12,6,2] : List ℝ)) ∨
  (6 ≤ r ∧ d ∈ ([4/3,2,10/3,6,10/3,4/3] : List ℝ)) ∨
  (7 ≤ r ∧ d ∈ ([2,7/2,6,12,15/2,4,3/2] : List ℝ)) ∨
  (8 ≤ r ∧ d ∈ ([4,8,14,30,20,12,6,2] : List ℝ))

def mid {B : Type*} [MetricSpace B] (x y z : B) : Prop :=
  dist x z = dist x y / 2 ∧ dist y z = dist x y / 2

structure Geometry (G B E : Type*) [Group G] [MetricSpace B] [MulAction G B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℕ) where
  a : Fin r → E
  b : Fin r → E
  len : ∀ i, ‖a i‖ ^ 2 ∈ ([2,4,6] : List ℝ)
  dual : ∀ i j, ⟪b i, a j⟫ = if i = j then ‖a j‖ ^ 2 / 2 else 0
  orbit : Fin r → Set E
  finiteOrbit : ∀ j, (orbit j).Finite
  dominant : ∀ j y, y ∈ orbit j → (∀ i, 0 ≤ ⟪y, a i⟫) → y = b j
  reflection : ∀ j y, y ∈ orbit j → ∀ i, ∃ k : ℤ,
    ⟪y, a i⟫ = (k : ℝ) * (‖a i‖ ^ 2 / 2) ∧ y - (k : ℝ) • a i ∈ orbit j
  charts : Set (E → B)
  iso : ∀ f ∈ charts, Isometry f
  cover : ∀ q p : B, ∃ f ∈ charts, f 0 = q ∧
    ∃ c : Fin r → ℝ, (∀ i, 0 ≤ c i) ∧ f (∑ i, c i • b i) = p
  act : ∀ (g : G) f, f ∈ charts → (fun v => g • f v) ∈ charts
  germs : ∀ f ∈ charts, ∀ h ∈ charts, f 0 = h 0 →
    ∃ (u : E → B) (w : E ≃ₗᵢ[ℝ] E), Isometry u ∧
      (∀ i, w (b i) ∈ orbit i) ∧
      ∀ c : Fin r → ℝ, (∀ i, 0 ≤ c i) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          let v := t • ∑ i, c i • b i
          f v = u v ∧ h v = u (w v)
  midpoint : ∀ x y : B, ∃ z, mid x y z
  cn : ∀ x y z : B, mid x y z → ∀ p : B,
    dist z p ^ 2 ≤ (dist x p ^ 2 + dist y p ^ 2) / 2 - dist x y ^ 2 / 4
  comparison : ∀ q x y s t : B, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    dist q s = l * dist q x → dist s x = (1-l) * dist q x →
    dist q t = l * dist q y → dist t y = (1-l) * dist q y →
    dist s t ≤ l * dist x y

def compactElement {G : Type*} [Group G] [TopologicalSpace G] (x : G) : Prop :=
  ∃ H : Subgroup G, IsCompact (H : Set G) ∧ ∀ n : ℤ, x ^ n ∈ H

abbrev L := GL (Fin 2) ℚ_[2]
abbrev P := L ⧸ Subgroup.center L
def πL : L →* P := QuotientGroup.mk' _
/-- For split PGL₂ the standard integral subgroup is the image of
GL₂ over the valuation ring. The determinant parity used in the proof
is invariant under changes of matrix lift. -/
def K : Subgroup P :=
  (πL.comp (GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]))).range

def weightConstant {E : Type*} [NormedAddCommGroup E] {r : ℕ} (b : Fin r → E) : ℝ :=
  Real.sqrt ((∑ i, ‖b i‖ ^ 2) / 2)

def bound (r : ℕ) : ℝ := if r = 1 then 1/2 else 2 * (r : ℝ)

/-- The upper estimate holds uniformly. Even an unrestricted union of
conjugates can fail to cover the compact part of one double coset. -/
theorem main :
    (∀ {G B E : Type*} [Group G] [TopologicalSpace G] [MetricSpace B]
      [CompleteSpace B] [MulAction G B] [ContinuousSMul G B]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (r : ℕ) (A : Geometry G B E r)
      (_ : ∀ g : G, Isometry (fun p : B => g • p)),
      ((∀ i, weightTable r (‖A.b i‖ ^ 2)) → weightConstant A.b ≤ bound r) ∧
      ∀ x : G, compactElement x → ∀ p₁ p₂ : B, x • p₁ = p₂ →
      ∃ p₀ : B, x • p₀ = p₀ ∧ dist p₁ p₂ / 2 ≤ dist p₀ p₁ ∧
        dist p₀ p₁ ≤ weightConstant A.b * dist p₁ p₂) ∧
    (∃ g x : P, (∃ k ∈ K, ∃ l ∈ K, x = k * g * l) ∧ compactElement x ∧
      ∀ y : P, y⁻¹ * x * y ∉ K) := by
  sorry

end OMA.S_mo_209527
