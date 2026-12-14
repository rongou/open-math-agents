import Mathlib

/-!
# Isometric copies of c₀ and its unit ball

Source: https://mathoverflow.net/questions/428242

The real sequence space c₀ is C₀(ℕ,ℝ) with its supremum norm. Write eₙ
for its coordinate vectors. The following tests give positive criteria
in arbitrary metric spaces and an obstruction in strictly convex spaces.

1. A nonexpansive map f from c₀ to a metric space is an isometry if
and only if d(f(-k eₙ),f(k eₙ)) = 2k for all natural n and k. This
requires testing only countably many pairs. For any x,y and coordinate n,
take k ≥ twice the larger of their norms. The triangle inequality between
the opposite axial endpoints forces the distance between f(x) and f(y)
to be at least the absolute difference of the two nth coordinates.
2. In a metric space with the nonexpansive extension property, it suffices
to realize the same diameters with a nonexpansive map defined just on the
countable set of signed integer multiples of the coordinate vectors.
3. For a contractive real linear operator, preserving the norm on each
coordinate vector is necessary and sufficient for an isometry on c₀.
4. A nonexpansive map on the radius-two ball that keeps opposite axial
endpoints four units apart is isometric on the closed unit ball.
5. The closed unit ball of c₀ cannot embed isometrically into a strictly
convex real normed space, even by a nonlinear map. The two points ±e₁
are distinct midpoints between -e₀ and e₀, whereas strict convexity
forces a unique midpoint.

The Banach-space results use the given norms; a bounded linear isomorphism
onto a complemented subspace need not preserve those norms. The question
asks for useful criteria, including for particular subclasses of targets.
-/

noncomputable section
open Set Filter
open scoped Topology ZeroAtInfty
namespace OMA.S_mo_428242

section
abbrev Seq := C₀(ℕ, ℝ)

def axis (n : ℕ) (r : ℝ) : Seq where
  toFun m := if m = n then r else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply tendsto_const_nhds.congr'
    filter_upwards [((isCompact_singleton (x:=n)).compl_mem_cocompact)] with m hm
    simp_all
end

section
def Short {A M : Type*} [PseudoMetricSpace A] [PseudoMetricSpace M] (f : A → M) : Prop :=
  ∀ x y, dist (f x) (f y) ≤ dist x y

def AxisTests {M : Type*} [MetricSpace M] (f : Seq → M) : Prop :=
  ∀ n k : ℕ, dist (f (axis n (-(k : ℝ)))) (f (axis n (k : ℝ))) = 2*k

def integerAxes : Set Seq := {x | ∃ (n : ℕ) (k : ℤ), x = axis n k}

def anchor (n : ℕ) (k : ℤ) : integerAxes := ⟨axis n k,n,k,rfl⟩

def ExtensionProperty (M : Type*) [MetricSpace M] : Prop :=
  ∀ (A : Type) [MetricSpace A] (S : Set A) (g : S → M), Short g →
    ∃ f : A → M, Short f ∧ ∀ a : S, f a = g a
end

section
abbrev Ball (r : ℝ) := {x : Seq // ‖x‖ ≤ r}

def enlarge (x : Ball 1) : Ball 2 := ⟨x.val, x.property.trans (by norm_num)⟩
end

theorem main : (∀ (M : Type*) [MetricSpace M] (f : Seq → M), Short f → (Isometry f ↔ AxisTests f)) ∧
    (∀ (M : Type*) [MetricSpace M], ExtensionProperty M →
      ((∃ f : Seq → M, Isometry f) ↔ ∃ g : integerAxes → M, Short g ∧
        ∀ n k : ℕ, dist (g (anchor n (-(k:ℤ)))) (g (anchor n k)) = 2*k)) ∧
    (∀ (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] (T : Seq →L[ℝ] M),
      ‖T‖ ≤ 1 → (Isometry T ↔ ∀ n, ‖T (axis n 1)‖ = 1)) ∧
    (∀ (M : Type*) [MetricSpace M] (g : Ball 2 → M), Short g →
      (∀ n (a b : Ball 2), a.val = axis n (-2) → b.val = axis n 2 → dist (g a) (g b) = 4) → Isometry (g ∘ enlarge)) ∧
    (∀ (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [StrictConvexSpace ℝ M],
      ¬ ∃ g : Ball 1 → M, Isometry g) := by
  sorry

end OMA.S_mo_428242
