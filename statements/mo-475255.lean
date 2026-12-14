import Mathlib

/-!
# Generalized connected sum of S^2 x T^2 and T^4 along T^2

Source: https://mathoverflow.net/questions/475255
Answer: https://mathoverflow.net/a/475268 (answer explains that removing D^2 x T^2 from
M = S^2 x T^2 leaves D^2 x T^2, so the fiber sum M #_{T^2} T^4 is homeomorphic to T^4).

We formalize the concrete 4-dimensional example asked in the question:
M = S^2 x T^2, N = T^4 = T^2 x T^2, and S = T^2 embedded with trivial normal bundle.
Removing an open tubular neighborhood B^2 x T^2 of S from M leaves the southern hemisphere
times T^2, and removing an open tubular neighborhood B^2 x T^2 of S from N leaves T^4 \ (B^2 x T^2).
Gluing these two pieces along their common boundary S^1 x T^2 yields the fiber sum `FiberSum`,
which is homeomorphic to `T4`.
-/

namespace OMA.S_mo_475255

/-- The 2-torus `T^2 = (ℝ / ℤ) × (ℝ / ℤ)`. -/
abbrev T2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The 4-torus `T^4 = T^2 × T^2`. -/
abbrev T4 : Type := T2 × T2

/-- The unit 2-sphere `S^2 ⊂ ℝ^3`. -/
abbrev S2 : Type := {x : Fin 3 → ℝ // x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}

/-- The closed southern hemisphere `S^2 \ B^2_north`, homeomorphic to `D^2`. -/
def southHemi : Set S2 := {x | x.1 2 ≤ 0}

/-- Embedding of the unit 2-disk into `T^2` via `(u, v) ↦ (u/4 mod 1, v/4 mod 1)`. -/
noncomputable def embedDisk (u v : ℝ) : T2 :=
  (QuotientAddGroup.mk (u / 4), QuotientAddGroup.mk (v / 4))

/-- Open tubular neighborhood `B^2 × T^2` of `{(0,0)} × T^2` in `T^4`. -/
def openTube : Set T4 :=
  {p | ∃ u v : ℝ, u ^ 2 + v ^ 2 < 1 ∧ p.1 = embedDisk u v}

/-- The complement `T^4 \ (B^2 × T^2)`. -/
def T4MinusTube : Set T4 := openTubeᶜ

/-- Gluing relation along the common boundary `S^1 × T^2`. -/
inductive FiberSumRel :
    (southHemi × T2) ⊕ T4MinusTube → (southHemi × T2) ⊕ T4MinusTube → Prop
  | glue (x : southHemi) (t : T2) (hx : x.1.1 2 = 0)
      (hy : (embedDisk (x.1.1 0) (x.1.1 1), t) ∈ T4MinusTube) :
      FiberSumRel (Sum.inl (x, t)) (Sum.inr ⟨(embedDisk (x.1.1 0) (x.1.1 1), t), hy⟩)

/-- The fiber sum `(S^2 × T^2) #_{T^2} T^4`. -/
abbrev FiberSum : Type := Quot FiberSumRel

/-- The fiber sum `(S^2 × T^2) #_{T^2} T^4` is homeomorphic to `T^4`. -/
theorem main : Nonempty (FiberSum ≃ₜ T4) := by
  sorry

end OMA.S_mo_475255
