import Mathlib

/-! # Codistal subgroups of locally compact groups
https://mathoverflow.net/questions/252506

The real Heisenberg group, in shear coordinates. -/
namespace OMA.S_mo_252506
open Set Filter
open scoped Topology Pointwise

def G := ℝ × ℝ × ℝ

noncomputable instance : Group G where
  mul a b := (a.1 + b.1 + a.2.2 * b.2.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  one := (0,0,0)
  inv a := (-a.1 + a.2.2 * a.2.1, -a.2.1, -a.2.2)
  mul_assoc a b c := by
    change ℝ × ℝ × ℝ at a b c
    change ((a.1 + b.1 + a.2.2 * b.2.1) + c.1 + (a.2.2 + b.2.2) * c.2.1,
      (a.2.1 + b.2.1) + c.2.1, (a.2.2 + b.2.2) + c.2.2) =
      (a.1 + (b.1 + c.1 + b.2.2 * c.2.1) + a.2.2 * (b.2.1 + c.2.1),
      a.2.1 + (b.2.1 + c.2.1), a.2.2 + (b.2.2 + c.2.2))
    congr 1 <;> ring
  one_mul a := by
    change ℝ × ℝ × ℝ at a
    change ((0 + a.1 + 0 * a.2.1, 0 + a.2.1, 0 + a.2.2)) = a
    congr 1 <;> ring
  mul_one a := by
    change ℝ × ℝ × ℝ at a
    change ((a.1 + 0 + a.2.2 * 0, a.2.1 + 0, a.2.2 + 0)) = a
    congr 1 <;> ring
  inv_mul_cancel a := by
    change ℝ × ℝ × ℝ at a
    change ((-a.1 + a.2.2 * a.2.1 + a.1 + (-a.2.2) * a.2.1,
      -a.2.1 + a.2.1, -a.2.2 + a.2.2)) = (0,0,0)
    congr 1 <;> ring

instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))

noncomputable def H : Subgroup G where
  carrier := {a | a.1 = 0 ∧ a.2.1 = 0}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩; change _ + _ + _ * _ = 0 ∧ _ + _ = 0; simp [ha, ha', hb, hb']
  inv_mem' := by rintro a ⟨ha,ha'⟩; change -_ + _ * _ = 0 ∧ -_ = 0; simp [ha,ha']

def Codistal (K : Subgroup G) := ∀ x : G, x ∉ K → ∃ U ∈ 𝓝 (1 : G), x ∉ (K : Set G) * U * K

def Small (K : Subgroup G) := ∀ V ∈ 𝓝 (1 : G), ∃ U ∈ 𝓝 (1 : G), (K : Set G) * U * K ⊆ V * K

theorem main : IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ T2Space G ∧ IsClosed (H : Set G) ∧ Codistal H ∧ ¬ Small H := by sorry
end OMA.S_mo_252506
