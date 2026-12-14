import Mathlib.GroupTheory.Commutator.Basic

/-
Problem: mo-229219
Title: Groups with abelian automorphism group
Source: https://mathoverflow.net/questions/229219/groups-with-abelian-automorphism-group
-/

namespace OMA.S_mo_229219

/-- The subgroup Aut_c(G) of central automorphisms of G:
automorphisms inducing the identity on G / Z(G), i.e. alpha(x) * x⁻¹ in Z(G) for all x in G. -/
def centralAut (G : Type*) [Group G] : Subgroup (MulAut G) where
  carrier := { α | ∀ x : G, α x * x⁻¹ ∈ Subgroup.center G }
  mul_mem' {α β} hα hβ x := by
    have h1 : (α * β) x * x⁻¹ = α (β x * x⁻¹) * (α x * x⁻¹) := by
      simp [MulAut.mul_apply, mul_assoc]
    rw [h1]
    have hz : α (β x * x⁻¹) ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro y
      have hpre := (Subgroup.mem_center_iff.mp (hβ x)) (α.symm y)
      have happ := congrArg α hpre
      simpa [map_mul] using happ
    exact Subgroup.mul_mem _ hz (hα x)
  one_mem' x := by
    simp
  inv_mem' {α} hα x := by
    have h1 : (α (α⁻¹ x) * (α⁻¹ x)⁻¹)⁻¹ = α⁻¹ x * x⁻¹ := by
      simp [mul_inv_rev]
    rw [← h1]
    exact Subgroup.inv_mem _ (hα (α⁻¹ x))

/-- Explicit 64-element non-abelian 2-group of nilpotency class 2:
Fin 2 × Fin 2 × Fin 2 × Fin 4 × Fin 2 with cocycle
B0(x, y) = x0*y0 + 2*x1*y1 + 2*(x0*y1 + x1*y2) (mod 4),
B1(x, y) = x2*y2 + x0*y2 + x1*y2 (mod 2). -/
structure Witness64 : Type where
  x0 : Fin 2
  x1 : Fin 2
  x2 : Fin 2
  z0 : Fin 4
  z1 : Fin 2
  deriving DecidableEq

/-- Cocycle z0 component in Fin 4 for Witness64. -/
def cocycle0 (x0 x1 y0 y1 y2 : Fin 2) : Fin 4 :=
  ⟨(x0.val * y0.val + 2 * (x1.val * y1.val) + 2 * (x0.val * y1.val + x1.val * y2.val)) % 4,
    Nat.mod_lt _ (by decide)⟩

/-- Cocycle z1 component in Fin 2 for Witness64. -/
def cocycle1 (x0 x1 x2 y2 : Fin 2) : Fin 2 :=
  ⟨(x2.val * y2.val + x0.val * y2.val + x1.val * y2.val) % 2,
    Nat.mod_lt _ (by decide)⟩

/-- Multiplication on Witness64. -/
def witnessMul (a b : Witness64) : Witness64 :=
  ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2,
   a.z0 + b.z0 + cocycle0 a.x0 a.x1 b.x0 b.x1 b.x2,
   a.z1 + b.z1 + cocycle1 a.x0 a.x1 a.x2 b.x2⟩

/-- Inverse on Witness64. -/
def witnessInv (a : Witness64) : Witness64 :=
  ⟨a.x0, a.x1, a.x2,
   -(a.z0 + cocycle0 a.x0 a.x1 a.x0 a.x1 a.x2),
   -(a.z1 + cocycle1 a.x0 a.x1 a.x2 a.x2)⟩

instance : Group Witness64 where
  mul := witnessMul
  one := ⟨0, 0, 0, 0, 0⟩
  inv := witnessInv
  mul_assoc a b c := by
    change witnessMul (witnessMul a b) c = witnessMul a (witnessMul b c)
    have ha2 : ∀ x y z : Fin 2, x + y + z = x + (y + z) := by decide
    have h0 : ∀ x0 x1 y0 y1 y2 z0 z1 z2 : Fin 2,
        cocycle0 x0 x1 y0 y1 y2 + cocycle0 (x0 + y0) (x1 + y1) z0 z1 z2 =
        cocycle0 y0 y1 z0 z1 z2 + cocycle0 x0 x1 (y0 + z0) (y1 + z1) (y2 + z2) := by
      decide
    have h1 : ∀ x0 x1 x2 y0 y1 y2 z2 : Fin 2,
        cocycle1 x0 x1 x2 y2 + cocycle1 (x0 + y0) (x1 + y1) (x2 + y2) z2 =
        cocycle1 y0 y1 y2 z2 + cocycle1 x0 x1 x2 (y2 + z2) := by
      decide
    have hr4 : ∀ x y z u v : Fin 4,
        x + y + u + z + v = x + y + z + (u + v) := by decide
    have hl4 : ∀ x y z u v : Fin 4,
        x + y + z + (u + v) = x + (y + z + u) + v := by decide
    have hr2 : ∀ x y z u v : Fin 2,
        x + y + u + z + v = x + y + z + (u + v) := by decide
    have hl2 : ∀ x y z u v : Fin 2,
        x + y + z + (u + v) = x + (y + z + u) + v := by decide
    simp only [witnessMul, Witness64.mk.injEq]
    refine ⟨ha2 _ _ _, ha2 _ _ _, ha2 _ _ _, ?_, ?_⟩
    · rw [hr4, h0, hl4]
    · rw [hr2, h1, hl2]
  one_mul a := by
    change witnessMul ⟨0, 0, 0, 0, 0⟩ a = a
    have h0 : ∀ y0 y1 y2 : Fin 2, cocycle0 0 0 y0 y1 y2 = 0 := by decide
    have h1 : ∀ y2 : Fin 2, cocycle1 0 0 0 y2 = 0 := by decide
    have hz2 : ∀ x : Fin 2, 0 + x = x := by decide
    have hz2r : ∀ x : Fin 2, x + 0 = x := by decide
    have hz4 : ∀ x : Fin 4, 0 + x = x := by decide
    have hz4r : ∀ x : Fin 4, x + 0 = x := by decide
    cases a
    simp only [witnessMul, h0, h1, hz2, hz2r, hz4, hz4r]
  mul_one a := by
    change witnessMul a ⟨0, 0, 0, 0, 0⟩ = a
    have h0 : ∀ x0 x1 : Fin 2, cocycle0 x0 x1 0 0 0 = 0 := by decide
    have h1 : ∀ x0 x1 x2 : Fin 2, cocycle1 x0 x1 x2 0 = 0 := by decide
    have hz2r : ∀ x : Fin 2, x + 0 = x := by decide
    have hz4r : ∀ x : Fin 4, x + 0 = x := by decide
    cases a
    simp only [witnessMul, h0, h1, hz2r, hz4r]
  inv_mul_cancel a := by
    change witnessMul (witnessInv a) a = ⟨0, 0, 0, 0, 0⟩
    have h2 : ∀ x : Fin 2, x + x = 0 := by decide
    have hi4 : ∀ x y : Fin 4, -(x + y) + x + y = 0 := by decide
    have hi2 : ∀ x y : Fin 2, -(x + y) + x + y = 0 := by decide
    simp only [witnessMul, witnessInv, h2, hi4, hi2]

/-- Main theorem for mo-229219 (Groups with abelian automorphism group):
1. Aut_c(G) is a normal subgroup of Aut(G) for any group G.
2. When Z(G) <= [G, G] (in particular when [G, G] = Z(G) as in Heineken-Liebeck),
   every central automorphism fixes Z(G) pointwise and Aut_c(G) is abelian; hence
   when Aut(G) / Aut_c(G) is trivial (K = 1, i.e. centralAut G = top), Aut(G) is abelian.
3. Conversely, if Aut(G) is abelian, then [G, G] <= Z(G) (G has nilpotency class <= 2).
4. Explicit finite non-abelian 2-group Witness64 of order 64 (exponent 8, class 2)
   satisfying centralAut Witness64 = top, so Aut(Witness64) is a non-trivial abelian group. -/
theorem main :
    (∀ (G : Type*) [Group G], (centralAut G).Normal) ∧
    (∀ (G : Type*) [Group G], Subgroup.center G ≤ commutator G →
      (∀ α ∈ centralAut G, ∀ z ∈ Subgroup.center G, α z = z) ∧
      (∀ α ∈ centralAut G, ∀ β ∈ centralAut G, α * β = β * α) ∧
      (centralAut G = ⊤ → ∀ α β : MulAut G, α * β = β * α)) ∧
    (∀ (G : Type*) [Group G], (∀ α β : MulAut G, α * β = β * α) →
      commutator G ≤ Subgroup.center G) ∧
    ((∃ x y : Witness64, x * y ≠ y * x) ∧
     commutator Witness64 ≤ Subgroup.center Witness64 ∧
     (∀ x : Witness64, x ^ 8 = 1) ∧
     centralAut Witness64 = ⊤ ∧
     (∀ α β : MulAut Witness64, α * β = β * α) ∧
     (∃ α : MulAut Witness64, α ≠ 1)) := by
  sorry

end OMA.S_mo_229219
