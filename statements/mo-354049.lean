import Mathlib

namespace OMA.S_mo_354049

/-- 0-simplices of the Čech nerve of a cover `U : I → Set M`: pairs `(i, x)` with `x ∈ U i`. -/
structure Cech0 {I M : Type*} (U : I → Set M) where
  i : I
  x : M
  hx : x ∈ U i

/-- 1-simplices of the Čech nerve: triples `(i, j, x)` with `x ∈ U i ∩ U j`. -/
structure Cech1 {I M : Type*} (U : I → Set M) where
  i : I
  j : I
  x : M
  hi : x ∈ U i
  hj : x ∈ U j

/-- 2-simplices (the third stage) of the Čech nerve: `(i, j, k, x)` with `x ∈ U i ∩ U j ∩ U k`. -/
structure Cech2 {I M : Type*} (U : I → Set M) where
  i : I
  j : I
  k : I
  x : M
  hi : x ∈ U i
  hj : x ∈ U j
  hk : x ∈ U k

def Cech1.d0 {I M : Type*} {U : I → Set M} (e : Cech1 U) : Cech0 U := ⟨e.j, e.x, e.hj⟩
def Cech1.d1 {I M : Type*} {U : I → Set M} (e : Cech1 U) : Cech0 U := ⟨e.i, e.x, e.hi⟩

def Cech2.d0 {I M : Type*} {U : I → Set M} (t : Cech2 U) : Cech1 U := ⟨t.j, t.k, t.x, t.hj, t.hk⟩
def Cech2.d1 {I M : Type*} {U : I → Set M} (t : Cech2 U) : Cech1 U := ⟨t.i, t.k, t.x, t.hi, t.hk⟩
def Cech2.d2 {I M : Type*} {U : I → Set M} (t : Cech2 U) : Cech1 U := ⟨t.i, t.j, t.x, t.hi, t.hj⟩

/-- The third stage of the Čech nerve of any cover `U : I → Set M` satisfies the unique
Kan horn-filling condition for all three 2-horns `Λ⁰₂`, `Λ¹₂`, `Λ²₂` (making it a 2-groupoid /
Kan complex at stage 2). -/
theorem main :
    ∀ {I M : Type*} (U : I → Set M),
      (∀ s1 s2 : Cech1 U, s1.d1 = s2.d1 → ∃! t : Cech2 U, t.d1 = s1 ∧ t.d2 = s2) ∧
      (∀ s0 s2 : Cech1 U, s0.d1 = s2.d0 → ∃! t : Cech2 U, t.d0 = s0 ∧ t.d2 = s2) ∧
      (∀ s0 s1 : Cech1 U, s0.d0 = s1.d0 → ∃! t : Cech2 U, t.d0 = s0 ∧ t.d1 = s1) := by
  sorry

end OMA.S_mo_354049
