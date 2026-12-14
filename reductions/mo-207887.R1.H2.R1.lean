import OMAReductions.R_mo_207887_R1

/-!
First descend a nonsingular profinite solution to the discrete free
metabelian quotient. The remaining lifting step has an actual solution
modulo the second derived subgroup available as an extra constraint.
-/

-- Credit: @pRizz
namespace OMA.R_mo_207887_R1_H2_R1

open OMA.S_mo_207887

/-- For a word of positive degree, a profinite witness yields a discrete
solution in the free metabelian group. -/
def H1 : Prop :=
  let F := FreeGroup (Fin 2)
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  ∀ w : FreeGroup (Fin 3),
    0 < (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd →
    (let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of F)
     ∃ t : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F), eval w (η a) (η b) t=1) →
    let π := QuotientGroup.mk' (derivedSeries F 2)
    ∃ t : F, eval w (π a) (π b) (π t)=1

/-- Lift the profinite and discrete metabelian information to a bounded witness. -/
def H2 : Prop :=
  let F := FreeGroup (Fin 2)
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  ∀ w : FreeGroup (Fin 3), ¬(∃ c u : FreeGroup (Fin 2), w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u ∧ ((∃ x y : Multiplicative ℤ, FreeGroup.lift ![x,y] c=Multiplicative.ofAdd 1) ∨
      (∀ (G : Type) [Group G] (x y : G), let k := x*y*x⁻¹*y⁻¹
        Commute x k → Commute y k → FreeGroup.lift ![x,y] c=k))) → (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1) →
    (∀ (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] (x y : Matrix.GeneralLinearGroup (Fin n) K), ∃ z, eval w x y z=1) →
    0 < (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd →
    (let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of F)
     ∃ t : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F), eval w (η a) (η b) t=1) →
    (let π := QuotientGroup.mk' (derivedSeries F 2)
     ∃ t : F, eval w (π a) (π b) (π t)=1) →
    ∃ R : ℕ, let n := 2^(3*(w.toWord.length*max 1 R)+2)
      let v : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) (ZMod n) := ![
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2)≠1) 4,
        Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2)≠0) 4]
      ∃ t : F, FreeGroup.norm t≤R ∧ eval w (v 0) (v 1) (FreeGroup.lift v t)=1

theorem main : H1 → H2 → OMA.R_mo_207887_R1.H2 := by
  intro metabelian lift w uncovered classTwo linear positive profinite
  exact lift w uncovered classTwo linear positive profinite
    (metabelian w positive profinite)

end OMA.R_mo_207887_R1_H2_R1
