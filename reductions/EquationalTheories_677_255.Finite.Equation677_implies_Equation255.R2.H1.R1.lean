import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H1_R1

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2

-- Source: reductions/EquationalTheories_677_255.Finite.Equation677_implies_Equation255.R2.lean
-- Extract the fixer argument from missing_fixer_collision.
private theorem noFixer {G : Type} [Magma G] [Finite G] (h : Equation677 G)
    (z : G) (hd : ((z ◇ z) ◇ z) ◇ z ≠ z) (y : G) : y ◇ z ≠ z := by
  intro hy
  have hz : z ◇ (z ◇ y) = z := by
    have hh := h z y
    rw [hy] at hh
    exact (bijective_row h y).1 (hh.symm.trans hy.symm)
  have eq : y = (z ◇ z) ◇ z :=
    (bijective_row h z).1 ((bijective_row h z).1 (hz.trans (h z z)))
  rw [eq] at hy
  exact hd hy

private theorem orbitCollision {G : Type} [Finite G] (f : G → G) (z : G)
    (miss : ∀ x, f x ≠ z) :
    ∃ i j : ℕ, f^[i] z ≠ f^[j] z ∧ f (f^[i] z) = f (f^[j] z) := by
  let O := {x : G // ∃ n : ℕ, f^[n] z = x}
  let start : O := ⟨z, 0, rfl⟩
  let step : O → O := fun x => ⟨f x.val, by
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n+1, by rw [Function.iterate_succ_apply', hn]⟩⟩
  have bad : ¬ Function.Injective step := by
    intro inj
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp inj) start
    exact miss x.val (congrArg Subtype.val hx)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x, y, he, hn⟩ := bad
  obtain ⟨i, hi⟩ := x.property
  obtain ⟨j, hj⟩ := y.property
  refine ⟨i, j, ?_⟩
  rw [hi, hj]
  exact ⟨fun h => hn (Subtype.ext h), congrArg Subtype.val he⟩

/-- A return to the first image from another orbit point. -/
def H1 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G → ∀ z : G,
    let d := ((z ◇ z) ◇ z) ◇ z
    let row := fun x => (z ◇ z) ◇ x
    let f := fun x => row x ◇ z
    d ≠ z → ((d ◇ d) ◇ d) ◇ d = d →
    ∀ i : ℕ, let x := f^[i] z
    x ≠ z → f x = d → row x ◇ d ≠ row z ◇ d → False

/-- A merger strictly downstream from the first image, in the absence of a return. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G → ∀ z : G,
    let d := ((z ◇ z) ◇ z) ◇ z
    let row := fun x => (z ◇ z) ◇ x
    let f := fun x => row x ◇ z
    d ≠ z → ((d ◇ d) ◇ d) ◇ d = d →
    (∀ i : ℕ, f (f^[i] z) = d → f^[i] z = z) →
    ∀ i j : ℕ, let x := f^[i] z
    let y := f^[j] z
    let w := f x
    x ≠ z → y ≠ z → x ≠ y → w ≠ z → w ≠ d →
    f y = w → row x ◇ w ≠ row y ◇ w → False

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2.H1 := by
  intro first later G _ _ z e law _ hom ez idem _ _
  let d := ((z ◇ z) ◇ z) ◇ z
  let row := fun x => (z ◇ z) ◇ x
  let f := fun x => row x ◇ z
  have fixed : ((d ◇ d) ◇ d) ◇ d = d := by
    have he : e d = d := (congrArg e ez.symm).trans ((idem z).trans ez)
    change e (((z ◇ z) ◇ z) ◇ z) = d at he
    rw [hom, hom, hom, ez] at he
    exact he
  by_contra ne
  have hd : d ≠ z := fun eq => ne (ez.trans eq)
  have miss (x : G) : f x ≠ z := noFixer law z hd (row x)
  have inj : Function.Injective row := (bijective_row law (z ◇ z)).1
  have unique (i : ℕ) (hi : f (f^[i] z) = d) : f^[i] z = z := by
    by_contra hx
    exact first G law z hd fixed i hx hi
      (agreement_next (a := row (f^[i] z)) (b := row z) (x := z) (z := d) law hi (show row z ◇ z = d from rfl) (inj.ne hx))
  obtain ⟨i, j, hne, he⟩ := orbitCollision f z miss
  have hwd : f (f^[i] z) ≠ d := by
    intro hw
    exact hne ((unique i hw).trans (unique j (he.symm.trans hw)).symm)
  have hx : f^[i] z ≠ z := fun h => hwd (congrArg f h)
  have hy : f^[j] z ≠ z := fun h => hwd (he.trans (congrArg f h))
  exact later G law z hd fixed unique i j hx hy hne (miss _) hwd he.symm
    (agreement_next (a := row (f^[i] z)) (b := row (f^[j] z)) (x := z)
      law rfl he.symm (inj.ne hne))

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H1_R1
