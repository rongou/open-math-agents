import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2
import Mathlib

/-! # Successive cyclic coordinates of an ordinary quotient

The arithmetic estimate counts the choices of one further character in
fields marked by a shorter list. Its weights involve only torsion sizes.
The independent finite-group identity relates the products to surjections.
The quotient moment method is due to Cohen, Lenstra, Wood and Sawin.
Credit: @Atlascassiel (Syxtek).
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1

open CohenLenstraHeuristics Filter
open scoped Classical BigOperators NumberField Topology

/-- Weighted by the preceding character choices, the signed excess in the
number of choices for the next coordinate has mean zero. Natural subtraction
in each weight assigns zero when that coordinate has no available choice. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (k : ℕ) (e : Fin (k+1) → ℕ), Antitone e →
    Tendsto (fun X => (∑ d : ↥(imagQuadRadicandsUpTo X),
      letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
      letI : Fact ((d : ℤ) ≠ 1) := ⟨by
        have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
        omega⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))
      let T (j : ℕ) := Nat.card (powMonoidHom (p^j) : A →* A).ker
      let w (i : Fin (k+1)) : ℝ := ((T (e i+1) - p^(i : ℕ)*T (e i) : ℕ) : ℝ)
      (∏ i : Fin k, w i.castSucc) * (w (Fin.last k) - 1)) /
      (imagQuadRadicandsUpTo X).card) atTop (𝓝 0)

/-- For a fixed finite abelian p-group target, the number of quotient maps
from any finite abelian source factors using one list of cyclic exponents. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B →
    ∃ (k : ℕ) (e : Fin k → ℕ), Antitone e ∧
      ∀ (A : Type) [CommGroup A] [Finite A],
        let T (j : ℕ) := Nat.card (powMonoidHom (p^j) : A →* A).ker
        Nat.card {f : A →* B // Function.Surjective f} =
          ∏ i : Fin k, (T (e i+1) - p^(i : ℕ)*T (e i))

theorem main : H1 → H2 →
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 := by
  intro h1 h2 p _ hp B hB hg
  classical
  let D := imagQuadRadicandsUpTo
  let A (X : ℕ) (d : ↥(D X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  let T (X : ℕ) (d : ↥(D X)) (j : ℕ) :=
    Nat.card (powMonoidHom (p^j) : A X d →* A X d).ker
  let w (X : ℕ) (d : ↥(D X)) (i j : ℕ) : ℝ :=
    ((T X d (j+1) - p^i*T X d j : ℕ) : ℝ)
  let val (k : ℕ) (e : Fin k → ℕ) (X : ℕ) (d : ↥(D X)) :=
    ∏ i : Fin k, w X d (i : ℕ) (e i)
  let av (f : (X : ℕ) → ↥(D X) → ℝ) (X : ℕ) := (∑ d, f X d) / (D X).card
  have one : Tendsto (av (fun _ _ => 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with X hx
    have hmem : (-1 : ℤ) ∈ imagQuadRadicandsUpTo X := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,by simp,?_⟩
      have hu : (NumberField.quadFundDisc (-1)).natAbs = 4 := by decide
      simpa only [hu] using hx
    have hn : ((D X).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_,hmem⟩).ne'
    simp [av,hn]
  have moments : ∀ (k : ℕ) (e : Fin k → ℕ), Antitone e →
      Tendsto (av (val k e)) atTop (𝓝 1) := by
    intro k
    induction k with
    | zero =>
      intro e _
      simpa [val] using one
    | succ k ih =>
      intro e he
      let prior (i : Fin k) := e i.castSucc
      have previous := ih prior (fun _ _ h => he h)
      have diff := h1 p hp k e he
      change Tendsto (av (fun X d =>
        val k prior X d * (w X d k (e (Fin.last k)) - 1))) atTop (𝓝 0) at diff
      have total := diff.add previous
      rw [zero_add] at total
      apply total.congr
      intro X
      change (∑ d, val k prior X d * (w X d k (e (Fin.last k)) - 1)) / (D X).card +
        (∑ d, val k prior X d) / (D X).card = (∑ d, val (k+1) e X d) / (D X).card
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      change _ = ∏ i : Fin (k+1), w X d (i : ℕ) (e i)
      rw [Fin.prod_univ_castSucc]
      change _ = val k prior X d * w X d k (e (Fin.last k))
      ring
  obtain ⟨k,e,he,count⟩ := h2 p hp B hB hg
  apply (moments k e he).congr
  intro X
  change (∑ d, val k e X d) / (D X).card =
    (∑ d, (Nat.card {f : A X d →* B // Function.Surjective f} : ℝ)) / (D X).card
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  let : Finite (A X d) := by dsimp [A]; infer_instance
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (count (A X d))
  simpa only [val,w,T,Nat.cast_prod] using hc.symm

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1
