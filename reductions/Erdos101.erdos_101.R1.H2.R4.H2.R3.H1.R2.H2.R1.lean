import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- The cubic exception to the three-curve incidence bound of Raz, Sharir and de Zeeuw. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ T : Finset ℝ², N ≤ T.card →
    ∀ P Q R : MvPolynomial (Fin 2) ℝ,
      Irreducible P → Irreducible Q → Irreducible R →
      2 ≤ P.totalDegree → 2 ≤ Q.totalDegree → 2 ≤ R.totalDegree →
      P.totalDegree ≤ d → Q.totalDegree ≤ d → R.totalDegree ≤ d →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (T.card : ℝ)^2 ≤ A.card →
    ∀ x y z : AffineSubspace ℝ ℝ² → ℝ²,
      (∀ L ∈ A, x L ∈ T ∧ y L ∈ T ∧ z L ∈ T ∧
        x L ≠ y L ∧ x L ≠ z L ∧ y L ≠ z L ∧ line[ℝ, x L, y L] = L ∧ z L ∈ L) →
      (∀ L ∈ A, eval (fun i => x L i) P = 0 ∧
        eval (fun i => y L i) Q = 0 ∧ eval (fun i => z L i) R = 0) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ P ∣ F ∧ Q ∣ F ∧ R ∣ F

/-- A polynomial of degree at most three has at most one nonlinear irreducible
factor up to associates, and that factor has degree at most three. -/
def H2 : Prop :=
  ∀ F P Q : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
    Irreducible P → Irreducible Q → 2 ≤ P.totalDegree → 2 ≤ Q.totalDegree →
    P ∣ F → Q ∣ F → P.totalDegree ≤ 3 ∧ Associated Q P

/-- A line intersects an irreducible conic in at most two distinct points. -/
def H3 : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℝ, Irreducible P → P.totalDegree = 2 →
    ∀ a b c : ℝ², a ≠ b → a ≠ c → b ≠ c → c ∈ line[ℝ, a, b] →
    eval (fun i => a i) P = 0 → eval (fun i => b i) P = 0 →
    eval (fun i => c i) P ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2.H2 := by
  intro incidence factors conic d δ hδ
  obtain ⟨N, hN⟩ := incidence d δ hδ
  refine ⟨max N 1, ?_⟩
  intro T hn _ P Q R hp hq hr lp lq lr up uq ur A ha x y z hm hz
  obtain ⟨F, hf, df, pf, qf, rf⟩ :=
    hN T (by omega) P Q R hp hq hr lp lq lr up uq ur A ha x y z hm hz
  obtain ⟨dp, qp⟩ := factors F P Q hf df hp hq lp lq pf qf
  obtain ⟨_, rp⟩ := factors F P R hf df hp hr lp lr pf rf
  refine ⟨?_, qp, rp⟩
  have ht : 0 < T.card := by omega
  have hpos : 0 < δ * (T.card : ℝ)^2 := by positivity
  have hA : 0 < A.card := by exact_mod_cast (lt_of_lt_of_le hpos ha)
  obtain ⟨L, hL⟩ := Finset.card_pos.mp hA
  obtain ⟨_, _, _, hxy, hxz, hyz, he, hmem⟩ := hm L hL
  obtain ⟨vx, vy, vz⟩ := hz L hL
  obtain ⟨U, hu⟩ := qp.dvd
  obtain ⟨V, hv⟩ := rp.dvd
  have n2 : P.totalDegree ≠ 2 := by
    intro eq
    apply conic P hp eq (x L) (y L) (z L) hxy hxz hyz (he.symm ▸ hmem) vx
      (by rw [hu, map_mul, vy, zero_mul])
    rw [hv, map_mul, vz, zero_mul]
  omega

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1
