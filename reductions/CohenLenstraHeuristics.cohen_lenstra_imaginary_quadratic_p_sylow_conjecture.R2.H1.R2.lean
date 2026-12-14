import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2
import Mathlib

/-! # Elementary quotients and bounded rank slices

The arithmetic inputs concern the elementary quotients, and the lifts to
a given target on fields with bounded p-rank. A finite group inequality
controls the tail. A random p-adic presentation of rank r has mean
exactly the number of elementary quotients, even at higher exponents.
Credit to Friedman and Washington, Cohen and Lenstra, and Sawin and Wood.
Syxtek (@Atlascassiel), with Codex.
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2

open CohenLenstraHeuristics Filter
open scoped Classical BigOperators NumberField Topology

/-- Each elementary quotient count has limiting mean one. Only the
number of elements killed by p is needed in each field. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ k : ℕ,
  Tendsto (fun X => (∑ d : ↥(imagQuadRadicandsUpTo X),
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))
    let t := Nat.card (powMonoidHom p : A →* A).ker
    ((∏ i ∈ Finset.range k, (t - p^i) : ℕ) : ℝ)) /
    (imagQuadRadicandsUpTo X).card) atTop (𝓝 1)

/-- At each fixed p-torsion cutoff, the signed mean excess of lifts to
the target over quotients onto its elementary reduction tends to zero. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B → ∀ L : ℕ,
  let b := Nat.log p (Nat.card (powMonoidHom p : B →* B).ker)
  Tendsto (fun X => (∑ d : ↥(imagQuadRadicandsUpTo X),
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))
    let t := Nat.card (powMonoidHom p : A →* A).ker
    if t ≤ L then (Nat.card {f : A →* B // Function.Surjective f} : ℝ) -
      ((∏ i ∈ Finset.range b, (t-p^i) : ℕ) : ℝ) else 0) /
    (imagQuadRadicandsUpTo X).card) atTop (𝓝 0)

/-- A higher elementary count dominates the weighted quotient error for
every finite abelian source. Its degree and constant depend only on the target. -/
def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B →
  let b := Nat.log p (Nat.card (powMonoidHom p : B →* B).ker)
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (A : Type) [CommGroup A] [Finite A],
    let t := Nat.card (powMonoidHom p : A →* A).ker
    let E (j : ℕ) := ((∏ i ∈ Finset.range j, (t-p^i) : ℕ) : ℝ)
    ((t : ℝ)+1) * |(Nat.card {f : A →* B // Function.Surjective f} : ℝ) - E b| ≤
      C * (1 + E k)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 := by
  intro h1 h2 h3 p _ hp B hB hg
  classical
  let D := imagQuadRadicandsUpTo
  let A (X : ℕ) (d : ↥(D X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  let t (X : ℕ) (d : ↥(D X)) := Nat.card (powMonoidHom p : A X d →* A X d).ker
  let E (k X : ℕ) (d : ↥(D X)) := ((∏ i ∈ Finset.range k, (t X d-p^i) : ℕ) : ℝ)
  let b := Nat.log p (Nat.card (powMonoidHom p : B →* B).ker)
  let s (X : ℕ) (d : ↥(D X)) := (Nat.card {f : A X d →* B // Function.Surjective f} : ℝ)
  let v (X : ℕ) (d : ↥(D X)) := s X d - E b X d
  let u (L X : ℕ) (d : ↥(D X)) := if t X d ≤ L then v X d else 0
  let av (f : (X : ℕ) → ↥(D X) → ℝ) (X : ℕ) := (∑ d, f X d) / (D X).card
  have elem (k : ℕ) : Tendsto (av (E k)) atTop (𝓝 1) := h1 p hp k
  have slice (L : ℕ) : Tendsto (av (u L)) atTop (𝓝 0) := h2 p hp B hB hg L
  obtain ⟨k,C,hC,cap⟩ := h3 p hp B hB hg
  have hbound (X : ℕ) (d : ↥(D X)) :
      ((t X d : ℝ)+1) * |v X d| ≤ C * (1+E k X d) := by
    let : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    let : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    let : Finite (A X d) := by dsimp [A]; infer_instance
    exact cap (A X d)
  have diff : Tendsto (av v) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L,hL⟩ := exists_nat_gt (6*C/ε)
    have hLpos : 0 < (L : ℝ)+1 := by positivity
    have scale : C/((L : ℝ)+1)*3 < ε/2 := by
      have hl := (div_lt_iff₀ hε).mp hL
      have hz : C/((L : ℝ)+1)*3 = (C*3)/((L : ℝ)+1) := by ring
      rw [hz]
      apply (div_lt_iff₀ hLpos).2
      nlinarith
    filter_upwards [(Metric.tendsto_nhds.mp (slice L)) (ε/2) (by positivity),
      (elem k).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with X hs he
    have point (d : ↥(D X)) : |v X d-u L X d| ≤ C/((L : ℝ)+1)*(1+E k X d) := by
      by_cases small : t X d ≤ L
      · simp only [u,if_pos small,sub_self,abs_zero]
        have : 0 ≤ E k X d := by dsimp [E]; positivity
        positivity
      · simp only [u,if_neg small,sub_zero]
        rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
        have hlt : (L : ℝ) ≤ (t X d : ℝ) := by exact_mod_cast (le_of_not_ge small)
        calc
          _ = ((L : ℝ)+1)*|v X d| := mul_comm _ _
          _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add hlt (le_refl (1 : ℝ))) (abs_nonneg _)).trans
            (hbound X d)
    have hn : 0 ≤ ((D X).card : ℝ) := Nat.cast_nonneg _
    have oneAvg : ((D X).card : ℝ) / (D X).card ≤ 1 := by
      by_cases hz : ((D X).card : ℝ) = 0 <;> simp [hz]
    have bound : |av v X-av (u L) X| ≤ C/((L : ℝ)+1)*(1+av (E k) X) := by
      change |(∑ d, v X d)/(D X).card-(∑ d, u L X d)/(D X).card| ≤ _
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hn]
      calc
        _ ≤ (∑ d, |v X d-u L X d|)/(D X).card :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn
        _ ≤ (∑ d, C/((L : ℝ)+1)*(1+E k X d))/(D X).card :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => point d) hn
        _ = C/((L : ℝ)+1)*(((D X).card : ℝ)/(D X).card+av (E k) X) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
          rw [mul_div_assoc,add_div]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add oneAvg le_rfl) (div_nonneg hC hLpos.le)
    have tail : |av v X-av (u L) X| < ε/2 := by
      apply lt_of_le_of_lt bound
      apply lt_of_le_of_lt _ scale
      exact mul_le_mul_of_nonneg_left (by change av (E k) X < 2 at he; linarith)
        (div_nonneg hC hLpos.le)
    rw [Real.dist_eq,sub_zero] at hs ⊢
    calc
      |av v X| = |(av v X-av (u L) X)+av (u L) X| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  have total := diff.add (elem b)
  rw [zero_add] at total
  apply total.congr
  intro X
  change (∑ d, v X d)/(D X).card + (∑ d, E b X d)/(D X).card = (∑ d, s X d)/(D X).card
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact sub_add_cancel _ _

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2
