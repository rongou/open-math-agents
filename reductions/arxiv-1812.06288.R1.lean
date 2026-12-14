import OMAStatements.S_arxiv_1812_06288
import Mathlib

/-!
# Reduction to finite integral metrics with a large line

A rational linear approximation preserves the signs of finitely many
positive distances and triangle slacks. Clearing denominators then
preserves the full betweenness relation. Counting ordered pairs gives
a necessary lower bound on the size of a line in any counterexample.

The integral-distance reduction appears in Aboulker and Kapadia,
arXiv:1312.3214. The small-cardinality and 1–2 cases are from
arXiv:2405.19208 and arXiv:1205.1170, respectively.
-/

namespace OMA.R_arxiv_1812_06288_R1

open OMA.S_arxiv_1812_06288

private def IntegralDistances (V : Type) [MetricSpace V] : Prop :=
  ∀ x y : V, ∃ d : ℕ, dist x y = d

private def TwoDistances (V : Type) [MetricSpace V] : Prop :=
  ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2

private def HasUniversalLine (V : Type) [MetricSpace V] : Prop :=
  ∃ x y : V, x ≠ y ∧ line x y = Set.univ

private def LineDichotomy (V : Type) [MetricSpace V] [Fintype V] : Prop :=
  Fintype.card V ≤ (lines V).ncard ∨ HasUniversalLine V

private def SameBetweenness (V : Type) (M N : MetricSpace V) : Prop :=
  ∀ x y z : V,
    (@dist V N.toDist x y + @dist V N.toDist y z = @dist V N.toDist x z) ↔
      (@dist V M.toDist x y + @dist V M.toDist y z = @dist V M.toDist x z)

/-- Rational linear functionals can preserve finitely many strict positive signs. -/
def H1 : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (f : W →ₗ[ℚ] ℝ) (S : Finset W),
    ∃ q : W →ₗ[ℚ] ℚ, ∀ s ∈ S, 0 < f s → 0 < q s

/-- Ordered generators are counted in their line fibers. -/
def H2 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V] (r : ℕ),
    (∀ x y : V, x ≠ y → (line x y).ncard * ((line x y).ncard - 1) ≤ r) →
    Fintype.card V * (Fintype.card V - 1) ≤ (lines V).ncard * r

/-- Published cases of the Chen–Chvátal conjecture. -/
def H3 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V], 2 ≤ Fintype.card V →
    (Fintype.card V ≤ 5 ∨ TwoDistances V) → LineDichotomy V

/-- The remaining integral metrics have at least six points and a large line. -/
def H4 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V], 6 ≤ Fintype.card V →
    IntegralDistances V → (∃ x y : V, 2 < dist x y) → ¬ HasUniversalLine V →
    (∃ x y : V, x ≠ y ∧
      Fintype.card V ≤ (line x y).ncard * ((line x y).ncard - 1)) →
    Fintype.card V ≤ (lines V).ncard

theorem clear_distances (V : Type) [Fintype V] (D : V → V → ℚ)
    (hdiag : ∀ x, D x x = 0) (hsymm : ∀ x y, D x y = D y x)
    (htriangle : ∀ x y z, D x z ≤ D x y + D y z)
    (hpos : ∀ x y, x ≠ y → 0 < D x y) :
    ∃ (M : MetricSpace V) (c : ℝ), 0 < c ∧
      (∀ x y, @Dist.dist V M.toDist x y = c * (D x y : ℝ)) ∧
      ∀ x y, ∃ d : ℕ, @Dist.dist V M.toDist x y = d := by
  classical
  let N : ℕ := ∏ p : V × V, (D p.1 p.2).den
  have hN : 0 < N := by
    dsimp [N]
    apply Finset.prod_pos
    intro p hp
    exact (D p.1 p.2).den_pos
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  let delta : V → V → ℝ := fun x y ↦ (N : ℝ) * (D x y : ℝ)
  have hd0 : ∀ x, delta x x = 0 := by intro x; simp [delta, hdiag]
  have hds : ∀ x y, delta x y = delta y x := by intro x y; simp [delta, hsymm x y]
  have hdt : ∀ x y z, delta x z ≤ delta x y + delta y z := by
    intro x y z
    have ht : (D x z : ℝ) ≤ (D x y : ℝ) + (D y z : ℝ) := by exact_mod_cast htriangle x y z
    dsimp [delta]
    nlinarith
  have hdz : ∀ x y, delta x y = 0 → x = y := by
    intro x y h
    by_contra hn
    have hp : (0 : ℝ) < (D x y : ℝ) := by exact_mod_cast hpos x y hn
    have : 0 < delta x y := mul_pos hNreal hp
    linarith
  let M : MetricSpace V :=
    { dist := delta
      dist_self := hd0
      dist_comm := hds
      dist_triangle := hdt
      eq_of_dist_eq_zero := hdz _ _ }
  refine ⟨M, N, hNreal, ?_, ?_⟩
  · intro x y; rfl
  · intro x y
    have hdvd : (D x y).den ∣ N := by
      dsimp [N]
      exact Finset.dvd_prod_of_mem (fun p : V × V ↦ (D p.1 p.2).den) (Finset.mem_univ (x, y))
    obtain ⟨k, hk⟩ := hdvd
    have hq : (0 : ℚ) ≤ D x y := by
      by_cases h : x = y
      · subst y; simp [hdiag]
      · exact le_of_lt (hpos x y h)
    have hnum : 0 ≤ (D x y).num := by
      have := Rat.num_nonneg.mpr hq
      exact this
    let n : ℕ := (D x y).num.toNat * k
    refine ⟨n, ?_⟩
    change (N : ℝ) * (D x y : ℝ) = n
    rw [Rat.cast_def, hk]
    have hn : (((D x y).num.toNat : ℕ) : ℝ) = ((D x y).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    dsimp [n]
    push_cast
    rw [hn]
    have hden : ((D x y).den : ℝ) ≠ 0 := by exact_mod_cast (D x y).den_ne_zero
    field_simp


theorem integral_betweenness (approx : H1)
    (V : Type) [M : MetricSpace V] [Fintype V] :
    ∃ N : MetricSpace V, @IntegralDistances V N ∧ SameBetweenness V M N := by
  classical
  let W := Submodule.span ℚ (Set.range fun p : V × V ↦ dist p.1 p.2)
  have : Module.Finite ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let d (x y : V) : W := ⟨dist x y, Submodule.subset_span ⟨(x, y), rfl⟩⟩
  let slack (x y z : V) : W := d x y + d y z - d x z
  let S : Finset W := (Finset.univ.image fun p : V × V ↦ d p.1 p.2) ∪
    (Finset.univ.image fun p : V × V × V ↦ slack p.1 p.2.1 p.2.2)
  obtain ⟨q, hq⟩ := approx W W.subtype S
  let D (x y : V) : ℚ := q (d x y)
  have hdiag (x : V) : D x x = 0 := by
    have h : d x x = 0 := Subtype.ext (dist_self x)
    exact (congrArg q h).trans (map_zero q)
  have hsymm (x y : V) : D x y = D y x := congrArg q (Subtype.ext (dist_comm x y))
  have hpos (x y : V) (h : x ≠ y) : 0 < D x y := by
    apply hq
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (x, y)))
    · exact dist_pos.mpr h
  have heq (x y z : V) (h : dist x y + dist y z = dist x z) : D x y + D y z = D x z := by
    have hzero : slack x y z = 0 := Subtype.ext (sub_eq_zero.mpr h)
    simpa only [slack, map_sub, map_add, sub_eq_zero, D] using
      (congrArg q hzero).trans (map_zero q)
  have hlt (x y z : V) (h : dist x z < dist x y + dist y z) : D x z < D x y + D y z := by
    have hs : slack x y z ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (x, y, z)))
    simpa only [slack, map_sub, map_add, sub_pos, D] using
      hq (slack x y z) hs (sub_pos.mpr h)
  have htri (x y z : V) : D x z ≤ D x y + D y z := by
    rcases (dist_triangle x y z).lt_or_eq with h | h
    · exact (hlt x y z h).le
    · exact (heq x y z h.symm).ge
  have hold (x y z : V) : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  obtain ⟨N, c, hc, hscale, hN⟩ := clear_distances V D hdiag hsymm htri hpos
  refine ⟨N, hN, ?_⟩
  intro x y z
  rw [hscale, hscale, hscale, ← mul_add]
  constructor
  · intro h
    have hrat : D x y + D y z = D x z := by
      exact_mod_cast (mul_left_cancel₀ (ne_of_gt hc) h)
    by_contra hne
    exact (ne_of_lt (hlt x y z (lt_of_le_of_ne (hold x y z) (Ne.symm hne)))) hrat.symm
  · intro h
    have hr : (D x y : ℝ) + (D y z : ℝ) = (D x z : ℝ) := by
      exact_mod_cast heq x y z h
    rw [hr]

theorem line_eq_of_betweenness {V : Type} {M N : MetricSpace V}
    (h : SameBetweenness V M N) (x y : V) : @line V N x y = @line V M x y := by
  ext z
  exact or_congr (h z x y) (or_congr (h x z y) (h x y z))

theorem dichotomy_of_betweenness {V : Type} [Fintype V] {M N : MetricSpace V}
    (h : SameBetweenness V M N) (hN : @LineDichotomy V N _) : @LineDichotomy V M _ := by
  have hlines : @lines V N = @lines V M := by
    ext L
    simp only [lines, Set.mem_ofPred_eq, line_eq_of_betweenness h]
  rcases hN with hcount | ⟨x, y, hxy, hu⟩
  · exact Or.inl (hlines ▸ hcount)
  · exact Or.inr ⟨x, y, hxy, line_eq_of_betweenness h x y ▸ hu⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1812_06288.main := by
  intro approx count published residual V M _ hn
  obtain ⟨N, hN, hs⟩ := integral_betweenness approx V
  apply dichotomy_of_betweenness hs
  let : MetricSpace V := N
  by_cases hknown : Fintype.card V ≤ 5 ∨ TwoDistances V
  · exact published V hn hknown
  by_cases hlines : Fintype.card V ≤ (lines V).ncard
  · exact Or.inl hlines
  by_cases hu : HasUniversalLine V
  · exact Or.inr hu
  have h6 : 6 ≤ Fintype.card V := by omega
  have hfar : ∃ x y : V, 2 < dist x y := by
    by_contra! h
    apply hknown
    right
    intro x y hxy
    obtain ⟨d, hd⟩ := hN x y
    have hle : d ≤ 2 := by
      have hh := h x y
      rw [hd] at hh
      exact_mod_cast hh
    have hp : 0 < d := by
      have hh := dist_pos.mpr hxy
      rw [hd] at hh
      exact_mod_cast hh
    rcases (show d = 1 ∨ d = 2 by omega) with h1 | h2
    · left
      simpa [h1] using hd
    · right
      simpa [h2] using hd
  have hlarge : ∃ x y : V, x ≠ y ∧
      Fintype.card V ≤ (line x y).ncard * ((line x y).ncard - 1) := by
    by_contra hb
    have hl := count V (Fintype.card V - 1) (by
      intro x y hxy
      have hlt : (line x y).ncard * ((line x y).ncard - 1) < Fintype.card V :=
        lt_of_not_ge (fun h ↦ hb ⟨x, y, hxy, h⟩)
      omega)
    have hlt : (lines V).ncard * (Fintype.card V - 1) <
        Fintype.card V * (Fintype.card V - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  exact Or.inl (residual V h6 hN hfar hu hlarge)

end OMA.R_arxiv_1812_06288_R1
