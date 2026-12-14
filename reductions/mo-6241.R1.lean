import OMAStatements.S_mo_6241

-- Credit: @bigdegenenergy
namespace OMA.R_mo_6241_R1

open OMA.S_mo_6241
open scoped ContDiff Topology
open Filter

/-- Discreteness supplies a uniform gap, by isolating zero in the lattice. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Λ : AddSubgroup (Coord n)), DiscreteTopology ↥Λ →
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Λ, a ≠ 0 → 4 * r ≤ ‖a‖

/-- A local smoothing of the inversion singularity, flat on an outer collar.

Construction: write s = normSq u and b = (r / 2)^2. Choose a smooth
nondecreasing cutoff χ, zero for s ≤ b/4 and one for s ≥ b/2. Take a
primitive φ of (1-χ(s)) s/b + χ(s), and add ε(1-χ(s)) log s to φ.
Before adding the logarithm the two Levi eigenvalues φ' and φ'+sφ''
are positive for s > 0: φ' is positive and nondecreasing there.
The added logarithm has nonnegative Levi form where χ=0, vanishes
where χ=1, and has bounded Levi form on the intervening compact annulus.
Thus sufficiently small ε > 0 preserves positivity. Near the divisor,
put A = 1 + ∑_{j≠i}|w_j|². Since s = |w_i| A, the chart potential
is |w_i|² A²/(2b) + ε log A, up to a constant and a pluriharmonic
term off w_i=0. On the divisor its Levi form is the sum of a positive
normal term and ε times the positive Fubini–Study form along the divisor.
Elsewhere the chart map is locally biholomorphic, and the radial
potential in chart coordinates gives the required form there. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (r : ℝ), 0 < r →
    ∃ (flat : Coord n [⋀^Fin 2]→L[ℝ] ℝ) (model : TwoForm n),
      IsKahlerForm Set.univ (fun _ => flat) ∧
      IsKahlerForm ({0}ᶜ : Set (Coord n)) model ∧
      (∀ u, model (-u) = model u) ∧
      (∀ u, (r / 2)^2 ≤ normSq u → model u = flat) ∧
      ∀ (c : Coord n) (i : Fin n),
        ∃ chartForm : TwoForm n, IsKahlerForm (blowupChartDomain i r) chartForm ∧
          ∀ z : Coord n, normSq (z - c) < r ^ 2 → z i ≠ c i →
            ∀ v : Fin 2 → Coord n,
              chartForm (quotientChart c i z) (fun k => fderiv ℝ (quotientChart c i) z (v k)) =
                model (z - c) v

/-- Kählerness is local and preserved by translations: pullback by x ↦ x-c
has identity tangent map and commutes with the exterior derivative. -/
def H3 : Prop :=
  ∀ (n : ℕ) (U : Set (Coord n)) (f : TwoForm n), IsOpen U →
    (∀ x ∈ U, ∃ (V : Set (Coord n)) (g : TwoForm n) (c : Coord n),
      IsOpen V ∧ x - c ∈ V ∧ IsKahlerForm V g ∧
        f =ᶠ[𝓝 x] (fun y => g (y - c))) → IsKahlerForm U f

section

private lemma norm_sq_le_coord {n : ℕ} (u : Coord n) : ‖u‖ ^ 2 ≤ normSq u := by
  have hs : 0 ≤ normSq u := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (u i))
  have h : ‖u‖ ≤ Real.sqrt (normSq u) := by
    apply (pi_norm_le_iff_of_nonneg (x := (u : Fin n → ℂ)) (Real.sqrt_nonneg _)).2
    intro i
    have hi : Complex.normSq (u i) ≤ normSq u :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ i)
    rw [← Complex.sq_norm] at hi
    nlinarith [Real.sq_sqrt hs, norm_nonneg (u i), Real.sqrt_nonneg (normSq u)]
  nlinarith [Real.sq_sqrt hs, norm_nonneg u, Real.sqrt_nonneg (normSq u)]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_6241.main := by
  classical
  intro gap modelExists localK n hn Λ hΛ _
  letI : DiscreteTopology ↥Λ := hΛ
  obtain ⟨r, hr, hgap⟩ := gap n Λ hΛ
  obtain ⟨flat, model, hflat, hmodel, heven, hcollar, hcharts⟩ := modelExists n hn r hr
  let near (z c : Coord n) : Prop := c + c ∈ Λ ∧ ‖z - c‖ < r
  have unique (z c d : Coord n) (hc : near z c) (hd : near z d) : c = d := by
    by_contra hne
    have hsub : c - d ≠ 0 := sub_ne_zero.mpr hne
    have hm : (2 : ℝ) • (c - d) ∈ Λ := by
      rw [two_smul]
      convert Λ.sub_mem hc.1 hd.1 using 1 <;> abel
    have hz : (2 : ℝ) • (c - d) ≠ 0 := smul_ne_zero (by norm_num) hsub
    have hl := hgap _ hm hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hl
    have hb : ‖c - d‖ ≤ ‖z - d‖ + ‖z - c‖ := by
      convert norm_sub_le (z - d) (z - c) using 1 <;> abel
    have hc' := hc.2
    have hd' := hd.2
    linarith
  let f : TwoForm n := fun z =>
    if h : ∃ c, near z c then model (z - Classical.choose h) else flat
  have hf_near {z c : Coord n} (h : near z c) : f z = model (z - c) := by
    have hex : ∃ d, near z d := ⟨c, h⟩
    have heq := unique z (Classical.choose hex) c (Classical.choose_spec hex) h
    simp only [f, dif_pos hex, heq]
  have hf_far {z : Coord n} (h : ¬ ∃ c, near z c) : f z = flat := by
    simp only [f, dif_neg h]
  have hopen : IsOpen (RegularLifts Λ) := by
    change IsOpen ((fun z : Coord n => z + z) ⁻¹' (↑Λ : Set (Coord n))ᶜ)
    exact (AddSubgroup.isClosed_of_discrete (H := Λ)).isOpen_compl.preimage
      (continuous_id.add continuous_id)
  refine ⟨f, localK n _ f hopen ?_, ?_, ?_, r, hr, hgap, ?_⟩
  · intro x hx
    by_cases hex : ∃ c, near x c
    · obtain ⟨c, hc⟩ := hex
      have hxc : x - c ∈ ({0}ᶜ : Set (Coord n)) := by
        change x - c ≠ 0
        intro heq
        have h' := sub_eq_zero.mp heq
        exact hx (h' ▸ hc.1)
      refine ⟨_, model, c, isClosed_singleton.isOpen_compl, hxc, hmodel, ?_⟩
      have hnb : Metric.ball c r ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hc.2)
      filter_upwards [hnb] with y hy
      exact hf_near ⟨hc.1, by simpa [Metric.mem_ball, dist_eq_norm] using hy⟩
    · refine ⟨Set.univ, (fun _ => flat), 0, isOpen_univ, Set.mem_univ _, hflat, ?_⟩
      filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
      by_cases hey : ∃ c, near y c
      · obtain ⟨c, hc⟩ := hey
        rw [hf_near hc]
        have hx' : r ≤ ‖x - c‖ := le_of_not_gt (fun h => hex ⟨c, hc.1, h⟩)
        have hy' : ‖y - x‖ < r / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        have htri : ‖x - c‖ ≤ ‖y - c‖ + ‖y - x‖ := by
          convert norm_sub_le (y - c) (y - x) using 1 <;> abel
        exact hcollar _ (le_trans (by nlinarith [norm_nonneg (y - c)]) (norm_sq_le_coord _))
      · exact hf_far hey
  · intro z _ a ha
    have hshift (c : Coord n) : near z c ↔ near (z + a) (c + a) := by
      have heq : z + a - (c + a) = z - c := by abel
      have haa := Λ.add_mem ha ha
      change (c + c ∈ Λ ∧ ‖z - c‖ < r) ↔ ((c + a) + (c + a) ∈ Λ ∧ _)
      rw [heq, show c + a + (c + a) = (c + c) + (a + a) by abel]
      constructor
      · rintro ⟨hc, hb⟩
        exact ⟨Λ.add_mem hc haa, hb⟩
      · rintro ⟨hc, hb⟩
        exact ⟨by simpa using Λ.sub_mem hc haa, hb⟩
    by_cases hex : ∃ c, near z c
    · obtain ⟨c, hc⟩ := hex
      rw [hf_near hc, hf_near ((hshift c).1 hc)]
      congr 1
      abel
    · rw [hf_far hex, hf_far]
      rintro ⟨d, hd⟩
      exact hex ⟨d - a, (hshift (d - a)).2 (by simpa using hd)⟩
  · intro z _
    have hneg (c : Coord n) : near z c ↔ near (-z) (-c) := by
      change (c + c ∈ Λ ∧ ‖z - c‖ < r) ↔ (-c + -c ∈ Λ ∧ ‖-z - -c‖ < r)
      rw [show -z - -c = -(z - c) by abel, norm_neg, ← neg_add, Λ.neg_mem_iff]
    by_cases hex : ∃ c, near z c
    · obtain ⟨c, hc⟩ := hex
      rw [hf_near hc, hf_near ((hneg c).1 hc), show -z - -c = -(z - c) by abel, heven]
    · rw [hf_far hex, hf_far]
      rintro ⟨d, hd⟩
      exact hex ⟨-d, (hneg (-d)).2 (by simpa using hd)⟩
  · intro c hc i
    obtain ⟨chartForm, hk, hchart⟩ := hcharts c i
    refine ⟨chartForm, hk, ?_⟩
    intro z hz hi v
    have hnear : near z c := ⟨hc, by nlinarith [norm_sq_le_coord (z - c), norm_nonneg (z - c)]⟩
    rw [hf_near hnear]
    exact hchart z hz hi v

end

end OMA.R_mo_6241_R1
