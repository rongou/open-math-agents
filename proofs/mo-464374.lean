import OMAStatements.S_mo_464374

-- Problem: Divergence of Lorentz L^{p,q} quasinorms as p → ∞ (MathOverflow 464374)
-- Upstream: statements/mo-464374.lean (OMA.S_mo_464374.main)
-- Credit: @yhay81

namespace OMA.P_mo_464374

open MeasureTheory OMA.S_mo_464374

private lemma exists_pos_level {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : ¬ (f =ᵐ[μ] 0)) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < μ {x | ε < |f x|} := by
  have hne : μ {x | f x ≠ 0} ≠ 0 := by
    intro h0
    apply hf
    rw [Filter.EventuallyEq, ae_iff]
    exact h0
  have hsub : {x | f x ≠ 0} ⊆ ⋃ n : ℕ, {x | (1 : ℝ) / (n + 1 : ℝ) < |f x|} := by
    intro x hx
    rw [Set.mem_iUnion]
    have hpos : 0 < |f x| := abs_pos.mpr hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, hn⟩
  by_contra hall
  push Not at hall
  have hzero : μ (⋃ n : ℕ, {x | (1 : ℝ) / (n + 1 : ℝ) < |f x|}) = 0 := by
    rw [measure_iUnion_null_iff]
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact le_antisymm (hall _ hpos) zero_le
  exact hne (measure_mono_null hsub hzero)

private lemma min_le_rpow_of_ge_one (c : ENNReal) {p : ℝ} (hp : 1 ≤ p) :
    min c 1 ≤ c ^ (1 / p) := by
  have h0 : 0 ≤ (1 / p : ℝ) := by positivity
  have h1 : (1 / p : ℝ) ≤ 1 := div_le_one_of_le₀ hp (by linarith)
  rcases le_total c 1 with hc | hc
  · rw [min_eq_left hc]
    calc
      c = c ^ (1 : ℝ) := (ENNReal.rpow_one c).symm
      _ ≤ c ^ (1 / p) := ENNReal.rpow_le_rpow_of_exponent_ge hc h1
  · rw [min_eq_right hc]
    calc
      (1 : ENNReal) = 1 ^ (1 / p) := (ENNReal.one_rpow _).symm
      _ ≤ c ^ (1 / p) := ENNReal.rpow_le_rpow hc h0

private lemma rpow_ge_min_on_Icc {ε q t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Set.Icc (ε / 2) ε) :
    min ((ε / 2) ^ (q - 1)) (ε ^ (q - 1)) ≤ t ^ (q - 1) := by
  rcases le_total 0 (q - 1) with hq | hq
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by linarith) ht.1 hq)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 hq)

end OMA.P_mo_464374

theorem OMA.solution : type_of% @OMA.S_mo_464374.main := by
  intro X _ μ q hq f hf
  obtain ⟨ε, hε, hcpos⟩ := OMA.P_mo_464374.exists_pos_level μ f hf
  set c := μ {x | ε < |f x|}
  set m := min ((ε / 2) ^ (q - 1)) (ε ^ (q - 1))
  have hm : 0 < m := lt_min (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hε _)
  set K : ENNReal := ENNReal.ofReal (m * (ε / 2)) ^ (1 / q) * min c 1
  have hKpos : 0 < K := by
    have h1 : 0 < ENNReal.ofReal (m * (ε / 2)) ^ (1 / q) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
    have h2 : (0 : ENNReal) < min c 1 := lt_min hcpos zero_lt_one
    exact ENNReal.mul_pos h1.ne' h2.ne'
  have hbound : ∀ p : ℝ, 1 ≤ p → ENNReal.ofReal (p ^ (1 / q)) * K ≤
      OMA.S_mo_464374.lorentzNorm μ f p q := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hqdiv : 0 ≤ q / p := by positivity
    have h1q : 0 ≤ 1 / q := by positivity
    have hint : ENNReal.ofReal (m * (ε / 2)) * c ^ (q / p) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := by
      have hsub : Set.Icc (ε / 2) ε ⊆ Set.Ioi (0 : ℝ) := fun t ht => by
        show (0 : ℝ) < t; linarith [ht.1]
      calc
        ENNReal.ofReal (m * (ε / 2)) * c ^ (q / p)
            = (ENNReal.ofReal m * c ^ (q / p)) * ENNReal.ofReal (ε / 2) := by
              rw [ENNReal.ofReal_mul hm.le]; ring
        _ = (ENNReal.ofReal m * c ^ (q / p)) * MeasureTheory.volume (Set.Icc (ε / 2) ε) := by
              rw [Real.volume_Icc]; congr 2; ring
        _ = ∫⁻ _t in Set.Icc (ε / 2) ε, ENNReal.ofReal m * c ^ (q / p) := by
              rw [MeasureTheory.setLIntegral_const]
        _ ≤ ∫⁻ t in Set.Icc (ε / 2) ε,
              ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := by
              refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht => ?_
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal (OMA.P_mo_464374.rpow_ge_min_on_Icc hε ht)) ?_
              refine ENNReal.rpow_le_rpow (MeasureTheory.measure_mono fun x hx => ?_) hqdiv
              exact lt_of_le_of_lt ht.2 hx
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) :=
              MeasureTheory.lintegral_mono_set hsub
    have hrpow : K ≤
        (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p)) ^ (1 / q) := by
      calc
        K = ENNReal.ofReal (m * (ε / 2)) ^ (1 / q) * min c 1 := rfl
        _ ≤ ENNReal.ofReal (m * (ε / 2)) ^ (1 / q) * c ^ (1 / p) :=
            mul_le_mul_right (OMA.P_mo_464374.min_le_rpow_of_ge_one c hp) _
        _ = ENNReal.ofReal (m * (ε / 2)) ^ (1 / q) * (c ^ (q / p)) ^ (1 / q) := by
            rw [← ENNReal.rpow_mul, show (q / p) * (1 / q) = 1 / p by field_simp]
        _ = (ENNReal.ofReal (m * (ε / 2)) * c ^ (q / p)) ^ (1 / q) :=
            (ENNReal.mul_rpow_of_nonneg _ _ h1q).symm
        _ ≤ (∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p)) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hint h1q
    exact mul_le_mul_right hrpow _
  have htend : Filter.Tendsto (fun p : ℝ => ENNReal.ofReal (p ^ (1 / q)) * K)
      Filter.atTop (nhds ⊤) := by
    have h1 : Filter.Tendsto (fun p : ℝ => ENNReal.ofReal (p ^ (1 / q)))
        Filter.atTop (nhds ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop (by positivity))
    simpa [ENNReal.top_mul hKpos.ne'] using
      ENNReal.Tendsto.mul_const (b := K) h1 (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.tendsto_nhds_top_iff_nnreal] at htend ⊢
  intro b
  filter_upwards [htend b, Filter.eventually_ge_atTop (1 : ℝ)] with p hp1 hp2
  exact lt_of_lt_of_le hp1 (hbound p hp2)
