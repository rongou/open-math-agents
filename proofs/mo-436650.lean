import OMAStatements.S_mo_436650

open Filter OMA.S_mo_436650
open scoped Topology

private noncomputable def twoValues (x y : ℝ) : ℝ :=
  if |y| < 1 then (if 0 < x then 1 else 0) else x

theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  let p : Line := ((0 : ℝ) : Line)
  let q : Line := ((1 : ℝ) : Line)
  let X := extend twoValues {p} {p}
  have honto (t : ℝ) : ∃ x y, twoValues x y = t :=
    ⟨t, 2, by norm_num [twoValues]⟩
  have hX : Number X := Number.apply twoValues honto (Number.point p) (Number.point p)
  have hp : p ∈ X := by
    refine ⟨p, Set.mem_singleton _, p, Set.mem_singleton _, fun _ => 0, fun _ => 0,
      tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    simpa [twoValues, p] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p))
  have hq : q ∈ X := by
    let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hu₀ : Tendsto u atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hu : Tendsto (fun n => (u n : Line)) atTop (𝓝 p) :=
      OnePoint.continuous_coe.continuousAt.tendsto.comp hu₀
    have hout (n : ℕ) : twoValues (u n) 0 = 1 := by
      have hu_pos : 0 < u n := by positivity
      simp [twoValues, hu_pos]
    refine ⟨p, Set.mem_singleton _, p, Set.mem_singleton _, u, fun _ => 0, hu,
      tendsto_const_nhds, ?_⟩
    simpa only [hout] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => q) atTop (𝓝 q))
  have hsubset : X ⊆ ({p, q} : Set Line) := by
    intro z hz
    rcases hz with ⟨a, _, b, hb, u, v, _, hv, hz⟩
    have hb' : b = p := Set.mem_singleton_iff.mp hb
    subst b
    have hv' : Tendsto v atTop (𝓝 (0 : ℝ)) := by
      rw [← OnePoint.comap_coe_nhds]
      exact tendsto_comap_iff.mpr hv
    have hnear : ∀ᶠ n in atTop, |v n| < 1 :=
      hv'.eventually ((continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds
        (by norm_num : (0 : ℝ) ∈ (fun x : ℝ => |x|) ⁻¹' Set.Iio 1))
    have hz' : ∀ᶠ n in atTop, (twoValues (u n) (v n) : Line) ∈ ({p, q} : Set Line) := by
      filter_upwards [hnear] with n hn
      by_cases h : 0 < u n
      · simp [twoValues, hn, h, q]
      · simp [twoValues, hn, h, p]
    have hclosed : IsClosed ({p, q} : Set Line) := by
      rw [Set.insert_eq]
      exact isClosed_singleton.union isClosed_singleton
    exact hclosed.mem_of_tendsto hz hz'
  have hpq : p ≠ q := by
    intro h
    have h' : (0 : ℝ) = 1 := OnePoint.coe_injective h
    norm_num at h'
  have hnonsingleton : ¬ ∃ a : Line, X = {a} := by
    rintro ⟨a, ha⟩
    have hp' : p = a := Set.mem_singleton_iff.mp (ha ▸ hp)
    have hq' : q = a := Set.mem_singleton_iff.mp (ha ▸ hq)
    exact hpq (hp'.trans hq'.symm)
  intro heq
  have hmem : X ∈ {Y : Set Line | Number Y ∧ ¬ ∃ a : Line, Y = {a}} :=
    ⟨hX, hnonsingleton⟩
  rw [heq] at hmem
  have huniv : X = Set.univ := Set.mem_singleton_iff.mp hmem
  have htwo : ((2 : ℝ) : Line) ∈ X := by rw [huniv]; trivial
  rcases Set.mem_insert_iff.mp (hsubset htwo) with h | h
  · have h' : (2 : ℝ) = 0 := OnePoint.coe_injective h
    norm_num at h'
  · have h' : (2 : ℝ) = 1 := OnePoint.coe_injective (Set.mem_singleton_iff.mp h)
    norm_num at h'
