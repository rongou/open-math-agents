import OMAStatements.S_mo_269104
import Mathlib
open Set Filter Topology OMA.S_mo_269104
open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_mo_269104.main := by
  classical
  intro E M _ _ _ _ _ I hI o p hp ho hn hU D hDo hD hs hend hPS
  obtain ⟨U,hU,hpos⟩ := hU
  have hDU : D ⁻¹' U ∈ 𝓝 o := D.continuous.continuousAt.preimage_mem_nhds (by simpa only [hDo] using hU : U ∈ 𝓝 (D o))
  obtain ⟨s,hs0,hsU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hDU)
  let r := s / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hin {x : M} (hx : dist x o ≤ r) : x ∈ U ∧ D x ∈ U := hsU (by change dist x o < s; dsimp [r] at hx; linarith)
  have hnn {x : M} (hx : x ∈ U) : 0 ≤ I x := by
    by_cases he : x = o
    · simp [he,ho]
    · exact (hpos _ hx he).le
  have hpr : r < dist p o := lt_of_not_ge fun h => (not_lt_of_ge (hnn (hin h).1)) hn
  let A := {b : ℝ | Reach I o p b}
  have hnon : A.Nonempty := by
    obtain ⟨γ⟩ := hp
    obtain ⟨b,hb⟩ := (isCompact_range (hI.continuous.comp γ.continuous)).bddAbove
    exact ⟨b, γ, fun t => hb (mem_range_self t)⟩
  have hcross (γ : Path o p) : ∃ t, dist (γ t) o = r := by
    have hc : Continuous (fun t => dist (γ t) o) := γ.continuous.dist continuous_const
    have hh := isPreconnected_range hc
    have h0 : (0:ℝ) ∈ range (fun t => dist (γ t) o) := ⟨0,by simp⟩
    have h1 : dist p o ∈ range (fun t => dist (γ t) o) := ⟨1,by simp⟩
    exact hh.ordConnected.out h0 h1 ⟨hr.le,hpr.le⟩
  have hl : ∀ b ∈ A, 0 ≤ b := by
    rintro b ⟨γ,hγ⟩; simpa [ho] using hγ 0
  have hbd : BddBelow A := ⟨0,hl⟩
  let c := sInf A
  have hc : 0 ≤ c := le_csInf hnon hl
  let e := fun n : ℕ => (1:ℝ) / (n+1)
  have he (n) : 0 < e n := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have happ (n : ℕ) : ∃ γ : Path o p, ∀ t, I (γ t) < c + e n := by
    obtain ⟨b,hb,hlt⟩ := exists_lt_of_csInf_lt hnon (show c < c + e n by linarith [he n])
    obtain ⟨γ,hγ⟩ := hb
    exact ⟨γ,fun t => (hγ t).trans_lt hlt⟩
  choose γ hγ using happ
  have hcp : 0 < c := by
    by_contra! hc0
    have hz : c = 0 := le_antisymm hc0 hc
    choose t ht using fun n => hcross (γ n)
    let x := fun n => γ n (t n)
    have hx (n) : dist (x n) o = r := ht n
    have hi (n) := hin (hx n).le
    have hb (n) : I (x n) ≤ e n := by simpa [hz,x] using (hγ n (t n)).le
    have hlim : Tendsto (I ∘ x) atTop (𝓝 0) := squeeze_zero (fun n => hnn (hi n).1) hb he0
    have hdlim : Tendsto (fun n => I (x n) - I (D (x n))) atTop (𝓝 0) := squeeze_zero (fun n => sub_nonneg.mpr (hD _)) (fun n => show _ ≤ e n by linarith [hb n, hnn (hi n).2]) he0
    obtain ⟨y,k,hk,hy⟩ := hPS x 0 hlim hdlim
    have hyd : dist y o = r := tendsto_nhds_unique (hy.dist tendsto_const_nhds) (by simpa [Function.comp_def,hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)))
    have hyI : I y = 0 := tendsto_nhds_unique (hI.continuous.continuousAt.tendsto.comp hy) (hlim.comp hk.tendsto_atTop)
    have := hpos y (hin hyd.le).1 (by intro h; simp [h] at hyd; linarith)
    linarith
  obtain ⟨δ,hδ⟩ := hend
  have hnear (n : ℕ) : ∃ t, c - min (e n) (c/2) < I (D (γ n t)) := by
    by_contra! hh
    let η : Path o (D p) := ((γ n).map D.continuous).cast hDo.symm rfl
    have hm : c - min (e n) (c/2) ∈ A := by
      refine ⟨η.trans δ, fun t => ?_⟩
      have hh' : (η.trans δ) t ∈ range η ∪ range δ := by rw [← Path.trans_range]; exact mem_range_self t
      rcases hh' with ⟨u,hu⟩ | ⟨u,hu⟩
      · rw [← hu]; exact hh u
      · rw [← hu]; linarith [hδ u,min_le_right (e n) (c/2)]
    have := csInf_le hbd hm
    change c ≤ _ at this
    linarith [lt_min (he n) (half_pos hcp)]
  choose t ht using hnear
  let x := fun n => γ n (t n)
  have hlo (n) : c - e n ≤ I (D (x n)) := by have := ht n; change _ < I (D (x n)) at this; linarith [min_le_left (e n) (c/2)]
  have hhi (n) : I (x n) ≤ c + e n := (hγ n _).le
  have hxlim : Tendsto (I ∘ x) atTop (𝓝 c) := tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub he0) (by simpa using tendsto_const_nhds.add he0) (fun n => (hlo n).trans (hD _)) hhi
  have hdlim : Tendsto (fun n => I (x n) - I (D (x n))) atTop (𝓝 0) := squeeze_zero (fun n => sub_nonneg.mpr (hD _)) (fun n => show _ ≤ e n + e n by linarith [hhi n,hlo n]) (by simpa using he0.add he0)
  obtain ⟨y,k,hk,hy⟩ := hPS x c hxlim hdlim
  have hyI : I y = c := tendsto_nhds_unique (hI.continuous.continuousAt.tendsto.comp hy) (hxlim.comp hk.tendsto_atTop)
  have hd : I y - I (D y) = 0 := tendsto_nhds_unique ((hI.continuous.continuousAt.tendsto.comp hy).sub ((hI.continuous.comp D.continuous).continuousAt.tendsto.comp hy)) (hdlim.comp hk.tendsto_atTop)
  exact ⟨y,hyI.symm ▸ hcp,hs y (by linarith)⟩
