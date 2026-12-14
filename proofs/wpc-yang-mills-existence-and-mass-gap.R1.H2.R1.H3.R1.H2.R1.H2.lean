import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Filter
open scoped Topology

private theorem timePair_strictMono {r : ℝ} (hr : 0 < r) :
    StrictMono (fun i : Fin 2 => time (Hierarchy.timePair r i)) := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  subst i
  subst j
  change -(r / 2) < r / 2
  linarith

/-- Euclidean reconstruction and exclusion of the empty Wick profile contradict
vanishing of the centered-trace continuation on the ordered tube. -/
theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro g C order T k _ _ _ _ hprop _ _ hvanish
  have htrace (r : ℝ) (hr : 0 < r) : T.traceTwo r = 0 := by
    have hmono := timePair_strictMono hr
    have htube : Hierarchy.imaginaryTimes (Hierarchy.timePair r) ∈ Hierarchy.orderedTube 2 := by
      simpa [Hierarchy.orderedTube, Hierarchy.imaginaryTimes, Complex.mul_im] using hmono
    exact (hprop.reconstruction.root (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩)
      (Hierarchy.timePair r) hmono).symm.trans (hvanish _ _ htube)
  apply hprop.nonfree.excludes []
  have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0 := self_mem_nhdsWithin
  filter_upwards [hpos] with r hr
  simpa [Hierarchy.wickProfile] using htrace r hr
