import OMAStatements.S_mo_219810

open OMA.S_mo_219810
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219810.main) := by
  intro h
  let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
  have hopen : IsOpen Ω := by
    change IsOpen (Set.Ioo (0 : ℝ) 1)
    exact isOpen_Ioo
  have hconn : IsConnected Ω := by
    change IsConnected (Set.Ioo (0 : ℝ) 1)
    exact isConnected_Ioo zero_lt_one
  have hbdd : Bornology.IsBounded Ω := by
    change Bornology.IsBounded (Set.Ioo (0 : ℝ) 1)
    exact Metric.isBounded_Ioo (0 : ℝ) 1
  have hconv : Convex ℝ Ω := by
    change Convex ℝ (Set.Ioo (0 : ℝ) 1)
    exact convex_Ioo (0 : ℝ) 1
  have hvol : volume Ω = 1 := by
    change volume (Set.Ioo (0 : ℝ) 1) = 1
    rw [Real.volume_Ioo]
    norm_num
  have hu : Integrable (fun _ : Unit => (0 : ℝ)) (Measure.dirac ()) := by
    exact integrable_const (0 : ℝ)
  have hmain := h Unit (Measure.dirac ()) ℝ Ω hopen hconn hbdd hconv hvol
    (fun _ : Unit => (0 : ℝ)) hu
  obtain ⟨s, _φ, _hmem, hmp, _hconv, _hgrad⟩ := hmain
  have hmap0 : Measure.map s (Measure.dirac ()) = Measure.dirac (s ()) := by
    simp
  have hmap : Measure.dirac (s ()) = volume.restrict Ω := by
    rw [← hmap0]
    exact hmp.map_eq
  have hsingle := congrArg (fun ν : Measure ℝ => ν {s ()}) hmap
  have hright : (volume.restrict Ω) {s ()} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (s ()))]
    exact measure_mono_null (by intro x hx; exact hx.1) (by simp)
  have hone : (1 : ENNReal) = 0 := by
    calc
      (1 : ENNReal) = Measure.dirac (s ()) {s ()} := by simp
      _ = (volume.restrict Ω) {s ()} := hsingle
      _ = 0 := hright
  exact one_ne_zero hone
