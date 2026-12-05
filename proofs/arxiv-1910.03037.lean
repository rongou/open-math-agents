import OMAStatements.S_arxiv_1910_03037
import Mathlib

open Polynomial in
lemma OMA.series_sqrt {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (f : (PowerSeries k)ˣ) (c : kˣ)
    (hc : (c : k) ^ 2 = PowerSeries.constantCoeff (f : PowerSeries k)) :
    ∃ g : (PowerSeries k)ˣ, g ^ 2 = f := by
  have hH : HenselianRing (PowerSeries k) (Ideal.span {PowerSeries.X}) := inferInstance
  obtain ⟨g, hroot, _⟩ := hH.is_henselian (X ^ 2 - C (f : PowerSeries k))
    (monic_X_pow_sub_C _ (by norm_num)) (PowerSeries.C (c : k)) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [hc])
    (by
      have hu : IsUnit ((2 : PowerSeries k) * PowerSeries.C (c : k)) := by
        have e : (2 : PowerSeries k) * PowerSeries.C (c : k) = PowerSeries.C ((2 : k) * c) := by
          rw [map_mul, map_ofNat]
        rw [e]
        exact (IsUnit.mk0 _ (mul_ne_zero h2 c.ne_zero)).map PowerSeries.C
      have hd : (derivative (X ^ 2 - C (f : PowerSeries k))).eval (PowerSeries.C (c : k)) =
          2 * PowerSeries.C (c : k) := by
        simp [one_add_one_eq_two]
      rw [hd]
      exact hu.map _)
  have hg2 : g ^ 2 = (f : PowerSeries k) := by
    have h0 : eval g (X ^ 2 - C (f : PowerSeries k)) = 0 := hroot
    simp at h0
    exact sub_eq_zero.mp h0
  have hgu : IsUnit g := by
    have h1 : IsUnit (g * g) := by rw [← sq, hg2]; exact f.isUnit
    exact isUnit_of_mul_isUnit_left h1
  refine ⟨hgu.unit, Units.ext ?_⟩
  simp [hg2]

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hchar squares seriesSquares reduction
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hchar
  have hA : seriesSquares = squares.comap reduction := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨reduction g, (map_pow reduction g 2).symm⟩
    · rintro ⟨c, hc⟩
      have hc' : (c : k) ^ 2 = PowerSeries.constantCoeff (f : PowerSeries k) := by
        have h0 := congrArg (fun u : kˣ => (u : k)) hc
        simpa [reduction] using h0
      obtain ⟨g, hg⟩ := OMA.series_sqrt h2 f c hc'
      exact ⟨g, hg⟩
  refine ⟨hA, ?_⟩
  have hsurj : Function.Surjective reduction := by
    intro u
    refine ⟨Units.map ((PowerSeries.C : k →+* PowerSeries k).toMonoidHom) u, Units.ext ?_⟩
    simp [reduction]
  rw [hA, Subgroup.index_comap_of_surjective squares hsurj]
  show (powMonoidHom 2 : kˣ →* kˣ).range.index = 2
  rw [Subgroup.index_range, Nat.card_eq_two_iff]
  have hm1 : (-1 : kˣ) ∈ (powMonoidHom 2 : kˣ →* kˣ).ker := by simp [MonoidHom.mem_ker]
  refine ⟨⟨1, one_mem _⟩, ⟨-1, hm1⟩, ?_, ?_⟩
  · intro h
    have h' : (1 : kˣ) = -1 := congrArg Subtype.val h
    have h'' : (1 : k) = -1 := by simpa using congrArg (fun u : kˣ => (u : k)) h'
    exact Ring.neg_one_ne_one_of_char_ne_two hchar h''.symm
  · ext ⟨u, hu⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true,
      Subtype.mk.injEq]
    have hu' : (u : k) ^ 2 = 1 := by
      have h0 := congrArg (fun u : kˣ => (u : k)) (MonoidHom.mem_ker.mp hu)
      simpa using h0
    rcases sq_eq_one_iff.mp hu' with h | h
    · left; exact Units.ext h
    · right; exact Units.ext (by simpa using h)
