import OMAStatements.S_mo_389030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  constructor
  · intro X Y _ _ n m φ ψ hx hy f hf
    constructor
    · rintro ⟨F, _, h⟩
      refine ⟨F, ?_, fun x => (h x x (hx x)).2, ?_⟩
      · intro x t ht
        rw [← (h x t ht).2]
        exact (ψ _).map_source (h x t ht).1
      · intro x y t ha hb
        rw [← (h x t ha).2, ← (h y t hb).2, (ψ _).left_inv (h x t ha).1, (ψ _).left_inv (h y t hb).1]
    · rintro ⟨c, hr, hc, ho⟩
      have he (x t) (ht : t ∈ (φ x).source) : (ψ (c x)).symm (f x (φ x t)) = c t := by
        rw [ho x t t ht (hx t), ← hc t, (ψ _).left_inv (hy _)]
      refine ⟨c, continuous_iff_continuousAt.mpr ?_, ?_⟩
      · intro x
        have H := (ψ (c x)).continuousOn_symm.comp ((hf x).comp (φ x).continuousOn (φ x).mapsTo) (fun {t} ht => hr x t ht)
        exact (H.congr (fun t ht => (he x t ht).symm)).continuousAt ((φ x).open_source.mem_nhds (hx x))
      · intro x t ht
        rw [← he x t ht]
        exact ⟨(ψ _).map_target (hr x t ht), (ψ _).right_inv (hr x t ht)⟩
  · refine ⟨fun x _ => x, fun _ => contDiff_const, ?_⟩
    rintro ⟨F, h⟩
    exact (zero_ne_one : (0 : Fin 1 → ℝ) ≠ 1) ((h 0 0).symm.trans (h 1 0))
