import OMAStatements.S_mo_309500
import Mathlib

open OMA.S_mo_309500

theorem OMA.aux309500 : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5, ∀ c ∈ Finset.range 5,
    ∀ d ∈ Finset.range 5, ∀ e ∈ Finset.range 5, ∀ f ∈ Finset.range 5,
    Adm a b c → Adm a e f → Adm d b f → Adm d e c →
    (Adm a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) ∧
      Adm a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c)) ∧
    triSq a b c * triSq a e f * triSq d b f * triSq d e c =
      triSq a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) *
        triSq a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) *
        triSq d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) *
        triSq d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c) ∧
    racahSum a b c d e f =
      racahSum a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
        ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_309500.main := by
  intro a b c d e f ha hb hc hd he hf h1 h2 h3 h4
  obtain ⟨⟨k1, k2, k3, k4⟩, hq, hr⟩ := OMA.aux309500
    a (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 (by omega))
    c (Finset.mem_range.2 (by omega)) d (Finset.mem_range.2 (by omega))
    e (Finset.mem_range.2 (by omega)) f (Finset.mem_range.2 (by omega)) h1 h2 h3 h4
  unfold sixj
  rw [if_pos ⟨h1, h2, h3, h4⟩, if_pos ⟨k1, k2, k3, k4⟩, hq, hr]
