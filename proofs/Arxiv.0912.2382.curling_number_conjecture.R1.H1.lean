import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R1
import Mathlib

open Arxiv.«0912.2382»

private theorem curling_append_fresh (L : List ℤ) (c : ℤ) (hc : c ∉ L) :
    k (L ++ [c]) = 1 := by
  have hp := one_le_k (L := L ++ [c]) (by simp)
  by_contra h
  obtain ⟨X, Y, hY, hrep⟩ := k_attained (L := L ++ [c]) (by simp)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k (L ++ [c]) = (r + 1) + 1 := ⟨k (L ++ [c]) - 2, by omega⟩
  have hs (n : ℕ) :
      (List.replicate (n + 1) Y).flatten = (List.replicate n Y).flatten ++ Y := by
    rw [List.replicate_succ', List.flatten_append]
    simp
  rw [hr, hs, hs] at hrep
  obtain ⟨Z, y, rfl⟩ := (List.eq_nil_or_concat' Y).resolve_left hY
  let W := X ++ (List.replicate r (Z ++ [y])).flatten
  have he : L ++ [c] = (W ++ (Z ++ [y]) ++ Z) ++ [y] := by
    simpa only [W, List.append_assoc] using hrep
  obtain ⟨hL, hcy⟩ := List.append_inj' he rfl
  obtain rfl : c = y := by simpa using hcy
  apply hc
  rw [hL]
  simp

theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1.H1 := by
  rintro L _ ⟨m, hm⟩
  exact ⟨m + 1, curling_append_fresh (S L m) (k (S L m)) hm⟩