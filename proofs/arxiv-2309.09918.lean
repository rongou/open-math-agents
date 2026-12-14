import OMAStatements.S_arxiv_2309_09918
import Mathlib

namespace OMA.P2309
open OMA.S_arxiv_2309_09918

lemma c2 (a b : ℤ) (hb : b ≠ 0) : cf [a, b] = ((a * b + 1 : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
  have : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [cf]
  rw [add_div' _ _ _ this]
  push_cast
  ring

lemma c3 (a b c : ℤ) (hc : c ≠ 0) (h : b * c + 1 ≠ 0) :
    cf [a, b, c] = ((a * (b * c + 1) + c : ℤ) : ℚ) / ((b * c + 1 : ℤ) : ℚ) := by
  have e : cf [a, b, c] = a + 1 / cf [b, c] := rfl
  have h' : ((b * c + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  rw [e, c2 b c hc, one_div_div, add_div' _ _ _ h']
  push_cast
  ring

lemma c4 (a b c d : ℤ) (hd : d ≠ 0) (h1 : c * d + 1 ≠ 0) (h2 : b * (c * d + 1) + d ≠ 0) :
    cf [a, b, c, d] = ((a * (b * (c * d + 1) + d) + (c * d + 1) : ℤ) : ℚ) /
      ((b * (c * d + 1) + d : ℤ) : ℚ) := by
  have e : cf [a, b, c, d] = a + 1 / cf [b, c, d] := rfl
  have h' : ((b * (c * d + 1) + d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h2
  rw [e, c3 b c d hd h1, one_div_div, add_div' _ _ _ h']
  push_cast
  ring

lemma c5 (a b c d e : ℤ) (he : e ≠ 0) (h1 : d * e + 1 ≠ 0) (h2 : c * (d * e + 1) + e ≠ 0)
    (h3 : b * (c * (d * e + 1) + e) + (d * e + 1) ≠ 0) :
    cf [a, b, c, d, e] = ((a * (b * (c * (d * e + 1) + e) + (d * e + 1)) +
      (c * (d * e + 1) + e) : ℤ) : ℚ) / ((b * (c * (d * e + 1) + e) + (d * e + 1) : ℤ) : ℚ) := by
  have e' : cf [a, b, c, d, e] = a + 1 / cf [b, c, d, e] := rfl
  have h' : ((b * (c * (d * e + 1) + e) + (d * e + 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h3
  rw [e', c4 b c d e he h1 h2, one_div_div, add_div' _ _ _ h']
  push_cast
  ring

lemma eqfrac (N1 D1 N2 D2 : ℤ) (h1 : D1 ≠ 0) (h2 : D2 ≠ 0) (h : N1 * D2 = N2 * D1) :
    (N1 : ℚ) / D1 = (N2 : ℚ) / D2 := by
  rw [div_eq_div_iff (by exact_mod_cast h1) (by exact_mod_cast h2)]
  exact_mod_cast h

end OMA.P2309

open OMA.S_arxiv_2309_09918 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u H
  have hw1 : 1 ≤ w := by
    rcases H with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> omega
  have hpos : ∀ l : List ℤ, (∀ x ∈ l, 0 < x) → ∀ x ∈ l, 0 < x := fun _ h => h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * w) 1 (2 * u) (by omega) (by omega), OMA.P2309.c2 (2 * w + 1) (-2 * u - 1) (by omega)]
      exact OMA.P2309.eqfrac _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · intro hv hu
    subst hu
    have hw : w = 1 := by
      rcases H with ⟨h, -, -⟩ | ⟨-, h, -⟩
      · exact h
      · norm_num at h
    subst hw
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * 1) v (2 * -1) (by omega) (by omega), OMA.P2309.c3 2 (v - 1) 2 (by omega) (by omega)]
      exact OMA.P2309.eqfrac _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * w) v (2 * u) (by omega) (by nlinarith), OMA.P2309.c4 (2 * w) (v - 1) 1 (-2 * u - 1) (by omega) (by omega) (by nlinarith)]
      exact OMA.P2309.eqfrac _ _ _ _ (by nlinarith) (by nlinarith) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    have hw : 2 ≤ w := by
      rcases H with ⟨-, -, h⟩ | ⟨h, -, -⟩
      · norm_num at h
      · exact h
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * w) (-1) (2 * u) (by omega) (by omega), OMA.P2309.c3 (2 * w - 2) 1 (2 * u - 2) (by omega) (by omega)]
      exact OMA.P2309.eqfrac _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * w) (-2) (2 * u) (by omega) (by omega), OMA.P2309.c3 (2 * w - 1) 2 (2 * u - 1) (by omega) (by omega)]
      exact OMA.P2309.eqfrac _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * w) v (2 * u) (by omega) (by nlinarith), OMA.P2309.c5 (2 * w - 1) 1 (-v - 2) 1 (2 * u - 1) (by omega) (by omega) (by nlinarith) (by nlinarith)]
      exact OMA.P2309.eqfrac _ _ _ _ (by nlinarith) (by nlinarith) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * w) (-1) (2 * u) (by omega) (by omega), OMA.P2309.c2 (2 * w - 1) (-2 * u + 1) (by omega)]
      exact OMA.P2309.eqfrac _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · intro hv hu
    subst hu
    have hw : w = 1 := by
      rcases H with ⟨h, -, -⟩ | ⟨-, h, -⟩
      · exact h
      · norm_num at h
    subst hw
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * 1) v (2 * -1) (by omega) (by omega), OMA.P2309.c4 1 1 (-v - 1) 2 (by omega) (by omega) (by omega)]
      exact OMA.P2309.eqfrac _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    · rw [OMA.P2309.c3 (2 * w) v (2 * u) (by omega) (by nlinarith), OMA.P2309.c4 (2 * w - 1) 1 (-v - 1) (-2 * u) (by omega) (by nlinarith) (by nlinarith)]
      exact OMA.P2309.eqfrac _ _ _ _ (by nlinarith) (by nlinarith) (by ring)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
