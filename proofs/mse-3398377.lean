import OMAStatements.S_mse_3398377
import Mathlib

open OMA.S_mse_3398377

private def pieces (k a h m : ℕ) : List Rect :=
  [⟨0,0,k,h⟩, ⟨0,h,a,m⟩, ⟨a,h,a+1,m⟩]

private theorem upper (k a h m d : ℕ) (ha : 0 < a) (hh : 0 < h) (hm0 : 0 < m) (hm : h + m = k)
    (hka : k = 2*a+1) (h1 : k*h ≤ a*m + d) (h2 : (a+1)*m ≤ k*h + d) (h3 : m ≤ d) :
    (mondrianDefect k : ℝ) ≤ d := by
  refine Nat.cast_le.2 (Nat.sInf_le ⟨pieces k a h m, ?_, ?_⟩)
  · simp [IsMondrian, pieces, Rect.cells, Rect.Congruent, Finset.disjoint_left, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    and_intros <;> intros <;> first | omega | contradiction
  · simp only [pieces, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) s (rfl | rfl | rfl) <;> simp [Rect.area] <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mse_3398377.main := by
  intro k hk hk3
  obtain ⟨n, rfl | rfl | rfl⟩ : ∃ n : ℕ, k = 6*n+1 ∨ k = 6*n+3 ∨ k = 6*n+5 := by
    obtain ⟨a, ha⟩ := hk; exact ⟨k/6, by omega⟩
  · refine (upper _ (3*n) (2*n) (4*n+1) (5*n+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by nlinarith) (by nlinarith) (by omega)).trans ?_
    push_cast; linarith
  · refine (upper _ (3*n+1) (2*n+1) (4*n+2) (4*n+2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by nlinarith) (by nlinarith) (by omega)).trans ?_
    push_cast; linarith
  · refine (upper _ (3*n+2) (2*n+2) (4*n+3) (5*n+4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by nlinarith) (by nlinarith) (by omega)).trans ?_
    push_cast; linarith

