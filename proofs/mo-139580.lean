import OMAStatements.S_mo_139580

open OMA.S_mo_139580

private structure NatBlock where
  lo : ℕ
  hi : ℕ
  valid : lo ≤ hi
  deriving DecidableEq

private inductive Piece
  | zero
  | seg (s : NatBlock)
  deriving DecidableEq

private def join : Piece → Piece → Piece
  | .seg a, .seg b =>
      if h : a.hi < b.lo then .seg ⟨a.lo, b.hi, a.valid.trans (h.le.trans b.valid)⟩
      else .zero
  | _, _ => .zero

instance : Semigroup Piece where
  mul := join
  mul_assoc a b c := by
    change join (join a b) c = join a (join b c)
    cases a <;> cases b <;> cases c <;> simp only [join] <;>
      split_ifs <;> simp_all

def pt (n : ℕ) := Piece.seg ⟨n, n, le_rfl⟩

instance : Infinite Piece := Infinite.of_injective pt (by
  intro n m h
  simpa [pt] using h)

private def color : Piece → Fin 2
  | .zero => 0
  | .seg _ => 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139580.main) := by
  intro claim
  have nc : ∃ x y : Piece, x * y ≠ y * x := ⟨pt 0, pt 1, by decide⟩
  obtain ⟨A, c, hA, h⟩ := claim _ nc 2 color
  obtain ⟨x, hx, hx0⟩ := hA.exists_notMem_finset {.zero}
  obtain ⟨y, hy, hy0⟩ := hA.exists_notMem_finset {.zero, x}
  cases x with
  | zero => simp at hx0
  | seg a =>
    cases y with
    | zero => simp at hy0
    | seg b =>
      have hxy : a ≠ b := by simpa [ne_comm] using hy0
      have hc : 1 = c := h (.seg a) [] (by simp) (by simpa using hx)
      have hab := h (.seg a) [.seg b] (by simpa using hxy) (by simpa using ⟨hx, hy⟩)
      have hba := h (.seg b) [.seg a] (by simpa [ne_comm] using hxy) (by simpa using ⟨hy, hx⟩)
      change color (join (.seg a) (.seg b)) = c at hab
      change color (join (.seg b) (.seg a)) = c at hba
      by_cases hlt : a.hi < b.lo
      · have hn : ¬ b.hi < a.lo := by have := a.valid; have := b.valid; omega
        simp [join, hn, color, ← hc] at hba
      · simp [join, hlt, color, ← hc] at hab

