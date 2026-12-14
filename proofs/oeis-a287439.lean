import OMAStatements.S_oeis_a287439

open OMA.S_oeis_a287439

inductive Tile where
  | a | b | c

def bits : Tile → List Bool
  | .a => [false, false]
  | .b => [true, false, false, false]
  | .c => [false, true, false]

def morph : Tile → List Tile
  | .a => [.b]
  | .b => [.a, .c, .a]
  | .c => [.a, .a]

def expand (s : List Tile) := s.flatMap morph
def decode (s : List Tile) := s.flatMap bits

theorem commute (s : List Tile) : rewrite (decode s) = decode (expand s) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    have h (v : List Bool) : rewrite (bits t ++ v) = decode (morph t) ++ rewrite v := by
      cases t <;> rfl
    simpa only [expand, decode, List.flatMap_cons, List.flatMap_append] using
      (h (decode s)).trans (congrArg (decode (morph t) ++ ·) ih)

def orbit : ℕ → List Tile
  | 0 => [.a]
  | n+1 => expand (orbit n)

theorem encode_word (n : ℕ) : word n = decode (orbit n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg rewrite ih).trans (commute _)

def size (s : List Tile) : ℤ := (decode s).length

theorem recurrence (s : List Tile) :
    size (expand (expand (expand s))) = 2 * size (expand s) + 2 * size s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    cases t <;> simp [expand, size, decode, morph, bits] at ih ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a287439.main := by
  intro n
  rw [encode_word]
  show size (orbit n) = reference n
  induction n using reference.induct with
  | case1 | case2 | case3 => decide
  | case4 n ih₁ ih₀ =>
    rw [reference, ← ih₁, ← ih₀]
    exact recurrence (orbit n)
