import OMAStatements.S_mo_212865

-- Subtract three unit fractions from 5/n, keeping each remainder positive.
-- The last denominator is the reciprocal of the remaining fraction.
def denominators (n : ℕ) :=
  let a := n / 5 + 1
  let u := 5 * a - n
  let v := n * a
  let b := v / u + 1 + if n = 61 then 9 else if n = 31 ∨ n = 91 then 1 else 0
  let w := u * b - v
  let z := v * b
  let c := z / w + 1
  (a, b, c, z * c / (w * c - z))

theorem OMA.solution : type_of% @OMA.S_mo_212865.main := by
  intro n l _
  rcases h : denominators n with ⟨a, b, c, d⟩
  exact ⟨a, b, c, d, by simpa [h] using (by decide +kernel : ∀ n : Fin 101, 2 ≤ ↑n →
      let (a, b, c, d) := denominators ↑n
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        (5 : ℚ) / n.val = 1 / a + 1 / b + 1 / c + 1 / d) ⟨n, by omega⟩ l⟩
