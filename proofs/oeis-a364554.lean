import OMAStatements.S_oeis_a364554
import Mathlib.Tactic

open OMA.S_oeis_a364554

lemma H {k m : ℕ} (h : k*(k+1) = 2*m) : k*(k+1)/2 = m := by omega

lemma L {n p k x y : ℕ} (hp : p.Prime) (hk : k*(k+1)/2 = n*p) (e : k*(k+1) = 2*(x*y))
    (hy : y = 2*x+1 ∨ y+1 = 2*x) : p ∈ divisorPrimes n := by
  have h := hk.symm.trans (H e)
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hp.dvd_mul.1 (h ▸ dvd_mul_left p n)
  · exact ⟨hp, c, y, Nat.eq_of_mul_eq_mul_right hp.pos (by rw [h]; ring), by rw [mul_comm c p]; omega⟩
  · exact ⟨hp, c, x, Nat.eq_of_mul_eq_mul_right hp.pos (by rw [h]; ring), by rw [mul_comm c p]; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a364554.main := by
  intro n hn
  have eq : triangularPrimes n = divisorPrimes n := by
    ext p
    constructor
    · rintro ⟨hp, k, hk⟩
      obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' k
      exacts [L (x := x) (y := 2*x+1) hp hk (by ring) (by omega),
        L (x := x+1) (y := 2*x+1) hp hk (by ring) (by omega)]
    · rintro ⟨hp, d, r, rfl, h | h | h | h⟩
      exacts [⟨hp, 2*r, H (by rw [← h]; ring)⟩, ⟨hp, d*p, H (by rw [h]; ring)⟩,
        ⟨hp, r, H (by rw [← h]; ring)⟩, ⟨hp, 2*(d*p), H (by rw [h]; ring)⟩]
  refine ⟨eq, eq ▸ (Set.finite_Iic (2*n+1)).subset ?_, congrArg Set.ncard eq⟩
  rintro p ⟨_, d, r, rfl, h⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hn
  have := Nat.le_mul_of_pos_left p hd
  have := Nat.le_mul_of_pos_left r hd
  show p ≤ _
  omega
