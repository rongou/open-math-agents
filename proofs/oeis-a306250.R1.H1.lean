import OMAReductions.R_oeis_a306250_R1

/-!
The kernel builds the set of all sums x(3x+1) + y(3y-1) + z(3z+2) + w(3w-2) ≤ 50000 with one of x, y, z
fixed at 0 as a bitmask (one shifted copy per value of each variable) and checks that every bit up to 50000
is set; `U_spec` reads a representation back off a set bit.
-/

def U (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: L => (M <<< v) ||| U M L

theorem U_spec (M i : ℕ) : ∀ L, (U M L).testBit i → ∃ v ∈ L, v ≤ i ∧ M.testBit (i - v)
  | [], h => by simp [U] at h
  | v :: L, h => by
    rw [U, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨v, by simp, h⟩
    · obtain ⟨u, hu, h⟩ := U_spec M i L h
      exact ⟨u, by simp [hu], h⟩

def V (b c : ℕ) (s : Bool) := (List.range b).map fun x => x * (if s then 3 * x + c else 3 * x - c)

def mask (a b c : ℕ) := U (U (U (U 1 (V a 1 true)) (V b 1 false)) (V c 2 true)) (V 131 2 false)

def M := mask 131 131 1 ||| mask 1 131 131 ||| mask 131 1 131

theorem mask_spec (a b c n : ℕ) (h : (mask a b c).testBit n) : ∃ x < a, ∃ y < b, ∃ z < c, ∃ w,
    x * (3 * x + 1) + y * (3 * y - 1) + z * (3 * z + 2) + w * (3 * w - 2) = n := by
  obtain ⟨_, h4, l4, h⟩ := U_spec _ _ _ h
  obtain ⟨_, h3, l3, h⟩ := U_spec _ _ _ h
  obtain ⟨_, h2, l2, h⟩ := U_spec _ _ _ h
  obtain ⟨_, h1, l1, h⟩ := U_spec _ _ _ h
  simp only [V, List.mem_map, List.mem_range, ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨y, hy, rfl⟩ := h2
  obtain ⟨z, hz, rfl⟩ := h3
  obtain ⟨w, -, rfl⟩ := h4
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  exact ⟨x, hx, y, hy, z, hz, w, by omega⟩

theorem OMA.solution : OMA.R_oeis_a306250_R1.H1 := by
  intro n hn
  have h := congrArg (·.testBit n) (by decide +kernel : M % 2 ^ 50001 = 2 ^ 50001 - 1)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, show n < 50001 by omega, decide_true,
    Bool.true_and, M, Nat.testBit_or, Bool.or_eq_true] at h
  obtain ⟨x, y, z, w, h0, he⟩ : ∃ x y z w, x * y * z = 0 ∧
      x * (3 * x + 1) + y * (3 * y - 1) + z * (3 * z + 2) + w * (3 * w - 2) = n := by
    rcases h with (h | h) | h <;> obtain ⟨x, hx, y, hy, z, hz, w, he⟩ := mask_spec _ _ _ _ h
    · obtain rfl : z = 0 := by omega
      exact ⟨x, y, 0, w, by simp, he⟩
    · obtain rfl : x = 0 := by omega
      exact ⟨0, y, z, w, by simp, he⟩
    · obtain rfl : y = 0 := by omega
      exact ⟨x, 0, z, w, by simp, he⟩
  have c (v k : ℕ) (hk : k ≤ 2) : ((v * (3 * v - k) : ℕ) : ℤ) = v * (3 * v - k) ∧ v * v ≤ v * (3 * v - k) := by
    rcases v with _ | v
    · simp
    · exact ⟨by rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring, Nat.mul_le_mul_left _ (by omega)⟩
  have s (v k : ℕ) (hk : k ≤ 2) (h : v * (3 * v - k) ≤ n) : v < n.sqrt + 1 :=
    Nat.lt_succ_of_le (Nat.le_sqrt.2 ((c v k hk).2.trans h))
  refine Finset.card_pos.2 ⟨(x, y, z, w), Finset.mem_filter.2 ⟨?_, h0, ?_⟩⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨s x 0 (by omega) (by have := Nat.mul_le_mul_left x (show 3 * x - 0 ≤ 3 * x + 1 by omega); omega),
      s y 1 (by omega) (by omega), s z 0 (by omega) (by have := Nat.mul_le_mul_left z (show 3 * z - 0 ≤ 3 * z + 2 by omega); omega),
      s w 2 (by omega) (by omega)⟩
  · have c1 := (c y 1 (by omega)).1
    have c2 := (c w 2 (by omega)).1
    simp only [Nat.cast_one, Nat.cast_ofNat] at c1 c2
    rw [← c1, ← c2]
    exact_mod_cast he
