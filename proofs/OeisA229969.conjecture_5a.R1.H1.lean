import OMAReductions.R_OeisA229969_conjecture_5a_R1

/- A greedy cover gives 37 pairs (x,y). Check primality by excluding every
possible small divisor with one gcd against the factorial of the square root. -/
private def check (v : ℕ) : Bool :=
  decide (1 < v) && v.gcd v.sqrt.factorial == 1

private theorem prime {v : ℕ} (h : check v) : v.Prime := by
  simp [check] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hle dvd => ?_⟩
  have hdiv := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) hle)
  rw [h.2] at hdiv
  have := Nat.eq_one_of_dvd_one hdiv
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5a_R1.H1 := by
  have cover : ∀ block : ℕ, block < 50 → ∀ j : Fin 20,
      let n := 6 + 20 * block + j.val
      ∃ p ∈ ([(2,2), (6,42), (2,42), (10,24), (6,12), (6,30), (2,30),
        (6,60), (6,4), (2,54), (2,12), (6,210), (6,72), (2,24), (10,42),
        (6,138), (6,1), (10,84), (2,36), (10,210), (6,2), (6,18), (10,36),
        (2,3), (6,99), (2,15), (6,78), (6,8), (6,28), (6,80), (6,117),
        (10,270), (2,75), (2,174), (6,10), (6,82), (10,3)] : List (ℕ × ℕ)),
        let x := p.1
        let y := p.2
        let z := n - x - y
        0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
          x ∈ ({2, 6, 10} : Finset ℕ) ∧
          check (x * y - 1) ∧ check (x * z - 1) ∧ check (y * z - 1) := by
    intro block hb
    interval_cases block <;> decide +kernel
  intro n hn hmax
  obtain ⟨p, _, hp⟩ := cover ((n - 6) / 20) (by omega) ⟨(n - 6) % 20, by omega⟩
  have eq : 6 + 20 * ((n - 6) / 20) + (n - 6) % 20 = n := by omega
  dsimp only at hp
  rw [eq] at hp
  obtain ⟨a, b, c, d, e, f, g, h⟩ := hp
  exact ⟨_, _, _, a, b, c, d, e, prime f, prime g, prime h⟩
