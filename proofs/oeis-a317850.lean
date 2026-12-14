import OMAStatements.S_oeis_a317850

/- Patrick A. Thomas's conjecture in A317850. The first disproof, PR #24600,
lifts a root for exponent 4. Here every positive multiple of 20 has a pair:
the last digits 2 and 7 swap, and each simultaneous iteration fixes one
more digit. -/

open OMA.S_oeis_a317850

private theorem liftPower {x y : ℤ} {n k : ℕ} (hn : 10 ∣ n)
    (h : (10 : ℤ)^(k+1) ∣ x-y) : (10 : ℤ)^(k+2) ∣ x^n-y^n := by
  have h₁ := (dvd_pow_self (10 : ℤ) (Nat.succ_ne_zero k)).trans h
  have hn' : (10 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn
  rw [pow_succ, ← geom_sum₂_mul, mul_comm (10^(k+1) : ℤ)]
  exact mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub h₁).2
    (dvd_mul_of_dvd_left hn' _)) h

private theorem liftCycle (n : ℕ) (hn : 10 ∣ n) (seed : Bool → ℤ)
    (start : ∀ b, (10 : ℤ) ∣ seed (!b)^n + 1 - seed b) :
    ∃ x y, IsTenAdic x ∧ IsTenAdic y ∧
      ∀ k, x k ^ n + 1 = y k ∧ y k ^ n + 1 = x k := by
  let a : ℕ → Bool → ℤ := Nat.rec seed (fun _ prev b => prev (!b)^n + 1)
  have step (k) (b : Bool) : (10 : ℤ)^(k+1) ∣ a (k+1) b - a k b := by
    induction k generalizing b with
    | zero => simpa [a] using start b
    | succ k ih =>
      simpa only [a, Nat.rec_add_one, add_sub_add_right_eq_sub] using liftPower hn (ih (!b))
  let z (b : Bool) (k : ℕ) : ZMod (10^k) := Int.cast (a k b)
  have stable (b : Bool) (k : ℕ) : (Int.cast (a (k+1) b) : ZMod (10^k)) = z b k := by
    symm
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2
    exact_mod_cast (pow_dvd_pow (10 : ℤ) (Nat.le_succ k)).trans (step k b)
  have compat (b : Bool) : IsTenAdic (z b) := by
    intro k
    simpa only [z, map_intCast] using stable b k
  refine ⟨z false, z true, compat false, compat true, fun k => ⟨?_, ?_⟩⟩
  · simpa [a, z] using stable true k
  · simpa [a, z] using stable false k

private theorem multipleTwenty (t : ℕ) :
    ∃ x y, IsTenAdic x ∧ IsTenAdic y ∧
      ∀ k, x k ^ (20*(t+1)) + 1 = y k ∧ y k ^ (20*(t+1)) + 1 = x k := by
  let seed (b : Bool) : ℤ := if b then 7 else 2
  apply liftCycle _ (dvd_mul_of_dvd_left (by decide : 10 ∣ 20) _) seed
  intro b
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast
  have digits : (2 : ZMod 10)^(20*(t+1)) = 6 ∧ (7 : ZMod 10)^(20*(t+1)) = 1 := by
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.mul_succ, pow_add, pow_add, ih.1, ih.2]; decide
  cases b <;> norm_num [seed, digits.1, digits.2]

/-- In the other even residue class modulo four, the obstruction is already
visible in the units digit: squaring and adding one has no cycle of length
one or two modulo ten. -/
private theorem noPair (t : ℕ) (x y : ZMod 10) :
    ¬ (x^(4*t+2)+1 = y ∧ y^(4*t+2)+1 = x) := by
  have powers (z : ZMod 10) : z^(4*t+2) = z^2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 4*(t+1)+2 = (4*t+2)+4 by omega, pow_add, ih, ← pow_add]
      exact (by decide : ∀ a : ZMod 10, a^(2+4) = a^2) z
  rw [powers, powers]
  exact (by decide : ∀ a b : ZMod 10, ¬ (a^2+1=b ∧ b^2+1=a)) x y

/-- Complete criterion for positive exponents divisible by ten. -/
private theorem decade (m : ℕ) (hm : 0 < m) :
    (∃ x y, IsTenAdic x ∧ IsTenAdic y ∧
      ∀ k, x k ^ (10*m) + 1 = y k ∧ y k ^ (10*m) + 1 = x k) ↔ Even m := by
  constructor
  · rintro ⟨x,y,_,_,eqs⟩
    rcases Nat.even_or_odd m with h | ⟨t, rfl⟩
    · exact h
    · have e := eqs 1
      rw [show 10*(2*t+1) = 4*(5*t+2)+2 by omega] at e
      exact (noPair (5*t+2) (x 1) (y 1) e).elim
  · rintro ⟨u, rfl⟩
    cases u with
    | zero => omega
    | succ t => simpa only [show 10*((t+1)+(t+1)) = 20*(t+1) by omega] using multipleTwenty t

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a317850.main) := by
  intro h
  have := (h 20 (by decide)).mp ((decade 2 (by decide)).2 ⟨1,rfl⟩)
  omega
