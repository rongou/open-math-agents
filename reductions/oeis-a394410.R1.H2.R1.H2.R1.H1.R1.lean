import OMAReductions.R_oeis_a394410_R1_H2_R1_H2_R1

-- Reduction oeis-a394410.R1.H2.R1.H2.R1.H1.R1 of step oeis-a394410.R1.H2.R1.H2.R1.H1
-- Credit: @mrcoven94

namespace OMA.R_oeis_a394410_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a394410

-- Reducing the inputs modulo an even m preserves the half-sum of squares modulo m.
private theorem square_mod_double (m x : ℕ) (hm : Even m) :
    x ^ 2 % (2*m) = (x % m) ^ 2 % (2*m) := by
  obtain ⟨d, hd⟩ := hm
  have expand : x ^ 2 = (x%m)^2 + 2*m*((x%m)*(x/m) + d*(x/m)^2) := by
    conv_lhs => rw [← Nat.mod_add_div x m]
    rw [hd]
    ring
  rw [expand, Nat.add_mul_mod_self_left]

private theorem next_residue (m x y : ℕ) (hm : Even m) :
    ((x^2+y^2)/2)%m = (((x%m)^2+(y%m)^2)/2)%m := by
  have shift (t : ℕ) : (t/2)%m = t%(2*m)/2 := by
    rw [Nat.mul_comm 2 m, Nat.mod_mul_left_div_self]
  rw [shift, shift, Nat.add_mod, square_mod_double m x hm, square_mod_double m y hm,
    ← Nat.add_mod]

private theorem residues (m n : ℕ) (hm : Even m) :
    (a (n+1)%m, a (n+2)%m) =
      (fun xy : ℕ × ℕ => (xy.2, ((xy.2^2+xy.1^2)/2)%m))^[n] (1%m,3%m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact Prod.ext rfl (next_residue m _ _ hm)

private theorem periodic_hit (m period start residue : ℕ) (hm : Even m)
    (hit : ((fun xy : ℕ × ℕ => (xy.2, ((xy.2^2+xy.1^2)/2)%m))^[start] (1%m,3%m)).1 = residue)
    (cycle : (fun xy : ℕ × ℕ => (xy.2, ((xy.2^2+xy.1^2)/2)%m))^[start+period] (1%m,3%m) =
      (fun xy : ℕ × ℕ => (xy.2, ((xy.2^2+xy.1^2)/2)%m))^[start] (1%m,3%m)) (k : ℕ) :
    a (k*period+start+1)%m = residue := by
  let f := fun xy : ℕ × ℕ => (xy.2, ((xy.2^2+xy.1^2)/2)%m)
  let z : ℕ × ℕ := (1%m,3%m)
  have same : f^[k*period+start] z = f^[start] z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k+1)*period+start = period+(k*period+start) by ring,
        Function.iterate_add_apply, ih, ← Function.iterate_add_apply, Nat.add_comm]
      exact cycle
  have pair := congrArg Prod.fst (residues m (k*period+start) hm)
  exact pair.trans ((congrArg Prod.fst same).trans hit)

private theorem term_large (k : ℕ) : 13 < a (k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 13 < (a (k+4)^2 + a (k+3)^2)/2
    have h : 28 ≤ a (k+4)^2 := by nlinarith [sq_nonneg (a (k+4)-14 : ℤ)]
    omega

theorem surviving_indices (n : ℕ) (hn : 11 ≤ n) (hp : (a n).Prime) :
    n%4 ≠ 3 ∧ n%10 ≠ 4 := by
  have hl : 13 < a n := by
    simpa only [show n-4+4=n by omega] using term_large (n-4)
  constructor
  · intro h
    have hit := periodic_hit 10 4 6 5 (by decide) (by decide) (by decide) ((n-7)/4)
    rw [show (n-7)/4*4+6+1=n by omega] at hit
    have div : 5 ∣ a n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp div with h | h <;> omega
  · intro h
    have hit := periodic_hit 26 10 13 13 (by decide) (by decide) (by decide) ((n-14)/10)
    rw [show (n-14)/10*10+13+1=n by omega] at hit
    have div : 13 ∣ a n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp div with h | h <;> omega

-- For each surviving index, test the base 8*k modulo q = 8*p*k + 1.
-- The period-three recurrence modulo eight leaves two index classes.
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n%3 = 0 → n%4 ≠ 3 → n%10 ≠ 4 →
  let p := a n
  p.Prime → ∀ k : ℕ, 0 < k → let q := 8*p*k+1
    q.Prime → (8*k : ZMod q)^p = 1 → (p^p+1)/(p+1) < q^2

def H2 : Prop := ∀ n : ℕ, 11 ≤ n → n%3 = 2 → n%4 ≠ 3 → n%10 ≠ 4 →
  let p := a n
  p.Prime → ∀ k : ℕ, 0 < k → let q := 8*p*k+1
    q.Prime → (8*k : ZMod q)^p = 1 → (p^p+1)/(p+1) < q^2

theorem main : H1 → H2 → OMA.R_oeis_a394410_R1_H2_R1_H2_R1.H1 := by
  intro h₀ h₂
  unfold OMA.R_oeis_a394410_R1_H2_R1_H2_R1.H1
  dsimp only
  intro n hn hp h8 j hj he
  obtain ⟨k, rfl⟩ := he
  intro hq bound _ _ div
  let p := a n
  let q := 8*p*k+1
  have eq : 4*a n*(k+k)+1 = q := by dsimp [q,p]; ring
  rw [eq] at hq bound div
  have hk : 0 < k := by omega
  have hpow := (ZMod.natCast_eq_zero_iff (p^p+1) q).mpr div
  push_cast at hpow
  have sign : (p : ZMod q)^p = -1 := by linear_combination hpow
  have prod0 := (ZMod.natCast_eq_zero_iff (8*p*k+1) q).mpr (dvd_refl q)
  push_cast at prod0
  have prod : (p : ZMod q) * (8*k) = -1 := by linear_combination prod0
  have oddp : Odd p := hp.odd_of_ne_two (by omega)
  have power := congrArg (fun t : ZMod q => t^p) prod
  simp only [mul_pow, sign, oddp.neg_one_pow, neg_one_mul] at power
  have unit : (8*k : ZMod q)^p = 1 := by linear_combination -power
  obtain ⟨four,ten⟩ := surviving_indices n hn hp
  have mod8 := OMA.Oeis394410Residues.mod_eight n (by omega)
  have notOne : n%3 ≠ 1 := by intro h; rw [if_pos h] at mod8; omega
  rcases (show n%3=0 ∨ n%3=2 by omega) with h | h
  · exact (Nat.not_lt_of_ge bound) (h₀ n hn h four ten hp k hk hq unit)
  · exact (Nat.not_lt_of_ge bound) (h₂ n hn h four ten hp k hk hq unit)

end OMA.R_oeis_a394410_R1_H2_R1_H2_R1_H1_R1
