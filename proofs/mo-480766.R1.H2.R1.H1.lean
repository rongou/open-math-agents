import OMAReductions.R_mo_480766_R1_H2_R1

/- Bogdan Grechuk’s MO 480766. This factors the polynomial family of the
first proof, PR #106497. Write v = t(t+1), g = 2(t+1)v+3t+2. The factored
coordinates also give u ≡ 3, a ≡ 1 and b ≡ 5 modulo every divisor of t.

In fact a and b are coprime. To see this, write s=2v+2, j=2t+1,
so 2(s−1)=j²+1, u=s²−1 and a+ib=(s−1+ij)(u+is).
Each Gaussian factor has coprime coordinates. A rational prime dividing
both coordinates of the product must divide both norms, since each
factor with nonzero norm modulo that prime is invertible there.
The norms are u−1 and u²+u+1, whose common primes divide 3.
But u=s²−1 is never 1 modulo 3. -/

theorem OMA.solution : OMA.R_mo_480766_R1_H2_R1.H1 := by
  intro L q hq
  let t := q * (L+1)
  let v := t * (t+1)
  let g := 2*(t+1)*v + 3*t + 2
  have ht : L+1 ≤ t := Nat.le_mul_of_pos_left _ hq
  refine ⟨3+4*(v*(v+2)), ?_, 1+t*(4*(v+1)*g), (2*v+1)*(2*g+1), 1, ?_, ?_⟩
  · have hv : t ≤ v := Nat.le_mul_of_pos_right t (Nat.succ_pos t)
    have hd : v ≤ v*(v+2) := Nat.le_mul_of_pos_right v (by omega)
    omega
  · dsimp [v,g]
    ring
  · simp [t, Nat.ModEq, Nat.add_mod, Nat.mul_assoc]
