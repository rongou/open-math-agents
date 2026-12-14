import OMAReductions.R_oeis_a360278_R1


-- Step oeis-a360278.R1.H1: hypothesis H1 of reduction oeis-a360278.R1.
-- The body below is the merged root proof proofs/oeis-a360278.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a360278_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
/-! Rank-two Hankel determinants. The earlier proof and spectral factorization are due to @ceejcake. The recurrence characteristic polynomial, the shared two-column formula, and the revised Lucas and Fibonacci arguments were formalized by @follperson with OpenAI Codex. -/

namespace SecondOrderHankel
open Matrix Polynomial

/-- Coefficients expressing the kth term of a recurrence in its two initial values. -/
def basisRow {R : Type*} [CommRing R] (p q : R) : ℕ → Fin 2 → R
  | 0 => ![1,0]
  | 1 => ![0,1]
  | k+2 => p • basisRow p q (k+1) + q • basisRow p q k

/-- The characteristic polynomial of any shifted Hankel block is determined by
two rows, including when the recurrence has repeated roots or the ring has zero divisors. -/
theorem charpoly {R : Type*} [CommRing R] [Nontrivial R] (f : ℕ → R) (p q : R)
    (rec : ∀ k, f (k+2) = p*f (k+1)+q*f k) (shift n : ℕ) (hn : 2 ≤ n) :
    let U : Matrix (Fin n) (Fin 2) R := fun i => basisRow p q i.val
    let V : Matrix (Fin 2) (Fin n) R := fun i j => f (j.val+shift+i.val)
    (Matrix.of fun i j : Fin n => f (i.val+(j.val+shift))).charpoly =
      X^(n-2)*(X^2-C (V*U).trace*X+C (V*U).det) := by
  intro U V
  have combine (k m : ℕ) : f (k+m) =
      ∑ l : Fin 2, basisRow p q k l * f (m+l.val) := by
    induction k using Nat.twoStepInduction with
    | zero => simp [basisRow,Fin.sum_univ_two]
    | one => simp [basisRow,Fin.sum_univ_two,add_comm]
    | more k h₀ h₁ =>
      rw [show k+2+m = (k+m)+2 by omega, rec, show k+m+1 = k+1+m by omega, h₁, h₀]
      simp [basisRow,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
      ring
  have factor : (Matrix.of fun i j : Fin n => f (i.val+(j.val+shift))) = U*V := by
    ext i j
    exact combine i.val (j.val+shift)
  rw [factor, Matrix.charpoly_mul_comm_of_le U V (by simpa using hn), Matrix.charpoly_fin_two]
  simp
end SecondOrderHankel

open OMA.S_oeis_a360278

namespace A360278Proof

theorem D_cast {K : Type*} [CommRing K] (f : ℕ → ℤ) (n : ℕ) :
    ((D f n : ℤ) : K) = (Matrix.of fun j k : Fin n =>
      (f ((j : ℕ) + 1 + ((k : ℕ) + 1)) : K) + if j = k then 1 else 0).det := by
  rw [D, show ∀ x : ℤ, (x : K) = Int.castRingHom K x from fun _ => rfl, RingHom.map_det]
  congr 1
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add]
  split_ifs <;> simp

/-- The determinant after adding two arbitrary rank-one matrices to the identity. -/
theorem det_pair {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (a b c d : Fin n → R)
    (h : ∀ i j, M i j = a i*c j+b i*d j + if i=j then 1 else 0) :
    M.det = (1+∑ i, c i*a i)*(1+∑ i,d i*b i) - (∑ i,c i*b i)*(∑ i,d i*a i) := by
  let U : Matrix (Fin n) (Fin 2) R := Matrix.of fun i => ![a i,b i]
  let V : Matrix (Fin 2) (Fin n) R := Matrix.of fun i j => ![c j,d j] i
  have factor : M = 1 + U*V := by
    ext i j
    rw [h,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two]
    simp [U,V,add_comm]
  rw [factor,Matrix.det_one_add_mul_comm,Matrix.det_fin_two]
  simp only [Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply]
  simp [U,V]

private theorem root_sums (n : ℕ) (x y : ℂ) :
    ∑ i : Fin n, x^(i.val+1)*y^(i.val+1) = ∑ i ∈ Finset.range n, (x*y)^(i+1) := by
  simp_rw [←mul_pow]
  exact Fin.sum_univ_eq_sum_range (fun j => (x*y)^(j+1)) n

def G (x : ℂ) (n : ℕ) := 1 + ∑ j ∈ Finset.range n, (x*x)^(j+1)

theorem trace_det (n : ℕ) (x y : ℂ) (f : ℕ → ℤ) (hf : ∀ k, (f k : ℂ) = x^k+y^k) :
    (D f n : ℂ) = G x n*G y n - (∑ j ∈ Finset.range n,(x*y)^(j+1))^2 := by
  let a := fun i : Fin n => x^(i.val+1)
  let b := fun i : Fin n => y^(i.val+1)
  rw [D_cast,det_pair _ a b a b (by intro i j; simp [hf,a,b,pow_add])]
  simp only [a,b,root_sums,G,mul_comm y x,pow_two]

end A360278Proof

open OMA.S_oeis_a360278
namespace A360278Proof

/-- The two characteristic roots give the trace sequence, including a repeated root. -/
private theorem traces (A B : ℤ) (v : ℕ → ℤ) (v0 : v 0 = 2) (v1 : v 1 = A)
    (step : ∀ k, v (k+2) = A*v (k+1)+B*v k)
    (x y : ℂ) (hs : (A : ℂ) = x+y) (hp : x*y = -(B : ℂ)) (k : ℕ) :
    (v k : ℂ) = x^k+y^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [v0]; norm_num
  | one => simpa [v1] using hs
  | more k h₀ h₁ =>
    rw [step]
    push_cast
    rw [h₀, h₁, hs]
    linear_combination (x^k+y^k)*hp

private theorem roots (A B : ℤ) : ∃ x y : ℂ, (A : ℂ) = x+y ∧ x*y = -(B : ℂ) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((A : ℂ)^2+4*(B : ℂ)) two_pos
  exact ⟨(A+s)/2,(A-s)/2,by ring,by linear_combination (-1/4 : ℂ)*hs⟩

private lemma G_succ (x : ℂ) (n : ℕ) : G x (n+1) = G x n + (x*x)^(n+1) := by
  simp [G, Finset.sum_range_succ, add_assoc]

private theorem product_neg (x y : ℂ) (h : x*y = -1) (n : ℕ) :
    (x+y)*G x n = x^(2*n+1)+y := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [G_succ]
    linear_combination ih + x^(2*n+1)*h

private theorem parity_sums (n : ℕ) :
    (∑ j ∈ Finset.range n, (-1 : ℂ)^(j+1)) = -((n%2 : ℕ) : ℂ) ∧
    (-1 : ℂ)^(n+1) = 2*((n%2 : ℕ) : ℂ) - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [Finset.sum_range_succ]
  | more n ih _ =>
    rw [show (n+2)%2=n%2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih.1]
    exact ⟨by ring, by linear_combination ih.2⟩

theorem part1 (A : ℤ) (n : ℕ) :
    A^2*D (vP A) n = vP A (n+1)^2 - (A^2+4)*((n%2 : ℕ) : ℤ) := by
  obtain ⟨x,y,hs,hp⟩ := roots A 1
  norm_num at hp
  have hv := traces A 1 (vP A) rfl rfl (fun k => by simp [vP]) x y hs (by simpa using hp)
  have hd := trace_det n x y (vP A) hv
  rw [hp,(parity_sums n).1] at hd
  have hx := product_neg x y hp n
  have hy := product_neg y x (mul_comm y x ▸ hp) n
  rw [add_comm y x] at hy
  have prodEq : ((x+y)*G x n)*((x+y)*G y n) =
      (x^(2*n+1)+y)*(y^(2*n+1)+x) := by rw [hx,hy]
  have oddPow : x^(2*n+1)*y^(2*n+1) = -1 := by
    rw [← mul_pow,hp,Odd.neg_one_pow ⟨n,rfl⟩]
  have nextPow : x^(n+1)*y^(n+1) = 2*((n%2 : ℕ) : ℂ)-1 := by
    rw [← mul_pow,hp,(parity_sums n).2]
  have idem : ((n%2 : ℕ) : ℂ)^2 = ((n%2 : ℕ) : ℂ) := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> norm_num [h]
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_ofNat, Int.cast_natCast]
  rw [hd,hv,hs]
  linear_combination prodEq + oddPow + hp - 2*nextPow - (x+y)^2*idem

private theorem geometric_u (A : ℤ) (x y : ℂ) (hs : (A : ℂ) = x+y) (hp : x*y = 1) (n : ℕ) :
    (uM A (n+1) : ℂ)*x^n = G x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [G,uM]
  | one =>
    simp [G,uM,hs]
    linear_combination hp
  | more n h₀ h₁ =>
    rw [uM]
    push_cast
    rw [hs,G_succ]
    have hG := G_succ x n
    linear_combination (x+y)*x*h₁ - x^2*h₀ + (G x (n+1))*hp + x^2*hG

theorem part3 (A : ℤ) (n : ℕ) : D (vM A) n = uM A (n+1)^2-(n : ℤ)^2 := by
  obtain ⟨x,y,hs,hp⟩ := roots A (-1)
  norm_num at hp
  have hv := traces A (-1) (vM A) rfl rfl (fun k => by simp [vM,sub_eq_add_neg])
    x y hs (by simpa using hp)
  have hd := trace_det n x y (vM A) hv
  simp only [hp,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hd
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [hd]
  rw [← geometric_u A x y hs hp, ← geometric_u A y x (hs.trans (add_comm ..)) (by rwa [mul_comm])]
  have hxy : x^n*y^n = 1 := by rw [← mul_pow,hp,one_pow]
  linear_combination (uM A (n+1) : ℂ)^2*hxy
end A360278Proof

/-! Integer Fibonacci Gram identities and Sylvester's determinant identity.
Original A360278 proof: @ceejcake. Replacement: OpenAI Codex and @follperson. -/
namespace A360278Proof
open OMA.S_oeis_a360278
private def F (n : ℕ) : ℤ := Nat.fib n
private lemma frec (n : ℕ) : F (n+2) = F n + F (n+1) := by
  dsimp [F]
  exact_mod_cast Nat.fib_add_two (n := n)

private lemma gram (n : ℕ) :
    (∑ j ∈ Finset.range n, F j^2) = F n*F (n+1)-F n^2 ∧
    (∑ j ∈ Finset.range n, F (j+1)^2) = F n * F (n+1) ∧
    (∑ j ∈ Finset.range n, F j * F (j+1)) = F n^2 - (n%2 : ℕ) ∧
    F (n+1)^2 - F n*F (n+1) - F n^2 = 1-2*(n%2 : ℕ) := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    obtain ⟨ha, hc, hd, hcas⟩ := ih
    have he : (((n+1)%2 : ℕ) : ℤ) = 1-(n%2 : ℕ) := by omega
    simp only [Finset.sum_range_succ, frec, he]
    rw [ha, hc, hd]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · linear_combination -hcas
    · linear_combination -hcas


theorem part4 (n : ℕ) :
    D (fun m => (Nat.fib m : ℤ)) n = (Nat.fib (n+1) : ℤ)^2 + ((n%2 : ℕ) : ℤ) := by
  have hd := det_pair (Matrix.of fun j k : Fin n =>
      (Nat.fib (j.val+1+(k.val+1)) : ℤ) + if j=k then 1 else 0)
    (fun j => F j) (fun j => F (j+1)) (fun j => F (j+1)) (fun j => F (j+2)) (by
      intro j k
      change F (j.val+1+(k.val+1)) + _ = _
      have h := congrArg (fun t : ℕ => (t : ℤ)) (Nat.fib_add j.val (k.val+1))
      simpa only [F, Nat.cast_add, Nat.cast_mul,
        show j.val+1+(k.val+1)=j.val+(k.val+1)+1 by omega,
        show k.val+2=k.val+1+1 by omega] using congrArg (fun x => x + if j=k then 1 else 0) h)
  obtain ⟨ha, hc, hb, hcas⟩ := gram n
  simp only [← Fin.sum_univ_eq_sum_range] at ha hb hc
  simp_rw [frec, add_mul, mul_comm (F (_+1)) (F _), ← pow_two, Finset.sum_add_distrib] at hd
  rw [ha, hb, hc] at hd
  rw [D, hd]
  change _ = F (n+1)^2+(n%2 : ℕ)
  have he : ((n%2 : ℕ) : ℤ)^2 = (n%2 : ℕ) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  linear_combination -(F n^2+1)*hcas + he
end A360278Proof

open A360278Proof in
theorem OMA.root : type_of% @OMA.S_oeis_a360278.main := by
  refine ⟨fun A n _ => part1 A n, fun n _ => ?_, fun A n _ => part3 A n, fun n _ => part4 n⟩
  have h := part1 1 n
  norm_num at h
  exact h


/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a360278_R1.H1 := OMA.root.1
