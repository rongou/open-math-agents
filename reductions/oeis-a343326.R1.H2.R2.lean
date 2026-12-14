import OMAReductions.R_oeis_a343326_R1

/-! Quadratic-form reduction for the open tail of Zhi-Wei Sun's A343326.
Pair sums and differences retain all nonnegativity and parity conditions.
The prime and composite branches have different arithmetic restrictions.
-/
-- Credit: @Deldor14
namespace OMA.R_oeis_a343326_R1_H2_R2

namespace FourCubesQuadratic


private theorem identity {a b c d : ℕ} (h : b ≤ a) (k : d ≤ c) :
    (3*(a+b)^3+(c+d)^3+9*(a+b)*(a-b)^2+3*(c+d)*(c-d)^2) = 4*(3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le k
  simp only [Nat.add_sub_cancel_left]

  ring

private theorem cube_mod (a : ℕ) : a^3%3=a%3 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 3)
  interval_cases v:a%3 <;> decide

private theorem residue (a b c d : ℕ) : (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))%3=(c+d)%3 := by

  simp only [Nat.mul_add_mod_self_left]
  rw [Nat.add_mod (c^3) (d^3),cube_mod,cube_mod,← Nat.add_mod]

/-- In each admissible pair-sum box the squared differences must hit one
of just two values, whose difference is 12 before dividing by 3. -/
theorem criterion (n : ℕ) : (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))/6=n) ↔ ∃ A C u v : ℕ,
    0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u%2=A%2 ∧ v%2=C%2 ∧
    ((3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3) ∨ (3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3)+12) := by
  constructor
  · rintro ⟨a,b,c,d,ab,cd,hn⟩
    have ba : b ≤ a := by omega
    have dc : d ≤ c := by omega
    have E := identity ba dc
    have hmod := residue a b c d
    refine ⟨a+b,c+d,a-b,c-d,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    omega
  · rintro ⟨A,C,u,v,ha,hc,hu,hv,up,vp,hit⟩
    let a := (A+u)/2
    let b := (A-u)/2
    let c := (C+v)/2
    let d := (C-v)/2
    have sums : a+b=A ∧ c+d=C ∧ a-b=u ∧ c-d=v ∧ max b 1 ≤ a ∧ max d 1 ≤ c := by
      dsimp [a,b,c,d]; omega
    obtain ⟨s,t,i,j,ab,cd⟩ := sums
    refine ⟨a,b,c,d,ab,cd,?_⟩
    have E := identity (a:=a) (b:=b) (c:=c) (d:=d) (by omega) (by omega)
    rw [s,t,i,j] at E
    omega
/-- A prime-factor test supplies actual exact ordered representations, uniformly
in both parameters. One may use the smaller square for the shorter pair. -/
theorem two_square_family (s k : ℕ) (hs : 0 < s) (hk : k ≤ 2*s^2)
    (fac : ∀ p ∈ k.primeFactors, p%4=3 → Even (padicValNat p k)) :
    (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))/6=(10*s^3+3*s*k)) := by
  obtain ⟨i,j,ij⟩ := Nat.eq_sq_add_sq_iff.mpr fac
  have build (p q : ℕ) (pq : p ≤ q) (e : k=p^2+q^2) :
      (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))/6=(10*s^3+3*s*k)) := by
    have order := Nat.pow_le_pow_left pq 2
    have ps : p ≤ s := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have qs : q ≤ 3*s := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      have h : q^2 ≤ 2*s^2 := by omega
      exact h.trans (by ring_nf; omega)
    apply (criterion _).mpr
    refine ⟨2*s,6*s,2*p,2*q,by omega,by omega,by omega,by omega,by omega,by omega,Or.inl ?_⟩
    rw [e,show 6*s%3=0 by omega]

    ring
  rcases le_total i j with h|h
  · exact build i j h ij
  · exact build j i h (by omega)

private theorem pair_factor {a b : ℕ} (h : b ≤ a) :
    a^3+b^3=(a+b)*((a-b)^2+a*b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  ring

private theorem finite_primes :
    ∀ a b : Fin 3, ∀ c d : Fin 7, let p:=(3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))/6
      max (b:ℕ) 1 ≤ a → max (d:ℕ) 1 ≤ c → (c:ℕ)+d=3*((a:ℕ)+b) →
      p.Prime → p=2 ∨ p=5 ∨ p=13 ∨ p=37 := by decide +kernel

/-- 2, 5, 13 and 37 are the only primes represented when the second pair
sum is three times the first, with no restriction on the squared differences. -/
theorem balanced_primes (p : ℕ) (hp : p.Prime) :
    (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ c+d=3*(a+b) ∧ (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))/6=p) ↔ p=2 ∨ p=5 ∨ p=13 ∨ p=37 := by
  constructor
  · rintro ⟨a,b,c,d,ab,cd,rel,eq⟩
    let A := a+b
    have pos : 0 < A := by dsimp [A]; omega
    have ba : b ≤ a := by omega
    have dc : d ≤ c := by omega
    have cube6 (x : ℕ) : x^3 ≡ x [MOD 6] := by
      change x^3%6=x%6
      rw [Nat.pow_mod]
      have h := Nat.mod_lt x (by decide : 0 < 6)
      interval_cases v:x%6 <;> decide
    have hm := (((cube6 a).add (cube6 b)).mul_left 3).add ((cube6 c).add (cube6 d))
    change (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))%6=(3*(a+b)+(c+d))%6 at hm
    have exactN : (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))=6*p := by omega
    have factor : A ∣ 2*p := by
      refine ⟨(a-b)^2+a*b+((c-d)^2+c*d),?_⟩

      rw [pair_factor ba,pair_factor dc,rel] at exactN
      dsimp [A]
      nlinarith only [exactN]
    have ndiv : ¬ p ∣ A := by
      intro hd
      have hA := Nat.le_of_dvd pos hd
      have h2 := hp.two_le
      have ca : A+1 ≤ c := by dsimp [A] at *; omega
      have cc : 9 ≤ c^2 := by nlinarith [Nat.pow_le_pow_left (show 3 ≤ c by omega) 2]
      have huge := Nat.mul_le_mul_right c cc

      have h3 : 9*c ≤ c^3 := by simpa only [pow_succ c 2] using huge
      omega
    have hdiv : A ∣ 2 := (hp.coprime_iff_not_dvd.mpr ndiv).symm.dvd_of_dvd_mul_right factor
    have hA := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    dsimp [A] at hA
    have hf := finite_primes ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ab cd rel
    simpa [eq] using hf (eq ▸ hp)
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨1,0,2,1,by decide,by decide,by decide,by decide⟩
    · exact ⟨1,0,3,0,by decide,by decide,by decide,by decide⟩
    · exact ⟨1,1,4,2,by decide,by decide,by decide,by decide⟩
    · exact ⟨1,1,6,0,by decide,by decide,by decide,by decide⟩

theorem prime_shape_needed (n : ℕ) (hn : 400 < n) (hp : n.Prime) (rep : (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))/6=n)) :
    ∃ A C u v : ℕ, C ≠ 3*A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u%2=A%2 ∧ v%2=C%2 ∧
      ((3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3) ∨ (3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3)+12) := by
  obtain ⟨a,b,c,d,ab,cd,eq⟩ := rep
  have neq : c+d ≠ 3*(a+b) := by
    intro same
    have bad := (balanced_primes n hp).mp ⟨a,b,c,d,ab,cd,same,eq⟩
    omega
  have ba : b ≤ a := by omega
  have dc : d ≤ c := by omega
  have E := identity ba dc
  have hm := residue a b c d
  exact ⟨a+b,c+d,a-b,c-d,neq,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
end FourCubesQuadratic
open FourCubesQuadratic

/-- A prime above 400 requires an unbalanced pair-sum box. For each box
only two quadratic targets remain, and the balanced ratio is impossible. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n.Prime → ∃ A C u v : ℕ, C ≠ 3*A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u%2=A%2 ∧ v%2=C%2 ∧
    ((3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3) ∨ (3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3)+12)

/-- The composite case after removing an explicit infinite family certified
by the prime factorization of its two-square parameter. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → ¬ n.Prime →
    (∀ s k : ℕ, 0 < s → k ≤ 2*s^2 →
      (∀ p ∈ k.primeFactors, p%4=3 → Even (padicValNat p k)) → n ≠ 10*s^3+3*s*k) →
    ∃ A C u v : ℕ, 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u%2=A%2 ∧ v%2=C%2 ∧
    ((3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3) ∨ (3*A^3+C^3+9*A*u^2+3*C*v^2) = 24*n+4*(C%3)+12)

theorem main : H1 → H2 → OMA.R_oeis_a343326_R1.H2 := by
  intro primes composites n hn
  change (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ (3*((a:ℕ)^3+(b:ℕ)^3)+((c:ℕ)^3+(d:ℕ)^3))/6=n)
  by_cases hp : n.Prime
  · obtain ⟨A,C,u,v,_,shape⟩ := primes n hn hp
    exact (criterion n).mpr ⟨A,C,u,v,shape⟩
  · by_cases family : ∃ s k : ℕ, 0 < s ∧ k ≤ 2*s^2 ∧
        (∀ p ∈ k.primeFactors, p%4=3 → Even (padicValNat p k)) ∧ n=10*s^3+3*s*k
    · obtain ⟨s,k,hs,hk,fac,rfl⟩ := family
      exact two_square_family s k hs hk fac
    · apply (criterion n).mpr
      exact composites n hn hp fun s k hs hk hf eq => family ⟨s,k,hs,hk,hf,eq⟩
end OMA.R_oeis_a343326_R1_H2_R2
