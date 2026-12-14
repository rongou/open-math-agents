import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1

/-! Restrict even and odd class-number candidates at the split prime two.
The primitive norm equation is the hypothesis of desenyon’s parent step. -/

namespace OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1

open OeisA38552

/-- In odd degree the split prime must be a square modulo each odd prime
divisor r of k distinct from that split prime. -/
private theorem odd_square {k p h r : ℕ} {x y : ℤ} (rp : r.Prime) (odd : r≠2) (unit : ¬r ∣ p)
    (div : r ∣ k) (norm : x^2+(k:ℤ)*y^2=4*(p:ℤ)^(2*h+1)) :
    IsSquare (p : ZMod r) := by
  let : Fact r.Prime := ⟨rp⟩
  have two : (2:ZMod r)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using z)
    exact odd ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
  have pn : (p:ZMod r)≠0 := fun z => unit ((ZMod.natCast_eq_zero_iff p r).mp z)
  have z : (k:ZMod r)=0 := (ZMod.natCast_eq_zero_iff k r).mpr div
  have eq := congrArg (Int.castRingHom (ZMod r)) norm
  have fieldEq : (x:ZMod r)^2 = 4*((p:ZMod r)^h)^2*(p:ZMod r) := by
    simpa [show 2*h=h*2 by omega,pow_succ (p:ZMod r) (h*2),pow_mul,z,mul_assoc] using eq
  refine ⟨(x:ZMod r)/(2*(p:ZMod r)^h),?_⟩
  field_simp [two,pn]
  linear_combination -fieldEq

/-- A primitive even-degree norm at two yields two positive coprime odd factors. -/
private theorem factors {k h : ℕ} {x y : ℤ} (residue : k % 8 = 7)
    (primitive : ¬ (2 : ℤ) ∣ y) (norm : x^2+(k:ℤ)*y^2=4*(2:ℤ)^(2*h)) :
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ u.Coprime v ∧ u+v=2^(h+2) ∧ u*v=k*y.natAbs^2 := by
  let A : ℤ := 2*(2:ℤ)^h
  have pos : 0 < A := by dsimp [A]; positivity
  have fact : (A-x)*(A+x)=(k:ℤ)*y^2 := by
    rw [show 2*h=h*2 by omega, pow_mul] at norm
    dsimp [A]
    linear_combination -norm
  have nz : y≠0 := fun hy => primitive (hy ▸ dvd_zero _)
  have both : 0 < A-x ∧ 0 < A+x := by
    have pp : 0 < (A-x)*(A+x) := by
      rw [fact]; exact mul_pos (by omega) (sq_pos_of_ne_zero nz)
    rcases mul_pos_iff.mp pp with pair | pair <;> omega
  have ok : Odd (k:ℤ) := by rw [Int.odd_iff];omega
  have oy : Odd y := by rw [Int.odd_iff];omega
  have ot := Int.odd_iff.mp (ok.mul (oy.pow : Odd (y^2)))
  have ox2 : Odd (x^2) := by rw [Int.odd_iff];omega
  have ox : Odd x := by simpa [sq,Int.odd_mul] using ox2
  let u := (A-x).toNat
  let v := (A+x).toNat
  have eu : (u:ℤ)=A-x := Int.toNat_of_nonneg both.1.le
  have ev : (v:ℤ)=A+x := Int.toNat_of_nonneg both.2.le
  have oxm := Int.odd_iff.mp ox
  have ou : Odd u := by rw [Nat.odd_iff]; dsimp [A] at eu; omega
  have ov : Odd v := by rw [Nat.odd_iff]; dsimp [A] at ev; omega
  have total : u+v=2^(h+2) := by
    have totalZ : (u:ℤ)+(v:ℤ)=(2:ℤ)^(h+2) := by
      rw [eu,ev,pow_add];dsimp [A];ring
    exact_mod_cast totalZ
  have cop : u.Coprime v := Nat.coprime_self_add_right.mp
    (total ▸ ou.coprime_two_right.pow_right (h+2))
  refine ⟨u,v,ou,ov,cop,total,?_⟩
  have prodZ : (u:ℤ)*(v:ℤ)=(k:ℤ)*(y.natAbs:ℤ)^2 := by
    simpa [eu,ev,Int.natCast_natAbs,sq_abs] using fact
  exact_mod_cast prodZ

/-- Even class number. The primitive norm restricts to coprime odd factors
whose sum is prescribed. Their product specifies the squarefree radicand. -/
def H1 : Prop := ∀ h k u v d : ℕ, Squarefree k → HasClassNumber k (2*h) →
  k%8=7 → Odd u → Odd v → u.Coprime v → u+v=2^(h+2) → u*v=k*d^2 →
  ∃ m > k, Squarefree m ∧ HasClassNumber m (2*h)

/-- Odd class number. All prime factors of the candidate belong to the
two classes on which 2 is a quadratic residue. -/
def H2 : Prop := ∀ h k : ℕ, Squarefree k → HasClassNumber k (2*h+1) →
  k%8=7 → (∀ r : ℕ, r.Prime → r ∣ k → r%8=1 ∨ r%8=7) →
  ∃ m > k, Squarefree m ∧ HasClassNumber m (2*h+1)

theorem main : H1 → H2 → OMA.R_OeisA38552_mod_24_of_isA038552_R1.H3 := by
  intro he ho n k x y sq hc residue primitive norm
  rcases Nat.even_or_odd n with ⟨h,hh⟩ | ⟨h,hh⟩
  · have eq : n=2*h := by omega
    clear hh
    subst n
    obtain ⟨u,v,ou,ov,cop,tot,prod⟩ := factors residue primitive norm
    exact he h k u v y.natAbs sq hc residue ou ov cop tot prod
  · have eq : n=2*h+1 := by omega
    clear hh
    subst n
    apply ho h k sq hc residue
    intro r rp div
    let : Fact r.Prime := ⟨rp⟩
    have odd : r≠2 := by rintro rfl;omega
    have nd : ¬r ∣ 2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
    apply (ZMod.exists_sq_eq_two_iff odd).mp
    simpa using odd_square rp odd nd div norm

end OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1
