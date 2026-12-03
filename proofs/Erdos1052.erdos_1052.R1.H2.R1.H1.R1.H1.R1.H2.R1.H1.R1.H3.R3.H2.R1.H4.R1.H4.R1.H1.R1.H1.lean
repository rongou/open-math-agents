import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1

/-! The odd quotient of the binary exponent in the 47 branch is prime. -/

/-
# The odd index of the binary source in the 37 branch of Erdős 1052

For q = 47, 53, or 61, the original product identity and residue sieve give
a = 8p or a = 8p² for a prime p at least 53. In the square case p is at
least 1024 and the entire residual support contains the prime 2^(8p+1)-1.
Every prime dividing the binary source, other than 257 itself, is 1 modulo 32p.

The dyadic path and tail estimates are from the accepted ancestor in the
current reduction chain. The allocation proof, finite divisor calculations,
prime-index classification, and order argument are included below.
-/

/-
# Allocation of a product of two sources

Repeatedly move the greatest odd prime into the source divisible by it.
This generalizes the factor allocation in Left to Solve #48327 to an arbitrary odd multiplier.
-/

namespace OMA.OddPool
open Finset

private theorem split_source {R : Finset ℕ} {D F T : ℕ}
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=T*(∏p∈R,p)) :
    ∃X⊆R,∃A B : ℕ,A*B=T ∧
      D*(∏p∈X,(p+1))=A*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=B*(∏p∈R\X,p) := by
  induction R using Finset.induction_on_max generalizing D F with
  | empty =>
    exact ⟨∅,Subset.rfl,D,F,by simpa using eq,by simp,by simp⟩
  | insert p S lt ih =>
    have ps : p∉S := fun h => (lt_irrefl p) (lt p h)
    have prime := (pr p (mem_insert_self ..)).1
    have pOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (pr p (mem_insert_self ..)).2)
    have ordinary (q : ℕ) (m : q∈S) : q.Prime ∧ q≠2 := pr q (mem_insert_of_mem m)
    simp only [prod_insert ps] at eq
    have noRest : ¬p∣∏q∈S,(q+1) := by
      intro bad
      obtain ⟨q,m,dv⟩ := prime.prime.exists_mem_finset_dvd bad
      have qOdd := Nat.odd_iff.mp ((ordinary q m).1.odd_of_ne_two (ordinary q m).2)
      have smaller := lt q m
      have lower := Nat.le_of_dvd (Nat.succ_pos q) dv
      omega
    have noSelf : ¬p∣p+1 := fun d => prime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp d))
    have hit : p∣D*F*((p+1)*∏q∈S,(q+1)) := eq ▸ (dvd_mul_right p _).mul_left _
    have side := prime.dvd_mul.mp ((prime.dvd_mul.mp hit).resolve_right
      (fun other => (prime.dvd_mul.mp other).elim noSelf noRest))
    have remove {A B : ℕ} (bal : (p*A)*B*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q)) :
        (A*(p+1))*B*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      simpa only [mul_assoc,mul_left_comm,mul_comm] using bal
    rcases side with ⟨d,rfl⟩|⟨f,rfl⟩
    · obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary (remove eq)
      have px : p∉X := fun h => ps (sub h)
      have comp : insert p S \ insert p X=S\X := by
        ext t
        simp only [mem_sdiff,mem_insert]
        by_cases same : t=p
        · subst t; simp [ps]
        · simp [same]
      refine ⟨insert p X,insert_subset_insert p sub,A,B,total,?_,by simpa only [comp] using right⟩
      simp only [prod_insert px]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) left
    · have flip : (p*f)*D*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using eq
      have rest : D*(f*(p+1))*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using remove flip
      obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary rest
      have px : p∉X := fun h => ps (sub h)
      have pc : p∉S\X := fun h => ps (mem_sdiff.mp h).1
      refine ⟨X,sub.trans (subset_insert _ _),A,B,total,left,?_⟩
      rw [insert_sdiff_of_notMem _ px]
      simp only [prod_insert pc]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) right

/-- The four terminal factors include the exact complementary binary exponents and odd multipliers. -/
theorem allocate {R : Finset ℕ} {D F I G : ℕ} (oddG : Odd G)
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=2^I*G*(∏p∈R,p)) :
    ∃ X⊆R,∃ i k g h : ℕ,i+k=I ∧ g*h=G ∧ 0<g ∧ 0<h ∧ Odd g ∧ Odd h ∧
      D*(∏p∈X,(p+1))=2^i*g*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=2^k*h*(∏p∈R\X,p) := by
  obtain ⟨X,sub,A,B,total,left,right⟩ := split_source pr eq
  have dvd : A∣2^I*G := total ▸ dvd_mul_right A B
  obtain ⟨a,g,da,dg,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,le,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp da
  obtain ⟨h,gh⟩ := dg
  have oddBoth := Nat.odd_mul.mp (show Odd (g*h) from gh ▸ oddG)
  have gpos : 0<g := by obtain ⟨l,hl⟩ := oddBoth.1; omega
  have hpos : 0<h := by obtain ⟨l,hl⟩ := oddBoth.2; omega
  have ik : i+(I-i)=I := by omega
  have other : B=2^(I-i)*h := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*g)
    rw [total,gh]
    conv_lhs => rw [← ik,pow_add]
    ring
  exact ⟨X,sub,i,I-i,g,h,ik,gh.symm,gpos,hpos,oddBoth.1,oddBoth.2,left,by simpa only [other] using right⟩

end OMA.OddPool

/- Reduced dyadic source factors of coprime odd index. -/
namespace OMA.QIndex

def part (d : ℕ) := (256^d+1)/257

theorem base_dvd {d : ℕ} (od : Odd d) : 257 ∣ 256^d+1 := by
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 256 1

theorem part_eq {d : ℕ} (od : Odd d) : 257*part d=256^d+1 :=
  Nat.mul_div_cancel' (base_dvd od)

theorem divides_part {d u : ℕ} (odd : Odd u) (du : d∣u) : part d ∣ part u := by
  obtain ⟨v,eq⟩ := du
  have both := Nat.odd_mul.mp (eq ▸ odd : Odd (d*v))
  have full : 256^d+1 ∣ 256^u+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using both.2.nat_add_dvd_pow_add_pow (256^d) 1
  rw [←part_eq both.1,←part_eq odd] at full
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 257) full

private theorem divides_square {x c : ℕ} (pos : 1 ≤ x) (h : c∣x+1) : c∣x^2-1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le pos
  apply h.trans
  refine ⟨t,?_⟩
  have id : (1+t)^2=(1+t+1)*t+1 := by ring
  omega

private theorem not_mod_255 {c r : ℕ} (pc : c.Prime) (cr : c∣256^r+1) (hd : c∣255) : False := by
  have one : 256 ≡ 1 [MOD c] := (show 256 ≡ 1 [MOD 255] by decide).of_dvd hd
  have cong : 256^r+1 ≡ 2 [MOD c] := by simpa using (one.pow r).add_right 1
  have two : c∣2 := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr cr))
  have same := (Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp two
  exact (by decide : ¬2∣255) (same ▸ hd)

/-- A reduced alternating geometric sum of odd length is that length modulo 257. -/
theorem part_mod {d : ℕ} (od : Odd d) : part d ≡ d [MOD 257] := by
  obtain ⟨k,rfl⟩ := od
  induction k with
  | zero => decide
  | succ k ih =>
    let t := 2*k+1
    have ot : Odd t := ⟨k,rfl⟩
    have os : Odd (t+2) := ⟨k+1, by dsimp [t]; omega⟩
    have first := part_eq ot
    have next := part_eq os
    rw [pow_add] at next
    change 257*part (t+2)=256^t*65536+1 at next
    have recurrence : part (t+2)+255=65536*part t := by omega
    have same : part (t+2)+255 ≡ t [MOD 257] := by
      rw [recurrence]
      simpa only [one_mul] using (show 65536 ≡ 1 [MOD 257] by decide).mul ih
    have back := same.add_right 2
    rw [Nat.add_assoc] at back
    change part (t+2)+257 ≡ t+2 [MOD 257] at back
    have cancel : part (t+2)+257 ≡ part (t+2) [MOD 257] := Nat.modEq_iff_dvd.mpr (by simp)
    have : part (t+2) ≡ t+2 [MOD 257] := cancel.symm.trans back
    exact this

set_option maxRecDepth 4096 in
theorem coprime_parts {p q u : ℕ} (odd : Odd u) (pu : p∣u) (qu : q∣u)
    (cp : p.Coprime q) : (part p).Coprime (part q) := by
  apply Nat.coprime_of_dvd
  intro c pc hp hq
  have odd_of {r : ℕ} (d : r∣u) : Odd r := by
    obtain ⟨v,eq⟩ := d
    exact (Nat.odd_mul.mp (eq ▸ odd : Odd (r*v))).1
  have whole {r : ℕ} (d : r∣u) (h : c∣part r) : c∣256^r+1 := by
    rw [←part_eq (odd_of d)]
    exact h.mul_left _
  have square {r : ℕ} (h : c∣256^r+1) : c∣256^(2*r)-1 := by
    rw [Nat.mul_comm 2 r,pow_mul]
    exact divides_square (Nat.one_le_of_lt (pow_pos (by decide : 0 < 256) r)) h
  have gcddiv := Nat.dvd_gcd (square (whole pu hp)) (square (whole qu hq))
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at gcddiv
  change c∣255*257 at gcddiv
  rcases pc.dvd_mul.mp gcddiv with bad|bad
  · exact not_mod_255 pc (whole pu hp) bad
  · have same := (Nat.prime_dvd_prime_iff_eq pc (by decide : Nat.Prime 257)).mp bad
    subst c
    have pd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of pu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hp))
    have qd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of qu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hq))
    have bad := Nat.dvd_gcd pd qd
    rw [cp.gcd_eq_one] at bad
    exact (by decide : ¬257∣1) bad

private theorem div_three_square {p : ℕ} (good : ¬3∣p) : 3∣8*p^2+1 := by
  have small := Nat.mod_lt p (by decide : 0 < 3)
  have off : p%3≠0 := fun h => good (Nat.dvd_of_mod_eq_zero h)
  have cases : p%3=1 ∨ p%3=2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  rcases cases with d|d <;> rw [d]

/-- If every proper divisor forces the indicated Mersenne prime, a prime power
index has exponent at most two. The result also records the forced leaf. -/
theorem of_prime_power {u : ℕ} {R : Finset ℕ} (pow : IsPrimePow u)
    (proper_leaf : ∀d, 2≤d → d∣u → d<u → 2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime) :
    u.Prime ∨ ∃p : ℕ, p.Prime ∧ u=p^2 ∧ p%3=2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  obtain ⟨p,k,pp,positive,pk⟩ := (isPrimePow_nat_iff u).mp pow
  have div : p∣u := pk ▸ dvd_pow_self p positive.ne'
  by_cases one : k=1
  · left
    rw [one,pow_one] at pk
    exact pk ▸ pp
  have lower : p<u := by
    rw [←pk]
    simpa only [pow_one] using pow_lt_pow_right₀ pp.one_lt (show 1<k by omega)
  obtain ⟨mem,mers⟩ := proper_leaf p pp.two_le div lower
  have idx := Nat.Prime.of_mersenne mers
  have p3 : ¬3∣p := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    subst p
    exact (by decide : ¬(8*3+1 : ℕ).Prime) idx
  have k2 : k=2 := by
    by_contra ne
    have gt : 2<k := by omega
    have sub : p^2∣u := pk ▸ (pow_dvd_pow p gt.le)
    have low : p^2<u := pk ▸ pow_lt_pow_right₀ pp.one_lt gt
    have big : 2≤p^2 := (Nat.le_self_pow (by decide) p).trans' pp.two_le
    have bad := Nat.Prime.of_mersenne ((proper_leaf _ big sub low).2)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three bad).mp (div_three_square p3)
    omega
  have index : ¬3∣8*p+1 := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three idx).mp d
    have := pp.two_le
    omega
  exact Or.inr ⟨p,pp,by simpa [k2] using pk.symm,by omega,idx,mem,mers⟩

end OMA.QIndex

/- A zero-charge component of mass K*(2^t+1)/(K*2^t+1) requires one of
the first two possible Mersenne leaves above 2^t. -/
namespace OMA.QIndex
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 16 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    mass S ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

theorem leaf_pair {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∨ 2^(t+2)-1∈S := by
  let T : ℚ := 2^t
  have tp : 0 < T := by dsimp [T]; positivity
  have t4 : 4 ≤ T := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0 ≤ K*T+1 := by nlinarith only [k4,tp,mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  have min {p : ℕ} (m : p∈S) : 2^t < p := by
    by_contra! no
    have small : (p:ℚ) ≤ T := by dsimp [T]; exact_mod_cast no
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).1.pos
    have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,prod_singleton] at low
    have inv := one_div_le_one_div_of_le pp small
    have id : (T+1)/T=1+1/T := by field_simp
    linarith
  by_contra! none
  have upper' := geometric_tail ht pr child unique no3 (fun _ m => min m) none.1 none.2
  change mass S ≤ 8*T/(8*T-4) at upper'
  have ineq := (le_div_iff₀ (show 0 < 8*T-4 by linarith)).mp upper'
  have bad := mul_le_mul_of_nonneg_left ineq pos
  have id : (K*T+1)*(mass S*(8*T-4))=K*(T+1)*(8*T-4) := by linear_combination (8*T-4)*bulk
  nlinarith only [bad,id,mul_nonneg (sub_nonneg.mpr k4) (show 0 ≤ T-1 by linarith),t4]

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega


theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

end OMA.QIndex

/- The closure and uniqueness of a purely dyadic forest follow from its
exact balance and the distinct primes in its denominator. -/

namespace OMA.QIndex
open Finset

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

/-- A pure complementary factor of the reduced binary seed forces the leaf
of Mersenne exponent 8d+1 in its own denominator. -/
theorem pure_leaf {u d F : ℕ} {S : Finset ℕ} (d2 : 2≤d) (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  have k4 : (4:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ 8*u-8*d by omega)
  apply tail_forces_leaf (by omega : 16≤8*d) (show Even (8*d) from ⟨4*d,by omega⟩) k4 pr child unique no3
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QIndex

/- Full consumption of an arbitrary fixed odd pool at every nontrivial divisor
restricts the odd index to a prime or a prime square. -/
namespace OMA.QIndex
open Finset

/-- Every factor attached to a nontrivial index takes the whole odd multiplier
and has the specified difference between its binary exponent and the seed exponent. -/
def Full {u : ℕ} (R : Finset ℕ) (G b : ℕ) : Prop :=
  ∀ {d i g : ℕ} {S : Finset ℕ}, 2≤d → d∣u → S⊆R → g∣G →
    part d*(∏p∈S,(p+1))=2^i*g*(∏p∈S,p) → g=G ∧ i+b=8*d

private theorem right_one {G g h : ℕ} (pos : 0<G) (whole : g=G) (all : g*h=G) : h=1 := by
  apply Nat.eq_of_mul_eq_mul_left pos
  simpa only [whole,mul_one] using all

/-- Coprime indices have coprime reduced source factors. Allocating those factors
separately cannot give the full, nontrivial pool twice. -/
theorem prime_power {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (oddG : Odd G) (large : 1<G) (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p))
    (full : Full (u:=u) R G b) : IsPrimePow u := by
  by_contra no
  obtain ⟨p,mp,q,mq,diff⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le two).mp no
  obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp mp
  obtain ⟨qq,qu,_⟩ := Nat.mem_primeFactors.mp mq
  have cop := pp.coprime_iff_not_dvd.mpr (fun h => diff ((Nat.prime_dvd_prime_iff_eq pp qq).mp h))
  have both := (coprime_parts odd pu qu cop).mul_dvd_of_dvd_of_dvd
    (divides_part odd pu) (divides_part odd qu)
  obtain ⟨F,rest⟩ := both
  have triple : part p*(part q*F)*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by
    rw [←mul_assoc,←rest]
    exact eq
  obtain ⟨X,sub,i,k,g,h,_,gh,_,_,_,oh,bx,cy⟩ := OMA.OddPool.allocate oddG pr triple
  have hg : g∣G := ⟨h,gh.symm⟩
  have hh : h∣G := ⟨g,gh.symm.trans (mul_comm g h)⟩
  have h1 := right_one (by omega : 0<G) (full pp.two_le pu sub hg bx).1 gh
  have yp : ∀r∈R\X,r.Prime ∧ r≠2 := fun r m => pr r (mem_sdiff.mp m).1
  obtain ⟨Y,subY,_,_,r,s,_,rs,_,_,_,_,qy,_⟩ := OMA.OddPool.allocate oh yp cy
  have rr : r∣h := ⟨s,rs.symm⟩
  have rg := (full qq.two_le qu (subY.trans sdiff_subset) (rr.trans hh) qy).1
  have r1 := Nat.dvd_one.mp (h1 ▸ rr : r∣1)
  omega

/-- The complement to each proper index has a purely dyadic balance. -/
theorem proper_leaf {R : Finset ℕ} {u d n G b : ℕ} (odd : Odd u) (d2 : 2≤d)
    (du : d∣u) (proper : d<u) (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) :
    2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 := right_one (by omega : 0<G) whole gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  obtain ⟨m,prime⟩ := pure_leaf d2 proper (fun p h => pr p (mem_sdiff.mp h).1) seed cy
  exact ⟨(mem_sdiff.mp m).1,prime⟩

theorem classify {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) :
    u.Prime ∨ ∃p : ℕ, p.Prime ∧ u=p^2 ∧ p%3=2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime :=
  of_prime_power (prime_power odd two oddG large (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) eq full)
    (fun _ d2 du lt => proper_leaf odd d2 du lt scale oddG large pr eq full)


end OMA.QIndex

namespace Thirteen43SmallSource
namespace MersenneSieve
open Finset

private abbrev picked (p : ℕ) : Prop := p=2 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=29 ∨ p=71 ∨ p=101 ∨ p=107 ∨ p=131 ∨ p=137 ∨ p=149 ∨ p=179 ∨ p=239 ∨ p=269 ∨ p=347 ∨ p=401 ∨ p=431 ∨ p=449 ∨ p=479 ∨ p=491 ∨ p=509 ∨ p=557 ∨ p=599 ∨ p=617 ∨ p=659 ∨ p=677 ∨ p=761 ∨ p=809 ∨ p=821 ∨ p=857 ∨ p=929 ∨ p=941 ∨ p=947 ∨ p=977

private abbrev entry (p d : ℕ) : Prop := picked p ∨ p≤1 ∨
  (1<d ∧ d<p ∧ d∣p) ∨ (1<d ∧ d<8*p+1 ∧ d∣8*p+1)

private lemma from_entry {p d : ℕ} (cert : entry p d) (prime : p.Prime) (index : (8*p+1).Prime) : picked p := by
  rcases cert with ok|tiny|⟨lo,hi,dv⟩|⟨lo,hi,dv⟩
  · exact ok
  · have := prime.two_le
    omega
  · rcases (Nat.dvd_prime prime).mp dv with eq|eq <;> omega
  · rcases (Nat.dvd_prime index).mp dv with eq|eq <;> omega

private def row0 : List ℕ := [0,0,0,5,2,0,2,3,2,3,2,0,2,3,2,3,2,0,2,3,2,3,2,5,2,5,2,3,2,0,2,3]
set_option maxRecDepth 8192 in
private theorem block0 : ∀r : Fin 32, entry (0+r.val) (row0[r.val]!) := by decide +kernel

private def row1 : List ℕ := [2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,13,2,7,2,3,2,5,2,5,2,3,2,11,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block1 : ∀r : Fin 32, entry (32+r.val) (row1[r.val]!) := by decide +kernel

private def row2 : List ℕ := [2,5,2,3,2,3,2,0,2,3,2,3,2,7,2,3,2,3,2,5,2,5,2,3,2,23,2,7,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block2 : ∀r : Fin 32, entry (64+r.val) (row2[r.val]!) := by decide +kernel

private def row3 : List ℕ := [2,3,2,3,2,0,2,3,2,3,2,0,2,3,2,3,2,5,2,5,2,3,2,7,2,11,2,3,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block3 : ∀r : Fin 32, entry (96+r.val) (row3[r.val]!) := by decide +kernel

private def row4 : List ℕ := [2,3,2,0,2,7,2,3,2,0,2,3,2,3,2,11,2,5,2,3,2,0,2,3,2,3,2,5,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block4 : ∀r : Fin 32, entry (128+r.val) (row4[r.val]!) := by decide +kernel

private def row5 : List ℕ := [2,7,2,3,2,3,2,7,2,13,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,11,2,3,2,11]
set_option maxRecDepth 8192 in
private theorem block5 : ∀r : Fin 32, entry (160+r.val) (row5[r.val]!) := by decide +kernel

private def row6 : List ℕ := [2,3,2,3,2,19,2,3,2,3,2,7,2,5,2,3,2,11,2,3,2,3,2,5,2,7,2,3,2,13,2,3]
set_option maxRecDepth 8192 in
private theorem block6 : ∀r : Fin 32, entry (192+r.val) (row6[r.val]!) := by decide +kernel

private def row7 : List ℕ := [2,3,2,23,2,3,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,13,2,3,2,7,2,11,2,3]
set_option maxRecDepth 8192 in
private theorem block7 : ∀r : Fin 32, entry (224+r.val) (row7[r.val]!) := by decide +kernel

private def row8 : List ℕ := [2,11,2,7,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,3,2,3,2,13,2,3,2,3,2,7]
set_option maxRecDepth 8192 in
private theorem block8 : ∀r : Fin 32, entry (256+r.val) (row8[r.val]!) := by decide +kernel

private def row9 : List ℕ := [2,17,2,3,2,5,2,5,2,3,2,13,2,7,2,3,2,5,2,3,2,3,2,19,2,3,2,3,2,43,2,11]
set_option maxRecDepth 8192 in
private theorem block9 : ∀r : Fin 32, entry (288+r.val) (row9[r.val]!) := by decide +kernel

private def row10 : List ℕ := [2,3,2,17,2,5,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,11,2,7,2,3,2,0,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block10 : ∀r : Fin 32, entry (320+r.val) (row10[r.val]!) := by decide +kernel

private def row11 : List ℕ := [2,5,2,5,2,3,2,13,2,19,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,13,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block11 : ∀r : Fin 32, entry (352+r.val) (row11[r.val]!) := by decide +kernel

private def row12 : List ℕ := [2,5,2,3,2,11,2,17,2,3,2,5,2,3,2,3,2,0,2,13,2,3,2,11,2,3,2,3,2,7,2,5]
set_option maxRecDepth 8192 in
private theorem block12 : ∀r : Fin 32, entry (384+r.val) (row12[r.val]!) := by decide +kernel

private def row13 : List ℕ := [2,3,2,7,2,3,2,3,2,5,2,7,2,3,2,0,2,3,2,3,2,19,2,3,2,3,2,5,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block13 : ∀r : Fin 32, entry (416+r.val) (row13[r.val]!) := by decide +kernel

private def row14 : List ℕ := [2,0,2,11,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,37,2,7,2,3,2,11,2,5,2,3,2,0]
set_option maxRecDepth 8192 in
private theorem block14 : ∀r : Fin 32, entry (448+r.val) (row14[r.val]!) := by decide +kernel

private def row15 : List ℕ := [2,13,2,3,2,5,2,3,2,3,2,0,2,17,2,3,2,7,2,3,2,3,2,5,2,5,2,3,2,0,2,7]
set_option maxRecDepth 8192 in
private theorem block15 : ∀r : Fin 32, entry (480+r.val) (row15[r.val]!) := by decide +kernel

private def row16 : List ℕ := [2,3,2,5,2,11,2,3,2,11,2,3,2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block16 : ∀r : Fin 32, entry (512+r.val) (row16[r.val]!) := by decide +kernel

private def row17 : List ℕ := [2,5,2,3,2,3,2,19,2,7,2,3,2,0,2,13,2,3,2,5,2,5,2,3,2,29,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block17 : ∀r : Fin 32, entry (544+r.val) (row17[r.val]!) := by decide +kernel

private def row18 : List ℕ := [2,3,2,3,2,7,2,11,2,3,2,7,2,19,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block18 : ∀r : Fin 32, entry (576+r.val) (row18[r.val]!) := by decide +kernel

private def row19 : List ℕ := [2,3,2,13,2,3,2,3,2,0,2,3,2,3,2,7,2,5,2,3,2,17,2,3,2,3,2,5,2,7,2,3]
set_option maxRecDepth 8192 in
private theorem block19 : ∀r : Fin 32, entry (608+r.val) (row19[r.val]!) := by decide +kernel

private def row20 : List ℕ := [2,23,2,3,2,3,2,31,2,11,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,23,2,3,2,11]
set_option maxRecDepth 8192 in
private theorem block20 : ∀r : Fin 32, entry (640+r.val) (row20[r.val]!) := by decide +kernel

private def row21 : List ℕ := [2,3,2,3,2,0,2,7,2,3,2,5,2,5,2,3,2,13,2,3,2,3,2,5,2,17,2,3,2,71,2,19]
set_option maxRecDepth 8192 in
private theorem block21 : ∀r : Fin 32, entry (672+r.val) (row21[r.val]!) := by decide +kernel

private def row22 : List ℕ := [2,3,2,7,2,3,2,3,2,23,2,5,2,3,2,11,2,7,2,3,2,5,2,3,2,3,2,17,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block22 : ∀r : Fin 32, entry (704+r.val) (row22[r.val]!) := by decide +kernel

private def row23 : List ℕ := [2,11,2,3,2,3,2,5,2,5,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,0,2,7,2,3,2,13]
set_option maxRecDepth 8192 in
private theorem block23 : ∀r : Fin 32, entry (736+r.val) (row23[r.val]!) := by decide +kernel

private def row24 : List ℕ := [2,3,2,3,2,5,2,5,2,3,2,19,2,11,2,3,2,5,2,3,2,3,2,7,2,13,2,3,2,7,2,17]
set_option maxRecDepth 8192 in
private theorem block24 : ∀r : Fin 32, entry (768+r.val) (row24[r.val]!) := by decide +kernel

private def row25 : List ℕ := [2,3,2,11,2,5,2,3,2,0,2,3,2,3,2,5,2,19,2,3,2,0,2,3,2,3,2,13,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block25 : ∀r : Fin 32, entry (800+r.val) (row25[r.val]!) := by decide +kernel

private def row26 : List ℕ := [2,7,2,5,2,3,2,7,2,29,2,3,2,5,2,7,2,3,2,23,2,3,2,3,2,0,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block26 : ∀r : Fin 32, entry (832+r.val) (row26[r.val]!) := by decide +kernel

private def row27 : List ℕ := [2,5,2,3,2,11,2,13,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,47,2,7,2,3,2,19,2,5]
set_option maxRecDepth 8192 in
private theorem block27 : ∀r : Fin 32, entry (864+r.val) (row27[r.val]!) := by decide +kernel

private def row28 : List ℕ := [2,3,2,29,2,17,2,3,2,5,2,3,2,3,2,37,2,11,2,3,2,7,2,3,2,3,2,13,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block28 : ∀r : Fin 32, entry (896+r.val) (row28[r.val]!) := by decide +kernel

private def row29 : List ℕ := [2,0,2,7,2,3,2,5,2,3,2,3,2,0,2,23,2,3,2,0,2,13,2,3,2,5,2,5,2,3,2,7]
set_option maxRecDepth 8192 in
private theorem block29 : ∀r : Fin 32, entry (928+r.val) (row29[r.val]!) := by decide +kernel

private def row30 : List ℕ := [2,31,2,3,2,5,2,3,2,3,2,17,2,7,2,3,2,0,2,11,2,3,2,5,2,5,2,3,2,23,2,3]
set_option maxRecDepth 8192 in
private theorem block30 : ∀r : Fin 32, entry (960+r.val) (row30[r.val]!) := by decide +kernel

private def row31 : List ℕ := [2,3,2,5,2,3,2,3,2,7,2,17,2,3,2,19,2,3,2,3,2,5,2,5,2,3,2,31,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block31 : ∀r : Fin 32, entry (992+r.val) (row31[r.val]!) := by decide +kernel

private theorem blocks (b r : Fin 32) : ∃d, entry (32*b.val+r.val) d := by
  fin_cases b
  · exact ⟨_,block0 r⟩
  · exact ⟨_,block1 r⟩
  · exact ⟨_,block2 r⟩
  · exact ⟨_,block3 r⟩
  · exact ⟨_,block4 r⟩
  · exact ⟨_,block5 r⟩
  · exact ⟨_,block6 r⟩
  · exact ⟨_,block7 r⟩
  · exact ⟨_,block8 r⟩
  · exact ⟨_,block9 r⟩
  · exact ⟨_,block10 r⟩
  · exact ⟨_,block11 r⟩
  · exact ⟨_,block12 r⟩
  · exact ⟨_,block13 r⟩
  · exact ⟨_,block14 r⟩
  · exact ⟨_,block15 r⟩
  · exact ⟨_,block16 r⟩
  · exact ⟨_,block17 r⟩
  · exact ⟨_,block18 r⟩
  · exact ⟨_,block19 r⟩
  · exact ⟨_,block20 r⟩
  · exact ⟨_,block21 r⟩
  · exact ⟨_,block22 r⟩
  · exact ⟨_,block23 r⟩
  · exact ⟨_,block24 r⟩
  · exact ⟨_,block25 r⟩
  · exact ⟨_,block26 r⟩
  · exact ⟨_,block27 r⟩
  · exact ⟨_,block28 r⟩
  · exact ⟨_,block29 r⟩
  · exact ⟨_,block30 r⟩
  · exact ⟨_,block31 r⟩


private theorem small_pair (p : Fin 1024) (prime : p.val.Prime) (index : (8*p.val+1).Prime) : picked p.val := by
  let b : Fin 32 := ⟨p.val/32,by have := p.isLt; omega⟩
  let r : Fin 32 := ⟨p.val%32,by omega⟩
  obtain ⟨d,tab⟩ := blocks b r
  have eq : 32*b.val+r.val=p.val := by dsimp [b,r]; omega
  rw [eq] at tab
  exact from_entry tab prime index

set_option maxRecDepth 32768 in
private theorem composite {n : ℕ} (d : ℕ) (lo : 1 < d) (hi : d < 2^n-1)
    (part : d∣2^n-1) : ¬(2^n-1).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp part with one|all <;> omega

set_option maxRecDepth 32768 in
private theorem reject5 : ¬(2^41-1 : ℕ).Prime :=
  composite (n:=41) 13367 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject17 : ¬(2^137-1 : ℕ).Prime :=
  composite (n:=137) 32032215596496435569 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject29 : ¬(2^233-1 : ℕ).Prime :=
  composite (n:=233) 1399 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject71 : ¬(2^569-1 : ℕ).Prime :=
  composite (n:=569) 15854617 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject101 : ¬(2^809-1 : ℕ).Prime :=
  composite (n:=809) 4148386731260605647525186547488842396461625774241327567978137 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject107 : ¬(2^857-1 : ℕ).Prime :=
  composite (n:=857) 6857 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject131 : ¬(2^1049-1 : ℕ).Prime :=
  composite (n:=1049) 33569 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject137 : ¬(2^1097-1 : ℕ).Prime :=
  composite (n:=1097) 980719 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject149 : ¬(2^1193-1 : ℕ).Prime :=
  composite (n:=1193) 121687 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject179 : ¬(2^1433-1 : ℕ).Prime :=
  composite (n:=1433) 20063 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject239 : ¬(2^1913-1 : ℕ).Prime :=
  composite (n:=1913) 6301423 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject269 : ¬(2^2153-1 : ℕ).Prime :=
  composite (n:=2153) 66074717928721 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject347 : ¬(2^2777-1 : ℕ).Prime :=
  composite (n:=2777) 413561875799 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject401 : ¬(2^3209-1 : ℕ).Prime :=
  composite (n:=3209) 314661421704271 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject431 : ¬(2^3449-1 : ℕ).Prime :=
  composite (n:=3449) 565822247 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject449 : ¬(2^3593-1 : ℕ).Prime :=
  composite (n:=3593) 21559 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject479 : ¬(2^3833-1 : ℕ).Prime :=
  composite (n:=3833) 14193959303 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject491 : ¬(2^3929-1 : ℕ).Prime :=
  composite (n:=3929) 160020313 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject509 : ¬(2^4073-1 : ℕ).Prime :=
  composite (n:=4073) 5669617 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject557 : ¬(2^4457-1 : ℕ).Prime :=
  composite (n:=4457) 1631263 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject599 : ¬(2^4793-1 : ℕ).Prime :=
  composite (n:=4793) 67103 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject617 : ¬(2^4937-1 : ℕ).Prime :=
  composite (n:=4937) 224209400033890009931837488284049711636925260561 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject659 : ¬(2^5273-1 : ℕ).Prime :=
  composite (n:=5273) 38134337 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject677 : ¬(2^5417-1 : ℕ).Prime :=
  composite (n:=5417) 433361 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject761 : ¬(2^6089-1 : ℕ).Prime :=
  composite (n:=6089) 52969672361 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject809 : ¬(2^6473-1 : ℕ).Prime :=
  composite (n:=6473) 2796337 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject821 : ¬(2^6569-1 : ℕ).Prime :=
  composite (n:=6569) 6621553 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject857 : ¬(2^6857-1 : ℕ).Prime :=
  composite (n:=6857) 1567422963895137373273 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject929 : ¬(2^7433-1 : ℕ).Prime :=
  composite (n:=7433) 1735955307676370227033 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject941 : ¬(2^7529-1 : ℕ).Prime :=
  composite (n:=7529) 105407 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject947 : ¬(2^7577-1 : ℕ).Prime :=
  composite (n:=7577) 757126627374005209 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject977 : ¬(2^7817-1 : ℕ).Prime :=
  composite (n:=7817) 85164882170233 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem small_mersenne {p : ℕ} (prime : p.Prime) (lt : p < 1024)
    (mers : (2^(8*p+1)-1).Prime) : p=2 ∨ p=11 := by
  have index : (8*p+1).Prime := Nat.Prime.of_mersenne mers
  have pool := small_pair ⟨p,lt⟩ prime index
  change p=2 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=29 ∨ p=71 ∨ p=101 ∨ p=107 ∨ p=131 ∨ p=137 ∨ p=149 ∨ p=179 ∨ p=239 ∨ p=269 ∨ p=347 ∨ p=401 ∨ p=431 ∨ p=449 ∨ p=479 ∨ p=491 ∨ p=509 ∨ p=557 ∨ p=599 ∨ p=617 ∨ p=659 ∨ p=677 ∨ p=761 ∨ p=809 ∨ p=821 ∨ p=857 ∨ p=929 ∨ p=941 ∨ p=947 ∨ p=977 at pool
  rcases pool with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · rw [show 8*5+1=41 by decide] at mers
    exact (reject5 mers).elim
  · omega
  · rw [show 8*17+1=137 by decide] at mers
    exact (reject17 mers).elim
  · rw [show 8*29+1=233 by decide] at mers
    exact (reject29 mers).elim
  · rw [show 8*71+1=569 by decide] at mers
    exact (reject71 mers).elim
  · rw [show 8*101+1=809 by decide] at mers
    exact (reject101 mers).elim
  · rw [show 8*107+1=857 by decide] at mers
    exact (reject107 mers).elim
  · rw [show 8*131+1=1049 by decide] at mers
    exact (reject131 mers).elim
  · rw [show 8*137+1=1097 by decide] at mers
    exact (reject137 mers).elim
  · rw [show 8*149+1=1193 by decide] at mers
    exact (reject149 mers).elim
  · rw [show 8*179+1=1433 by decide] at mers
    exact (reject179 mers).elim
  · rw [show 8*239+1=1913 by decide] at mers
    exact (reject239 mers).elim
  · rw [show 8*269+1=2153 by decide] at mers
    exact (reject269 mers).elim
  · rw [show 8*347+1=2777 by decide] at mers
    exact (reject347 mers).elim
  · rw [show 8*401+1=3209 by decide] at mers
    exact (reject401 mers).elim
  · rw [show 8*431+1=3449 by decide] at mers
    exact (reject431 mers).elim
  · rw [show 8*449+1=3593 by decide] at mers
    exact (reject449 mers).elim
  · rw [show 8*479+1=3833 by decide] at mers
    exact (reject479 mers).elim
  · rw [show 8*491+1=3929 by decide] at mers
    exact (reject491 mers).elim
  · rw [show 8*509+1=4073 by decide] at mers
    exact (reject509 mers).elim
  · rw [show 8*557+1=4457 by decide] at mers
    exact (reject557 mers).elim
  · rw [show 8*599+1=4793 by decide] at mers
    exact (reject599 mers).elim
  · rw [show 8*617+1=4937 by decide] at mers
    exact (reject617 mers).elim
  · rw [show 8*659+1=5273 by decide] at mers
    exact (reject659 mers).elim
  · rw [show 8*677+1=5417 by decide] at mers
    exact (reject677 mers).elim
  · rw [show 8*761+1=6089 by decide] at mers
    exact (reject761 mers).elim
  · rw [show 8*809+1=6473 by decide] at mers
    exact (reject809 mers).elim
  · rw [show 8*821+1=6569 by decide] at mers
    exact (reject821 mers).elim
  · rw [show 8*857+1=6857 by decide] at mers
    exact (reject857 mers).elim
  · rw [show 8*929+1=7433 by decide] at mers
    exact (reject929 mers).elim
  · rw [show 8*941+1=7529 by decide] at mers
    exact (reject941 mers).elim
  · rw [show 8*947+1=7577 by decide] at mers
    exact (reject947 mers).elim
  · rw [show 8*977+1=7817 by decide] at mers
    exact (reject977 mers).elim



end MersenneSieve
end Thirteen43SmallSource

namespace OMA.QIndex
open Finset


end OMA.QIndex

namespace OMA.QNormalization

abbrev part (d : ℕ) : ℕ := (256^d + 1) / 257

def pool (q : ℕ) : ℕ :=
  if q = 47 then 4366629 else if q = 53 then 547119 else 548451

def shift (q : ℕ) : ℕ := if q = 47 then 30 else 27

theorem part_exact {u : ℕ} (hu : Odd u) : 257 * part u = 2 ^ (8*u) + 1 := by
  have divides : 257 ∣ 256^u + 1 := by
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow 256 1
  calc
    257 * part u = 256^u + 1 := Nat.mul_div_cancel' divides
    _ = 2^(8*u) + 1 := by rw [pow_mul]; rfl

private theorem constants {q : ℕ} (hq : q ∈ ({47,53,61} : Finset ℕ)) :
    2^(shift q+1) * (3^5*37*31*q) = (2^27*(q+1)) * pool q ∧
    256*(257*pool q) ≤ 271*2^(shift q) ∧ shift q ≤ 30 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

/-- One low-level cancellation step. The dyadic exponent has been reduced by `shift q`. -/
theorem raw {a u n q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (hu : Odd u) (index : a = 8*u)
    (budget : n + shift q = a)
    (bal : (2^a+1)*2^27*(q+1)*(∏ p∈R,(p+1)) =
      2^(a+1)*(3^5*257*37*31*q)*(∏ p∈R,p)) :
    part u * (∏ p∈R,(p+1)) = 2^n * pool q * (∏ p∈R,p) := by
  have full : 2^a+1 = 257 * part u := index ▸ (part_exact hu).symm
  have powers : (2:ℕ)^(a+1) = 2^n*2^(shift q+1) := by
    rw [← pow_add]; congr 1; omega
  rw [full, powers] at bal
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 257*(2^27*(q+1)) by positivity)
  calc
    (257*(2^27*(q+1))) * (part u*(∏p∈R,(p+1))) =
       (257*part u)*2^27*(q+1)*(∏p∈R,(p+1)) := by ring
    _ = (2^n*2^(shift q+1))*(3^5*257*37*31*q)*(∏p∈R,p) := bal
    _ = (257*2^n)*(2^(shift q+1)*(3^5*37*31*q))*(∏p∈R,p) := by ring
    _ = _ := by rw [(constants hq).1]; ring

/-- The literal modulus, lower bound and balance in #50486.H4 imply the normalized equation. -/
theorem raw_h4 {a q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a % 16 = 8) (ha : 262 ≤ a)
    (bal : (2^a+1)*2^27*(q+1)*(∏ p∈R,(p+1)) =
      2^(a+1)*(3^5*257*37*31*q)*(∏ p∈R,p)) :
    ∃ u n : ℕ, Odd u ∧ a = 8*u ∧ n + shift q = 8*u ∧
      part u * (∏ p∈R,(p+1)) = 2^n * pool q * (∏ p∈R,p) := by
  have hu : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  have index : a = 8*(a/8) := by omega
  have bound := (constants hq).2.2
  have budget : a-shift q + shift q = a := by omega
  exact ⟨a/8,a-shift q,hu,index,budget.trans index,raw hq hu index budget bal⟩

private abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1 + 1/(p:ℚ))

private theorem monotone {S R : Finset ℕ} (sub : S ⊆ R) : mass S ≤ mass R := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0 ≤ 1/(p:ℚ) := by positivity
    linarith

private theorem mass_one (S : Finset ℕ) : 1 ≤ mass S := by
  simpa [mass] using (monotone (Finset.empty_subset S))

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀ p∈S, 0 < p)
    (eq : D*(∏p∈S,(p+1)) = N*(∏p∈S,p)) : (D:ℚ) * mass S = N := by
  have prod_pos : 0 < ∏ p∈S, (p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast pos p hp
  have factor : mass S * (∏p∈S,(p:ℚ)) = ∏p∈S,((p:ℚ)+1) := by
    rw [mass, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  apply mul_right_cancel₀ prod_pos.ne'
  rw [mul_assoc, factor]
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
    congrArg (fun x : ℕ => (x:ℚ)) eq

private theorem scalar_part {S : Finset ℕ} {u i g : ℕ} (hu : Odd u)
    (pos : ∀p∈S, 0<p) (eq : part u*(∏p∈S,(p+1)) = 2^i*g*(∏p∈S,p)) :
    ((2:ℚ)^(8*u)+1)*mass S = (2:ℚ)^i*(257*(g:ℚ)) := by
  have h := scalar pos eq
  have hpart : 257*(part u:ℚ) = (2:ℚ)^(8*u)+1 := by exact_mod_cast part_exact hu
  push_cast at h
  rw [← hpart]
  calc
    257*(part u:ℚ)*mass S = 257*((part u:ℚ)*mass S) := by ring
    _ = _ := by rw [h]; ring

/-- The phase corridor in natural numbers. It uses only the two balances,
positivity of the residual set, and the subset inclusion. -/
theorem phase {q u n d i g : ℕ} {S R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (hu : Odd u)
    (budget : n + shift q = 8*u) (pos : ∀p∈R, 0<p)
    (whole : part u * (∏p∈R,(p+1)) = 2^n * pool q * (∏p∈R,p))
    (sub : S⊆R) (hd : Odd d) (floor : 16 ≤ 8*d)
    (component : part d * (∏p∈S,(p+1)) = 2^i * g * (∏p∈S,p)) :
    2^(8*d) < 2^i*(257*g) ∧ 16*(2^i*(257*g)) < 17*2^(8*d) := by
  have whole' := scalar_part hu pos whole
  have comp' := scalar_part hd (fun p hp => pos p (sub hp)) component
  have cap : 256*(257*(pool q:ℚ)) ≤ 271*(2:ℚ)^(shift q) := by
    exact_mod_cast (constants hq).2.1
  have split : (2:ℚ)^n*(2:ℚ)^(shift q) = (2:ℚ)^(8*u) := by rw [←pow_add, budget]
  have rhs_cap : (2:ℚ)^n*(257*(pool q:ℚ)) ≤ (2:ℚ)^(8*u)*(271/256) := by
    rw [← split, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [cap]
  have mass_cap : mass R ≤ 271/256 := by
    by_contra! large
    have worse := mul_lt_mul_of_pos_left large (show 0 < (2:ℚ)^(8*u) by positivity)
    nlinarith only [mass_one R, whole', rhs_cap, worse]
  have lhs : ((2:ℚ)^(8*d)+1)*1 ≤ ((2:ℚ)^(8*d)+1)*mass S :=
    mul_le_mul_of_nonneg_left (mass_one S) (by positivity)
  have rhs := mul_le_mul_of_nonneg_left ((monotone sub).trans mass_cap)
    (show 0 ≤ (2:ℚ)^(8*d)+1 by positivity)
  have large : (512:ℚ) ≤ (2:ℚ)^(8*d) := calc
    512 = (2:ℚ)^9 := by norm_num
    _ ≤ (2:ℚ)^(8*d) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have lo : (2:ℚ)^(8*d) < (2:ℚ)^i*(257*(g:ℚ)) := by linarith only [lhs,comp']
    exact_mod_cast lo
  · have hi : 16*((2:ℚ)^i*(257*(g:ℚ))) < 17*(2:ℚ)^(8*d) := by
      linarith only [rhs,comp',large]
    exact_mod_cast hi

/-- A divisor of the odd index automatically has the required parity for the corridor. -/
theorem phase_of_dvd {q u n d i g : ℕ} {S R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (hu : Odd u)
    (budget : n + shift q = 8*u) (pos : ∀p∈R, 0<p)
    (whole : part u * (∏p∈R,(p+1)) = 2^n * pool q * (∏p∈R,p))
    (sub : S⊆R) (du : d∣u) (floor : 16 ≤ 8*d)
    (component : part d * (∏p∈S,(p+1)) = 2^i * g * (∏p∈S,p)) :
    2^(8*d) < 2^i*(257*g) ∧ 16*(2^i*(257*g)) < 17*2^(8*d) := by
  obtain ⟨v,hv⟩ := du
  exact phase hq hu budget pos whole sub (Nat.odd_mul.mp (hv ▸ hu : Odd (d*v))).1 floor component

end OMA.QNormalization

/- A gap for the mass of a purely dyadic prime-factor forest excludes the
phase zero of the odd factor of 256^d+1. -/

namespace OMA.QZero
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private abbrev mass (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 + 1 / (p : ℚ))

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀ p ∈ S, 0 < p)
    (bal : D * (∏ p ∈ S, (p+1)) = N * (∏ p ∈ S, p)) : (D : ℚ) * mass S = N := by
  have nz : ((∏ p ∈ S, p : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have expand : mass S * ((∏ p ∈ S, p : ℕ) : ℚ) = ((∏ p ∈ S, (p+1) : ℕ) : ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [expand]
  exact_mod_cast bal

/-- A pure dyadic balance with mass below 257/256 has mass at most 2048/2047.
All its Mersenne leaves have size at least 8191. -/
theorem dyadic_gap {D i : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : D * (∏ p ∈ S, (p+1)) = 2^i * (∏ p ∈ S, p))
    (upper : (2 : ℚ)^i < (D : ℚ) * (257/256)) :
    (2 : ℚ)^i ≤ (D : ℚ) * (2048/2047) := by
  have dpos : (0 : ℚ) < D := by
    have zp : (0 : ℚ) < 2^i := by positivity
    linarith
  have scale : (D : ℚ) * mass S = (2 : ℚ)^i := by
    simpa using scalar (fun p hp => (pr p hp).1.pos) bal
  have small : mass S < 257/256 :=
    (mul_lt_mul_iff_of_pos_left dpos).mp (scale ▸ upper)
  have large : ∀ p ∈ S, 256 < p := by
    intro p hp
    by_contra! le
    have ss : ({p} : Finset ℕ) ⊆ S := singleton_subset_iff.mpr hp
    have incl : mass {p} ≤ mass S := by
      apply prod_le_prod_of_subset_of_one_le ss
      · intro t _; positivity
      · intro t _ _
        have ht : (0 : ℚ) ≤ 1 / (t : ℚ) := by positivity
        linarith
    have pos : (0 : ℚ) < p := by exact_mod_cast (pr p hp).1.pos
    have inv := one_div_le_one_div_of_le pos (show (p : ℚ) ≤ 256 by exact_mod_cast le)
    simp only [mass, prod_singleton] at incl
    linarith only [small,incl,inv]
  let β (p : ℕ) : ℚ := if p ≤ 256 then 1 else ((p : ℚ)+1)/((p : ℚ)-1)
  have onS : ∀ p ∈ S, β p = ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    simp only [β,if_neg (Nat.not_le.mpr (large p hp))]
  have supplier : ∀ c : ℕ, c.Prime → c ∣ 2^i → c ∈ ({2} : Finset ℕ) := by
    intro c cp dvd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp
      (cp.dvd_of_dvd_pow dvd))
  have global : (2^0+1) * D * (∏ p ∈ S, (p+1)) =
      2^(0+1) * 2^i * (∏ p ∈ S,p) := by
    norm_num
    linear_combination 2 * bal
  obtain ⟨L, sub, leaves, bound⟩ := master_gen pr supplier (by positivity) global β
    (fun p hp => by rw [onS p hp]; exact ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ c hc _ _ ne => False.elim (ne (onS c hc)))
  have powers : ∀ q ∈ L, ∃ k, q+1 = 2^k := by
    intro q hq
    apply two_pow_of_no_odd_prime
    intro c cp c2 dvd
    exact c2 (mem_singleton.mp (leaves q hq c cp c2 dvd))
  have cap := mersenne_bound β L (fun q h => (pr q (sub h)).1) powers
    (fun q hq => by
      rw [onS q (sub hq)]
      have q2 : (2 : ℚ) ≤ q := by exact_mod_cast (pr q (sub hq)).1.two_le
      exact ⟨div_pos (by linarith) (by linarith),le_rfl⟩)
    (by norm_num [β])
  have limit : (∏ q ∈ L, β q) ≤ 2048/2047 := by simpa [β] using cap
  have positive : (0 : ℚ) < 2^i := by positivity
  have ratio : (1 : ℚ) ≤ ((D : ℚ) / 2^i) * (∏ q ∈ L, β q) := by
    push_cast at bound
    norm_num at bound
    linarith only [bound]
  have val : ((2 : ℚ)^i) ≤ (D : ℚ) * (∏ q ∈ L, β q) := by
    rw [div_mul_eq_mul_div] at ratio
    simpa using (le_div_iff₀ positive).mp ratio
  exact val.trans (mul_le_mul_of_nonneg_left limit dpos.le)

/-- The odd factor of 256^d+1 remaining after removing 257 cannot by itself
supply a dyadic component of phase 8d−8. -/
theorem no_pure_part {d i : ℕ} {S : Finset ℕ}
    (odd : Odd d) (d2 : 2 ≤ d) (idx : i+8 = 8*d)
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : ((256^d+1)/257) * (∏ p ∈ S, (p+1)) = 2^i * (∏ p ∈ S, p)) : False := by
  let D := (256^d+1)/257
  have dvd : 257 ∣ 256^d+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 256 1
  have product : 257*D = 256^d+1 := Nat.mul_div_cancel' dvd
  have shift : 256^d = 256*2^i := by
    calc 256^d = ((2:ℕ)^8)^d := rfl
         _ = 2^(8*d) := (pow_mul ..).symm
         _ = 2^(i+8) := by rw [idx]
         _ = 256*2^i := by rw [pow_add]; ring
  have align : 257*(D : ℚ) = 256*(2:ℚ)^i+1 := by
    exact_mod_cast product.trans (congrArg (·+1) shift)
  have top : (2:ℚ)^i < (D:ℚ)*(257/256) := by linarith only [align]
  have cap := dyadic_gap pr bal top
  change (2:ℚ)^i ≤ (D:ℚ)*(2048/2047) at cap
  have hi : 8 ≤ i := by omega
  have minimum : (256:ℚ) ≤ 2^i := (by norm_num : (256:ℚ) ≤ 2^8).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hi)
  linarith only [cap,align,minimum]

end OMA.QZero

namespace OMA.ElevenDivisorPhase

private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => subproducts ps ++ (subproducts ps).map (p * ·)

private theorem mem_subproducts (ps : List ℕ) {g : ℕ}
    (primes : ∀ p ∈ ps, p.Prime) (divides : g ∣ ps.prod) :
    g ∈ subproducts ps := by
  induction ps generalizing g with
  | nil =>
    have eg : g = 1 := Nat.dvd_one.mp (by simpa using divides)
    simp [subproducts, eg]
  | cons p ps ih =>
    obtain ⟨a, k, ap, kp, eg⟩ := exists_dvd_and_dvd_of_dvd_mul
      (show g ∣ p * ps.prod by simpa using divides)
    have mem := ih (fun t ht => primes t (by simp [ht])) kp
    rcases (Nat.dvd_prime (primes p (by simp))).mp ap with e | e
    · simp [subproducts, eg, e, mem]
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨k, mem, by simp [eg, e]⟩

private def near (g : ℕ) : Prop :=
  16 * (257 * g) < 17 * 2^(Nat.log 2 (257 * g))

private def ends (G b g : ℕ) : Prop :=
  (g = 1 ∧ Nat.log 2 (257 * g) = 8) ∨ (g = G ∧ Nat.log 2 (257 * g) = b)

private theorem endpoints {g G b : ℕ}
    (scale : (G = 4366629 ∧ b = 30) ∨ (G = 547119 ∧ b = 27) ∨
      (G = 548451 ∧ b = 27))
    (divides : g ∣ G) (h : near g) : ends G b g := by
  rcases scale with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let ps : List ℕ := [3, 3, 3, 3, 31, 37, 47]
    have mem := mem_subproducts ps (by decide +kernel) (g := g) (by exact divides)
    have table : ∀ x ∈ subproducts ps, near x → ends 4366629 30 x := by
      unfold near ends
      decide +kernel
    exact table g mem h
  · let ps : List ℕ := [3, 3, 31, 37, 53]
    have mem := mem_subproducts ps (by decide +kernel) (g := g) (by exact divides)
    have table : ∀ x ∈ subproducts ps, near x → ends 547119 27 x := by
      unfold near ends
      decide +kernel
    exact table g mem h
  · let ps : List ℕ := [3, 3, 3, 3, 3, 37, 61]
    have mem := mem_subproducts ps (by decide +kernel) (g := g) (by exact divides)
    have table : ∀ x ∈ subproducts ps, near x → ends 548451 27 x := by
      unfold near ends
      decide +kernel
    exact table g mem h

/-- A divisor can fill the allowed binary interval only at one of the two ends. -/
theorem bill {t i g G b : ℕ}
    (scale : (G = 4366629 ∧ b = 30) ∨ (G = 547119 ∧ b = 27) ∨
      (G = 548451 ∧ b = 27))
    (divides : g ∣ G)
    (lo : 2^t < 2^i * (257 * g))
    (hi : 16 * (2^i * (257 * g)) < 17 * 2^t) :
    (g = 1 ∧ i + 8 = t) ∨ (g = G ∧ i + b = t) := by
  have pos : 0 < 257 * g := by
    by_contra! z
    have eq : 257 * g = 0 := by omega
    simp [eq] at lo
  let d := Nat.log 2 (257 * g)
  have low : 2^d ≤ 257 * g := Nat.pow_log_le_self 2 pos.ne'
  have high : 257 * g < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lower : 2^(i+d) ≤ 2^i * (257 * g) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ low
  have upper : 2^i * (257 * g) < 2^(i+d+1) := by
    rw [Nat.add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (by positivity)
  have lt1 : i + d < t + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  have lt2 : t < i + d + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    omega
  have eq : t = i + d := by omega
  rw [eq, pow_add] at hi
  have localBound : near g := by
    change 16 * (257 * g) < 17 * 2^d
    apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hi
  rcases endpoints scale divides localBound with ⟨eg, ed⟩ | ⟨eg, ed⟩
  · change d = 8 at ed
    exact Or.inl ⟨eg, by omega⟩
  · change d = b at ed
    exact Or.inr ⟨eg, by omega⟩

end OMA.ElevenDivisorPhase

/- Allocation of all three odd coefficients in the branch containing 37 and 31. -/

open Finset

namespace OMA.ElevenQIndices

private theorem pool_scale {q : ℕ} (hq : q ∈ ({47,53,61} : Finset ℕ)) :
    (QNormalization.pool q = 4366629 ∧ QNormalization.shift q = 30) ∨
    (QNormalization.pool q = 547119 ∧ QNormalization.shift q = 27) ∨
    (QNormalization.pool q = 548451 ∧ QNormalization.shift q = 27) := by
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

/-- Every nontrivial index divisor takes the entire odd coefficient. -/
theorem full {q u n : ℕ} {R : Finset ℕ} (hq : q ∈ ({47,53,61} : Finset ℕ))
    (hu : Odd u) (shift : n + QNormalization.shift q = 8*u)
    (pr : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (whole : QIndex.part u * (∏ p ∈ R,(p+1)) = 2^n * QNormalization.pool q * (∏ p ∈ R,p)) :
    QIndex.Full (u := u) R (QNormalization.pool q) (QNormalization.shift q) := by
  intro d i g S d2 du sub dg component
  obtain ⟨lo, hi⟩ := QNormalization.phase_of_dvd hq hu shift
    (fun p m => (pr p m).1.pos) whole sub du (by omega) component
  rcases ElevenDivisorPhase.bill (pool_scale hq) dg lo hi with ⟨rfl, idx⟩ | rem
  · have odd : Odd d := by
      obtain ⟨v, eq⟩ := du
      exact (Nat.odd_mul.mp (eq ▸ hu : Odd (d*v))).1
    exact (QZero.no_pure_part odd d2 idx (fun p m => pr p (sub m))
      (by simpa only [QIndex.part, mul_one] using component)).elim
  · exact rem

/- The original large-exponent problem admits just a prime index or a large prime square. -/

end OMA.ElevenQIndices

/- The two smallest Mersenne leaves and the first non-doubling step
in the square-index branch of the three balances from #50486.H4. -/

/- A forced break in the first four possible doubling steps decreases the
standard path upper bound by 1/(32T), with T=2^t. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def B (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)

def initialNodes (T : ℕ) : Finset ℕ := {2*T-1,4*T-3,8*T-7,16*T-15}

def discount (T : ℕ) : ℚ := 1/(32*(T:ℚ))

def modified (T q : ℕ) : ℚ := B q - if q∈initialNodes T then discount T else 0

theorem composite_fourth {t : ℕ} (floor : 16≤t) (residue : t%12=4) :
    ¬(32*2^t-31 : ℕ).Prime := by
  have split : t=12*(t/12)+4 := by omega
  have modT : 2^t ≡ 16 [MOD 13] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul,show (2:ℕ)^4=16 by decide] using ((show 2^12 ≡ 1 [MOD 13] by decide).pow (t/12)).mul_right 16
  have modN := (show 31 ≡ 32*16 [MOD 13] by decide).trans (modT.symm.mul_left 32)
  have low := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at low
  have d := (Nat.modEq_iff_dvd' (show 31≤32*2^t by omega)).mp modN
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) h).mp d
  omega

private theorem two_or_four {p q : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pq : q.Prime) (q2 : q≠2) (edge : q∣p+1) :
    p+1=2*q ∨ 4*q≤p+1 := by
  obtain ⟨s,e⟩ := edge
  have odd := pq.odd_of_ne_two q2
  have even : Even (q*s) := by
    rw [←e]
    exact (pp.odd_of_ne_two p2).add_one
  have ev := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩; obtain ⟨w,hw⟩ := odd; omega)
  by_cases two : s=2
  · left; rw [e,two,mul_comm]
  · right
    have positive : 0<s := by
      by_contra! no
      have zero : s=0 := by omega
      simp [zero] at e
    obtain ⟨k,ek⟩ := ev
    have four : 4 ≤ s := by omega
    rw [e,mul_comm 4 q]
    exact Nat.mul_le_mul_left q four

private theorem initialNodes_size {T q : ℕ} (m : q∈initialNodes T) : q≤16*T := by
  simp only [initialNodes,mem_insert,mem_singleton] at m
  omega

private theorem next_initialNodes {T q p : ℕ} (lo : 16≤T) (m : q∈initialNodes T)
    (twice : p+1=2*q) (blocked : ¬(32*T-31).Prime) (prime : p.Prime) : p∈initialNodes T := by
  simp only [initialNodes,mem_insert,mem_singleton] at m ⊢
  by_contra no
  have : p=32*T-31 := by omega
  exact blocked (this ▸ prime)

private theorem small_delta {T q : ℕ} (pos : 2≤q) (m : q∈initialNodes T) :
    discount T ≤ 1/(2*(q:ℚ)) := by
  have le : (q:ℚ) ≤ 16*T := by exact_mod_cast initialNodes_size m
  have hi : (2:ℚ) ≤ q := by exact_mod_cast pos
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem terminal_room {q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ)+1/(2*q) ≤ B q := by
  have hq : (2:ℚ)≤q := by exact_mod_cast pos
  have hd : (0:ℚ)<q-1 := by linarith
  have hp : (0:ℚ)<q := by linarith
  unfold B
  field_simp
  nlinarith

private theorem step_room {q p : ℕ} (pos : 2≤q) (four : 4*q≤p+1) :
    (1+1/(q:ℚ))*B p+1/(2*q) ≤ B q := by
  have hq : (2:ℚ)≤q := by exact_mod_cast pos
  have h : 4*(q:ℚ)≤p+1 := by exact_mod_cast four
  have hd : (0:ℚ)<q-1 := by linarith
  have hn : (0:ℚ)<4*q-2 := by linarith
  have hp : (0:ℚ)<p-1 := by linarith
  have qpos : (0:ℚ)<q := by linarith
  let x : ℚ := p+1-4*(q:ℚ)
  let y : ℚ := q-2
  have x0 : 0≤x := by dsimp [x];linarith
  have y0 : 0≤y := by dsimp [y];linarith
  have px : (p:ℚ)=4*q-1+x := by dsimp [x];ring
  have qy : (q:ℚ)=y+2 := by dsimp [y];ring
  have ident : 1+1/(q:ℚ) = (q+1)/q := by field_simp
  rw [ident,B,B,div_mul_div_comm,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hd]
  apply sub_nonneg.mp
  rw [px,qy]
  ring_nf
  positivity

theorem mod_le (T q : ℕ) : modified T q ≤ B q := by
  unfold modified discount
  have nn : (0:ℚ) ≤ 1/(32*T) := by positivity
  split <;> linarith

theorem terminal {T q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ) ≤ modified T q := by
  unfold modified
  split
  · have d := small_delta pos ‹_›
    linarith [terminal_room pos]
  · simpa [B] using one_add_le_B pos

theorem edge {T p q : ℕ} (big : 16≤T) (block : ¬(32*T-31).Prime)
    (pp : p.Prime) (p2 : p≠2) (pq : q.Prime) (q2 : q≠2) (dv : q∣p+1) :
    (1+1/(q:ℚ))*modified T p ≤ modified T q := by
  have scalar : 0≤1+1/(q:ℚ) := by positivity
  have original := B_step pq.two_le (two_mul_le pq q2 pp p2 dv)
  change (1+1/(q:ℚ))*B p≤B q at original
  by_cases mq : q∈initialNodes T
  · rcases two_or_four pp p2 pq q2 dv with eq|height
    · have mp := next_initialNodes big mq eq block pp
      rw [modified,if_pos mp,modified,if_pos mq,mul_sub]
      have extra : discount T≤(1+1/(q:ℚ))*discount T := by
        calc discount T = 1*discount T := (one_mul _).symm
             _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0:ℚ)≤1/q by positivity]) (by unfold discount; positivity)
      linarith
    · have saved := step_room pq.two_le height
      have ds := small_delta pq.two_le mq
      have small := mul_le_mul_of_nonneg_left (mod_le T p) scalar
      rw [show modified T q=B q-discount T by simp [modified,mq]]
      linarith
  · rw [show modified T q=B q by simp [modified,mq]]
    exact (mul_le_mul_of_nonneg_left (mod_le T p) scalar).trans original

theorem height_options {p q : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pq : q.Prime) (q2 : q≠2) (edge : q∣p+1) :
    p+1=2*q ∨ 4*q≤p+1 := two_or_four pp p2 pq q2 edge
theorem room_at_leaf {q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ)+1/(2*q) ≤ B q := terminal_room pos
theorem room_on_edge {q p : ℕ} (pos : 2≤q) (four : 4*q≤p+1) :
    (1+1/(q:ℚ))*B p+1/(2*q) ≤ B q := step_room pos four

end OMA.QSquare

namespace OMA.QSquare

/-- If the leaf of exponent t+3 is absent, the maximal product allowed by the
four-node saving and by all remaining roots is below the specified mass. -/
theorem final_window {T K : ℚ} (big : 1024≤T) (far : 1024≤K) :
    (2*T/(2*T-2)-1/(32*T))*(128*T/(128*T-2))*(512*T/(512*T-4)) <
      K*(T+1)/(K*T+1) := by
  let x := T-1024
  let y := K-1024
  have hx : 0≤x := by dsimp [x];linarith
  have hy : 0≤y := by dsimp [y];linarith
  have tx : T=x+1024 := by dsimp [x];ring
  have ky : K=y+1024 := by dsimp [y];ring
  have pos1 : 0<2*T-2 := by linarith
  have pos2 : 0<128*T-2 := by linarith
  have pos3 : 0<512*T-4 := by linarith
  have posT : 0<T := by linarith
  have posK : 0<K := by linarith
  have pos4 : 0<K*T+1 := by positivity
  rw [div_sub_div (2*T) 1 pos1.ne' (show (32*T:ℚ)≠0 by positivity),div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) pos4]
  apply sub_pos.mp
  rw [tx,ky]
  ring_nf
  positivity

end OMA.QSquare

/- A path-product bound with the four-node saving. -/

namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- Roots of the chosen forest are Mersenne primes. The discount is valid for
the whole forest even when different branches meet at a vertex. -/
theorem root_bound {t : ℕ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (first : 2^(t+1)-1∈S) :
    ∃R⊆S, (∀q∈R,∃k : ℕ, q+1=2^k) ∧ 2^(t+1)-1∈R ∧
         mass S ≤ ∏q∈R,modified (2^t) q := by
  classical
  let T := 2^t
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have block := composite_fourth ht residue
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,modified T q :=  by
    apply path_bound g (modified T) S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact terminal (pr _ m).1.two_le
    · intro p m im; exact edge big block (pr p m).1 (pr p m).2.1 (pr (g p) im).1 (pr (g p) im).2.1 (hg p).1
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩

  refine ⟨R,rs,fun q m => shape m,mem_filter.mpr ⟨first,?_⟩,bound⟩
  intro m
  let v := 2^(t+1)-1
  have vp : 0 < (2:ℕ)^(t+1) := by positivity
  have e : v+1=2^(t+1) := by dsimp [v];omega
  have dvd : g v∣2^(t+1) := e ▸ (hg v).1
  exact (pr _ m).2.1 ((Nat.prime_dvd_prime_iff_eq (pr _ m).1 Nat.prime_two).mp ((pr _ m).1.dvd_of_dvd_pow dvd))

end OMA.QSquare

/- All other Mersenne roots have prime exponents in a sparse high tail. -/

namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem sep {R : Finset ℕ} (shape : ∀q∈R,∃k : ℕ,q+1=2^k)
    {p q : ℕ} (mp : p∈R) (mq : q∈R) (lt : p<q) : 2*p+1≤q := by
  obtain ⟨k,ek⟩ := shape p mp
  obtain ⟨j,ej⟩ := shape q mq
  have small : k<j := by
    by_contra! n
    have := Nat.pow_le_pow_right (by decide : 0<2) n
    omega
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
  rw [pow_succ] at le
  omega

private theorem prime_index {q k : ℕ} (shape : q+1=2^k) (pr : q.Prime) : k.Prime := by
  have eq : 2^k-1=q := by omega
  apply Nat.Prime.of_mersenne
  change (2^k-1).Prime
  rwa [eq]

theorem rest_bound {t : ℕ} {R S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (rs : R⊆S) (pr : ∀q∈S,q.Prime) (shapes : ∀q∈R,∃k : ℕ,q+1=2^k)
    (min : ∀q∈S,2^t<q) (off : 2^(t+3)-1∉S) :
    (∏q∈R.erase (2^(t+1)-1), B q) ≤
      (128*(2:ℚ)^t/(128*2^t-2))*(512*2^t/(512*2^t-4)) := by
  let U := R.erase (2^(t+1)-1)
  let tail := U.erase (2^(t+7)-1)
  let N := 2^(t+9)-1
  have hs : tail⊆R := (erase_subset ..).trans (erase_subset ..)
  have bigN : 4≤N := by
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤t+9 by omega)
    norm_num at pw
    dsimp [N];omega
  have index {q : ℕ} (m : q∈tail) : N≤q := by
    obtain ⟨other,inU⟩ := mem_erase.mp m
    obtain ⟨first,inR⟩ := mem_erase.mp inU
    obtain ⟨k,eq⟩ := shapes q inR
    have range : t<k := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      have := min q (rs inR)
      omega
    have kp := prime_index eq (pr q (rs inR))
    have kodd := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
    have k3 : ¬3∣k := fun dv => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three kp).mp dv
      omega
    have one : k≠t+1 := fun id => first (by rw [id] at eq;omega)
    have three : k≠t+3 := fun id => off ((show 2^(t+3)-1=q by rw [id] at eq;omega) ▸ rs inR)
    have seven : k≠t+7 := fun id => other (by rw [id] at eq;omega)
    have kk : t+9≤k := by omega
    have := Nat.pow_le_pow_right (by decide : 0<2) kk
    dsimp [N];omega
  have small := tail_bound tail.card tail N rfl bigN (fun _ h => index h)
    (fun _ m _ n lt => sep shapes (hs m) (hs n) lt)
  change (∏q∈tail,B q)≤((N:ℚ)+1)/(N-3) at small
  have nc (b : ℕ) : ((2^(t+b)-1 : ℕ):ℚ)=(2:ℚ)^t*2^b-1 := by
    have hk : 0<(2:ℕ)^(t+b) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast;rw [pow_add]
  have sc : (N:ℚ)=512*2^t-1 := by dsimp [N];rw [nc];norm_num;ring
  rw [sc] at small
  have sn : 512*(2:ℚ)^t-1+1=512*2^t := by ring
  have sd : 512*(2:ℚ)^t-1-3=512*2^t-4 := by ring
  rw [sn,sd] at small
  have h7 : B (2^(t+7)-1)=128*(2:ℚ)^t/(128*2^t-2) := by
    rw [B,nc];norm_num;ring
  have hh : 1≤B (2^(t+7)-1) := by
    apply le_trans _ (one_add_le_B _)
    · have v : 0≤1/((2^(t+7)-1:ℕ):ℚ) := by positivity
      linarith
    · have pw := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+7 by omega)
      norm_num at pw
      omega
  have nonneg : 0≤∏q∈tail,B q := by
    apply prod_nonneg
    intro p m
    have := index m
    have : (2:ℚ)≤p := by exact_mod_cast (show 2≤p by omega)
    unfold B
    apply div_nonneg <;> linarith
  have cut : (∏p∈U,B p)≤B (2^(t+7)-1)*(∏p∈tail,B p) := by
    by_cases m : 2^(t+7)-1∈U
    · exact le_of_eq (mul_prod_erase U B m).symm
    · dsimp [tail];rw [erase_eq_of_notMem m]
      change 0≤∏p∈U.erase (2^(t+7)-1),B p at nonneg
      rw [erase_eq_of_notMem m] at nonneg
      calc (∏p∈U,B p) = 1*(∏p∈U,B p) := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right hh nonneg
  apply cut.trans
  rw [←h7]
  exact mul_le_mul_of_nonneg_left small (by linarith)

end OMA.QSquare

/- The second Mersenne leaf of a square-index complement. -/
namespace OMA.QSquare
open Finset OMA.QIndex

theorem large_vertices {t : ℕ} {K : ℚ} {S : Finset ℕ} (far : 1024≤K)
    (pr : ∀p∈S,p.Prime)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : ∀p∈S,2^t<p := by
  let T : ℚ := 2^t
  have tp : 0<T := by dsimp [T];positivity
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0≤K*T+1 := by nlinarith only [mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  intro p m
  by_contra! no
  have small : (p:ℚ) ≤ T := by dsimp [T];exact_mod_cast no
  have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).pos
  have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
  simp only [mass,prod_singleton] at low
  have inv := one_div_le_one_div_of_le pp small
  have id : (T+1)/T=1+1/T := by field_simp
  linarith

theorem twin_leaves {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime ∧ 2^(t+3)-1∈S ∧ (2^(t+3)-1).Prime := by
  have even : Even t := ⟨t/2,by omega⟩
  obtain ⟨first,mp⟩ := tail_forces_leaf ht even (by linarith : 4≤K) pr child unique no3 bulk
  have min := large_vertices far (fun p m => (pr p m).1) bulk
  suffices second : 2^(t+3)-1∈S from ⟨first,mp,second,(pr _ second).1⟩
  by_contra none
  obtain ⟨R,sub,shape,mem,upper⟩ := root_bound ht residue pr child unique no3 first
  let T : ℕ := 2^t
  let M : ℕ := 2^(t+1)-1
  have massM : modified T M = 2*(T:ℚ)/(2*T-2)-1/(32*T) := by
    have largeT : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
    have natM : M=2*T-1 := by dsimp [M,T];rw [pow_succ,mul_comm]
    have on : M∈initialNodes T := by simp [initialNodes,natM]
    have ratM : (M:ℚ)=2*T-1 := by rw [natM,Nat.cast_sub (by omega)];push_cast;ring
    rw [modified,if_pos on,B,ratM,discount]
    ring
  change mass S ≤ ∏q∈R,modified T q at upper
  have weigh := (mul_prod_erase R (modified T) mem).symm
  rw [weigh] at upper
  have posM : 0≤ modified T M := by
    have two : 2≤M := (pr M first).1.two_le
    have w := terminal (T:=T) two
    have v : 0≤1/(M:ℚ) := by positivity
    linarith
  have pos {q : ℕ} (m : q∈R.erase M) : 0≤ modified T q := by
    have w := terminal (T:=T) (pr q (sub (mem_of_mem_erase m))).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have basic := prod_le_prod (fun q h => pos h) (fun q _ => mod_le T q)
  have rest := rest_bound ht residue sub (fun p m => (pr p m).1) shape min none
  have up := upper.trans (mul_le_mul_of_nonneg_left (basic.trans rest) posM)
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [TK] at up
  change mass S≤ modified T M*(128*(T:ℚ)/(128*T-2)*(512*T/(512*T-4))) at up
  rw [massM,←mul_assoc] at up
  have tbound : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := up.trans_lt (final_window tbound far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare

/- A root estimate for any potential satisfying the path inequalities. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem root_function {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (f : ℕ→ℚ) (stop : ∀p∈S,1+1/(p:ℚ)≤f p)
    (step : ∀p∈S,∀q∈S,q∣p+1 → (1+1/(q:ℚ))*f p≤f q) :
    ∃R⊆S, (∀q∈R,∃k : ℕ, q+1=2^k) ∧ (∀j,2^j-1∈S → 2^j-1∈R) ∧
      mass S ≤ ∏q∈R,f q := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,f q :=  by
    apply path_bound g f S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact stop p m
    · intro p m im; exact step p m (g p) im (hg p).1
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩

  refine ⟨R,rs,fun q m => shape m,?_,bound⟩
  intro j first
  refine mem_filter.mpr ⟨first,?_⟩
  intro m
  let v := 2^(j)-1
  have vp : 0 < (2:ℕ)^(j) := by positivity
  have e : v+1=2^(j) := by dsimp [v];omega
  have dvd : g v∣2^(j) := e ▸ (hg v).1
  exact (pr _ m).2.1 ((Nat.prime_dvd_prime_iff_eq (pr _ m).1 Nat.prime_two).mp ((pr _ m).1.dvd_of_dvd_pow dvd))

end OMA.QSquare

/- Joint savings at the two forced roots when 4T-3 is absent. -/
namespace OMA.QSquare
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def saving (T q : ℕ) : ℚ :=
  if q=2*T-1 then 1/(4*(T:ℚ)) else if q=8*T-1 ∨ q=16*T-3 then 1/(32*(T:ℚ)) else 0

def adjusted (T q : ℕ) : ℚ := B q-saving T q

theorem blocked_next {t : ℕ} (ht : 16≤t) (residue : t%12=4) : ¬(32*2^t-7:ℕ).Prime := by
  have split : t=4*(t/4) := by omega
  have pc : 2^t ≡ 1 [MOD 5] := by
    conv_lhs => rw [split,pow_mul]
    simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow (t/4)
  have eq := (show 7 ≡ 32*1 [MOD 5] by decide).trans (pc.symm.mul_left 32)
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at lo
  have d := (Nat.modEq_iff_dvd' (show 7≤32*2^t by omega)).mp eq
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) h).mp d
  omega

private theorem save_nonneg (T q : ℕ) : 0 ≤ saving T q := by
  unfold saving
  split <;> positivity

private theorem save_room {T q : ℕ} (big : 16≤T) (q2 : 2≤q) : saving T q ≤ 1/(2*(q:ℚ)) := by
  have pos : (0:ℚ)<2*q := by exact_mod_cast (show 0<2*q by omega)
  unfold saving
  split
  · rename_i eq
    apply one_div_le_one_div_of_le pos
    exact_mod_cast (show 2*q≤4*T by omega)
  · split
    · rename_i eq
      apply one_div_le_one_div_of_le pos
      exact_mod_cast (show 2*q≤32*T by omega)
    · positivity

private theorem save_step {T p q : ℕ} (big : 16≤T) (pp : p.Prime) (miss : p≠4*T-3)
    (block : ¬(32*T-7).Prime) (eq : p+1=2*q) : saving T q≤ saving T p := by
  by_cases one : q=2*T-1
  · exact (miss (by omega)).elim
  by_cases two : q=8*T-1
  · have poff : p≠2*T-1 := by omega
    have next : p=16*T-3 := by omega
    rw [saving,if_neg one,if_pos (Or.inl two),saving,if_neg poff,if_pos (Or.inr next)]
  by_cases three : q=16*T-3
  · have e : p=32*T-7 := by omega
    exact (block (e ▸ pp)).elim
  · have zero : saving T q=0 := by simp [saving,one,two,three]
    rw [zero]; exact save_nonneg T p

theorem adjusted_le (T q : ℕ) : adjusted T q≤B q := sub_le_self _ (save_nonneg T q)

theorem adjusted_terminal {T q : ℕ} (big : 16≤T) (q2 : 2≤q) : 1+1/(q:ℚ)≤adjusted T q := by
  unfold adjusted
  linarith [save_room big q2,room_at_leaf q2]

theorem adjusted_edge {T p q : ℕ} (big : 16≤T) (block : ¬(32*T-7).Prime)
    (pp : p.Prime) (p2 : p≠2) (pq : q.Prime) (q2 : q≠2) (dv : q∣p+1) (miss : p≠4*T-3) :
    (1+1/(q:ℚ))*adjusted T p ≤ adjusted T q := by
  have lo : 0≤1+1/(q:ℚ) := by positivity
  rcases height_options pp p2 pq q2 dv with minimal|height
  · have old := B_step pq.two_le (two_mul_le pq q2 pp p2 dv)
    change (1+1/(q:ℚ))*B p≤B q at old
    have rule := save_step big pp miss block minimal
    have rest : saving T p ≤ (1+1/(q:ℚ))*saving T p := by
      calc saving T p = 1*saving T p := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0:ℚ)≤1/q by positivity]) (save_nonneg T p)
    unfold adjusted
    rw [mul_sub];linarith
  · have orig := room_on_edge pq.two_le height
    have d := save_room big pq.two_le
    have small := mul_le_mul_of_nonneg_left (adjusted_le T p) lo
    rw [show adjusted T q=B q-saving T q from rfl]
    linarith

end OMA.QSquare

/- Quantitative deficit when the parent 4T-3 is absent. -/

namespace OMA.QSquare

/-- If the leaf of exponent t+3 is absent, the maximal product allowed by the
four-node saving and by all remaining roots is below the specified mass. -/
theorem missing_parent_window {T K : ℚ} (big : 1024≤T) (far : 1024≤K) :
    (2*T/(2*T-2)-1/(4*T))*(8*T/(8*T-2)-1/(32*T))*(128*T/(128*T-2))*(512*T/(512*T-4)) <
      K*(T+1)/(K*T+1) := by
  let x := T-1024
  let y := K-1024
  have hx : 0≤x := by dsimp [x];linarith
  have hy : 0≤y := by dsimp [y];linarith
  have tx : T=x+1024 := by dsimp [x];ring
  have ky : K=y+1024 := by dsimp [y];ring
  have pos1 : 0<2*T-2 := by linarith
  have pos8 : 0<8*T-2 := by linarith
  have pos2 : 0<128*T-2 := by linarith
  have pos3 : 0<512*T-4 := by linarith
  have posT : 0<T := by linarith
  have posK : 0<K := by linarith
  have pos4 : 0<K*T+1 := by positivity
  rw [div_sub_div (2*T) 1 pos1.ne' (show (4*T:ℚ)≠0 by positivity),
    div_sub_div (8*T) 1 pos8.ne' (show (32*T:ℚ)≠0 by positivity),
    div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) pos4]
  apply sub_pos.mp
  rw [tx,ky]
  ring_nf
  positivity

end OMA.QSquare

/- The first larger prime linked to M=2^(t+1)-1 must be 2M-1. -/
namespace OMA.QSquare
open Finset OMA.QIndex

theorem first_parent {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    4*2^t-3∈S ∧ (4*2^t-3).Prime := by
  obtain ⟨mf,_,ms,_⟩ := twin_leaves ht residue far pr child unique no3 bulk
  suffices m : 4*2^t-3∈S from ⟨m,(pr _ m).1⟩
  by_contra absent
  let T := (2:ℕ)^t
  let M := 2^(t+1)-1
  let P := 2^(t+3)-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have em : M=2*T-1 := by dsimp [M,T]; rw [pow_add];norm_num;omega
  have ep : P=8*T-1 := by dsimp [P,T]; rw [pow_add];norm_num;omega
  have neq : M≠P := by omega
  have block := blocked_next ht residue
  obtain ⟨R,rs,shape,root,up⟩ := root_function pr child unique no3 (adjusted T)
    (fun q m => adjusted_terminal big (pr q m).1.two_le)
    (fun p m q v d => adjusted_edge big block (pr p m).1 (pr p m).2.1 (pr q v).1 (pr q v).2.1 d
      (fun e => absent (e ▸ m)))
  have mh : M∈R := root (t+1) mf
  have ph : P∈R := root (t+3) ms
  have mr : M∈R.erase P := mem_erase.mpr ⟨neq,mh⟩
  rw [←mul_prod_erase R (adjusted T) ph,←mul_prod_erase (R.erase P) (adjusted T) mr] at up
  have positive {q : ℕ} (m : q∈R) : 0≤adjusted T q := by
    have w := adjusted_terminal big (pr q (rs m)).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have cut := prod_le_prod (s:=(R.erase P).erase M)
    (fun q h => positive (mem_of_mem_erase (mem_of_mem_erase h))) (fun q _ => adjusted_le T q)
  have es : R.erase P⊆S.erase P := fun q h => mem_erase.mpr ⟨(mem_erase.mp h).1,rs (mem_of_mem_erase h)⟩
  have min := large_vertices far (fun q m => (pr q m).1) bulk
  have tail := rest_bound ht residue es (fun q m => (pr q (mem_of_mem_erase m)).1)
    (fun q m => shape q (mem_of_mem_erase m)) (fun q m => min q (mem_of_mem_erase m)) (notMem_erase _ _)
  have all := up.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cut.trans tail) (positive mh)) (positive ph))
  have ratM : (M:ℚ)=2*T-1 := by rw [em,Nat.cast_sub (by omega)];push_cast;ring
  have ratP : (P:ℚ)=8*T-1 := by rw [ep,Nat.cast_sub (by omega)];push_cast;ring
  have am : adjusted T M=2*(T:ℚ)/(2*T-2)-1/(4*T) := by
    rw [adjusted,saving,if_pos em,B,ratM]
    ring
  have ap : adjusted T P=8*(T:ℚ)/(8*T-2)-1/(32*T) := by
    rw [adjusted,saving,if_neg (show P≠2*T-1 by omega),if_pos (Or.inl ep),B,ratP];ring
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [ap,am,TK] at all
  have re : ∀x y z w : ℚ,y*(x*(z*w))=x*y*z*w := by intros;ring
  rw [re] at all
  have largeT : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := all.trans_lt (missing_parent_window largeT far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare

/- The four smallest candidate terms already exceed the exact mass. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private lemma sum_below (S : Finset ℕ) :
    1+(∑p∈S,1/(p:ℚ))≤ mass S := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | insert p S off ih =>
    rw [sum_insert off]
    have cur : 0≤1/(p:ℚ) := by positivity
    have sumpos : 0≤∑q∈S,1/(q:ℚ) := sum_nonneg fun _ _ => by positivity
    have prod := mul_le_mul_of_nonneg_left ih (by linarith : 0≤1+1/(p:ℚ))
    change _ ≤ (∏q∈insert p S,(1+1/(q:ℚ)))
    rw [prod_insert off]
    nlinarith only [prod,mul_nonneg cur sumpos]

theorem missing_second_parent {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (far : 1024≤K)
    (first : 2^(t+1)-1∈S) (par : 4*2^t-3∈S) (twin : 2^(t+3)-1∈S)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : 8*2^t-7∉S := by
  intro next
  let T := 2^t
  let a := 2*T-1
  let b := 4*T-3
  let c := 8*T-7
  let d := 8*T-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have ma : a∈S := by dsimp [a,T];simpa only [pow_add,show (2:ℕ)^1=2 by decide,mul_comm 2] using first
  have md : d∈S := by dsimp [d,T];simpa only [pow_add,show (2:ℕ)^3=8 by decide,mul_comm 8] using twin
  let C : Finset ℕ := {a,b,c,d}
  have sub : C⊆S := by
    intro p pm
    simp only [C,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl <;> assumption
  have low := (sum_below C).trans (mass_mono sub)
  have ab : a<b := by dsimp [a,b];omega
  have bc : b<c := by dsimp [b,c];omega
  have cd : c<d := by dsimp [c,d];omega
  have ha : a∉({b,c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hb : b∉({c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hc : c∉({d} : Finset ℕ) := by simp only [mem_singleton];omega
  simp only [C,sum_insert ha,sum_insert hb,sum_insert hc,sum_singleton] at low
  have posA : (0:ℚ)<a := by exact_mod_cast (show 0<a by dsimp[a];omega)
  have posB : (0:ℚ)<b := by exact_mod_cast (show 0<b by dsimp[b];omega)
  have posC : (0:ℚ)<c := by exact_mod_cast (show 0<c by dsimp[c];omega)
  have posD : (0:ℚ)<d := by exact_mod_cast (show 0<d by dsimp[d];omega)
  have ua : (1:ℚ)/(2*T)≤1/a := one_div_le_one_div_of_le posA (by exact_mod_cast (show a≤2*T by dsimp[a];omega))
  have ub : (1:ℚ)/(4*T)≤1/b := one_div_le_one_div_of_le posB (by exact_mod_cast (show b≤4*T by dsimp[b];omega))
  have uc : (1:ℚ)/(8*T)≤1/c := one_div_le_one_div_of_le posC (by exact_mod_cast (show c≤8*T by dsimp[c];omega))
  have ud : (1:ℚ)/(8*T)≤1/d := one_div_le_one_div_of_le posD (by exact_mod_cast (show d≤8*T by dsimp[d];omega))
  have posT : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have sum : 1/(2*(T:ℚ))+1/(4*T)+1/(8*T)+1/(8*T)=1/T := by field_simp;ring
  have wide : 1+1/(T:ℚ)≤ mass S := by linarith only [low,ua,ub,uc,ud,sum]
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) posT.le) (by norm_num)
  have bad := mul_le_mul_of_nonneg_left wide scale.le
  have one : (K*(T:ℚ)+1)*(1+1/T)=K*(T+1)+(1+1/T) := by field_simp
  rw [one,bulk] at bad
  nlinarith only [bad,one_div_pos.mpr posT]

end OMA.QSquare

/- Consequences of simultaneous primality for the square index modulo thirty. -/
namespace OMA.QSquare

theorem mod_thirty {p : ℕ} (min : 5<p) (prime : p.Prime) (rem3 : p%3=2)
    (first : (8*p+1).Prime) (third : (8*p+3).Prime) (parent : (4*2^(8*p)-3 : ℕ).Prime) :
    p%30=11 := by
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have five {n : ℕ} (pr : n.Prime) (less : 5<n) : ¬5∣n := fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp dv
    omega
  have a := five prime min
  have c := five first (by omega)
  have d := five third (by omega)
  have two : p%5≠2 := by
    intro mod5
    have split : 8*p=10*((8*p)/10)+6 := by omega
    have power : 2^(8*p) ≡ 9 [MOD 11] := by
      conv_lhs => rw [split,pow_add,pow_mul]
      have step := ((show 2^10 ≡ 1 [MOD 11] by decide).pow ((8*p)/10)).mul_right (2^6)
      simpa only [one_pow,one_mul] using step.trans (by simpa only [one_pow,one_mul] using (show 2^6 ≡ 9 [MOD 11] by decide))
    have cong := (show 3≡4*9 [MOD 11] by decide).trans (power.symm.mul_left 4)
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*p by omega)
    norm_num at low
    have dv := (Nat.modEq_iff_dvd' (show 3≤4*2^(8*p) by omega)).mp cong
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) parent).mp dv
    omega
  have z : p%5≠0 := fun m => a (Nat.dvd_of_mod_eq_zero m)
  have three : p%5≠3 := fun m => c ⟨8*(p/5)+5,by omega⟩
  have four : p%5≠4 := fun m => d ⟨8*(p/5)+7,by omega⟩
  have rem5 : p%5=1 := by omega
  have table : ∀r : Fin 30,r.val%2=1 → r.val%3=2 → r.val%5=1 → r.val=11 := by decide +kernel
  let r : Fin 30 := ⟨p%30,Nat.mod_lt _ (by decide)⟩
  apply table r
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 2∣30)] using odd
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 3∣30)] using rem3
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 5∣30)] using rem5

end OMA.QSquare

/- Lift the twin Mersenne leaves from a dyadic forest to the normalized
source of a prime-square index. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq



theorem pure_data {u d F : ℕ} {S : Finset ℕ} (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) ∧
    ((2:ℚ)^(8*u-8*d)*2^(8*d)+1)*mass S=2^(8*u-8*d)*(2^(8*d)+1) := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  refine ⟨child,unique,no3,?_⟩
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QSquare

/- The forced prime vertices and the missing second parent in the whole
denominator of the square-index source. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem source_cap {X : Finset ℕ} {D N : ℕ} (pr : ∀q∈X,q.Prime ∧ q≠2)
    (positive : 0<D) (bal : D*(∏q∈X,(q+1))=N*(∏q∈X,q)) {p : ℕ} (m : p∈X) : p≤D := by
  let x := X.max' ⟨p,m⟩
  have mx : x∈X := max'_mem _ _
  have xp := (pr x mx).1
  have hit : x∣D*(∏q∈X,(q+1)) := by
    rw [bal]
    exact (dvd_prod_of_mem (fun a : ℕ => a) mx).mul_left N
  rcases xp.dvd_mul.mp hit with seed|link
  · exact (le_max' _ p m).trans (Nat.le_of_dvd positive seed)
  · obtain ⟨q,mq,dv⟩ := xp.prime.exists_mem_finset_dvd link
    have large := two_mul_le xp (pr x mx).2 (pr q mq).1 (pr q mq).2 dv
    have small : q≤x := le_max' _ q mq
    have xpos := xp.two_le
    omega

theorem square_path {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (min : 5<p) (prime : p.Prime)
    (residue : p%3=2) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    p%30=11 ∧ (8*p+1).Prime ∧ (8*p+3).Prime ∧
    2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime ∧ 2^(8*p+3)-1∈R ∧ (2^(8*p+3)-1).Prime ∧
    4*2^(8*p)-3∈R ∧ (4*2^(8*p)-3).Prime ∧ 8*2^(8*p)-7∉R := by
  have p2 : 2≤p := by omega
  let d := p
  let u := p^2
  have du : d∣u := dvd_pow_self _ (by decide : 2≠0)
  have grow : p+2≤p^2 := by nlinarith [Nat.mul_le_mul p2 p2]
  have proper : d<u := by dsimp [d,u];omega
  have d2 : 2≤d := p2
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 : h=1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<G)
    simpa only [whole,mul_one] using gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  have gap : 10≤8*u-8*d := by dsimp [u,d];omega
  let S := R\X
  have sp : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠3 := fun q m => pr q (mem_sdiff.mp m).1
  obtain ⟨child,unique,no3,bulk⟩ := pure_data proper sp seed cy
  have largeD : 16≤8*d := by omega
  have modD : (8*d)%12=4 := by dsimp [d];omega
  have far : (1024:ℚ)≤2^(8*u-8*d) := pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) gap
  obtain ⟨ma,pa,mb,pb⟩ := twin_leaves largeD modD far sp child unique no3 bulk
  obtain ⟨mh,ph⟩ := first_parent largeD modD far sp child unique no3 bulk
  have noC := missing_second_parent largeD far ma mh mb bulk
  have ia := Nat.Prime.of_mersenne pa
  have ib := Nat.Prime.of_mersenne pb
  have modp := mod_thirty min prime residue ia ib ph
  refine ⟨modp,ia,ib,(mem_sdiff.mp ma).1,pa,(mem_sdiff.mp mb).1,pb,(mem_sdiff.mp mh).1,ph,?_⟩
  intro bad
  change 8*2^(8*d)-7∈R at bad
  by_cases before : 8*2^(8*d)-7∈X
  · have seedD : 257*part d=2^(8*d)+1 := by rw [pw];exact part_eq od
    have width := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*d by omega)
    norm_num at width
    have cap := source_cap (fun q m => ⟨(pr q (sub m)).1,(pr q (sub m)).2.1⟩)
      (show 0<part d by omega) bx before
    omega
  · exact noC (mem_sdiff.mpr ⟨bad,before⟩)

end OMA.QSquare

/- A bounded coefficient in c*256^p ≡ h modulo a vertex precludes
that vertex from dividing the square-index seed. -/
namespace OMA.QSquare
open Finset OMA.QIndex



end OMA.QSquare



namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare

theorem one_mod_three {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (no3 : ∀p∈S,¬3∣p+1) {p : ℕ} (m : p∈S) : p%3=1 := by
  have a : ¬3∣p := fun d => (pr p m).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p m).1).mp d).symm
  have b := no3 p m
  omega

theorem heights {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pc : p%3=1) (pq : q.Prime)
    (q2 : q≠2) (qc : q%3=1) (edge : q∣p+1) :
    p+1=2*q ∨ p+1=8*q ∨ 14*q≤p+1 := by
  obtain ⟨s,e⟩ := edge
  have even : Even (q*s) := by rw [←e];exact (pp.odd_of_ne_two p2).add_one
  have odd := pq.odd_of_ne_two q2
  have esm := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩;obtain ⟨w,hw⟩ := odd;omega)
  have eq3 := congrArg (fun v : ℕ => v%3) e
  change (p+1)%3=(q*s)%3 at eq3
  rw [Nat.add_mod,Nat.mul_mod,pc,qc] at eq3
  have smod : s%3=2 := by simpa using eq3.symm
  obtain ⟨k,ek⟩ := esm
  rcases (show s=2 ∨ s=8 ∨ 14 ≤ s by omega) with e2|e8|eh
  · left;rw [e,e2,mul_comm]
  · right;left;rw [e,e8,mul_comm]
  · right;right;rw [e,mul_comm 14 q];exact Nat.mul_le_mul_left q eh

theorem no_large_doubling {t : ℕ} (low : 16≤t) (residue : t%12=4) :
    ¬(64*2^t-51 : ℕ).Prime ∧ ¬(128*2^t-25 : ℕ).Prime := by
  have split : t=3*(t/3)+1 := by omega
  have value : 2^t ≡ 2 [MOD 7] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul,pow_one] using ((show 2^3 ≡ 1 [MOD 7] by decide).pow (t/3)).mul_right 2
  have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at lb
  have reject {n m : ℕ} (num : m≡n*2 [MOD 7]) (nn : m≤n*2^t) (large : 7<n*2^t-m) :
      ¬(n*2^t-m).Prime := by
    have d := (Nat.modEq_iff_dvd' nn).mp (num.trans (value.symm.mul_left n))
    intro prime
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) prime).mp d
    omega
  exact ⟨reject (by decide) (by omega) (by omega),reject (by decide) (by omega) (by omega)⟩

theorem height_room {p q k : ℕ} (pq : 2≤q) (pp : 2≤p) (kk : 2≤k) (high : k*q≤p+1) :
    (1+1/(q:ℚ))*B p + ((k:ℚ)-2)/(k*q) ≤ B q := by
  have qr : (2:ℚ)≤q := by exact_mod_cast pq
  have pr : (2:ℚ)≤p := by exact_mod_cast pp
  have kr : (2:ℚ)≤k := by exact_mod_cast kk
  have hr : (k:ℚ)*q≤p+1 := by exact_mod_cast high
  have qpos : (0:ℚ)<q := by linarith
  have kpos : (0:ℚ)<k := by linarith
  have qd : (0:ℚ)<q-1 := by linarith
  have pd : (0:ℚ)<p-1 := by linarith
  have ident : 1+1/(q:ℚ)=(q+1)/q := by field_simp
  rw [ident,B,B,div_mul_div_comm,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) qd]
  let x : ℚ := (p:ℚ)+1-k*q
  let y : ℚ := (q:ℚ)-2
  let z : ℚ := (k:ℚ)-2
  have xn : 0≤x := by dsimp [x];linarith
  have yn : 0≤y := by dsimp [y];linarith
  have zn : 0≤z := by dsimp [z];linarith
  have px : (p:ℚ)=k*q-1+x := by dsimp [x];ring
  have qy : (q:ℚ)=y+2 := by dsimp [y];ring
  have kz : (k:ℚ)=z+2 := by dsimp [z];ring
  apply sub_nonneg.mp
  rw [px,qy,kz]
  ring_nf
  positivity

theorem stop_room {q : ℕ} (pq : 2≤q) : 1+1/(q:ℚ)+1/q ≤ B q := by
  have h : (2:ℚ)≤q := by exact_mod_cast pq
  have p : (0:ℚ)<q := by linarith
  have d : (0:ℚ)<q-1 := by linarith
  unfold B
  field_simp
  nlinarith

end OMA.QSquare.OddSteps

/- A path estimate for the two smallest leaves; weights are expressed as
multiples of the common reciprocal source height. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare

def deduction (T r : ℕ) : ℚ :=
  if r=2*T-1 ∨ r=4*T-3 then 27/128
  else if r=8*T-1 ∨ r=16*T-3 then 3/56
  else if r=32*T-25 then 3/128 else 0

def reduced (T r : ℕ) : ℚ := B r-deduction T r/T

theorem rows {T : ℕ} (big : 16≤T) :
    deduction T (2*T-1)=27/128 ∧ deduction T (4*T-3)=27/128 ∧
    deduction T (8*T-1)=3/56 ∧ deduction T (16*T-3)=3/56 ∧
    deduction T (32*T-25)=3/128 := by
  refine ⟨by simp [deduction],by simp [deduction],?_,?_,?_⟩ <;>
    unfold deduction <;> split_ifs <;> first | rfl | omega

private theorem deduction_pos (T r : ℕ) : 0≤deduction T r := by
  unfold deduction
  split_ifs <;> norm_num

theorem reduced_le (T r : ℕ) : reduced T r≤B r := sub_le_self _ (div_nonneg (deduction_pos T r) (by positivity))

private theorem rate {T q : ℕ} {c l h : ℚ} (hT : 0<(T:ℚ)) (hq : 0<(q:ℚ)) (positive : 0≤c)
    (bound : (q:ℚ)≤l*T) (enough : c*l≤h) : c/T≤h/q := by
  rw [div_le_div_iff₀ hT hq]
  have cost := mul_le_mul_of_nonneg_left bound positive
  have allowed := mul_le_mul_of_nonneg_right enough hT.le
  linarith only [cost,allowed,mul_assoc c l (T:ℚ)]

theorem terminal {T r : ℕ} (big : 16≤T) (p : 2≤r) : 1+1/(r:ℚ) ≤ reduced T r := by
  have ht : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have hr : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have height (k : ℕ) (h : r≤k*T) : (r:ℚ)≤k*T := by exact_mod_cast h
  have h : deduction T r/T ≤ (1:ℚ)/r := by
    unfold deduction
    split
    · exact rate ht hr (by norm_num) (height 4 (by omega)) (by norm_num)
    · split
      · exact rate ht hr (by norm_num) (height 16 (by omega)) (by norm_num)
      · split
        · exact rate ht hr (by norm_num) (height 32 (by omega)) (by norm_num)
        · rw [zero_div];positivity
  unfold reduced
  linarith [stop_room p]

theorem edge {T p q : ℕ} (big : 16≤T) (pp : p.Prime) (p2 : p≠2) (pc : p%3=1)
    (pq : q.Prime) (q2 : q≠2) (qc : q%3=1) (dv : q∣p+1) (off : p≠8*T-7)
    (stopE : ¬(64*T-51).Prime) (stopD2 : ¬(32*T-7).Prime) (stopD8 : ¬(128*T-25).Prime) :
    (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
  have ht : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have qr : (0:ℚ)<q := by exact_mod_cast pq.pos
  have non := deduction_pos T p
  have n : 0≤deduction T p/(T:ℚ) := div_nonneg non ht.le
  have one : 1≤1+1/(q:ℚ) := by linarith [show (0:ℚ)≤1/q by positivity]
  have propagate : deduction T p/T ≤ (1+1/(q:ℚ))*(deduction T p/T) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one n
  have pay {h : ℚ} (gain : (1+1/(q:ℚ))*B p+h/q ≤ B q)
      (bill : (deduction T q-deduction T p)/T ≤ h/q) :
      (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
    unfold reduced
    rw [mul_sub]
    rw [sub_div] at bill
    linarith only [gain,bill,propagate]
  have base := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_step pq.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le pq q2 pp p2 dv)
  change (1+1/(q:ℚ))*B p≤B q at base
  have carry (go : deduction T q≤deduction T p) :
      (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
    apply pay (h:=0) (by simpa only [zero_div,add_zero] using base)
    rw [zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr go) ht.le
  have g8 (height : 8*q≤p+1) : (1+1/(q:ℚ))*B p+(3/4:ℚ)/q ≤ B q := by
    have z := height_room pq.two_le pp.two_le (by decide : 2≤8) height
    simp only [Nat.cast_ofNat] at z
    rwa [show ((8:ℚ)-2)/(8*q)=(3/4)/q by field_simp;ring] at z
  have g14 (height : 14*q≤p+1) : (1+1/(q:ℚ))*B p+(6/7:ℚ)/q ≤ B q := by
    have z := height_room pq.two_le pp.two_le (by decide : 2≤14) height
    simp only [Nat.cast_ofNat] at z
    rwa [show ((14:ℚ)-2)/(14*q)=(6/7)/q by field_simp;ring] at z
  have height (k : ℕ) (h : q≤k*T) : (q:ℚ)≤k*T := by exact_mod_cast h
  have spend {c l h : ℚ} (row : deduction T q=c) (cn : 0≤c) (size : (q:ℚ)≤l*T) (cost : c*l≤h)
      (gain : (1+1/(q:ℚ))*B p+h/q≤B q) : (1+1/(q:ℚ))*reduced T p≤reduced T q := by
    apply pay gain
    apply le_trans _ (rate ht qr cn size cost)
    rw [row]
    exact div_le_div_of_nonneg_right (sub_le_self _ non) ht.le
  obtain ⟨ra,rb,rc,rd,re⟩ := rows big
  have cases := heights pp p2 pc pq q2 qc dv
  by_cases a : q=2*T-1
  · rw [←a] at ra
    rcases cases with twice|eight|fourteen
    · have ep : p=4*T-3 := by omega
      exact carry (by rw [ra,ep,rb])
    · exact spend ra (by norm_num) (height 2 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend ra (by norm_num) (height 2 (by omega)) (by norm_num) (g14 fourteen)
  by_cases b : q=4*T-3
  · rw [←b] at rb
    rcases cases with twice|eight|fourteen
    · exact (off (by omega)).elim
    · have ep : p=32*T-25 := by omega
      apply pay (g8 (by omega))
      rw [rb,ep,re]
      exact rate ht qr (by norm_num) (height 4 (by omega)) (by norm_num)
    · exact spend rb (by norm_num) (height 4 (by omega)) (by norm_num) (g14 fourteen)
  by_cases c : q=8*T-1
  · rw [←c] at rc
    rcases cases with twice|eight|fourteen
    · have ep : p=16*T-3 := by omega
      exact carry (by rw [rc,ep,rd])
    · exact spend rc (by norm_num) (height 8 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend rc (by norm_num) (height 8 (by omega)) (by norm_num) (g14 fourteen)
  by_cases d : q=16*T-3
  · rw [←d] at rd
    rcases cases with twice|eight|fourteen
    · exact (stopD2 ((show p=32*T-7 by omega) ▸ pp)).elim
    · exact (stopD8 ((show p=128*T-25 by omega) ▸ pp)).elim
    · exact spend rd (by norm_num) (height 16 (by omega)) (by norm_num) (g14 fourteen)
  by_cases e : q=32*T-25
  · rw [←e] at re
    rcases cases with twice|eight|fourteen
    · exact (stopE ((show p=64*T-51 by omega) ▸ pp)).elim
    · exact spend re (by norm_num) (height 32 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend re (by norm_num) (height 32 (by omega)) (by norm_num) (g14 fourteen)
  apply carry
  simpa [deduction,a,b,c,d,e] using non

end OMA.QSquare.OddSteps

/- All Mersenne roots after the two forced ones have exponent at least t+9.
In particular the potential root at t+7 is eliminated modulo five. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem roots_from_nine {t : ℕ} {L : Finset ℕ} (ht : 16≤t) (r12 : t%12=4) (r5 : t%5=3)
    (pr : ∀q∈L,q.Prime) (shapes : ∀q∈L,∃k : ℕ,q+1=2^k) (min : ∀q∈L,2^t<q)
    (off1 : 2^(t+1)-1∉L) (off3 : 2^(t+3)-1∉L) :
    (∏q∈L,B q)≤512*(2:ℚ)^t/(512*2^t-4) := by
  let N := 2^(t+9)-1
  have bigN : 4≤N := by
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤t+9 by omega)
    norm_num at v
    dsimp [N];omega
  have index {q : ℕ} (m : q∈L) : N≤q := by
    obtain ⟨k,eq⟩ := shapes q m
    have range : t<k := by
      by_contra! n
      have v := Nat.pow_le_pow_right (by decide : 0<2) n
      have w := min q m
      omega
    have kp : k.Prime := by
      apply Nat.Prime.of_mersenne
      change (2^k-1).Prime
      rw [show 2^k-1=q by omega]
      exact pr q m
    have ko := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
    have k3 : ¬3∣k := fun d => by
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three kp).mp d
      omega
    have k5 : ¬5∣k := fun d => by
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) kp).mp d
      omega
    have one : k≠t+1 := fun e => off1 ((show 2^(t+1)-1=q by rw [e] at eq;omega) ▸ m)
    have three : k≠t+3 := fun e => off3 ((show 2^(t+3)-1=q by rw [e] at eq;omega) ▸ m)
    have seven : k≠t+7 := fun e => k5 (by omega)
    have kk : t+9≤k := by omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) kk
    dsimp [N];omega
  have sep (q : ℕ) (mq : q∈L) (p : ℕ) (mp : p∈L) (lt : q<p) : 2*q+1≤p := by
    obtain ⟨k,eq⟩ := shapes q mq
    obtain ⟨j,ep⟩ := shapes p mp
    have kj : k<j := by
      by_contra! no
      have v := Nat.pow_le_pow_right (by decide : 0<2) no
      omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
    rw [pow_succ] at v;omega
  have ub := tail_bound L.card L N rfl bigN (fun _ m => index m) sep
  change (∏q∈L,B q)≤((N:ℚ)+1)/(N-3) at ub
  have nc : (N:ℚ)=512*2^t-1 := by
    dsimp [N]
    have pos : 0 < (2:ℕ)^(t+9) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast;rw [pow_add];norm_num;ring
  rwa [nc,show 512*(2:ℚ)^t-1+1=512*2^t by ring,show 512*(2:ℚ)^t-1-3=512*2^t-4 by ring] at ub

end OMA.QSquare.OddSteps

/- Rational comparison for the two forced Mersenne paths and all remaining roots. -/

namespace OMA.QSquare.OddSteps

theorem final_mass_bound {T K : ℚ} (ht : 1024 ≤ T) (hk : 1024 ≤ K) :
    (2*T/(2*T-2) - 27/(128*T)) * (8*T/(8*T-2) - 3/(56*T)) *
      (512*T/(512*T-4)) < K*(T+1)/(K*T+1) := by
  have d1 : 0 < 2*T-2 := by linarith
  have d2 : 0 < 8*T-2 := by linarith
  have d3 : 0 < 512*T-4 := by linarith
  have t0 : 0 < T := by linarith
  have k0 : 0 < K := by linarith
  rw [div_sub_div _ _ d1.ne' (by positivity : 128*T ≠ 0),
      div_sub_div _ _ d2.ne' (by positivity : 56*T ≠ 0),
      div_mul_div_comm, div_mul_div_comm]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_pos.mp
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hk
  ring_nf
  positivity

end OMA.QSquare.OddSteps

/- The pure complementary forest has insufficient mass for a square index. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QIndex OMA.QSquare

theorem no_square_forest {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (r12 : t%12=4)
    (r5 : t%5=3) (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : False := by
  obtain ⟨ma,_,mc,_⟩ := twin_leaves ht r12 far pr child unique no3 bulk
  obtain ⟨mb,_⟩ := first_parent ht r12 far pr child unique no3 bulk
  let T : ℕ := 2^t
  let A := 2^(t+1)-1
  let C := 2^(t+3)-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have ea : A=2*T-1 := by dsimp [A,T];rw [pow_add];norm_num;omega
  have ec : C=8*T-1 := by dsimp [C,T];rw [pow_add];norm_num;omega
  have ne : A≠C := by omega
  have off : 8*T-7∉S := missing_second_parent ht far ma mb mc bulk
  have d2 := blocked_next ht r12
  obtain ⟨e2,d8⟩ := no_large_doubling ht r12
  have step : ∀p∈S,∀q∈S,q∣p+1 → (1+1/(q:ℚ))*reduced T p ≤ reduced T q :=
    fun p m q v d => OddSteps.edge big (pr p m).1 (pr p m).2.1 (one_mod_three pr no3 m)
      (pr q v).1 (pr q v).2.1 (one_mod_three pr no3 v) d (fun e => off (e ▸ m)) e2 d2 d8
  obtain ⟨L,ls,shape,root,up⟩ := root_function pr child unique no3 (reduced T)
    (fun q m => OddSteps.terminal big (pr q m).1.two_le) step
  have ar : A∈L := root _ ma
  have cr : C∈L := root _ mc
  have aa : A∈L.erase C := mem_erase.mpr ⟨ne,ar⟩
  rw [←mul_prod_erase L (reduced T) cr,←mul_prod_erase (L.erase C) (reduced T) aa] at up
  let Y := (L.erase C).erase A
  have ysub : Y⊆L := (erase_subset ..).trans (erase_subset ..)
  have min := large_vertices far (fun p m => (pr p m).1) bulk
  have old := roots_from_nine (L:=Y) ht r12 r5 (fun q m => (pr q (ls (ysub m))).1)
    (fun q m => shape q (ysub m)) (fun q m => min q (ls (ysub m)))
    (fun m => (mem_erase.mp m).1 rfl) (fun m => (mem_erase.mp (mem_of_mem_erase m)).1 rfl)
  have pos {q : ℕ} (m : q∈L) : 0≤reduced T q := by
    have w := OddSteps.terminal big (pr q (ls m)).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have cut := prod_le_prod (s:=Y) (fun q m => pos (ysub m)) (fun q _ => reduced_le T q)
  have all := up.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cut.trans old) (pos ar)) (pos cr))
  obtain ⟨rowA,_,rowC,_,_⟩ := rows big
  have av : (A:ℚ)=2*T-1 := by rw [ea,Nat.cast_sub (by omega)];push_cast;ring
  have cv : (C:ℚ)=8*T-1 := by rw [ec,Nat.cast_sub (by omega)];push_cast;ring
  have valueA : reduced T A=2*(T:ℚ)/(2*T-2)-27/(128*T) := by
    rw [reduced,B,av,show deduction T A=27/128 by rwa [ea],div_div];ring
  have valueC : reduced T C=8*(T:ℚ)/(8*T-2)-3/(56*T) := by
    rw [reduced,B,cv,show deduction T C=3/56 by rwa [ec],div_div];ring
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [valueA,valueC,TK] at all
  have re : ∀x y w : ℚ,y*(x*w)=x*y*w := by intros;ring
  rw [re] at all
  have tb : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := all.trans_lt (final_mass_bound tb far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare.OddSteps

/- An index whose nontrivial divisors consume the entire odd coefficient
is a prime. This result is independent of the three specific coefficients. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QIndex OMA.QSquare

theorem normalized_square_impossible {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (min : 5<p)
    (residue : p%30=11) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    False := by
  have p2 : 2≤p := by omega
  let d := p
  let u := p^2
  have du : d∣u := dvd_pow_self _ (by decide : 2≠0)
  have grow : p+2≤p^2 := by nlinarith [Nat.mul_le_mul p2 p2]
  have proper : d<u := by dsimp [d,u];omega
  have d2 : 2≤d := p2
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 : h=1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<G)
    simpa only [whole,mul_one] using gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  have gap : 10≤8*u-8*d := by dsimp [u,d];omega
  let S := R\X
  have sp : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠3 := fun q m => pr q (mem_sdiff.mp m).1
  obtain ⟨child,unique,no3,bulk⟩ := pure_data proper sp seed cy
  have largeD : 16≤8*d := by omega
  have modD : (8*d)%12=4 := by dsimp [d];omega
  have five : (8*d)%5=3 := by dsimp [d];omega
  have far : (1024:ℚ)≤2^(8*u-8*d) := pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) gap
  exact no_square_forest largeD modD five far sp child unique no3 bulk

theorem prime_index {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) : u.Prime := by
  rcases classify odd two scale oddG large pr eq full with prime|⟨p,pp,sq,rem,_,_,mers⟩
  · exact prime
  · subst u
    have min : 5<p := by
      by_contra! small
      rcases Thirteen43SmallSource.MersenneSieve.small_mersenne pp (by omega) mers with two|eleven
      · subst p
        exact (by decide : ¬Odd (2^2 : ℕ)) odd
      · omega
    obtain ⟨mod30,_⟩ := square_path odd min pp rem scale oddG large pr eq full
    exact (normalized_square_impossible odd min mod30 scale oddG large pr eq full).elim

end OMA.QSquare.OddSteps

/- The three original balances admit only a prime dyadic index. -/
namespace OMA.ElevenQIndices
open Finset

theorem prime_quotient {a q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a % 16 = 8) (ha : 262 ≤ a)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r)) :
    (a/8).Prime := by
  obtain ⟨u,n,hu,au,shift,whole⟩ := QNormalization.raw_h4 hq h8 ha bal
  have small : ∀q∈R,q.Prime ∧ q≠2 := fun q m => ⟨(pr q m).1,(pr q m).2.1⟩
  have pools : Odd (QNormalization.pool q) ∧ 1<QNormalization.pool q := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  have allocation : QIndex.Full (u:=u) R (QNormalization.pool q) (QNormalization.shift q) :=
    full hq hu shift small whole
  rw [show a/8=u by omega]
  exact QSquare.OddSteps.prime_index hu (by omega) shift pools.1 pools.2 pr whole allocation


end OMA.ElevenQIndices

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro a R h8 ha pr bal
  exact OMA.ElevenQIndices.prime_quotient (q:=47) (by decide) h8 ha pr bal
