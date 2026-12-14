import OMAReductions.R_oeis_a250204_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sixth-root primality certificate for the base-six Sierpiński problem

The sixth cyclotomic polynomial certifies a factor of order 6^k in every
prime-divisor field. When the known factor exceeds the coefficient this
proves primality. The certificate can be checked by iterating sixth powers
modulo the candidate. See https://oeis.org/A250204.
-/

namespace OMA.R_oeis_a250204_R1_H2_R1

/-- Reduce at every step so the size of the integers in the certificate
check depends on the candidate, not on the expanded power. -/
private def residue (N a : ℕ) : ℕ → ℕ
  | 0 => a % N
  | j+1 => (residue N a j)^6 % N

private def certificate (n j a : ℕ) : Prop :=
  let N := n*6^(j+1)+1
  let y := residue N a j
  (y^2+1) % N = y % N

private instance (n j a : ℕ) : Decidable (certificate n j a) := by unfold certificate; infer_instance

private theorem cast_residue (N a j : ℕ) :
    ((residue N a j : ℕ) : ZMod N) = (a:ZMod N)^(6^j) := by
  induction j with
  | zero => simp [residue]
  | succ j ih => simp [residue,ih,pow_succ,pow_mul]

private theorem cert_iff (n j a : ℕ) :
    certificate n j a ↔
      let y := (a:ZMod (n*6^(j+1)+1))^(6^j)
      y^2+1=y := by
  let N := n*6^(j+1)+1
  change (residue N a j ^ 2+1) % N = residue N a j % N ↔ _
  rw [show (residue N a j ^ 2+1) % N = residue N a j % N ↔
      ((residue N a j ^ 2+1:ℕ):ZMod N)=(residue N a j:ZMod N) from
      (ZMod.natCast_eq_natCast_iff _ _ _).symm]
  push_cast
  rw [cast_residue]

private theorem sixth_root {F : Type*} [Field F] {y : F}
    (h2 : (2:F)≠0) (h3 : (3:F)≠0) (h : y^2+1=y) :
    y^6=1 ∧ y^3≠1 ∧ y^2≠1 := by
  have c : y^3+1=0 := by linear_combination (y+1)*h
  refine ⟨?_,?_,?_⟩
  · linear_combination (y^3-1)*c
  · intro e; apply h2; linear_combination c-e
  · intro e
    have v : y=2 := by linear_combination e-h
    rw [v] at e
    apply h3
    linear_combination e

private theorem prime_div_six_pow {r k : ℕ} (hr : r.Prime) (h : r ∣ 6^k) : r=2 ∨ r=3 := by
  have d : r ∣ 2*3 := hr.dvd_of_dvd_pow h
  exact (hr.dvd_mul.mp d).imp (fun e => (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp e)
    (fun e => (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp e)

/-- A certificate forces every prime divisor of the candidate to be 1 mod 6^(j+1). -/
theorem divisor_order {n j a q : ℕ} (cert : certificate n j a) (hq : q.Prime)
    (divides : q ∣ n*6^(j+1)+1) : 6^(j+1) ∣ q-1 := by
  let N := n*6^(j+1)+1
  let : Fact q.Prime := ⟨hq⟩
  let f : ZMod N →+* ZMod q := ZMod.castHom divides _
  let x : ZMod q := f (a:ZMod N)
  let y := x^(6^j)
  have root : y^2+1=y := by
    have input := (cert_iff n j a).mp cert
    change ((a:ZMod N)^(6^j))^2+1=(a:ZMod N)^(6^j) at input
    simpa only [map_add,map_pow,map_one,x,y] using congrArg f input
  have z : ((n*6^(j+1)+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides
  push_cast at z
  have six : (6:ZMod q)≠0 := by intro e; simp [e] at z
  have two : (2:ZMod q)≠0 := by intro h; apply six; rw [show (6:ZMod q)=3*2 by norm_num,h,mul_zero]
  have three : (3:ZMod q)≠0 := by intro h; apply six; rw [show (6:ZMod q)=2*3 by norm_num,h,mul_zero]
  obtain ⟨c,h3,h2⟩ := sixth_root two three root
  have x6 : x^(6^(j+1))=1 := by simpa only [pow_succ (6:ℕ) j,pow_mul,y] using c
  have ord : orderOf x = 6^(j+1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) x6
    intro r hr hd
    rcases prime_div_six_pow hr hd with rfl|rfl
    · have e : 6^(j+1)/2=6^j*3 := by rw [pow_succ]; omega
      simpa only [e,pow_mul,y] using h3
    · have e : 6^(j+1)/3=6^j*2 := by rw [pow_succ]; omega
      simpa only [e,pow_mul,y] using h2
  have hx : x≠0 := by intro h; simp [h] at x6
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)

/-- This is the large known-factor step of Pocklington's test, with a
single cyclotomic congruence covering both prime factors of the base. -/
theorem prime_of_certificate {n j a : ℕ} (hp : 0<n) (bound : n ≤ 6^(j+1))
    (cert : certificate n j a) : (n*6^(j+1)+1).Prime := by
  let F := 6^(j+1)
  let N := n*F+1
  have fp : 0<F := by dsimp [F]; positivity
  have np : 1<N := by dsimp [N]; have := Nat.mul_pos hp fp; omega
  by_contra bad
  have q := Nat.minFac_prime (show N≠1 by omega)
  have d := divisor_order cert q (Nat.minFac_dvd N)
  have lo : F ≤ N.minFac-1 := Nat.le_of_dvd (by have := q.one_lt; omega) d
  have sq := Nat.minFac_sq_le_self (show 0<N by omega) bad
  have bound' : n ≤ F := bound
  have prod := Nat.mul_le_mul_right F bound'
  have low : F+1 ≤ N.minFac := by have := q.one_lt; omega
  have s2 := Nat.mul_self_le_mul_self low
  change N.minFac^2 ≤ n*F+1 at sq
  nlinarith only [sq,prod,s2,fp]

/-- Every prime of the required form admits the certificate. -/
theorem certificate_of_prime {n j : ℕ} (prime : (n*6^(j+1)+1).Prime) :
    ∃ a : ℕ, certificate n j a := by
  let N := n*6^(j+1)+1
  let : Fact N.Prime := ⟨prime⟩
  obtain ⟨g,hg,divs⟩ := reverse_lucas_primality N prime
  let t := n*6^j
  have nf : N-1=t*6 := by dsimp [N,t]; rw [pow_succ]; simp [Nat.mul_assoc]
  let y := g^t
  have h6 : y^6=1 := by simpa only [nf,pow_mul,y] using hg
  have h3 : y^3≠1 := by
    have h := divs 2 Nat.prime_two (by rw [nf]; exact dvd_mul_of_dvd_right (by decide) _)
    simpa only [nf,show t*6/2=t*3 by omega,pow_mul,y] using h
  have h2 : y^2≠1 := by
    have h := divs 3 Nat.prime_three (by rw [nf]; exact dvd_mul_of_dvd_right (by decide) _)
    simpa only [nf,show t*6/3=t*2 by omega,pow_mul,y] using h
  have signs : (y^3-1)*(y^3+1)=0 := by linear_combination h6
  have minus : y^3+1=0 := (mul_eq_zero.mp signs).resolve_left (sub_ne_zero.mpr h3)
  have yn : y+1≠0 := by
    intro bad
    apply h2
    linear_combination (y-1)*bad
  have poly : (y+1)*(y^2-y+1)=0 := by linear_combination minus
  have root := (mul_eq_zero.mp poly).resolve_left yn
  refine ⟨(g^n).val,(cert_iff n j _).mpr ?_⟩
  change ((((g^n).val:ℕ):ZMod N)^(6^j))^2+1=(((g^n).val:ℕ):ZMod N)^(6^j)
  rw [ZMod.natCast_zmod_val,←pow_mul g n (6^j)]
  change y^2+1=y
  linear_combination root

/-- For a positive coefficient at most 6^k, the congruence exactly
characterizes primality. -/
theorem prime_iff_certificate {n j : ℕ} (hp : 0<n) (h : n ≤ 6^(j+1)) :
    (n*6^(j+1)+1).Prime ↔ ∃ a : ℕ, certificate n j a :=
  ⟨certificate_of_prime, fun ⟨_,c⟩ => prime_of_certificate hp h c⟩

private def endpointWitnesses : List (ℕ × ℕ) := [
  (8, 1113682489120),
  (6, 31144524306),
  (6, 12019548278),
  (13, 7777719091889779),
  (0, 0),
  (12, 2211462683141565),
  (6, 5181764614),
  (7, 180238647042),
  (28, 2660555283038022801438134209),
  (0, 0),
  (55, 2047926436964833048855165498838450960487793980006),
  (10, 54819011465816),
  (15, 418844597362882587),
  (9, 5938497425188),
  (0, 0),
  (8, 1391017188373),
  (6, 14452193202),
  (85, 970424150438216026497474112458805258445378370784642532346396812206363004),
  (9, 2994403005784),
  (0, 0),
  (14, 61135787210807141),
  (17, 3112945170912172119),
  (10, 11478749962850),
  (6, 27755369024),
  (0, 0),
  (8, 1259598527073),
  (6, 14506215383),
  (11, 291086587143415),
  (113, 3643493435128537465015122975363658284551043616290455862261995631612110371675207393403439219271),
  (0, 0),
  (6, 35156786596),
  (19, 240524374685702080450),
  (8, 327153287119),
  (15, 319432706501568215),
  (0, 0),
  (6, 40457007407),
  (10, 38479835136171),
  (10, 21801752563389),
  (25, 7701025052963919237410573),
  (0, 0),
  (7, 230047661619),
  (7, 257351964377),
  (7, 11894064377),
  (130, 18042011908660343042168600631667007169038018476569405707803558155730948650547225917886677213444824474268474),
  (0, 0),
  (15, 25095768676506937),
  (6, 13740656221),
  (6, 2276893791),
  (12, 426148948396103),
  (0, 0),
  (8, 674673746269),
  (8, 1259163361245),
  (11, 184825072643632),
  (9, 2751166422103),
  (0, 0),
  (15, 304925515067359512),
  (9, 7876051856909),
  (142, 278365106810697221808305896332053828153942240737220642337581220877276695129717637670177958367839207679669596278184837),
  (6, 17284164953),
  (0, 0),
  (6, 926345726),
  (8, 765703434013),
  (21, 15508049788560893215854),
  (7, 65882955658),
  (0, 0),
  (8, 37381796738),
  (9, 10460863901380),
  (43, 1321231327459834893416282575890412194115),
  (6, 28722086610),
  (0, 0),
  (12, 540936085418064),
  (6, 20007801868),
  (6, 7432661761),
  (47, 3081787196660763625574714615089680105064479),
  (0, 0),
  (36, 3471299106279452970575565743540737),
  (7, 261061229331),
  (20, 2690079919127778666519),
  (36, 9311276572415568150580918259387840),
  (0, 0),
  (49, 95862948349592115628697464191958845383785636),
  (12, 1870575900717442),
  (27, 2194917705738984095360248),
  (10, 38649594888207),
  (0, 0),
  (12, 68409502335329),
  (68, 13955423969412245340728122438815686810853379541298255441325),
  (29, 8791956457022269925204782930),
  (12, 1791643760989690),
  (0, 0),
  (8, 328497282232),
  (17, 10262287036385675679),
  (6, 1159711688),
  (8, 142914356389),
  (0, 0),
  (27, 1064017182455945215941508177),
  (7, 286838630470),
  (9, 1511769253360),
  (6, 18298917497),
  (0, 0),
  (6, 28758808290),
  (7, 31259645716),
  (27, 976162057658954360553031738),
  (15, 485598049918278994),
  (0, 0),
  (25, 13470604126159535798330243),
  (14, 19392622162909542),
  (7, 211516483348)]

private def endpointRow (i : Fin 108) := endpointWitnesses[i.val]?.getD (0,0)

set_option maxRecDepth 4096 in
private theorem endpoint_table : ∀ i : Fin 108,
    let n := 174200+i.val
    let w := endpointRow i
    n%5=4 ∨ 6≤w.1 ∧ certificate n w.1 w.2 := by decide

private theorem known_factor {n j : ℕ} (hn : n<174308) (hj : 6≤j) : n ≤ 6^(j+1) := by
  have lo : (6:ℕ)^7 ≤ 6^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at lo
  omega

/-- All 87 admissible coefficients in the final interval have explicitly
checked prime witnesses. The exponents range from 7 to 143. -/
theorem endpoint_solved {n : ℕ} (lo : 174200≤n) (hi : n<174308) (valid : n%5≠4) :
    ∃ k : ℕ, 0<k ∧ (n*6^k+1).Prime := by
  let i : Fin 108 := ⟨n-174200,by omega⟩
  have id : 174200+i.val=n := by dsimp [i]; omega
  have h := endpoint_table i
  dsimp only at h
  rw [id] at h
  obtain ⟨hj,c⟩ := h.resolve_left valid
  exact ⟨(endpointRow i).1+1,by omega,prime_of_certificate (by omega) (known_factor hi hj) c⟩

private theorem top_member (U n : ℕ) (hp : 0<n) (below : n<U) :
    ∃ t : ℕ, n*6^t<U ∧ U≤(n*6^t)*6 := by
  by_cases top : U≤n*6
  · exact ⟨0,by simpa using below,by simpa using top⟩
  · obtain ⟨t,small,large⟩ := top_member U (n*6) (by omega) (by omega)
    have eq : n*6^(t+1)=(n*6)*6^t := by rw [pow_succ]; ring
    exact ⟨t+1,eq.symm ▸ small,eq.symm ▸ large⟩
termination_by U-n
decreasing_by omega

private theorem same_class (n t : ℕ) : (n*6^t)%5=n%5 := by
  have h := (show Nat.ModEq 5 6 1 by decide).pow t
  change Nat.ModEq 5 (n*6^t) n
  simpa only [one_pow,mul_one] using h.mul_left n

/-- This endpoint interval is fully certified by the table. -/
def H1 : Prop := ∀ n : ℕ, 174200≤n → n<174308 → n%5≠4 →
  ∃ k : ℕ, 0<k ∧ (n*6^k+1).Prime

theorem H1_holds : H1 := fun _ lo hi h => endpoint_solved lo hi h

/-- At the remaining maximal coefficients, a positive exponent below
seven suffices, or one sixth-power residue certifies a larger witness. -/
def H2 : Prop := ∀ n : ℕ, 29052≤n → n<174200 → n%5≠4 →
    (∃ k : ℕ, 0<k ∧ k≤6 ∧ (n*6^k+1).Prime) ∨
    ∃ j a : ℕ, 6≤j ∧ certificate n j a

theorem main : H1 → H2 → OMA.R_oeis_a250204_R1.H2 := by
  intro high rest n hn _ upper valid
  obtain ⟨t,below,top⟩ := top_member 174308 n (by omega) upper
  let m := n*6^t
  have admiss : m%5≠4 := by simpa only [m,same_class] using valid
  have wit : ∃ k : ℕ, 0<k ∧ (m*6^k+1).Prime := by
    by_cases done : 174200 ≤ m
    · exact high m done below admiss
    · have left : 29052 ≤ m := by change 174308 ≤ m*6 at top; omega
      rcases rest m left (by omega) admiss with ⟨k,hk,_,h⟩|⟨j,a,hj,h⟩
      · exact ⟨k,hk,h⟩
      · exact ⟨j+1,by omega,prime_of_certificate (by omega) (known_factor below hj) h⟩
  obtain ⟨k,hk,h⟩ := wit
  exact ⟨t+k,by omega,by simpa only [m,pow_add,Nat.mul_assoc] using h⟩

theorem equivalent : H2 ↔ OMA.R_oeis_a250204_R1.H2 := by
  refine ⟨main H1_holds,?_⟩
  intro full n lo hi ok
  obtain ⟨k,hk,h⟩ := full n (by omega) (by omega) (by omega) ok
  by_cases small : k≤6
  · exact Or.inl ⟨k,hk,small,h⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    obtain ⟨a,cert⟩ := certificate_of_prime h
    exact Or.inr ⟨j,a,by omega,cert⟩

end OMA.R_oeis_a250204_R1_H2_R1
