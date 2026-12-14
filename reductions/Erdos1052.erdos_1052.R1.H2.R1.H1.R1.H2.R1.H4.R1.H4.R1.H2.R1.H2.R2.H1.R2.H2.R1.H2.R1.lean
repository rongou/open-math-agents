import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R2.H2.R1.H2
-- Credit: @Eloitor

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1

/-!
Write the exponent of the repeated prime z as 2^k times an odd integer.
We work with just the odd primes of z^(2^k)+1. Every such prime also
divides the full component plus one. Its residue mod z is 1, -1 or -3.
This excludes 25 levels k for 23 and 19 for 53 by explicit factors.
The factor search used the local Erdős 1052 files and a search over
small multiples of 2^(k+1) plus one. All certificates are checked here.

Quadratic reciprocity fixes the exact two-part of q-1 in the -3 class.
If even one residue fails to lift mod z², two different primes that
are 3 mod 4 must divide the same q+1. Otherwise squaring the product
and lifting the discrete logarithm forces at least 114 or 1199 primes
in the -3 class, already in the smallest layer.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (o25_exists_prime_two_mod_three setup5)

open Finset

/-- An odd root above a nonsquare class has exactly the minimum allowed
two-part in its predecessor. -/
lemma root_level (z q k u : ℕ) (hz : z = 23 ∨ z = 53) (hq : q.Prime) (hu : Odd u)
    (_hk : 1 ≤ k) (hd : q ∣ z^(2^k*u)+1) (hc : (q : ZMod z) = -3) (ho : q ≠ 2) :
    ¬2^(k+2) ∣ q-1 := by
  have n23 : ∀ x : ZMod 23, -3 ≠ x*x := by decide +kernel
  have n53 : ∀ x : ZMod 53, -3 ≠ x*x := by decide +kernel
  let : Fact q.Prime := ⟨hq⟩
  let : Fact z.Prime := ⟨by rcases hz with rfl | rfl <;> decide⟩
  have two := hq.two_le
  have zne : z ≠ 2 := by omega
  rintro ⟨v,hv⟩
  rw [pow_add, mul_right_comm] at hv
  have h4 : q % 4 = 1 := by omega
  have nonsq : ¬ IsSquare (z : ZMod q) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 zne, hc]
    rintro ⟨x,hx⟩
    rcases hz with rfl | rfl
    · exact n23 x hx
    · exact n53 x hx
  have leg := legendreSym.eq_pow q (z:ℤ)
  rw [(legendreSym.eq_neg_one_iff' q).mpr nonsq] at leg
  push_cast at leg
  have neg := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at neg
  have neg' := eq_neg_of_add_eq_zero_left neg
  have bad : (-1 : ZMod q) = 1 := by
    calc
      (-1 : ZMod q) = (-1 : ZMod q)^u := hu.neg_one_pow.symm
      _ = ((z:ZMod q)^(2^k*u))^(v*2) := by
        rw [leg, ← pow_mul, ← pow_mul, show q/2 = 2^k*v*2 by omega]
        congr 1
        ring
      _ = 1 := by rw [neg', mul_comm v, pow_mul]; simp
  have zero : (2 : ZMod q) = 0 := by linear_combination -bad
  have dvd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast zero)
  have := Nat.le_of_dvd (by decide : 0 < 2) dvd
  omega


-- Binary modular powering as in Mixed53Levels in the parent reduction.
lemma bin_power {M : Type*} [Monoid M] (n : ℕ) (a : M) : npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Every prime divisor of the witness is one more than a multiple
of T. A composite witness would have a factor at most 3*T+1. -/
lemma small_witness {z k p : ℕ} (p2 : 2≤p) (odd : ¬2∣p)
    (modular : npowBinRec (2^k) (z:ZMod p) + 1 = 0)
    (bound : p < (4*2^(k+1)+1)^2)
    (test : ∀ i∈([1,2,3]:List ℕ), i*2^(k+1)+1 < p → ¬i*2^(k+1)+1 ∣ p) :
    p.Prime ∧ p∣z^(2^k)+1 := by
  have pd : p∣z^(2^k)+1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [bin_power] at modular
    push_cast
    exact modular
  refine ⟨?_, pd⟩
  by_contra np
  have m := Nat.minFac_prime (show p≠1 by omega)
  have md := Nat.minFac_dvd p
  have m2 : p.minFac ≠ 2 := fun h => odd (h ▸ md)
  obtain ⟨i,hi⟩ := SuccessorSieve.donor_congruence (dvd_refl (2^k)) m m2 (md.trans pd)
  have lt := (Nat.not_prime_iff_minFac_lt p2).mp np
  have sq := (Nat.minFac_sq_le_self (by omega : 0<p) np).trans_lt bound
  have sm : p.minFac < 4*2^(k+1)+1 := lt_of_not_ge fun h => (not_le_of_gt sq) (Nat.pow_le_pow_left h 2)
  have low := m.two_le
  have i4 : i<4 := by
    by_contra! h
    have := Nat.mul_le_mul_right (2^(k+1)) h
    rw [mul_comm _ i] at hi
    omega
  have i0 : i≠0 := by rintro rfl; simp at hi; omega
  have mem : i∈([1,2,3]:List ℕ) := by simp; omega
  rw [mul_comm _ i] at hi
  have id : i*2^(k+1)+1 = p.minFac := by omega
  exact test i mem (id.symm ▸ lt) (id.symm ▸ md)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
lemma sieve23 (k : ℕ)
    (cl : ∀ q ∈ (23^(2^k)+1 : ℕ).primeFactors.erase 2,
      (q:ZMod 23) = -1 ∨ (q:ZMod 23) = 1 ∨ (q:ZMod 23) = -3) :
    k ∉ ([12, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 31, 38, 39, 40, 50, 59, 66, 71, 74, 119, 124, 143, 146, 149] : List ℕ) := by
  let L : List (ℕ × ℕ) := [
      (12, 725041153),
      (15, 65537),
      (16, 77443760129),
      (17, 22806529),
      (18, 4340580353),
      (19, 957349889),
      (20, 880803841),
      (21, 16239254568961),
      (22, 210115898638337),
      (25, 3029763883009),
      (29, 3221225473),
      (31, 19378892439553),
      (38, 39582418599937),
      (39, 325131085891502081),
      (40, 6597069766657),
      (50, 180143985094819841),
      (59, 205220027820018761729),
      (66, 41173132772519719206913),
      (71, 183142816938650580677558273),
      (74, 1488074347150019642578173953),
      (119, 1353154099709044358616075587365390778369),
      (124, 139303093958259183480318979917380111564801),
      (143, 11105771108868250324484787699778884029978247169),
      (146, 13776865165767454241885369891603614177718557474817),
      (149, 3802187853368677123139273822613455043323637006337)]
  have cert : ∀ f∈L, 2≤f.2 ∧ ¬2∣f.2 ∧ npowBinRec (2^f.1) (23:ZMod f.2)+1=0 ∧
      f.2 < (4*2^(f.1+1)+1)^2 ∧
      (∀ i∈([1,2,3]:List ℕ), i*2^(f.1+1)+1 < f.2 → ¬i*2^(f.1+1)+1 ∣ f.2) ∧
      (f.2:ZMod 23)≠-1 ∧ (f.2:ZMod 23)≠1 ∧ (f.2:ZMod 23)≠-3 := by
    unfold L
    decide +kernel
  change k ∉ L.map Prod.fst
  intro mem
  obtain ⟨⟨j,p⟩,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ge,odd,modp,lt,test,a,b,c⟩ := cert (j,p) hp
  obtain ⟨pr,dvd⟩ := small_witness ge odd modp lt test
  have pm : p∈(23^(2^j)+1 : ℕ).primeFactors.erase 2 := by
    refine mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨pr,dvd,by positivity⟩⟩
    exact fun eq => odd (eq.symm ▸ dvd_refl 2)
  exact (cl p pm).elim a (fun h => h.elim b c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
lemma sieve53 (k : ℕ)
    (cl : ∀ q ∈ (53^(2^k)+1 : ℕ).primeFactors.erase 2,
      (q:ZMod 53) = -1 ∨ (q:ZMod 53) = 1 ∨ (q:ZMod 53) = -3) :
    k ∉ ([21, 22, 23, 29, 32, 34, 36, 38, 40, 43, 45, 49, 57, 64, 77, 80, 93, 96, 275] : List ℕ) := by
  let L : List (ℕ × ℕ) := [
      (21, 534639542273),
      (22, 469762049),
      (23, 970157363036161),
      (29, 75161927681),
      (32, 3221225472001),
      (34, 12232066859009),
      (36, 2754276627578881),
      (38, 425583017960931329),
      (40, 6597069766657),
      (43, 7664123811180052481),
      (45, 50524758319562753),
      (49, 1449033180106457089),
      (57, 35740566642812256257),
      (64, 13244762244923458060289),
      (77, 4533471823554859405148161),
      (80, 21760664753063325144711169),
      (93, 8457606348397718038110816698369),
      (96, 18064021053252268971328020676609),
      (275, 364250417292324200797399107529409794995451282322276160234714826826044553475976593409)]
  have cert : ∀ f∈L, 2≤f.2 ∧ ¬2∣f.2 ∧ npowBinRec (2^f.1) (53:ZMod f.2)+1=0 ∧
      f.2 < (4*2^(f.1+1)+1)^2 ∧
      (∀ i∈([1,2,3]:List ℕ), i*2^(f.1+1)+1 < f.2 → ¬i*2^(f.1+1)+1 ∣ f.2) ∧
      (f.2:ZMod 53)≠-1 ∧ (f.2:ZMod 53)≠1 ∧ (f.2:ZMod 53)≠-3 := by
    unfold L
    decide +kernel
  change k ∉ L.map Prod.fst
  intro mem
  obtain ⟨⟨j,p⟩,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ge,odd,modp,lt,test,a,b,c⟩ := cert (j,p) hp
  obtain ⟨pr,dvd⟩ := small_witness ge odd modp lt test
  have pm : p∈(53^(2^j)+1 : ℕ).primeFactors.erase 2 := by
    refine mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨pr,dvd,by positivity⟩⟩
    exact fun eq => odd (eq.symm ▸ dvd_refl 2)
  exact (cl p pm).elim a (fun h => h.elim b c)


lemma power_remainder {R : Type*} [Monoid R] {x : R} {n : ℕ} (h : x^n = 1) (m : ℕ) :
    x^m = x^(m%n) := by
  calc
    _ = x^(m%n + n*(m/n)) := congrArg (x^·) (Nat.mod_add_div m n).symm
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

/- Lift the discrete logarithm by one digit, after squaring to remove the sign. -/
set_option maxHeartbeats 1000000 in
lemma lifted_count {z C : ℕ} (hz : z = 23 ∨ z = 53)
    (h : if z=23 then C%11=4 else C%26=3)
    (sq : (4 : ZMod (z^2)) * 9^C = 1) :
    if z=23 then C % 253 = 114 else C % 1378 = 1199 := by
  rcases hz with rfl | rfl
  · simp only [if_true] at h ⊢
    obtain ⟨m, hm⟩ : ∃ m, C = 4+11*m := ⟨C/11, by omega⟩
    rw [hm, pow_add, pow_mul, power_remainder (n:=23) (by decide +kernel :
      ((9 : ZMod (23^2))^11)^23 = 1) m] at sq
    have b := (by decide +kernel : ∀ i : Fin 23,
      (4 : ZMod (23^2)) * (9^4 * (9^11)^i.val) = 1 → i.val = 10)
      ⟨m%23, Nat.mod_lt _ (by decide)⟩ sq
    change m%23 = 10 at b
    omega
  · simp only [show ¬(53:ℕ)=23 by decide, if_false] at h ⊢
    obtain ⟨m, hm⟩ : ∃ m, C = 3+26*m := ⟨C/26, by omega⟩
    rw [hm, pow_add, pow_mul, power_remainder (n:=53) (by decide +kernel :
      ((9 : ZMod (53^2))^26)^53 = 1) m] at sq
    have b := (by decide +kernel : ∀ i : Fin 53,
      (4 : ZMod (53^2)) * (9^3 * (9^26)^i.val) = 1 → i.val = 46)
      ⟨m%53, Nat.mod_lt _ (by decide)⟩ sq
    change m%53 = 46 at b
    omega


lemma paired_factor {m r : ℕ} (hm : m%4 = 1) (sf : Squarefree m)
    (hr : r∈m.primeFactors) (hr4 : r%4=3) :
    ∃ s ∈ m.primeFactors, s ≠ r ∧ s%4=3 := by
  by_contra! h
  have prod := congrArg (fun t : ℕ => (t : ZMod 4)) (Nat.prod_primeFactors_of_squarefree sf)
  rw [← Finset.mul_prod_erase _ _ hr, Nat.cast_mul, Nat.cast_prod] at prod
  have rest : (∏ s∈m.primeFactors.erase r, (s : ZMod 4)) = 1 := by
    refine prod_eq_one fun s hs => ?_
    obtain ⟨ne,mem⟩ := mem_erase.mp hs
    have nd : ¬2∣s := fun d => by
      have := d.trans (Nat.dvd_of_mem_primeFactors mem)
      omega
    have := h s mem ne
    rw [← ZMod.natCast_mod, show s%4=1 by omega, Nat.cast_one]
  rw [rest, mul_one, ← ZMod.natCast_mod r, hr4, ← ZMod.natCast_mod m, hm] at prod
  exact (by decide : ((3:ℕ) : ZMod 4) ≠ ((1:ℕ) : ZMod 4)) prod

lemma shift_classes {w z q : ℕ} (q8 : q%8=1)
    (pay : z∣q+1 → w∣q+1)
    (ret : ¬z∣q+1 → ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → w∣r+1) :
    (q:ZMod w) = -1 ∨ (q:ZMod w) = 1 ∨ (q:ZMod w) = -3 := by
  have neg (p : ℕ) (d : w∣p+1) : (p:ZMod w) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p+1) w).mpr d
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  by_cases payz : z∣q+1
  · exact Or.inl (neg q (pay payz))
  let M := (q+1)/2
  have tw : 2*M=q+1 := by dsimp [M]; omega
  have odd : ¬2∣M := by dsimp [M]; omega
  have pos : M≠0 := by dsimp [M]; omega
  have sign : (M : ZMod w) = (-1 : ZMod w)^M.primeFactorsList.length := by
    conv => lhs; rw [← Nat.prod_primeFactorsList pos, Nat.cast_list_prod]
    have eq : M.primeFactorsList.map (fun x : ℕ => (x : ZMod w)) =
        M.primeFactorsList.map (fun _ => (-1:ZMod w)) := by
      refine List.map_congr_left fun r hr => ?_
      have rd := Nat.dvd_of_mem_primeFactorsList hr
      exact neg r (ret payz r (Nat.prime_of_mem_primeFactorsList hr)
        (fun h => odd (h ▸ rd)) (tw ▸ rd.trans (dvd_mul_left M 2)))
    rw [eq, List.map_const', List.prod_replicate]
  have cast := congrArg (fun x : ℕ => (x:ZMod w)) tw
  push_cast at cast
  rw [sign] at cast
  rcases Nat.even_or_odd M.primeFactorsList.length with he|ho
  · rw [he.neg_one_pow] at cast
    right; left; linear_combination -cast
  · rw [ho.neg_one_pow] at cast
    right; right; linear_combination -cast


lemma root_product {z w : ℕ} (hz : z=23 ∨ z=53) (dw : z∣w) (Q : Finset ℕ)
    (hp : (2:ZMod w) * ∏ q∈Q, (q:ZMod w) = 1)
    (cl : ∀ q∈Q, (q:ZMod w) = -1 ∨ (q:ZMod w) = 1 ∨ (q:ZMod w) = -3) :
    (4:ZMod w) * 9^(Q.filter fun q : ℕ => (q:ZMod z) = -3).card = 1 := by
  have sep : (-1:ZMod z) ≠ -3 ∧ (1:ZMod z) ≠ -3 := by
    rcases hz with rfl | rfl <;> decide
  have f (q : ℕ) (hq : q∈Q) :
      (q:ZMod w)^2 = if (q:ZMod z) = -3 then 9 else 1 := by
    rcases cl q hq with h | h | h
    · have h' : (q:ZMod z) = -1 := by simpa only [map_natCast, map_neg, map_one, map_ofNat] using congrArg (ZMod.castHom dw (ZMod z)) h
      rw [h, h', if_neg sep.1]
      ring
    · have h' : (q:ZMod z) = 1 := by simpa only [map_natCast, map_neg, map_one, map_ofNat] using congrArg (ZMod.castHom dw (ZMod z)) h
      rw [h, h', if_neg sep.2, one_pow]
    · have h' : (q:ZMod z) = -3 := by simpa only [map_natCast, map_neg, map_one, map_ofNat] using congrArg (ZMod.castHom dw (ZMod z)) h
      rw [h, if_pos h']
      ring
  have sq := congrArg (fun x : ZMod w => x^2) hp
  change ((2:ZMod w) * ∏ q∈Q, (q:ZMod w))^2 = 1^2 at sq
  rw [mul_pow, ← Finset.prod_pow, prod_congr rfl f, Finset.prod_ite] at sq
  norm_num at sq
  exact sq

lemma base_count {z C : ℕ} (hz : z=23 ∨ z=53) (eq : (4:ZMod z) * 9^C = 1) :
    if z=23 then C%11=4 else C%26=3 := by
  rcases hz with rfl | rfl
  · rw [power_remainder (n:=11) (by decide : (9:ZMod 23)^11 = 1) C] at eq
    exact (by decide +kernel : ∀ i : Fin 11, (4:ZMod 23)*9^i.val=1 → i.val=4)
      ⟨C%11, Nat.mod_lt _ (by decide)⟩ eq
  · rw [power_remainder (n:=26) (by decide : (9:ZMod 53)^26 = 1) C] at eq
    exact (by decide +kernel : ∀ i : Fin 26, (4:ZMod 53)*9^i.val=1 → i.val=3)
      ⟨C%26, Nat.mod_lt _ (by decide)⟩ eq

/-- If a simple prime is 1 mod 4, every occurrence of z in its successor
must be at least double. Indeed a single occurrence leaves a factor 2 mod 3. -/
lemma double_return {P : Finset ℕ} {z p : ℕ} (hz : z=23 ∨ z=53)
    (hp : p ∈ P) (pp : p.Prime) (big : 5<p)
    (children : ∀ r : ℕ, r.Prime → r≠2 → r∉({z}:Finset ℕ) → ∀ t∈P, r∣t+1 → r∈P)
    (five : ∀ t∈P, ¬5∣t+1) (three : ∀ t∈P, 3∣t+1 → t=5)
    (hp4 : p%4 = 1) (hd : z∣p+1) : z^2∣p+1 := by
  obtain ⟨m,hm⟩ := hd
  have pm : p%3=1 := by
    have nd : ¬3∣p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h
      omega
    have ns : ¬3∣p+1 := fun h => by have := three p hp h; omega
    omega
  obtain ⟨b,hb⟩ : ∃ b, m=2*b := by
    refine ⟨m/2, ?_⟩
    rcases hz with rfl | rfl <;> omega
  rw [hb] at hm
  have bm : b%3=2 := by rcases hz with rfl | rfl <;> omega
  obtain ⟨r,rp,rd,rm⟩ := o25_exists_prime_two_mod_three bm
  have r2 : r≠2 := by
    rintro rfl
    rcases hz with rfl | rfl <;> omega
  have rs : r∣p+1 := hm ▸ rd.trans ((dvd_mul_left b 2).trans (dvd_mul_left _ z))
  by_cases rz : r=z
  · subst r
    rw [hm,pow_two]
    exact Nat.mul_dvd_mul_left _ (rd.trans (dvd_mul_left b 2))
  have mem := children r rp r2 (by simpa using rz) p hp rs
  have r5 := three r mem (by omega)
  exact (five p hp (r5 ▸ rs)).elim


lemma lift_or_pair {P : Finset ℕ} {z q : ℕ} (hz : z=23 ∨ z=53)
    (qP : q∈P) (qp : q.Prime) (q8 : q%8=1) (qb : 5<q)
    (children : ∀ r : ℕ, r.Prime → r≠2 → r∉({z}:Finset ℕ) → ∀ t∈P, r∣t+1 → r∈P)
    (five : ∀ t∈P, ¬5∣t+1) (three : ∀ t∈P, 3∣t+1 → t=5)
    (sf : ∀ r : ℕ, r.Prime → r≠2 → r∉({z}:Finset ℕ) → ∀ t∈P, ¬r*r∣t+1)
    (closed : ¬z∣q+1 → ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → z∣r+1) :
    ((q:ZMod (z^2)) = -1 ∨ (q:ZMod (z^2)) = 1 ∨ (q:ZMod (z^2)) = -3) ∨
    (¬z∣q+1 ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s≠r ∧ r∣q+1 ∧ s∣q+1 ∧
      r%4=3 ∧ s%4=3 ∧ z∣r+1 ∧ ¬z^2∣r+1 ∧ z∣s+1) := by
  by_cases all : ¬z∣q+1 → ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → z^2∣r+1
  · exact Or.inl (shift_classes q8 (double_return hz qP qp qb children five three (by omega)) all)
  push Not at all
  obtain ⟨nz,r,rp,r2,rd,fail⟩ := all
  have rz : r∉({z}:Finset ℕ) := by
    rw [mem_singleton]
    exact fun h => nz (h ▸ rd)
  have rP := children r rp r2 rz q qP rd
  have ret := closed nz r rp r2 rd
  have rb := Nat.le_of_dvd (by omega : 0<r+1) ret
  have r4 : r%4=3 := by
    have := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
    by_contra bad
    exact fail (double_return hz rP rp (by omega) children five three (by omega) ret)
  let M := (q+1)/2
  have m4 : M%4=1 := by dsimp [M]; omega
  have tw : 2*M=q+1 := by dsimp [M]; omega
  have lift {p : ℕ} (d : p∣M) : p∣q+1 := tw ▸ d.trans (dvd_mul_left M 2)
  have free : Squarefree M := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have pm := (dvd_mul_right p p).trans sq
    have p2 : p≠2 := by rintro rfl; omega
    have pz : p∉({z}:Finset ℕ) := by
      rw [mem_singleton]
      exact fun h => nz (h ▸ lift pm)
    exact sf p pp p2 pz q qP (lift sq)
  have rm : r∣M := by
    have d : r∣2*M := tw.symm ▸ rd
    exact (rp.dvd_mul.mp d).resolve_left fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  obtain ⟨s,sm,ne,s4⟩ := paired_factor m4 free (Nat.mem_primeFactors.mpr ⟨rp,rm,by omega⟩) r4
  have sd := lift (Nat.dvd_of_mem_primeFactors sm)
  have sp := Nat.prime_of_mem_primeFactors sm
  exact Or.inr ⟨nz,r,s,rp,sp,ne,rd,sd,r4,s4,ret,fail,closed nz s sp (by omega) sd⟩


lemma layer_product {z k w : ℕ} (zs : z=23 ∨ z=53) (hk : 1≤k) (hw : w∣z^2)
    (sf : Squarefree (z^(2^k)+1)) :
    (2:ZMod w) * ∏ q∈(z^(2^k)+1).primeFactors.erase 2, ((q:ℕ):ZMod w) = 1 := by
  have zz : Odd z := by rcases zs with rfl | rfl <;> decide
  have two : 2∈(z^(2^k)+1).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, by positivity⟩
    have hodd : Odd (z^(2^k)) := zz.pow
    have := Nat.odd_iff.mp hodd
    omega
  have le : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
  have zero := (ZMod.natCast_eq_zero_iff (z^(2^k)) w).mpr (hw.trans (pow_dvd_pow z le))
  have eq := (Finset.mul_prod_erase _ (fun x : ℕ => x) two).trans
    (Nat.prod_primeFactors_of_squarefree sf)
  have h := congrArg (fun x : ℕ => (x:ZMod w)) eq
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, zero, zero_add, Nat.cast_one, Nat.cast_ofNat] at h
  exact h


/-- The extra primes in the smallest layer count in addition to the
primitive primes supplied by all other odd divisors. -/
lemma layer_card {z k u : ℕ} {S Q : Finset ℕ}
    (hu : Odd u) (sub : S ⊆ Q)
    (small : ∀ q∈S, q ∣ z^(2^k)+1)
    (layers : ∀ d ∈ u.divisors, ∃ q∈Q, orderOf (z : ZMod q)=2^(k+1)*d) :
    S.card + u.divisors.card ≤ Q.card + 1 := by
  classical
  let f (q : ℕ) := orderOf (z : ZMod q)
  have short (q : ℕ) (hq : q∈S) : f q ∣ 2^(k+1) := by
    have modq := (ZMod.natCast_eq_zero_iff ..).mpr (small q hq)
    push_cast at modq
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ 2 k, pow_mul, eq_neg_of_add_eq_zero_left modq]
    ring
  have inc : (u.divisors.erase 1).image (fun d => 2^(k+1)*d) ⊆ (Q \ S).image f := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    obtain ⟨q,hq,ord⟩ := layers d mem
    refine mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hq,?_⟩,ord⟩
    intro h
    have dv := short q h
    change orderOf (z : ZMod q) ∣ _ at dv
    rw [ord] at dv
    have one : d∣1 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(k+1)) (by simpa using dv)
    exact ne (Nat.eq_one_of_dvd_one one)
  have inj : Function.Injective (fun d : ℕ => 2^(k+1)*d) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h
  have h := (card_le_card inc).trans card_image_le
  rw [card_image_of_injective _ inj] at h
  have h1 := card_erase_add_one (Nat.one_mem_divisors.mpr hu.pos.ne')
  have h2 := card_sdiff_add_card_eq_card sub
  omega

/-- A residue fails to lift, forcing a pair of distinct prime divisors. -/
def H1 : Prop := ∃ A : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → (z=23 ∨ z=53) →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) →
    let a := padicValNat 2 n
    let e := n.factorization z
    let Q := (z^e+1).primeFactors.erase 2
    let B := (2^a+1).primeFactors.erase z
    let F := (if z=41 then {7,13,127,163,1303} else {7,13,127,211,421} : Finset ℕ)
    a%20≠10 → a%28≠14 → a%4=2 → 2048∣e →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → 4096∣q-1) →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1) →
    (z=53 → e%524288=262144 ∨ 2097152∣e) → 2*Q.card+B.card+2≤a → (∀ k u : ℕ, 0<k → Odd u → e=2^k*u → 2*u.divisors.card+B.card+2≤a) →
    ((z=41 ∨ z=53) → (∀ p∈F,p∣n) → (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1 ∧ r∉F)) →
    ¬(∃ q r : ℕ, q∈Q ∧ ¬z∣q+1 ∧ r.Prime ∧ r≠2 ∧ r∣q+1 ∧ ¬z∣r+1) →
    let C := (Q.filter fun q : ℕ => (q:ZMod z)= -3).card
    let D := (Q.filter fun q : ℕ => (q:ZMod z)= -1).card
    (if z=23 then (C+11*D)%22=4 ∧ 4≤C else (C+26*D)%52=29 ∧ 3≤C) →
    ∀ k u : ℕ, 1≤k → Odd u → e=2^k*u →
    (if z=23 then k∉([12, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 31, 38, 39, 40, 50, 59, 66, 71, 74, 119, 124, 143, 146, 149]:List ℕ)
      else k∉([21, 22, 23, 29, 32, 34, 36, 38, 40, 43, 45, 49, 57, 64, 77, 80, 93, 96, 275]:List ℕ)) →
    let S := (z^(2^k)+1).primeFactors.erase 2
    let T := S.filter fun q : ℕ => (q:ZMod z) = -3
    2*S.card + 2*u.divisors.card + B.card ≤ a →
    (if z=23 then T.card%11=4 else T.card%26=3) →
    (∀ q∈T, 2^(k+1)∣q-1 ∧ ¬2^(k+2)∣q-1) →
    (∃ q : ℕ, q∈S ∧ ¬((q:ZMod (z^2)) = -1 ∨ (q:ZMod (z^2)) = 1 ∨ (q:ZMod (z^2)) = -3) ∧
      ¬z∣q+1 ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s≠r ∧ r∣q+1 ∧ s∣q+1 ∧
        r%4=3 ∧ s%4=3 ∧ z∣r+1 ∧ ¬z^2∣r+1 ∧ z∣s+1) → a≤A

/-- All residues lift, forcing a large number of primes in the smallest layer. -/
def H2 : Prop := ∃ A : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → (z=23 ∨ z=53) →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) →
    let a := padicValNat 2 n
    let e := n.factorization z
    let Q := (z^e+1).primeFactors.erase 2
    let B := (2^a+1).primeFactors.erase z
    let F := (if z=41 then {7,13,127,163,1303} else {7,13,127,211,421} : Finset ℕ)
    a%20≠10 → a%28≠14 → a%4=2 → 2048∣e →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → 4096∣q-1) →
    (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1) →
    (z=53 → e%524288=262144 ∨ 2097152∣e) → 2*Q.card+B.card+2≤a → (∀ k u : ℕ, 0<k → Odd u → e=2^k*u → 2*u.divisors.card+B.card+2≤a) →
    ((z=41 ∨ z=53) → (∀ p∈F,p∣n) → (∀ q : ℕ, q.Prime → q≠2 → q∣z^e+1 → ∃ r : ℕ, r.Prime ∧ 7≤r ∧ r≠z ∧ r∣q+1 ∧ r<q ∧ r∣n ∧ n.factorization r=1 ∧ r∉F)) →
    ¬(∃ q r : ℕ, q∈Q ∧ ¬z∣q+1 ∧ r.Prime ∧ r≠2 ∧ r∣q+1 ∧ ¬z∣r+1) →
    let C := (Q.filter fun q : ℕ => (q:ZMod z)= -3).card
    let D := (Q.filter fun q : ℕ => (q:ZMod z)= -1).card
    (if z=23 then (C+11*D)%22=4 ∧ 4≤C else (C+26*D)%52=29 ∧ 3≤C) →
    ∀ k u : ℕ, 1≤k → Odd u → e=2^k*u →
    (if z=23 then k∉([12, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 31, 38, 39, 40, 50, 59, 66, 71, 74, 119, 124, 143, 146, 149]:List ℕ)
      else k∉([21, 22, 23, 29, 32, 34, 36, 38, 40, 43, 45, 49, 57, 64, 77, 80, 93, 96, 275]:List ℕ)) →
    let S := (z^(2^k)+1).primeFactors.erase 2
    let T := S.filter fun q : ℕ => (q:ZMod z) = -3
    2*S.card + 2*u.divisors.card + B.card ≤ a →
    (if z=23 then T.card%11=4 else T.card%26=3) →
    (∀ q∈T, 2^(k+1)∣q-1 ∧ ¬2^(k+2)∣q-1) →
    (∀ q : ℕ, q∈S → (q:ZMod (z^2)) = -1 ∨ (q:ZMod (z^2)) = 1 ∨ (q:ZMod (z^2)) = -3) →
    (if z=23 then T.card%253=114 else T.card%1378=1199) → a≤A

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1.H2 := by
  rintro ⟨A, fork⟩ ⟨A', many⟩
  refine ⟨max A A', ?_⟩
  intro n z hn hz rep
  dsimp only
  intro h20 h28 h4 height cong mixed deep budget divbudget extra closed log
  let e := n.factorization z
  let Q := (z^e+1).primeFactors.erase 2
  have zp : z.Prime := by rcases hz with rfl | rfl <;> decide
  obtain ⟨zn, simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have zm := Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩
  have ep : 0<e := zp.factorization_pos_of_dvd hn.2.ne' zn
  obtain ⟨k,u,hu,eu⟩ := Nat.exists_eq_two_pow_mul_odd ep.ne'
  have hk : 1≤k := by
    by_contra! h
    have := Nat.odd_iff.mp hu
    rw [show k=0 by omega, pow_zero,one_mul] at eu
    change 2048∣e at height
    omega
  let S := (z^(2^k)+1).primeFactors.erase 2
  let T := S.filter fun q : ℕ => (q:ZMod z) = -3
  have sub : z^(2^k)+1 ∣ z^e+1 := by
    rw [eu,pow_mul]
    simpa using hu.nat_add_dvd_pow_add_pow (z^(2^k)) 1
  obtain ⟨hP,E⟩ := kernel_balance_one hn zm (by omega) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨children,_,_,_,_,square,root,_⟩ := facts hP (prime_dvd_prime_pow zp) E
  obtain ⟨_,_,five,three⟩ := setup5 hP zp (by omega) E h4
  have off (q : ℕ) (qd : q∣z^e+1) : q∉({z}:Finset ℕ) := by
    rw [mem_singleton]
    intro eqz; subst q
    exact zp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self _ ep.ne')).mp qd)
  have sq : Squarefree (z^(2^k)+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp d
    by_cases q2 : q=2
    · subst q
      obtain ⟨v,hv⟩ : 2∣2^k := dvd_pow_self 2 (by omega : k≠0)
      have mod4 : z^2 ≡ 1 [MOD 4] := by rcases hz with rfl | rfl <;> decide
      have m : z^(2^k) ≡ 1 [MOD 4] := by
        rw [hv,pow_mul]
        simpa using mod4.pow v
      change z^(2^k)%4=1 at m
      omega
    have dd := d.trans sub
    have fail := S_sq hP (prime_dvd_prime_pow zp) E qp q2 (off q ((dvd_mul_right q q).trans dd))
    exact fail (((show q*q∣1+z^e by simpa [add_comm] using dd).mul_left _).mul_right _)
  have full (q : ℕ) (qm : q∈S) : q∈Q := by
    obtain ⟨q2,mm⟩ := mem_erase.mp qm
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mm
    exact mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨qp,qd.trans sub,by positivity⟩⟩
  have combined : 2*S.card + 2*u.divisors.card +
      ((2^padicValNat 2 n+1).primeFactors.erase z).card ≤ padicValNat 2 n := by
    have card := layer_card (z:=z) (k:=k) (Q:=Q) (S:=S) hu (fun _ h => full _ h)
      (fun _ h => Nat.dvd_of_mem_primeFactors (mem_of_mem_erase h)) (by
        intro d hd
        obtain ⟨q,qp,q2,_,qd,ord⟩ :=
          MixedDivisorRoots.unitary_all_layers hn zp (by omega) rep hk hu eu d hd
        exact ⟨q,mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨qp,qd,by positivity⟩⟩,ord⟩)
    change 2*Q.card+_+2 ≤ _ at budget
    omega
  have ret (q : ℕ) (qm : q∈S) (nz : ¬z∣q+1) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (rd : r∣q+1) :
      z∣r+1 := by
    by_contra miss
    exact closed ⟨q,r,full q qm,nz,rp,r2,rd,miss⟩
  have res (q : ℕ) (qm : q∈S) : q%8=1 ∧ 5<q := by
    obtain ⟨q2,mm⟩ := mem_erase.mp (full q qm)
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mm
    have := cong q qp q2 qd
    have ge := qp.two_le
    omega
  have cl (q : ℕ) (qm : q∈S) : (q:ZMod z) = -1 ∨ (q:ZMod z) = 1 ∨ (q:ZMod z) = -3 :=
    shift_classes (res q qm).1 (fun h => h) (ret q qm)
  have sieved : if z=23 then k∉([12, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 31, 38, 39, 40, 50, 59, 66, 71, 74, 119, 124, 143, 146, 149]:List ℕ) else k∉([21, 22, 23, 29, 32, 34, 36, 38, 40, 43, 45, 49, 57, 64, 77, 80, 93, 96, 275]:List ℕ) := by
    rcases hz with rfl | rfl
    · exact sieve23 k cl
    · exact sieve53 k cl
  have base := base_count hz (root_product hz (dvd_refl z) S
    (layer_product hz hk (dvd_pow_self _ (by decide : 2≠0)) sq) cl)
  have levels (q : ℕ) (qm : q∈T) : 2^(k+1)∣q-1 ∧ ¬2^(k+2)∣q-1 := by
    obtain ⟨qS,hq⟩ := mem_filter.mp qm
    obtain ⟨q2,mm⟩ := mem_erase.mp (full q qS)
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mm
    change q∣z^e+1 at qd
    rw [eu] at qd
    exact ⟨SuccessorSieve.donor_congruence (dvd_mul_right (2^k) u) qp q2 qd,
      root_level z q k u hz qp hu hk qd hq q2⟩
  by_cases lifted : ∀ q : ℕ, q∈S → (q:ZMod (z^2)) = -1 ∨ (q:ZMod (z^2)) = 1 ∨ (q:ZMod (z^2)) = -3
  · have count := lifted_count hz base (root_product hz (dvd_pow_self z (by decide : 2≠0)) S
      (layer_product hz hk (dvd_refl _) sq) lifted)
    exact (many n z hn hz rep h20 h28 h4 height cong mixed deep budget divbudget extra closed log
      k u hk hu eu sieved combined base levels lifted count).trans (le_max_right _ _)
  push Not at lifted
  obtain ⟨q,qm,miss⟩ := lifted
  obtain ⟨q2,mm⟩ := mem_erase.mp (full q qm)
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mm
  have qP := root q qp q2 (off q qd) (by simpa [add_comm] using qd)
  have pair := lift_or_pair hz qP qp (res q qm).1 (res q qm).2 children five three square (ret q qm)
  have out := pair.resolve_left (by simpa only [not_or] using miss)
  exact (fork n z hn hz rep h20 h28 h4 height cong mixed deep budget divbudget extra closed log
    k u hk hu eu sieved combined base levels ⟨q,qm,by simpa only [not_or] using miss,out⟩).trans
    (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1
