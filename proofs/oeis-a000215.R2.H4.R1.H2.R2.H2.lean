import OMAReductions.R_oeis_a000215_R2_H4_R1_H2_R2

-- Source for pow_period and mersenne_dvd_iff: merged A000215 reductions, Apache-2.0.
open OMA.R_oeis_a000215_R2 OMA.R_oeis_a000215_R2_H4_R1

-- The order, geometric-sum and factor-exclusion lemmas below are adapted from
-- the merged proofs/oeis-a000215.R2.H4.R1.H2.R1.H1.lean, Apache-2.0.
-- Order argument by @liangzhang44, modular certificates there by @BAIPIAOKER.
-- The fixed factorization data for 2^1620+1 use FactorDB record 1000000000012151644.
-- The certificate checks require only modular powers, gcds and product identities.

private theorem high_order {o t p j k : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hbig : o ∣ t * p ^ (j + k)) (hsmall : ¬ o ∣ t * p ^ j) : p ^ (j + 1) ∣ o := by
  have ho : o ≠ 0 := by
    intro h
    subst o
    exact (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne' (zero_dvd_iff.mp hbig)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
  have hmt : m ∣ t := by
    have hcop := Nat.Coprime.pow_right (j + k) ((hp.coprime_iff_not_dvd.mpr hm).symm)
    exact hcop.dvd_of_dvd_mul_right ((dvd_mul_left m (p ^ a)).trans hbig)
  have ha : j + 1 ≤ a := by
    by_contra! h
    apply hsmall
    rw [mul_comm t (p ^ j)]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) hmt
  exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) m

-- The merged R2.H4.R1 proves the case j = 1.
private theorem geom_prime (t p j k q : ℕ) (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) :
    q ≡ 1 [MOD p ^ (j + 1)] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hsum
  by_cases hb : (2 : ZMod q) ^ (t * p ^ j) = 1
  · simp [hb] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))).elim
  have hbpow : ((2 : ZMod q) ^ (t * p ^ j)) ^ (p ^ k) = 1 := by
    have h := geom_sum_mul ((2 : ZMod q) ^ (t * p ^ j)) (p ^ k)
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_mul, mul_assoc, ← pow_add] at hbpow
  have two0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne'] at hbpow
    exact zero_ne_one hbpow
  have od := orderOf_dvd_of_pow_eq_one hbpow
  have nd : ¬ orderOf (2 : ZMod q) ∣ t * p ^ j := fun h => hb (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ((Nat.modEq_iff_dvd' hq.one_le).mpr
    ((high_order ht hp od nd).trans (ZMod.orderOf_dvd_card_sub_one two0))).symm

private theorem geom_divisor (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (hd : v ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) : v ≡ 1 [MOD p ^ (j + 1)] := by
  induction v using Nat.recOnMul with
  | zero => simp at hn
  | one => rfl
  | prime q hq => exact geom_prime t p j k q ht hp hq (by rintro rfl; exact hn dvd_rfl) hd
  | mul a b ia ib =>
    have da : a ∣ a * b := dvd_mul_right _ _
    have db : b ∣ a * b := dvd_mul_left _ _
    simpa using (ia (fun h => hn (h.trans da)) (da.trans hd)).mul
      (ib (fun h => hn (h.trans db)) (db.trans hd))

theorem split_test (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    ∃ w d : ℕ, v = w * d ∧ d ∣ 2 ^ (t * p ^ j) - 1 ∧
      w ≡ 1 [MOD p ^ (j + 1)] ∧ d = v.gcd (2 ^ (t * p ^ j) - 1) := by
  let G := ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i
  have hG : G * (2 ^ (t * p ^ j) - 1) = 2 ^ (t * p ^ (j + k)) - 1 := by
    rw [pow_add, ← mul_assoc, pow_mul 2 (t * p ^ j) (p ^ k)]
    exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w, d, hw, hd, hwd⟩ := exists_dvd_and_dvd_of_dvd_mul (hG.symm ▸ h)
  have hwv : w ∣ v := ⟨d, hwd⟩
  have cop : w.Coprime (2 ^ (t * p ^ j) - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqw hqd
    have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr (hqw.trans hw)
    dsimp [G] at hsum
    push_cast at hsum
    have he := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hqd
    rw [← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    rw [he.symm] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    exact hn (eq ▸ hqw.trans hwv)
  have hgd : v.gcd (2 ^ (t * p ^ j) - 1) = d := hwd ▸ Nat.gcd_mul_of_coprime_of_dvd cop hd
  exact ⟨w, d, hwd, hd, geom_divisor t p j k w ht hp (fun h => hn (h.trans hwv)) hw, hgd.symm⟩


/-- If v divides 2^(t p^(j+k)) - 1 and p does not divide v, then the part of v inside
    2^(t p^j) - 1 is congruent to v modulo p^(j+1). -/
theorem gcd_level (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
  obtain ⟨w, d, hwd, _, hw, hgd⟩ := split_test t p j k v ht hp hn h
  rw [← hgd]
  have h1 := hw.mul_right d
  rw [one_mul, ← hwd] at h1
  exact h1.symm

private abbrev Cong (m a b : Nat) : Prop := a % m = b % m

private theorem congMul {m a b c d : Nat} (ab : Cong m a b) (cd : Cong m c d) :
    Cong m (a*c) (b*d) := by
  show (a*c)%m = (b*d)%m
  rw [Nat.mul_mod a c, Nat.mul_mod b d, ab, cd]

private theorem congPow {m a b : Nat} (ab : Cong m a b) (e : Nat) :
    Cong m (a^e) (b^e) := by
  show (a^e)%m = (b^e)%m
  rw [Nat.pow_mod a, Nat.pow_mod b, ab]

private theorem congLower {m n a b : Nat} (h : n ∣ m) (ab : Cong m a b) :
    Cong n a b := by
  have w := congrArg (fun z => z % n) ab
  simpa only [Cong, Nat.mod_mod_of_dvd _ h] using w

private theorem congOne {d x : Nat} (hx : 0 < x) (h : d ∣ x-1) : Cong d x 1 := by
  obtain ⟨v,hv⟩ := h
  have hv' : x = 1 + v*d := by rw [Nat.mul_comm] at hv; omega
  simp [Cong, hv']

private theorem dvdPred {d x : Nat} (h : Cong d x 1) : d ∣ x-1 := by
  by_cases hsmall : d ≤ 1
  · have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl
    · have hx : x = 1 := by simpa only [Cong, Nat.mod_zero] using h
      subst x
      decide
    · exact Nat.one_dvd _
  · have hmod : x % d = 1 := by
      simpa only [Cong, Nat.mod_eq_of_lt (show 1 < d by omega)] using h
    refine ⟨x/d, ?_⟩
    have := Nat.mod_add_div x d
    omega

/-- Bounded-depth square-and-multiply; the exponent bound justifies its recursion. -/
private def modPow (m b e : Nat) : Nat → Nat
  | 0 => 1%m
  | f+1 =>
    let s := modPow m b (e/2) f
    (s*s*((b%m)^(e%2)))%m

private theorem modPow_eq (m b : Nat) (f : Nat) :
    ∀ e : Nat, e < 2^f → modPow m b e f = b^e %m := by
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    simp [modPow]
  | succ f ih =>
    intro e he
    have hh : e/2 < 2^f := by rw [Nat.pow_succ] at he; omega
    simp only [modPow, ih _ hh]
    have hrem : e/2 + e/2 + e%2 = e := by omega
    have hbase : Cong m (b%m) b := by simp [Cong]
    have hhalf : Cong m (b^(e/2)%m) (b^(e/2)) := by simp [Cong]
    have hc := congMul (congMul hhalf hhalf) (congPow hbase (e%2))
    simpa only [Cong, ← Nat.pow_add, hrem] using hc

private theorem excludeFactor {a s q e t : Nat}
    (apos : 0 < a) (spos : 0 < s) (hs : Cong q (s^e) 1)
    (ha : Nat.Coprime (a^e %q - 1) q) : Nat.Coprime (a*s^t-1) q := by
  let d := Nat.gcd (a*s^t-1) q
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hx : Cong d (a*s^t) 1 :=
    congOne (Nat.mul_pos apos (Nat.pow_pos spos)) (Nat.gcd_dvd_left _ _)
  have hc : Cong d ((s^e)^t) 1 := by
    simpa using congPow (congLower hdq hs) t
  have hxe : Cong d (a^e*(s^e)^t) 1 := by
    simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm t e] using congPow hx e
  have heq : Cong d (a^e*(s^e)^t) (a^e) := by
    simpa using congMul (a:=a^e) (b:=a^e) (m:=d) rfl hc
  have hre : Cong d (a^e %q) 1 := by
    show (a^e%q)%d = 1%d
    rw [Nat.mod_mod_of_dvd _ hdq]
    exact Eq.trans (Eq.symm heq) hxe
  have hd1 : d ∣ 1 := ha.gcd_eq_one ▸ Nat.dvd_gcd (dvdPred hre) hdq
  exact Nat.eq_one_of_dvd_one hd1

private def factorOK (a s : Nat) (qe : Nat × Nat) : Bool :=
  decide (qe.2 < 2^(qe.2.log2 + 1) ∧ modPow qe.1 s qe.2 (qe.2.log2 + 1) = 1%qe.1 ∧
    Nat.Coprime (modPow qe.1 a qe.2 (qe.2.log2 + 1) - 1) qe.1)

private theorem excludeAll {a s : Nat} (apos : 0 < a) (spos : 0 < s)
    (t : Nat) (L : List (Nat × Nat)) (ht : L.all (factorOK a s) = true) :
    Nat.Coprime (a*s^t-1) ((L.map Prod.fst).prod) := by
  induction L with
  | nil => simp
  | cons v vs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ht
    rcases ht with ⟨hv, hvs⟩
    have hcheck : v.2 < 2^(v.2.log2 + 1) ∧ modPow v.1 s v.2 (v.2.log2 + 1) = 1%v.1 ∧
        Nat.Coprime (modPow v.1 a v.2 (v.2.log2 + 1) - 1) v.1 := of_decide_eq_true hv
    obtain ⟨he, hs, ha⟩ := hcheck
    rw [modPow_eq _ _ _ _ he] at hs ha
    exact (excludeFactor apos spos hs ha).mul_right (ih hvs)

private theorem adjacent {x : Nat} (hx : 0 < x) : Nat.Coprime (x-1) x := by
  show Nat.gcd (x-1) x = 1
  conv => lhs; rhs; rw [show x = (x-1)+1 by omega]
  simp

private theorem classFails {k r j F Q B : ℕ} (L : List (ℕ × ℕ))
    (hk : k % 48 = r) (hj : j + 1 ≤ k)
    (hb : B ∣ (40*3^r)^5)
    (hF : Cong F (40*3^r) 1) (hS : Cong F (3^48) 1)
    (hsplit : 2^(40*3^j)-1 = (B*(L.map Prod.fst).prod)*(F*Q))
    (hcert : L.all (factorOK (40*3^r) (3^48)) = true)
    (hposQ : 0 < Q)
    (hres : ∀ i : Fin (Q+1), i.val ∣ Q →
      (F*i.val) % (3^(j+1)) ≠ 3^(j+1)-1) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 := by
  intro hd
  let x := 40*3^k
  have hx : 0 < x := by dsimp [x]; positivity
  have dx := (Nat.sub_one_dvd_pow_sub_one x 4).trans hd
  have hx3 : 3 ∣ x := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : k ≠ 0)) 40
  have hn : ¬ 3 ∣ x-1 := fun h => Nat.prime_three.not_dvd_one (by
    have z := Nat.dvd_sub hx3 h
    rwa [show x-(x-1)=1 by omega] at z)
  have level := gcd_level 40 3 j (k-j) (x-1) (by decide) Nat.prime_three hn
    (by rw [show j+(k-j)=k by omega]; exact dx)
  have xm : 3^(j+1) ∣ x := dvd_mul_of_dvd_right (pow_dvd_pow 3 hj) 40
  have hm : 0 < 3^(j+1) := by positivity
  have xrem := Nat.mod_eq_zero_of_dvd xm
  have nrem : (x-1)%(3^(j+1)) = 3^(j+1)-1 := by
    let m := 3^(j+1)
    change (x-1)%m = m-1
    calc
      (x-1)%m = ((x-1)+m)%m := (Nat.add_mod_right _ _).symm
      _ = (x+(m-1))%m := by rw [show (x-1)+m=x+(m-1) by dsimp [m]; omega]
      _ = m-1 := by rw [← Nat.mod_add_mod, show x%m=0 from xrem, zero_add,
                        Nat.mod_eq_of_lt (Nat.sub_lt hm (by decide))]
  have eqk : r+48*(k/48)=k := hk ▸ Nat.mod_add_div k 48
  have ex : x = (40*3^r)*(3^48)^(k/48) := by
    dsimp only [x]; rw [← pow_mul, mul_assoc, ← pow_add, eqk]
  have hxy := adjacent hx
  have ha : 40*3^r ∣ x := ex ▸ dvd_mul_right _ _
  have hB : (x-1).Coprime B := ((hxy.coprime_dvd_right ha).pow_right 5).coprime_dvd_right hb
  have hL : (x-1).Coprime (L.map Prod.fst).prod := by
    rw [ex]
    exact excludeAll (by positivity) (by positivity) _ _ hcert
  have hf : F ∣ x-1 := dvdPred (by rw [ex]; simpa using congMul hF (congPow hS (k/48)))
  obtain ⟨v,hv⟩ := hf
  change (x-1).gcd (2^(40*3^j)-1) % (3^(j+1)) = (x-1) % (3^(j+1)) at level
  rw [nrem, hsplit, (hB.mul_right hL).symm.gcd_mul_left_cancel_right, hv, Nat.gcd_mul_left] at level
  have dv := Nat.gcd_dvd_right v Q
  exact hres ⟨v.gcd Q, by have := Nat.le_of_dvd hposQ dv; omega⟩ dv level

private def factors1 : List (ℕ × ℕ) :=
  [(11, 5),
   (13, 1),
   (31, 5),
   (41, 1),
   (61, 5),
   (151, 25),
   (241, 5),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked1 : (factors1.all (factorOK (40*3^1) (3^48))) = true := by
  decide +kernel

private theorem case1 {k : ℕ} (hk : k % 48 = 1) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 1) (j := 1) (F := 119) (Q := 331) (B := 225)
    factors1 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked1 (by decide) (by decide +kernel)

private def factors4 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (13, 1),
   (17, 1),
   (61, 5),
   (151, 25),
   (241, 5),
   (331, 55),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked4 : (factors4.all (factorOK (40*3^4) (3^48))) = true := by
  decide +kernel

private theorem case4 {k : ℕ} (hk : k % 48 = 4) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 4) (j := 1) (F := 41) (Q := 31) (B := 225)
    factors4 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked4 (by decide) (by decide +kernel)

private def factors12 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (17, 1),
   (31, 5),
   (61, 5),
   (151, 25),
   (241, 5),
   (331, 55),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked12 : (factors12.all (factorOK (40*3^12) (3^48))) = true := by
  decide +kernel

private theorem case12 {k : ℕ} (hk : k % 48 = 12) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 12) (j := 1) (F := 533) (Q := 1) (B := 225)
    factors12 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked12 (by decide) (by decide +kernel)

private def factors17 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (13, 1),
   (31, 5),
   (41, 1),
   (61, 5),
   (73, 1),
   (109, 9),
   (151, 25),
   (163, 27),
   (181, 15),
   (241, 5),
   (271, 5),
   (331, 55),
   (433, 9),
   (541, 45),
   (631, 105),
   (811, 135),
   (1297, 27),
   (1321, 55),
   (1621, 15),
   (2161, 9),
   (2593, 27),
   (3889, 27),
   (6481, 1),
   (9721, 405),
   (15121, 9),
   (21601, 225),
   (23311, 3885),
   (30241, 63),
   (32401, 675),
   (38737, 807),
   (49681, 207),
   (54001, 1125),
   (61681, 257),
   (71119, 11853),
   (87211, 969),
   (135433, 5643),
   (246241, 2565),
   (262657, 304),
   (279073, 2907),
   (348031, 58005),
   (537841, 11205),
   (3618757, 100521),
   (6876901, 573075),
   (8935921, 12411),
   (18837001, 261625),
   (29247661, 812435),
   (30433969, 634041),
   (33975937, 117972),
   (74967931, 2498931),
   (97685839, 5426991),
   (106979941, 8914995),
   (168410989, 14034249),
   (272010961, 1888965),
   (1164777409, 12133098),
   (1511474581, 13995135),
   (2437880491, 406313415),
   (2458695061, 204891255),
   (3934029061, 36426195),
   (4562284561, 19009519),
   (4977454861, 414787905),
   (168692292721, 3514422765),
   (201519653761, 2099163060),
   (448217524891, 74702920815),
   (3718266498433, 1075887297),
   (9893662806061, 164894380101),
   (10360573664851, 1726762277475),
   (49971617830801, 1041075371475),
   (134921168163073, 702714417516),
   (138991501037953, 120652344651),
   (165041853060421, 654927988335),
   (385838642647891, 64306440441315),
   (1117180440577441, 3879098752005),
   (1174029487714513, 69683611569),
   (1969543281137041, 13677383896785),
   (11096527935003481, 462355330625145),
   (166242935471754241, 1731697244497440),
   (469775495062434961, 9786989480467395),
   (1583423452213582178911805893942695192421, 26390390870226369648530098232378253207),
   (4343952637722706853771280086533392805261, 361996053143558904480940007211116067105),
   (17645665556213400107370602081155737281406841, 735236064842225004473775086714822386725285),
   (154035089370137484864081402858350346692808001, 802266090469466067000423973220574722358375),
   (47322686948898415351505582462576221839235677646571281, 985889311435383653156366301303671288317409950970235),
   (2758029162764413473796132384610604416245159688696894373040788827898314390726309349568814020307648994986010744826621927581701469367190614346905485042449945153642200926361673974732311475333676695258995643201, 28729470445462640352043045673027129335887080090592649719174883623940774903399055724675146044871343697770945258610645078976056972574902232780265469192186928683772926316267437236794911201392465575614537950)]

set_option maxRecDepth 8192 in
private theorem checked17 : (factors17.all (factorOK (40*3^17) (3^48))) = true := by
  decide +kernel

private theorem case17 {k : ℕ} (hk : k % 48 = 17) (hj : 5 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 17) (j := 4) (F := 17) (Q := 703) (B := 6075)
    factors17 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked17 (by decide) (by decide +kernel)

private def factors20 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (13, 1),
   (17, 1),
   (31, 5),
   (61, 5),
   (151, 25),
   (241, 5),
   (331, 55),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked20 : (factors20.all (factorOK (40*3^20) (3^48))) = true := by
  decide +kernel

private theorem case20 {k : ℕ} (hk : k % 48 = 20) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 20) (j := 1) (F := 41) (Q := 1) (B := 225)
    factors20 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked20 (by decide) (by decide +kernel)

private def factors28 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (13, 1),
   (17, 1),
   (61, 5),
   (151, 25),
   (241, 5),
   (331, 55),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked28 : (factors28.all (factorOK (40*3^28) (3^48))) = true := by
  decide +kernel

private theorem case28 {k : ℕ} (hk : k % 48 = 28) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 28) (j := 1) (F := 41) (Q := 31) (B := 225)
    factors28 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked28 (by decide) (by decide +kernel)

private def factors33 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (31, 5),
   (41, 1),
   (61, 5),
   (151, 25),
   (241, 5),
   (331, 55),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked33 : (factors33.all (factorOK (40*3^33) (3^48))) = true := by
  decide +kernel

private theorem case33 {k : ℕ} (hk : k % 48 = 33) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 33) (j := 1) (F := 221) (Q := 1) (B := 225)
    factors33 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked33 (by decide) (by decide +kernel)

private def factors36 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (17, 1),
   (31, 5),
   (61, 5),
   (151, 25),
   (241, 5),
   (331, 55),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked36 : (factors36.all (factorOK (40*3^36) (3^48))) = true := by
  decide +kernel

private theorem case36 {k : ℕ} (hk : k % 48 = 36) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 36) (j := 1) (F := 533) (Q := 1) (B := 225)
    factors36 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked36 (by decide) (by decide +kernel)

private def factors44 : List (ℕ × ℕ) :=
  [(7, 1),
   (11, 5),
   (13, 1),
   (17, 1),
   (31, 5),
   (61, 5),
   (151, 25),
   (241, 5),
   (331, 55),
   (1321, 55),
   (61681, 257),
   (4562284561, 19009519)]

set_option maxRecDepth 8192 in
private theorem checked44 : (factors44.all (factorOK (40*3^44) (3^48))) = true := by
  decide +kernel

private theorem case44 {k : ℕ} (hk : k % 48 = 44) (hj : 2 ≤ k) :
    ¬ (40*3^k)^4-1 ∣ 2^(40*3^k)-1 :=
  classFails (r := 44) (j := 1) (F := 41) (Q := 1) (B := 225)
    factors44 hk hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked44 (by decide) (by decide +kernel)

private theorem badMod {x q a b c : ℕ} (hx : 0 < x)
    (hfour : x ^ 4 ≡ 1 [MOD q]) (he : x ≡ a [MOD b])
    (hper : 2 ^ b ≡ 1 [MOD q]) (ha : a < b) (hc : 2 ^ a % q = c) (hn : c ≠ 1 % q) :
    ¬ x ^ 4 - 1 ∣ 2 ^ x - 1 := by
  intro hd
  have hq := ((Nat.modEq_iff_dvd' (Nat.pow_pos hx : 0 < x ^ 4)).mp hfour.symm).trans hd
  have hh := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := x))).mpr hq
  have hx' : x % b = a := Eq.trans he (Nat.mod_eq_of_lt ha)
  have hpow := pow_period 2 x b q hper
  rw [hx'] at hpow
  exact hn (hc.symm.trans (hpow.symm.trans hh.symm))

private theorem fromPeriod {p k q r P : ℕ} (hk : k % P = r)
    (hp : (p ^ P : ℕ) ≡ 1 [MOD q]) :
    40 * p ^ k ≡ 40 * p ^ r [MOD q] := by
  simpa only [hk] using (pow_period p k P q hp).mul_left 40

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H2_R2.H2 := by
  intro p k hk cases
  rcases cases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, he, h, hl⟩ | ⟨rfl, h, hl⟩
  · by_cases h1 : k = 1
    · subst k
      exact fun hd => (by decide : ¬ 121 ∣ 2^(40*3^1)-1)
        ((by decide : 121 ∣ (40*3^1)^4-1).trans hd)
    have hrs : k % 48 = 1 ∨ k % 48 = 4 ∨ k % 48 = 12 ∨ k % 48 = 17 ∨ k % 48 = 20 ∨ k % 48 = 28 ∨ k % 48 = 33 ∨ k % 48 = 36 ∨ k % 48 = 44 := by omega
    rcases hrs with h1 | h4 | h12 | h17 | h20 | h28 | h33 | h36 | h44
    · exact case1 h1 (by omega)
    · exact case4 h4 (by omega)
    · exact case12 h12 (by omega)
    · exact case17 h17 (by omega)
    · exact case20 h20 (by omega)
    · exact case28 h28 (by omega)
    · exact case33 h33 (by omega)
    · exact case36 h36 (by omega)
    · exact case44 h44 (by omega)
  · have h4 : k % 2 = 1 := by omega
    have x4 : (40 * 31 ^ k) ^ 4 ≡ 1 [MOD 13] := by
      rw [mul_pow, ← pow_mul, mul_comm k 4, pow_mul]
      exact ((show (31 : ℕ) ^ 4 ≡ 1 [MOD 13] by decide).pow k |>.mul_left (40 ^ 4)).trans
        (by simp; decide)
    exact badMod (by positivity) x4
      ((fromPeriod (q := 12) (p := 31) h4 (by decide)).trans (by decide : 40*31^1 ≡ 4 [MOD 12]))
      (by decide) (by decide) (by decide : 2^4%13=3) (by decide)
  · have h6 : k % 6 = 2 := by omega
    have x4 := (fromPeriod (q := 7) (p := 173) h6 (by decide)).pow 4
    exact badMod (by positivity) (x4.trans (by decide : (40*173^2)^4 ≡ 1 [MOD 7]))
      ((fromPeriod (q := 3) (p := 173) he (by decide)).trans (by decide : 40*173^0 ≡ 1 [MOD 3]))
      (by decide) (by decide) (by decide : 2^1%7=2) (by decide)
  · have h6 : k % 6 = 1 := by omega
    have x4 := (fromPeriod (q := 223) (p := 38317) h6 (by decide)).pow 4
    intro hd
    have hx : 0 < 40 * 38317 ^ k := by positivity
    have hq := ((Nat.modEq_iff_dvd' (Nat.pow_pos hx : 0 < (40 * 38317 ^ k) ^ 4)).mp
      (x4.trans (by decide : (40*38317^1)^4 ≡ 1 [MOD 223])).symm).trans hd
    let : Fact (Nat.Prime 37) := ⟨by decide⟩
    have ord : orderOf (2 : ZMod 223) = 37 := orderOf_eq_prime
      (by decide +kernel) (by decide +kernel : (2 : ZMod 223) ≠ 1)
    have h37 := orderOf_dvd_of_pow_eq_one ((mersenne_dvd_iff _ _).mp hq)
    rw [ord] at h37
    have hp : (37 : ℕ).Prime := by decide
    rcases hp.dvd_mul.mp h37 with h | h
    · exact (by decide : ¬ 37 ∣ 40) h
    · exact (by decide : ¬ 37 ∣ 38317) (hp.dvd_of_dvd_pow h)
