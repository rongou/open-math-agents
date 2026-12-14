import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
def _oma_src_stmt : Prop := ∀ x : ℕ, 4 < x → 16 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 16 * p ^ k →
      (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4)) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 32 * p ^ k →
      (p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨
      (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨
      (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨ (p = 715827883 ∧ k % 32 = 5)) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 32 * p ^ k) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)





-- Exponent-stripping lemma by liangzhang44.
-- uses note #843961
-- uses note #843970
namespace HaslerPowerStrip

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



end HaslerPowerStrip

namespace HaslerFamilies

private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let ds := subproducts ps; ds ++ ds.map (p * ·)

private theorem mem_subproducts (ps : List ℕ) (hp : ∀ q ∈ ps, Nat.Prime q)
    (d : ℕ) (hd : d ∣ ps.prod) : d ∈ subproducts ps := by
  induction ps generalizing d with
  | nil => simpa [subproducts] using Nat.dvd_one.mp hd
  | cons q qs ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hmem := ih (fun l hl => hp l (by simp [hl])) b hb
    rcases (Nat.dvd_prime (hp q (by simp))).mp ha with rfl | rfl
    · exact List.mem_append_left _ (by simpa using hmem)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hmem, rfl⟩)

private theorem periodic (a n period q : ℕ) (h : a ^ period ≡ 1 [MOD q]) :
    a ^ n ≡ a ^ (n % period) [MOD q] := by
  have eq : a ^ n = (a ^ period) ^ (n / period) * a ^ (n % period) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [eq]
  simpa using (h.pow (n / period)).mul_right (a ^ (n % period))

private theorem parts {x : ℕ} (hx : 0 < x) :
    x - 1 ∣ x ^ 4 - 1 ∧ x ^ 2 + 1 ∣ x ^ 4 - 1 := by
  have h : (x - 1) * (x + 1) * (x ^ 2 + 1) = x ^ 4 - 1 := by
    zify [hx, Nat.one_le_pow 4 x hx]
    ring
  rw [← h]
  exact ⟨(dvd_mul_right _ _).trans (dvd_mul_right _ _), dvd_mul_left _ _⟩

private theorem gcd_residue {t p k v : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hn : ¬ p ∣ v) (hd : v ∣ 2 ^ (t * p ^ k) - 1) :
    v ≡ v.gcd (2 ^ t - 1) [MOD p] := by
  obtain ⟨w, d, hwd, _, hw, hg⟩ := HaslerPowerStrip.split_test t p 0 k v ht hp hn (by simpa using hd)
  have hw1 : w ≡ 1 [MOD p] := by simpa using hw
  calc v = w*d := hwd
       _ ≡ 1*d [MOD p] := hw1.mul_right d
       _ = _ := by simpa using hg

private theorem eleven_table : ∀ d ∈ subproducts [3,5,17,257,65537],
    5 ∣ d → d % 11 = 1 → 17 ∣ d ∧ 257 ∣ d := by decide +kernel

set_option maxRecDepth 8192 in
/-- No number x = 32 * 11^k satisfies Hasler's divisibility condition. -/
theorem exclude32_11 (k : ℕ) :
    ¬ ((32 * 11 ^ k : ℕ) ^ 4 - 1 ∣ 2 ^ (32 * 11 ^ k) - 1) := by
  cases k with
  | zero => decide
  | succ n =>
    let k := n + 1
    let x := 32 * 11 ^ k
    change ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)
    intro h
    have h0 : 0 < x := by dsimp [x]; positivity
    have hx : x ≡ 0 [MOD 11] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self 11 (Nat.succ_ne_zero n)) _)
    have hy : x^2+1 ≡ 1 [MOD 11] := by simpa using (hx.pow 2).add_right 1
    have hx5 : x ≡ 2 [MOD 5] := by
      have hp := (show 11 ≡ 1 [MOD 5] by decide).pow k
      simpa [x] using (show 32 ≡ 2 [MOD 5] by decide).mul hp
    have hy5 : 5 ∣ x^2+1 := Nat.modEq_zero_iff_dvd.mp (((hx5.pow 2).add_right 1).trans (by decide))
    let d := (x^2+1).gcd (2^32-1)
    have hy11 : ¬ 11 ∣ x^2+1 := by intro h'; exact (by decide : ¬ 1 ≡ 0 [MOD 11]) (hy.symm.trans (Nat.modEq_zero_iff_dvd.mpr h'))
    have hg : x^2+1 ≡ d [MOD 11] := gcd_residue (t:=32) (k:=k) (by decide) (by decide) hy11 ((parts h0).2.trans h)
    have dm := mem_subproducts [3,5,17,257,65537] (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro q h; rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num) d (Nat.gcd_dvd_right ..)
    obtain ⟨h17,h257⟩ := eleven_table d dm (Nat.dvd_gcd hy5 (by decide)) (hy.symm.trans hg).symm
    have lift (q : ℕ) (pd : q ∣ d) (per : 11^64 ≡ 1 [MOD q]) :
        q ∣ (32*11^(k%64))^2+1 := by
      have test := (((periodic 11 k 64 q per).mul_left 32).pow 2).add_right 1
      exact Nat.modEq_zero_iff_dvd.mp (test.symm.trans (Nat.modEq_zero_iff_dvd.mpr (pd.trans (Nat.gcd_dvd_left ..))))
    have table : ∀ i : Fin 64, ¬ (17 ∣ (32*11^i.val)^2+1 ∧ 257 ∣ (32*11^i.val)^2+1) := by decide +kernel
    exact table ⟨k%64, Nat.mod_lt _ (by decide)⟩ ⟨lift _ h17 (by decide), lift _ h257 (by decide)⟩


private theorem gcd_lift {t k v : ℕ} (ht : 0 < t) (hn : ¬ 3 ∣ v)
    (hd : v ∣ 2 ^ (t * 3 ^ (1+k)) - 1) :
    v ≡ v.gcd (2 ^ (t*3) - 1) [MOD 9] := by
  obtain ⟨w, d, hwd, _, hw, hg⟩ := HaslerPowerStrip.split_test t 3 1 k v ht (by decide) hn hd
  have hw9 : w ≡ 1 [MOD 9] := hw
  calc v = w*d := hwd
       _ ≡ 1*d [MOD 9] := hw9.mul_right d
       _ = _ := by simpa using hg

/-- Binary modular exponentiation for the small, independently checked sieve tables. -/
private def modPow (a m n : ℕ) : ℕ :=
  if h : n = 0 then 1 % m else
    let half := modPow a m (n/2)
    ((half * half) % m * a^(n%2)) % m
termination_by n
decreasing_by omega

private theorem modPow_eq (a m n : ℕ) : modPow a m n = (a^n)%m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [modPow]
    split
    · next h => simp [h]
    · next h =>
      rw [ih (n/2) (by omega)]
      dsimp only
      rw [Nat.mul_mod_mod (a^(n/2)%m) (a^(n/2)) m, Nat.mod_mul_mod (a^(n/2)) (a^(n/2)) m, Nat.mod_mul_mod, ← pow_add, ← pow_add]
      congr 2
      omega

/-- Each pair (q,s) supplies a prime factor and a candidate exponent for
    checking the progression. Both period tests are verified in the kernel. -/
private def choices (t r L a : ℕ) (f : ℕ × ℕ) : List ℕ :=
  let (q,s) := f
  let y := t*3^r
  if modPow 3 q (a*s*L) = 1%q ∧ modPow y q (a*s) ≠ 1%q then [1]
  else if modPow 3 q (a*L) = 1%q ∧ modPow y q a = 1%q then [q]
  else [1,q]

private theorem transport (t k L e q : ℕ) (hp : 3^(e*L) ≡ 1 [MOD q]) :
    (t*3^k)^e ≡ (t*3^(k%L))^e [MOD q] := by
  simp only [mul_pow, ← pow_mul]
  rw [mul_comm k e, mul_comm (k%L) e, pow_mul, pow_mul]
  exact (periodic (3^e) k L q (by rwa [← pow_mul])).mul_left (t^e)

private theorem choices_sound (t k L a q s : ℕ) (ht : 0 < t) (hp : q.Prime) :
    ((t*3^k)^a-1).gcd q ∈ choices t (k%L) L a (q,s) := by
  let x := t*3^k
  let y := t*3^(k%L)
  let v := x^a-1
  have hx : 0 < x := Nat.mul_pos ht (by positivity)
  have hle : 1 ≤ x^a := Nat.one_le_pow _ _ hx
  have hg := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right v q)
  unfold choices
  simp only [modPow_eq]
  split
  · next hb =>
    rcases hg with h | h
    · simpa using h
    · have hv : q ∣ v := h ▸ Nat.gcd_dvd_left v q
      have one : x^a ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hle).mpr hv).symm
      have lifted : x^(a*s) ≡ 1 [MOD q] := by simpa only [pow_mul, one_pow] using one.pow s
      exact (hb.2 ((transport t k L (a*s) q hb.1).symm.trans lifted)).elim
  · split
    · next hf =>
      have one : x^a ≡ 1 [MOD q] := (transport t k L a q hf.1).trans hf.2
      exact List.mem_singleton.mpr (Nat.gcd_eq_right ((Nat.modEq_iff_dvd' hle).mp one.symm))
    · simpa [v,x] using hg

private def residues (t r L a : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | f :: fs => (choices t r L a f).flatMap
      (fun u => (residues t r L a fs).map (fun v => u*v%9))

private def primesProduct (fs : List (ℕ × ℕ)) := (fs.map Prod.fst).prod

private def admissible : List (ℕ × ℕ) → Prop
  | [] => True
  | (q,_)::fs => q.Prime ∧ q.Coprime (primesProduct fs) ∧ admissible fs

private theorem residues_sound (t k L a : ℕ) (ht : 0 < t) (fs : List (ℕ × ℕ)) (hf : admissible fs) :
    ((t*3^k)^a-1).gcd (primesProduct fs) % 9 ∈ residues t (k%L) L a fs := by
  induction fs with
  | nil => simp [primesProduct, residues]
  | cons f fs ih =>
    obtain ⟨q,s⟩ := f
    obtain ⟨hp, hc, ht'⟩ := hf
    let v := (t*3^k)^a-1
    change v.gcd (q*primesProduct fs)%9 ∈ _
    rw [hc.gcd_mul]
    apply List.mem_flatMap.mpr
    refine ⟨v.gcd q, choices_sound t k L a q s ht hp, List.mem_map.mpr ⟨_, ih ht', ?_⟩⟩
    exact Nat.mul_mod_mod _ _ _

private def primeOrders : List (ℕ × ℕ) :=
  [(5,4),(7,6),(13,3),(17,16),(97,48),(193,16),(241,120),(257,256),(673,168),
   (65537,65536),(22253377,11126688)]

private def sieveFactors (a : ℕ) := primeOrders.map fun (q,o) => (q,o / o.gcd (12*a))

private theorem good_factors (a : ℕ) : admissible (sieveFactors a) := by
  simp only [sieveFactors, primeOrders, List.map_cons, List.map_nil, admissible,
    primesProduct, List.prod_cons, List.prod_nil]
  norm_num

private def testExponent (r : ℕ) : ℕ := if r = 1 then 4 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem odd_table : ∀ i : Fin 12, i.val%2 = 1 →
    8 ∉ residues 32 i.val 12 (testExponent i.val) (sieveFactors (testExponent i.val)) := by
  decide +kernel

private theorem even32 (k : ℕ) (hk : k%2=0) : ¬ ((32*3^k)^4-1 ∣ 2^(32*3^k)-1) := by
  let x := 32*3^k
  intro h
  have form : x^4 ≡ 1 [MOD 41] := by
    have h1 := transport 32 k 2 4 41 (by decide)
    rw [hk] at h1
    exact h1.trans (by decide)
  have hx : 0<x := by dsimp [x]; positivity
  have d := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 4 x hx)).mp form.symm).trans h
  have one := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr d).symm
  have t : ∀ i : Fin 20, 2^i.val ≡ 1 [MOD 41] → 5 ∣ i.val := by decide
  have div5 := t ⟨x%20,Nat.mod_lt _ (by decide)⟩ ((periodic 2 x 20 41 (by decide)).symm.trans one)
  change 5 ∣ x%20 at div5
  have h5 : 5 ∣ x := by omega
  rcases (show Nat.Prime 5 by decide).dvd_mul.mp h5 with bad | bad
  · exact (by decide : ¬ 5 ∣ 32) bad
  · exact (by decide : ¬ 5 ∣ 3) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow bad)

/-- The remaining base-three case with cofactor 32 is impossible. -/
theorem exclude32_3 (k : ℕ) : ¬ ((32*3^k)^4-1 ∣ 2^(32*3^k)-1) := by
  obtain _ | _ | n := k
  · decide
  · decide
  let k := n+2
  by_cases he : k%2=0
  · exact even32 k he
  let x := 32*3^k
  let r := k%12
  let a := testExponent r
  let v := x^a-1
  change ¬ (x^4-1 ∣ 2^x-1)
  intro h
  have hx : 0 < x := by dsimp [x]; positivity
  have ha : a=4 ∨ a=1 := by by_cases hr : r=1 <;> simp [a,testExponent,hr]
  have h9 : x%9=0 := by dsimp [x,k]; rw [pow_add, ← Nat.mul_assoc]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_left 9 _)
  have vr : v%9=8 := by
    have hzero := (show x ≡ 0 [MOD 9] from h9).pow a
    rw [zero_pow (by omega)] at hzero
    change x^a%9=0 at hzero
    have pos := Nat.pow_pos hx (n:=a)
    dsimp [v]; omega
  have hv : v ∣ 2^x-1 := by
    rcases ha with ha | ha
    · simpa only [v,ha] using h
    · simpa only [v,ha,pow_one] using (parts hx).1.trans h
  have H : v ≡ v.gcd (2^96-1) [MOD 9] := gcd_lift (t:=32) (k:=n+1) (by decide) (by omega) (by simpa [x,k,show 1+(n+1)=n+2 by omega] using hv)
  have cop : Nat.Coprime 9 v := by
    rw [Nat.Coprime, Nat.gcd_rec 9 v, vr]
    decide
  have fac : 9 * primesProduct (sieveFactors a) = 2^96-1 := by simp only [primesProduct,sieveFactors,primeOrders,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; decide
  have same : v.gcd (2^96-1) = v.gcd (primesProduct (sieveFactors a)) := by
    rw [← fac, Nat.Coprime.gcd_mul_left_cancel_right _ cop]
  have hm : v.gcd (primesProduct (sieveFactors a))%9 = 8 := by rw [← same]; exact Eq.trans H.symm vr
  have cert := residues_sound 32 k 12 a (by decide) (sieveFactors a) (good_factors a)
  change v.gcd (primesProduct (sieveFactors a))%9 ∈ _ at cert
  rw [hm] at cert
  exact odd_table ⟨r, Nat.mod_lt _ (by decide)⟩ (by dsimp [r]; omega) cert


-- The fixed moduli below come from liangzhang44.
-- uses note #845363
-- uses note #845371

private theorem fixed_obstruction (p q : ℕ) (hp : p.Prime) (hne : p ≠ 5) (hp4 : p^4 ≡ 1 [MOD q])
    (h32 : 32^4 ≡ 1 [MOD q]) (hper : 2^20 ≡ 1 [MOD q])
    (ht : ∀ i : Fin 20, 2^i.val ≡ 1 [MOD q] → 5 ∣ i.val) (k : ℕ) :
    ¬ ((32*p^k)^4-1 ∣ 2^(32*p^k)-1) := by
  let x := 32*p^k
  have hx : 0<x := Nat.mul_pos (by decide) (Nat.pow_pos hp.pos)
  have h4 : x^4 ≡ 1 [MOD q] := by
    simpa only [x,mul_pow,← pow_mul,mul_comm k 4,one_pow,one_mul] using h32.mul (hp4.pow k)
  intro h
  have dv := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 4 x hx)).mp h4.symm).trans h
  have h2 := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dv).symm
  have d := ht ⟨x%20,Nat.mod_lt _ (by decide)⟩ ((periodic 2 x 20 q hper).symm.trans h2)
  change 5 ∣ x%20 at d
  have h5 : 5 ∣ x := by omega
  rcases (show Nat.Prime 5 by decide).dvd_mul.mp h5 with d32 | dp
  · exact (by decide : ¬5 ∣ 32) d32
  · exact hne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp ((show Nat.Prime 5 by decide).dvd_of_dvd_pow dp)).symm

/-- Every odd prime base is excluded in the family x = 32*p^k. -/
theorem exclude32_prime (p k : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ¬ ((32*p^k)^4-1 ∣ 2^(32*p^k)-1) := by
  obtain _ | k := k
  · simpa only [pow_zero, mul_one] using (show ¬ (32^4-1 : ℕ) ∣ 2^32-1 by decide)
  intro h
  have cases := OMA.R_oeis_a000215_R2_H4_R1.thirtytwo_prime_power p (k+1) hp hodd (Nat.succ_ne_zero _) h
  rcases cases with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact exclude32_3 _ h
  · exact exclude32_11 _ h
  · exact fixed_obstruction 43 11 hp (by decide) (by decide) (by decide) (by decide) (by decide) _ h
  · exact fixed_obstruction 331 11 hp (by decide) (by decide) (by decide) (by decide) (by decide) _ h
  · exact fixed_obstruction 643 25 hp (by decide) (by decide) (by decide) (by decide) (by decide) _ h
  · exact fixed_obstruction 715827883 11 hp (by decide) (by decide) (by decide) (by decide) (by decide) _ h

end HaslerFamilies

theorem oma_aux_f4ecac719a : _oma_src_stmt := by
  rintro x _ _ _ _ _ _ _ ⟨p,k,hp,hodd,_,rfl⟩
  exact HaslerFamilies.exclude32_prime p k hp hodd

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_oeis_a000215_R2_H4_R1_H3_R1.H2]
  intros
  have aux2 := oma_aux_f4ecac719a
  dsimp only [_oma_src_stmt] at aux2
  apply aux2
  all_goals assumption
