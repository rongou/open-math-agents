import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1
import Mathlib

/-!
Piece H1 of the split by excess: E = 2, 10, 22, 26, 66, 62, 34.
Write n = 3^a B with a from 1 to 21, so B has nine prime factors, all above 3. If sigma(n) = 2n + E then
NodeOK E C (3^a) 3 9 rules it out unless a listed core divides n. NodeOK is proved by a kernel-checked
tree search over the prime factors of B in increasing order (lower-bound cut on the next prime,
residue-class cut on the last cofactor, stop test from sigma(B)/B bounds); each search step comes
with a soundness lemma below, so the computation only has to return true.
-/

namespace W144

open Finset ArithmeticFunction

def AM : Nat := 999999999999999999999
def QF : Nat := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
def QS : Nat := 8222838654177922817725562880000000
def QT : Nat := 22311927486598136465966070212187151182564399087952213171022161345724023063584214692821047352118139068425569179220877461124773845924561575264739138192463311667200000000000000000000000000
def sk (p : Nat) : Bool :=
  or (and (not (Nat.beq (Nat.gcd p QF) 1)) (not (Nat.beq (Nat.gcd p QF) p)))
    (and (Nat.blt 113 p) (not (Nat.beq (Nat.gcd p QT) 1)))
def smf (x lo : Nat) : Bool :=
  or (and (Nat.blt 31 lo) (not (Nat.beq (Nat.gcd x QS) 1)))
    (and (Nat.blt 113 lo) (not (Nat.beq (Nat.gcd x QT) 1)))
def cdv : List Nat → Nat → Bool
  | [], _ => false
  | b :: bs, x => or (Nat.beq (Nat.mod x b) 0) (cdv bs x)
def euc (M : Nat) (f : Nat) : Nat → Nat → Nat → Nat → Bool → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool → Nat)
    (fun _ _ x0 _ _ => x0)
    (fun _ ih r0 r1 x0 x1 s => cond (Nat.beq r1 0) (cond s (Nat.sub M x0) x0)
      (ih r1 (Nat.mod r0 r1) x1 (Nat.add x0 (Nat.mul (Nat.div r0 r1) x1)) (not s))) f
def stq (sA A2 p m Bmax : Nat) : Bool :=
  or (Nat.blt Bmax (Nat.pow p m)) (Nat.ble (Nat.mul sA (Nat.pow p m)) (Nat.mul A2 (Nat.pow (Nat.sub p 1) m)))
def al (a : Nat) : Nat :=
  cond (Nat.ble (Nat.mod a 6) 1) (Nat.sub (Nat.add a 1) (Nat.mod a 6)) (Nat.sub (Nat.add a 5) (Nat.mod a 6))
def nx (p : Nat) : Nat := al (Nat.add p 1)
def elp (ch : Nat → Nat → Nat → Nat → Bool) (E : Nat) (C : List Nat) (A sA p m1 Bm1 : Nat) (f : Nat) :
    Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih pe spe => cond (Nat.blt Bm1 pe) true
      (and (cond (or (not (Nat.beq (Nat.mod E (Nat.gcd (Nat.mul sA spe) (Nat.mul (Nat.mul 2 A) pe))) 0))
              (cdv C (Nat.mul A pe))) true (ch (Nat.mul A pe) (Nat.mul sA spe) p m1))
        (ih (Nat.mul pe p) (Nat.add (Nat.mul spe p) 1)))) f
def el (ch : Nat → Nat → Nat → Nat → Bool) (E : Nat) (C : List Nat) (A sA p m Bmax : Nat) : Bool :=
  elp ch E C A sA p (Nat.sub m 1) (Nat.div Bmax (Nat.pow (Nat.add p 1) (Nat.sub m 1))) 70 p (Nat.add p 1)
def wl (ch : Nat → Nat → Nat → Nat → Bool) (E : Nat) (C : List Nat) (A sA A2 m Bmax : Nat) (f : Nat) :
    Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih p => cond (stq sA A2 p m Bmax) true
      (and (cond (or (sk p) (cdv C (Nat.mul A p))) true (el ch E C A sA p m Bmax)) (ih (nx p)))) f
def cl (ch : Nat → Nat → Nat → Nat → Bool) (E : Nat) (C : List Nat) (A sA A2 m Bmax Bc k : Nat) (f : Nat) :
    Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih p => cond (or (stq sA A2 p m Bmax) (Nat.blt Bc (Nat.pow p k))) true
      (and (cond (or (sk p) (or (not (Nat.beq (Nat.mod Bc p) 0)) (cdv C (Nat.mul A p)))) true
        (el ch E C A sA p m Bmax)) (ih (nx p)))) f
def lof (E A sA L : Nat) : Nat :=
  let D := Nat.sub (Nat.mul 2 A) sA
  let lo0 := Nat.div (Nat.sub (Nat.add (Nat.sub sA E) D) 1) D
  cond (Nat.ble lo0 L) (Nat.add L 1) lo0
def nstep (E : Nat) (C : List Nat) (ch : Nat → Nat → Nat → Nat → Bool) (A sA L m : Nat) : Bool :=
  let A2 := Nat.mul 2 A
  cond (cdv C A) true (
  cond (Nat.beq m 0) (not (Nat.beq sA (Nat.add A2 E))) (
  cond (Nat.ble A2 sA) (Nat.blt E sA) (
  let D := Nat.sub A2 sA
  let Bmax := Nat.div AM A
  let lo := lof E A sA L
  cond (stq sA A2 lo m Bmax) true (
  cond (Nat.blt Bmax (Nat.mul lo lo))
    (cond (Nat.ble sA E) true (cond (not (Nat.beq (Nat.mod (Nat.sub sA E) D) 0)) true (
      or (Nat.ble (Nat.div (Nat.sub sA E) D) L) (or (Nat.blt Bmax (Nat.div (Nat.sub sA E) D))
        (cdv C (Nat.mul A (Nat.div (Nat.sub sA E) D))))))) (
  let g := Nat.gcd sA A2
  cond (not (Nat.beq (Nat.mod E g) 0)) true (
  let M := Nat.div sA g
  let a := Nat.div A2 g
  let c := Nat.div E g
  let B0 := Nat.mod (Nat.mul (Nat.mod c M) (euc M 200 M (Nat.mod a M) 0 1 false)) M
  cond (not (Nat.beq (Nat.mod (Nat.add (Nat.mul a B0) c) M) 0)) false (
  let Bc := cond (Nat.ble B0 1) (Nat.add B0 M) B0
  cond (Nat.blt Bmax Bc) true (
  cond (Nat.blt Bmax (Nat.add Bc M))
    (cond (or (cdv C (Nat.mul A Bc)) (smf Bc lo)) true
      (and (not (Nat.beq (Nat.mul sA (Nat.add Bc 1)) (Nat.add (Nat.mul A2 Bc) E)))
        (cl ch E C A sA A2 m Bmax Bc (cond (Nat.ble m 1) 2 m) AM (al lo))))
    (wl ch E C A sA A2 m Bmax AM (al lo))))))))))
def node (E : Nat) (C : List Nat) (d : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ => false) (fun _ ih => nstep E C ih) d
def memX : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => false
  | y :: ys, A, sA, L, m => or (and (Nat.beq y.1 A) (and (Nat.beq y.2.1 sA) (and (Nat.beq y.2.2.1 L)
      (Nat.beq y.2.2.2 m)))) (memX ys A sA L m)
def chx (E : Nat) (C : List Nat) (Xs : List (Nat × Nat × Nat × Nat)) (A sA L m : Nat) : Bool :=
  cond (memX Xs A sA L m) true (node E C 12 A sA L m)
def rl (E : Nat) (C : List Nat) (Xs : List (Nat × Nat × Nat × Nat)) (A sA m b : Nat) (f : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih p => cond (Nat.ble b p) true
      (and (cond (or (sk p) (cdv C (Nat.mul A p))) true
        (el (chx E C Xs) E C A sA p m (Nat.div AM A))) (ih (nx p)))) f
def hd (E A sA L m lo hi : Nat) : Bool :=
  and (not (Nat.beq m 0)) (and (Nat.blt sA (Nat.mul 2 A)) (and (Nat.ble lo (al (lof E A sA L)))
    (stq sA (Nat.mul 2 A) hi m (Nat.div AM A))))


theorem bq {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem bl {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
theorem bt {a b : ℕ} : Nat.blt a b = true ↔ a < b := bl
theorem bqF {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun e => by rw [bq.2 e] at h; cases h
theorem blF {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (fun e => by rw [bl.2 e] at h; cases h)
theorem btF {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a :=
  Nat.le_of_not_lt (fun e => by rw [bt.2 e] at h; cases h)

theorem pp_bound (q n p : ℕ) (hq : q.Prime) (hpq : p ≤ q) (hp : 2 ≤ p) :
    sigma 1 (q ^ n) * (p - 1) ≤ q ^ n * p := by
  have hq2 := hq.two_le
  have hgeom : (sigma 1 (q ^ n) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ (n + 1) - 1 := by
    rw [sigma_one_apply_prime_pow hq]; push_cast
    exact geom_sum_mul (q : ℤ) (n + 1)
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
  have key : (sigma 1 (q ^ n) : ℤ) * ((p : ℤ) - 1) ≤ (q : ℤ) ^ n * p := by
    have hs0 : (0 : ℤ) ≤ sigma 1 (q ^ n) := by positivity
    have hqz : (p : ℤ) ≤ q := by exact_mod_cast hpq
    have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp
    have h1 : (sigma 1 (q ^ n) : ℤ) * ((p : ℤ) - 1) * q ≤ (sigma 1 (q ^ n) : ℤ) * ((q : ℤ) - 1) * p := by
      nlinarith
    have hqpos : (0 : ℤ) < q := by positivity
    rw [hgeom] at h1
    have h2 : ((q : ℤ) ^ (n + 1) - 1) * p ≤ (q : ℤ) ^ n * p * q := by
      rw [pow_succ]; nlinarith
    exact le_of_mul_le_mul_right (le_trans h1 h2) hqpos
  have : ((sigma 1 (q ^ n) * (p - 1) : ℕ) : ℤ) ≤ ((q ^ n * p : ℕ) : ℤ) := by
    push_cast [hp1]; linarith
  exact_mod_cast this

theorem sigma_bound (p : ℕ) (hp : 2 ≤ p) : ∀ r : ℕ, (∀ q ∈ r.primeFactors, p ≤ q) →
    sigma 1 r * (p - 1) ^ r.primeFactors.card ≤ r * p ^ r.primeFactors.card := by
  intro r
  induction r using Nat.recOnPosPrimePosCoprime with
  | prime_pow q n hq hn =>
    intro h
    rw [Nat.primeFactors_prime_pow (by omega) hq]
    simp only [Finset.card_singleton, pow_one]
    exact pp_bound q n p hq (h q (by rw [Nat.primeFactors_prime_pow (by omega) hq]; simp)) hp
  | zero => intro _; simp
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro h
    rw [Nat.Coprime.primeFactors_mul hab, Finset.card_union_of_disjoint hab.disjoint_primeFactors,
      isMultiplicative_sigma.map_mul_of_coprime hab, pow_add, pow_add]
    have h1 := iha (fun q hq => h q (by rw [Nat.Coprime.primeFactors_mul hab]; exact Finset.mem_union_left _ hq))
    have h2 := ihb (fun q hq => h q (by rw [Nat.Coprime.primeFactors_mul hab]; exact Finset.mem_union_right _ hq))
    calc sigma 1 a * sigma 1 b * ((p - 1) ^ a.primeFactors.card * (p - 1) ^ b.primeFactors.card)
        = (sigma 1 a * (p - 1) ^ a.primeFactors.card) * (sigma 1 b * (p - 1) ^ b.primeFactors.card) := by ring
      _ ≤ (a * p ^ a.primeFactors.card) * (b * p ^ b.primeFactors.card) := Nat.mul_le_mul h1 h2
      _ = a * b * (p ^ a.primeFactors.card * p ^ b.primeFactors.card) := by ring

theorem pow_card_le (p r : ℕ) (hr : 0 < r) (h : ∀ q ∈ r.primeFactors, p ≤ q) :
    p ^ r.primeFactors.card ≤ r := by
  calc p ^ r.primeFactors.card ≤ ∏ q ∈ r.primeFactors, q := Finset.pow_card_le_prod _ _ _ h
    _ ≤ r := Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)

def Inv (A sA L : ℕ) : Prop := 0 < A ∧ sA = sigma 1 A ∧ 3 ≤ L ∧ ∀ q ∈ A.primeFactors, q ≤ L
def Good (L m B : ℕ) : Prop := 0 < B ∧ (∀ q ∈ B.primeFactors, L < q) ∧ B.primeFactors.card = m
def NodeOK (E : ℕ) (C : List ℕ) (A L m : ℕ) : Prop :=
  ∀ B, Good L m B → A * B ≤ AM → sigma 1 (A * B) = 2 * (A * B) + E → cdv C (A * B) = true
def RangeOK (E : ℕ) (C : List ℕ) (A L m a b : ℕ) : Prop :=
  ∀ B, Good L m B → A * B ≤ AM → sigma 1 (A * B) = 2 * (A * B) + E → 1 < B → a ≤ B.minFac →
    B.minFac < b → cdv C (A * B) = true
def ChOK (E : ℕ) (C : List ℕ) (ch : ℕ → ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ A sA L m, Inv A sA L → ch A sA L m = true → NodeOK E C A L m

theorem cdv_dvd (C : List ℕ) (x y : ℕ) (hxy : x ∣ y) (h : cdv C x = true) : cdv C y = true := by
  induction C with
  | nil => simp [cdv] at h
  | cons b bs ih =>
    simp only [cdv, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · left
      have h1 : x % b = 0 := bq.1 h
      exact bq.2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h1) hxy))
    · exact Or.inr (ih h)

theorem cdv_ex (C : List ℕ) (x : ℕ) (h : cdv C x = true) : ∃ b ∈ C, b ∣ x := by
  induction C with
  | nil => simp [cdv] at h
  | cons b bs ih =>
    simp only [cdv, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨b, List.mem_cons_self .., Nat.dvd_of_mod_eq_zero (bq.1 h)⟩
    · obtain ⟨c, hc, hcx⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, hcx⟩

theorem cop (A sA L B : ℕ) (hI : Inv A sA L) (hB0 : 0 < B) (hBq : ∀ q ∈ B.primeFactors, L < q) :
    Nat.Coprime A B := by
  apply Nat.coprime_of_dvd
  intro k hk hkA hkB
  have h1 := hI.2.2.2 k (Nat.mem_primeFactors.2 ⟨hk, hkA, by have := hI.1; omega⟩)
  have h2 := hBq k (Nat.mem_primeFactors.2 ⟨hk, hkB, by omega⟩)
  omega

theorem sig_mul (A sA L m B : ℕ) (hI : Inv A sA L) (hG : Good L m B) :
    sigma 1 (A * B) = sA * sigma 1 B := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop A sA L B hI hG.1 hG.2.1), hI.2.1]

theorem eqs (E A sA L m B : ℕ) (hI : Inv A sA L) (hG : Good L m B)
    (h : sigma 1 (A * B) = 2 * (A * B) + E) : sA * sigma 1 B = 2 * A * B + E := by
  rw [← sig_mul A sA L m B hI hG, h]; ring

theorem sig_lb (B : ℕ) (hB : 1 < B) : B + B / B.minFac ≤ sigma 1 B := by
  have hp := Nat.minFac_prime (by omega : B ≠ 1)
  have hp2 := hp.two_le
  have hdvd := Nat.minFac_dvd B
  have hlt : B / B.minFac < B := Nat.div_lt_self (by omega) (by omega)
  rw [sigma_one_apply]
  have hsub : ({B, B / B.minFac} : Finset ℕ) ⊆ B.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors_self _ (by omega)
    · exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_pair hlt.ne'] at this
  exact this

theorem sig_prime (p : ℕ) (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

theorem sig_pps (p j : ℕ) (hp : p.Prime) : sigma 1 (p ^ (j + 1)) = sigma 1 (p ^ j) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.sum_mul]
  simp [pow_succ]

theorem inv_ext (A sA L p j : ℕ) (hI : Inv A sA L) (hp : p.Prime) (hLp : L < p) (hj : 1 ≤ j) :
    Inv (A * p ^ j) (sA * sigma 1 (p ^ j)) p := by
  obtain ⟨hA, hs, hL, hq⟩ := hI
  have hpj : 0 < p ^ j := Nat.pow_pos hp.pos
  have hpf : (p ^ j).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  refine ⟨Nat.mul_pos hA hpj, ?_, by omega, ?_⟩
  · rw [isMultiplicative_sigma.map_mul_of_coprime (cop A sA L (p ^ j) ⟨hA, hs, hL, hq⟩ hpj
      (fun q hq' => by rw [hpf, Finset.mem_singleton] at hq'; omega)), hs]
  · intro q hq'
    rw [Nat.primeFactors_mul (by omega) (by omega), hpf] at hq'
    rcases Finset.mem_union.1 hq' with h | h
    · have := hq q h; omega
    · rw [Finset.mem_singleton] at h; omega

theorem le_bmax (A B : ℕ) (hA : 0 < A) (h : A * B ≤ AM) : B ≤ AM / A :=
  (Nat.le_div_iff_mul_le hA).2 (by rw [Nat.mul_comm]; exact h)

theorem minfac_le_q (B q : ℕ) (hq : q ∈ B.primeFactors) : B.minFac ≤ q :=
  Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq)

theorem mf_facts (L m B : ℕ) (hG : Good L m B) (hB1 : 1 < B) :
    B.minFac.Prime ∧ L < B.minFac := by
  have hpp := Nat.minFac_prime (show B ≠ 1 by omega)
  have hmem : B.minFac ∈ B.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, Nat.minFac_dvd B, by omega⟩
  exact ⟨hpp, hG.2.1 _ hmem⟩

theorem good_one (L m B : ℕ) (hG : Good L m B) (hm : m ≠ 0) : 1 < B := by
  rcases Nat.lt_or_ge 1 B with h | h
  · exact h
  · have hB : B = 1 := by have := hG.1; omega
    have := hG.2.2
    rw [hB, Nat.primeFactors_one, Finset.card_empty] at this
    omega

theorem good_zero (L B : ℕ) (hG : Good L 0 B) : B = 1 := by
  have h := hG.2.2
  rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
  have := hG.1
  omega

theorem stq_eq (sA A2 p m Bmax : ℕ) :
    stq sA A2 p m Bmax = true ↔ Bmax < p ^ m ∨ sA * p ^ m ≤ A2 * (p - 1) ^ m := by
  show (Nat.blt Bmax (p ^ m) || Nat.ble (sA * p ^ m) (A2 * (p - 1) ^ m)) = true ↔ _
  rw [Bool.or_eq_true, bt, bl]

theorem stq_stop (E A sA p m B : ℕ) (hE : 0 < E) (hp : 2 ≤ p) (hB : 0 < B)
    (hq : ∀ q ∈ B.primeFactors, p ≤ q) (hc : B.primeFactors.card = m) (hBle : B ≤ AM / A)
    (hs : stq sA (2 * A) p m (AM / A) = true) (heq : sA * sigma 1 B = 2 * A * B + E) : False := by
  rcases (stq_eq _ _ _ _ _).1 hs with h | h
  · have := pow_card_le p B hB hq
    rw [hc] at this
    omega
  · have hsb := sigma_bound p hp B hq
    rw [hc] at hsb
    have hp1 : 0 < (p - 1) ^ m := Nat.pow_pos (by omega)
    have e1 : sA * sigma 1 B * (p - 1) ^ m ≤ 2 * A * B * (p - 1) ^ m := by
      calc sA * sigma 1 B * (p - 1) ^ m = sA * (sigma 1 B * (p - 1) ^ m) := by ring
        _ ≤ sA * (B * p ^ m) := Nat.mul_le_mul_left _ hsb
        _ = B * (sA * p ^ m) := by ring
        _ ≤ B * (2 * A * (p - 1) ^ m) := Nat.mul_le_mul_left _ h
        _ = 2 * A * B * (p - 1) ^ m := by ring
    have := Nat.le_of_mul_le_mul_right e1 hp1
    omega

theorem prime_mod (q : ℕ) (hq : q.Prime) (h3 : 3 < q) : q % 2 = 1 ∧ q % 3 ≠ 0 := by
  constructor
  · rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h); omega
    · exact h
  · intro h
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega

theorem al_eq (a : ℕ) : al a = cond (Nat.ble (a % 6) 1) (a + 1 - a % 6) (a + 5 - a % 6) := rfl

theorem al_ge (a : ℕ) : a ≤ al a := by
  rw [al_eq]
  cases h : Nat.ble (a % 6) 1
  · have := blF h; simp only [cond_false]; omega
  · have := bl.1 h; simp only [cond_true]; omega

theorem al_le (a q : ℕ) (hq : q.Prime) (h3 : 3 < q) (haq : a ≤ q) : al a ≤ q := by
  have hm := prime_mod q hq h3
  have h6 : q % 6 = 1 ∨ q % 6 = 5 := by omega
  rw [al_eq]
  cases h : Nat.ble (a % 6) 1
  · have := blF h; simp only [cond_false]; omega
  · have := bl.1 h; simp only [cond_true]; omega

theorem nx_gt (p : ℕ) : p < nx p := lt_of_lt_of_le (Nat.lt_succ_self p) (al_ge (p + 1))

theorem nx_le (p q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hpq : p < q) : nx p ≤ q := al_le (p + 1) q hq h3 hpq

theorem QT_eq : QT = Nat.factorial 113 := by decide +kernel
theorem QS_eq : QS = Nat.factorial 31 := by decide +kernel

theorem sk_false (p : ℕ) (hp : p.Prime) : sk p = false := by
  have h1 : (!(Nat.beq (Nat.gcd p QF) 1) && !(Nat.beq (Nat.gcd p QF) p)) = false := by
    rcases Nat.coprime_or_dvd_of_prime hp QF with h | h
    · rw [Nat.Coprime.gcd_eq_one h, Nat.beq_refl]; rfl
    · rw [Nat.gcd_eq_left h, Nat.beq_refl]; simp
  have h2 : (Nat.blt 113 p && !(Nat.beq (Nat.gcd p QT) 1)) = false := by
    by_cases h : 113 < p
    · have hc : Nat.gcd p QT = 1 := by
        apply Nat.Coprime.gcd_eq_one
        rw [Nat.Prime.coprime_iff_not_dvd hp, QT_eq]
        intro hd
        have := (Nat.Prime.dvd_factorial hp).1 hd
        omega
      rw [hc, Nat.beq_refl]; simp
    · have : Nat.blt 113 p = false := by
        cases hh : Nat.blt 113 p
        · rfl
        · exact absurd (bt.1 hh) h
      rw [this]; rfl
  show ((!(Nat.beq (Nat.gcd p QF) 1) && !(Nat.beq (Nat.gcd p QF) p)) ||
    (Nat.blt 113 p && !(Nat.beq (Nat.gcd p QT) 1))) = false
  rw [h1, h2]; rfl

theorem fac_gcd (x lo k F : ℕ) (hF : F = Nat.factorial k) (hk : k < lo) (hx : 0 < x)
    (hq : ∀ q ∈ x.primeFactors, lo ≤ q) (hg : Nat.gcd x F ≠ 1) : False := by
  have hn : ¬ Nat.Coprime x F := hg
  rw [Nat.Prime.not_coprime_iff_dvd] at hn
  obtain ⟨r, hr, hrx, hrF⟩ := hn
  rw [hF] at hrF
  have h1 := (Nat.Prime.dvd_factorial hr).1 hrF
  have h2 := hq r (Nat.mem_primeFactors.2 ⟨hr, hrx, by omega⟩)
  omega

theorem smf_ok (x lo : ℕ) (hx : 0 < x) (hq : ∀ q ∈ x.primeFactors, lo ≤ q) (h : smf x lo = true) : False := by
  have e : smf x lo = ((Nat.blt 31 lo && !(Nat.beq (Nat.gcd x QS) 1)) ||
    (Nat.blt 113 lo && !(Nat.beq (Nat.gcd x QT) 1))) := rfl
  rw [e, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact fac_gcd x lo 31 QS QS_eq (bt.1 h1) hx hq (bqF h2)
  · exact fac_gcd x lo 113 QT QT_eq (bt.1 h1) hx hq (bqF h2)


theorem elp_succ (ch : ℕ → ℕ → ℕ → ℕ → Bool) (E : ℕ) (C : List ℕ) (A sA p m1 Bm1 f pe spe : ℕ) :
    elp ch E C A sA p m1 Bm1 (f + 1) pe spe = cond (Nat.blt Bm1 pe) true
      (cond ((!(Nat.beq (E % Nat.gcd (sA * spe) (2 * A * pe)) 0)) || cdv C (A * pe)) true
        (ch (A * pe) (sA * spe) p m1) && elp ch E C A sA p m1 Bm1 f (pe * p) (spe * p + 1)) := rfl

theorem el_bnd (L m B p j : ℕ) (hG : Good L m B) (hp : p.Prime) (hmf : B.minFac = p) (hB1 : 1 < B)
    (hj : p ^ j ∣ B) : p ^ j * (p + 1) ^ (m - 1) ≤ B := by
  obtain ⟨B1, hB1e⟩ := hj
  have hB10 : 0 < B1 := by
    rcases Nat.eq_zero_or_pos B1 with h0 | h0
    · rw [h0, mul_zero] at hB1e; omega
    · exact h0
  have hpmem : p ∈ B.primeFactors := by
    rw [← hmf]; exact Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd B, by omega⟩
  have hcard : (B.primeFactors.erase p).card = m - 1 := by
    rw [Finset.card_erase_of_mem hpmem, hG.2.2]
  have hsub : B.primeFactors.erase p ⊆ B1.primeFactors.erase p := by
    intro q hq
    rw [Finset.mem_erase] at hq ⊢
    obtain ⟨hqp, hqB⟩ := hq
    refine ⟨hqp, ?_⟩
    have hqpr := Nat.prime_of_mem_primeFactors hqB
    have hqd : q ∣ p ^ j * B1 := hB1e ▸ Nat.dvd_of_mem_primeFactors hqB
    rcases (Nat.Prime.dvd_mul hqpr).1 hqd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hp).1 (hqpr.dvd_of_dvd_pow h)) hqp
    · exact Nat.mem_primeFactors.2 ⟨hqpr, h, by omega⟩
  have hge : ∀ q ∈ B1.primeFactors.erase p, p + 1 ≤ q := by
    intro q hq
    rw [Finset.mem_erase] at hq
    have hqB : q ∈ B.primeFactors := Nat.primeFactors_mono (Dvd.intro_left _ hB1e.symm) (by omega) hq.2
    have := minfac_le_q B q hqB
    omega
  have h1 : (p + 1) ^ (m - 1) ≤ ∏ q ∈ B1.primeFactors.erase p, q := by
    calc (p + 1) ^ (m - 1) = (p + 1) ^ ((B.primeFactors.erase p).card) := by rw [hcard]
      _ ≤ (p + 1) ^ ((B1.primeFactors.erase p).card) :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
      _ ≤ ∏ q ∈ B1.primeFactors.erase p, q := Finset.pow_card_le_prod _ _ _ hge
  have h2 : ∏ q ∈ B1.primeFactors.erase p, q ≤ B1 :=
    Nat.le_of_dvd hB10 (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset p _))
      (Nat.prod_primeFactors_dvd B1))
  rw [hB1e]
  exact Nat.mul_le_mul_left _ (le_trans h1 h2)

theorem elp_sound (E : ℕ) (C : List ℕ) (ch : ℕ → ℕ → ℕ → ℕ → Bool) (hch : ChOK E C ch)
    (A sA L m p : ℕ) (hI : Inv A sA L) (hp : p.Prime) (hLp : L < p) :
    ∀ f j pe spe, 1 ≤ j → pe = p ^ j → spe = sigma 1 (p ^ j) →
      elp ch E C A sA p (m - 1) (AM / A / (p + 1) ^ (m - 1)) f pe spe = true →
      ∀ B, Good L m B → A * B ≤ AM → sigma 1 (A * B) = 2 * (A * B) + E → B.minFac = p → p ^ j ∣ B →
        cdv C (A * B) = true := by
  intro f
  induction f with
  | zero =>
    intro j pe spe _ _ _ h
    have e : elp ch E C A sA p (m - 1) (AM / A / (p + 1) ^ (m - 1)) 0 pe spe = false := rfl
    rw [e] at h; cases h
  | succ f ih =>
    intro j pe spe hj hpe hspe h B hG hAB heq hmf hdvd
    have hB1 : 1 < B := by
      have h1 := Nat.le_of_dvd hG.1 hdvd
      have h2 := Nat.one_lt_pow (by omega : j ≠ 0) hp.one_lt
      exact lt_of_lt_of_le h2 h1
    rw [elp_succ] at h
    cases hc : Nat.blt (AM / A / (p + 1) ^ (m - 1)) pe with
    | true =>
      have h1 := bt.1 hc
      have h2 := le_bmax A B hI.1 hAB
      have h3 := el_bnd L m B p j hG hp hmf hB1 hdvd
      have h4 : pe * (p + 1) ^ (m - 1) ≤ AM / A := by rw [hpe]; exact le_trans h3 h2
      have h5 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 h4
      omega
    | false =>
      rw [hc] at h
      simp only [cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hd : p ^ (j + 1) ∣ B
      · exact ih (j + 1) (pe * p) (spe * p + 1) (by omega) (by rw [hpe, pow_succ])
          (by rw [hspe, sig_pps p j hp]) h2 B hG hAB heq hmf hd
      · obtain ⟨B', hB'⟩ := hdvd
        have hB'0 : 0 < B' := by
          rcases Nat.eq_zero_or_pos B' with h0 | h0
          · rw [h0, mul_zero] at hB'; have := hG.1; omega
          · exact h0
        have hnd : ¬ p ∣ B' := fun hh => hd (by rw [hB', pow_succ]; exact Nat.mul_dvd_mul_left _ hh)
        have hcopB : Nat.Coprime (p ^ j) B' :=
          Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
        have hpf : B.primeFactors = {p} ∪ B'.primeFactors := by
          rw [hB', Nat.Coprime.primeFactors_mul hcopB, Nat.primeFactors_prime_pow (by omega) hp]
        have hpn : p ∉ B'.primeFactors := fun hh => hnd (Nat.dvd_of_mem_primeFactors hh)
        have hcard : B'.primeFactors.card = m - 1 := by
          have := hG.2.2
          rw [hpf, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 hpn),
            Finset.card_singleton] at this
          omega
        have hGB' : Good p (m - 1) B' := by
          refine ⟨hB'0, fun q hq => ?_, hcard⟩
          have hqB : q ∈ B.primeFactors := by rw [hpf]; exact Finset.mem_union_right _ hq
          have h1 := minfac_le_q B q hqB
          have h2 : q ≠ p := fun e => hpn (e ▸ hq)
          omega
        have hInv := inv_ext A sA L p j hI hp hLp hj
        rw [← hspe, ← hpe] at hInv
        have hAB' : A * pe * B' = A * B := by rw [mul_assoc, hpe, ← hB']
        cases hcc : ((!(Nat.beq (E % Nat.gcd (sA * spe) (2 * A * pe)) 0)) || cdv C (A * pe)) with
        | true =>
          rw [Bool.or_eq_true] at hcc
          rcases hcc with hcc | hcc
          · exfalso
            have heq' := eqs E (A * pe) (sA * spe) p (m - 1) B' hInv hGB' (by rw [hAB']; exact heq)
            have hg1 : Nat.gcd (sA * spe) (2 * A * pe) ∣ (sA * spe) * sigma 1 B' :=
              Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
            have hg2 : Nat.gcd (sA * spe) (2 * A * pe) ∣ 2 * (A * pe) * B' :=
              Dvd.dvd.mul_right (by rw [← mul_assoc]; exact Nat.gcd_dvd_right _ _) _
            rw [heq'] at hg1
            have hg3 := (Nat.dvd_add_right hg2).1 hg1
            rw [bq.2 (Nat.mod_eq_zero_of_dvd hg3)] at hcc
            cases hcc
          · rw [← hAB']; exact cdv_dvd C _ _ (Dvd.intro B' rfl) hcc
        | false =>
          rw [hcc] at h1
          simp only [cond_false] at h1
          have := hch _ _ _ _ hInv h1 B' hGB' (by rw [hAB']; exact hAB) (by rw [hAB']; exact heq)
          rw [hAB'] at this
          exact this

theorem el_ok (E : ℕ) (C : List ℕ) (ch : ℕ → ℕ → ℕ → ℕ → Bool) (hch : ChOK E C ch)
    (A sA L m p : ℕ) (hI : Inv A sA L) (hp : p.Prime) (hLp : L < p)
    (h : el ch E C A sA p m (AM / A) = true) :
    ∀ B, Good L m B → A * B ≤ AM → sigma 1 (A * B) = 2 * (A * B) + E → B.minFac = p →
      cdv C (A * B) = true := by
  intro B hG hAB heq hmf
  exact elp_sound E C ch hch A sA L m p hI hp hLp 70 1 p (p + 1) le_rfl (pow_one p).symm
    (by rw [pow_one, sig_prime p hp]) h B hG hAB heq hmf (by rw [pow_one, ← hmf]; exact Nat.minFac_dvd B)

theorem wl_succ (ch : ℕ → ℕ → ℕ → ℕ → Bool) (E : ℕ) (C : List ℕ) (A sA A2 m Bmax f p : ℕ) :
    wl ch E C A sA A2 m Bmax (f + 1) p = cond (stq sA A2 p m Bmax) true
      ((cond (sk p || cdv C (A * p)) true (el ch E C A sA p m Bmax)) &&
        wl ch E C A sA A2 m Bmax f (nx p)) := rfl

theorem wl_sound (E : ℕ) (C : List ℕ) (ch : ℕ → ℕ → ℕ → ℕ → Bool) (hch : ChOK E C ch) (hE : 0 < E)
    (A sA L m : ℕ) (hI : Inv A sA L) :
    ∀ f p, 2 ≤ p → wl ch E C A sA (2 * A) m (AM / A) f p = true →
      ∀ B, Good L m B → A * B ≤ AM → sigma 1 (A * B) = 2 * (A * B) + E → 1 < B → p ≤ B.minFac →
        cdv C (A * B) = true := by
  intro f
  induction f with
  | zero =>
    intro p _ h
    have e : wl ch E C A sA (2 * A) m (AM / A) 0 p = false := rfl
    rw [e] at h; cases h
  | succ f ih =>
    intro p hp2 h B hG hAB heq hB1 hpB
    rw [wl_succ] at h
    cases hs : stq sA (2 * A) p m (AM / A) with
    | true =>
      exact (stq_stop E A sA p m B hE hp2 hG.1 (fun q hq => le_trans hpB (minfac_le_q B q hq)) hG.2.2
        (le_bmax A B hI.1 hAB) hs (eqs E A sA L m B hI hG heq)).elim
    | false =>
      rw [hs] at h
      simp only [cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hpr, hLm⟩ := mf_facts L m B hG hB1
      have hL3 := hI.2.2.1
      rcases Nat.lt_or_ge p B.minFac with hlt | hge
      · exact ih (nx p) (le_trans hp2 (nx_gt p).le) h2 B hG hAB heq hB1 (nx_le p _ hpr (by omega) hlt)
      · have hpm : B.minFac = p := le_antisymm hge hpB
        rw [hpm] at hpr hLm
        have hpB' : p ∣ B := by rw [← hpm]; exact Nat.minFac_dvd B
        rw [sk_false p hpr, Bool.false_or] at h1
        cases hc : cdv C (A * p) with
        | true => exact cdv_dvd C _ _ (Nat.mul_dvd_mul_left A hpB') hc
        | false =>
          rw [hc] at h1
          simp only [cond_false] at h1
          exact el_ok E C ch hch A sA L m p hI hpr hLm h1 B hG hAB heq hpm

theorem cl_succ (ch : ℕ → ℕ → ℕ → ℕ → Bool) (E : ℕ) (C : List ℕ) (A sA A2 m Bmax Bc k f p : ℕ) :
    cl ch E C A sA A2 m Bmax Bc k (f + 1) p = cond (stq sA A2 p m Bmax || Nat.blt Bc (p ^ k)) true
      ((cond (sk p || (!(Nat.beq (Bc % p) 0) || cdv C (A * p))) true (el ch E C A sA p m Bmax)) &&
        cl ch E C A sA A2 m Bmax Bc k f (nx p)) := rfl

theorem cl_sound (E : ℕ) (C : List ℕ) (ch : ℕ → ℕ → ℕ → ℕ → Bool) (hch : ChOK E C ch) (hE : 0 < E)
    (A sA L m Bc k : ℕ) (hI : Inv A sA L) (hk : k = cond (Nat.ble m 1) 2 m) :
    ∀ f p, 2 ≤ p → cl ch E C A sA (2 * A) m (AM / A) Bc k f p = true →
      ∀ B, Good L m B → A * B ≤ AM → sigma 1 (A * B) = 2 * (A * B) + E → 1 < B → p ≤ B.minFac →
        B = Bc → ¬ B.Prime → cdv C (A * B) = true := by
  intro f
  induction f with
  | zero =>
    intro p _ h
    have e : cl ch E C A sA (2 * A) m (AM / A) Bc k 0 p = false := rfl
    rw [e] at h; cases h
  | succ f ih =>
    intro p hp2 h B hG hAB heq hB1 hpB hBc hnp
    rw [cl_succ] at h
    cases hs : (stq sA (2 * A) p m (AM / A) || Nat.blt Bc (p ^ k)) with
    | true =>
      rw [Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · exact (stq_stop E A sA p m B hE hp2 hG.1 (fun q hq => le_trans hpB (minfac_le_q B q hq)) hG.2.2
          (le_bmax A B hI.1 hAB) hs (eqs E A sA L m B hI hG heq)).elim
      · exfalso
        have h1 := bt.1 hs
        rw [← hBc] at h1
        cases hm : Nat.ble m 1 with
        | true =>
          rw [hm] at hk
          simp only [cond_true] at hk
          rw [hk] at h1
          have h2 := Nat.minFac_sq_le_self hG.1 hnp
          have h3 : p ^ 2 ≤ B.minFac ^ 2 := Nat.pow_le_pow_left hpB 2
          omega
        | false =>
          rw [hm] at hk
          simp only [cond_false] at hk
          rw [hk] at h1
          have h2 := pow_card_le p B hG.1 (fun q hq => le_trans hpB (minfac_le_q B q hq))
          rw [hG.2.2] at h2
          omega
    | false =>
      rw [hs] at h
      simp only [cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hpr, hLm⟩ := mf_facts L m B hG hB1
      have hL3 := hI.2.2.1
      rcases Nat.lt_or_ge p B.minFac with hlt | hge
      · exact ih (nx p) (le_trans hp2 (nx_gt p).le) h2 B hG hAB heq hB1 (nx_le p _ hpr (by omega) hlt) hBc hnp
      · have hpm : B.minFac = p := le_antisymm hge hpB
        rw [hpm] at hpr hLm
        have hpB' : p ∣ B := by rw [← hpm]; exact Nat.minFac_dvd B
        have hpBc : p ∣ Bc := by rw [← hBc]; exact hpB'
        have hmod : Nat.beq (Bc % p) 0 = true := bq.2 (Nat.mod_eq_zero_of_dvd hpBc)
        rw [sk_false p hpr, hmod, Bool.false_or, Bool.not_true, Bool.false_or] at h1
        cases hc : cdv C (A * p) with
        | true => exact cdv_dvd C _ _ (Nat.mul_dvd_mul_left A hpB') hc
        | false =>
          rw [hc] at h1
          simp only [cond_false] at h1
          exact el_ok E C ch hch A sA L m p hI hpr hLm h1 B hG hAB heq hpm

theorem lof_eq (E A sA L : ℕ) : lof E A sA L =
    cond (Nat.ble ((sA - E + (2 * A - sA) - 1) / (2 * A - sA)) L) (L + 1)
      ((sA - E + (2 * A - sA) - 1) / (2 * A - sA)) := rfl

theorem lof_gt (E A sA L : ℕ) : L < lof E A sA L := by
  rw [lof_eq]
  cases h : Nat.ble ((sA - E + (2 * A - sA) - 1) / (2 * A - sA)) L with
  | true => show L < L + 1; omega
  | false => exact blF h

theorem lof_ok (E A sA L B : ℕ) (hlt : sA < 2 * A) (hB : 1 < B) (hL : L < B.minFac)
    (heq : sA * sigma 1 B = 2 * A * B + E) : lof E A sA L ≤ B.minFac := by
  have hp := Nat.minFac_prime (show B ≠ 1 by omega)
  have hsig := sig_lb B hB
  have hdvd := Nat.minFac_dvd B
  generalize hpq : B.minFac = p at hp hsig hdvd hL ⊢
  obtain ⟨t, rfl⟩ := hdvd
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at hB; omega
    · exact h
  rw [Nat.mul_div_cancel_left t hp.pos] at hsig
  obtain ⟨D, hD⟩ : ∃ D, 2 * A = sA + D := ⟨2 * A - sA, by omega⟩
  have hD0 : 0 < D := by omega
  have hk : sA ≤ D * p + E := by
    by_contra hh
    push Not at hh
    have e1 : sA * (p * t + t) ≤ sA * sigma 1 (p * t) := Nat.mul_le_mul_left _ hsig
    have e2 : (D * p + E + 1) * t ≤ sA * t := Nat.mul_le_mul_right t hh
    have e3 : E * 1 ≤ E * t := Nat.mul_le_mul_left E ht1
    rw [hD] at heq
    nlinarith
  rw [lof_eq, show 2 * A - sA = D by omega]
  cases h : Nat.ble ((sA - E + D - 1) / D) L with
  | true => show L + 1 ≤ p; omega
  | false =>
    show (sA - E + D - 1) / D ≤ p
    have : (sA - E + D - 1) / D < p + 1 := by
      rw [Nat.div_lt_iff_lt_mul hD0]
      have e3 : (p + 1) * D = D * p + D := by ring
      rw [e3]
      generalize D * p = X at hk ⊢
      omega
    omega

def gG (A sA : ℕ) : ℕ := Nat.gcd sA (2 * A)
def gM (A sA : ℕ) : ℕ := sA / gG A sA
def ga (A sA : ℕ) : ℕ := 2 * A / gG A sA
def gc (E A sA : ℕ) : ℕ := E / gG A sA
def gB0 (E A sA : ℕ) : ℕ :=
  gc E A sA % gM A sA * euc (gM A sA) 200 (gM A sA) (ga A sA % gM A sA) 0 1 false % gM A sA
def gBc (E A sA : ℕ) : ℕ := cond (Nat.ble (gB0 E A sA) 1) (gB0 E A sA + gM A sA) (gB0 E A sA)

theorem nstep_eq (E : ℕ) (C : List ℕ) (ch : ℕ → ℕ → ℕ → ℕ → Bool) (A sA L m : ℕ) : nstep E C ch A sA L m =
    cond (cdv C A) true (
    cond (Nat.beq m 0) (!(Nat.beq sA (2 * A + E))) (
    cond (Nat.ble (2 * A) sA) (Nat.blt E sA) (
    cond (stq sA (2 * A) (lof E A sA L) m (AM / A)) true (
    cond (Nat.blt (AM / A) (lof E A sA L * lof E A sA L))
      (cond (Nat.ble sA E) true (cond (!(Nat.beq ((sA - E) % (2 * A - sA)) 0)) true (
        Nat.ble ((sA - E) / (2 * A - sA)) L || (Nat.blt (AM / A) ((sA - E) / (2 * A - sA)) ||
          cdv C (A * ((sA - E) / (2 * A - sA))))))) (
    cond (!(Nat.beq (E % gG A sA) 0)) true (
    cond (!(Nat.beq ((ga A sA * gB0 E A sA + gc E A sA) % gM A sA) 0)) false (
    cond (Nat.blt (AM / A) (gBc E A sA)) true (
    cond (Nat.blt (AM / A) (gBc E A sA + gM A sA))
      (cond (cdv C (A * gBc E A sA) || smf (gBc E A sA) (lof E A sA L)) true
        ((!(Nat.beq (sA * (gBc E A sA + 1)) (2 * A * gBc E A sA + E))) &&
          cl ch E C A sA (2 * A) m (AM / A) (gBc E A sA) (cond (Nat.ble m 1) 2 m) AM (al (lof E A sA L))))
      (wl ch E C A sA (2 * A) m (AM / A) AM (al (lof E A sA L))))))))))) := rfl

theorem M_dvd (E A sA B s : ℕ) (hg0 : 0 < gG A sA) (hE : E % gG A sA = 0)
    (heq : sA * s = 2 * A * B + E) : gM A sA ∣ ga A sA * B + gc E A sA := by
  have hgs : gG A sA ∣ sA := Nat.gcd_dvd_left _ _
  have hgA : gG A sA ∣ 2 * A := Nat.gcd_dvd_right _ _
  unfold gM ga gc
  generalize gG A sA = g at hg0 hE hgs hgA ⊢
  obtain ⟨M, rfl⟩ := hgs
  obtain ⟨a, ha⟩ := hgA
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hE
  rw [ha, Nat.mul_div_cancel_left M hg0, Nat.mul_div_cancel_left a hg0, Nat.mul_div_cancel_left c hg0]
  rw [ha] at heq
  have h1 : g * (M * s) = g * (a * B + c) := by rw [mul_add]; linarith [heq]
  exact ⟨s, (Nat.eq_of_mul_eq_mul_left hg0 h1).symm⟩

theorem res_ok (a c B M B0 : ℕ) (hcop : Nat.Coprime M a) (h1 : M ∣ a * B + c) (h2 : (a * B0 + c) % M = 0)
    (hB0 : B0 < M) : B % M = B0 := by
  have e1 : a * B + c ≡ a * B0 + c [MOD M] := by
    unfold Nat.ModEq; rw [Nat.mod_eq_zero_of_dvd h1, h2]
  have e2 : a * B ≡ a * B0 [MOD M] := Nat.ModEq.add_right_cancel' c e1
  have e3 : B ≡ B0 [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop e2
  unfold Nat.ModEq at e3
  rw [e3, Nat.mod_eq_of_lt hB0]

theorem bc_ok (B M B0 : ℕ) (hB : 1 < B) (hB0M : B0 < M) (hr : B % M = B0) :
    cond (Nat.ble B0 1) (B0 + M) B0 ≤ B ∧
      (B < cond (Nat.ble B0 1) (B0 + M) B0 + M → B = cond (Nat.ble B0 1) (B0 + M) B0) := by
  have hd := Nat.div_add_mod B M
  rw [hr] at hd
  generalize B / M = q at hd
  rcases Nat.lt_trichotomy q 1 with hq | hq | hq
  · have : q = 0 := by omega
    subst this
    cases h : Nat.ble B0 1 with
    | true => have := bl.1 h; omega
    | false => simp only [cond_false]; omega
  · subst hq
    rw [mul_one] at hd
    cases h : Nat.ble B0 1 with
    | true => simp only [cond_true]; omega
    | false => have := blF h; simp only [cond_false]; omega
  · have : M * 2 ≤ M * q := Nat.mul_le_mul_left _ hq
    cases h : Nat.ble B0 1 with
    | true => simp only [cond_true]; omega
    | false => simp only [cond_false]; omega


theorem nstep_sound (E : ℕ) (C : List ℕ) (hE : 0 < E) (ch : ℕ → ℕ → ℕ → ℕ → Bool) (hch : ChOK E C ch) :
    ChOK E C (nstep E C ch) := by
  intro A sA L m hI h B hG hAB heq0
  have heq := eqs E A sA L m B hI hG heq0
  have hA0 := hI.1
  have hL3 := hI.2.2.1
  have hB0 := hG.1
  have hsA : 0 < sA := by rw [hI.2.1]; exact sigma_pos 1 A (by omega)
  rw [nstep_eq] at h
  cases hc0 : cdv C A with
  | true => exact cdv_dvd C A (A * B) (Dvd.intro B rfl) hc0
  | false =>
  rw [hc0] at h
  simp only [cond_false] at h
  cases hm0 : Nat.beq m 0 with
  | true =>
    exfalso
    rw [hm0] at h
    simp only [cond_true] at h
    have hm : m = 0 := bq.1 hm0
    subst hm
    have hB := good_zero L B hG
    subst hB
    rw [isMultiplicative_sigma.map_one, mul_one, mul_one] at heq
    rw [bq.2 heq] at h
    cases h
  | false =>
  rw [hm0] at h
  simp only [cond_false] at h
  have hB1 := good_one L m B hG (bqF hm0)
  have hsig := sig_lb B hB1
  have hdp : 1 ≤ B / B.minFac := Nat.div_pos (Nat.minFac_le hB0) (Nat.minFac_pos B)
  cases h1 : Nat.ble (2 * A) sA with
  | true =>
    exfalso
    rw [h1] at h
    simp only [cond_true] at h
    have e1 := bl.1 h1
    have e2 := bt.1 h
    have e3 : sA * (B + 1) ≤ sA * sigma 1 B := Nat.mul_le_mul_left _ (by omega)
    have e4 : 2 * A * B ≤ sA * B := Nat.mul_le_mul_right _ e1
    nlinarith
  | false =>
  rw [h1] at h
  simp only [cond_false] at h
  have hlt : sA < 2 * A := blF h1
  obtain ⟨hpr, hLp⟩ := mf_facts L m B hG hB1
  have hlo := lof_ok E A sA L B hlt hB1 hLp heq
  have hlo3 : 3 < lof E A sA L := by have := lof_gt E A sA L; omega
  have hBle := le_bmax A B hA0 hAB
  have hqlo : ∀ q ∈ B.primeFactors, lof E A sA L ≤ q := fun q hq => le_trans hlo (minfac_le_q B q hq)
  have hal : al (lof E A sA L) ≤ B.minFac := al_le _ _ hpr (by omega) hlo
  have hal2 : 2 ≤ al (lof E A sA L) := le_trans (by omega) (al_ge _)
  cases h3 : stq sA (2 * A) (lof E A sA L) m (AM / A) with
  | true => exact (stq_stop E A sA _ m B hE (by omega) hB0 hqlo hG.2.2 hBle h3 heq).elim
  | false =>
  rw [h3] at h
  simp only [cond_false] at h
  cases h4 : Nat.blt (AM / A) (lof E A sA L * lof E A sA L) with
  | true =>
    rw [h4] at h
    simp only [cond_true] at h
    have hBp : B.Prime := by
      by_contra hnp
      have h6 := Nat.minFac_sq_le_self hB0 hnp
      have h5 := bt.1 h4
      have h7 : lof E A sA L * lof E A sA L ≤ B.minFac ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hlo hlo
      omega
    rw [sig_prime B hBp] at heq
    obtain ⟨D, hD⟩ : ∃ D, 2 * A = sA + D := ⟨2 * A - sA, by omega⟩
    have hDs : 2 * A - sA = D := by omega
    have hD0 : 0 < D := by omega
    have hkey : sA = D * B + E := by rw [hD] at heq; nlinarith
    rw [hDs] at h
    have hq : (sA - E) / D = B := by rw [hkey, Nat.add_sub_cancel, Nat.mul_div_cancel_left B hD0]
    have hmod : (sA - E) % D = 0 := by rw [hkey, Nat.add_sub_cancel, Nat.mul_mod_right]
    have hnle : Nat.ble sA E = false := by
      cases hh : Nat.ble sA E
      · rfl
      · have := bl.1 hh
        have : 1 ≤ D * B := Nat.mul_pos hD0 (by omega)
        omega
    have hBL : Nat.ble B L = false := by
      cases hh : Nat.ble B L
      · rfl
      · have := bl.1 hh
        have := Nat.minFac_le hB0
        omega
    have hBm : Nat.blt (AM / A) B = false := by
      cases hh : Nat.blt (AM / A) B
      · rfl
      · have := bt.1 hh
        omega
    rw [hnle, hmod, hq, hBL, hBm] at h
    exact h
  | false =>
  rw [h4] at h
  simp only [cond_false] at h
  have hg0 : 0 < gG A sA := Nat.gcd_pos_of_pos_left _ hsA
  have hgE : E % gG A sA = 0 := by
    have hgs : gG A sA ∣ sA := Nat.gcd_dvd_left _ _
    have hgA : gG A sA ∣ 2 * A := Nat.gcd_dvd_right _ _
    have hx : gG A sA ∣ sA * sigma 1 B := Dvd.dvd.mul_right hgs _
    rw [heq] at hx
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right (Dvd.dvd.mul_right hgA B)).1 hx)
  rw [bq.2 hgE] at h
  simp only [Bool.not_true, cond_false] at h
  have hM := M_dvd E A sA B (sigma 1 B) hg0 hgE heq
  have hMpos : 0 < gM A sA := Nat.div_pos (Nat.le_of_dvd hsA (Nat.gcd_dvd_left _ _)) hg0
  have hcop : Nat.Coprime (gM A sA) (ga A sA) := Nat.coprime_div_gcd_div_gcd hg0
  cases h5 : Nat.beq ((ga A sA * gB0 E A sA + gc E A sA) % gM A sA) 0 with
  | false =>
    rw [h5] at h
    simp only [Bool.not_false, cond_true] at h
    cases h
  | true =>
  rw [h5] at h
  simp only [Bool.not_true, cond_false] at h
  have hB0M : gB0 E A sA < gM A sA := Nat.mod_lt _ hMpos
  have hr := res_ok (ga A sA) (gc E A sA) B (gM A sA) (gB0 E A sA) hcop hM (bq.1 h5) hB0M
  obtain ⟨hbc1, hbc2⟩ := bc_ok B (gM A sA) (gB0 E A sA) hB1 hB0M hr
  cases h6 : Nat.blt (AM / A) (gBc E A sA) with
  | true =>
    have := bt.1 h6
    unfold gBc at this
    omega
  | false =>
  rw [h6] at h
  simp only [cond_false] at h
  cases h7 : Nat.blt (AM / A) (gBc E A sA + gM A sA) with
  | true =>
    rw [h7] at h
    simp only [cond_true] at h
    have hBeq : B = gBc E A sA := hbc2 (by have := bt.1 h7; unfold gBc at this; omega)
    cases h8 : (cdv C (A * gBc E A sA) || smf (gBc E A sA) (lof E A sA L)) with
    | true =>
      rw [Bool.or_eq_true] at h8
      rcases h8 with h8 | h8
      · rw [hBeq]; exact h8
      · exact (smf_ok _ _ (by omega) (hBeq ▸ hqlo) h8).elim
    | false =>
    rw [h8] at h
    simp only [cond_false, Bool.and_eq_true] at h
    obtain ⟨hcc, hcl⟩ := h
    have hnp : ¬ B.Prime := by
      intro hBp
      rw [sig_prime B hBp] at heq
      rw [← hBeq, bq.2 heq] at hcc
      cases hcc
    exact cl_sound E C ch hch hE A sA L m (gBc E A sA) _ hI rfl AM _ hal2 hcl B hG hAB heq0 hB1 hal
      hBeq hnp
  | false =>
    rw [h7] at h
    simp only [cond_false] at h
    exact wl_sound E C ch hch hE A sA L m hI AM _ hal2 h B hG hAB heq0 hB1 hal

theorem node_sound (E : ℕ) (C : List ℕ) (hE : 0 < E) : ∀ d, ChOK E C (node E C d) := by
  intro d
  induction d with
  | zero =>
    intro A sA L m _ h
    have e : node E C 0 A sA L m = false := rfl
    rw [e] at h; cases h
  | succ d ih => exact nstep_sound E C hE (node E C d) ih

theorem memX_ok : ∀ (Xs : List (ℕ × ℕ × ℕ × ℕ)) (A sA L m : ℕ), memX Xs A sA L m = true →
    (A, sA, L, m) ∈ Xs := by
  intro Xs
  induction Xs with
  | nil => intro A sA L m h; simp [memX] at h
  | cons y ys ih =>
    intro A sA L m h
    obtain ⟨a, b, c, d⟩ := y
    rw [memX, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3, h4⟩ | h
    · have e1 : a = A := bq.1 h1
      have e2 : b = sA := bq.1 h2
      have e3 : c = L := bq.1 h3
      have e4 : d = m := bq.1 h4
      subst e1 e2 e3 e4
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (ih A sA L m h))

def XsOK (E : ℕ) (C : List ℕ) (Xs : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ y ∈ Xs, Inv y.1 y.2.1 y.2.2.1 → NodeOK E C y.1 y.2.2.1 y.2.2.2

theorem xs_nil (E : ℕ) (C : List ℕ) : XsOK E C [] := fun _ hy => by cases hy

theorem xs_cons {E : ℕ} {C : List ℕ} {a b c d : ℕ} {Xs : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Inv a b c → NodeOK E C a c d) (hX : XsOK E C Xs) : XsOK E C ((a, b, c, d) :: Xs) := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact h
  · exact hX y hy

theorem chx_sound (E : ℕ) (C : List ℕ) (hE : 0 < E) (Xs : List (ℕ × ℕ × ℕ × ℕ)) (hX : XsOK E C Xs) :
    ChOK E C (chx E C Xs) := by
  intro A sA L m hI h
  unfold chx at h
  cases hm : memX Xs A sA L m with
  | true => exact hX (A, sA, L, m) (memX_ok Xs A sA L m hm) hI
  | false =>
    rw [hm] at h
    exact node_sound E C hE 12 A sA L m hI h

theorem rl_succ (E : ℕ) (C : List ℕ) (Xs : List (ℕ × ℕ × ℕ × ℕ)) (A sA m b f p : ℕ) :
    rl E C Xs A sA m b (f + 1) p = cond (Nat.ble b p) true
      ((cond (sk p || cdv C (A * p)) true (el (chx E C Xs) E C A sA p m (AM / A))) &&
        rl E C Xs A sA m b f (nx p)) := rfl

theorem rl_sound (E : ℕ) (C : List ℕ) (hE : 0 < E) (Xs : List (ℕ × ℕ × ℕ × ℕ)) (hX : XsOK E C Xs)
    (A sA L m b : ℕ) (hI : Inv A sA L) :
    ∀ f p, rl E C Xs A sA m b f p = true → RangeOK E C A L m p b := by
  intro f
  induction f with
  | zero =>
    intro p h
    have e : rl E C Xs A sA m b 0 p = false := rfl
    rw [e] at h; cases h
  | succ f ih =>
    intro p h B hG hAB heq hB1 hpB hBb
    rw [rl_succ] at h
    cases hb : Nat.ble b p with
    | true => have := bl.1 hb; omega
    | false =>
      rw [hb] at h
      simp only [cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hpr, hLm⟩ := mf_facts L m B hG hB1
      have hL3 := hI.2.2.1
      rcases Nat.lt_or_ge p B.minFac with hlt | hge
      · exact ih (nx p) h2 B hG hAB heq hB1 (nx_le p _ hpr (by omega) hlt) hBb
      · have hpm : B.minFac = p := le_antisymm hge hpB
        rw [hpm] at hpr hLm
        have hpB' : p ∣ B := by rw [← hpm]; exact Nat.minFac_dvd B
        rw [sk_false p hpr, Bool.false_or] at h1
        cases hc : cdv C (A * p) with
        | true => exact cdv_dvd C _ _ (Nat.mul_dvd_mul_left A hpB') hc
        | false =>
          rw [hc] at h1
          simp only [cond_false] at h1
          exact el_ok E C (chx E C Xs) (chx_sound E C hE Xs hX) A sA L m p hI hpr hLm h1 B hG hAB heq hpm

theorem rlR (E : ℕ) (C : List ℕ) (hE : 0 < E) (Xs : List (ℕ × ℕ × ℕ × ℕ)) (hX : XsOK E C Xs)
    (A sA L m a b : ℕ) (hI : Inv A sA L) (h : rl E C Xs A sA m b AM a = true) : RangeOK E C A L m a b :=
  rl_sound E C hE Xs hX A sA L m b hI AM a h

theorem range_join {E : ℕ} {C : List ℕ} {A L m a b c : ℕ} (h1 : RangeOK E C A L m a b)
    (h2 : RangeOK E C A L m b c) : RangeOK E C A L m a c := by
  intro B hG hAB heq hB1 ha hc
  rcases Nat.lt_or_ge B.minFac b with h | h
  · exact h1 B hG hAB heq hB1 ha h
  · exact h2 B hG hAB heq hB1 h hc

theorem range_nil (E : ℕ) (C : List ℕ) (A L m a : ℕ) : RangeOK E C A L m a a := by
  intro B _ _ _ _ h1 h2; omega

theorem hd_eq (E A sA L m lo hi : ℕ) : hd E A sA L m lo hi =
    ((!(Nat.beq m 0)) && (Nat.blt sA (2 * A) && (Nat.ble lo (al (lof E A sA L)) &&
      stq sA (2 * A) hi m (AM / A)))) := rfl

theorem head_sound (E : ℕ) (C : List ℕ) (hE : 0 < E) (A sA L m lo hi : ℕ) (hI : Inv A sA L) (h2 : 2 ≤ hi)
    (h : hd E A sA L m lo hi = true) (hR : RangeOK E C A L m lo hi) : NodeOK E C A L m := by
  intro B hG hAB heq0
  have heq := eqs E A sA L m B hI hG heq0
  rw [hd_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hlt, hlo, hs⟩ := h
  have hm : m ≠ 0 := fun e => by rw [e] at hc; cases hc
  have hB1 := good_one L m B hG hm
  obtain ⟨hpr, hLp⟩ := mf_facts L m B hG hB1
  have hl := lof_ok E A sA L B (bt.1 hlt) hB1 hLp heq
  have hL3 := hI.2.2.1
  have hal : al (lof E A sA L) ≤ B.minFac := al_le _ _ hpr (by omega) hl
  rcases Nat.lt_or_ge B.minFac hi with h1 | h1
  · exact hR B hG hAB heq0 hB1 (le_trans (bl.1 hlo) hal) h1
  · exact (stq_stop E A sA hi m B hE h2 hG.1 (fun q hq => le_trans h1 (minfac_le_q B q hq)) hG.2.2
      (le_bmax A B hI.1 hAB) hs heq).elim

theorem sig3 : ∀ a : ℕ, 2 * sigma 1 (3 ^ a) + 1 = 3 ^ (a + 1) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sig_pps 3 a Nat.prime_three, pow_succ 3 (a + 1), ← ih]
    ring

theorem root_inv (a sA : ℕ) (ha : 1 ≤ a) (h : 2 * sA + 1 = 3 ^ (a + 1)) : Inv (3 ^ a) sA 3 := by
  refine ⟨pow_pos (by norm_num) a, ?_, le_rfl, ?_⟩
  · have := sig3 a
    omega
  · intro q hq
    rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_three, Finset.mem_singleton] at hq
    omega

theorem root_node (E : ℕ) (C : List ℕ) (hE : 0 < E) (a sA : ℕ) (ha : 1 ≤ a) (h : 2 * sA + 1 = 3 ^ (a + 1))
    (hn : node E C 12 (3 ^ a) sA 3 9 = true) : NodeOK E C (3 ^ a) 3 9 :=
  node_sound E C hE 12 _ _ _ _ (root_inv a sA ha h) hn

theorem fin (E : ℕ) (C : List ℕ) (hR : ∀ a, 1 ≤ a → a ≤ 21 → NodeOK E C (3 ^ a) 3 9) :
    ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
      sigma 1 n = 2 * n + E → ∃ b ∈ C, b ∣ n := by
  intro n hn hodd h3 hcard ha heq
  rw [Finset.mem_Icc] at ha
  have hn0 : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hodd)
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 3
  set a := n.factorization 3 with ha_def
  set B := n / 3 ^ a with hB_def
  have hB0 : 0 < B := Nat.ordCompl_pos 3 hn0
  have hcop : Nat.Coprime (3 ^ a) B :=
    Nat.Coprime.pow_left a (Nat.coprime_ordCompl Nat.prime_three hn0)
  have hpf : n.primeFactors = {3} ∪ B.primeFactors := by
    conv_lhs => rw [← hsplit]
    rw [Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_prime_pow (by omega) Nat.prime_three]
  have h3n : 3 ∉ B.primeFactors := fun hh =>
    Nat.not_dvd_ordCompl Nat.prime_three hn0 (Nat.dvd_of_mem_primeFactors hh)
  have hG : Good 3 9 B := by
    refine ⟨hB0, fun q hq => ?_, ?_⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqB := Nat.dvd_of_mem_primeFactors hq
      have hqn : q ∣ n := dvd_trans hqB (Nat.ordCompl_dvd n 3)
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hqn)
      have hq3 : q ≠ 3 := fun e => h3n (e ▸ hq)
      have := hqp.two_le
      omega
    · rw [hpf, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 h3n),
        Finset.card_singleton] at hcard
      omega
  have hAB : 3 ^ a * B ≤ AM := by
    rw [hsplit]
    show n ≤ 999999999999999999999
    norm_num at hn
    omega
  have hc := hR a ha.1 ha.2 B hG hAB (by rw [hsplit]; exact heq)
  rw [hsplit] at hc
  exact cdv_ex C n hc


def C2 : List Nat := []

set_option maxHeartbeats 0 in
def e2n0 : PLift (Inv 441525 864032 29 → NodeOK 2 C2 441525 29 6) := by
  have h0 : hd 2 441525 864032 29 6 47 277 = true := by decide +kernel
  have c0 : rl 2 C2 [] 441525 864032 6 85 AM 47 = true := by decide +kernel
  have c1 : rl 2 C2 [] 441525 864032 6 127 AM 85 = true := by decide +kernel
  have c2 : rl 2 C2 [] 441525 864032 6 277 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 441525 864032 29 6 47 277 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 441525 864032 29 6 47 85 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 441525 864032 29 6 85 127 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 441525 864032 29 6 127 277 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n1 : PLift (Inv 643125 1250912 35 → NodeOK 2 C2 643125 35 6) := by
  have h0 : hd 2 643125 1250912 35 6 37 217 = true := by decide +kernel
  have c0 : rl 2 C2 [] 643125 1250912 6 67 AM 37 = true := by decide +kernel
  have c1 : rl 2 C2 [] 643125 1250912 6 85 AM 67 = true := by decide +kernel
  have c2 : rl 2 C2 [] 643125 1250912 6 217 AM 85 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 643125 1250912 35 6 37 217 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 643125 1250912 35 6 37 67 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 643125 1250912 35 6 67 85 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 643125 1250912 35 6 85 217 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n2 : PLift (Inv 835275 1658624 43 → NodeOK 2 C2 835275 43 5) := by
  have h0 : hd 2 835275 1658624 43 5 143 701 = true := by decide +kernel
  have c0 : rl 2 C2 [] 835275 1658624 5 337 AM 143 = true := by decide +kernel
  have c1 : rl 2 C2 [] 835275 1658624 5 701 AM 337 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 835275 1658624 43 5 143 701 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 835275 1658624 43 5 143 337 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 835275 1658624 43 5 337 701 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n3 : PLift (Inv 1184925 2337152 61 → NodeOK 2 C2 1184925 61 5) := by
  have h0 : hd 2 1184925 2337152 61 5 73 361 = true := by decide +kernel
  have c0 : rl 2 C2 [] 1184925 2337152 5 127 AM 73 = true := by decide +kernel
  have c1 : rl 2 C2 [] 1184925 2337152 5 361 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 1184925 2337152 61 5 73 361 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1184925 2337152 61 5 73 127 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1184925 2337152 61 5 127 361 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n4 : PLift (Inv 1301475 2563328 67 → NodeOK 2 C2 1301475 67 5) := by
  have h0 : hd 2 1301475 2563328 67 5 71 329 = true := by decide +kernel
  have c0 : rl 2 C2 [] 1301475 2563328 5 157 AM 71 = true := by decide +kernel
  have c1 : rl 2 C2 [] 1301475 2563328 5 329 AM 157 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 1301475 2563328 67 5 71 329 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1301475 2563328 67 5 71 157 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1301475 2563328 67 5 157 329 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n5 : PLift (Inv 1651125 3241856 85 → NodeOK 2 C2 1651125 85 5) := by
  have h0 : hd 2 1651125 3241856 85 5 89 275 = true := by decide +kernel
  have c0 : rl 2 C2 [] 1651125 3241856 5 103 AM 89 = true := by decide +kernel
  have c1 : rl 2 C2 [] 1651125 3241856 5 275 AM 103 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 1651125 3241856 85 5 89 275 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1651125 3241856 85 5 89 103 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1651125 3241856 85 5 103 275 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n6 : PLift (Inv 19425 37696 37 → NodeOK 2 C2 19425 37 6) := by
  have h0 : hd 2 19425 37696 37 6 41 203 = true := by decide +kernel
  have c0 : rl 2 C2 [(835275, 1658624, 43, 5), (1184925, 2337152, 61, 5), (1301475, 2563328, 67, 5)] 19425 37696 6 77 AM 41 = true := by decide +kernel
  have c1 : rl 2 C2 [(1651125, 3241856, 85, 5)] 19425 37696 6 101 AM 77 = true := by decide +kernel
  have c2 : rl 2 C2 [] 19425 37696 6 203 AM 101 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 19425 37696 37 6 41 203 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(835275, 1658624, 43, 5), (1184925, 2337152, 61, 5), (1301475, 2563328, 67, 5)] (xs_cons e2n2.down (xs_cons e2n3.down (xs_cons e2n4.down (xs_nil 2 C2)))) 19425 37696 37 6 41 77 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [(1651125, 3241856, 85, 5)] (xs_cons e2n5.down (xs_nil 2 C2)) 19425 37696 37 6 77 101 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 19425 37696 37 6 101 203 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n7 : PLift (Inv 882525 1709216 41 → NodeOK 2 C2 882525 41 6) := by
  have h0 : hd 2 882525 1709216 41 6 43 191 = true := by decide +kernel
  have c0 : rl 2 C2 [] 882525 1709216 6 67 AM 43 = true := by decide +kernel
  have c1 : rl 2 C2 [] 882525 1709216 6 191 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 882525 1709216 41 6 43 191 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 882525 1709216 41 6 43 67 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 882525 1709216 41 6 67 191 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n8 : PLift (Inv 1377075 2706176 61 → NodeOK 2 C2 1377075 61 5) := by
  have h0 : hd 2 1377075 2706176 61 5 65 287 = true := by decide +kernel
  have c0 : rl 2 C2 [] 1377075 2706176 5 101 AM 65 = true := by decide +kernel
  have c1 : rl 2 C2 [] 1377075 2706176 5 287 AM 101 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 1377075 2706176 61 5 65 287 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1377075 2706176 61 5 65 101 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1377075 2706176 61 5 101 287 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n9 : PLift (Inv 1512525 2968064 67 → NodeOK 2 C2 1512525 67 5) := by
  have h0 : hd 2 1512525 2968064 67 5 71 265 = true := by decide +kernel
  have c0 : rl 2 C2 [] 1512525 2968064 5 91 AM 71 = true := by decide +kernel
  have c1 : rl 2 C2 [] 1512525 2968064 5 127 AM 91 = true := by decide +kernel
  have c2 : rl 2 C2 [] 1512525 2968064 5 265 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 1512525 2968064 67 5 71 265 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1512525 2968064 67 5 71 91 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1512525 2968064 67 5 91 127 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 1512525 2968064 67 5 127 265 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n10 : PLift (Inv 22575 43648 43 → NodeOK 2 C2 22575 43 6) := by
  have h0 : hd 2 22575 43648 43 6 47 179 = true := by decide +kernel
  have c0 : rl 2 C2 [(1377075, 2706176, 61, 5), (1512525, 2968064, 67, 5)] 22575 43648 6 73 AM 47 = true := by decide +kernel
  have c1 : rl 2 C2 [] 22575 43648 6 83 AM 73 = true := by decide +kernel
  have c2 : rl 2 C2 [] 22575 43648 6 179 AM 83 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 22575 43648 43 6 47 179 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(1377075, 2706176, 61, 5), (1512525, 2968064, 67, 5)] (xs_cons e2n8.down (xs_cons e2n9.down (xs_nil 2 C2))) 22575 43648 43 6 47 73 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 22575 43648 43 6 73 83 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 22575 43648 43 6 83 179 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n11 : PLift (Inv 32025 61504 61 → NodeOK 2 C2 32025 61 6) := by
  have h0 : hd 2 32025 61504 61 6 65 149 = true := by decide +kernel
  have c0 : rl 2 C2 [] 32025 61504 6 73 AM 65 = true := by decide +kernel
  have c1 : rl 2 C2 [] 32025 61504 6 149 AM 73 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 32025 61504 61 6 65 149 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 32025 61504 61 6 65 73 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 32025 61504 61 6 73 149 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n12 : PLift (Inv 525 992 7 → NodeOK 2 C2 525 7 7) := by
  have h0 : hd 2 525 992 7 7 19 125 = true := by decide +kernel
  have c0 : rl 2 C2 [(441525, 864032, 29, 6), (643125, 1250912, 35, 6), (19425, 37696, 37, 6), (882525, 1709216, 41, 6), (22575, 43648, 43, 6)] 525 992 7 59 AM 19 = true := by decide +kernel
  have c1 : rl 2 C2 [(32025, 61504, 61, 6)] 525 992 7 67 AM 59 = true := by decide +kernel
  have c2 : rl 2 C2 [] 525 992 7 77 AM 67 = true := by decide +kernel
  have c3 : rl 2 C2 [] 525 992 7 125 AM 77 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 525 992 7 7 19 125 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(441525, 864032, 29, 6), (643125, 1250912, 35, 6), (19425, 37696, 37, 6), (882525, 1709216, 41, 6), (22575, 43648, 43, 6)] (xs_cons e2n0.down (xs_cons e2n1.down (xs_cons e2n6.down (xs_cons e2n7.down (xs_cons e2n10.down (xs_nil 2 C2)))))) 525 992 7 7 19 59 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [(32025, 61504, 61, 6)] (xs_cons e2n11.down (xs_nil 2 C2)) 525 992 7 7 59 67 hI c1)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 525 992 7 7 67 77 hI c2)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 525 992 7 7 77 125 hI c3))))⟩

set_option maxHeartbeats 0 in
def e2n13 : PLift (Inv 117975 230888 13 → NodeOK 2 C2 117975 13 6) := by
  have h0 : hd 2 117975 230888 13 6 47 281 = true := by decide +kernel
  have c0 : rl 2 C2 [] 117975 230888 6 67 AM 47 = true := by decide +kernel
  have c1 : rl 2 C2 [] 117975 230888 6 73 AM 67 = true := by decide +kernel
  have c2 : rl 2 C2 [] 117975 230888 6 85 AM 73 = true := by decide +kernel
  have c3 : rl 2 C2 [] 117975 230888 6 97 AM 85 = true := by decide +kernel
  have c4 : rl 2 C2 [] 117975 230888 6 157 AM 97 = true := by decide +kernel
  have c5 : rl 2 C2 [] 117975 230888 6 281 AM 157 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 117975 230888 13 6 47 281 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 117975 230888 13 6 47 67 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 117975 230888 13 6 67 73 hI c1)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 117975 230888 13 6 73 85 hI c2)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 117975 230888 13 6 85 97 hI c3)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 117975 230888 13 6 97 157 hI c4)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 117975 230888 13 6 157 281 hI c5))))))⟩

set_option maxHeartbeats 0 in
def e2n14 : PLift (Inv 2622675 5063044 17 → NodeOK 2 C2 2622675 17 6) := by
  have h0 : hd 2 2622675 5063044 17 6 29 173 = true := by decide +kernel
  have c0 : rl 2 C2 [] 2622675 5063044 6 85 AM 29 = true := by decide +kernel
  have c1 : rl 2 C2 [] 2622675 5063044 6 173 AM 85 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 2622675 5063044 17 6 29 173 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2622675 5063044 17 6 29 85 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2622675 5063044 17 6 85 173 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n15 : PLift (Inv 9075 16492 11 → NodeOK 2 C2 9075 11 7) := by
  have h0 : hd 2 9075 16492 11 7 13 77 = true := by decide +kernel
  have c0 : rl 2 C2 [(117975, 230888, 13, 6), (2622675, 5063044, 17, 6)] 9075 16492 7 37 AM 13 = true := by decide +kernel
  have c1 : rl 2 C2 [] 9075 16492 7 77 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 9075 16492 11 7 13 77 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(117975, 230888, 13, 6), (2622675, 5063044, 17, 6)] (xs_cons e2n13.down (xs_cons e2n14.down (xs_nil 2 C2))) 9075 16492 11 7 13 37 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 9075 16492 11 7 37 77 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n16 : PLift (Inv 975 1736 13 → NodeOK 2 C2 975 13 7) := by
  have h0 : hd 2 975 1736 13 7 17 61 = true := by decide +kernel
  have c0 : rl 2 C2 [] 975 1736 7 19 AM 17 = true := by decide +kernel
  have c1 : rl 2 C2 [] 975 1736 7 61 AM 19 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 975 1736 13 7 17 61 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 975 1736 13 7 17 19 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 975 1736 13 7 19 61 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n17 : PLift (Inv 75 124 5 → NodeOK 2 C2 75 5 8) := by
  have h0 : hd 2 75 124 5 8 7 43 = true := by decide +kernel
  have c0 : rl 2 C2 [(525, 992, 7, 7), (9075, 16492, 11, 7), (975, 1736, 13, 7)] 75 124 8 17 AM 7 = true := by decide +kernel
  have c1 : rl 2 C2 [] 75 124 8 43 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 75 124 5 8 7 43 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(525, 992, 7, 7), (9075, 16492, 11, 7), (975, 1736, 13, 7)] (xs_cons e2n12.down (xs_cons e2n15.down (xs_cons e2n16.down (xs_nil 2 C2)))) 75 124 5 8 7 17 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 75 124 5 8 17 43 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n18 : PLift (Inv 406875 799744 31 → NodeOK 2 C2 406875 31 6) := by
  have h0 : hd 2 406875 799744 31 6 59 347 = true := by decide +kernel
  have c0 : rl 2 C2 [] 406875 799744 6 127 AM 59 = true := by decide +kernel
  have c1 : rl 2 C2 [] 406875 799744 6 163 AM 127 = true := by decide +kernel
  have c2 : rl 2 C2 [] 406875 799744 6 347 AM 163 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 406875 799744 31 6 59 347 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 406875 799744 31 6 59 127 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 406875 799744 31 6 127 163 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 406875 799744 31 6 163 347 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n19 : PLift (Inv 485625 949696 37 → NodeOK 2 C2 485625 37 6) := by
  have h0 : hd 2 485625 949696 37 6 47 269 = true := by decide +kernel
  have c0 : rl 2 C2 [] 485625 949696 6 85 AM 47 = true := by decide +kernel
  have c1 : rl 2 C2 [] 485625 949696 6 103 AM 85 = true := by decide +kernel
  have c2 : rl 2 C2 [] 485625 949696 6 269 AM 103 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 485625 949696 37 6 47 269 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 485625 949696 37 6 47 85 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 485625 949696 37 6 85 103 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 485625 949696 37 6 103 269 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n20 : PLift (Inv 564375 1099648 43 → NodeOK 2 C2 564375 43 6) := by
  have h0 : hd 2 564375 1099648 43 6 47 233 = true := by decide +kernel
  have c0 : rl 2 C2 [] 564375 1099648 6 67 AM 47 = true := by decide +kernel
  have c1 : rl 2 C2 [] 564375 1099648 6 91 AM 67 = true := by decide +kernel
  have c2 : rl 2 C2 [] 564375 1099648 6 233 AM 91 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 564375 1099648 43 6 47 233 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 564375 1099648 43 6 47 67 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 564375 1099648 43 6 67 91 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 564375 1099648 43 6 91 233 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n21 : PLift (Inv 13125 24992 7 → NodeOK 2 C2 13125 7 7) := by
  have h0 : hd 2 13125 24992 7 7 23 145 = true := by decide +kernel
  have c0 : rl 2 C2 [(406875, 799744, 31, 6), (485625, 949696, 37, 6), (564375, 1099648, 43, 6)] 13125 24992 7 61 AM 23 = true := by decide +kernel
  have c1 : rl 2 C2 [] 13125 24992 7 67 AM 61 = true := by decide +kernel
  have c2 : rl 2 C2 [] 13125 24992 7 145 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 13125 24992 7 7 23 145 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(406875, 799744, 31, 6), (485625, 949696, 37, 6), (564375, 1099648, 43, 6)] (xs_cons e2n18.down (xs_cons e2n19.down (xs_cons e2n20.down (xs_nil 2 C2)))) 13125 24992 7 7 23 61 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 13125 24992 7 7 61 67 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 13125 24992 7 7 67 145 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n22 : PLift (Inv 24375 43736 13 → NodeOK 2 C2 24375 13 7) := by
  have h0 : hd 2 24375 43736 13 7 17 65 = true := by decide +kernel
  have c0 : rl 2 C2 [] 24375 43736 7 37 AM 17 = true := by decide +kernel
  have c1 : rl 2 C2 [] 24375 43736 7 65 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 24375 43736 13 7 17 65 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 24375 43736 13 7 17 37 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 24375 43736 13 7 37 65 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n23 : PLift (Inv 1875 3124 5 → NodeOK 2 C2 1875 5 8) := by
  have h0 : hd 2 1875 3124 5 8 7 47 = true := by decide +kernel
  have c0 : rl 2 C2 [(13125, 24992, 7, 7), (24375, 43736, 13, 7)] 1875 3124 8 47 AM 7 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 1875 3124 5 8 7 47 hI (by norm_num) h0
    (rlR 2 C2 (by norm_num) [(13125, 24992, 7, 7), (24375, 43736, 13, 7)] (xs_cons e2n21.down (xs_cons e2n22.down (xs_nil 2 C2))) 1875 3124 5 8 7 47 hI c0)⟩

set_option maxHeartbeats 0 in
def e2n24 : PLift (Inv 46875 78124 5 → NodeOK 2 C2 46875 5 8) := by
  have h0 : hd 2 46875 78124 5 8 7 47 = true := by decide +kernel
  have c0 : rl 2 C2 [] 46875 78124 8 11 AM 7 = true := by decide +kernel
  have c1 : rl 2 C2 [] 46875 78124 8 47 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 46875 78124 5 8 7 47 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 46875 78124 5 8 7 11 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 46875 78124 5 8 11 47 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n25 : PLift (Inv 3 4 3 → NodeOK 2 C2 3 3 9) := by
  have h0 : hd 2 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 2 C2 [(75, 124, 5, 8), (1875, 3124, 5, 8), (46875, 78124, 5, 8)] 3 4 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 2 C2 [] 3 4 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 2 C2 [] 3 4 9 23 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(75, 124, 5, 8), (1875, 3124, 5, 8), (46875, 78124, 5, 8)] (xs_cons e2n17.down (xs_cons e2n23.down (xs_cons e2n24.down (xs_nil 2 C2)))) 3 4 3 9 5 7 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 3 4 3 9 7 11 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 3 4 3 9 11 23 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n26 : PLift (Inv 65025 123721 17 → NodeOK 2 C2 65025 17 7) := by
  have h0 : hd 2 65025 123721 17 7 23 143 = true := by decide +kernel
  have c0 : rl 2 C2 [] 65025 123721 7 53 AM 23 = true := by decide +kernel
  have c1 : rl 2 C2 [] 65025 123721 7 143 AM 53 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 65025 123721 17 7 23 143 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 65025 123721 17 7 23 53 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 65025 123721 17 7 53 143 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n27 : PLift (Inv 119025 222859 23 → NodeOK 2 C2 119025 23 7) := by
  have h0 : hd 2 119025 222859 23 7 25 107 = true := by decide +kernel
  have c0 : rl 2 C2 [] 119025 222859 7 43 AM 25 = true := by decide +kernel
  have c1 : rl 2 C2 [] 119025 222859 7 107 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 119025 222859 23 7 25 107 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 119025 222859 23 7 25 43 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 119025 222859 23 7 43 107 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n28 : PLift (Inv 225 403 5 → NodeOK 2 C2 225 5 8) := by
  have h0 : hd 2 225 403 5 8 11 77 = true := by decide +kernel
  have c0 : rl 2 C2 [(65025, 123721, 17, 7), (119025, 222859, 23, 7)] 225 403 8 35 AM 11 = true := by decide +kernel
  have c1 : rl 2 C2 [] 225 403 8 47 AM 35 = true := by decide +kernel
  have c2 : rl 2 C2 [] 225 403 8 77 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 225 403 5 8 11 77 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(65025, 123721, 17, 7), (119025, 222859, 23, 7)] (xs_cons e2n26.down (xs_cons e2n27.down (xs_nil 2 C2))) 225 403 5 8 11 35 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 225 403 5 8 35 47 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 225 403 5 8 47 77 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n29 : PLift (Inv 5625 10153 5 → NodeOK 2 C2 5625 5 8) := by
  have h0 : hd 2 5625 10153 5 8 11 79 = true := by decide +kernel
  have c0 : rl 2 C2 [] 5625 10153 8 31 AM 11 = true := by decide +kernel
  have c1 : rl 2 C2 [] 5625 10153 8 55 AM 31 = true := by decide +kernel
  have c2 : rl 2 C2 [] 5625 10153 8 79 AM 55 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 5625 10153 5 8 11 79 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 5625 10153 5 8 11 31 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 5625 10153 5 8 31 55 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 5625 10153 5 8 55 79 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n30 : PLift (Inv 63 104 7 → NodeOK 2 C2 63 7 8) := by
  have h0 : hd 2 63 104 7 8 11 43 = true := by decide +kernel
  have c0 : rl 2 C2 [] 63 104 8 17 AM 11 = true := by decide +kernel
  have c1 : rl 2 C2 [] 63 104 8 19 AM 17 = true := by decide +kernel
  have c2 : rl 2 C2 [] 63 104 8 43 AM 19 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 63 104 7 8 11 43 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 63 104 7 8 11 17 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 63 104 7 8 17 19 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 63 104 7 8 19 43 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n31 : PLift (Inv 9 13 3 → NodeOK 2 C2 9 3 9) := by
  have h0 : hd 2 9 13 3 9 5 29 = true := by decide +kernel
  have c0 : rl 2 C2 [(225, 403, 5, 8), (5625, 10153, 5, 8)] 9 13 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 2 C2 [(63, 104, 7, 8)] 9 13 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 2 C2 [] 9 13 9 29 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 9 13 3 9 5 29 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(225, 403, 5, 8), (5625, 10153, 5, 8)] (xs_cons e2n28.down (xs_cons e2n29.down (xs_nil 2 C2))) 9 13 3 9 5 7 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [(63, 104, 7, 8)] (xs_cons e2n30.down (xs_nil 2 C2)) 9 13 3 9 7 11 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 9 13 3 9 11 29 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n32 : PLift (Inv 54621 98240 17 → NodeOK 2 C2 54621 17 7) := by
  have h0 : hd 2 54621 98240 17 7 19 67 = true := by decide +kernel
  have c0 : rl 2 C2 [] 54621 98240 7 37 AM 19 = true := by decide +kernel
  have c1 : rl 2 C2 [] 54621 98240 7 67 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 54621 98240 17 7 19 67 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 54621 98240 17 7 19 37 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 54621 98240 17 7 37 67 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n33 : PLift (Inv 189 320 7 → NodeOK 2 C2 189 7 8) := by
  have h0 : hd 2 189 320 7 8 11 49 = true := by decide +kernel
  have c0 : rl 2 C2 [(54621, 98240, 17, 7)] 189 320 8 19 AM 11 = true := by decide +kernel
  have c1 : rl 2 C2 [] 189 320 8 49 AM 19 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 189 320 7 8 11 49 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(54621, 98240, 17, 7)] (xs_cons e2n32.down (xs_nil 2 C2)) 189 320 7 8 11 19 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 189 320 7 8 19 49 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n34 : PLift (Inv 27 40 3 → NodeOK 2 C2 27 3 9) := by
  have h0 : hd 2 27 40 3 9 5 31 = true := by decide +kernel
  have c0 : rl 2 C2 [] 27 40 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 2 C2 [(189, 320, 7, 8)] 27 40 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 2 C2 [] 27 40 9 13 AM 11 = true := by decide +kernel
  have c3 : rl 2 C2 [] 27 40 9 31 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 27 40 3 9 5 31 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 27 40 3 9 5 7 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [(189, 320, 7, 8)] (xs_cons e2n33.down (xs_nil 2 C2)) 27 40 3 9 7 11 hI c1)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 27 40 3 9 11 13 hI c2)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 27 40 3 9 13 31 hI c3))))⟩

set_option maxHeartbeats 0 in
def e2n35 : PLift (Inv 2025 3751 5 → NodeOK 2 C2 2025 5 8) := by
  have h0 : hd 2 2025 3751 5 8 13 107 = true := by decide +kernel
  have c0 : rl 2 C2 [] 2025 3751 8 37 AM 13 = true := by decide +kernel
  have c1 : rl 2 C2 [] 2025 3751 8 41 AM 37 = true := by decide +kernel
  have c2 : rl 2 C2 [] 2025 3751 8 61 AM 41 = true := by decide +kernel
  have c3 : rl 2 C2 [] 2025 3751 8 107 AM 61 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 2025 3751 5 8 13 107 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2025 3751 5 8 13 37 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2025 3751 5 8 37 41 hI c1)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2025 3751 5 8 41 61 hI c2)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2025 3751 5 8 61 107 hI c3))))⟩

set_option maxHeartbeats 0 in
def e2n36 : PLift (Inv 163863 297176 17 → NodeOK 2 C2 163863 17 7) := by
  have h0 : hd 2 163863 297176 17 7 19 73 = true := by decide +kernel
  have c0 : rl 2 C2 [] 163863 297176 7 29 AM 19 = true := by decide +kernel
  have c1 : rl 2 C2 [] 163863 297176 7 73 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 163863 297176 17 7 19 73 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 163863 297176 17 7 19 29 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 163863 297176 17 7 29 73 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n37 : PLift (Inv 567 968 7 → NodeOK 2 C2 567 7 8) := by
  have h0 : hd 2 567 968 7 8 11 53 = true := by decide +kernel
  have c0 : rl 2 C2 [(163863, 297176, 17, 7)] 567 968 8 31 AM 11 = true := by decide +kernel
  have c1 : rl 2 C2 [] 567 968 8 53 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 567 968 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(163863, 297176, 17, 7)] (xs_cons e2n36.down (xs_nil 2 C2)) 567 968 7 8 11 31 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 567 968 7 8 31 53 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n38 : PLift (Inv 81 121 3 → NodeOK 2 C2 81 3 9) := by
  have h0 : hd 2 81 121 3 9 5 35 = true := by decide +kernel
  have c0 : rl 2 C2 [(2025, 3751, 5, 8)] 81 121 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 2 C2 [(567, 968, 7, 8)] 81 121 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 2 C2 [] 81 121 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 81 121 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(2025, 3751, 5, 8)] (xs_cons e2n35.down (xs_nil 2 C2)) 81 121 3 9 5 7 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [(567, 968, 7, 8)] (xs_cons e2n37.down (xs_nil 2 C2)) 81 121 3 9 7 11 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 81 121 3 9 11 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n39 : PLift (Inv 6075 11284 5 → NodeOK 2 C2 6075 5 8) := by
  have h0 : hd 2 6075 11284 5 8 17 109 = true := by decide +kernel
  have c0 : rl 2 C2 [] 6075 11284 8 43 AM 17 = true := by decide +kernel
  have c1 : rl 2 C2 [] 6075 11284 8 109 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 6075 11284 5 8 17 109 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 6075 11284 5 8 17 43 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 6075 11284 5 8 43 109 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n40 : PLift (Inv 243 364 3 → NodeOK 2 C2 243 3 9) := by
  have h0 : hd 2 243 364 3 9 5 35 = true := by decide +kernel
  have c0 : rl 2 C2 [(6075, 11284, 5, 8)] 243 364 9 35 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 243 364 3 9 5 35 hI (by norm_num) h0
    (rlR 2 C2 (by norm_num) [(6075, 11284, 5, 8)] (xs_cons e2n39.down (xs_nil 2 C2)) 243 364 3 9 5 35 hI c0)⟩

set_option maxHeartbeats 0 in
def e2n41 : PLift (Inv 18225 33883 5 → NodeOK 2 C2 18225 5 8) := by
  have h0 : hd 2 18225 33883 5 8 17 113 = true := by decide +kernel
  have c0 : rl 2 C2 [] 18225 33883 8 55 AM 17 = true := by decide +kernel
  have c1 : rl 2 C2 [] 18225 33883 8 113 AM 55 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 18225 33883 5 8 17 113 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 18225 33883 5 8 17 55 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 18225 33883 5 8 55 113 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n42 : PLift (Inv 729 1093 3 → NodeOK 2 C2 729 3 9) := by
  have h0 : hd 2 729 1093 3 9 5 35 = true := by decide +kernel
  have c0 : rl 2 C2 [(18225, 33883, 5, 8)] 729 1093 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 2 C2 [] 729 1093 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 2 C2 [] 729 1093 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 729 1093 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [(18225, 33883, 5, 8)] (xs_cons e2n41.down (xs_nil 2 C2)) 729 1093 3 9 5 7 hI c0)
      (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 729 1093 3 9 7 11 hI c1)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 729 1093 3 9 11 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e2n43 : PLift (Inv 2187 3280 3 → NodeOK 2 C2 2187 3 9) := by
  have h0 : hd 2 2187 3280 3 9 5 35 = true := by decide +kernel
  have c0 : rl 2 C2 [] 2187 3280 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 2 C2 [] 2187 3280 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 2187 3280 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2187 3280 3 9 5 11 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 2187 3280 3 9 11 35 hI c1))⟩

set_option maxHeartbeats 0 in
def e2n44 : PLift (Inv 6561 9841 3 → NodeOK 2 C2 6561 3 9) := by
  have h0 : hd 2 6561 9841 3 9 5 35 = true := by decide +kernel
  have c0 : rl 2 C2 [] 6561 9841 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 2 C2 [] 6561 9841 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 2 C2 (by norm_num) 6561 9841 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 6561 9841 3 9 5 11 hI c0)
      (rlR 2 C2 (by norm_num) [] (xs_nil 2 C2) 6561 9841 3 9 11 35 hI c1))⟩

set_option maxHeartbeats 0 in
def e2r1 : PLift (NodeOK 2 C2 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e2n25.down hI⟩

set_option maxHeartbeats 0 in
def e2r2 : PLift (NodeOK 2 C2 (3 ^ 2) 3 9) := by
  have hI := root_inv 2 13 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hI ⊢
  exact ⟨e2n31.down hI⟩

set_option maxHeartbeats 0 in
def e2r3 : PLift (NodeOK 2 C2 (3 ^ 3) 3 9) := by
  have hI := root_inv 3 40 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 3 = 27 by norm_num] at hI ⊢
  exact ⟨e2n34.down hI⟩

set_option maxHeartbeats 0 in
def e2r4 : PLift (NodeOK 2 C2 (3 ^ 4) 3 9) := by
  have hI := root_inv 4 121 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 4 = 81 by norm_num] at hI ⊢
  exact ⟨e2n38.down hI⟩

set_option maxHeartbeats 0 in
def e2r5 : PLift (NodeOK 2 C2 (3 ^ 5) 3 9) := by
  have hI := root_inv 5 364 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 5 = 243 by norm_num] at hI ⊢
  exact ⟨e2n40.down hI⟩

set_option maxHeartbeats 0 in
def e2r6 : PLift (NodeOK 2 C2 (3 ^ 6) 3 9) := by
  have hI := root_inv 6 1093 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 6 = 729 by norm_num] at hI ⊢
  exact ⟨e2n42.down hI⟩

set_option maxHeartbeats 0 in
def e2r7 : PLift (NodeOK 2 C2 (3 ^ 7) 3 9) := by
  have hI := root_inv 7 3280 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 7 = 2187 by norm_num] at hI ⊢
  exact ⟨e2n43.down hI⟩

set_option maxHeartbeats 0 in
def e2r8 : PLift (NodeOK 2 C2 (3 ^ 8) 3 9) := by
  have hI := root_inv 8 9841 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 8 = 6561 by norm_num] at hI ⊢
  exact ⟨e2n44.down hI⟩

set_option maxHeartbeats 0 in
def e2r9 : PLift (NodeOK 2 C2 (3 ^ 9) 3 9) := by
  have h : node 2 C2 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r10 : PLift (NodeOK 2 C2 (3 ^ 10) 3 9) := by
  have h : node 2 C2 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r11 : PLift (NodeOK 2 C2 (3 ^ 11) 3 9) := by
  have h : node 2 C2 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r12 : PLift (NodeOK 2 C2 (3 ^ 12) 3 9) := by
  have h : node 2 C2 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r13 : PLift (NodeOK 2 C2 (3 ^ 13) 3 9) := by
  have h : node 2 C2 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r14 : PLift (NodeOK 2 C2 (3 ^ 14) 3 9) := by
  have h : node 2 C2 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r15 : PLift (NodeOK 2 C2 (3 ^ 15) 3 9) := by
  have h : node 2 C2 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r16 : PLift (NodeOK 2 C2 (3 ^ 16) 3 9) := by
  have h : node 2 C2 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r17 : PLift (NodeOK 2 C2 (3 ^ 17) 3 9) := by
  have h : node 2 C2 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r18 : PLift (NodeOK 2 C2 (3 ^ 18) 3 9) := by
  have h : node 2 C2 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r19 : PLift (NodeOK 2 C2 (3 ^ 19) 3 9) := by
  have h : node 2 C2 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r20 : PLift (NodeOK 2 C2 (3 ^ 20) 3 9) := by
  have h : node 2 C2 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e2r21 : PLift (NodeOK 2 C2 (3 ^ 21) 3 9) := by
  have h : node 2 C2 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 2 C2 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok2 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 2 → ∃ b ∈ C2, b ∣ n :=
  fin 2 C2 (fun a h1 h2 => by
    interval_cases a
    exacts [e2r1.down, e2r2.down, e2r3.down, e2r4.down, e2r5.down, e2r6.down, e2r7.down, e2r8.down, e2r9.down, e2r10.down, e2r11.down, e2r12.down, e2r13.down, e2r14.down, e2r15.down, e2r16.down, e2r17.down, e2r18.down, e2r19.down, e2r20.down, e2r21.down])

def C10 : List Nat := [9, 21]

set_option maxHeartbeats 0 in
def e10n0 : PLift (Inv 117975 230888 13 → NodeOK 10 C10 117975 13 6) := by
  have h0 : hd 10 117975 230888 13 6 47 281 = true := by decide +kernel
  have c0 : rl 10 C10 [] 117975 230888 6 67 AM 47 = true := by decide +kernel
  have c1 : rl 10 C10 [] 117975 230888 6 73 AM 67 = true := by decide +kernel
  have c2 : rl 10 C10 [] 117975 230888 6 79 AM 73 = true := by decide +kernel
  have c3 : rl 10 C10 [] 117975 230888 6 85 AM 79 = true := by decide +kernel
  have c4 : rl 10 C10 [] 117975 230888 6 97 AM 85 = true := by decide +kernel
  have c5 : rl 10 C10 [] 117975 230888 6 127 AM 97 = true := by decide +kernel
  have c6 : rl 10 C10 [] 117975 230888 6 163 AM 127 = true := by decide +kernel
  have c7 : rl 10 C10 [] 117975 230888 6 281 AM 163 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 117975 230888 13 6 47 281 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 47 67 hI c0)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 67 73 hI c1)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 73 79 hI c2)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 79 85 hI c3)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 85 97 hI c4)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 97 127 hI c5)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 127 163 hI c6)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 117975 230888 13 6 163 281 hI c7))))))))⟩

set_option maxHeartbeats 0 in
def e10n1 : PLift (Inv 2622675 5063044 17 → NodeOK 10 C10 2622675 17 6) := by
  have h0 : hd 10 2622675 5063044 17 6 29 173 = true := by decide +kernel
  have c0 : rl 10 C10 [] 2622675 5063044 6 73 AM 29 = true := by decide +kernel
  have c1 : rl 10 C10 [] 2622675 5063044 6 173 AM 73 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 2622675 5063044 17 6 29 173 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 2622675 5063044 17 6 29 73 hI c0)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 2622675 5063044 17 6 73 173 hI c1))⟩

set_option maxHeartbeats 0 in
def e10n2 : PLift (Inv 9075 16492 11 → NodeOK 10 C10 9075 11 7) := by
  have h0 : hd 10 9075 16492 11 7 13 77 = true := by decide +kernel
  have c0 : rl 10 C10 [(117975, 230888, 13, 6), (2622675, 5063044, 17, 6)] 9075 16492 7 29 AM 13 = true := by decide +kernel
  have c1 : rl 10 C10 [] 9075 16492 7 77 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 9075 16492 11 7 13 77 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [(117975, 230888, 13, 6), (2622675, 5063044, 17, 6)] (xs_cons e10n0.down (xs_cons e10n1.down (xs_nil 10 C10))) 9075 16492 11 7 13 29 hI c0)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 9075 16492 11 7 29 77 hI c1))⟩

set_option maxHeartbeats 0 in
def e10n3 : PLift (Inv 281775 532952 17 → NodeOK 10 C10 281775 17 6) := by
  have h0 : hd 10 281775 532952 17 6 19 109 = true := by decide +kernel
  have c0 : rl 10 C10 [] 281775 532952 6 37 AM 19 = true := by decide +kernel
  have c1 : rl 10 C10 [] 281775 532952 6 55 AM 37 = true := by decide +kernel
  have c2 : rl 10 C10 [] 281775 532952 6 109 AM 55 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 281775 532952 17 6 19 109 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 281775 532952 17 6 19 37 hI c0)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 281775 532952 17 6 37 55 hI c1)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 281775 532952 17 6 55 109 hI c2)))⟩

set_option maxHeartbeats 0 in
def e10n4 : PLift (Inv 18525 34720 19 → NodeOK 10 C10 18525 19 6) := by
  have h0 : hd 10 18525 34720 19 6 23 95 = true := by decide +kernel
  have c0 : rl 10 C10 [] 18525 34720 6 43 AM 23 = true := by decide +kernel
  have c1 : rl 10 C10 [] 18525 34720 6 65 AM 43 = true := by decide +kernel
  have c2 : rl 10 C10 [] 18525 34720 6 95 AM 65 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 18525 34720 19 6 23 95 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 18525 34720 19 6 23 43 hI c0)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 18525 34720 19 6 43 65 hI c1)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 18525 34720 19 6 65 95 hI c2)))⟩

set_option maxHeartbeats 0 in
def e10n5 : PLift (Inv 975 1736 13 → NodeOK 10 C10 975 13 7) := by
  have h0 : hd 10 975 1736 13 7 17 61 = true := by decide +kernel
  have c0 : rl 10 C10 [(281775, 532952, 17, 6), (18525, 34720, 19, 6)] 975 1736 7 37 AM 17 = true := by decide +kernel
  have c1 : rl 10 C10 [] 975 1736 7 61 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 975 1736 13 7 17 61 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [(281775, 532952, 17, 6), (18525, 34720, 19, 6)] (xs_cons e10n3.down (xs_cons e10n4.down (xs_nil 10 C10))) 975 1736 13 7 17 37 hI c0)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 975 1736 13 7 37 61 hI c1))⟩

set_option maxHeartbeats 0 in
def e10n6 : PLift (Inv 75 124 5 → NodeOK 10 C10 75 5 8) := by
  have h0 : hd 10 75 124 5 8 7 43 = true := by decide +kernel
  have c0 : rl 10 C10 [(9075, 16492, 11, 7), (975, 1736, 13, 7)] 75 124 8 17 AM 7 = true := by decide +kernel
  have c1 : rl 10 C10 [] 75 124 8 19 AM 17 = true := by decide +kernel
  have c2 : rl 10 C10 [] 75 124 8 43 AM 19 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 75 124 5 8 7 43 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [(9075, 16492, 11, 7), (975, 1736, 13, 7)] (xs_cons e10n2.down (xs_cons e10n5.down (xs_nil 10 C10))) 75 124 5 8 7 17 hI c0)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 75 124 5 8 17 19 hI c1)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 75 124 5 8 19 43 hI c2)))⟩

set_option maxHeartbeats 0 in
def e10n7 : PLift (Inv 463125 874720 19 → NodeOK 10 C10 463125 19 6) := by
  have h0 : hd 10 463125 874720 19 6 23 107 = true := by decide +kernel
  have c0 : rl 10 C10 [] 463125 874720 6 65 AM 23 = true := by decide +kernel
  have c1 : rl 10 C10 [] 463125 874720 6 107 AM 65 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 463125 874720 19 6 23 107 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 463125 874720 19 6 23 65 hI c0)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 463125 874720 19 6 65 107 hI c1))⟩

set_option maxHeartbeats 0 in
def e10n8 : PLift (Inv 24375 43736 13 → NodeOK 10 C10 24375 13 7) := by
  have h0 : hd 10 24375 43736 13 7 17 65 = true := by decide +kernel
  have c0 : rl 10 C10 [(463125, 874720, 19, 6)] 24375 43736 7 23 AM 17 = true := by decide +kernel
  have c1 : rl 10 C10 [] 24375 43736 7 65 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 24375 43736 13 7 17 65 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [(463125, 874720, 19, 6)] (xs_cons e10n7.down (xs_nil 10 C10)) 24375 43736 13 7 17 23 hI c0)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 24375 43736 13 7 23 65 hI c1))⟩

set_option maxHeartbeats 0 in
def e10n9 : PLift (Inv 1875 3124 5 → NodeOK 10 C10 1875 5 8) := by
  have h0 : hd 10 1875 3124 5 8 7 47 = true := by decide +kernel
  have c0 : rl 10 C10 [(24375, 43736, 13, 7)] 1875 3124 8 23 AM 7 = true := by decide +kernel
  have c1 : rl 10 C10 [] 1875 3124 8 47 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 1875 3124 5 8 7 47 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [(24375, 43736, 13, 7)] (xs_cons e10n8.down (xs_nil 10 C10)) 1875 3124 5 8 7 23 hI c0)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 1875 3124 5 8 23 47 hI c1))⟩

set_option maxHeartbeats 0 in
def e10n10 : PLift (Inv 46875 78124 5 → NodeOK 10 C10 46875 5 8) := by
  have h0 : hd 10 46875 78124 5 8 7 47 = true := by decide +kernel
  have c0 : rl 10 C10 [] 46875 78124 8 13 AM 7 = true := by decide +kernel
  have c1 : rl 10 C10 [] 46875 78124 8 17 AM 13 = true := by decide +kernel
  have c2 : rl 10 C10 [] 46875 78124 8 47 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 46875 78124 5 8 7 47 hI (by norm_num) h0
    (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 46875 78124 5 8 7 13 hI c0)
      (range_join (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 46875 78124 5 8 13 17 hI c1)
      (rlR 10 C10 (by norm_num) [] (xs_nil 10 C10) 46875 78124 5 8 17 47 hI c2)))⟩

set_option maxHeartbeats 0 in
def e10n11 : PLift (Inv 3 4 3 → NodeOK 10 C10 3 3 9) := by
  have h0 : hd 10 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 10 C10 [(75, 124, 5, 8), (1875, 3124, 5, 8), (46875, 78124, 5, 8)] 3 4 9 23 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 10 C10 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (rlR 10 C10 (by norm_num) [(75, 124, 5, 8), (1875, 3124, 5, 8), (46875, 78124, 5, 8)] (xs_cons e10n6.down (xs_cons e10n9.down (xs_cons e10n10.down (xs_nil 10 C10)))) 3 4 3 9 5 23 hI c0)⟩

set_option maxHeartbeats 0 in
def e10r1 : PLift (NodeOK 10 C10 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e10n11.down hI⟩

set_option maxHeartbeats 0 in
def e10r2 : PLift (NodeOK 10 C10 (3 ^ 2) 3 9) := by
  have h : node 10 C10 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r3 : PLift (NodeOK 10 C10 (3 ^ 3) 3 9) := by
  have h : node 10 C10 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r4 : PLift (NodeOK 10 C10 (3 ^ 4) 3 9) := by
  have h : node 10 C10 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r5 : PLift (NodeOK 10 C10 (3 ^ 5) 3 9) := by
  have h : node 10 C10 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r6 : PLift (NodeOK 10 C10 (3 ^ 6) 3 9) := by
  have h : node 10 C10 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r7 : PLift (NodeOK 10 C10 (3 ^ 7) 3 9) := by
  have h : node 10 C10 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r8 : PLift (NodeOK 10 C10 (3 ^ 8) 3 9) := by
  have h : node 10 C10 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r9 : PLift (NodeOK 10 C10 (3 ^ 9) 3 9) := by
  have h : node 10 C10 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r10 : PLift (NodeOK 10 C10 (3 ^ 10) 3 9) := by
  have h : node 10 C10 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r11 : PLift (NodeOK 10 C10 (3 ^ 11) 3 9) := by
  have h : node 10 C10 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r12 : PLift (NodeOK 10 C10 (3 ^ 12) 3 9) := by
  have h : node 10 C10 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r13 : PLift (NodeOK 10 C10 (3 ^ 13) 3 9) := by
  have h : node 10 C10 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r14 : PLift (NodeOK 10 C10 (3 ^ 14) 3 9) := by
  have h : node 10 C10 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r15 : PLift (NodeOK 10 C10 (3 ^ 15) 3 9) := by
  have h : node 10 C10 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r16 : PLift (NodeOK 10 C10 (3 ^ 16) 3 9) := by
  have h : node 10 C10 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r17 : PLift (NodeOK 10 C10 (3 ^ 17) 3 9) := by
  have h : node 10 C10 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r18 : PLift (NodeOK 10 C10 (3 ^ 18) 3 9) := by
  have h : node 10 C10 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r19 : PLift (NodeOK 10 C10 (3 ^ 19) 3 9) := by
  have h : node 10 C10 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r20 : PLift (NodeOK 10 C10 (3 ^ 20) 3 9) := by
  have h : node 10 C10 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e10r21 : PLift (NodeOK 10 C10 (3 ^ 21) 3 9) := by
  have h : node 10 C10 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 10 C10 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok10 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 10 → ∃ b ∈ C10, b ∣ n :=
  fin 10 C10 (fun a h1 h2 => by
    interval_cases a
    exacts [e10r1.down, e10r2.down, e10r3.down, e10r4.down, e10r5.down, e10r6.down, e10r7.down, e10r8.down, e10r9.down, e10r10.down, e10r11.down, e10r12.down, e10r13.down, e10r14.down, e10r15.down, e10r16.down, e10r17.down, e10r18.down, e10r19.down, e10r20.down, e10r21.down])

def C22 : List Nat := [21, 57, 117, 195, 255]

set_option maxHeartbeats 0 in
def e22n0 : PLift (Inv 9075 16492 11 → NodeOK 22 C22 9075 11 7) := by
  have h0 : hd 22 9075 16492 11 7 13 77 = true := by decide +kernel
  have c0 : rl 22 C22 [] 9075 16492 7 29 AM 13 = true := by decide +kernel
  have c1 : rl 22 C22 [] 9075 16492 7 47 AM 29 = true := by decide +kernel
  have c2 : rl 22 C22 [] 9075 16492 7 77 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 9075 16492 11 7 13 77 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 9075 16492 11 7 13 29 hI c0)
      (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 9075 16492 11 7 29 47 hI c1)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 9075 16492 11 7 47 77 hI c2)))⟩

set_option maxHeartbeats 0 in
def e22n1 : PLift (Inv 75 124 5 → NodeOK 22 C22 75 5 8) := by
  have h0 : hd 22 75 124 5 8 7 43 = true := by decide +kernel
  have c0 : rl 22 C22 [(9075, 16492, 11, 7)] 75 124 8 43 AM 7 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 75 124 5 8 7 43 hI (by norm_num) h0
    (rlR 22 C22 (by norm_num) [(9075, 16492, 11, 7)] (xs_cons e22n0.down (xs_nil 22 C22)) 75 124 5 8 7 43 hI c0)⟩

set_option maxHeartbeats 0 in
def e22n2 : PLift (Inv 3 4 3 → NodeOK 22 C22 3 3 9) := by
  have h0 : hd 22 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 22 C22 [(75, 124, 5, 8)] 3 4 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 22 C22 [] 3 4 9 23 AM 7 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [(75, 124, 5, 8)] (xs_cons e22n1.down (xs_nil 22 C22)) 3 4 3 9 5 7 hI c0)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 3 4 3 9 7 23 hI c1))⟩

set_option maxHeartbeats 0 in
def e22n3 : PLift (Inv 119025 222859 23 → NodeOK 22 C22 119025 23 7) := by
  have h0 : hd 22 119025 222859 23 7 25 107 = true := by decide +kernel
  have c0 : rl 22 C22 [] 119025 222859 7 43 AM 25 = true := by decide +kernel
  have c1 : rl 22 C22 [] 119025 222859 7 107 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 119025 222859 23 7 25 107 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 119025 222859 23 7 25 43 hI c0)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 119025 222859 23 7 43 107 hI c1))⟩

set_option maxHeartbeats 0 in
def e22n4 : PLift (Inv 225 403 5 → NodeOK 22 C22 225 5 8) := by
  have h0 : hd 22 225 403 5 8 11 77 = true := by decide +kernel
  have c0 : rl 22 C22 [(119025, 222859, 23, 7)] 225 403 8 37 AM 11 = true := by decide +kernel
  have c1 : rl 22 C22 [] 225 403 8 55 AM 37 = true := by decide +kernel
  have c2 : rl 22 C22 [] 225 403 8 77 AM 55 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 225 403 5 8 11 77 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [(119025, 222859, 23, 7)] (xs_cons e22n3.down (xs_nil 22 C22)) 225 403 5 8 11 37 hI c0)
      (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 225 403 5 8 37 55 hI c1)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 225 403 5 8 55 77 hI c2)))⟩

set_option maxHeartbeats 0 in
def e22n5 : PLift (Inv 5625 10153 5 → NodeOK 22 C22 5625 5 8) := by
  have h0 : hd 22 5625 10153 5 8 11 79 = true := by decide +kernel
  have c0 : rl 22 C22 [] 5625 10153 8 31 AM 11 = true := by decide +kernel
  have c1 : rl 22 C22 [] 5625 10153 8 37 AM 31 = true := by decide +kernel
  have c2 : rl 22 C22 [] 5625 10153 8 79 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 5625 10153 5 8 11 79 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 5625 10153 5 8 11 31 hI c0)
      (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 5625 10153 5 8 31 37 hI c1)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 5625 10153 5 8 37 79 hI c2)))⟩

set_option maxHeartbeats 0 in
def e22n6 : PLift (Inv 9 13 3 → NodeOK 22 C22 9 3 9) := by
  have h0 : hd 22 9 13 3 9 5 29 = true := by decide +kernel
  have c0 : rl 22 C22 [(225, 403, 5, 8), (5625, 10153, 5, 8)] 9 13 9 29 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 9 13 3 9 5 29 hI (by norm_num) h0
    (rlR 22 C22 (by norm_num) [(225, 403, 5, 8), (5625, 10153, 5, 8)] (xs_cons e22n4.down (xs_cons e22n5.down (xs_nil 22 C22))) 9 13 3 9 5 29 hI c0)⟩

set_option maxHeartbeats 0 in
def e22n7 : PLift (Inv 74925 142538 37 → NodeOK 22 C22 74925 37 7) := by
  have h0 : hd 22 74925 142538 37 7 41 143 = true := by decide +kernel
  have c0 : rl 22 C22 [] 74925 142538 7 55 AM 41 = true := by decide +kernel
  have c1 : rl 22 C22 [] 74925 142538 7 67 AM 55 = true := by decide +kernel
  have c2 : rl 22 C22 [] 74925 142538 7 143 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 74925 142538 37 7 41 143 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 74925 142538 37 7 41 55 hI c0)
      (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 74925 142538 37 7 55 67 hI c1)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 74925 142538 37 7 67 143 hI c2)))⟩

set_option maxHeartbeats 0 in
def e22n8 : PLift (Inv 87075 165044 43 → NodeOK 22 C22 87075 43 7) := by
  have h0 : hd 22 87075 165044 43 7 47 131 = true := by decide +kernel
  have c0 : rl 22 C22 [] 87075 165044 7 61 AM 47 = true := by decide +kernel
  have c1 : rl 22 C22 [] 87075 165044 7 131 AM 61 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 87075 165044 43 7 47 131 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 87075 165044 43 7 47 61 hI c0)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 87075 165044 43 7 61 131 hI c1))⟩

set_option maxHeartbeats 0 in
def e22n9 : PLift (Inv 2025 3751 5 → NodeOK 22 C22 2025 5 8) := by
  have h0 : hd 22 2025 3751 5 8 13 107 = true := by decide +kernel
  have c0 : rl 22 C22 [(74925, 142538, 37, 7), (87075, 165044, 43, 7)] 2025 3751 8 55 AM 13 = true := by decide +kernel
  have c1 : rl 22 C22 [] 2025 3751 8 107 AM 55 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 2025 3751 5 8 13 107 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [(74925, 142538, 37, 7), (87075, 165044, 43, 7)] (xs_cons e22n7.down (xs_cons e22n8.down (xs_nil 22 C22))) 2025 3751 5 8 13 55 hI c0)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 2025 3751 5 8 55 107 hI c1))⟩

set_option maxHeartbeats 0 in
def e22n10 : PLift (Inv 81 121 3 → NodeOK 22 C22 81 3 9) := by
  have h0 : hd 22 81 121 3 9 5 35 = true := by decide +kernel
  have c0 : rl 22 C22 [(2025, 3751, 5, 8)] 81 121 9 35 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 81 121 3 9 5 35 hI (by norm_num) h0
    (rlR 22 C22 (by norm_num) [(2025, 3751, 5, 8)] (xs_cons e22n9.down (xs_nil 22 C22)) 81 121 3 9 5 35 hI c0)⟩

set_option maxHeartbeats 0 in
def e22n11 : PLift (Inv 6075 11284 5 → NodeOK 22 C22 6075 5 8) := by
  have h0 : hd 22 6075 11284 5 8 17 109 = true := by decide +kernel
  have c0 : rl 22 C22 [] 6075 11284 8 43 AM 17 = true := by decide +kernel
  have c1 : rl 22 C22 [] 6075 11284 8 109 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 6075 11284 5 8 17 109 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 6075 11284 5 8 17 43 hI c0)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 6075 11284 5 8 43 109 hI c1))⟩

set_option maxHeartbeats 0 in
def e22n12 : PLift (Inv 243 364 3 → NodeOK 22 C22 243 3 9) := by
  have h0 : hd 22 243 364 3 9 5 35 = true := by decide +kernel
  have c0 : rl 22 C22 [(6075, 11284, 5, 8)] 243 364 9 35 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 243 364 3 9 5 35 hI (by norm_num) h0
    (rlR 22 C22 (by norm_num) [(6075, 11284, 5, 8)] (xs_cons e22n11.down (xs_nil 22 C22)) 243 364 3 9 5 35 hI c0)⟩

set_option maxHeartbeats 0 in
def e22n13 : PLift (Inv 18225 33883 5 → NodeOK 22 C22 18225 5 8) := by
  have h0 : hd 22 18225 33883 5 8 17 113 = true := by decide +kernel
  have c0 : rl 22 C22 [] 18225 33883 8 61 AM 17 = true := by decide +kernel
  have c1 : rl 22 C22 [] 18225 33883 8 113 AM 61 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 18225 33883 5 8 17 113 hI (by norm_num) h0
    (range_join (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 18225 33883 5 8 17 61 hI c0)
      (rlR 22 C22 (by norm_num) [] (xs_nil 22 C22) 18225 33883 5 8 61 113 hI c1))⟩

set_option maxHeartbeats 0 in
def e22n14 : PLift (Inv 729 1093 3 → NodeOK 22 C22 729 3 9) := by
  have h0 : hd 22 729 1093 3 9 5 35 = true := by decide +kernel
  have c0 : rl 22 C22 [(18225, 33883, 5, 8)] 729 1093 9 35 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 22 C22 (by norm_num) 729 1093 3 9 5 35 hI (by norm_num) h0
    (rlR 22 C22 (by norm_num) [(18225, 33883, 5, 8)] (xs_cons e22n13.down (xs_nil 22 C22)) 729 1093 3 9 5 35 hI c0)⟩

set_option maxHeartbeats 0 in
def e22r1 : PLift (NodeOK 22 C22 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e22n2.down hI⟩

set_option maxHeartbeats 0 in
def e22r2 : PLift (NodeOK 22 C22 (3 ^ 2) 3 9) := by
  have hI := root_inv 2 13 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hI ⊢
  exact ⟨e22n6.down hI⟩

set_option maxHeartbeats 0 in
def e22r3 : PLift (NodeOK 22 C22 (3 ^ 3) 3 9) := by
  have h : node 22 C22 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r4 : PLift (NodeOK 22 C22 (3 ^ 4) 3 9) := by
  have hI := root_inv 4 121 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 4 = 81 by norm_num] at hI ⊢
  exact ⟨e22n10.down hI⟩

set_option maxHeartbeats 0 in
def e22r5 : PLift (NodeOK 22 C22 (3 ^ 5) 3 9) := by
  have hI := root_inv 5 364 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 5 = 243 by norm_num] at hI ⊢
  exact ⟨e22n12.down hI⟩

set_option maxHeartbeats 0 in
def e22r6 : PLift (NodeOK 22 C22 (3 ^ 6) 3 9) := by
  have hI := root_inv 6 1093 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 6 = 729 by norm_num] at hI ⊢
  exact ⟨e22n14.down hI⟩

set_option maxHeartbeats 0 in
def e22r7 : PLift (NodeOK 22 C22 (3 ^ 7) 3 9) := by
  have h : node 22 C22 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r8 : PLift (NodeOK 22 C22 (3 ^ 8) 3 9) := by
  have h : node 22 C22 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r9 : PLift (NodeOK 22 C22 (3 ^ 9) 3 9) := by
  have h : node 22 C22 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r10 : PLift (NodeOK 22 C22 (3 ^ 10) 3 9) := by
  have h : node 22 C22 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r11 : PLift (NodeOK 22 C22 (3 ^ 11) 3 9) := by
  have h : node 22 C22 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r12 : PLift (NodeOK 22 C22 (3 ^ 12) 3 9) := by
  have h : node 22 C22 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r13 : PLift (NodeOK 22 C22 (3 ^ 13) 3 9) := by
  have h : node 22 C22 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r14 : PLift (NodeOK 22 C22 (3 ^ 14) 3 9) := by
  have h : node 22 C22 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r15 : PLift (NodeOK 22 C22 (3 ^ 15) 3 9) := by
  have h : node 22 C22 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r16 : PLift (NodeOK 22 C22 (3 ^ 16) 3 9) := by
  have h : node 22 C22 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r17 : PLift (NodeOK 22 C22 (3 ^ 17) 3 9) := by
  have h : node 22 C22 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r18 : PLift (NodeOK 22 C22 (3 ^ 18) 3 9) := by
  have h : node 22 C22 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r19 : PLift (NodeOK 22 C22 (3 ^ 19) 3 9) := by
  have h : node 22 C22 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r20 : PLift (NodeOK 22 C22 (3 ^ 20) 3 9) := by
  have h : node 22 C22 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e22r21 : PLift (NodeOK 22 C22 (3 ^ 21) 3 9) := by
  have h : node 22 C22 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 22 C22 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok22 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 22 → ∃ b ∈ C22, b ∣ n :=
  fin 22 C22 (fun a h1 h2 => by
    interval_cases a
    exacts [e22r1.down, e22r2.down, e22r3.down, e22r4.down, e22r5.down, e22r6.down, e22r7.down, e22r8.down, e22r9.down, e22r10.down, e22r11.down, e22r12.down, e22r13.down, e22r14.down, e22r15.down, e22r16.down, e22r17.down, e22r18.down, e22r19.down, e22r20.down, e22r21.down])

def C26 : List Nat := [69, 75, 105, 117, 153, 165, 255, 399]

set_option maxHeartbeats 0 in
def e26r1 : PLift (NodeOK 26 C26 (3 ^ 1) 3 9) := by
  have h : node 26 C26 12 (3 ^ 1) 4 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 1 4 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r2 : PLift (NodeOK 26 C26 (3 ^ 2) 3 9) := by
  have h : node 26 C26 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r3 : PLift (NodeOK 26 C26 (3 ^ 3) 3 9) := by
  have h : node 26 C26 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r4 : PLift (NodeOK 26 C26 (3 ^ 4) 3 9) := by
  have h : node 26 C26 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r5 : PLift (NodeOK 26 C26 (3 ^ 5) 3 9) := by
  have h : node 26 C26 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r6 : PLift (NodeOK 26 C26 (3 ^ 6) 3 9) := by
  have h : node 26 C26 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r7 : PLift (NodeOK 26 C26 (3 ^ 7) 3 9) := by
  have h : node 26 C26 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r8 : PLift (NodeOK 26 C26 (3 ^ 8) 3 9) := by
  have h : node 26 C26 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r9 : PLift (NodeOK 26 C26 (3 ^ 9) 3 9) := by
  have h : node 26 C26 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r10 : PLift (NodeOK 26 C26 (3 ^ 10) 3 9) := by
  have h : node 26 C26 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r11 : PLift (NodeOK 26 C26 (3 ^ 11) 3 9) := by
  have h : node 26 C26 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r12 : PLift (NodeOK 26 C26 (3 ^ 12) 3 9) := by
  have h : node 26 C26 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r13 : PLift (NodeOK 26 C26 (3 ^ 13) 3 9) := by
  have h : node 26 C26 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r14 : PLift (NodeOK 26 C26 (3 ^ 14) 3 9) := by
  have h : node 26 C26 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r15 : PLift (NodeOK 26 C26 (3 ^ 15) 3 9) := by
  have h : node 26 C26 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r16 : PLift (NodeOK 26 C26 (3 ^ 16) 3 9) := by
  have h : node 26 C26 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r17 : PLift (NodeOK 26 C26 (3 ^ 17) 3 9) := by
  have h : node 26 C26 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r18 : PLift (NodeOK 26 C26 (3 ^ 18) 3 9) := by
  have h : node 26 C26 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r19 : PLift (NodeOK 26 C26 (3 ^ 19) 3 9) := by
  have h : node 26 C26 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r20 : PLift (NodeOK 26 C26 (3 ^ 20) 3 9) := by
  have h : node 26 C26 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e26r21 : PLift (NodeOK 26 C26 (3 ^ 21) 3 9) := by
  have h : node 26 C26 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 26 C26 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok26 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 26 → ∃ b ∈ C26, b ∣ n :=
  fin 26 C26 (fun a h1 h2 => by
    interval_cases a
    exacts [e26r1.down, e26r2.down, e26r3.down, e26r4.down, e26r5.down, e26r6.down, e26r7.down, e26r8.down, e26r9.down, e26r10.down, e26r11.down, e26r12.down, e26r13.down, e26r14.down, e26r15.down, e26r16.down, e26r17.down, e26r18.down, e26r19.down, e26r20.down, e26r21.down])

def C66 : List Nat := [45, 63, 105, 165, 171, 195, 231, 255, 285, 351, 429, 477, 561, 627, 645, 705, 777, 783, 861, 897, 915, 957, 1239, 1725, 1911, 1989, 2067, 2277, 2451, 2499, 2679, 2775, 2967, 3075, 3219, 4257, 4641, 4797, 5031, 5187, 5661, 6417, 7917, 8463, 9177, 11739, 12765, 13485, 22971, 23529, 28101]

set_option maxHeartbeats 0 in
def e66n0 : PLift (Inv 3 4 3 → NodeOK 66 C66 3 3 9) := by
  have h0 : hd 66 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 66 C66 [] 3 4 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 66 C66 [] 3 4 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 66 C66 [] 3 4 9 23 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 66 C66 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (range_join (rlR 66 C66 (by norm_num) [] (xs_nil 66 C66) 3 4 3 9 5 7 hI c0)
      (range_join (rlR 66 C66 (by norm_num) [] (xs_nil 66 C66) 3 4 3 9 7 11 hI c1)
      (rlR 66 C66 (by norm_num) [] (xs_nil 66 C66) 3 4 3 9 11 23 hI c2)))⟩

set_option maxHeartbeats 0 in
def e66r1 : PLift (NodeOK 66 C66 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e66n0.down hI⟩

set_option maxHeartbeats 0 in
def e66r2 : PLift (NodeOK 66 C66 (3 ^ 2) 3 9) := by
  have h : node 66 C66 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r3 : PLift (NodeOK 66 C66 (3 ^ 3) 3 9) := by
  have h : node 66 C66 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r4 : PLift (NodeOK 66 C66 (3 ^ 4) 3 9) := by
  have h : node 66 C66 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r5 : PLift (NodeOK 66 C66 (3 ^ 5) 3 9) := by
  have h : node 66 C66 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r6 : PLift (NodeOK 66 C66 (3 ^ 6) 3 9) := by
  have h : node 66 C66 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r7 : PLift (NodeOK 66 C66 (3 ^ 7) 3 9) := by
  have h : node 66 C66 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r8 : PLift (NodeOK 66 C66 (3 ^ 8) 3 9) := by
  have h : node 66 C66 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r9 : PLift (NodeOK 66 C66 (3 ^ 9) 3 9) := by
  have h : node 66 C66 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r10 : PLift (NodeOK 66 C66 (3 ^ 10) 3 9) := by
  have h : node 66 C66 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r11 : PLift (NodeOK 66 C66 (3 ^ 11) 3 9) := by
  have h : node 66 C66 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r12 : PLift (NodeOK 66 C66 (3 ^ 12) 3 9) := by
  have h : node 66 C66 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r13 : PLift (NodeOK 66 C66 (3 ^ 13) 3 9) := by
  have h : node 66 C66 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r14 : PLift (NodeOK 66 C66 (3 ^ 14) 3 9) := by
  have h : node 66 C66 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r15 : PLift (NodeOK 66 C66 (3 ^ 15) 3 9) := by
  have h : node 66 C66 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r16 : PLift (NodeOK 66 C66 (3 ^ 16) 3 9) := by
  have h : node 66 C66 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r17 : PLift (NodeOK 66 C66 (3 ^ 17) 3 9) := by
  have h : node 66 C66 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r18 : PLift (NodeOK 66 C66 (3 ^ 18) 3 9) := by
  have h : node 66 C66 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r19 : PLift (NodeOK 66 C66 (3 ^ 19) 3 9) := by
  have h : node 66 C66 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r20 : PLift (NodeOK 66 C66 (3 ^ 20) 3 9) := by
  have h : node 66 C66 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e66r21 : PLift (NodeOK 66 C66 (3 ^ 21) 3 9) := by
  have h : node 66 C66 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 66 C66 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok66 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 66 → ∃ b ∈ C66, b ∣ n :=
  fin 66 C66 (fun a h1 h2 => by
    interval_cases a
    exacts [e66r1.down, e66r2.down, e66r3.down, e66r4.down, e66r5.down, e66r6.down, e66r7.down, e66r8.down, e66r9.down, e66r10.down, e66r11.down, e66r12.down, e66r13.down, e66r14.down, e66r15.down, e66r16.down, e66r17.down, e66r18.down, e66r19.down, e66r20.down, e66r21.down])

def C62 : List Nat := [45, 105, 117, 165, 177, 183, 195, 231, 273, 285, 357, 441, 477, 561, 615, 621, 645, 651, 705, 741, 777, 795, 837, 861, 897, 957, 1275, 1551, 1827, 1881, 2091, 2175, 2325, 2451, 2709, 2775, 3591, 4059, 5301, 6003, 7395, 9435, 10695, 14007, 15873, 19227, 19437, 20553, 22287, 27531]

set_option maxHeartbeats 0 in
def e62r1 : PLift (NodeOK 62 C62 (3 ^ 1) 3 9) := by
  have h : node 62 C62 12 (3 ^ 1) 4 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 1 4 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r2 : PLift (NodeOK 62 C62 (3 ^ 2) 3 9) := by
  have h : node 62 C62 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r3 : PLift (NodeOK 62 C62 (3 ^ 3) 3 9) := by
  have h : node 62 C62 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r4 : PLift (NodeOK 62 C62 (3 ^ 4) 3 9) := by
  have h : node 62 C62 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r5 : PLift (NodeOK 62 C62 (3 ^ 5) 3 9) := by
  have h : node 62 C62 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r6 : PLift (NodeOK 62 C62 (3 ^ 6) 3 9) := by
  have h : node 62 C62 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r7 : PLift (NodeOK 62 C62 (3 ^ 7) 3 9) := by
  have h : node 62 C62 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r8 : PLift (NodeOK 62 C62 (3 ^ 8) 3 9) := by
  have h : node 62 C62 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r9 : PLift (NodeOK 62 C62 (3 ^ 9) 3 9) := by
  have h : node 62 C62 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r10 : PLift (NodeOK 62 C62 (3 ^ 10) 3 9) := by
  have h : node 62 C62 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r11 : PLift (NodeOK 62 C62 (3 ^ 11) 3 9) := by
  have h : node 62 C62 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r12 : PLift (NodeOK 62 C62 (3 ^ 12) 3 9) := by
  have h : node 62 C62 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r13 : PLift (NodeOK 62 C62 (3 ^ 13) 3 9) := by
  have h : node 62 C62 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r14 : PLift (NodeOK 62 C62 (3 ^ 14) 3 9) := by
  have h : node 62 C62 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r15 : PLift (NodeOK 62 C62 (3 ^ 15) 3 9) := by
  have h : node 62 C62 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r16 : PLift (NodeOK 62 C62 (3 ^ 16) 3 9) := by
  have h : node 62 C62 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r17 : PLift (NodeOK 62 C62 (3 ^ 17) 3 9) := by
  have h : node 62 C62 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r18 : PLift (NodeOK 62 C62 (3 ^ 18) 3 9) := by
  have h : node 62 C62 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r19 : PLift (NodeOK 62 C62 (3 ^ 19) 3 9) := by
  have h : node 62 C62 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r20 : PLift (NodeOK 62 C62 (3 ^ 20) 3 9) := by
  have h : node 62 C62 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e62r21 : PLift (NodeOK 62 C62 (3 ^ 21) 3 9) := by
  have h : node 62 C62 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 62 C62 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok62 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 62 → ∃ b ∈ C62, b ∣ n :=
  fin 62 C62 (fun a h1 h2 => by
    interval_cases a
    exacts [e62r1.down, e62r2.down, e62r3.down, e62r4.down, e62r5.down, e62r6.down, e62r7.down, e62r8.down, e62r9.down, e62r10.down, e62r11.down, e62r12.down, e62r13.down, e62r14.down, e62r15.down, e62r16.down, e62r17.down, e62r18.down, e62r19.down, e62r20.down, e62r21.down])

def C34 : List Nat := [33, 63, 75, 93, 105, 195, 273, 285, 435, 483, 663, 765]

set_option maxHeartbeats 0 in
def e34r1 : PLift (NodeOK 34 C34 (3 ^ 1) 3 9) := by
  have h : node 34 C34 12 (3 ^ 1) 4 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 1 4 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r2 : PLift (NodeOK 34 C34 (3 ^ 2) 3 9) := by
  have h : node 34 C34 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r3 : PLift (NodeOK 34 C34 (3 ^ 3) 3 9) := by
  have h : node 34 C34 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r4 : PLift (NodeOK 34 C34 (3 ^ 4) 3 9) := by
  have h : node 34 C34 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r5 : PLift (NodeOK 34 C34 (3 ^ 5) 3 9) := by
  have h : node 34 C34 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r6 : PLift (NodeOK 34 C34 (3 ^ 6) 3 9) := by
  have h : node 34 C34 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r7 : PLift (NodeOK 34 C34 (3 ^ 7) 3 9) := by
  have h : node 34 C34 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r8 : PLift (NodeOK 34 C34 (3 ^ 8) 3 9) := by
  have h : node 34 C34 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r9 : PLift (NodeOK 34 C34 (3 ^ 9) 3 9) := by
  have h : node 34 C34 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r10 : PLift (NodeOK 34 C34 (3 ^ 10) 3 9) := by
  have h : node 34 C34 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r11 : PLift (NodeOK 34 C34 (3 ^ 11) 3 9) := by
  have h : node 34 C34 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r12 : PLift (NodeOK 34 C34 (3 ^ 12) 3 9) := by
  have h : node 34 C34 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r13 : PLift (NodeOK 34 C34 (3 ^ 13) 3 9) := by
  have h : node 34 C34 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r14 : PLift (NodeOK 34 C34 (3 ^ 14) 3 9) := by
  have h : node 34 C34 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r15 : PLift (NodeOK 34 C34 (3 ^ 15) 3 9) := by
  have h : node 34 C34 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r16 : PLift (NodeOK 34 C34 (3 ^ 16) 3 9) := by
  have h : node 34 C34 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r17 : PLift (NodeOK 34 C34 (3 ^ 17) 3 9) := by
  have h : node 34 C34 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r18 : PLift (NodeOK 34 C34 (3 ^ 18) 3 9) := by
  have h : node 34 C34 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r19 : PLift (NodeOK 34 C34 (3 ^ 19) 3 9) := by
  have h : node 34 C34 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r20 : PLift (NodeOK 34 C34 (3 ^ 20) 3 9) := by
  have h : node 34 C34 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e34r21 : PLift (NodeOK 34 C34 (3 ^ 21) 3 9) := by
  have h : node 34 C34 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 34 C34 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok34 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 34 → ∃ b ∈ C34, b ∣ n :=
  fin 34 C34 (fun a h1 h2 => by
    interval_cases a
    exacts [e34r1.down, e34r2.down, e34r3.down, e34r4.down, e34r5.down, e34r6.down, e34r7.down, e34r8.down, e34r9.down, e34r10.down, e34r11.down, e34r12.down, e34r13.down, e34r14.down, e34r15.down, e34r16.down, e34r17.down, e34r18.down, e34r19.down, e34r20.down, e34r21.down])

end W144

open ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1.H1 := by
  intro n hn ho h3 hc hf p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W144.ok2 n hn ho h3 hc hf
  · exact W144.ok10 n hn ho h3 hc hf
  · exact W144.ok22 n hn ho h3 hc hf
  · exact W144.ok26 n hn ho h3 hc hf
  · exact W144.ok66 n hn ho h3 hc hf
  · exact W144.ok62 n hn ho h3 hc hf
  · exact W144.ok34 n hn ho h3 hc hf
