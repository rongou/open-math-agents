import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1
import Mathlib

/-!
Piece H3 of the split by excess: E = 18, 14, 74, 54, 42.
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


def C18 : List Nat := [15, 51, 231]

set_option maxHeartbeats 0 in
def e18n0 : PLift (Inv 21 32 7 → NodeOK 18 C18 21 7 8) := by
  have h0 : hd 18 21 32 7 8 11 31 = true := by decide +kernel
  have c0 : rl 18 C18 [] 21 32 8 13 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 21 32 8 17 AM 13 = true := by decide +kernel
  have c2 : rl 18 C18 [] 21 32 8 31 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 21 32 7 8 11 31 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 21 32 7 8 11 13 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 21 32 7 8 13 17 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 21 32 7 8 17 31 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n1 : PLift (Inv 3 4 3 → NodeOK 18 C18 3 3 9) := by
  have h0 : hd 18 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 18 C18 [] 3 4 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [(21, 32, 7, 8)] 3 4 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 18 C18 [] 3 4 9 13 AM 11 = true := by decide +kernel
  have c3 : rl 18 C18 [] 3 4 9 23 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3 4 3 9 5 7 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(21, 32, 7, 8)] (xs_cons e18n0.down (xs_nil 18 C18)) 3 4 3 9 7 11 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3 4 3 9 11 13 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3 4 3 9 13 23 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n2 : PLift (Inv 24750369 47923200 31 → NodeOK 18 C18 24750369 31 4) := by
  have h0 : hd 18 24750369 47923200 31 4 35 125 = true := by decide +kernel
  have c0 : rl 18 C18 [] 24750369 47923200 4 53 AM 35 = true := by decide +kernel
  have c1 : rl 18 C18 [] 24750369 47923200 4 67 AM 53 = true := by decide +kernel
  have c2 : rl 18 C18 [] 24750369 47923200 4 125 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 24750369 47923200 31 4 35 125 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 24750369 47923200 31 4 35 53 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 24750369 47923200 31 4 53 67 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 24750369 47923200 31 4 67 125 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n3 : PLift (Inv 798399 1497600 29 → NodeOK 18 C18 798399 29 5) := by
  have h0 : hd 18 798399 1497600 29 5 31 79 = true := by decide +kernel
  have c0 : rl 18 C18 [(24750369, 47923200, 31, 4)] 798399 1497600 5 47 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 798399 1497600 5 79 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 798399 1497600 29 5 31 79 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(24750369, 47923200, 31, 4)] (xs_cons e18n2.down (xs_nil 18 C18)) 798399 1497600 29 5 31 47 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 798399 1497600 29 5 47 79 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n4 : PLift (Inv 27531 49920 23 → NodeOK 18 C18 27531 23 6) := by
  have h0 : hd 18 27531 49920 23 6 25 65 = true := by decide +kernel
  have c0 : rl 18 C18 [(798399, 1497600, 29, 5)] 27531 49920 6 31 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 27531 49920 6 41 AM 31 = true := by decide +kernel
  have c2 : rl 18 C18 [] 27531 49920 6 65 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 27531 49920 23 6 25 65 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(798399, 1497600, 29, 5)] (xs_cons e18n3.down (xs_nil 18 C18)) 27531 49920 23 6 25 31 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 27531 49920 23 6 31 41 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 27531 49920 23 6 41 65 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n5 : PLift (Inv 1197 2080 19 → NodeOK 18 C18 1197 19 7) := by
  have h0 : hd 18 1197 2080 19 7 23 53 = true := by decide +kernel
  have c0 : rl 18 C18 [(27531, 49920, 23, 6)] 1197 2080 7 29 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 1197 2080 7 31 AM 29 = true := by decide +kernel
  have c2 : rl 18 C18 [] 1197 2080 7 53 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 1197 2080 19 7 23 53 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(27531, 49920, 23, 6)] (xs_cons e18n4.down (xs_nil 18 C18)) 1197 2080 19 7 23 29 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1197 2080 19 7 29 31 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1197 2080 19 7 31 53 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n6 : PLift (Inv 15169581 28529280 29 → NodeOK 18 C18 15169581 29 5) := by
  have h0 : hd 18 15169581 28529280 29 5 31 83 = true := by decide +kernel
  have c0 : rl 18 C18 [] 15169581 28529280 5 71 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 15169581 28529280 5 83 AM 71 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 15169581 28529280 29 5 31 83 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 15169581 28529280 29 5 31 71 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 15169581 28529280 29 5 71 83 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n7 : PLift (Inv 523089 950976 23 → NodeOK 18 C18 523089 23 6) := by
  have h0 : hd 18 523089 950976 23 6 25 65 = true := by decide +kernel
  have c0 : rl 18 C18 [(15169581, 28529280, 29, 5)] 523089 950976 6 65 AM 25 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 523089 950976 23 6 25 65 hI (by norm_num) h0
    (rlR 18 C18 (by norm_num) [(15169581, 28529280, 29, 5)] (xs_cons e18n6.down (xs_nil 18 C18)) 523089 950976 23 6 25 65 hI c0)⟩

set_option maxHeartbeats 0 in
def e18n8 : PLift (Inv 22743 39624 19 → NodeOK 18 C18 22743 19 7) := by
  have h0 : hd 18 22743 39624 19 7 23 53 = true := by decide +kernel
  have c0 : rl 18 C18 [(523089, 950976, 23, 6)] 22743 39624 7 53 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 22743 39624 19 7 23 53 hI (by norm_num) h0
    (rlR 18 C18 (by norm_num) [(523089, 950976, 23, 6)] (xs_cons e18n7.down (xs_nil 18 C18)) 22743 39624 19 7 23 53 hI c0)⟩

set_option maxHeartbeats 0 in
def e18n9 : PLift (Inv 1449 2496 23 → NodeOK 18 C18 1449 23 7) := by
  have h0 : hd 18 1449 2496 23 7 25 49 = true := by decide +kernel
  have c0 : rl 18 C18 [] 1449 2496 7 41 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 1449 2496 7 49 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 1449 2496 23 7 25 49 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1449 2496 23 7 25 41 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1449 2496 23 7 41 49 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n10 : PLift (Inv 63 104 7 → NodeOK 18 C18 63 7 8) := by
  have h0 : hd 18 63 104 7 8 11 43 = true := by decide +kernel
  have c0 : rl 18 C18 [(1197, 2080, 19, 7), (22743, 39624, 19, 7), (1449, 2496, 23, 7)] 63 104 8 29 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 63 104 8 43 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 63 104 7 8 11 43 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(1197, 2080, 19, 7), (22743, 39624, 19, 7), (1449, 2496, 23, 7)] (xs_cons e18n5.down (xs_cons e18n8.down (xs_cons e18n9.down (xs_nil 18 C18)))) 63 104 7 8 11 29 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 63 104 7 8 29 43 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n11 : PLift (Inv 294147 533520 29 → NodeOK 18 C18 294147 29 6) := by
  have h0 : hd 18 294147 533520 29 6 31 65 = true := by decide +kernel
  have c0 : rl 18 C18 [] 294147 533520 6 43 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 294147 533520 6 65 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 294147 533520 29 6 31 65 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 294147 533520 29 6 31 43 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 294147 533520 29 6 43 65 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n12 : PLift (Inv 10143 17784 23 → NodeOK 18 C18 10143 23 7) := by
  have h0 : hd 18 10143 17784 23 7 25 55 = true := by decide +kernel
  have c0 : rl 18 C18 [(294147, 533520, 29, 6)] 10143 17784 7 55 AM 25 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 10143 17784 23 7 25 55 hI (by norm_num) h0
    (rlR 18 C18 (by norm_num) [(294147, 533520, 29, 6)] (xs_cons e18n11.down (xs_nil 18 C18)) 10143 17784 23 7 25 55 hI c0)⟩

set_option maxHeartbeats 0 in
def e18n13 : PLift (Inv 441 741 7 → NodeOK 18 C18 441 7 8) := by
  have h0 : hd 18 441 741 7 8 11 47 = true := by decide +kernel
  have c0 : rl 18 C18 [(10143, 17784, 23, 7)] 441 741 8 47 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 441 741 7 8 11 47 hI (by norm_num) h0
    (rlR 18 C18 (by norm_num) [(10143, 17784, 23, 7)] (xs_cons e18n12.down (xs_nil 18 C18)) 441 741 7 8 11 47 hI c0)⟩

set_option maxHeartbeats 0 in
def e18n14 : PLift (Inv 1349019 2496000 23 → NodeOK 18 C18 1349019 23 6) := by
  have h0 : hd 18 1349019 2496000 23 6 25 79 = true := by decide +kernel
  have c0 : rl 18 C18 [] 1349019 2496000 6 31 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 1349019 2496000 6 79 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 1349019 2496000 23 6 25 79 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1349019 2496000 23 6 25 31 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1349019 2496000 23 6 31 79 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n15 : PLift (Inv 58653 104000 19 → NodeOK 18 C18 58653 19 7) := by
  have h0 : hd 18 58653 104000 19 7 23 59 = true := by decide +kernel
  have c0 : rl 18 C18 [(1349019, 2496000, 23, 6)] 58653 104000 7 59 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 58653 104000 19 7 23 59 hI (by norm_num) h0
    (rlR 18 C18 (by norm_num) [(1349019, 2496000, 23, 6)] (xs_cons e18n14.down (xs_nil 18 C18)) 58653 104000 19 7 23 59 hI c0)⟩

set_option maxHeartbeats 0 in
def e18n16 : PLift (Inv 1114407 1981200 19 → NodeOK 18 C18 1114407 19 7) := by
  have h0 : hd 18 1114407 1981200 19 7 23 61 = true := by decide +kernel
  have c0 : rl 18 C18 [] 1114407 1981200 7 29 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 1114407 1981200 7 61 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 1114407 1981200 19 7 23 61 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1114407 1981200 19 7 23 29 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1114407 1981200 19 7 29 61 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n17 : PLift (Inv 3087 5200 7 → NodeOK 18 C18 3087 7 8) := by
  have h0 : hd 18 3087 5200 7 8 11 49 = true := by decide +kernel
  have c0 : rl 18 C18 [(58653, 104000, 19, 7), (1114407, 1981200, 19, 7)] 3087 5200 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 3087 5200 8 29 AM 23 = true := by decide +kernel
  have c2 : rl 18 C18 [] 3087 5200 8 49 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 3087 5200 7 8 11 49 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(58653, 104000, 19, 7), (1114407, 1981200, 19, 7)] (xs_cons e18n15.down (xs_cons e18n16.down (xs_nil 18 C18))) 3087 5200 7 8 11 23 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3087 5200 7 8 23 29 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3087 5200 7 8 29 49 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n18 : PLift (Inv 410571 728260 19 → NodeOK 18 C18 410571 19 7) := by
  have h0 : hd 18 410571 728260 19 7 23 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 410571 728260 7 29 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 410571 728260 7 59 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 410571 728260 19 7 23 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 410571 728260 19 7 23 29 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 410571 728260 19 7 29 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n19 : PLift (Inv 21609 36413 7 → NodeOK 18 C18 21609 7 8) := by
  have h0 : hd 18 21609 36413 7 8 11 49 = true := by decide +kernel
  have c0 : rl 18 C18 [(410571, 728260, 19, 7)] 21609 36413 8 29 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 21609 36413 8 49 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 21609 36413 7 8 11 49 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(410571, 728260, 19, 7)] (xs_cons e18n18.down (xs_nil 18 C18)) 21609 36413 7 8 11 29 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 21609 36413 7 8 29 49 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n20 : PLift (Inv 99 156 11 → NodeOK 18 C18 99 11 8) := by
  have h0 : hd 18 99 156 11 8 13 35 = true := by decide +kernel
  have c0 : rl 18 C18 [] 99 156 8 23 AM 13 = true := by decide +kernel
  have c1 : rl 18 C18 [] 99 156 8 35 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 99 156 11 8 13 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 99 156 11 8 13 23 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 99 156 11 8 23 35 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n21 : PLift (Inv 9 13 3 → NodeOK 18 C18 9 3 9) := by
  have h0 : hd 18 9 13 3 9 5 29 = true := by decide +kernel
  have c0 : rl 18 C18 [(63, 104, 7, 8), (441, 741, 7, 8), (3087, 5200, 7, 8), (21609, 36413, 7, 8)] 9 13 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [(99, 156, 11, 8)] 9 13 9 19 AM 11 = true := by decide +kernel
  have c2 : rl 18 C18 [] 9 13 9 29 AM 19 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 9 13 3 9 5 29 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(63, 104, 7, 8), (441, 741, 7, 8), (3087, 5200, 7, 8), (21609, 36413, 7, 8)] (xs_cons e18n10.down (xs_cons e18n13.down (xs_cons e18n17.down (xs_cons e18n19.down (xs_nil 18 C18))))) 9 13 3 9 5 11 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(99, 156, 11, 8)] (xs_cons e18n20.down (xs_nil 18 C18)) 9 13 3 9 11 19 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 9 13 3 9 19 29 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n22 : PLift (Inv 606879 1171200 19 → NodeOK 18 C18 606879 19 6) := by
  have h0 : hd 18 606879 1171200 19 6 29 169 = true := by decide +kernel
  have c0 : rl 18 C18 [] 606879 1171200 6 43 AM 29 = true := by decide +kernel
  have c1 : rl 18 C18 [] 606879 1171200 6 47 AM 43 = true := by decide +kernel
  have c2 : rl 18 C18 [] 606879 1171200 6 67 AM 47 = true := by decide +kernel
  have c3 : rl 18 C18 [] 606879 1171200 6 91 AM 67 = true := by decide +kernel
  have c4 : rl 18 C18 [] 606879 1171200 6 169 AM 91 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 606879 1171200 19 6 29 169 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 606879 1171200 19 6 29 43 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 606879 1171200 19 6 43 47 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 606879 1171200 19 6 47 67 hI c2)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 606879 1171200 19 6 67 91 hI c3)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 606879 1171200 19 6 91 169 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e18n23 : PLift (Inv 734643 1405440 23 → NodeOK 18 C18 734643 23 6) := by
  have h0 : hd 18 734643 1405440 23 6 25 137 = true := by decide +kernel
  have c0 : rl 18 C18 [] 734643 1405440 6 43 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 734643 1405440 6 137 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 734643 1405440 23 6 25 137 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 734643 1405440 23 6 25 43 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 734643 1405440 23 6 43 137 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n24 : PLift (Inv 926289 1756800 29 → NodeOK 18 C18 926289 29 6) := by
  have h0 : hd 18 926289 1756800 29 6 31 115 = true := by decide +kernel
  have c0 : rl 18 C18 [] 926289 1756800 6 71 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 926289 1756800 6 115 AM 71 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 926289 1756800 29 6 31 115 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 926289 1756800 29 6 31 71 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 926289 1756800 29 6 71 115 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n25 : PLift (Inv 990171 1873920 31 → NodeOK 18 C18 990171 31 6) := by
  have h0 : hd 18 990171 1873920 31 6 35 113 = true := by decide +kernel
  have c0 : rl 18 C18 [] 990171 1873920 6 67 AM 35 = true := by decide +kernel
  have c1 : rl 18 C18 [] 990171 1873920 6 113 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 990171 1873920 31 6 35 113 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 990171 1873920 31 6 35 67 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 990171 1873920 31 6 67 113 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n26 : PLift (Inv 31941 58560 13 → NodeOK 18 C18 31941 13 7) := by
  have h0 : hd 18 31941 58560 13 7 17 83 = true := by decide +kernel
  have c0 : rl 18 C18 [(606879, 1171200, 19, 6), (734643, 1405440, 23, 6), (926289, 1756800, 29, 6), (990171, 1873920, 31, 6)] 31941 58560 7 37 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 31941 58560 7 83 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 31941 58560 13 7 17 83 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(606879, 1171200, 19, 6), (734643, 1405440, 23, 6), (926289, 1756800, 29, 6), (990171, 1873920, 31, 6)] (xs_cons e18n22.down (xs_cons e18n23.down (xs_cons e18n24.down (xs_cons e18n25.down (xs_nil 18 C18))))) 31941 58560 13 7 17 37 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 31941 58560 13 7 37 83 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n27 : PLift (Inv 74251107 147456000 31 → NodeOK 18 C18 74251107 31 4) := by
  have h0 : hd 18 74251107 147456000 31 4 143 569 = true := by decide +kernel
  have c0 : rl 18 C18 [] 74251107 147456000 4 283 AM 143 = true := by decide +kernel
  have c1 : rl 18 C18 [] 74251107 147456000 4 569 AM 283 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 74251107 147456000 31 4 143 569 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 74251107 147456000 31 4 143 283 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 74251107 147456000 31 4 283 569 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n28 : PLift (Inv 2395197 4608000 29 → NodeOK 18 C18 2395197 29 5) := by
  have h0 : hd 18 2395197 4608000 29 5 31 131 = true := by decide +kernel
  have c0 : rl 18 C18 [(74251107, 147456000, 31, 4)] 2395197 4608000 5 67 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 2395197 4608000 5 131 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 2395197 4608000 29 5 31 131 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(74251107, 147456000, 31, 4)] (xs_cons e18n27.down (xs_nil 18 C18)) 2395197 4608000 29 5 31 67 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2395197 4608000 29 5 67 131 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n29 : PLift (Inv 2560383 4915200 31 → NodeOK 18 C18 2560383 31 5) := by
  have h0 : hd 18 2560383 4915200 31 5 35 125 = true := by decide +kernel
  have c0 : rl 18 C18 [] 2560383 4915200 5 47 AM 35 = true := by decide +kernel
  have c1 : rl 18 C18 [] 2560383 4915200 5 125 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 2560383 4915200 31 5 35 125 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2560383 4915200 31 5 35 47 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2560383 4915200 31 5 47 125 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n30 : PLift (Inv 82593 153600 23 → NodeOK 18 C18 82593 23 6) := by
  have h0 : hd 18 82593 153600 23 6 25 85 = true := by decide +kernel
  have c0 : rl 18 C18 [(2395197, 4608000, 29, 5), (2560383, 4915200, 31, 5)] 82593 153600 6 43 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 82593 153600 6 61 AM 43 = true := by decide +kernel
  have c2 : rl 18 C18 [] 82593 153600 6 85 AM 61 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 82593 153600 23 6 25 85 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(2395197, 4608000, 29, 5), (2560383, 4915200, 31, 5)] (xs_cons e18n28.down (xs_cons e18n29.down (xs_nil 18 C18))) 82593 153600 23 6 25 43 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 82593 153600 23 6 43 61 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 82593 153600 23 6 61 85 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n31 : PLift (Inv 104139 192000 29 → NodeOK 18 C18 104139 29 6) := by
  have h0 : hd 18 104139 192000 29 6 31 77 = true := by decide +kernel
  have c0 : rl 18 C18 [] 104139 192000 6 41 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 104139 192000 6 77 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 104139 192000 29 6 31 77 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 104139 192000 29 6 31 41 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 104139 192000 29 6 41 77 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n32 : PLift (Inv 3591 6400 19 → NodeOK 18 C18 3591 19 7) := by
  have h0 : hd 18 3591 6400 19 7 23 65 = true := by decide +kernel
  have c0 : rl 18 C18 [(82593, 153600, 23, 6), (104139, 192000, 29, 6)] 3591 6400 7 31 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 3591 6400 7 65 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 3591 6400 19 7 23 65 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(82593, 153600, 23, 6), (104139, 192000, 29, 6)] (xs_cons e18n30.down (xs_cons e18n31.down (xs_nil 18 C18))) 3591 6400 19 7 23 31 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3591 6400 19 7 31 65 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n33 : PLift (Inv 68229 121920 19 → NodeOK 18 C18 68229 19 7) := by
  have h0 : hd 18 68229 121920 19 7 23 65 = true := by decide +kernel
  have c0 : rl 18 C18 [] 68229 121920 7 47 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 68229 121920 7 65 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 68229 121920 19 7 23 65 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 68229 121920 19 7 23 47 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 68229 121920 19 7 47 65 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n34 : PLift (Inv 4347 7680 23 → NodeOK 18 C18 4347 23 7) := by
  have h0 : hd 18 4347 7680 23 7 25 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 4347 7680 7 31 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 4347 7680 7 59 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 4347 7680 23 7 25 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 4347 7680 23 7 25 31 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 4347 7680 23 7 31 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n35 : PLift (Inv 189 320 7 → NodeOK 18 C18 189 7 8) := by
  have h0 : hd 18 189 320 7 8 11 49 = true := by decide +kernel
  have c0 : rl 18 C18 [(31941, 58560, 13, 7)] 189 320 8 19 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [(3591, 6400, 19, 7), (68229, 121920, 19, 7)] 189 320 8 23 AM 19 = true := by decide +kernel
  have c2 : rl 18 C18 [(4347, 7680, 23, 7)] 189 320 8 31 AM 23 = true := by decide +kernel
  have c3 : rl 18 C18 [] 189 320 8 49 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 189 320 7 8 11 49 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(31941, 58560, 13, 7)] (xs_cons e18n26.down (xs_nil 18 C18)) 189 320 7 8 11 19 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(3591, 6400, 19, 7), (68229, 121920, 19, 7)] (xs_cons e18n32.down (xs_cons e18n33.down (xs_nil 18 C18))) 189 320 7 8 19 23 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [(4347, 7680, 23, 7)] (xs_cons e18n34.down (xs_nil 18 C18)) 189 320 7 8 23 31 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 189 320 7 8 31 49 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n36 : PLift (Inv 223587 417240 13 → NodeOK 18 C18 223587 13 7) := by
  have h0 : hd 18 223587 417240 13 7 17 103 = true := by decide +kernel
  have c0 : rl 18 C18 [] 223587 417240 7 37 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 223587 417240 7 103 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 223587 417240 13 7 17 103 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 223587 417240 13 7 17 37 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 223587 417240 13 7 37 103 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n37 : PLift (Inv 1323 2280 7 → NodeOK 18 C18 1323 7 8) := by
  have h0 : hd 18 1323 2280 7 8 11 55 = true := by decide +kernel
  have c0 : rl 18 C18 [(223587, 417240, 13, 7)] 1323 2280 8 29 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 1323 2280 8 55 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 1323 2280 7 8 11 55 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(223587, 417240, 13, 7)] (xs_cons e18n36.down (xs_nil 18 C18)) 1323 2280 7 8 11 29 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1323 2280 7 8 29 55 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n38 : PLift (Inv 4047057 7680000 23 → NodeOK 18 C18 4047057 23 6) := by
  have h0 : hd 18 4047057 7680000 23 6 25 115 = true := by decide +kernel
  have c0 : rl 18 C18 [] 4047057 7680000 6 43 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 4047057 7680000 6 115 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 4047057 7680000 23 6 25 115 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 4047057 7680000 23 6 25 43 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 4047057 7680000 23 6 43 115 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n39 : PLift (Inv 175959 320000 19 → NodeOK 18 C18 175959 19 7) := by
  have h0 : hd 18 175959 320000 19 7 23 77 = true := by decide +kernel
  have c0 : rl 18 C18 [(4047057, 7680000, 23, 6)] 175959 320000 7 29 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 175959 320000 7 31 AM 29 = true := by decide +kernel
  have c2 : rl 18 C18 [] 175959 320000 7 77 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 175959 320000 19 7 23 77 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(4047057, 7680000, 23, 6)] (xs_cons e18n38.down (xs_nil 18 C18)) 175959 320000 19 7 23 29 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 175959 320000 19 7 29 31 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 175959 320000 19 7 31 77 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n40 : PLift (Inv 213003 384000 23 → NodeOK 18 C18 213003 23 7) := by
  have h0 : hd 18 213003 384000 23 7 25 71 = true := by decide +kernel
  have c0 : rl 18 C18 [] 213003 384000 7 41 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 213003 384000 7 71 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 213003 384000 23 7 25 71 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 213003 384000 23 7 25 41 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 213003 384000 23 7 41 71 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n41 : PLift (Inv 9261 16000 7 → NodeOK 18 C18 9261 7 8) := by
  have h0 : hd 18 9261 16000 7 8 11 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 9261 16000 8 13 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 9261 16000 8 17 AM 13 = true := by decide +kernel
  have c2 : rl 18 C18 [(175959, 320000, 19, 7), (213003, 384000, 23, 7)] 9261 16000 8 29 AM 17 = true := by decide +kernel
  have c3 : rl 18 C18 [] 9261 16000 8 59 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 9261 16000 7 8 11 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 9261 16000 7 8 11 13 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 9261 16000 7 8 13 17 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [(175959, 320000, 19, 7), (213003, 384000, 23, 7)] (xs_cons e18n39.down (xs_cons e18n40.down (xs_nil 18 C18))) 9261 16000 7 8 17 29 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 9261 16000 7 8 29 59 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n42 : PLift (Inv 1231713 2240800 19 → NodeOK 18 C18 1231713 19 7) := by
  have h0 : hd 18 1231713 2240800 19 7 23 77 = true := by decide +kernel
  have c0 : rl 18 C18 [] 1231713 2240800 7 47 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 1231713 2240800 7 77 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 1231713 2240800 19 7 23 77 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1231713 2240800 19 7 23 47 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1231713 2240800 19 7 47 77 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n43 : PLift (Inv 64827 112040 7 → NodeOK 18 C18 64827 7 8) := by
  have h0 : hd 18 64827 112040 7 8 11 59 = true := by decide +kernel
  have c0 : rl 18 C18 [(1231713, 2240800, 19, 7)] 64827 112040 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 64827 112040 8 59 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 64827 112040 7 8 11 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(1231713, 2240800, 19, 7)] (xs_cons e18n42.down (xs_nil 18 C18)) 64827 112040 7 8 11 23 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 64827 112040 7 8 23 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n44 : PLift (Inv 73359 134400 19 → NodeOK 18 C18 73359 19 6) := by
  have h0 : hd 18 73359 134400 19 6 23 71 = true := by decide +kernel
  have c0 : rl 18 C18 [] 73359 134400 6 25 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 73359 134400 6 41 AM 25 = true := by decide +kernel
  have c2 : rl 18 C18 [] 73359 134400 6 71 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 73359 134400 19 6 23 71 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 73359 134400 19 6 23 25 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 73359 134400 19 6 25 41 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 73359 134400 19 6 41 71 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n45 : PLift (Inv 3861 6720 13 → NodeOK 18 C18 3861 13 7) := by
  have h0 : hd 18 3861 6720 13 7 17 53 = true := by decide +kernel
  have c0 : rl 18 C18 [(73359, 134400, 19, 6)] 3861 6720 7 23 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 3861 6720 7 31 AM 23 = true := by decide +kernel
  have c2 : rl 18 C18 [] 3861 6720 7 53 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 3861 6720 13 7 17 53 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(73359, 134400, 19, 6)] (xs_cons e18n44.down (xs_nil 18 C18)) 3861 6720 13 7 17 23 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3861 6720 13 7 23 31 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3861 6720 13 7 31 53 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n46 : PLift (Inv 297 480 11 → NodeOK 18 C18 297 11 8) := by
  have h0 : hd 18 297 480 11 8 13 41 = true := by decide +kernel
  have c0 : rl 18 C18 [(3861, 6720, 13, 7)] 297 480 8 17 AM 13 = true := by decide +kernel
  have c1 : rl 18 C18 [] 297 480 8 41 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 297 480 11 8 13 41 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(3861, 6720, 13, 7)] (xs_cons e18n45.down (xs_nil 18 C18)) 297 480 11 8 13 17 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 297 480 11 8 17 41 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n47 : PLift (Inv 42471 74480 13 → NodeOK 18 C18 42471 13 7) := by
  have h0 : hd 18 42471 74480 13 7 17 55 = true := by decide +kernel
  have c0 : rl 18 C18 [] 42471 74480 7 23 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 42471 74480 7 25 AM 23 = true := by decide +kernel
  have c2 : rl 18 C18 [] 42471 74480 7 55 AM 25 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 42471 74480 13 7 17 55 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 42471 74480 13 7 17 23 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 42471 74480 13 7 23 25 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 42471 74480 13 7 25 55 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n48 : PLift (Inv 3267 5320 11 → NodeOK 18 C18 3267 11 8) := by
  have h0 : hd 18 3267 5320 11 8 13 41 = true := by decide +kernel
  have c0 : rl 18 C18 [(42471, 74480, 13, 7)] 3267 5320 8 23 AM 13 = true := by decide +kernel
  have c1 : rl 18 C18 [] 3267 5320 8 41 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 3267 5320 11 8 13 41 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(42471, 74480, 13, 7)] (xs_cons e18n47.down (xs_nil 18 C18)) 3267 5320 11 8 13 23 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3267 5320 11 8 23 41 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n49 : PLift (Inv 35937 58560 11 → NodeOK 18 C18 35937 11 8) := by
  have h0 : hd 18 35937 58560 11 8 13 41 = true := by decide +kernel
  have c0 : rl 18 C18 [] 35937 58560 8 17 AM 13 = true := by decide +kernel
  have c1 : rl 18 C18 [] 35937 58560 8 41 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 35937 58560 11 8 13 41 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 35937 58560 11 8 13 17 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 35937 58560 11 8 17 41 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n50 : PLift (Inv 27 40 3 → NodeOK 18 C18 27 3 9) := by
  have h0 : hd 18 27 40 3 9 5 31 = true := by decide +kernel
  have c0 : rl 18 C18 [(189, 320, 7, 8), (1323, 2280, 7, 8), (9261, 16000, 7, 8), (64827, 112040, 7, 8)] 27 40 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [(297, 480, 11, 8), (3267, 5320, 11, 8), (35937, 58560, 11, 8)] 27 40 9 13 AM 11 = true := by decide +kernel
  have c2 : rl 18 C18 [] 27 40 9 17 AM 13 = true := by decide +kernel
  have c3 : rl 18 C18 [] 27 40 9 31 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 27 40 3 9 5 31 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(189, 320, 7, 8), (1323, 2280, 7, 8), (9261, 16000, 7, 8), (64827, 112040, 7, 8)] (xs_cons e18n35.down (xs_cons e18n37.down (xs_cons e18n41.down (xs_cons e18n43.down (xs_nil 18 C18))))) 27 40 3 9 5 11 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(297, 480, 11, 8), (3267, 5320, 11, 8), (35937, 58560, 11, 8)] (xs_cons e18n46.down (xs_cons e18n48.down (xs_cons e18n49.down (xs_nil 18 C18)))) 27 40 3 9 11 13 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 27 40 3 9 13 17 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 27 40 3 9 17 31 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n51 : PLift (Inv 1820637 3542880 19 → NodeOK 18 C18 1820637 19 6) := by
  have h0 : hd 18 1820637 3542880 19 6 37 221 = true := by decide +kernel
  have c0 : rl 18 C18 [] 1820637 3542880 6 67 AM 37 = true := by decide +kernel
  have c1 : rl 18 C18 [] 1820637 3542880 6 73 AM 67 = true := by decide +kernel
  have c2 : rl 18 C18 [] 1820637 3542880 6 79 AM 73 = true := by decide +kernel
  have c3 : rl 18 C18 [] 1820637 3542880 6 91 AM 79 = true := by decide +kernel
  have c4 : rl 18 C18 [] 1820637 3542880 6 127 AM 91 = true := by decide +kernel
  have c5 : rl 18 C18 [] 1820637 3542880 6 221 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 1820637 3542880 19 6 37 221 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1820637 3542880 19 6 37 67 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1820637 3542880 19 6 67 73 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1820637 3542880 19 6 73 79 hI c2)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1820637 3542880 19 6 79 91 hI c3)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1820637 3542880 19 6 91 127 hI c4)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 1820637 3542880 19 6 127 221 hI c5))))))⟩

set_option maxHeartbeats 0 in
def e18n52 : PLift (Inv 2203929 4251456 23 → NodeOK 18 C18 2203929 23 6) := by
  have h0 : hd 18 2203929 4251456 23 6 29 167 = true := by decide +kernel
  have c0 : rl 18 C18 [] 2203929 4251456 6 73 AM 29 = true := by decide +kernel
  have c1 : rl 18 C18 [] 2203929 4251456 6 167 AM 73 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 2203929 4251456 23 6 29 167 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2203929 4251456 23 6 29 73 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2203929 4251456 23 6 73 167 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n53 : PLift (Inv 2778867 5314320 29 → NodeOK 18 C18 2778867 29 6) := by
  have h0 : hd 18 2778867 5314320 29 6 31 137 = true := by decide +kernel
  have c0 : rl 18 C18 [] 2778867 5314320 6 43 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 2778867 5314320 6 137 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 2778867 5314320 29 6 31 137 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2778867 5314320 29 6 31 43 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2778867 5314320 29 6 43 137 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n54 : PLift (Inv 2970513 5668608 31 → NodeOK 18 C18 2970513 31 6) := by
  have h0 : hd 18 2970513 5668608 31 6 35 131 = true := by decide +kernel
  have c0 : rl 18 C18 [] 2970513 5668608 6 47 AM 35 = true := by decide +kernel
  have c1 : rl 18 C18 [] 2970513 5668608 6 131 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 2970513 5668608 31 6 35 131 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2970513 5668608 31 6 35 47 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2970513 5668608 31 6 47 131 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n55 : PLift (Inv 95823 177144 13 → NodeOK 18 C18 95823 13 7) := by
  have h0 : hd 18 95823 177144 13 7 17 91 = true := by decide +kernel
  have c0 : rl 18 C18 [(1820637, 3542880, 19, 6), (2203929, 4251456, 23, 6), (2778867, 5314320, 29, 6), (2970513, 5668608, 31, 6)] 95823 177144 7 43 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 95823 177144 7 91 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 95823 177144 13 7 17 91 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(1820637, 3542880, 19, 6), (2203929, 4251456, 23, 6), (2778867, 5314320, 29, 6), (2970513, 5668608, 31, 6)] (xs_cons e18n51.down (xs_cons e18n52.down (xs_cons e18n53.down (xs_cons e18n54.down (xs_nil 18 C18))))) 95823 177144 13 7 17 43 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 95823 177144 13 7 43 91 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n56 : PLift (Inv 7185591 13939200 29 → NodeOK 18 C18 7185591 29 5) := by
  have h0 : hd 18 7185591 13939200 29 5 35 167 = true := by decide +kernel
  have c0 : rl 18 C18 [] 7185591 13939200 5 61 AM 35 = true := by decide +kernel
  have c1 : rl 18 C18 [] 7185591 13939200 5 73 AM 61 = true := by decide +kernel
  have c2 : rl 18 C18 [] 7185591 13939200 5 167 AM 73 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 7185591 13939200 29 5 35 167 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 7185591 13939200 29 5 35 61 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 7185591 13939200 29 5 61 73 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 7185591 13939200 29 5 73 167 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n57 : PLift (Inv 7681149 14868480 31 → NodeOK 18 C18 7681149 31 5) := by
  have h0 : hd 18 7681149 14868480 31 5 35 155 = true := by decide +kernel
  have c0 : rl 18 C18 [] 7681149 14868480 5 47 AM 35 = true := by decide +kernel
  have c1 : rl 18 C18 [] 7681149 14868480 5 59 AM 47 = true := by decide +kernel
  have c2 : rl 18 C18 [] 7681149 14868480 5 79 AM 59 = true := by decide +kernel
  have c3 : rl 18 C18 [] 7681149 14868480 5 155 AM 79 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 7681149 14868480 31 5 35 155 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 7681149 14868480 31 5 35 47 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 7681149 14868480 31 5 47 59 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 7681149 14868480 31 5 59 79 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 7681149 14868480 31 5 79 155 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n58 : PLift (Inv 247779 464640 23 → NodeOK 18 C18 247779 23 6) := by
  have h0 : hd 18 247779 464640 23 6 25 95 = true := by decide +kernel
  have c0 : rl 18 C18 [(7185591, 13939200, 29, 5), (7681149, 14868480, 31, 5)] 247779 464640 6 43 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 247779 464640 6 47 AM 43 = true := by decide +kernel
  have c2 : rl 18 C18 [] 247779 464640 6 95 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 247779 464640 23 6 25 95 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(7185591, 13939200, 29, 5), (7681149, 14868480, 31, 5)] (xs_cons e18n56.down (xs_cons e18n57.down (xs_nil 18 C18))) 247779 464640 23 6 25 43 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 247779 464640 23 6 43 47 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 247779 464640 23 6 47 95 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n59 : PLift (Inv 9684927 18585600 31 → NodeOK 18 C18 9684927 31 5) := by
  have h0 : hd 18 9684927 18585600 31 5 35 125 = true := by decide +kernel
  have c0 : rl 18 C18 [] 9684927 18585600 5 59 AM 35 = true := by decide +kernel
  have c1 : rl 18 C18 [] 9684927 18585600 5 125 AM 59 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 9684927 18585600 31 5 35 125 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 9684927 18585600 31 5 35 59 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 9684927 18585600 31 5 59 125 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n60 : PLift (Inv 312417 580800 29 → NodeOK 18 C18 312417 29 6) := by
  have h0 : hd 18 312417 580800 29 6 31 83 = true := by decide +kernel
  have c0 : rl 18 C18 [(9684927, 18585600, 31, 5)] 312417 580800 6 61 AM 31 = true := by decide +kernel
  have c1 : rl 18 C18 [] 312417 580800 6 83 AM 61 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 312417 580800 29 6 31 83 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(9684927, 18585600, 31, 5)] (xs_cons e18n59.down (xs_nil 18 C18)) 312417 580800 29 6 31 61 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 312417 580800 29 6 61 83 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n61 : PLift (Inv 10773 19360 19 → NodeOK 18 C18 10773 19 7) := by
  have h0 : hd 18 10773 19360 19 7 23 67 = true := by decide +kernel
  have c0 : rl 18 C18 [(247779, 464640, 23, 6), (312417, 580800, 29, 6)] 10773 19360 7 31 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 10773 19360 7 43 AM 31 = true := by decide +kernel
  have c2 : rl 18 C18 [] 10773 19360 7 67 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 10773 19360 19 7 23 67 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(247779, 464640, 23, 6), (312417, 580800, 29, 6)] (xs_cons e18n58.down (xs_cons e18n60.down (xs_nil 18 C18))) 10773 19360 19 7 23 31 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 10773 19360 19 7 31 43 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 10773 19360 19 7 43 67 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n62 : PLift (Inv 204687 368808 19 → NodeOK 18 C18 204687 19 7) := by
  have h0 : hd 18 204687 368808 19 7 23 71 = true := by decide +kernel
  have c0 : rl 18 C18 [] 204687 368808 7 41 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 204687 368808 7 71 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 204687 368808 19 7 23 71 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 204687 368808 19 7 23 41 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 204687 368808 19 7 41 71 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n63 : PLift (Inv 13041 23232 23 → NodeOK 18 C18 13041 23 7) := by
  have h0 : hd 18 13041 23232 23 7 25 61 = true := by decide +kernel
  have c0 : rl 18 C18 [] 13041 23232 7 29 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 13041 23232 7 31 AM 29 = true := by decide +kernel
  have c2 : rl 18 C18 [] 13041 23232 7 47 AM 31 = true := by decide +kernel
  have c3 : rl 18 C18 [] 13041 23232 7 61 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 13041 23232 23 7 25 61 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 13041 23232 23 7 25 29 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 13041 23232 23 7 29 31 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 13041 23232 23 7 31 47 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 13041 23232 23 7 47 61 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n64 : PLift (Inv 567 968 7 → NodeOK 18 C18 567 7 8) := by
  have h0 : hd 18 567 968 7 8 11 53 = true := by decide +kernel
  have c0 : rl 18 C18 [(95823, 177144, 13, 7)] 567 968 8 19 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [(10773, 19360, 19, 7), (204687, 368808, 19, 7), (13041, 23232, 23, 7)] 567 968 8 29 AM 19 = true := by decide +kernel
  have c2 : rl 18 C18 [] 567 968 8 31 AM 29 = true := by decide +kernel
  have c3 : rl 18 C18 [] 567 968 8 53 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 567 968 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(95823, 177144, 13, 7)] (xs_cons e18n55.down (xs_nil 18 C18)) 567 968 7 8 11 19 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(10773, 19360, 19, 7), (204687, 368808, 19, 7), (13041, 23232, 23, 7)] (xs_cons e18n61.down (xs_cons e18n62.down (xs_cons e18n63.down (xs_nil 18 C18)))) 567 968 7 8 19 29 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 567 968 7 8 29 31 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 567 968 7 8 31 53 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n65 : PLift (Inv 3969 6897 7 → NodeOK 18 C18 3969 7 8) := by
  have h0 : hd 18 3969 6897 7 8 11 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 3969 6897 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 3969 6897 8 29 AM 23 = true := by decide +kernel
  have c2 : rl 18 C18 [] 3969 6897 8 59 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 3969 6897 7 8 11 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3969 6897 7 8 11 23 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3969 6897 7 8 23 29 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 3969 6897 7 8 29 59 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n66 : PLift (Inv 12141171 23232000 23 → NodeOK 18 C18 12141171 23 6) := by
  have h0 : hd 18 12141171 23232000 23 6 25 137 = true := by decide +kernel
  have c0 : rl 18 C18 [] 12141171 23232000 6 61 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 12141171 23232000 6 137 AM 61 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 12141171 23232000 23 6 25 137 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 12141171 23232000 23 6 25 61 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 12141171 23232000 23 6 61 137 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n67 : PLift (Inv 527877 968000 19 → NodeOK 18 C18 527877 19 7) := by
  have h0 : hd 18 527877 968000 19 7 23 83 = true := by decide +kernel
  have c0 : rl 18 C18 [(12141171, 23232000, 23, 6)] 527877 968000 7 31 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 527877 968000 7 83 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 527877 968000 19 7 23 83 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(12141171, 23232000, 23, 6)] (xs_cons e18n66.down (xs_nil 18 C18)) 527877 968000 19 7 23 31 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 527877 968000 19 7 31 83 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n68 : PLift (Inv 639009 1161600 23 → NodeOK 18 C18 639009 23 7) := by
  have h0 : hd 18 639009 1161600 23 7 25 77 = true := by decide +kernel
  have c0 : rl 18 C18 [] 639009 1161600 7 37 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 639009 1161600 7 77 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 639009 1161600 23 7 25 77 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 639009 1161600 23 7 25 37 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 639009 1161600 23 7 37 77 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n69 : PLift (Inv 27783 48400 7 → NodeOK 18 C18 27783 7 8) := by
  have h0 : hd 18 27783 48400 7 8 11 59 = true := by decide +kernel
  have c0 : rl 18 C18 [(527877, 968000, 19, 7)] 27783 48400 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [(639009, 1161600, 23, 7)] 27783 48400 8 59 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 27783 48400 7 8 11 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(527877, 968000, 19, 7)] (xs_cons e18n67.down (xs_nil 18 C18)) 27783 48400 7 8 11 23 hI c0)
      (rlR 18 C18 (by norm_num) [(639009, 1161600, 23, 7)] (xs_cons e18n68.down (xs_nil 18 C18)) 27783 48400 7 8 23 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n70 : PLift (Inv 194481 338921 7 → NodeOK 18 C18 194481 7 8) := by
  have h0 : hd 18 194481 338921 7 8 11 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 194481 338921 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 194481 338921 8 59 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 194481 338921 7 8 11 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 194481 338921 7 8 11 23 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 194481 338921 7 8 23 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n71 : PLift (Inv 81 121 3 → NodeOK 18 C18 81 3 9) := by
  have h0 : hd 18 81 121 3 9 5 35 = true := by decide +kernel
  have c0 : rl 18 C18 [(567, 968, 7, 8), (3969, 6897, 7, 8), (27783, 48400, 7, 8), (194481, 338921, 7, 8)] 81 121 9 13 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [] 81 121 9 17 AM 13 = true := by decide +kernel
  have c2 : rl 18 C18 [] 81 121 9 35 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 81 121 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(567, 968, 7, 8), (3969, 6897, 7, 8), (27783, 48400, 7, 8), (194481, 338921, 7, 8)] (xs_cons e18n64.down (xs_cons e18n65.down (xs_cons e18n69.down (xs_cons e18n70.down (xs_nil 18 C18))))) 81 121 3 9 5 13 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 81 121 3 9 13 17 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 81 121 3 9 17 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n72 : PLift (Inv 243 364 3 → NodeOK 18 C18 243 3 9) := by
  have h0 : hd 18 243 364 3 9 5 35 = true := by decide +kernel
  have c0 : rl 18 C18 [] 243 364 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [] 243 364 9 13 AM 11 = true := by decide +kernel
  have c2 : rl 18 C18 [] 243 364 9 35 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 243 364 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 243 364 3 9 5 11 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 243 364 3 9 11 13 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 243 364 3 9 13 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n73 : PLift (Inv 862407 1600152 13 → NodeOK 18 C18 862407 13 7) := by
  have h0 : hd 18 862407 1600152 13 7 17 95 = true := by decide +kernel
  have c0 : rl 18 C18 [] 862407 1600152 7 37 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 862407 1600152 7 95 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 862407 1600152 13 7 17 95 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 862407 1600152 13 7 17 37 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 862407 1600152 13 7 37 95 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n74 : PLift (Inv 2230011 4197120 23 → NodeOK 18 C18 2230011 23 6) := by
  have h0 : hd 18 2230011 4197120 23 6 25 101 = true := by decide +kernel
  have c0 : rl 18 C18 [] 2230011 4197120 6 47 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 2230011 4197120 6 101 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 2230011 4197120 23 6 25 101 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2230011 4197120 23 6 25 47 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2230011 4197120 23 6 47 101 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n75 : PLift (Inv 96957 174880 19 → NodeOK 18 C18 96957 19 7) := by
  have h0 : hd 18 96957 174880 19 7 23 71 = true := by decide +kernel
  have c0 : rl 18 C18 [(2230011, 4197120, 23, 6)] 96957 174880 7 31 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 96957 174880 7 71 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 96957 174880 19 7 23 71 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(2230011, 4197120, 23, 6)] (xs_cons e18n74.down (xs_nil 18 C18)) 96957 174880 19 7 23 31 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 96957 174880 19 7 31 71 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n76 : PLift (Inv 5103 8744 7 → NodeOK 18 C18 5103 7 8) := by
  have h0 : hd 18 5103 8744 7 8 11 53 = true := by decide +kernel
  have c0 : rl 18 C18 [(862407, 1600152, 13, 7), (96957, 174880, 19, 7)] 5103 8744 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 5103 8744 8 29 AM 23 = true := by decide +kernel
  have c2 : rl 18 C18 [] 5103 8744 8 53 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 5103 8744 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(862407, 1600152, 13, 7), (96957, 174880, 19, 7)] (xs_cons e18n73.down (xs_cons e18n75.down (xs_nil 18 C18))) 5103 8744 7 8 11 23 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 5103 8744 7 8 23 29 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 5103 8744 7 8 29 53 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n77 : PLift (Inv 35721 62301 7 → NodeOK 18 C18 35721 7 8) := by
  have h0 : hd 18 35721 62301 7 8 11 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 35721 62301 8 31 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 35721 62301 8 59 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 35721 62301 7 8 11 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 35721 62301 7 8 11 31 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 35721 62301 7 8 31 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n78 : PLift (Inv 250047 437200 7 → NodeOK 18 C18 250047 7 8) := by
  have h0 : hd 18 250047 437200 7 8 11 61 = true := by decide +kernel
  have c0 : rl 18 C18 [] 250047 437200 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 250047 437200 8 61 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 250047 437200 7 8 11 61 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 250047 437200 7 8 11 23 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 250047 437200 7 8 23 61 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n79 : PLift (Inv 104247 183624 13 → NodeOK 18 C18 104247 13 7) := by
  have h0 : hd 18 104247 183624 13 7 17 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 104247 183624 7 19 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 104247 183624 7 23 AM 19 = true := by decide +kernel
  have c2 : rl 18 C18 [] 104247 183624 7 59 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 104247 183624 13 7 17 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 104247 183624 13 7 17 19 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 104247 183624 13 7 19 23 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 104247 183624 13 7 23 59 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n80 : PLift (Inv 8019 13116 11 → NodeOK 18 C18 8019 11 8) := by
  have h0 : hd 18 8019 13116 11 8 13 41 = true := by decide +kernel
  have c0 : rl 18 C18 [(104247, 183624, 13, 7)] 8019 13116 8 23 AM 13 = true := by decide +kernel
  have c1 : rl 18 C18 [] 8019 13116 8 41 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 8019 13116 11 8 13 41 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(104247, 183624, 13, 7)] (xs_cons e18n79.down (xs_nil 18 C18)) 8019 13116 11 8 13 23 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 8019 13116 11 8 23 41 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n81 : PLift (Inv 88209 145369 11 → NodeOK 18 C18 88209 11 8) := by
  have h0 : hd 18 88209 145369 11 8 13 43 = true := by decide +kernel
  have c0 : rl 18 C18 [] 88209 145369 8 17 AM 13 = true := by decide +kernel
  have c1 : rl 18 C18 [] 88209 145369 8 43 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 88209 145369 11 8 13 43 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 88209 145369 11 8 13 17 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 88209 145369 11 8 17 43 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n82 : PLift (Inv 729 1093 3 → NodeOK 18 C18 729 3 9) := by
  have h0 : hd 18 729 1093 3 9 5 35 = true := by decide +kernel
  have c0 : rl 18 C18 [(5103, 8744, 7, 8), (35721, 62301, 7, 8), (250047, 437200, 7, 8)] 729 1093 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [(8019, 13116, 11, 8), (88209, 145369, 11, 8)] 729 1093 9 13 AM 11 = true := by decide +kernel
  have c2 : rl 18 C18 [] 729 1093 9 17 AM 13 = true := by decide +kernel
  have c3 : rl 18 C18 [] 729 1093 9 35 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 729 1093 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(5103, 8744, 7, 8), (35721, 62301, 7, 8), (250047, 437200, 7, 8)] (xs_cons e18n76.down (xs_cons e18n77.down (xs_cons e18n78.down (xs_nil 18 C18)))) 729 1093 3 9 5 11 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(8019, 13116, 11, 8), (88209, 145369, 11, 8)] (xs_cons e18n80.down (xs_cons e18n81.down (xs_nil 18 C18))) 729 1093 3 9 11 13 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 729 1093 3 9 13 17 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 729 1093 3 9 17 35 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n83 : PLift (Inv 6690033 12595200 23 → NodeOK 18 C18 6690033 23 6) := by
  have h0 : hd 18 6690033 12595200 23 6 25 101 = true := by decide +kernel
  have c0 : rl 18 C18 [] 6690033 12595200 6 67 AM 25 = true := by decide +kernel
  have c1 : rl 18 C18 [] 6690033 12595200 6 101 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 6690033 12595200 23 6 25 101 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 6690033 12595200 23 6 25 67 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 6690033 12595200 23 6 67 101 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n84 : PLift (Inv 290871 524800 19 → NodeOK 18 C18 290871 19 7) := by
  have h0 : hd 18 290871 524800 19 7 23 71 = true := by decide +kernel
  have c0 : rl 18 C18 [(6690033, 12595200, 23, 6)] 290871 524800 7 43 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 290871 524800 7 71 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 290871 524800 19 7 23 71 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(6690033, 12595200, 23, 6)] (xs_cons e18n83.down (xs_nil 18 C18)) 290871 524800 19 7 23 43 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 290871 524800 19 7 43 71 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n85 : PLift (Inv 15309 26240 7 → NodeOK 18 C18 15309 7 8) := by
  have h0 : hd 18 15309 26240 7 8 11 53 = true := by decide +kernel
  have c0 : rl 18 C18 [] 15309 26240 8 19 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [(290871, 524800, 19, 7)] 15309 26240 8 23 AM 19 = true := by decide +kernel
  have c2 : rl 18 C18 [] 15309 26240 8 29 AM 23 = true := by decide +kernel
  have c3 : rl 18 C18 [] 15309 26240 8 53 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 15309 26240 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 15309 26240 7 8 11 19 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(290871, 524800, 19, 7)] (xs_cons e18n84.down (xs_nil 18 C18)) 15309 26240 7 8 19 23 hI c1)
      (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 15309 26240 7 8 23 29 hI c2)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 15309 26240 7 8 29 53 hI c3))))⟩

set_option maxHeartbeats 0 in
def e18n86 : PLift (Inv 750141 1312000 7 → NodeOK 18 C18 750141 7 8) := by
  have h0 : hd 18 750141 1312000 7 8 11 61 = true := by decide +kernel
  have c0 : rl 18 C18 [] 750141 1312000 8 31 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 750141 1312000 8 61 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 750141 1312000 7 8 11 61 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 750141 1312000 7 8 11 31 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 750141 1312000 7 8 31 61 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n87 : PLift (Inv 312741 551040 13 → NodeOK 18 C18 312741 13 7) := by
  have h0 : hd 18 312741 551040 13 7 17 59 = true := by decide +kernel
  have c0 : rl 18 C18 [] 312741 551040 7 43 AM 17 = true := by decide +kernel
  have c1 : rl 18 C18 [] 312741 551040 7 59 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 312741 551040 13 7 17 59 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 312741 551040 13 7 17 43 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 312741 551040 13 7 43 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n88 : PLift (Inv 24057 39360 11 → NodeOK 18 C18 24057 11 8) := by
  have h0 : hd 18 24057 39360 11 8 13 41 = true := by decide +kernel
  have c0 : rl 18 C18 [(312741, 551040, 13, 7)] 24057 39360 8 41 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 24057 39360 11 8 13 41 hI (by norm_num) h0
    (rlR 18 C18 (by norm_num) [(312741, 551040, 13, 7)] (xs_cons e18n87.down (xs_nil 18 C18)) 24057 39360 11 8 13 41 hI c0)⟩

set_option maxHeartbeats 0 in
def e18n89 : PLift (Inv 2187 3280 3 → NodeOK 18 C18 2187 3 9) := by
  have h0 : hd 18 2187 3280 3 9 5 35 = true := by decide +kernel
  have c0 : rl 18 C18 [(15309, 26240, 7, 8), (750141, 1312000, 7, 8)] 2187 3280 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [(24057, 39360, 11, 8)] 2187 3280 9 13 AM 11 = true := by decide +kernel
  have c2 : rl 18 C18 [] 2187 3280 9 35 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 2187 3280 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(15309, 26240, 7, 8), (750141, 1312000, 7, 8)] (xs_cons e18n85.down (xs_cons e18n86.down (xs_nil 18 C18))) 2187 3280 3 9 5 11 hI c0)
      (range_join (rlR 18 C18 (by norm_num) [(24057, 39360, 11, 8)] (xs_cons e18n88.down (xs_nil 18 C18)) 2187 3280 3 9 11 13 hI c1)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 2187 3280 3 9 13 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e18n90 : PLift (Inv 872613 1574560 19 → NodeOK 18 C18 872613 19 7) := by
  have h0 : hd 18 872613 1574560 19 7 23 71 = true := by decide +kernel
  have c0 : rl 18 C18 [] 872613 1574560 7 29 AM 23 = true := by decide +kernel
  have c1 : rl 18 C18 [] 872613 1574560 7 71 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 872613 1574560 19 7 23 71 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 872613 1574560 19 7 23 29 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 872613 1574560 19 7 29 71 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n91 : PLift (Inv 45927 78728 7 → NodeOK 18 C18 45927 7 8) := by
  have h0 : hd 18 45927 78728 7 8 11 53 = true := by decide +kernel
  have c0 : rl 18 C18 [(872613, 1574560, 19, 7)] 45927 78728 8 29 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 45927 78728 8 53 AM 29 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 45927 78728 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(872613, 1574560, 19, 7)] (xs_cons e18n90.down (xs_nil 18 C18)) 45927 78728 7 8 11 29 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 45927 78728 7 8 29 53 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n92 : PLift (Inv 6561 9841 3 → NodeOK 18 C18 6561 3 9) := by
  have h0 : hd 18 6561 9841 3 9 5 35 = true := by decide +kernel
  have c0 : rl 18 C18 [(45927, 78728, 7, 8)] 6561 9841 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [] 6561 9841 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 6561 9841 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(45927, 78728, 7, 8)] (xs_cons e18n91.down (xs_nil 18 C18)) 6561 9841 3 9 5 11 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 6561 9841 3 9 11 35 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n93 : PLift (Inv 137781 236192 7 → NodeOK 18 C18 137781 7 8) := by
  have h0 : hd 18 137781 236192 7 8 11 53 = true := by decide +kernel
  have c0 : rl 18 C18 [] 137781 236192 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 18 C18 [] 137781 236192 8 53 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 137781 236192 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 137781 236192 7 8 11 23 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 137781 236192 7 8 23 53 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n94 : PLift (Inv 19683 29524 3 → NodeOK 18 C18 19683 3 9) := by
  have h0 : hd 18 19683 29524 3 9 5 35 = true := by decide +kernel
  have c0 : rl 18 C18 [(137781, 236192, 7, 8)] 19683 29524 9 13 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [] 19683 29524 9 35 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 19683 29524 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [(137781, 236192, 7, 8)] (xs_cons e18n93.down (xs_nil 18 C18)) 19683 29524 3 9 5 13 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 19683 29524 3 9 13 35 hI c1))⟩

set_option maxHeartbeats 0 in
def e18n95 : PLift (Inv 59049 88573 3 → NodeOK 18 C18 59049 3 9) := by
  have h0 : hd 18 59049 88573 3 9 5 35 = true := by decide +kernel
  have c0 : rl 18 C18 [] 59049 88573 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 18 C18 [] 59049 88573 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 18 C18 (by norm_num) 59049 88573 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 59049 88573 3 9 5 11 hI c0)
      (rlR 18 C18 (by norm_num) [] (xs_nil 18 C18) 59049 88573 3 9 11 35 hI c1))⟩

set_option maxHeartbeats 0 in
def e18r1 : PLift (NodeOK 18 C18 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e18n1.down hI⟩

set_option maxHeartbeats 0 in
def e18r2 : PLift (NodeOK 18 C18 (3 ^ 2) 3 9) := by
  have hI := root_inv 2 13 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hI ⊢
  exact ⟨e18n21.down hI⟩

set_option maxHeartbeats 0 in
def e18r3 : PLift (NodeOK 18 C18 (3 ^ 3) 3 9) := by
  have hI := root_inv 3 40 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 3 = 27 by norm_num] at hI ⊢
  exact ⟨e18n50.down hI⟩

set_option maxHeartbeats 0 in
def e18r4 : PLift (NodeOK 18 C18 (3 ^ 4) 3 9) := by
  have hI := root_inv 4 121 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 4 = 81 by norm_num] at hI ⊢
  exact ⟨e18n71.down hI⟩

set_option maxHeartbeats 0 in
def e18r5 : PLift (NodeOK 18 C18 (3 ^ 5) 3 9) := by
  have hI := root_inv 5 364 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 5 = 243 by norm_num] at hI ⊢
  exact ⟨e18n72.down hI⟩

set_option maxHeartbeats 0 in
def e18r6 : PLift (NodeOK 18 C18 (3 ^ 6) 3 9) := by
  have hI := root_inv 6 1093 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 6 = 729 by norm_num] at hI ⊢
  exact ⟨e18n82.down hI⟩

set_option maxHeartbeats 0 in
def e18r7 : PLift (NodeOK 18 C18 (3 ^ 7) 3 9) := by
  have hI := root_inv 7 3280 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 7 = 2187 by norm_num] at hI ⊢
  exact ⟨e18n89.down hI⟩

set_option maxHeartbeats 0 in
def e18r8 : PLift (NodeOK 18 C18 (3 ^ 8) 3 9) := by
  have hI := root_inv 8 9841 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 8 = 6561 by norm_num] at hI ⊢
  exact ⟨e18n92.down hI⟩

set_option maxHeartbeats 0 in
def e18r9 : PLift (NodeOK 18 C18 (3 ^ 9) 3 9) := by
  have hI := root_inv 9 29524 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 9 = 19683 by norm_num] at hI ⊢
  exact ⟨e18n94.down hI⟩

set_option maxHeartbeats 0 in
def e18r10 : PLift (NodeOK 18 C18 (3 ^ 10) 3 9) := by
  have hI := root_inv 10 88573 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 10 = 59049 by norm_num] at hI ⊢
  exact ⟨e18n95.down hI⟩

set_option maxHeartbeats 0 in
def e18r11 : PLift (NodeOK 18 C18 (3 ^ 11) 3 9) := by
  have h : node 18 C18 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r12 : PLift (NodeOK 18 C18 (3 ^ 12) 3 9) := by
  have h : node 18 C18 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r13 : PLift (NodeOK 18 C18 (3 ^ 13) 3 9) := by
  have h : node 18 C18 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r14 : PLift (NodeOK 18 C18 (3 ^ 14) 3 9) := by
  have h : node 18 C18 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r15 : PLift (NodeOK 18 C18 (3 ^ 15) 3 9) := by
  have h : node 18 C18 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r16 : PLift (NodeOK 18 C18 (3 ^ 16) 3 9) := by
  have h : node 18 C18 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r17 : PLift (NodeOK 18 C18 (3 ^ 17) 3 9) := by
  have h : node 18 C18 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r18 : PLift (NodeOK 18 C18 (3 ^ 18) 3 9) := by
  have h : node 18 C18 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r19 : PLift (NodeOK 18 C18 (3 ^ 19) 3 9) := by
  have h : node 18 C18 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r20 : PLift (NodeOK 18 C18 (3 ^ 20) 3 9) := by
  have h : node 18 C18 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e18r21 : PLift (NodeOK 18 C18 (3 ^ 21) 3 9) := by
  have h : node 18 C18 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 18 C18 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok18 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 18 → ∃ b ∈ C18, b ∣ n :=
  fin 18 C18 (fun a h1 h2 => by
    interval_cases a
    exacts [e18r1.down, e18r2.down, e18r3.down, e18r4.down, e18r5.down, e18r6.down, e18r7.down, e18r8.down, e18r9.down, e18r10.down, e18r11.down, e18r12.down, e18r13.down, e18r14.down, e18r15.down, e18r16.down, e18r17.down, e18r18.down, e18r19.down, e18r20.down, e18r21.down])

def C14 : List Nat := [33, 39, 45]

set_option maxHeartbeats 0 in
def e14n0 : PLift (Inv 277725 548576 23 → NodeOK 14 C14 277725 23 6) := by
  have h0 : hd 14 277725 548576 23 6 83 395 = true := by decide +kernel
  have c0 : rl 14 C14 [] 277725 548576 6 193 AM 83 = true := by decide +kernel
  have c1 : rl 14 C14 [] 277725 548576 6 277 AM 193 = true := by decide +kernel
  have c2 : rl 14 C14 [] 277725 548576 6 395 AM 277 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 277725 548576 23 6 83 395 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 277725 548576 23 6 83 193 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 277725 548576 23 6 193 277 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 277725 548576 23 6 277 395 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n1 : PLift (Inv 441525 864032 29 → NodeOK 14 C14 441525 29 6) := by
  have h0 : hd 14 441525 864032 29 6 47 277 = true := by decide +kernel
  have c0 : rl 14 C14 [] 441525 864032 6 85 AM 47 = true := by decide +kernel
  have c1 : rl 14 C14 [] 441525 864032 6 97 AM 85 = true := by decide +kernel
  have c2 : rl 14 C14 [] 441525 864032 6 103 AM 97 = true := by decide +kernel
  have c3 : rl 14 C14 [] 441525 864032 6 151 AM 103 = true := by decide +kernel
  have c4 : rl 14 C14 [] 441525 864032 6 277 AM 151 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 441525 864032 29 6 47 277 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 441525 864032 29 6 47 85 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 441525 864032 29 6 85 97 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 441525 864032 29 6 97 103 hI c2)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 441525 864032 29 6 103 151 hI c3)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 441525 864032 29 6 151 277 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e14n2 : PLift (Inv 643125 1250912 35 → NodeOK 14 C14 643125 35 6) := by
  have h0 : hd 14 643125 1250912 35 6 37 217 = true := by decide +kernel
  have c0 : rl 14 C14 [] 643125 1250912 6 67 AM 37 = true := by decide +kernel
  have c1 : rl 14 C14 [] 643125 1250912 6 85 AM 67 = true := by decide +kernel
  have c2 : rl 14 C14 [] 643125 1250912 6 217 AM 85 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 643125 1250912 35 6 37 217 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 643125 1250912 35 6 37 67 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 643125 1250912 35 6 67 85 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 643125 1250912 35 6 85 217 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n3 : PLift (Inv 835275 1658624 43 → NodeOK 14 C14 835275 43 5) := by
  have h0 : hd 14 835275 1658624 43 5 143 701 = true := by decide +kernel
  have c0 : rl 14 C14 [] 835275 1658624 5 271 AM 143 = true := by decide +kernel
  have c1 : rl 14 C14 [] 835275 1658624 5 433 AM 271 = true := by decide +kernel
  have c2 : rl 14 C14 [] 835275 1658624 5 701 AM 433 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 835275 1658624 43 5 143 701 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 835275 1658624 43 5 143 271 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 835275 1658624 43 5 271 433 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 835275 1658624 43 5 433 701 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n4 : PLift (Inv 114937725 229040896 97 → NodeOK 14 C14 114937725 97 4) := by
  have h0 : hd 14 114937725 229040896 97 4 275 1103 = true := by decide +kernel
  have c0 : rl 14 C14 [] 114937725 229040896 4 421 AM 275 = true := by decide +kernel
  have c1 : rl 14 C14 [] 114937725 229040896 4 607 AM 421 = true := by decide +kernel
  have c2 : rl 14 C14 [] 114937725 229040896 4 1103 AM 607 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 114937725 229040896 97 4 275 1103 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 114937725 229040896 97 4 275 421 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 114937725 229040896 97 4 421 607 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 114937725 229040896 97 4 607 1103 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n5 : PLift (Inv 1184925 2337152 61 → NodeOK 14 C14 1184925 61 5) := by
  have h0 : hd 14 1184925 2337152 61 5 73 361 = true := by decide +kernel
  have c0 : rl 14 C14 [(114937725, 229040896, 97, 4)] 1184925 2337152 5 127 AM 73 = true := by decide +kernel
  have c1 : rl 14 C14 [] 1184925 2337152 5 151 AM 127 = true := by decide +kernel
  have c2 : rl 14 C14 [] 1184925 2337152 5 163 AM 151 = true := by decide +kernel
  have c3 : rl 14 C14 [] 1184925 2337152 5 211 AM 163 = true := by decide +kernel
  have c4 : rl 14 C14 [] 1184925 2337152 5 361 AM 211 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1184925 2337152 61 5 73 361 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(114937725, 229040896, 97, 4)] (xs_cons e14n4.down (xs_nil 14 C14)) 1184925 2337152 61 5 73 127 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1184925 2337152 61 5 127 151 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1184925 2337152 61 5 151 163 hI c2)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1184925 2337152 61 5 163 211 hI c3)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1184925 2337152 61 5 211 361 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e14n6 : PLift (Inv 126243075 251206144 97 → NodeOK 14 C14 126243075 97 4) := by
  have h0 : hd 14 126243075 251206144 97 4 197 791 = true := by decide +kernel
  have c0 : rl 14 C14 [] 126243075 251206144 4 313 AM 197 = true := by decide +kernel
  have c1 : rl 14 C14 [] 126243075 251206144 4 607 AM 313 = true := by decide +kernel
  have c2 : rl 14 C14 [] 126243075 251206144 4 791 AM 607 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 126243075 251206144 97 4 197 791 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 126243075 251206144 97 4 197 313 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 126243075 251206144 97 4 313 607 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 126243075 251206144 97 4 607 791 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n7 : PLift (Inv 1301475 2563328 67 → NodeOK 14 C14 1301475 67 5) := by
  have h0 : hd 14 1301475 2563328 67 5 71 329 = true := by decide +kernel
  have c0 : rl 14 C14 [(126243075, 251206144, 97, 4)] 1301475 2563328 5 127 AM 71 = true := by decide +kernel
  have c1 : rl 14 C14 [] 1301475 2563328 5 163 AM 127 = true := by decide +kernel
  have c2 : rl 14 C14 [] 1301475 2563328 5 329 AM 163 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1301475 2563328 67 5 71 329 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(126243075, 251206144, 97, 4)] (xs_cons e14n6.down (xs_nil 14 C14)) 1301475 2563328 67 5 71 127 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1301475 2563328 67 5 127 163 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1301475 2563328 67 5 163 329 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n8 : PLift (Inv 1651125 3241856 85 → NodeOK 14 C14 1651125 85 5) := by
  have h0 : hd 14 1651125 3241856 85 5 89 275 = true := by decide +kernel
  have c0 : rl 14 C14 [] 1651125 3241856 5 101 AM 89 = true := by decide +kernel
  have c1 : rl 14 C14 [] 1651125 3241856 5 163 AM 101 = true := by decide +kernel
  have c2 : rl 14 C14 [] 1651125 3241856 5 275 AM 163 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1651125 3241856 85 5 89 275 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1651125 3241856 85 5 89 101 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1651125 3241856 85 5 101 163 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1651125 3241856 85 5 163 275 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n9 : PLift (Inv 1884225 3694208 97 → NodeOK 14 C14 1884225 97 5) := by
  have h0 : hd 14 1884225 3694208 97 5 101 253 = true := by decide +kernel
  have c0 : rl 14 C14 [] 1884225 3694208 5 127 AM 101 = true := by decide +kernel
  have c1 : rl 14 C14 [] 1884225 3694208 5 253 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1884225 3694208 97 5 101 253 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1884225 3694208 97 5 101 127 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1884225 3694208 97 5 127 253 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n10 : PLift (Inv 19425 37696 37 → NodeOK 14 C14 19425 37 6) := by
  have h0 : hd 14 19425 37696 37 6 41 203 = true := by decide +kernel
  have c0 : rl 14 C14 [(835275, 1658624, 43, 5)] 19425 37696 6 59 AM 41 = true := by decide +kernel
  have c1 : rl 14 C14 [(1184925, 2337152, 61, 5), (1301475, 2563328, 67, 5)] 19425 37696 6 83 AM 59 = true := by decide +kernel
  have c2 : rl 14 C14 [(1651125, 3241856, 85, 5), (1884225, 3694208, 97, 5)] 19425 37696 6 103 AM 83 = true := by decide +kernel
  have c3 : rl 14 C14 [] 19425 37696 6 203 AM 103 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 19425 37696 37 6 41 203 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(835275, 1658624, 43, 5)] (xs_cons e14n3.down (xs_nil 14 C14)) 19425 37696 37 6 41 59 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [(1184925, 2337152, 61, 5), (1301475, 2563328, 67, 5)] (xs_cons e14n5.down (xs_cons e14n7.down (xs_nil 14 C14))) 19425 37696 37 6 59 83 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [(1651125, 3241856, 85, 5), (1884225, 3694208, 97, 5)] (xs_cons e14n8.down (xs_cons e14n9.down (xs_nil 14 C14))) 19425 37696 37 6 83 103 hI c2)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 19425 37696 37 6 103 203 hI c3))))⟩

set_option maxHeartbeats 0 in
def e14n11 : PLift (Inv 882525 1709216 41 → NodeOK 14 C14 882525 41 6) := by
  have h0 : hd 14 882525 1709216 41 6 43 191 = true := by decide +kernel
  have c0 : rl 14 C14 [] 882525 1709216 6 67 AM 43 = true := by decide +kernel
  have c1 : rl 14 C14 [] 882525 1709216 6 127 AM 67 = true := by decide +kernel
  have c2 : rl 14 C14 [] 882525 1709216 6 191 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 882525 1709216 41 6 43 191 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 882525 1709216 41 6 43 67 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 882525 1709216 41 6 67 127 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 882525 1709216 41 6 127 191 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n12 : PLift (Inv 133576275 265205248 97 → NodeOK 14 C14 133576275 97 4) := by
  have h0 : hd 14 133576275 265205248 97 4 137 551 = true := by decide +kernel
  have c0 : rl 14 C14 [] 133576275 265205248 4 277 AM 137 = true := by decide +kernel
  have c1 : rl 14 C14 [] 133576275 265205248 4 551 AM 277 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 133576275 265205248 97 4 137 551 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 133576275 265205248 97 4 137 277 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 133576275 265205248 97 4 277 551 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n13 : PLift (Inv 1377075 2706176 61 → NodeOK 14 C14 1377075 61 5) := by
  have h0 : hd 14 1377075 2706176 61 5 65 287 = true := by decide +kernel
  have c0 : rl 14 C14 [] 1377075 2706176 5 73 AM 65 = true := by decide +kernel
  have c1 : rl 14 C14 [(133576275, 265205248, 97, 4)] 1377075 2706176 5 103 AM 73 = true := by decide +kernel
  have c2 : rl 14 C14 [] 1377075 2706176 5 127 AM 103 = true := by decide +kernel
  have c3 : rl 14 C14 [] 1377075 2706176 5 191 AM 127 = true := by decide +kernel
  have c4 : rl 14 C14 [] 1377075 2706176 5 287 AM 191 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1377075 2706176 61 5 65 287 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1377075 2706176 61 5 65 73 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [(133576275, 265205248, 97, 4)] (xs_cons e14n12.down (xs_nil 14 C14)) 1377075 2706176 61 5 73 103 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1377075 2706176 61 5 103 127 hI c2)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1377075 2706176 61 5 127 191 hI c3)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1377075 2706176 61 5 191 287 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e14n14 : PLift (Inv 1512525 2968064 67 → NodeOK 14 C14 1512525 67 5) := by
  have h0 : hd 14 1512525 2968064 67 5 71 265 = true := by decide +kernel
  have c0 : rl 14 C14 [] 1512525 2968064 5 95 AM 71 = true := by decide +kernel
  have c1 : rl 14 C14 [] 1512525 2968064 5 97 AM 95 = true := by decide +kernel
  have c2 : rl 14 C14 [] 1512525 2968064 5 101 AM 97 = true := by decide +kernel
  have c3 : rl 14 C14 [] 1512525 2968064 5 181 AM 101 = true := by decide +kernel
  have c4 : rl 14 C14 [] 1512525 2968064 5 265 AM 181 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1512525 2968064 67 5 71 265 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1512525 2968064 67 5 71 95 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1512525 2968064 67 5 95 97 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1512525 2968064 67 5 97 101 hI c2)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1512525 2968064 67 5 101 181 hI c3)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1512525 2968064 67 5 181 265 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e14n15 : PLift (Inv 1647975 3229952 73 → NodeOK 14 C14 1647975 73 5) := by
  have h0 : hd 14 1647975 3229952 73 5 77 251 = true := by decide +kernel
  have c0 : rl 14 C14 [] 1647975 3229952 5 103 AM 77 = true := by decide +kernel
  have c1 : rl 14 C14 [] 1647975 3229952 5 251 AM 103 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1647975 3229952 73 5 77 251 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1647975 3229952 73 5 77 103 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1647975 3229952 73 5 103 251 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n16 : PLift (Inv 22575 43648 43 → NodeOK 14 C14 22575 43 6) := by
  have h0 : hd 14 22575 43648 43 6 47 179 = true := by decide +kernel
  have c0 : rl 14 C14 [] 22575 43648 6 59 AM 47 = true := by decide +kernel
  have c1 : rl 14 C14 [(1377075, 2706176, 61, 5), (1512525, 2968064, 67, 5), (1647975, 3229952, 73, 5)] 22575 43648 6 97 AM 59 = true := by decide +kernel
  have c2 : rl 14 C14 [] 22575 43648 6 113 AM 97 = true := by decide +kernel
  have c3 : rl 14 C14 [] 22575 43648 6 179 AM 113 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 22575 43648 43 6 47 179 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 22575 43648 43 6 47 59 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [(1377075, 2706176, 61, 5), (1512525, 2968064, 67, 5), (1647975, 3229952, 73, 5)] (xs_cons e14n13.down (xs_cons e14n14.down (xs_cons e14n15.down (xs_nil 14 C14)))) 22575 43648 43 6 59 97 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 22575 43648 43 6 97 113 hI c2)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 22575 43648 43 6 113 179 hI c3))))⟩

set_option maxHeartbeats 0 in
def e14n17 : PLift (Inv 2145675 4182272 67 → NodeOK 14 C14 2145675 67 5) := by
  have h0 : hd 14 2145675 4182272 67 5 71 197 = true := by decide +kernel
  have c0 : rl 14 C14 [] 2145675 4182272 5 137 AM 71 = true := by decide +kernel
  have c1 : rl 14 C14 [] 2145675 4182272 5 197 AM 137 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 2145675 4182272 67 5 71 197 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 2145675 4182272 67 5 71 137 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 2145675 4182272 67 5 137 197 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n18 : PLift (Inv 32025 61504 61 → NodeOK 14 C14 32025 61 6) := by
  have h0 : hd 14 32025 61504 61 6 65 149 = true := by decide +kernel
  have c0 : rl 14 C14 [(2145675, 4182272, 67, 5)] 32025 61504 6 85 AM 65 = true := by decide +kernel
  have c1 : rl 14 C14 [] 32025 61504 6 149 AM 85 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 32025 61504 61 6 65 149 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(2145675, 4182272, 67, 5)] (xs_cons e14n17.down (xs_nil 14 C14)) 32025 61504 61 6 65 85 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 32025 61504 61 6 85 149 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n19 : PLift (Inv 525 992 7 → NodeOK 14 C14 525 7 7) := by
  have h0 : hd 14 525 992 7 7 17 125 = true := by decide +kernel
  have c0 : rl 14 C14 [(277725, 548576, 23, 6), (441525, 864032, 29, 6), (643125, 1250912, 35, 6), (19425, 37696, 37, 6), (882525, 1709216, 41, 6), (22575, 43648, 43, 6)] 525 992 7 53 AM 17 = true := by decide +kernel
  have c1 : rl 14 C14 [] 525 992 7 59 AM 53 = true := by decide +kernel
  have c2 : rl 14 C14 [(32025, 61504, 61, 6)] 525 992 7 67 AM 59 = true := by decide +kernel
  have c3 : rl 14 C14 [] 525 992 7 73 AM 67 = true := by decide +kernel
  have c4 : rl 14 C14 [] 525 992 7 125 AM 73 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 525 992 7 7 17 125 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(277725, 548576, 23, 6), (441525, 864032, 29, 6), (643125, 1250912, 35, 6), (19425, 37696, 37, 6), (882525, 1709216, 41, 6), (22575, 43648, 43, 6)] (xs_cons e14n0.down (xs_cons e14n1.down (xs_cons e14n2.down (xs_cons e14n10.down (xs_cons e14n11.down (xs_cons e14n16.down (xs_nil 14 C14))))))) 525 992 7 7 17 53 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 525 992 7 7 53 59 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [(32025, 61504, 61, 6)] (xs_cons e14n18.down (xs_nil 14 C14)) 525 992 7 7 59 67 hI c2)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 525 992 7 7 67 73 hI c3)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 525 992 7 7 73 125 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e14n20 : PLift (Inv 75 124 5 → NodeOK 14 C14 75 5 8) := by
  have h0 : hd 14 75 124 5 8 7 43 = true := by decide +kernel
  have c0 : rl 14 C14 [(525, 992, 7, 7)] 75 124 8 23 AM 7 = true := by decide +kernel
  have c1 : rl 14 C14 [] 75 124 8 43 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 75 124 5 8 7 43 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(525, 992, 7, 7)] (xs_cons e14n19.down (xs_nil 14 C14)) 75 124 5 8 7 23 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 75 124 5 8 23 43 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n21 : PLift (Inv 406875 799744 31 → NodeOK 14 C14 406875 31 6) := by
  have h0 : hd 14 406875 799744 31 6 59 347 = true := by decide +kernel
  have c0 : rl 14 C14 [] 406875 799744 6 127 AM 59 = true := by decide +kernel
  have c1 : rl 14 C14 [] 406875 799744 6 157 AM 127 = true := by decide +kernel
  have c2 : rl 14 C14 [] 406875 799744 6 193 AM 157 = true := by decide +kernel
  have c3 : rl 14 C14 [] 406875 799744 6 347 AM 193 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 406875 799744 31 6 59 347 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 406875 799744 31 6 59 127 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 406875 799744 31 6 127 157 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 406875 799744 31 6 157 193 hI c2)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 406875 799744 31 6 193 347 hI c3))))⟩

set_option maxHeartbeats 0 in
def e14n22 : PLift (Inv 485625 949696 37 → NodeOK 14 C14 485625 37 6) := by
  have h0 : hd 14 485625 949696 37 6 47 269 = true := by decide +kernel
  have c0 : rl 14 C14 [] 485625 949696 6 85 AM 47 = true := by decide +kernel
  have c1 : rl 14 C14 [] 485625 949696 6 97 AM 85 = true := by decide +kernel
  have c2 : rl 14 C14 [] 485625 949696 6 127 AM 97 = true := by decide +kernel
  have c3 : rl 14 C14 [] 485625 949696 6 269 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 485625 949696 37 6 47 269 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 485625 949696 37 6 47 85 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 485625 949696 37 6 85 97 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 485625 949696 37 6 97 127 hI c2)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 485625 949696 37 6 127 269 hI c3))))⟩

set_option maxHeartbeats 0 in
def e14n23 : PLift (Inv 564375 1099648 43 → NodeOK 14 C14 564375 43 6) := by
  have h0 : hd 14 564375 1099648 43 6 47 233 = true := by decide +kernel
  have c0 : rl 14 C14 [] 564375 1099648 6 67 AM 47 = true := by decide +kernel
  have c1 : rl 14 C14 [] 564375 1099648 6 73 AM 67 = true := by decide +kernel
  have c2 : rl 14 C14 [] 564375 1099648 6 103 AM 73 = true := by decide +kernel
  have c3 : rl 14 C14 [] 564375 1099648 6 233 AM 103 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 564375 1099648 43 6 47 233 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 564375 1099648 43 6 47 67 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 564375 1099648 43 6 67 73 hI c1)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 564375 1099648 43 6 73 103 hI c2)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 564375 1099648 43 6 103 233 hI c3))))⟩

set_option maxHeartbeats 0 in
def e14n24 : PLift (Inv 800625 1549504 61 → NodeOK 14 C14 800625 61 6) := by
  have h0 : hd 14 800625 1549504 61 6 65 185 = true := by decide +kernel
  have c0 : rl 14 C14 [] 800625 1549504 6 127 AM 65 = true := by decide +kernel
  have c1 : rl 14 C14 [] 800625 1549504 6 185 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 800625 1549504 61 6 65 185 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 800625 1549504 61 6 65 127 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 800625 1549504 61 6 127 185 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n25 : PLift (Inv 13125 24992 7 → NodeOK 14 C14 13125 7 7) := by
  have h0 : hd 14 13125 24992 7 7 23 145 = true := by decide +kernel
  have c0 : rl 14 C14 [(406875, 799744, 31, 6), (485625, 949696, 37, 6), (564375, 1099648, 43, 6), (800625, 1549504, 61, 6)] 13125 24992 7 67 AM 23 = true := by decide +kernel
  have c1 : rl 14 C14 [] 13125 24992 7 97 AM 67 = true := by decide +kernel
  have c2 : rl 14 C14 [] 13125 24992 7 145 AM 97 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 13125 24992 7 7 23 145 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(406875, 799744, 31, 6), (485625, 949696, 37, 6), (564375, 1099648, 43, 6), (800625, 1549504, 61, 6)] (xs_cons e14n21.down (xs_cons e14n22.down (xs_cons e14n23.down (xs_cons e14n24.down (xs_nil 14 C14))))) 13125 24992 7 7 23 67 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 13125 24992 7 7 67 97 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 13125 24992 7 7 97 145 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n26 : PLift (Inv 1875 3124 5 → NodeOK 14 C14 1875 5 8) := by
  have h0 : hd 14 1875 3124 5 8 7 47 = true := by decide +kernel
  have c0 : rl 14 C14 [(13125, 24992, 7, 7)] 1875 3124 8 47 AM 7 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1875 3124 5 8 7 47 hI (by norm_num) h0
    (rlR 14 C14 (by norm_num) [(13125, 24992, 7, 7)] (xs_cons e14n25.down (xs_nil 14 C14)) 1875 3124 5 8 7 47 hI c0)⟩

set_option maxHeartbeats 0 in
def e14n27 : PLift (Inv 46875 78124 5 → NodeOK 14 C14 46875 5 8) := by
  have h0 : hd 14 46875 78124 5 8 7 47 = true := by decide +kernel
  have c0 : rl 14 C14 [] 46875 78124 8 31 AM 7 = true := by decide +kernel
  have c1 : rl 14 C14 [] 46875 78124 8 47 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 46875 78124 5 8 7 47 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 46875 78124 5 8 7 31 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 46875 78124 5 8 31 47 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n28 : PLift (Inv 3 4 3 → NodeOK 14 C14 3 3 9) := by
  have h0 : hd 14 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 14 C14 [(75, 124, 5, 8), (1875, 3124, 5, 8), (46875, 78124, 5, 8)] 3 4 9 23 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (rlR 14 C14 (by norm_num) [(75, 124, 5, 8), (1875, 3124, 5, 8), (46875, 78124, 5, 8)] (xs_cons e14n20.down (xs_cons e14n26.down (xs_cons e14n27.down (xs_nil 14 C14)))) 3 4 3 9 5 23 hI c0)⟩

set_option maxHeartbeats 0 in
def e14n29 : PLift (Inv 18207 31928 17 → NodeOK 14 C14 18207 17 7) := by
  have h0 : hd 14 18207 31928 17 7 19 55 = true := by decide +kernel
  have c0 : rl 14 C14 [] 18207 31928 7 41 AM 19 = true := by decide +kernel
  have c1 : rl 14 C14 [] 18207 31928 7 55 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 18207 31928 17 7 19 55 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 18207 31928 17 7 19 41 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 18207 31928 17 7 41 55 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n30 : PLift (Inv 63 104 7 → NodeOK 14 C14 63 7 8) := by
  have h0 : hd 14 63 104 7 8 11 43 = true := by decide +kernel
  have c0 : rl 14 C14 [(18207, 31928, 17, 7)] 63 104 8 43 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 63 104 7 8 11 43 hI (by norm_num) h0
    (rlR 14 C14 (by norm_num) [(18207, 31928, 17, 7)] (xs_cons e14n29.down (xs_nil 14 C14)) 63 104 7 8 11 43 hI c0)⟩

set_option maxHeartbeats 0 in
def e14n31 : PLift (Inv 9 13 3 → NodeOK 14 C14 9 3 9) := by
  have h0 : hd 14 9 13 3 9 5 29 = true := by decide +kernel
  have c0 : rl 14 C14 [] 9 13 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 14 C14 [(63, 104, 7, 8)] 9 13 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 14 C14 [] 9 13 9 29 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 9 13 3 9 5 29 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 9 13 3 9 5 7 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [(63, 104, 7, 8)] (xs_cons e14n30.down (xs_nil 14 C14)) 9 13 3 9 7 11 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 9 13 3 9 11 29 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n32 : PLift (Inv 54621 98240 17 → NodeOK 14 C14 54621 17 7) := by
  have h0 : hd 14 54621 98240 17 7 19 67 = true := by decide +kernel
  have c0 : rl 14 C14 [] 54621 98240 7 23 AM 19 = true := by decide +kernel
  have c1 : rl 14 C14 [] 54621 98240 7 67 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 54621 98240 17 7 19 67 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 54621 98240 17 7 19 23 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 54621 98240 17 7 23 67 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n33 : PLift (Inv 189 320 7 → NodeOK 14 C14 189 7 8) := by
  have h0 : hd 14 189 320 7 8 11 49 = true := by decide +kernel
  have c0 : rl 14 C14 [(54621, 98240, 17, 7)] 189 320 8 19 AM 11 = true := by decide +kernel
  have c1 : rl 14 C14 [] 189 320 8 23 AM 19 = true := by decide +kernel
  have c2 : rl 14 C14 [] 189 320 8 49 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 189 320 7 8 11 49 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(54621, 98240, 17, 7)] (xs_cons e14n32.down (xs_nil 14 C14)) 189 320 7 8 11 19 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 189 320 7 8 19 23 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 189 320 7 8 23 49 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n34 : PLift (Inv 9261 16000 7 → NodeOK 14 C14 9261 7 8) := by
  have h0 : hd 14 9261 16000 7 8 11 59 = true := by decide +kernel
  have c0 : rl 14 C14 [] 9261 16000 8 31 AM 11 = true := by decide +kernel
  have c1 : rl 14 C14 [] 9261 16000 8 59 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 9261 16000 7 8 11 59 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 9261 16000 7 8 11 31 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 9261 16000 7 8 31 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n35 : PLift (Inv 27 40 3 → NodeOK 14 C14 27 3 9) := by
  have h0 : hd 14 27 40 3 9 5 31 = true := by decide +kernel
  have c0 : rl 14 C14 [(189, 320, 7, 8), (9261, 16000, 7, 8)] 27 40 9 31 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 27 40 3 9 5 31 hI (by norm_num) h0
    (rlR 14 C14 (by norm_num) [(189, 320, 7, 8), (9261, 16000, 7, 8)] (xs_cons e14n33.down (xs_cons e14n34.down (xs_nil 14 C14))) 27 40 3 9 5 31 hI c0)⟩

set_option maxHeartbeats 0 in
def e14n36 : PLift (Inv 3113397 5943520 19 → NodeOK 14 C14 3113397 19 6) := by
  have h0 : hd 14 3113397 5943520 19 6 23 131 = true := by decide +kernel
  have c0 : rl 14 C14 [] 3113397 5943520 6 73 AM 23 = true := by decide +kernel
  have c1 : rl 14 C14 [] 3113397 5943520 6 131 AM 73 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 3113397 5943520 19 6 23 131 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 3113397 5943520 19 6 23 73 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 3113397 5943520 19 6 73 131 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n37 : PLift (Inv 163863 297176 17 → NodeOK 14 C14 163863 17 7) := by
  have h0 : hd 14 163863 297176 17 7 19 73 = true := by decide +kernel
  have c0 : rl 14 C14 [(3113397, 5943520, 19, 6)] 163863 297176 7 73 AM 19 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 163863 297176 17 7 19 73 hI (by norm_num) h0
    (rlR 14 C14 (by norm_num) [(3113397, 5943520, 19, 6)] (xs_cons e14n36.down (xs_nil 14 C14)) 163863 297176 17 7 19 73 hI c0)⟩

set_option maxHeartbeats 0 in
def e14n38 : PLift (Inv 567 968 7 → NodeOK 14 C14 567 7 8) := by
  have h0 : hd 14 567 968 7 8 11 53 = true := by decide +kernel
  have c0 : rl 14 C14 [(163863, 297176, 17, 7)] 567 968 8 19 AM 11 = true := by decide +kernel
  have c1 : rl 14 C14 [] 567 968 8 23 AM 19 = true := by decide +kernel
  have c2 : rl 14 C14 [] 567 968 8 53 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 567 968 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(163863, 297176, 17, 7)] (xs_cons e14n37.down (xs_nil 14 C14)) 567 968 7 8 11 19 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 567 968 7 8 19 23 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 567 968 7 8 23 53 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n39 : PLift (Inv 81 121 3 → NodeOK 14 C14 81 3 9) := by
  have h0 : hd 14 81 121 3 9 5 35 = true := by decide +kernel
  have c0 : rl 14 C14 [] 81 121 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 14 C14 [(567, 968, 7, 8)] 81 121 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 14 C14 [] 81 121 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 81 121 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 81 121 3 9 5 7 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [(567, 968, 7, 8)] (xs_cons e14n38.down (xs_nil 14 C14)) 81 121 3 9 7 11 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 81 121 3 9 11 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14n40 : PLift (Inv 491589 893984 17 → NodeOK 14 C14 491589 17 7) := by
  have h0 : hd 14 491589 893984 17 7 19 77 = true := by decide +kernel
  have c0 : rl 14 C14 [] 491589 893984 7 31 AM 19 = true := by decide +kernel
  have c1 : rl 14 C14 [] 491589 893984 7 77 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 491589 893984 17 7 19 77 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 491589 893984 17 7 19 31 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 491589 893984 17 7 31 77 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n41 : PLift (Inv 1701 2912 7 → NodeOK 14 C14 1701 7 8) := by
  have h0 : hd 14 1701 2912 7 8 11 53 = true := by decide +kernel
  have c0 : rl 14 C14 [(491589, 893984, 17, 7)] 1701 2912 8 23 AM 11 = true := by decide +kernel
  have c1 : rl 14 C14 [] 1701 2912 8 53 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 1701 2912 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [(491589, 893984, 17, 7)] (xs_cons e14n40.down (xs_nil 14 C14)) 1701 2912 7 8 11 23 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 1701 2912 7 8 23 53 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n42 : PLift (Inv 243 364 3 → NodeOK 14 C14 243 3 9) := by
  have h0 : hd 14 243 364 3 9 5 35 = true := by decide +kernel
  have c0 : rl 14 C14 [(1701, 2912, 7, 8)] 243 364 9 35 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 243 364 3 9 5 35 hI (by norm_num) h0
    (rlR 14 C14 (by norm_num) [(1701, 2912, 7, 8)] (xs_cons e14n41.down (xs_nil 14 C14)) 243 364 3 9 5 35 hI c0)⟩

set_option maxHeartbeats 0 in
def e14n43 : PLift (Inv 5103 8744 7 → NodeOK 14 C14 5103 7 8) := by
  have h0 : hd 14 5103 8744 7 8 11 53 = true := by decide +kernel
  have c0 : rl 14 C14 [] 5103 8744 8 31 AM 11 = true := by decide +kernel
  have c1 : rl 14 C14 [] 5103 8744 8 53 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 5103 8744 7 8 11 53 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 5103 8744 7 8 11 31 hI c0)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 5103 8744 7 8 31 53 hI c1))⟩

set_option maxHeartbeats 0 in
def e14n44 : PLift (Inv 729 1093 3 → NodeOK 14 C14 729 3 9) := by
  have h0 : hd 14 729 1093 3 9 5 35 = true := by decide +kernel
  have c0 : rl 14 C14 [(5103, 8744, 7, 8)] 729 1093 9 35 AM 5 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 729 1093 3 9 5 35 hI (by norm_num) h0
    (rlR 14 C14 (by norm_num) [(5103, 8744, 7, 8)] (xs_cons e14n43.down (xs_nil 14 C14)) 729 1093 3 9 5 35 hI c0)⟩

set_option maxHeartbeats 0 in
def e14n45 : PLift (Inv 2187 3280 3 → NodeOK 14 C14 2187 3 9) := by
  have h0 : hd 14 2187 3280 3 9 5 35 = true := by decide +kernel
  have c0 : rl 14 C14 [] 2187 3280 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 14 C14 [] 2187 3280 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 14 C14 [] 2187 3280 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 14 C14 (by norm_num) 2187 3280 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 2187 3280 3 9 5 7 hI c0)
      (range_join (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 2187 3280 3 9 7 11 hI c1)
      (rlR 14 C14 (by norm_num) [] (xs_nil 14 C14) 2187 3280 3 9 11 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e14r1 : PLift (NodeOK 14 C14 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e14n28.down hI⟩

set_option maxHeartbeats 0 in
def e14r2 : PLift (NodeOK 14 C14 (3 ^ 2) 3 9) := by
  have hI := root_inv 2 13 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hI ⊢
  exact ⟨e14n31.down hI⟩

set_option maxHeartbeats 0 in
def e14r3 : PLift (NodeOK 14 C14 (3 ^ 3) 3 9) := by
  have hI := root_inv 3 40 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 3 = 27 by norm_num] at hI ⊢
  exact ⟨e14n35.down hI⟩

set_option maxHeartbeats 0 in
def e14r4 : PLift (NodeOK 14 C14 (3 ^ 4) 3 9) := by
  have hI := root_inv 4 121 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 4 = 81 by norm_num] at hI ⊢
  exact ⟨e14n39.down hI⟩

set_option maxHeartbeats 0 in
def e14r5 : PLift (NodeOK 14 C14 (3 ^ 5) 3 9) := by
  have hI := root_inv 5 364 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 5 = 243 by norm_num] at hI ⊢
  exact ⟨e14n42.down hI⟩

set_option maxHeartbeats 0 in
def e14r6 : PLift (NodeOK 14 C14 (3 ^ 6) 3 9) := by
  have hI := root_inv 6 1093 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 6 = 729 by norm_num] at hI ⊢
  exact ⟨e14n44.down hI⟩

set_option maxHeartbeats 0 in
def e14r7 : PLift (NodeOK 14 C14 (3 ^ 7) 3 9) := by
  have hI := root_inv 7 3280 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 7 = 2187 by norm_num] at hI ⊢
  exact ⟨e14n45.down hI⟩

set_option maxHeartbeats 0 in
def e14r8 : PLift (NodeOK 14 C14 (3 ^ 8) 3 9) := by
  have h : node 14 C14 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r9 : PLift (NodeOK 14 C14 (3 ^ 9) 3 9) := by
  have h : node 14 C14 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r10 : PLift (NodeOK 14 C14 (3 ^ 10) 3 9) := by
  have h : node 14 C14 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r11 : PLift (NodeOK 14 C14 (3 ^ 11) 3 9) := by
  have h : node 14 C14 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r12 : PLift (NodeOK 14 C14 (3 ^ 12) 3 9) := by
  have h : node 14 C14 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r13 : PLift (NodeOK 14 C14 (3 ^ 13) 3 9) := by
  have h : node 14 C14 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r14 : PLift (NodeOK 14 C14 (3 ^ 14) 3 9) := by
  have h : node 14 C14 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r15 : PLift (NodeOK 14 C14 (3 ^ 15) 3 9) := by
  have h : node 14 C14 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r16 : PLift (NodeOK 14 C14 (3 ^ 16) 3 9) := by
  have h : node 14 C14 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r17 : PLift (NodeOK 14 C14 (3 ^ 17) 3 9) := by
  have h : node 14 C14 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r18 : PLift (NodeOK 14 C14 (3 ^ 18) 3 9) := by
  have h : node 14 C14 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r19 : PLift (NodeOK 14 C14 (3 ^ 19) 3 9) := by
  have h : node 14 C14 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r20 : PLift (NodeOK 14 C14 (3 ^ 20) 3 9) := by
  have h : node 14 C14 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e14r21 : PLift (NodeOK 14 C14 (3 ^ 21) 3 9) := by
  have h : node 14 C14 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 14 C14 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok14 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 14 → ∃ b ∈ C14, b ∣ n :=
  fin 14 C14 (fun a h1 h2 => by
    interval_cases a
    exacts [e14r1.down, e14r2.down, e14r3.down, e14r4.down, e14r5.down, e14r6.down, e14r7.down, e14r8.down, e14r9.down, e14r10.down, e14r11.down, e14r12.down, e14r13.down, e14r14.down, e14r15.down, e14r16.down, e14r17.down, e14r18.down, e14r19.down, e14r20.down, e14r21.down])

def C74 : List Nat := [45, 63, 105, 147, 165, 195, 213, 219, 255, 273, 297, 345, 549, 741, 795, 885, 903, 957, 969, 999, 1113, 1161, 1173, 1209, 1221, 1269, 1353, 1407, 1683, 1947, 1989, 2175, 2325, 2379, 2691, 2703, 3069, 3075, 3225, 3243, 3567, 3927, 3999, 4389, 5247, 5313, 7161, 7191, 7293, 7353, 8487, 8835, 9177, 9867, 10353, 10545, 12369, 13311, 13395, 14007, 16095, 16779, 17205, 18753, 19803, 20163, 22533, 24123, 26961, 27183, 28509, 33189, 38019, 40641]

set_option maxHeartbeats 0 in
def e74r1 : PLift (NodeOK 74 C74 (3 ^ 1) 3 9) := by
  have h : node 74 C74 12 (3 ^ 1) 4 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 1 4 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r2 : PLift (NodeOK 74 C74 (3 ^ 2) 3 9) := by
  have h : node 74 C74 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r3 : PLift (NodeOK 74 C74 (3 ^ 3) 3 9) := by
  have h : node 74 C74 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r4 : PLift (NodeOK 74 C74 (3 ^ 4) 3 9) := by
  have h : node 74 C74 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r5 : PLift (NodeOK 74 C74 (3 ^ 5) 3 9) := by
  have h : node 74 C74 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r6 : PLift (NodeOK 74 C74 (3 ^ 6) 3 9) := by
  have h : node 74 C74 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r7 : PLift (NodeOK 74 C74 (3 ^ 7) 3 9) := by
  have h : node 74 C74 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r8 : PLift (NodeOK 74 C74 (3 ^ 8) 3 9) := by
  have h : node 74 C74 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r9 : PLift (NodeOK 74 C74 (3 ^ 9) 3 9) := by
  have h : node 74 C74 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r10 : PLift (NodeOK 74 C74 (3 ^ 10) 3 9) := by
  have h : node 74 C74 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r11 : PLift (NodeOK 74 C74 (3 ^ 11) 3 9) := by
  have h : node 74 C74 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r12 : PLift (NodeOK 74 C74 (3 ^ 12) 3 9) := by
  have h : node 74 C74 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r13 : PLift (NodeOK 74 C74 (3 ^ 13) 3 9) := by
  have h : node 74 C74 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r14 : PLift (NodeOK 74 C74 (3 ^ 14) 3 9) := by
  have h : node 74 C74 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r15 : PLift (NodeOK 74 C74 (3 ^ 15) 3 9) := by
  have h : node 74 C74 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r16 : PLift (NodeOK 74 C74 (3 ^ 16) 3 9) := by
  have h : node 74 C74 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r17 : PLift (NodeOK 74 C74 (3 ^ 17) 3 9) := by
  have h : node 74 C74 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r18 : PLift (NodeOK 74 C74 (3 ^ 18) 3 9) := by
  have h : node 74 C74 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r19 : PLift (NodeOK 74 C74 (3 ^ 19) 3 9) := by
  have h : node 74 C74 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r20 : PLift (NodeOK 74 C74 (3 ^ 20) 3 9) := by
  have h : node 74 C74 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e74r21 : PLift (NodeOK 74 C74 (3 ^ 21) 3 9) := by
  have h : node 74 C74 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 74 C74 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok74 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 74 → ∃ b ∈ C74, b ∣ n :=
  fin 74 C74 (fun a h1 h2 => by
    interval_cases a
    exacts [e74r1.down, e74r2.down, e74r3.down, e74r4.down, e74r5.down, e74r6.down, e74r7.down, e74r8.down, e74r9.down, e74r10.down, e74r11.down, e74r12.down, e74r13.down, e74r14.down, e74r15.down, e74r16.down, e74r17.down, e74r18.down, e74r19.down, e74r20.down, e74r21.down])

def C54 : List Nat := [45, 51, 99, 105, 159, 165, 195, 231, 369, 429, 465, 483, 609, 621, 819, 903, 987, 1419, 1443, 1599, 1725, 1767, 2139, 2175, 2331, 3393, 3591, 3627, 3933, 5187, 8265, 8463, 14421]

set_option maxHeartbeats 0 in
def e54n0 : PLift (Inv 3 4 3 → NodeOK 54 C54 3 3 9) := by
  have h0 : hd 54 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 54 C54 [] 3 4 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 54 C54 [] 3 4 9 23 AM 7 = true := by decide +kernel
  exact ⟨fun hI => head_sound 54 C54 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (range_join (rlR 54 C54 (by norm_num) [] (xs_nil 54 C54) 3 4 3 9 5 7 hI c0)
      (rlR 54 C54 (by norm_num) [] (xs_nil 54 C54) 3 4 3 9 7 23 hI c1))⟩

set_option maxHeartbeats 0 in
def e54r1 : PLift (NodeOK 54 C54 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e54n0.down hI⟩

set_option maxHeartbeats 0 in
def e54r2 : PLift (NodeOK 54 C54 (3 ^ 2) 3 9) := by
  have h : node 54 C54 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r3 : PLift (NodeOK 54 C54 (3 ^ 3) 3 9) := by
  have h : node 54 C54 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r4 : PLift (NodeOK 54 C54 (3 ^ 4) 3 9) := by
  have h : node 54 C54 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r5 : PLift (NodeOK 54 C54 (3 ^ 5) 3 9) := by
  have h : node 54 C54 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r6 : PLift (NodeOK 54 C54 (3 ^ 6) 3 9) := by
  have h : node 54 C54 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r7 : PLift (NodeOK 54 C54 (3 ^ 7) 3 9) := by
  have h : node 54 C54 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r8 : PLift (NodeOK 54 C54 (3 ^ 8) 3 9) := by
  have h : node 54 C54 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r9 : PLift (NodeOK 54 C54 (3 ^ 9) 3 9) := by
  have h : node 54 C54 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r10 : PLift (NodeOK 54 C54 (3 ^ 10) 3 9) := by
  have h : node 54 C54 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r11 : PLift (NodeOK 54 C54 (3 ^ 11) 3 9) := by
  have h : node 54 C54 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r12 : PLift (NodeOK 54 C54 (3 ^ 12) 3 9) := by
  have h : node 54 C54 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r13 : PLift (NodeOK 54 C54 (3 ^ 13) 3 9) := by
  have h : node 54 C54 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r14 : PLift (NodeOK 54 C54 (3 ^ 14) 3 9) := by
  have h : node 54 C54 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r15 : PLift (NodeOK 54 C54 (3 ^ 15) 3 9) := by
  have h : node 54 C54 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r16 : PLift (NodeOK 54 C54 (3 ^ 16) 3 9) := by
  have h : node 54 C54 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r17 : PLift (NodeOK 54 C54 (3 ^ 17) 3 9) := by
  have h : node 54 C54 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r18 : PLift (NodeOK 54 C54 (3 ^ 18) 3 9) := by
  have h : node 54 C54 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r19 : PLift (NodeOK 54 C54 (3 ^ 19) 3 9) := by
  have h : node 54 C54 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r20 : PLift (NodeOK 54 C54 (3 ^ 20) 3 9) := by
  have h : node 54 C54 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e54r21 : PLift (NodeOK 54 C54 (3 ^ 21) 3 9) := by
  have h : node 54 C54 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 54 C54 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok54 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 54 → ∃ b ∈ C54, b ∣ n :=
  fin 54 C54 (fun a h1 h2 => by
    interval_cases a
    exacts [e54r1.down, e54r2.down, e54r3.down, e54r4.down, e54r5.down, e54r6.down, e54r7.down, e54r8.down, e54r9.down, e54r10.down, e54r11.down, e54r12.down, e54r13.down, e54r14.down, e54r15.down, e54r16.down, e54r17.down, e54r18.down, e54r19.down, e54r20.down, e54r21.down])

def C42 : List Nat := [39, 99, 105, 123, 135, 165, 225, 231, 261, 285, 345, 357, 555, 651, 765, 1023, 1275, 1311, 1449]

set_option maxHeartbeats 0 in
def e42n0 : PLift (Inv 3 4 3 → NodeOK 42 C42 3 3 9) := by
  have h0 : hd 42 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 42 C42 [] 3 4 9 11 AM 5 = true := by decide +kernel
  have c1 : rl 42 C42 [] 3 4 9 23 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 42 C42 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (range_join (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 3 4 3 9 5 11 hI c0)
      (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 3 4 3 9 11 23 hI c1))⟩

set_option maxHeartbeats 0 in
def e42n1 : PLift (Inv 27 40 3 → NodeOK 42 C42 27 3 9) := by
  have h0 : hd 42 27 40 3 9 5 31 = true := by decide +kernel
  have c0 : rl 42 C42 [] 27 40 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 42 C42 [] 27 40 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 42 C42 [] 27 40 9 31 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 42 C42 (by norm_num) 27 40 3 9 5 31 hI (by norm_num) h0
    (range_join (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 27 40 3 9 5 7 hI c0)
      (range_join (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 27 40 3 9 7 11 hI c1)
      (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 27 40 3 9 11 31 hI c2)))⟩

set_option maxHeartbeats 0 in
def e42n2 : PLift (Inv 81 121 3 → NodeOK 42 C42 81 3 9) := by
  have h0 : hd 42 81 121 3 9 5 35 = true := by decide +kernel
  have c0 : rl 42 C42 [] 81 121 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 42 C42 [] 81 121 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 42 C42 [] 81 121 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 42 C42 (by norm_num) 81 121 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 81 121 3 9 5 7 hI c0)
      (range_join (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 81 121 3 9 7 11 hI c1)
      (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 81 121 3 9 11 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e42n3 : PLift (Inv 243 364 3 → NodeOK 42 C42 243 3 9) := by
  have h0 : hd 42 243 364 3 9 5 35 = true := by decide +kernel
  have c0 : rl 42 C42 [] 243 364 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 42 C42 [] 243 364 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 42 C42 [] 243 364 9 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 42 C42 (by norm_num) 243 364 3 9 5 35 hI (by norm_num) h0
    (range_join (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 243 364 3 9 5 7 hI c0)
      (range_join (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 243 364 3 9 7 11 hI c1)
      (rlR 42 C42 (by norm_num) [] (xs_nil 42 C42) 243 364 3 9 11 35 hI c2)))⟩

set_option maxHeartbeats 0 in
def e42r1 : PLift (NodeOK 42 C42 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e42n0.down hI⟩

set_option maxHeartbeats 0 in
def e42r2 : PLift (NodeOK 42 C42 (3 ^ 2) 3 9) := by
  have h : node 42 C42 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r3 : PLift (NodeOK 42 C42 (3 ^ 3) 3 9) := by
  have hI := root_inv 3 40 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 3 = 27 by norm_num] at hI ⊢
  exact ⟨e42n1.down hI⟩

set_option maxHeartbeats 0 in
def e42r4 : PLift (NodeOK 42 C42 (3 ^ 4) 3 9) := by
  have hI := root_inv 4 121 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 4 = 81 by norm_num] at hI ⊢
  exact ⟨e42n2.down hI⟩

set_option maxHeartbeats 0 in
def e42r5 : PLift (NodeOK 42 C42 (3 ^ 5) 3 9) := by
  have hI := root_inv 5 364 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 5 = 243 by norm_num] at hI ⊢
  exact ⟨e42n3.down hI⟩

set_option maxHeartbeats 0 in
def e42r6 : PLift (NodeOK 42 C42 (3 ^ 6) 3 9) := by
  have h : node 42 C42 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r7 : PLift (NodeOK 42 C42 (3 ^ 7) 3 9) := by
  have h : node 42 C42 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r8 : PLift (NodeOK 42 C42 (3 ^ 8) 3 9) := by
  have h : node 42 C42 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r9 : PLift (NodeOK 42 C42 (3 ^ 9) 3 9) := by
  have h : node 42 C42 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r10 : PLift (NodeOK 42 C42 (3 ^ 10) 3 9) := by
  have h : node 42 C42 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r11 : PLift (NodeOK 42 C42 (3 ^ 11) 3 9) := by
  have h : node 42 C42 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r12 : PLift (NodeOK 42 C42 (3 ^ 12) 3 9) := by
  have h : node 42 C42 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r13 : PLift (NodeOK 42 C42 (3 ^ 13) 3 9) := by
  have h : node 42 C42 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r14 : PLift (NodeOK 42 C42 (3 ^ 14) 3 9) := by
  have h : node 42 C42 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r15 : PLift (NodeOK 42 C42 (3 ^ 15) 3 9) := by
  have h : node 42 C42 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r16 : PLift (NodeOK 42 C42 (3 ^ 16) 3 9) := by
  have h : node 42 C42 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r17 : PLift (NodeOK 42 C42 (3 ^ 17) 3 9) := by
  have h : node 42 C42 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r18 : PLift (NodeOK 42 C42 (3 ^ 18) 3 9) := by
  have h : node 42 C42 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r19 : PLift (NodeOK 42 C42 (3 ^ 19) 3 9) := by
  have h : node 42 C42 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r20 : PLift (NodeOK 42 C42 (3 ^ 20) 3 9) := by
  have h : node 42 C42 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e42r21 : PLift (NodeOK 42 C42 (3 ^ 21) 3 9) := by
  have h : node 42 C42 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 42 C42 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok42 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 42 → ∃ b ∈ C42, b ∣ n :=
  fin 42 C42 (fun a h1 h2 => by
    interval_cases a
    exacts [e42r1.down, e42r2.down, e42r3.down, e42r4.down, e42r5.down, e42r6.down, e42r7.down, e42r8.down, e42r9.down, e42r10.down, e42r11.down, e42r12.down, e42r13.down, e42r14.down, e42r15.down, e42r16.down, e42r17.down, e42r18.down, e42r19.down, e42r20.down, e42r21.down])

end W144

open ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1.H3 := by
  intro n hn ho h3 hc hf p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact W144.ok18 n hn ho h3 hc hf
  · exact W144.ok14 n hn ho h3 hc hf
  · exact W144.ok74 n hn ho h3 hc hf
  · exact W144.ok54 n hn ho h3 hc hf
  · exact W144.ok42 n hn ho h3 hc hf
