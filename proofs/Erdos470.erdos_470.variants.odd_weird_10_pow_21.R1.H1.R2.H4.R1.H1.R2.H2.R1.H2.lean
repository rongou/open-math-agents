import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1
import Mathlib

/-!
Piece H2 of the split by excess: E = 30, 70, 58, 46.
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


def C30 : List Nat := [27, 45, 63, 75, 87, 105, 153, 165, 399, 483, 627, 663]

set_option maxHeartbeats 0 in
def e30n0 : PLift (Inv 113591595 227082240 43 → NodeOK 30 C30 113591595 43 3) := by
  have h0 : hd 30 113591595 227082240 43 3 2251 6751 = true := by decide +kernel
  have c0 : rl 30 C30 [] 113591595 227082240 3 2473 AM 2251 = true := by decide +kernel
  have c1 : rl 30 C30 [] 113591595 227082240 3 2687 AM 2473 = true := by decide +kernel
  have c2 : rl 30 C30 [] 113591595 227082240 3 2693 AM 2687 = true := by decide +kernel
  have c3 : rl 30 C30 [] 113591595 227082240 3 2927 AM 2693 = true := by decide +kernel
  have c4 : rl 30 C30 [] 113591595 227082240 3 3011 AM 2927 = true := by decide +kernel
  have c5 : rl 30 C30 [] 113591595 227082240 3 3109 AM 3011 = true := by decide +kernel
  have c6 : rl 30 C30 [] 113591595 227082240 3 3359 AM 3109 = true := by decide +kernel
  have c7 : rl 30 C30 [] 113591595 227082240 3 3511 AM 3359 = true := by decide +kernel
  have c8 : rl 30 C30 [] 113591595 227082240 3 3701 AM 3511 = true := by decide +kernel
  have c9 : rl 30 C30 [] 113591595 227082240 3 4999 AM 3701 = true := by decide +kernel
  have c10 : rl 30 C30 [] 113591595 227082240 3 6751 AM 4999 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 113591595 227082240 43 3 2251 6751 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 2251 2473 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 2473 2687 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 2687 2693 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 2693 2927 hI c3)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 2927 3011 hI c4)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 3011 3109 hI c5)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 3109 3359 hI c6)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 3359 3511 hI c7)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 3511 3701 hI c8)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 3701 4999 hI c9)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 113591595 227082240 43 3 4999 6751 hI c10)))))))))))⟩

set_option maxHeartbeats 0 in
def e30n1 : PLift (Inv 52270625355 104540405760 421 → NodeOK 30 C30 52270625355 421 2) := by
  have h0 : hd 30 52270625355 104540405760 421 2 123725 138317 = true := by decide +kernel
  have c0 : rl 30 C30 [] 52270625355 104540405760 2 133409 AM 123725 = true := by decide +kernel
  have c1 : rl 30 C30 [] 52270625355 104540405760 2 138317 AM 133409 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 52270625355 104540405760 421 2 123725 138317 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 52270625355 104540405760 421 2 123725 133409 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 52270625355 104540405760 421 2 133409 138317 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n2 : PLift (Inv 53512207905 107017666560 431 → NodeOK 30 C30 53512207905 431 2) := by
  have h0 : hd 30 53512207905 107017666560 431 2 15857 31715 = true := by decide +kernel
  have c0 : rl 30 C30 [] 53512207905 107017666560 2 25819 AM 15857 = true := by decide +kernel
  have c1 : rl 30 C30 [] 53512207905 107017666560 2 31715 AM 25819 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 53512207905 107017666560 431 2 15857 31715 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 53512207905 107017666560 431 2 15857 25819 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 53512207905 107017666560 431 2 25819 31715 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n3 : PLift (Inv 124158255 247726080 47 → NodeOK 30 C30 124158255 47 3) := by
  have h0 : hd 30 124158255 247726080 47 3 421 1261 = true := by decide +kernel
  have c0 : rl 30 C30 [(52270625355, 104540405760, 421, 2), (53512207905, 107017666560, 431, 2)] 124158255 247726080 3 443 AM 421 = true := by decide +kernel
  have c1 : rl 30 C30 [] 124158255 247726080 3 449 AM 443 = true := by decide +kernel
  have c2 : rl 30 C30 [] 124158255 247726080 3 457 AM 449 = true := by decide +kernel
  have c3 : rl 30 C30 [] 124158255 247726080 3 461 AM 457 = true := by decide +kernel
  have c4 : rl 30 C30 [] 124158255 247726080 3 479 AM 461 = true := by decide +kernel
  have c5 : rl 30 C30 [] 124158255 247726080 3 499 AM 479 = true := by decide +kernel
  have c6 : rl 30 C30 [] 124158255 247726080 3 521 AM 499 = true := by decide +kernel
  have c7 : rl 30 C30 [] 124158255 247726080 3 577 AM 521 = true := by decide +kernel
  have c8 : rl 30 C30 [] 124158255 247726080 3 601 AM 577 = true := by decide +kernel
  have c9 : rl 30 C30 [] 124158255 247726080 3 643 AM 601 = true := by decide +kernel
  have c10 : rl 30 C30 [] 124158255 247726080 3 677 AM 643 = true := by decide +kernel
  have c11 : rl 30 C30 [] 124158255 247726080 3 757 AM 677 = true := by decide +kernel
  have c12 : rl 30 C30 [] 124158255 247726080 3 839 AM 757 = true := by decide +kernel
  have c13 : rl 30 C30 [] 124158255 247726080 3 1123 AM 839 = true := by decide +kernel
  have c14 : rl 30 C30 [] 124158255 247726080 3 1261 AM 1123 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 124158255 247726080 47 3 421 1261 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(52270625355, 104540405760, 421, 2), (53512207905, 107017666560, 431, 2)] (xs_cons e30n1.down (xs_cons e30n2.down (xs_nil 30 C30))) 124158255 247726080 47 3 421 443 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 443 449 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 449 457 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 457 461 hI c3)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 461 479 hI c4)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 479 499 hI c5)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 499 521 hI c6)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 521 577 hI c7)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 577 601 hI c8)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 601 643 hI c9)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 643 677 hI c10)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 677 757 hI c11)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 757 839 hI c12)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 839 1123 hI c13)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 124158255 247726080 47 3 1123 1261 hI c14)))))))))))))))⟩

set_option maxHeartbeats 0 in
def e30n4 : PLift (Inv 140008245 278691840 53 → NodeOK 30 C30 140008245 53 3) := by
  have h0 : hd 30 140008245 278691840 53 3 211 635 = true := by decide +kernel
  have c0 : rl 30 C30 [] 140008245 278691840 3 251 AM 211 = true := by decide +kernel
  have c1 : rl 30 C30 [] 140008245 278691840 3 277 AM 251 = true := by decide +kernel
  have c2 : rl 30 C30 [] 140008245 278691840 3 347 AM 277 = true := by decide +kernel
  have c3 : rl 30 C30 [] 140008245 278691840 3 431 AM 347 = true := by decide +kernel
  have c4 : rl 30 C30 [] 140008245 278691840 3 635 AM 431 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 140008245 278691840 53 3 211 635 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 140008245 278691840 53 3 211 251 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 140008245 278691840 53 3 251 277 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 140008245 278691840 53 3 277 347 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 140008245 278691840 53 3 347 431 hI c3)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 140008245 278691840 53 3 431 635 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e30n5 : PLift (Inv 155858235 309657600 59 → NodeOK 30 C30 155858235 59 3) := by
  have h0 : hd 30 155858235 309657600 59 3 151 455 = true := by decide +kernel
  have c0 : rl 30 C30 [] 155858235 309657600 3 173 AM 151 = true := by decide +kernel
  have c1 : rl 30 C30 [] 155858235 309657600 3 223 AM 173 = true := by decide +kernel
  have c2 : rl 30 C30 [] 155858235 309657600 3 317 AM 223 = true := by decide +kernel
  have c3 : rl 30 C30 [] 155858235 309657600 3 455 AM 317 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 155858235 309657600 59 3 151 455 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 155858235 309657600 59 3 151 173 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 155858235 309657600 59 3 173 223 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 155858235 309657600 59 3 223 317 hI c2)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 155858235 309657600 59 3 317 455 hI c3))))⟩

set_option maxHeartbeats 0 in
def e30n6 : PLift (Inv 176991555 350945280 67 → NodeOK 30 C30 176991555 67 3) := by
  have h0 : hd 30 176991555 350945280 67 3 119 349 = true := by decide +kernel
  have c0 : rl 30 C30 [] 176991555 350945280 3 191 AM 119 = true := by decide +kernel
  have c1 : rl 30 C30 [] 176991555 350945280 3 349 AM 191 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 176991555 350945280 67 3 119 349 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 176991555 350945280 67 3 119 191 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 176991555 350945280 67 3 191 349 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n7 : PLift (Inv 187558215 371589120 71 → NodeOK 30 C30 187558215 71 3) := by
  have h0 : hd 30 187558215 371589120 71 3 107 319 = true := by decide +kernel
  have c0 : rl 30 C30 [] 187558215 371589120 3 109 AM 107 = true := by decide +kernel
  have c1 : rl 30 C30 [] 187558215 371589120 3 179 AM 109 = true := by decide +kernel
  have c2 : rl 30 C30 [] 187558215 371589120 3 319 AM 179 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 187558215 371589120 71 3 107 319 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 187558215 371589120 71 3 107 109 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 187558215 371589120 71 3 109 179 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 187558215 371589120 71 3 179 319 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n8 : PLift (Inv 192841545 381911040 73 → NodeOK 30 C30 192841545 73 3) := by
  have h0 : hd 30 192841545 381911040 73 3 103 307 = true := by decide +kernel
  have c0 : rl 30 C30 [] 192841545 381911040 3 167 AM 103 = true := by decide +kernel
  have c1 : rl 30 C30 [] 192841545 381911040 3 307 AM 167 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 192841545 381911040 73 3 103 307 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 192841545 381911040 73 3 103 167 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 192841545 381911040 73 3 167 307 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n9 : PLift (Inv 208691535 412876800 79 → NodeOK 30 C30 208691535 79 3) := by
  have h0 : hd 30 208691535 412876800 79 3 95 277 = true := by decide +kernel
  have c0 : rl 30 C30 [] 208691535 412876800 3 167 AM 95 = true := by decide +kernel
  have c1 : rl 30 C30 [] 208691535 412876800 3 277 AM 167 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 208691535 412876800 79 3 95 277 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 208691535 412876800 79 3 95 167 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 208691535 412876800 79 3 167 277 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n10 : PLift (Inv 219258195 433520640 83 → NodeOK 30 C30 219258195 83 3) := by
  have h0 : hd 30 219258195 433520640 83 3 89 263 = true := by decide +kernel
  have c0 : rl 30 C30 [] 219258195 433520640 3 149 AM 89 = true := by decide +kernel
  have c1 : rl 30 C30 [] 219258195 433520640 3 263 AM 149 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 219258195 433520640 83 3 89 263 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 219258195 433520640 83 3 89 149 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 219258195 433520640 83 3 149 263 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n11 : PLift (Inv 2641665 5160960 31 → NodeOK 30 C30 2641665 31 4) := by
  have h0 : hd 30 2641665 5160960 31 4 43 173 = true := by decide +kernel
  have c0 : rl 30 C30 [(113591595, 227082240, 43, 3), (124158255, 247726080, 47, 3), (140008245, 278691840, 53, 3), (155858235, 309657600, 59, 3), (176991555, 350945280, 67, 3), (187558215, 371589120, 71, 3), (192841545, 381911040, 73, 3), (208691535, 412876800, 79, 3), (219258195, 433520640, 83, 3)] 2641665 5160960 4 89 AM 43 = true := by decide +kernel
  have c1 : rl 30 C30 [] 2641665 5160960 4 97 AM 89 = true := by decide +kernel
  have c2 : rl 30 C30 [] 2641665 5160960 4 101 AM 97 = true := by decide +kernel
  have c3 : rl 30 C30 [] 2641665 5160960 4 109 AM 101 = true := by decide +kernel
  have c4 : rl 30 C30 [] 2641665 5160960 4 173 AM 109 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 2641665 5160960 31 4 43 173 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(113591595, 227082240, 43, 3), (124158255, 247726080, 47, 3), (140008245, 278691840, 53, 3), (155858235, 309657600, 59, 3), (176991555, 350945280, 67, 3), (187558215, 371589120, 71, 3), (192841545, 381911040, 73, 3), (208691535, 412876800, 79, 3), (219258195, 433520640, 83, 3)] (xs_cons e30n0.down (xs_cons e30n3.down (xs_cons e30n4.down (xs_cons e30n5.down (xs_cons e30n6.down (xs_cons e30n7.down (xs_cons e30n8.down (xs_cons e30n9.down (xs_cons e30n10.down (xs_nil 30 C30)))))))))) 2641665 5160960 31 4 43 89 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 2641665 5160960 31 4 89 97 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 2641665 5160960 31 4 97 101 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 2641665 5160960 31 4 101 109 hI c3)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 2641665 5160960 31 4 109 173 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e30n12 : PLift (Inv 150234045 298045440 43 → NodeOK 30 C30 150234045 43 3) := by
  have h0 : hd 30 150234045 298045440 43 3 125 373 = true := by decide +kernel
  have c0 : rl 30 C30 [] 150234045 298045440 3 149 AM 125 = true := by decide +kernel
  have c1 : rl 30 C30 [] 150234045 298045440 3 251 AM 149 = true := by decide +kernel
  have c2 : rl 30 C30 [] 150234045 298045440 3 373 AM 251 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 150234045 298045440 43 3 125 373 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 150234045 298045440 43 3 125 149 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 150234045 298045440 43 3 149 251 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 150234045 298045440 43 3 251 373 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n13 : PLift (Inv 164209305 325140480 47 → NodeOK 30 C30 164209305 47 3) := by
  have h0 : hd 30 164209305 325140480 47 3 101 301 = true := by decide +kernel
  have c0 : rl 30 C30 [] 164209305 325140480 3 127 AM 101 = true := by decide +kernel
  have c1 : rl 30 C30 [] 164209305 325140480 3 283 AM 127 = true := by decide +kernel
  have c2 : rl 30 C30 [] 164209305 325140480 3 301 AM 283 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 164209305 325140480 47 3 101 301 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 164209305 325140480 47 3 101 127 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 164209305 325140480 47 3 127 283 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 164209305 325140480 47 3 283 301 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n14 : PLift (Inv 185172195 365783040 53 → NodeOK 30 C30 185172195 53 3) := by
  have h0 : hd 30 185172195 365783040 53 3 83 245 = true := by decide +kernel
  have c0 : rl 30 C30 [] 185172195 365783040 3 149 AM 83 = true := by decide +kernel
  have c1 : rl 30 C30 [] 185172195 365783040 3 245 AM 149 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 185172195 365783040 53 3 83 245 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 185172195 365783040 53 3 83 149 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 185172195 365783040 53 3 149 245 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n15 : PLift (Inv 206135085 406425600 59 → NodeOK 30 C30 206135085 59 3) := by
  have h0 : hd 30 206135085 406425600 59 3 71 211 = true := by decide +kernel
  have c0 : rl 30 C30 [] 206135085 406425600 3 101 AM 71 = true := by decide +kernel
  have c1 : rl 30 C30 [] 206135085 406425600 3 211 AM 101 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 206135085 406425600 59 3 71 211 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 206135085 406425600 59 3 71 101 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 206135085 406425600 59 3 101 211 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n16 : PLift (Inv 14279221905 28558172160 67 → NodeOK 30 C30 14279221905 67 2) := by
  have h0 : hd 30 14279221905 28558172160 67 2 105131 210259 = true := by decide +kernel
  have c0 : rl 30 C30 [] 14279221905 28558172160 2 114763 AM 105131 = true := by decide +kernel
  have c1 : rl 30 C30 [] 14279221905 28558172160 2 124319 AM 114763 = true := by decide +kernel
  have c2 : rl 30 C30 [] 14279221905 28558172160 2 134023 AM 124319 = true := by decide +kernel
  have c3 : rl 30 C30 [] 14279221905 28558172160 2 143705 AM 134023 = true := by decide +kernel
  have c4 : rl 30 C30 [] 14279221905 28558172160 2 153491 AM 143705 = true := by decide +kernel
  have c5 : rl 30 C30 [] 14279221905 28558172160 2 163349 AM 153491 = true := by decide +kernel
  have c6 : rl 30 C30 [] 14279221905 28558172160 2 173291 AM 163349 = true := by decide +kernel
  have c7 : rl 30 C30 [] 14279221905 28558172160 2 183307 AM 173291 = true := by decide +kernel
  have c8 : rl 30 C30 [] 14279221905 28558172160 2 193279 AM 183307 = true := by decide +kernel
  have c9 : rl 30 C30 [] 14279221905 28558172160 2 203423 AM 193279 = true := by decide +kernel
  have c10 : rl 30 C30 [] 14279221905 28558172160 2 210259 AM 203423 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 14279221905 28558172160 67 2 105131 210259 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 105131 114763 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 114763 124319 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 124319 134023 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 134023 143705 hI c3)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 143705 153491 hI c4)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 153491 163349 hI c5)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 163349 173291 hI c6)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 173291 183307 hI c7)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 183307 193279 hI c8)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 193279 203423 hI c9)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14279221905 28558172160 67 2 203423 210259 hI c10)))))))))))⟩

set_option maxHeartbeats 0 in
def e30n17 : PLift (Inv 213122715 419973120 61 → NodeOK 30 C30 213122715 61 3) := by
  have h0 : hd 30 213122715 419973120 61 3 67 203 = true := by decide +kernel
  have c0 : rl 30 C30 [(14279221905, 28558172160, 67, 2)] 213122715 419973120 3 179 AM 67 = true := by decide +kernel
  have c1 : rl 30 C30 [] 213122715 419973120 3 203 AM 179 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 213122715 419973120 61 3 67 203 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(14279221905, 28558172160, 67, 2)] (xs_cons e30n16.down (xs_nil 30 C30)) 213122715 419973120 61 3 67 179 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 213122715 419973120 61 3 179 203 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n18 : PLift (Inv 3493815 6773760 41 → NodeOK 30 C30 3493815 41 4) := by
  have h0 : hd 30 3493815 6773760 41 4 43 131 = true := by decide +kernel
  have c0 : rl 30 C30 [(150234045, 298045440, 43, 3), (164209305, 325140480, 47, 3), (185172195, 365783040, 53, 3), (206135085, 406425600, 59, 3), (213122715, 419973120, 61, 3)] 3493815 6773760 4 71 AM 43 = true := by decide +kernel
  have c1 : rl 30 C30 [] 3493815 6773760 4 79 AM 71 = true := by decide +kernel
  have c2 : rl 30 C30 [] 3493815 6773760 4 131 AM 79 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 3493815 6773760 41 4 43 131 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(150234045, 298045440, 43, 3), (164209305, 325140480, 47, 3), (185172195, 365783040, 53, 3), (206135085, 406425600, 59, 3), (213122715, 419973120, 61, 3)] (xs_cons e30n12.down (xs_cons e30n13.down (xs_cons e30n14.down (xs_cons e30n15.down (xs_cons e30n17.down (xs_nil 30 C30)))))) 3493815 6773760 41 4 43 71 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3493815 6773760 41 4 71 79 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3493815 6773760 41 4 79 131 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n19 : PLift (Inv 172219515 340623360 47 → NodeOK 30 C30 172219515 47 3) := by
  have h0 : hd 30 172219515 340623360 47 3 91 271 = true := by decide +kernel
  have c0 : rl 30 C30 [] 172219515 340623360 3 179 AM 91 = true := by decide +kernel
  have c1 : rl 30 C30 [] 172219515 340623360 3 271 AM 179 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 172219515 340623360 47 3 91 271 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 172219515 340623360 47 3 91 179 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 172219515 340623360 47 3 179 271 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n20 : PLift (Inv 194204985 383201280 53 → NodeOK 30 C30 194204985 53 3) := by
  have h0 : hd 30 194204985 383201280 53 3 77 223 = true := by decide +kernel
  have c0 : rl 30 C30 [] 194204985 383201280 3 197 AM 77 = true := by decide +kernel
  have c1 : rl 30 C30 [] 194204985 383201280 3 223 AM 197 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 194204985 383201280 53 3 77 223 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 194204985 383201280 53 3 77 197 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 194204985 383201280 53 3 197 223 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n21 : PLift (Inv 216190455 425779200 59 → NodeOK 30 C30 216190455 59 3) := by
  have h0 : hd 30 216190455 425779200 59 3 65 197 = true := by decide +kernel
  have c0 : rl 30 C30 [] 216190455 425779200 3 139 AM 65 = true := by decide +kernel
  have c1 : rl 30 C30 [] 216190455 425779200 3 197 AM 139 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 216190455 425779200 59 3 65 197 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 216190455 425779200 59 3 65 139 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 216190455 425779200 59 3 139 197 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n22 : PLift (Inv 3664245 7096320 43 → NodeOK 30 C30 3664245 43 4) := by
  have h0 : hd 30 3664245 7096320 43 4 47 125 = true := by decide +kernel
  have c0 : rl 30 C30 [(172219515, 340623360, 47, 3), (194204985, 383201280, 53, 3), (216190455, 425779200, 59, 3)] 3664245 7096320 4 61 AM 47 = true := by decide +kernel
  have c1 : rl 30 C30 [] 3664245 7096320 4 67 AM 61 = true := by decide +kernel
  have c2 : rl 30 C30 [] 3664245 7096320 4 71 AM 67 = true := by decide +kernel
  have c3 : rl 30 C30 [] 3664245 7096320 4 79 AM 71 = true := by decide +kernel
  have c4 : rl 30 C30 [] 3664245 7096320 4 125 AM 79 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 3664245 7096320 43 4 47 125 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(172219515, 340623360, 47, 3), (194204985, 383201280, 53, 3), (216190455, 425779200, 59, 3)] (xs_cons e30n19.down (xs_cons e30n20.down (xs_cons e30n21.down (xs_nil 30 C30)))) 3664245 7096320 43 4 47 61 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3664245 7096320 43 4 61 67 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3664245 7096320 43 4 67 71 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3664245 7096320 43 4 71 79 hI c3)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3664245 7096320 43 4 79 125 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e30n23 : PLift (Inv 212270565 418037760 53 → NodeOK 30 C30 212270565 53 3) := by
  have h0 : hd 30 212270565 418037760 53 3 65 197 = true := by decide +kernel
  have c0 : rl 30 C30 [] 212270565 418037760 3 149 AM 65 = true := by decide +kernel
  have c1 : rl 30 C30 [] 212270565 418037760 3 197 AM 149 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 212270565 418037760 53 3 65 197 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 212270565 418037760 53 3 65 149 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 212270565 418037760 53 3 149 197 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n24 : PLift (Inv 4005105 7741440 47 → NodeOK 30 C30 4005105 47 4) := by
  have h0 : hd 30 4005105 7741440 47 4 49 119 = true := by decide +kernel
  have c0 : rl 30 C30 [(212270565, 418037760, 53, 3)] 4005105 7741440 4 61 AM 49 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4005105 7741440 4 67 AM 61 = true := by decide +kernel
  have c2 : rl 30 C30 [] 4005105 7741440 4 73 AM 67 = true := by decide +kernel
  have c3 : rl 30 C30 [] 4005105 7741440 4 119 AM 73 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4005105 7741440 47 4 49 119 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(212270565, 418037760, 53, 3)] (xs_cons e30n23.down (xs_nil 30 C30)) 4005105 7741440 47 4 49 61 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4005105 7741440 47 4 61 67 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4005105 7741440 47 4 67 73 hI c2)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4005105 7741440 47 4 73 119 hI c3))))⟩

set_option maxHeartbeats 0 in
def e30n25 : PLift (Inv 4516395 8709120 53 → NodeOK 30 C30 4516395 53 4) := by
  have h0 : hd 30 4516395 8709120 53 4 55 113 = true := by decide +kernel
  have c0 : rl 30 C30 [] 4516395 8709120 4 67 AM 55 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4516395 8709120 4 97 AM 67 = true := by decide +kernel
  have c2 : rl 30 C30 [] 4516395 8709120 4 113 AM 97 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4516395 8709120 53 4 55 113 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4516395 8709120 53 4 55 67 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4516395 8709120 53 4 67 97 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4516395 8709120 53 4 97 113 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n26 : PLift (Inv 5027685 9676800 59 → NodeOK 30 C30 5027685 59 4) := by
  have h0 : hd 30 5027685 9676800 59 4 61 107 = true := by decide +kernel
  have c0 : rl 30 C30 [] 5027685 9676800 4 83 AM 61 = true := by decide +kernel
  have c1 : rl 30 C30 [] 5027685 9676800 4 107 AM 83 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 5027685 9676800 59 4 61 107 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 5027685 9676800 59 4 61 83 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 5027685 9676800 59 4 83 107 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n27 : PLift (Inv 85215 161280 23 → NodeOK 30 C30 85215 23 5) := by
  have h0 : hd 30 85215 161280 23 5 25 95 = true := by decide +kernel
  have c0 : rl 30 C30 [(2641665, 5160960, 31, 4)] 85215 161280 5 37 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 85215 161280 5 41 AM 37 = true := by decide +kernel
  have c2 : rl 30 C30 [(3493815, 6773760, 41, 4), (3664245, 7096320, 43, 4)] 85215 161280 5 47 AM 41 = true := by decide +kernel
  have c3 : rl 30 C30 [(4005105, 7741440, 47, 4), (4516395, 8709120, 53, 4), (5027685, 9676800, 59, 4)] 85215 161280 5 61 AM 47 = true := by decide +kernel
  have c4 : rl 30 C30 [] 85215 161280 5 67 AM 61 = true := by decide +kernel
  have c5 : rl 30 C30 [] 85215 161280 5 95 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 85215 161280 23 5 25 95 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(2641665, 5160960, 31, 4)] (xs_cons e30n11.down (xs_nil 30 C30)) 85215 161280 23 5 25 37 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 85215 161280 23 5 37 41 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [(3493815, 6773760, 41, 4), (3664245, 7096320, 43, 4)] (xs_cons e30n18.down (xs_cons e30n22.down (xs_nil 30 C30))) 85215 161280 23 5 41 47 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [(4005105, 7741440, 47, 4), (4516395, 8709120, 53, 4), (5027685, 9676800, 59, 4)] (xs_cons e30n24.down (xs_cons e30n25.down (xs_cons e30n26.down (xs_nil 30 C30)))) 85215 161280 23 5 47 61 hI c3)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 85215 161280 23 5 61 67 hI c4)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 85215 161280 23 5 67 95 hI c5))))))⟩

set_option maxHeartbeats 0 in
def e30n28 : PLift (Inv 60758295 118917120 31 → NodeOK 30 C30 60758295 31 4) := by
  have h0 : hd 30 60758295 118917120 31 4 47 187 = true := by decide +kernel
  have c0 : rl 30 C30 [] 60758295 118917120 4 127 AM 47 = true := by decide +kernel
  have c1 : rl 30 C30 [] 60758295 118917120 4 187 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 60758295 118917120 31 4 47 187 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 60758295 118917120 31 4 47 127 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 60758295 118917120 31 4 127 187 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n29 : PLift (Inv 1959945 3716160 23 → NodeOK 30 C30 1959945 23 5) := by
  have h0 : hd 30 1959945 3716160 23 5 25 95 = true := by decide +kernel
  have c0 : rl 30 C30 [(60758295, 118917120, 31, 4)] 1959945 3716160 5 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 1959945 3716160 5 43 AM 41 = true := by decide +kernel
  have c2 : rl 30 C30 [] 1959945 3716160 5 53 AM 43 = true := by decide +kernel
  have c3 : rl 30 C30 [] 1959945 3716160 5 95 AM 53 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1959945 3716160 23 5 25 95 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(60758295, 118917120, 31, 4)] (xs_cons e30n28.down (xs_nil 30 C30)) 1959945 3716160 23 5 25 41 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1959945 3716160 23 5 41 43 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1959945 3716160 23 5 43 53 hI c2)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1959945 3716160 23 5 53 95 hI c3))))⟩

set_option maxHeartbeats 0 in
def e30n30 : PLift (Inv 202489365 397393920 43 → NodeOK 30 C30 202489365 43 3) := by
  have h0 : hd 30 202489365 397393920 43 3 53 161 = true := by decide +kernel
  have c0 : rl 30 C30 [] 202489365 397393920 3 127 AM 53 = true := by decide +kernel
  have c1 : rl 30 C30 [] 202489365 397393920 3 161 AM 127 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 202489365 397393920 43 3 53 161 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 202489365 397393920 43 3 53 127 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 202489365 397393920 43 3 127 161 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n31 : PLift (Inv 4709055 9031680 41 → NodeOK 30 C30 4709055 41 4) := by
  have h0 : hd 30 4709055 9031680 41 4 43 97 = true := by decide +kernel
  have c0 : rl 30 C30 [(202489365, 397393920, 43, 3)] 4709055 9031680 4 59 AM 43 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4709055 9031680 4 97 AM 59 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4709055 9031680 41 4 43 97 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(202489365, 397393920, 43, 3)] (xs_cons e30n30.down (xs_nil 30 C30)) 4709055 9031680 41 4 43 59 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4709055 9031680 41 4 59 97 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n32 : PLift (Inv 4938765 9461760 43 → NodeOK 30 C30 4938765 43 4) := by
  have h0 : hd 30 4938765 9461760 43 4 47 95 = true := by decide +kernel
  have c0 : rl 30 C30 [] 4938765 9461760 4 59 AM 47 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4938765 9461760 4 95 AM 59 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4938765 9461760 43 4 47 95 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4938765 9461760 43 4 47 59 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4938765 9461760 43 4 59 95 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n33 : PLift (Inv 114855 215040 31 → NodeOK 30 C30 114855 31 5) := by
  have h0 : hd 30 114855 215040 31 5 35 77 = true := by decide +kernel
  have c0 : rl 30 C30 [(4709055, 9031680, 41, 4), (4938765, 9461760, 43, 4)] 114855 215040 5 47 AM 35 = true := by decide +kernel
  have c1 : rl 30 C30 [] 114855 215040 5 53 AM 47 = true := by decide +kernel
  have c2 : rl 30 C30 [] 114855 215040 5 77 AM 53 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 114855 215040 31 5 35 77 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(4709055, 9031680, 41, 4), (4938765, 9461760, 43, 4)] (xs_cons e30n31.down (xs_cons e30n32.down (xs_nil 30 C30))) 114855 215040 31 5 35 47 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 114855 215040 31 5 47 53 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 114855 215040 31 5 53 77 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n34 : PLift (Inv 151905 282240 41 → NodeOK 30 C30 151905 41 5) := by
  have h0 : hd 30 151905 282240 41 5 43 71 = true := by decide +kernel
  have c0 : rl 30 C30 [] 151905 282240 5 47 AM 43 = true := by decide +kernel
  have c1 : rl 30 C30 [] 151905 282240 5 71 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 151905 282240 41 5 43 71 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 151905 282240 41 5 43 47 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 151905 282240 41 5 47 71 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n35 : PLift (Inv 3705 6720 19 → NodeOK 30 C30 3705 19 6) := by
  have h0 : hd 30 3705 6720 19 6 23 65 = true := by decide +kernel
  have c0 : rl 30 C30 [(85215, 161280, 23, 5), (1959945, 3716160, 23, 5)] 3705 6720 6 25 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [(114855, 215040, 31, 5)] 3705 6720 6 37 AM 25 = true := by decide +kernel
  have c2 : rl 30 C30 [(151905, 282240, 41, 5)] 3705 6720 6 43 AM 37 = true := by decide +kernel
  have c3 : rl 30 C30 [] 3705 6720 6 65 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 3705 6720 19 6 23 65 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(85215, 161280, 23, 5), (1959945, 3716160, 23, 5)] (xs_cons e30n27.down (xs_cons e30n29.down (xs_nil 30 C30))) 3705 6720 19 6 23 25 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [(114855, 215040, 31, 5)] (xs_cons e30n33.down (xs_nil 30 C30)) 3705 6720 19 6 25 37 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [(151905, 282240, 41, 5)] (xs_cons e30n34.down (xs_nil 30 C30)) 3705 6720 19 6 37 43 hI c2)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3705 6720 19 6 43 65 hI c3))))⟩

set_option maxHeartbeats 0 in
def e30n36 : PLift (Inv 1619085 3072384 23 → NodeOK 30 C30 1619085 23 5) := by
  have h0 : hd 30 1619085 3072384 23 5 25 97 = true := by decide +kernel
  have c0 : rl 30 C30 [] 1619085 3072384 5 31 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 1619085 3072384 5 35 AM 31 = true := by decide +kernel
  have c2 : rl 30 C30 [] 1619085 3072384 5 43 AM 35 = true := by decide +kernel
  have c3 : rl 30 C30 [] 1619085 3072384 5 47 AM 43 = true := by decide +kernel
  have c4 : rl 30 C30 [] 1619085 3072384 5 67 AM 47 = true := by decide +kernel
  have c5 : rl 30 C30 [] 1619085 3072384 5 97 AM 67 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1619085 3072384 23 5 25 97 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1619085 3072384 23 5 25 31 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1619085 3072384 23 5 31 35 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1619085 3072384 23 5 35 43 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1619085 3072384 23 5 43 47 hI c3)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1619085 3072384 23 5 47 67 hI c4)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1619085 3072384 23 5 67 97 hI c5))))))⟩

set_option maxHeartbeats 0 in
def e30n37 : PLift (Inv 70395 128016 19 → NodeOK 30 C30 70395 19 6) := by
  have h0 : hd 30 70395 128016 19 6 23 65 = true := by decide +kernel
  have c0 : rl 30 C30 [(1619085, 3072384, 23, 5)] 70395 128016 6 31 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 70395 128016 6 37 AM 31 = true := by decide +kernel
  have c2 : rl 30 C30 [] 70395 128016 6 65 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 70395 128016 19 6 23 65 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(1619085, 3072384, 23, 5)] (xs_cons e30n36.down (xs_nil 30 C30)) 70395 128016 19 6 23 31 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 70395 128016 19 6 31 37 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 70395 128016 19 6 37 65 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n38 : PLift (Inv 30762615 58383360 23 → NodeOK 30 C30 30762615 23 5) := by
  have h0 : hd 30 30762615 58383360 23 5 25 97 = true := by decide +kernel
  have c0 : rl 30 C30 [] 30762615 58383360 5 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 30762615 58383360 5 59 AM 41 = true := by decide +kernel
  have c2 : rl 30 C30 [] 30762615 58383360 5 97 AM 59 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 30762615 58383360 23 5 25 97 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 30762615 58383360 23 5 25 41 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 30762615 58383360 23 5 41 59 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 30762615 58383360 23 5 59 97 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n39 : PLift (Inv 1337505 2432640 19 → NodeOK 30 C30 1337505 19 6) := by
  have h0 : hd 30 1337505 2432640 19 6 23 65 = true := by decide +kernel
  have c0 : rl 30 C30 [(30762615, 58383360, 23, 5)] 1337505 2432640 6 65 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1337505 2432640 19 6 23 65 hI (by norm_num) h0
    (rlR 30 C30 (by norm_num) [(30762615, 58383360, 23, 5)] (xs_cons e30n38.down (xs_nil 30 C30)) 1337505 2432640 19 6 23 65 hI c0)⟩

set_option maxHeartbeats 0 in
def e30n40 : PLift (Inv 5144295 9805824 37 → NodeOK 30 C30 5144295 37 4) := by
  have h0 : hd 30 5144295 9805824 37 4 41 85 = true := by decide +kernel
  have c0 : rl 30 C30 [] 5144295 9805824 4 47 AM 41 = true := by decide +kernel
  have c1 : rl 30 C30 [] 5144295 9805824 4 85 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 5144295 9805824 37 4 41 85 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 5144295 9805824 37 4 41 47 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 5144295 9805824 37 4 47 85 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n41 : PLift (Inv 139035 258048 31 → NodeOK 30 C30 139035 31 5) := by
  have h0 : hd 30 139035 258048 31 5 35 71 = true := by decide +kernel
  have c0 : rl 30 C30 [(5144295, 9805824, 37, 4)] 139035 258048 5 41 AM 35 = true := by decide +kernel
  have c1 : rl 30 C30 [] 139035 258048 5 43 AM 41 = true := by decide +kernel
  have c2 : rl 30 C30 [] 139035 258048 5 71 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 139035 258048 31 5 35 71 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(5144295, 9805824, 37, 4)] (xs_cons e30n40.down (xs_nil 30 C30)) 139035 258048 31 5 35 41 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 139035 258048 31 5 41 43 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 139035 258048 31 5 43 71 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n42 : PLift (Inv 165945 306432 37 → NodeOK 30 C30 165945 37 5) := by
  have h0 : hd 30 165945 306432 37 5 41 65 = true := by decide +kernel
  have c0 : rl 30 C30 [] 165945 306432 5 53 AM 41 = true := by decide +kernel
  have c1 : rl 30 C30 [] 165945 306432 5 65 AM 53 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 165945 306432 37 5 41 65 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 165945 306432 37 5 41 53 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 165945 306432 37 5 53 65 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n43 : PLift (Inv 4485 8064 23 → NodeOK 30 C30 4485 23 6) := by
  have h0 : hd 30 4485 8064 23 6 25 59 = true := by decide +kernel
  have c0 : rl 30 C30 [(139035, 258048, 31, 5), (165945, 306432, 37, 5)] 4485 8064 6 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4485 8064 6 59 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4485 8064 23 6 25 59 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(139035, 258048, 31, 5), (165945, 306432, 37, 5)] (xs_cons e30n41.down (xs_cons e30n42.down (xs_nil 30 C30))) 4485 8064 23 6 25 41 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4485 8064 23 6 41 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n44 : PLift (Inv 103155 185808 23 → NodeOK 30 C30 103155 23 6) := by
  have h0 : hd 30 103155 185808 23 6 25 59 = true := by decide +kernel
  have c0 : rl 30 C30 [] 103155 185808 6 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 103155 185808 6 59 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 103155 185808 23 6 25 59 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 103155 185808 23 6 25 41 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 103155 185808 23 6 41 59 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n45 : PLift (Inv 195 336 13 → NodeOK 30 C30 195 13 7) := by
  have h0 : hd 30 195 336 13 7 17 49 = true := by decide +kernel
  have c0 : rl 30 C30 [(3705, 6720, 19, 6), (70395, 128016, 19, 6), (1337505, 2432640, 19, 6), (4485, 8064, 23, 6), (103155, 185808, 23, 6)] 195 336 7 31 AM 17 = true := by decide +kernel
  have c1 : rl 30 C30 [] 195 336 7 49 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 195 336 13 7 17 49 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(3705, 6720, 19, 6), (70395, 128016, 19, 6), (1337505, 2432640, 19, 6), (4485, 8064, 23, 6), (103155, 185808, 23, 6)] (xs_cons e30n35.down (xs_cons e30n37.down (xs_cons e30n39.down (xs_cons e30n43.down (xs_cons e30n44.down (xs_nil 30 C30)))))) 195 336 13 7 17 31 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 195 336 13 7 31 49 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n46 : PLift (Inv 34341645 67461120 31 → NodeOK 30 C30 34341645 31 4) := by
  have h0 : hd 30 34341645 67461120 31 4 59 227 = true := by decide +kernel
  have c0 : rl 30 C30 [] 34341645 67461120 4 71 AM 59 = true := by decide +kernel
  have c1 : rl 30 C30 [] 34341645 67461120 4 83 AM 71 = true := by decide +kernel
  have c2 : rl 30 C30 [] 34341645 67461120 4 227 AM 83 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 34341645 67461120 31 4 59 227 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 34341645 67461120 31 4 59 71 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 34341645 67461120 31 4 71 83 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 34341645 67461120 31 4 83 227 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n47 : PLift (Inv 45419595 88542720 41 → NodeOK 30 C30 45419595 41 4) := by
  have h0 : hd 30 45419595 88542720 41 4 43 157 = true := by decide +kernel
  have c0 : rl 30 C30 [] 45419595 88542720 4 83 AM 43 = true := by decide +kernel
  have c1 : rl 30 C30 [] 45419595 88542720 4 157 AM 83 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 45419595 88542720 41 4 43 157 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 45419595 88542720 41 4 43 83 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 45419595 88542720 41 4 83 157 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n48 : PLift (Inv 1107795 2108160 23 → NodeOK 30 C30 1107795 23 5) := by
  have h0 : hd 30 1107795 2108160 23 5 25 103 = true := by decide +kernel
  have c0 : rl 30 C30 [(34341645, 67461120, 31, 4)] 1107795 2108160 5 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [(45419595, 88542720, 41, 4)] 1107795 2108160 5 43 AM 41 = true := by decide +kernel
  have c2 : rl 30 C30 [] 1107795 2108160 5 47 AM 43 = true := by decide +kernel
  have c3 : rl 30 C30 [] 1107795 2108160 5 59 AM 47 = true := by decide +kernel
  have c4 : rl 30 C30 [] 1107795 2108160 5 103 AM 59 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1107795 2108160 23 5 25 103 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(34341645, 67461120, 31, 4)] (xs_cons e30n46.down (xs_nil 30 C30)) 1107795 2108160 23 5 25 41 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [(45419595, 88542720, 41, 4)] (xs_cons e30n47.down (xs_nil 30 C30)) 1107795 2108160 23 5 41 43 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1107795 2108160 23 5 43 47 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1107795 2108160 23 5 47 59 hI c3)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1107795 2108160 23 5 59 103 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e30n49 : PLift (Inv 25479285 48575520 23 → NodeOK 30 C30 25479285 23 5) := by
  have h0 : hd 30 25479285 48575520 23 5 25 107 = true := by decide +kernel
  have c0 : rl 30 C30 [] 25479285 48575520 5 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 25479285 48575520 5 43 AM 41 = true := by decide +kernel
  have c2 : rl 30 C30 [] 25479285 48575520 5 59 AM 43 = true := by decide +kernel
  have c3 : rl 30 C30 [] 25479285 48575520 5 107 AM 59 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 25479285 48575520 23 5 25 107 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 25479285 48575520 23 5 25 41 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 25479285 48575520 23 5 41 43 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 25479285 48575520 23 5 43 59 hI c2)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 25479285 48575520 23 5 59 107 hI c3))))⟩

set_option maxHeartbeats 0 in
def e30n50 : PLift (Inv 1493115 2810880 31 → NodeOK 30 C30 1493115 31 5) := by
  have h0 : hd 30 1493115 2810880 31 5 35 85 = true := by decide +kernel
  have c0 : rl 30 C30 [] 1493115 2810880 5 43 AM 35 = true := by decide +kernel
  have c1 : rl 30 C30 [] 1493115 2810880 5 85 AM 43 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1493115 2810880 31 5 35 85 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1493115 2810880 31 5 35 43 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1493115 2810880 31 5 43 85 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n51 : PLift (Inv 48165 87840 19 → NodeOK 30 C30 48165 19 6) := by
  have h0 : hd 30 48165 87840 19 6 23 67 = true := by decide +kernel
  have c0 : rl 30 C30 [(1107795, 2108160, 23, 5), (25479285, 48575520, 23, 5), (1493115, 2810880, 31, 5)] 48165 87840 6 41 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 48165 87840 6 67 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 48165 87840 19 6 23 67 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(1107795, 2108160, 23, 5), (25479285, 48575520, 23, 5), (1493115, 2810880, 31, 5)] (xs_cons e30n48.down (xs_cons e30n49.down (xs_cons e30n50.down (xs_nil 30 C30)))) 48165 87840 19 6 23 41 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 48165 87840 19 6 41 67 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n52 : PLift (Inv 21048105 40160448 23 → NodeOK 30 C30 21048105 23 5) := by
  have h0 : hd 30 21048105 40160448 23 5 25 107 = true := by decide +kernel
  have c0 : rl 30 C30 [] 21048105 40160448 5 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 21048105 40160448 5 53 AM 41 = true := by decide +kernel
  have c2 : rl 30 C30 [] 21048105 40160448 5 107 AM 53 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 21048105 40160448 23 5 25 107 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 21048105 40160448 23 5 25 41 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 21048105 40160448 23 5 41 53 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 21048105 40160448 23 5 53 107 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n53 : PLift (Inv 915135 1673352 19 → NodeOK 30 C30 915135 19 6) := by
  have h0 : hd 30 915135 1673352 19 6 23 71 = true := by decide +kernel
  have c0 : rl 30 C30 [(21048105, 40160448, 23, 5)] 915135 1673352 6 47 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 915135 1673352 6 71 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 915135 1673352 19 6 23 71 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(21048105, 40160448, 23, 5)] (xs_cons e30n52.down (xs_nil 30 C30)) 915135 1673352 19 6 23 47 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 915135 1673352 19 6 47 71 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n54 : PLift (Inv 58305 105408 23 → NodeOK 30 C30 58305 23 6) := by
  have h0 : hd 30 58305 105408 23 6 25 61 = true := by decide +kernel
  have c0 : rl 30 C30 [] 58305 105408 6 37 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 58305 105408 6 61 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 58305 105408 23 6 25 61 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 58305 105408 23 6 25 37 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 58305 105408 23 6 37 61 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n55 : PLift (Inv 2535 4392 13 → NodeOK 30 C30 2535 13 7) := by
  have h0 : hd 30 2535 4392 13 7 17 53 = true := by decide +kernel
  have c0 : rl 30 C30 [(48165, 87840, 19, 6), (915135, 1673352, 19, 6)] 2535 4392 7 23 AM 17 = true := by decide +kernel
  have c1 : rl 30 C30 [(58305, 105408, 23, 6)] 2535 4392 7 31 AM 23 = true := by decide +kernel
  have c2 : rl 30 C30 [] 2535 4392 7 53 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 2535 4392 13 7 17 53 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(48165, 87840, 19, 6), (915135, 1673352, 19, 6)] (xs_cons e30n51.down (xs_cons e30n53.down (xs_nil 30 C30))) 2535 4392 13 7 17 23 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [(58305, 105408, 23, 6)] (xs_cons e30n54.down (xs_nil 30 C30)) 2535 4392 13 7 23 31 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 2535 4392 13 7 31 53 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n56 : PLift (Inv 446441385 877363200 31 → NodeOK 30 C30 446441385 31 4) := by
  have h0 : hd 30 446441385 877363200 31 4 59 229 = true := by decide +kernel
  have c0 : rl 30 C30 [] 446441385 877363200 4 157 AM 59 = true := by decide +kernel
  have c1 : rl 30 C30 [] 446441385 877363200 4 229 AM 157 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 446441385 877363200 31 4 59 229 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 446441385 877363200 31 4 59 157 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 446441385 877363200 31 4 157 229 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n57 : PLift (Inv 14401335 27417600 23 → NodeOK 30 C30 14401335 23 5) := by
  have h0 : hd 30 14401335 27417600 23 5 25 103 = true := by decide +kernel
  have c0 : rl 30 C30 [(446441385, 877363200, 31, 4)] 14401335 27417600 5 43 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 14401335 27417600 5 53 AM 43 = true := by decide +kernel
  have c2 : rl 30 C30 [] 14401335 27417600 5 103 AM 53 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 14401335 27417600 23 5 25 103 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(446441385, 877363200, 31, 4)] (xs_cons e30n56.down (xs_nil 30 C30)) 14401335 27417600 23 5 25 43 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14401335 27417600 23 5 43 53 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 14401335 27417600 23 5 53 103 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n58 : PLift (Inv 626145 1142400 19 → NodeOK 30 C30 626145 19 6) := by
  have h0 : hd 30 626145 1142400 19 6 23 67 = true := by decide +kernel
  have c0 : rl 30 C30 [(14401335, 27417600, 23, 5)] 626145 1142400 6 31 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 626145 1142400 6 37 AM 31 = true := by decide +kernel
  have c2 : rl 30 C30 [] 626145 1142400 6 67 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 626145 1142400 19 6 23 67 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(14401335, 27417600, 23, 5)] (xs_cons e30n57.down (xs_nil 30 C30)) 626145 1142400 19 6 23 31 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 626145 1142400 19 6 31 37 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 626145 1142400 19 6 37 67 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n59 : PLift (Inv 757965 1370880 23 → NodeOK 30 C30 757965 23 6) := by
  have h0 : hd 30 757965 1370880 23 6 25 61 = true := by decide +kernel
  have c0 : rl 30 C30 [] 757965 1370880 6 37 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 757965 1370880 6 61 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 757965 1370880 23 6 25 61 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 757965 1370880 23 6 25 37 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 757965 1370880 23 6 37 61 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n60 : PLift (Inv 32955 57120 13 → NodeOK 30 C30 32955 13 7) := by
  have h0 : hd 30 32955 57120 13 7 17 53 = true := by decide +kernel
  have c0 : rl 30 C30 [(626145, 1142400, 19, 6)] 32955 57120 7 23 AM 17 = true := by decide +kernel
  have c1 : rl 30 C30 [(757965, 1370880, 23, 6)] 32955 57120 7 53 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 32955 57120 13 7 17 53 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(626145, 1142400, 19, 6)] (xs_cons e30n58.down (xs_nil 30 C30)) 32955 57120 13 7 17 23 hI c0)
      (rlR 30 C30 (by norm_num) [(757965, 1370880, 23, 6)] (xs_cons e30n59.down (xs_nil 30 C30)) 32955 57120 13 7 23 53 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n61 : PLift (Inv 428415 742584 13 → NodeOK 30 C30 428415 13 7) := by
  have h0 : hd 30 428415 742584 13 7 17 53 = true := by decide +kernel
  have c0 : rl 30 C30 [] 428415 742584 7 23 AM 17 = true := by decide +kernel
  have c1 : rl 30 C30 [] 428415 742584 7 53 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 428415 742584 13 7 17 53 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 428415 742584 13 7 17 23 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 428415 742584 13 7 23 53 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n62 : PLift (Inv 3454485 6635520 31 → NodeOK 30 C30 3454485 31 4) := by
  have h0 : hd 30 3454485 6635520 31 4 35 101 = true := by decide +kernel
  have c0 : rl 30 C30 [] 3454485 6635520 4 43 AM 35 = true := by decide +kernel
  have c1 : rl 30 C30 [] 3454485 6635520 4 47 AM 43 = true := by decide +kernel
  have c2 : rl 30 C30 [] 3454485 6635520 4 53 AM 47 = true := by decide +kernel
  have c3 : rl 30 C30 [] 3454485 6635520 4 83 AM 53 = true := by decide +kernel
  have c4 : rl 30 C30 [] 3454485 6635520 4 101 AM 83 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 3454485 6635520 31 4 35 101 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3454485 6635520 31 4 35 43 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3454485 6635520 31 4 43 47 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3454485 6635520 31 4 47 53 hI c2)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3454485 6635520 31 4 53 83 hI c3)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3454485 6635520 31 4 83 101 hI c4)))))⟩

set_option maxHeartbeats 0 in
def e30n63 : PLift (Inv 4568835 8709120 41 → NodeOK 30 C30 4568835 41 4) := by
  have h0 : hd 30 4568835 8709120 41 4 43 85 = true := by decide +kernel
  have c0 : rl 30 C30 [] 4568835 8709120 4 59 AM 43 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4568835 8709120 4 85 AM 59 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4568835 8709120 41 4 43 85 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4568835 8709120 41 4 43 59 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4568835 8709120 41 4 59 85 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n64 : PLift (Inv 111435 207360 23 → NodeOK 30 C30 111435 23 5) := by
  have h0 : hd 30 111435 207360 23 5 25 71 = true := by decide +kernel
  have c0 : rl 30 C30 [(3454485, 6635520, 31, 4), (4568835, 8709120, 41, 4)] 111435 207360 5 43 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 111435 207360 5 47 AM 43 = true := by decide +kernel
  have c2 : rl 30 C30 [] 111435 207360 5 71 AM 47 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 111435 207360 23 5 25 71 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(3454485, 6635520, 31, 4), (4568835, 8709120, 41, 4)] (xs_cons e30n62.down (xs_cons e30n63.down (xs_nil 30 C30))) 111435 207360 23 5 25 43 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 111435 207360 23 5 43 47 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 111435 207360 23 5 47 71 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n65 : PLift (Inv 4845 8640 19 → NodeOK 30 C30 4845 19 6) := by
  have h0 : hd 30 4845 8640 19 6 23 53 = true := by decide +kernel
  have c0 : rl 30 C30 [(111435, 207360, 23, 5)] 4845 8640 6 25 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4845 8640 6 41 AM 25 = true := by decide +kernel
  have c2 : rl 30 C30 [] 4845 8640 6 53 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4845 8640 19 6 23 53 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(111435, 207360, 23, 5)] (xs_cons e30n64.down (xs_nil 30 C30)) 4845 8640 19 6 23 25 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4845 8640 19 6 25 41 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4845 8640 19 6 41 53 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n66 : PLift (Inv 92055 164592 19 → NodeOK 30 C30 92055 19 6) := by
  have h0 : hd 30 92055 164592 19 6 23 55 = true := by decide +kernel
  have c0 : rl 30 C30 [] 92055 164592 6 25 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 92055 164592 6 55 AM 25 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 92055 164592 19 6 23 55 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 92055 164592 19 6 23 25 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 92055 164592 19 6 25 55 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n67 : PLift (Inv 255 432 17 → NodeOK 30 C30 255 17 7) := by
  have h0 : hd 30 255 432 17 7 19 43 = true := by decide +kernel
  have c0 : rl 30 C30 [(4845, 8640, 19, 6), (92055, 164592, 19, 6)] 255 432 7 23 AM 19 = true := by decide +kernel
  have c1 : rl 30 C30 [] 255 432 7 25 AM 23 = true := by decide +kernel
  have c2 : rl 30 C30 [] 255 432 7 43 AM 25 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 255 432 17 7 19 43 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(4845, 8640, 19, 6), (92055, 164592, 19, 6)] (xs_cons e30n65.down (xs_cons e30n66.down (xs_nil 30 C30))) 255 432 17 7 19 23 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 255 432 17 7 23 25 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 255 432 17 7 25 43 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n68 : PLift (Inv 1894395 3536640 23 → NodeOK 30 C30 1894395 23 5) := by
  have h0 : hd 30 1894395 3536640 23 5 25 77 = true := by decide +kernel
  have c0 : rl 30 C30 [] 1894395 3536640 5 41 AM 25 = true := by decide +kernel
  have c1 : rl 30 C30 [] 1894395 3536640 5 77 AM 41 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1894395 3536640 23 5 25 77 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1894395 3536640 23 5 25 41 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1894395 3536640 23 5 41 77 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n69 : PLift (Inv 82365 147360 19 → NodeOK 30 C30 82365 19 6) := by
  have h0 : hd 30 82365 147360 19 6 23 55 = true := by decide +kernel
  have c0 : rl 30 C30 [(1894395, 3536640, 23, 5)] 82365 147360 6 37 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 82365 147360 6 55 AM 37 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 82365 147360 19 6 23 55 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(1894395, 3536640, 23, 5)] (xs_cons e30n68.down (xs_nil 30 C30)) 82365 147360 19 6 23 37 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 82365 147360 19 6 37 55 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n70 : PLift (Inv 4335 7368 17 → NodeOK 30 C30 4335 17 7) := by
  have h0 : hd 30 4335 7368 17 7 19 47 = true := by decide +kernel
  have c0 : rl 30 C30 [(82365, 147360, 19, 6)] 4335 7368 7 23 AM 19 = true := by decide +kernel
  have c1 : rl 30 C30 [] 4335 7368 7 47 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 4335 7368 17 7 19 47 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(82365, 147360, 19, 6)] (xs_cons e30n69.down (xs_nil 30 C30)) 4335 7368 17 7 19 23 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 4335 7368 17 7 23 47 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n71 : PLift (Inv 1400205 2505600 19 → NodeOK 30 C30 1400205 19 6) := by
  have h0 : hd 30 1400205 2505600 19 6 23 55 = true := by decide +kernel
  have c0 : rl 30 C30 [] 1400205 2505600 6 31 AM 23 = true := by decide +kernel
  have c1 : rl 30 C30 [] 1400205 2505600 6 55 AM 31 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1400205 2505600 19 6 23 55 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1400205 2505600 19 6 23 31 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1400205 2505600 19 6 31 55 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n72 : PLift (Inv 73695 125280 17 → NodeOK 30 C30 73695 17 7) := by
  have h0 : hd 30 73695 125280 17 7 19 47 = true := by decide +kernel
  have c0 : rl 30 C30 [(1400205, 2505600, 19, 6)] 73695 125280 7 47 AM 19 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 73695 125280 17 7 19 47 hI (by norm_num) h0
    (rlR 30 C30 (by norm_num) [(1400205, 2505600, 19, 6)] (xs_cons e30n71.down (xs_nil 30 C30)) 73695 125280 17 7 19 47 hI c0)⟩

set_option maxHeartbeats 0 in
def e30n73 : PLift (Inv 15 24 5 → NodeOK 30 C30 15 5 8) := by
  have h0 : hd 30 15 24 5 8 7 37 = true := by decide +kernel
  have c0 : rl 30 C30 [(195, 336, 13, 7), (2535, 4392, 13, 7), (32955, 57120, 13, 7), (428415, 742584, 13, 7)] 15 24 8 17 AM 7 = true := by decide +kernel
  have c1 : rl 30 C30 [(255, 432, 17, 7), (4335, 7368, 17, 7), (73695, 125280, 17, 7)] 15 24 8 19 AM 17 = true := by decide +kernel
  have c2 : rl 30 C30 [] 15 24 8 23 AM 19 = true := by decide +kernel
  have c3 : rl 30 C30 [] 15 24 8 37 AM 23 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 15 24 5 8 7 37 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(195, 336, 13, 7), (2535, 4392, 13, 7), (32955, 57120, 13, 7), (428415, 742584, 13, 7)] (xs_cons e30n45.down (xs_cons e30n55.down (xs_cons e30n60.down (xs_cons e30n61.down (xs_nil 30 C30))))) 15 24 5 8 7 17 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [(255, 432, 17, 7), (4335, 7368, 17, 7), (73695, 125280, 17, 7)] (xs_cons e30n67.down (xs_cons e30n70.down (xs_cons e30n72.down (xs_nil 30 C30)))) 15 24 5 8 17 19 hI c1)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 15 24 5 8 19 23 hI c2)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 15 24 5 8 23 37 hI c3))))⟩

set_option maxHeartbeats 0 in
def e30n74 : PLift (Inv 231 384 11 → NodeOK 30 C30 231 11 7) := by
  have h0 : hd 30 231 384 11 7 13 41 = true := by decide +kernel
  have c0 : rl 30 C30 [] 231 384 7 17 AM 13 = true := by decide +kernel
  have c1 : rl 30 C30 [] 231 384 7 41 AM 17 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 231 384 11 7 13 41 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 231 384 11 7 13 17 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 231 384 11 7 17 41 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n75 : PLift (Inv 21 32 7 → NodeOK 30 C30 21 7 8) := by
  have h0 : hd 30 21 32 7 8 11 31 = true := by decide +kernel
  have c0 : rl 30 C30 [(231, 384, 11, 7)] 21 32 8 31 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 21 32 7 8 11 31 hI (by norm_num) h0
    (rlR 30 C30 (by norm_num) [(231, 384, 11, 7)] (xs_cons e30n74.down (xs_nil 30 C30)) 21 32 7 8 11 31 hI c0)⟩

set_option maxHeartbeats 0 in
def e30n76 : PLift (Inv 273273 500688 13 → NodeOK 30 C30 273273 13 6) := by
  have h0 : hd 30 273273 500688 13 6 17 71 = true := by decide +kernel
  have c0 : rl 30 C30 [] 273273 500688 6 31 AM 17 = true := by decide +kernel
  have c1 : rl 30 C30 [] 273273 500688 6 35 AM 31 = true := by decide +kernel
  have c2 : rl 30 C30 [] 273273 500688 6 71 AM 35 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 273273 500688 13 6 17 71 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 273273 500688 13 6 17 31 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 273273 500688 13 6 31 35 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 273273 500688 13 6 35 71 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30n77 : PLift (Inv 1617 2736 11 → NodeOK 30 C30 1617 11 7) := by
  have h0 : hd 30 1617 2736 11 7 13 43 = true := by decide +kernel
  have c0 : rl 30 C30 [(273273, 500688, 13, 6)] 1617 2736 7 43 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1617 2736 11 7 13 43 hI (by norm_num) h0
    (rlR 30 C30 (by norm_num) [(273273, 500688, 13, 6)] (xs_cons e30n76.down (xs_nil 30 C30)) 1617 2736 11 7 13 43 hI c0)⟩

set_option maxHeartbeats 0 in
def e30n78 : PLift (Inv 147 228 7 → NodeOK 30 C30 147 7 8) := by
  have h0 : hd 30 147 228 7 8 11 35 = true := by decide +kernel
  have c0 : rl 30 C30 [(1617, 2736, 11, 7)] 147 228 8 35 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 147 228 7 8 11 35 hI (by norm_num) h0
    (rlR 30 C30 (by norm_num) [(1617, 2736, 11, 7)] (xs_cons e30n77.down (xs_nil 30 C30)) 147 228 7 8 11 35 hI c0)⟩

set_option maxHeartbeats 0 in
def e30n79 : PLift (Inv 1029 1600 7 → NodeOK 30 C30 1029 7 8) := by
  have h0 : hd 30 1029 1600 7 8 11 35 = true := by decide +kernel
  have c0 : rl 30 C30 [] 1029 1600 8 13 AM 11 = true := by decide +kernel
  have c1 : rl 30 C30 [] 1029 1600 8 35 AM 13 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 1029 1600 7 8 11 35 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1029 1600 7 8 11 13 hI c0)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 1029 1600 7 8 13 35 hI c1))⟩

set_option maxHeartbeats 0 in
def e30n80 : PLift (Inv 3 4 3 → NodeOK 30 C30 3 3 9) := by
  have h0 : hd 30 3 4 3 9 5 23 = true := by decide +kernel
  have c0 : rl 30 C30 [(15, 24, 5, 8)] 3 4 9 7 AM 5 = true := by decide +kernel
  have c1 : rl 30 C30 [(21, 32, 7, 8), (147, 228, 7, 8), (1029, 1600, 7, 8)] 3 4 9 11 AM 7 = true := by decide +kernel
  have c2 : rl 30 C30 [] 3 4 9 23 AM 11 = true := by decide +kernel
  exact ⟨fun hI => head_sound 30 C30 (by norm_num) 3 4 3 9 5 23 hI (by norm_num) h0
    (range_join (rlR 30 C30 (by norm_num) [(15, 24, 5, 8)] (xs_cons e30n73.down (xs_nil 30 C30)) 3 4 3 9 5 7 hI c0)
      (range_join (rlR 30 C30 (by norm_num) [(21, 32, 7, 8), (147, 228, 7, 8), (1029, 1600, 7, 8)] (xs_cons e30n75.down (xs_cons e30n78.down (xs_cons e30n79.down (xs_nil 30 C30)))) 3 4 3 9 7 11 hI c1)
      (rlR 30 C30 (by norm_num) [] (xs_nil 30 C30) 3 4 3 9 11 23 hI c2)))⟩

set_option maxHeartbeats 0 in
def e30r1 : PLift (NodeOK 30 C30 (3 ^ 1) 3 9) := by
  have hI := root_inv 1 4 (by norm_num) (by norm_num)
  rw [show (3 : ℕ) ^ 1 = 3 by norm_num] at hI ⊢
  exact ⟨e30n80.down hI⟩

set_option maxHeartbeats 0 in
def e30r2 : PLift (NodeOK 30 C30 (3 ^ 2) 3 9) := by
  have h : node 30 C30 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r3 : PLift (NodeOK 30 C30 (3 ^ 3) 3 9) := by
  have h : node 30 C30 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r4 : PLift (NodeOK 30 C30 (3 ^ 4) 3 9) := by
  have h : node 30 C30 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r5 : PLift (NodeOK 30 C30 (3 ^ 5) 3 9) := by
  have h : node 30 C30 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r6 : PLift (NodeOK 30 C30 (3 ^ 6) 3 9) := by
  have h : node 30 C30 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r7 : PLift (NodeOK 30 C30 (3 ^ 7) 3 9) := by
  have h : node 30 C30 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r8 : PLift (NodeOK 30 C30 (3 ^ 8) 3 9) := by
  have h : node 30 C30 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r9 : PLift (NodeOK 30 C30 (3 ^ 9) 3 9) := by
  have h : node 30 C30 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r10 : PLift (NodeOK 30 C30 (3 ^ 10) 3 9) := by
  have h : node 30 C30 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r11 : PLift (NodeOK 30 C30 (3 ^ 11) 3 9) := by
  have h : node 30 C30 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r12 : PLift (NodeOK 30 C30 (3 ^ 12) 3 9) := by
  have h : node 30 C30 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r13 : PLift (NodeOK 30 C30 (3 ^ 13) 3 9) := by
  have h : node 30 C30 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r14 : PLift (NodeOK 30 C30 (3 ^ 14) 3 9) := by
  have h : node 30 C30 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r15 : PLift (NodeOK 30 C30 (3 ^ 15) 3 9) := by
  have h : node 30 C30 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r16 : PLift (NodeOK 30 C30 (3 ^ 16) 3 9) := by
  have h : node 30 C30 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r17 : PLift (NodeOK 30 C30 (3 ^ 17) 3 9) := by
  have h : node 30 C30 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r18 : PLift (NodeOK 30 C30 (3 ^ 18) 3 9) := by
  have h : node 30 C30 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r19 : PLift (NodeOK 30 C30 (3 ^ 19) 3 9) := by
  have h : node 30 C30 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r20 : PLift (NodeOK 30 C30 (3 ^ 20) 3 9) := by
  have h : node 30 C30 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e30r21 : PLift (NodeOK 30 C30 (3 ^ 21) 3 9) := by
  have h : node 30 C30 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 30 C30 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok30 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 30 → ∃ b ∈ C30, b ∣ n :=
  fin 30 C30 (fun a h1 h2 => by
    interval_cases a
    exacts [e30r1.down, e30r2.down, e30r3.down, e30r4.down, e30r5.down, e30r6.down, e30r7.down, e30r8.down, e30r9.down, e30r10.down, e30r11.down, e30r12.down, e30r13.down, e30r14.down, e30r15.down, e30r16.down, e30r17.down, e30r18.down, e30r19.down, e30r20.down, e30r21.down])

def C70 : List Nat := [45, 63, 69, 147, 165, 171, 195, 201, 255, 273, 297, 351, 525, 549, 663, 705, 741, 837, 861, 915, 969, 1161, 1209, 1221, 1239, 1287, 1683, 1947, 1995, 2067, 2175, 2679, 2703, 2775, 3045, 3075, 3219, 3255, 3567, 3885, 3927, 4389, 4515, 4653, 5499, 6273, 6579, 6699, 7161, 8091, 8835, 10353, 11067, 11571, 12255, 15351, 17157, 18447, 18879, 23001]

set_option maxHeartbeats 0 in
def e70r1 : PLift (NodeOK 70 C70 (3 ^ 1) 3 9) := by
  have h : node 70 C70 12 (3 ^ 1) 4 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 1 4 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r2 : PLift (NodeOK 70 C70 (3 ^ 2) 3 9) := by
  have h : node 70 C70 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r3 : PLift (NodeOK 70 C70 (3 ^ 3) 3 9) := by
  have h : node 70 C70 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r4 : PLift (NodeOK 70 C70 (3 ^ 4) 3 9) := by
  have h : node 70 C70 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r5 : PLift (NodeOK 70 C70 (3 ^ 5) 3 9) := by
  have h : node 70 C70 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r6 : PLift (NodeOK 70 C70 (3 ^ 6) 3 9) := by
  have h : node 70 C70 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r7 : PLift (NodeOK 70 C70 (3 ^ 7) 3 9) := by
  have h : node 70 C70 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r8 : PLift (NodeOK 70 C70 (3 ^ 8) 3 9) := by
  have h : node 70 C70 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r9 : PLift (NodeOK 70 C70 (3 ^ 9) 3 9) := by
  have h : node 70 C70 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r10 : PLift (NodeOK 70 C70 (3 ^ 10) 3 9) := by
  have h : node 70 C70 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r11 : PLift (NodeOK 70 C70 (3 ^ 11) 3 9) := by
  have h : node 70 C70 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r12 : PLift (NodeOK 70 C70 (3 ^ 12) 3 9) := by
  have h : node 70 C70 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r13 : PLift (NodeOK 70 C70 (3 ^ 13) 3 9) := by
  have h : node 70 C70 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r14 : PLift (NodeOK 70 C70 (3 ^ 14) 3 9) := by
  have h : node 70 C70 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r15 : PLift (NodeOK 70 C70 (3 ^ 15) 3 9) := by
  have h : node 70 C70 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r16 : PLift (NodeOK 70 C70 (3 ^ 16) 3 9) := by
  have h : node 70 C70 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r17 : PLift (NodeOK 70 C70 (3 ^ 17) 3 9) := by
  have h : node 70 C70 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r18 : PLift (NodeOK 70 C70 (3 ^ 18) 3 9) := by
  have h : node 70 C70 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r19 : PLift (NodeOK 70 C70 (3 ^ 19) 3 9) := by
  have h : node 70 C70 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r20 : PLift (NodeOK 70 C70 (3 ^ 20) 3 9) := by
  have h : node 70 C70 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e70r21 : PLift (NodeOK 70 C70 (3 ^ 21) 3 9) := by
  have h : node 70 C70 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 70 C70 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok70 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 70 → ∃ b ∈ C70, b ∣ n :=
  fin 70 C70 (fun a h1 h2 => by
    interval_cases a
    exacts [e70r1.down, e70r2.down, e70r3.down, e70r4.down, e70r5.down, e70r6.down, e70r7.down, e70r8.down, e70r9.down, e70r10.down, e70r11.down, e70r12.down, e70r13.down, e70r14.down, e70r15.down, e70r16.down, e70r17.down, e70r18.down, e70r19.down, e70r20.down, e70r21.down])

def C58 : List Nat := [45, 57, 105, 165, 189, 195, 231, 357, 429, 441, 555, 609, 645, 777, 795, 819, 837, 987, 1275, 1419, 1551, 1599, 1887, 2091, 2139, 2175, 2583, 3663, 4437, 4743, 5049, 5865, 5967, 6279, 10005, 16269]

set_option maxHeartbeats 0 in
def e58r1 : PLift (NodeOK 58 C58 (3 ^ 1) 3 9) := by
  have h : node 58 C58 12 (3 ^ 1) 4 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 1 4 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r2 : PLift (NodeOK 58 C58 (3 ^ 2) 3 9) := by
  have h : node 58 C58 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r3 : PLift (NodeOK 58 C58 (3 ^ 3) 3 9) := by
  have h : node 58 C58 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r4 : PLift (NodeOK 58 C58 (3 ^ 4) 3 9) := by
  have h : node 58 C58 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r5 : PLift (NodeOK 58 C58 (3 ^ 5) 3 9) := by
  have h : node 58 C58 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r6 : PLift (NodeOK 58 C58 (3 ^ 6) 3 9) := by
  have h : node 58 C58 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r7 : PLift (NodeOK 58 C58 (3 ^ 7) 3 9) := by
  have h : node 58 C58 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r8 : PLift (NodeOK 58 C58 (3 ^ 8) 3 9) := by
  have h : node 58 C58 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r9 : PLift (NodeOK 58 C58 (3 ^ 9) 3 9) := by
  have h : node 58 C58 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r10 : PLift (NodeOK 58 C58 (3 ^ 10) 3 9) := by
  have h : node 58 C58 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r11 : PLift (NodeOK 58 C58 (3 ^ 11) 3 9) := by
  have h : node 58 C58 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r12 : PLift (NodeOK 58 C58 (3 ^ 12) 3 9) := by
  have h : node 58 C58 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r13 : PLift (NodeOK 58 C58 (3 ^ 13) 3 9) := by
  have h : node 58 C58 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r14 : PLift (NodeOK 58 C58 (3 ^ 14) 3 9) := by
  have h : node 58 C58 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r15 : PLift (NodeOK 58 C58 (3 ^ 15) 3 9) := by
  have h : node 58 C58 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r16 : PLift (NodeOK 58 C58 (3 ^ 16) 3 9) := by
  have h : node 58 C58 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r17 : PLift (NodeOK 58 C58 (3 ^ 17) 3 9) := by
  have h : node 58 C58 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r18 : PLift (NodeOK 58 C58 (3 ^ 18) 3 9) := by
  have h : node 58 C58 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r19 : PLift (NodeOK 58 C58 (3 ^ 19) 3 9) := by
  have h : node 58 C58 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r20 : PLift (NodeOK 58 C58 (3 ^ 20) 3 9) := by
  have h : node 58 C58 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e58r21 : PLift (NodeOK 58 C58 (3 ^ 21) 3 9) := by
  have h : node 58 C58 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 58 C58 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok58 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 58 → ∃ b ∈ C58, b ∣ n :=
  fin 58 C58 (fun a h1 h2 => by
    interval_cases a
    exacts [e58r1.down, e58r2.down, e58r3.down, e58r4.down, e58r5.down, e58r6.down, e58r7.down, e58r8.down, e58r9.down, e58r10.down, e58r11.down, e58r12.down, e58r13.down, e58r14.down, e58r15.down, e58r16.down, e58r17.down, e58r18.down, e58r19.down, e58r20.down, e58r21.down])

def C46 : List Nat := [45, 75, 99, 105, 129, 189, 273, 333, 345, 357, 429, 465, 513, 555, 615, 1023, 1131, 1311, 1479, 1827, 2691, 2805, 2907, 3135, 3315, 4785]

set_option maxHeartbeats 0 in
def e46r1 : PLift (NodeOK 46 C46 (3 ^ 1) 3 9) := by
  have h : node 46 C46 12 (3 ^ 1) 4 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 1 4 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r2 : PLift (NodeOK 46 C46 (3 ^ 2) 3 9) := by
  have h : node 46 C46 12 (3 ^ 2) 13 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 2 13 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r3 : PLift (NodeOK 46 C46 (3 ^ 3) 3 9) := by
  have h : node 46 C46 12 (3 ^ 3) 40 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 3 40 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r4 : PLift (NodeOK 46 C46 (3 ^ 4) 3 9) := by
  have h : node 46 C46 12 (3 ^ 4) 121 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 4 121 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r5 : PLift (NodeOK 46 C46 (3 ^ 5) 3 9) := by
  have h : node 46 C46 12 (3 ^ 5) 364 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 5 364 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r6 : PLift (NodeOK 46 C46 (3 ^ 6) 3 9) := by
  have h : node 46 C46 12 (3 ^ 6) 1093 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 6 1093 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r7 : PLift (NodeOK 46 C46 (3 ^ 7) 3 9) := by
  have h : node 46 C46 12 (3 ^ 7) 3280 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 7 3280 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r8 : PLift (NodeOK 46 C46 (3 ^ 8) 3 9) := by
  have h : node 46 C46 12 (3 ^ 8) 9841 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 8 9841 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r9 : PLift (NodeOK 46 C46 (3 ^ 9) 3 9) := by
  have h : node 46 C46 12 (3 ^ 9) 29524 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 9 29524 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r10 : PLift (NodeOK 46 C46 (3 ^ 10) 3 9) := by
  have h : node 46 C46 12 (3 ^ 10) 88573 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 10 88573 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r11 : PLift (NodeOK 46 C46 (3 ^ 11) 3 9) := by
  have h : node 46 C46 12 (3 ^ 11) 265720 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 11 265720 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r12 : PLift (NodeOK 46 C46 (3 ^ 12) 3 9) := by
  have h : node 46 C46 12 (3 ^ 12) 797161 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 12 797161 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r13 : PLift (NodeOK 46 C46 (3 ^ 13) 3 9) := by
  have h : node 46 C46 12 (3 ^ 13) 2391484 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 13 2391484 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r14 : PLift (NodeOK 46 C46 (3 ^ 14) 3 9) := by
  have h : node 46 C46 12 (3 ^ 14) 7174453 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 14 7174453 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r15 : PLift (NodeOK 46 C46 (3 ^ 15) 3 9) := by
  have h : node 46 C46 12 (3 ^ 15) 21523360 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 15 21523360 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r16 : PLift (NodeOK 46 C46 (3 ^ 16) 3 9) := by
  have h : node 46 C46 12 (3 ^ 16) 64570081 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 16 64570081 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r17 : PLift (NodeOK 46 C46 (3 ^ 17) 3 9) := by
  have h : node 46 C46 12 (3 ^ 17) 193710244 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 17 193710244 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r18 : PLift (NodeOK 46 C46 (3 ^ 18) 3 9) := by
  have h : node 46 C46 12 (3 ^ 18) 581130733 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 18 581130733 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r19 : PLift (NodeOK 46 C46 (3 ^ 19) 3 9) := by
  have h : node 46 C46 12 (3 ^ 19) 1743392200 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 19 1743392200 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r20 : PLift (NodeOK 46 C46 (3 ^ 20) 3 9) := by
  have h : node 46 C46 12 (3 ^ 20) 5230176601 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 20 5230176601 (by norm_num) (by norm_num) h⟩

set_option maxHeartbeats 0 in
def e46r21 : PLift (NodeOK 46 C46 (3 ^ 21) 3 9) := by
  have h : node 46 C46 12 (3 ^ 21) 15690529804 3 9 = true := by decide +kernel
  exact ⟨root_node 46 C46 (by norm_num) 21 15690529804 (by norm_num) (by norm_num) h⟩

theorem ok46 : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 →
    n.factorization 3 ∈ Finset.Icc 1 21 → sigma 1 n = 2 * n + 46 → ∃ b ∈ C46, b ∣ n :=
  fin 46 C46 (fun a h1 h2 => by
    interval_cases a
    exacts [e46r1.down, e46r2.down, e46r3.down, e46r4.down, e46r5.down, e46r6.down, e46r7.down, e46r8.down, e46r9.down, e46r10.down, e46r11.down, e46r12.down, e46r13.down, e46r14.down, e46r15.down, e46r16.down, e46r17.down, e46r18.down, e46r19.down, e46r20.down, e46r21.down])

end W144

open ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1.H2 := by
  intro n hn ho h3 hc hf p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact W144.ok30 n hn ho h3 hc hf
  · exact W144.ok70 n hn ho h3 hc hf
  · exact W144.ok58 n hn ho h3 hc hf
  · exact W144.ok46 n hn ho h3 hc hf
