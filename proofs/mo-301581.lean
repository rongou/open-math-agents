import OMAStatements.S_mo_301581
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

namespace OMA.CentralCertificate

def witness : Nat := 41074134657917392121927044070823373914549703579968587189838652935069348416086718763961061468267848966747171778963759258592111324704818095600065763972020235108201000963772557829995443627494917154367788069369835619529864676670713559914607519

def primes : List Nat := [3, 7, 11, 19, 23, 31, 103, 43, 47, 71, 251, 59, 67, 139, 131, 179, 79, 127, 151, 167, 83, 107, 211, 383, 163, 227, 263, 271, 619, 191, 199, 239, 283, 307, 311, 331, 347, 367, 419, 443, 491, 607, 631, 823, 919, 1583, 223, 359, 379, 431, 439, 463, 467]

def fastCB : Nat → Nat
  | 0 => 1
  | k+1 => (4*k+2) * fastCB k / (k+1)

theorem fastCB_eq (k : Nat) : fastCB k = Nat.centralBinom k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (2 * k + 1) = 4 * k + 2 := by omega
    rw [fastCB, ih, ← e, ← Nat.succ_mul_centralBinom_succ]
    exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)

set_option maxRecDepth 10000 in
theorem boundCB : witness < Nat.centralBinom 399 := by
  rw [← fastCB_eq]
  decide

def bad2 : Nat → Nat → Bool
  | 0, _ => false
  | k+1, r => if r % 2 == 0 then bad2 k (r / 2) else r % 4 == 3

def blocked (r : Nat) : Bool :=
  bad2 6 (r % 128) || primes.any (fun p => r % p == 0 && r % (p*p) != 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem checkTwo : ∀ a b : Fin 128, bad2 6 ((a.val ^ 2 + b.val ^ 2) % 128) = false := by decide

theorem badTwo (a b : Nat) : bad2 6 ((a ^ 2 + b ^ 2) % 128) = false := by
  have h := checkTwo ⟨a % 128, Nat.mod_lt _ (by decide)⟩ ⟨b % 128, Nat.mod_lt _ (by decide)⟩
  simpa [Nat.add_mod, Nat.pow_mod] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem primeProps : ∀ p ∈ primes, Nat.Prime p ∧ p % 4 = 3 := by decide

theorem noSquares (r p : Nat) (hp : Nat.Prime p) (hp4 : p % 4 = 3)
    (hdvd : p ∣ r) (hnd : ¬ p^2 ∣ r) : ¬ (∃ a b : Nat, r = a^2 + b^2) := by
  have hr : r ≠ 0 := by rintro rfl; exact hnd (dvd_zero _)
  intro h
  have hh := Nat.eq_sq_add_sq_iff.mp h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hr⟩) hp4
  have hp1 : 1 ≤ r.factorization p := (hp.pow_dvd_iff_le_factorization hr).mp (by simpa using hdvd)
  have hp2 : ¬ 2 ≤ r.factorization p := fun z => hnd ((hp.pow_dvd_iff_le_factorization hr).mpr z)
  rw [← Nat.factorization_def r hp, show r.factorization p = 1 by omega] at hh
  exact (by decide : ¬ Even (1 : Nat)) hh

theorem notBlocked (a b : Nat) : blocked (a^2 + b^2) = false := by
  unfold blocked
  rw [badTwo, Bool.false_or, Bool.eq_false_iff]
  intro h
  obtain ⟨p, hm, hv⟩ := List.any_eq_true.mp h
  obtain ⟨hp, hp4⟩ := primeProps p hm
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hv
  exact noSquares _ p hp hp4 (Nat.dvd_of_mod_eq_zero hv.1)
    (fun h => hv.2 (Nat.mod_eq_zero_of_dvd (by simpa only [pow_two] using h))) ⟨a,b,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allChecked : ∀ i j : Fin 399, i ≤ j → blocked (witness - (fastCB i.val + fastCB j.val)) = true := by decide

end OMA.CentralCertificate

open OMA.CentralCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301581.main) := by
  intro h
  obtain ⟨a,b,c,d,he⟩ := h witness (by decide)
  have hb := boundCB
  have hc : c < 399 := by
    by_contra! hn
    have := Nat.centralBinom_strictMono.monotone hn
    omega
  have hd : d < 399 := by
    by_contra! hn
    have := Nat.centralBinom_strictMono.monotone hn
    omega
  have ht : blocked (witness - (Nat.centralBinom c + Nat.centralBinom d)) = true := by
    rcases le_total c d with hl | hl
    · simpa only [fastCB_eq] using allChecked ⟨c,hc⟩ ⟨d,hd⟩ hl
    · simpa only [fastCB_eq, Nat.add_comm] using allChecked ⟨d,hd⟩ ⟨c,hc⟩ hl
  have hs : witness - (Nat.centralBinom c + Nat.centralBinom d) = a^2+b^2 := by omega
  exact Bool.noConfusion ((notBlocked a b).symm.trans ((congrArg blocked hs).symm.trans ht))
