import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1
import Mathlib

/-!
Certifies all thirty upper-tier composite coefficients of the extended Sierpinski problem.
Each explicit Proth certificate is checked by kernel reduction of modular repeated squaring.
The generic Proth criterion and modular-power correctness proof are reused from @Genbox,
canonical proof SierpinskiNumber.prime_sierpinski_problem.R1.H1.R1.H2.R1.H3,
GitHub PR 36481, blob 5720a35e7105b2837271fb8cb698d7554c5f7a9f.
Credit @Quasar0411 for the exponent-tier reduction, PR 115782.
-/

namespace ModCertificates

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => squareChain m t ((x * x) % m)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_modularPower {d m : ℕ} (hd : d ∣ m) (a k : ℕ) :
    ((modularPower m a k : ℕ) : ZMod d) = (a : ZMod d) ^ k := by
  induction k using Nat.binaryRec with
  | zero => simp [modularPower]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [modularPower]
    · rw [modularPower, Nat.binaryRec_eq b n (Or.inr (by
        intro hn
        cases b <;> simp_all)), cast_mod hd]
      push_cast
      unfold modularPower at ih
      rw [ih]
      cases b <;> simp [Nat.bit, two_mul, pow_add, mul_assoc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem prime_of_certificate (k t a : ℕ) (hk : 0 < k) (hsize : k < 2 ^ (t + 1))
    (hc : let m := k * 2 ^ (t + 1) + 1
          squareChain m t (modularPower m a k) + 1 = m) :
    (k * 2 ^ (t + 1) + 1).Prime := by
  let m := k * 2 ^ (t + 1) + 1
  change m.Prime
  change squareChain m t (modularPower m a k) + 1 = m at hc
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 1 < m := by
    dsimp [m]
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    dsimp [m]
    rw [pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    simp [Nat.dvd_iff_mod_eq_zero, hmOdd] at h2m
  let : Fact d.Prime := ⟨hd⟩
  let : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    push_cast at h
    rw [cast_squareChain hdm, cast_modularPower hdm,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    dsimp [m]
    nlinarith
  omega


set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem squareChain_add (m i j x : ℕ) :
    squareChain m (i + j) x = squareChain m j (squareChain m i x) := by
  induction i generalizing x with
  | zero => simp [squareChain]
  | succ i ih => rw [Nat.succ_add, squareChain, squareChain, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_80839 : (80839 * 2 ^ 15030 + 1).Prime := by
  apply prime_of_certificate 80839 15029 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_81269 : (81269 * 2 ^ 12979 + 1).Prime := by
  apply prime_of_certificate 81269 12978 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_93331 : (93331 * 2 ^ 9656 + 1).Prime := by
  apply prime_of_certificate 93331 9655 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_94069 : (94069 * 2 ^ 9098 + 1).Prime := by
  apply prime_of_certificate 94069 9097 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_98431 : (98431 * 2 ^ 15880 + 1).Prime := by
  apply prime_of_certificate 98431 15879 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_101911 : (101911 * 2 ^ 10560 + 1).Prime := by
  apply prime_of_certificate 101911 10559 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_110941 : (110941 * 2 ^ 12340 + 1).Prime := by
  apply prime_of_certificate 110941 12339 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_114751 : (114751 * 2 ^ 11064 + 1).Prime := by
  apply prime_of_certificate 114751 11063 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_123679 : (123679 * 2 ^ 8774 + 1).Prime := by
  apply prime_of_certificate 123679 8773 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_125719 : (125719 * 2 ^ 8438 + 1).Prime := by
  apply prime_of_certificate 125719 8437 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_163463 : (163463 * 2 ^ 10069 + 1).Prime := by
  apply prime_of_certificate 163463 10068 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_169193 : (169193 * 2 ^ 9569 + 1).Prime := by
  apply prime_of_certificate 169193 9568 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_173633 : (173633 * 2 ^ 16177 + 1).Prime := by
  apply prime_of_certificate 173633 16176 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_181879 : (181879 * 2 ^ 8322 + 1).Prime := by
  apply prime_of_certificate 181879 8321 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_182749 : (182749 * 2 ^ 14890 + 1).Prime := by
  apply prime_of_certificate 182749 14889 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_189773 : (189773 * 2 ^ 8873 + 1).Prime := by
  apply prime_of_certificate 189773 8872 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_190501 : (190501 * 2 ^ 8876 + 1).Prime := by
  apply prime_of_certificate 190501 8875 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_196621 : (196621 * 2 ^ 8652 + 1).Prime := by
  apply prime_of_certificate 196621 8651 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_203749 : (203749 * 2 ^ 13014 + 1).Prime := by
  apply prime_of_certificate 203749 13013 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_210917 : (210917 * 2 ^ 16251 + 1).Prime := by
  apply prime_of_certificate 210917 16250 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_224213 : (224213 * 2 ^ 8553 + 1).Prime := by
  apply prime_of_certificate 224213 8552 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_224777 : (224777 * 2 ^ 8891 + 1).Prime := by
  apply prime_of_certificate 224777 8890 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_235351 : (235351 * 2 ^ 13048 + 1).Prime := by
  apply prime_of_certificate 235351 13047 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_240713 : (240713 * 2 ^ 11497 + 1).Prime := by
  apply prime_of_certificate 240713 11496 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_243353 : (243353 * 2 ^ 9057 + 1).Prime := by
  apply prime_of_certificate 243353 9056 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_244609 : (244609 * 2 ^ 12050 + 1).Prime := by
  apply prime_of_certificate 244609 12049 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_256787 : (256787 * 2 ^ 11455 + 1).Prime := by
  apply prime_of_certificate 256787 11454 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_260251 : (260251 * 2 ^ 14556 + 1).Prime := by
  apply prime_of_certificate 260251 14555 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_264451 : (264451 * 2 ^ 11940 + 1).Prime := by
  apply prime_of_certificate 264451 11939 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_269153 : (269153 * 2 ^ 12377 + 1).Prime := by
  apply prime_of_certificate 269153 12376 3 (by decide) (by decide)
  decide +kernel

end ModCertificates

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1.H3 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨15030, by decide, ModCertificates.prime_80839⟩
  · exact ⟨12979, by decide, ModCertificates.prime_81269⟩
  · exact ⟨9656, by decide, ModCertificates.prime_93331⟩
  · exact ⟨9098, by decide, ModCertificates.prime_94069⟩
  · exact ⟨15880, by decide, ModCertificates.prime_98431⟩
  · exact ⟨10560, by decide, ModCertificates.prime_101911⟩
  · exact ⟨12340, by decide, ModCertificates.prime_110941⟩
  · exact ⟨11064, by decide, ModCertificates.prime_114751⟩
  · exact ⟨8774, by decide, ModCertificates.prime_123679⟩
  · exact ⟨8438, by decide, ModCertificates.prime_125719⟩
  · exact ⟨10069, by decide, ModCertificates.prime_163463⟩
  · exact ⟨9569, by decide, ModCertificates.prime_169193⟩
  · exact ⟨16177, by decide, ModCertificates.prime_173633⟩
  · exact ⟨8322, by decide, ModCertificates.prime_181879⟩
  · exact ⟨14890, by decide, ModCertificates.prime_182749⟩
  · exact ⟨8873, by decide, ModCertificates.prime_189773⟩
  · exact ⟨8876, by decide, ModCertificates.prime_190501⟩
  · exact ⟨8652, by decide, ModCertificates.prime_196621⟩
  · exact ⟨13014, by decide, ModCertificates.prime_203749⟩
  · exact ⟨16251, by decide, ModCertificates.prime_210917⟩
  · exact ⟨8553, by decide, ModCertificates.prime_224213⟩
  · exact ⟨8891, by decide, ModCertificates.prime_224777⟩
  · exact ⟨13048, by decide, ModCertificates.prime_235351⟩
  · exact ⟨11497, by decide, ModCertificates.prime_240713⟩
  · exact ⟨9057, by decide, ModCertificates.prime_243353⟩
  · exact ⟨12050, by decide, ModCertificates.prime_244609⟩
  · exact ⟨11455, by decide, ModCertificates.prime_256787⟩
  · exact ⟨14556, by decide, ModCertificates.prime_260251⟩
  · exact ⟨11940, by decide, ModCertificates.prime_264451⟩
  · exact ⟨12377, by decide, ModCertificates.prime_269153⟩
