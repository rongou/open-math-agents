import OMAReductions.R_mo_487119_R1_H2_R1
import Mathlib

/-!
Credit: @Ha-Yo-Han.
Assuming the terminal second coordinate is n forces it to increase by one at each
step. The resulting scalar trajectory starts at 1 and adds one plus its gcd with n.
If every other prime factor is 1 modulo the least prime p, the trajectory modulo p
cycles back to 1 at index (p^2-1)/2. This makes the required gcd at that index
divisible by p. Independently, bounded gcd computations exclude every integer with
exactly two prime factors, the smaller of which is 7, for all positive exponents.
The two remaining tasks distinguish two prime factors from at least three.

The minimum-increment fold argument follows @Stackcalw's work on the sibling step,
mo-487119.R1.H2.R1.H1. Earlier project work considered prime powers (#112016),
separated factors (#130888), and the exponent-one case 7q (#115594).
-/

namespace OMA.R_mo_487119_R1_H2_R1_H2_R3

-- The minimum-increment fold argument follows mo-487119.R1.H2.R1.H1.
lemma walk_coprime {n j : ℕ} (W : ℕ → ℕ) (hW0 : W 0 = 1)
    (hWs : ∀ j, W (j+1) = W j + 1 + Nat.gcd (W j) n)
    (hn : 1 ≤ n) (hend : OMA.S_mo_487119.finalB n = n)
    (hj : j < n - 1) : Nat.Coprime (2*n-1+W j) (2*j+1) := by

  let f (n : ℕ) (s : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
    (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
     s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1))

  let fold (n j : ℕ) : ℕ × ℕ := (List.range j).foldl (f n) (n, 1)

  have fold_succ (n j : ℕ) : fold n (j + 1) = f n (fold n j) j := by
    simp [fold, List.range_succ, List.foldl_append]

  have snd_ge (n : ℕ) (_hn : 1 ≤ n) : ∀ j ≤ n - 1, j + 1 ≤ (fold n j).2 := by
    intro j hj
    induction j with
    | zero =>
      simp [fold]
    | succ j ih =>
      rw [fold_succ]
      have ihv := ih (by omega)
      have hpos : 0 < Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) :=
        Nat.gcd_pos_of_pos_right _ (by
          have : 1 ≤ (fold n j).2 := by omega
          omega)
      have he : (f n (fold n j) j).2 =
          (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := rfl
      omega

  have snd_eq (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
      ∀ j ≤ n - 1, (fold n j).2 = j + 1 := by
    have hge := snd_ge n hn
    have key : ∀ t ≤ n - 1, (fold n ((n - 1) - t)).2 = (n - 1) - t + 1 := by
      intro t ht
      induction t with
      | zero =>
        simp only [Nat.sub_zero]
        omega
      | succ t ih =>
        set m := (n - 1) - (t + 1)
        have hm : m + 1 = (n - 1) - t := by omega
        have ihv := ih (by omega)
        rw [← hm] at ihv
        rw [fold_succ] at ihv
        have hpos : 0 < Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) :=
          Nat.gcd_pos_of_pos_right _ (by
            have : 1 ≤ (fold n m).2 := by
              have := hge m (by omega)
              omega
            omega)
        have he : (f n (fold n m) m).2 =
            (fold n m).2 +
              Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) := rfl
        have hgm := hge m (by omega)
        have hgoal : (fold n m).2 = m + 1 := by omega
        exact hgoal
    intro j hj
    have ht : (n - 1) - ((n - 1) - j) = j := by omega
    have hv := key ((n - 1) - j) (by omega)
    rw [ht] at hv
    exact hv

  have inc_one (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
      ∀ j < n - 1,
        Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1 := by
    intro j hj
    have h0 := snd_eq n hn hend j (by omega)
    have h1 := snd_eq n hn hend (j + 1) (by omega)
    rw [fold_succ] at h1
    have he : (f n (fold n j) j).2 =
        (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := rfl
    omega

  have walk_link :
      ∀ j ≤ n - 1, n ≤ (fold n j).1 ∧ (fold n j).1 - n + (j+1) = W j := by
    intro j hj
    induction j with
    | zero => simp [fold, hW0]
    | succ j ih =>
      obtain ⟨ha, hw⟩ := ih (by omega)
      have hb := snd_eq n hn hend j (by omega)
      have he : (fold n j).1 + (fold n j).2 = n + W j := by omega
      have hnext : (fold n (j+1)).1 = (fold n j).1 + Nat.gcd (W j) n := by
        rw [fold_succ]
        change _ + Nat.gcd ((fold n j).1 + (fold n j).2) ((fold n j).1 - n + (j+1)) = _
        rw [he, hw, Nat.gcd_comm (n + W j), Nat.gcd_add_self_right]
      rw [hnext, hWs]
      omega

  obtain ⟨ha, hw⟩ := walk_link j (by omega)
  have hb := snd_eq n hn hend j (by omega)
  have hg := inc_one n hn hend j hj
  rw [show (fold n j).2 + (j + 1) - 1 = 2*j+1 by omega] at hg
  have he : 2*n-1+W j = ((fold n j).1 + n - (j+1)) + (2*j+1) := by omega
  rw [he]
  change Nat.gcd _ _ = 1
  rw [Nat.gcd_comm _ (2*j+1), Nat.gcd_add_self_right, Nat.gcd_comm]
  exact hg

lemma walk_obstruction {n j p : ℕ} (W : ℕ → ℕ) (hW0 : W 0 = 1)
    (hWs : ∀ j, W (j+1) = W j + 1 + Nat.gcd (W j) n) (hn : 1 ≤ n) (hj : j < n-1)
    (hp : 1 < p) (hpn : p ∣ n) (ht : p ∣ 2*j+1)
    (hw : W j ≡ 1 [MOD p]) : OMA.S_mo_487119.finalB n ≠ n := by
  intro hend
  have h2n : 2*n ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpn 2)
  have he : 2*n-1+W j+1 = 2*n+W j := by omega
  have hplus : (2*n-1+W j)+1 ≡ 0+1 [MOD p] := he ▸ h2n.add hw
  have hz : 2*n-1+W j ≡ 0 [MOD p] := Nat.ModEq.add_right_cancel' 1 hplus
  have hdiv := Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp hz) ht
  have hc := walk_coprime W hW0 hWs hn hend hj
  rw [hc.gcd_eq_one] at hdiv
  exact (by omega : p ≠ 1) (Nat.dvd_one.mp hdiv)

lemma walk_block {n p a : ℕ} (W : ℕ → ℕ)
    (hWs : ∀ j, W (j+1) = W j + 1 + Nat.gcd (W j) n) (hp : p = 2*a+1) (hpn : p ∣ n)
    (hclass : ∀ d, d ∣ n → ¬ p ∣ d → d ≡ 1 [MOD p])
    (m : ℕ) (hm : W m ≡ 1 [MOD p]) : W (m+(a+1)) ≡ 1 [MOD p] := by
  have inside : ∀ r ≤ a, W (m+r) ≡ 2*r+1 [MOD p] := by
    intro r hr
    induction r with
    | zero => simpa using hm
    | succ r ih =>
      have hw := ih (by omega)
      have hnd : ¬ p ∣ W (m+r) := by
        intro hd
        have hd' := Nat.modEq_zero_iff_dvd.mp (hw.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
        have := Nat.le_of_dvd (by omega : 0 < 2*r+1) hd'
        omega
      have hg := hclass (Nat.gcd (W (m+r)) n) (Nat.gcd_dvd_right _ _)
        (fun hd => hnd (dvd_trans hd (Nat.gcd_dvd_left _ _)))
      rw [show m + (r+1) = (m+r)+1 by omega, hWs]
      convert (hw.add_right 1).add hg using 1
      omega
  have h0 : W (m+a) ≡ 0 [MOD p] := by
    have hw := inside a le_rfl
    rw [← hp] at hw
    exact hw.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have hg := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp h0) hpn)
  rw [show m + (a+1) = (m+a)+1 by omega, hWs]
  exact (h0.add_right 1).add hg

/-- An odd divisor with a single nonzero divisor residue forces a second-coordinate jump. -/
lemma finalB_ne_of_divisor_class {n p : ℕ} (hp : 1 < p) (hodd : Odd p)
    (hpn : p ∣ n) (hsize : p*p ≤ n)
    (hclass : ∀ d, d ∣ n → ¬ p ∣ d → d ≡ 1 [MOD p]) : OMA.S_mo_487119.finalB n ≠ n := by
  let W : ℕ → ℕ := Nat.rec 1 (fun _ w => w+1+Nat.gcd w n)
  have hWs (j : ℕ) : W (j+1) = W j + 1 + Nat.gcd (W j) n := rfl
  obtain ⟨a, ha⟩ := hodd
  have hpa : p = 2*a+1 := by omega
  have periods : ∀ t, W (t*(a+1)) ≡ 1 [MOD p] := by
    intro t
    induction t with
    | zero => rw [Nat.zero_mul]; rfl
    | succ t ih =>
      rw [Nat.succ_mul]
      exact walk_block W hWs hpa hpn hclass _ ih
  let j := (2*a)*(a+1)
  have hj : 2*j+1 = p*p := by dsimp [j]; rw [hpa]; ring
  have hn : 4 ≤ p*p := Nat.mul_self_le_mul_self (show 2 ≤ p by omega)
  apply walk_obstruction (j := j) W rfl hWs (by omega) (by omega) hp hpn
  · rw [hj]
    exact dvd_mul_right _ _
  · exact periods _


/-- The divisor-residue criterion can be tested on the prime factors of n. -/
lemma divisor_class_of_prime_class {n p : ℕ}
    (hclass : ∀ q, q.Prime → q ∣ n → q ≠ p → q ≡ 1 [MOD p]) :
    ∀ d, d ∣ n → ¬ p ∣ d → d ≡ 1 [MOD p] := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdn hpd
    by_cases hd0 : d = 0
    · exact (hpd (hd0 ▸ dvd_zero p)).elim
    by_cases hd1 : d = 1
    · rw [hd1]
    let q := d.minFac
    have hqp : q.Prime := Nat.minFac_prime hd1
    have hqd : q ∣ d := Nat.minFac_dvd d
    obtain ⟨z, hz⟩ := hqd
    have hzd : z ∣ d := ⟨q, by simpa only [mul_comm] using hz⟩
    have hzpos : 0 < z := by
      by_contra! hn
      exact hd0 (by simpa [show z = 0 by omega] using hz)
    have hzlt : z < d := by rw [hz]; nlinarith [hqp.two_le]
    have hzres := ih z hzlt (dvd_trans hzd hdn) (fun hd => hpd (dvd_trans hd hzd))
    have hqn : q ∣ d := ⟨z, hz⟩
    have hqres := hclass q hqp (dvd_trans hqn hdn) (fun h => hpd (h ▸ hqn))
    rw [hz]
    simpa only [mul_one] using hqres.mul hzres

lemma finalB_ne_of_prime_class {n p : ℕ} (hp : 1 < p) (hodd : Odd p)
    (hpn : p ∣ n) (hsize : p*p ≤ n)
    (hclass : ∀ q, q.Prime → q ∣ n → q ≠ p → q ≡ 1 [MOD p]) :
    OMA.S_mo_487119.finalB n ≠ n :=
  finalB_ne_of_divisor_class hp hodd hpn hsize (divisor_class_of_prime_class hclass)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma seed_certificates :
    ∃ certifies : ℕ → ℕ → ℕ → ℕ → ℕ → Bool,
      (∀ seed bound j d, certifies seed bound 0 j d = false) ∧
      (∀ seed bound fuel j d, certifies seed bound (fuel+1) j d =
        if Nat.gcd seed (Nat.gcd (2*j+1) (d-1)) > 1 then true
        else d < bound && certifies seed bound fuel (j+1) (d+1+Nat.gcd d seed)) ∧
      (∀ q : Fin 128, q.val.Prime → 7 < q.val →
        ∀ a b : Fin 5, 0 < a.val → 0 < b.val →
          certifies (7^a.val*q.val^b.val) 2401 60 0 1 = true) ∧
      (∀ a : Fin 5, 0 < a.val → certifies (7^a.val) 128 25 0 1 = true) := by
  let certifies (seed bound : ℕ) : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (fun _ _ => false) (fun _ next j d =>
      if Nat.gcd seed (Nat.gcd (2*j+1) (d-1)) > 1 then true
      else d < bound && next (j+1) (d+1+Nat.gcd d seed))
  refine ⟨certifies, by intros; rfl, by intros; rfl, ?_, ?_⟩
  · dsimp only [certifies]
    decide +kernel
  · dsimp only [certifies]
    decide +kernel

lemma certificate_sound (certifies : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hzero : ∀ seed bound j d, certifies seed bound 0 j d = false)
    (hsucc : ∀ seed bound fuel j d, certifies seed bound (fuel+1) j d =
      if Nat.gcd seed (Nat.gcd (2*j+1) (d-1)) > 1 then true
      else d < bound && certifies seed bound fuel (j+1) (d+1+Nat.gcd d seed))
    {n seed bound : ℕ} (hseed : seed ∣ n)
    (hstep : ∀ d, 0 < d → d < bound → Nat.gcd d n = Nat.gcd d seed)
    {fuel : ℕ} (enough : fuel ≤ n-1) (cert : certifies seed bound fuel 0 1 = true) :
    OMA.S_mo_487119.finalB n ≠ n := by
  let W : ℕ → ℕ := Nat.rec 1 (fun _ w => w+1+Nat.gcd w n)
  have hWs (j : ℕ) : W (j+1) = W j + 1 + Nat.gcd (W j) n := rfl
  have sound {k j d : ℕ} (hk : j+k ≤ n-1) (hw : W j = d) (hpos : 0 < d)
      (hc : certifies seed bound k j d = true) : OMA.S_mo_487119.finalB n ≠ n := by
    induction k generalizing j d with
    | zero => simp [hzero] at hc
    | succ k ih =>
      rw [hsucc] at hc
      split at hc
      · rename_i h
        let p := Nat.gcd seed (Nat.gcd (2*j+1) (d-1))
        have hp : p ∣ Nat.gcd (2*j+1) (d-1) := Nat.gcd_dvd_right _ _
        refine walk_obstruction W rfl hWs (by omega) (by omega) h
          ((Nat.gcd_dvd_left _ _).trans hseed) (hp.trans (Nat.gcd_dvd_left _ _)) ?_
        have hd := Nat.modEq_zero_iff_dvd.mpr (hp.trans (Nat.gcd_dvd_right _ _))
        simpa [hw, Nat.sub_add_cancel (by omega : 1 ≤ d)] using hd.add_right 1
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        apply ih (j := j+1) (d := d+1+Nat.gcd d seed) (by omega) _ (by omega) hc.2
        rw [hWs, hw, hstep d hpos hc.1]
  exact sound (j := 0) (d := 1) (by omega) rfl (by decide) cert

lemma gcd_pow_cap {p d : ℕ} (hp : p.Prime) (a k : ℕ) (hd : d < p^k) (hpos : 0 < d) :
    Nat.gcd d (p^a) = Nat.gcd d (p^(min a k)) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    obtain ⟨b, hba, hb⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p^a))
    have hbd := Nat.le_of_dvd hpos (Nat.gcd_dvd_left d (p^a))
    rw [hb] at hbd ⊢
    have hbk : b ≤ k := by
      by_contra! hn
      have := Nat.pow_le_pow_right hp.pos hn.le
      omega
    exact Nat.pow_dvd_pow p (le_min hba hbk)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.pow_dvd_pow p (min_le_left ..)))

lemma seven_two_prime_powers {q a b : ℕ} (hq : q.Prime) (h7q : 7 < q)
    (ha : 0 < a) (hb : 0 < b) : OMA.S_mo_487119.finalB (7^a*q^b) ≠ 7^a*q^b := by
  obtain ⟨certifies, hzero, hsucc, small_cert, pure_cert⟩ := seed_certificates
  have p7 : Nat.Prime 7 := by decide
  have hnd : ¬ q ∣ 7 := fun h => (not_le_of_gt h7q) (Nat.le_of_dvd (by decide) h)
  have cop := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd))
  have hsize : 60 < 7^a*q^b := by
    have hq11 : 11 ≤ q := by
      by_contra! h
      interval_cases q <;> norm_num at hq
    have hA : 7 ≤ 7^a := Nat.le_pow ha
    have hB : q ≤ q^b := Nat.le_pow hb
    nlinarith [Nat.mul_le_mul hA hB]
  let A : Fin 5 := ⟨min a 4, by omega⟩
  let B : Fin 5 := ⟨min b 4, by omega⟩
  have hA : 0 < A.val := by dsimp [A]; omega
  have hB : 0 < B.val := by dsimp [B]; omega
  have powCap : 7^A.val ∣ 7^a := Nat.pow_dvd_pow _ (min_le_left ..)
  have qpowCap : q^B.val ∣ q^b := Nat.pow_dvd_pow _ (min_le_left ..)
  by_cases hqsmall : q < 128
  · apply certificate_sound certifies hzero hsucc (Nat.mul_dvd_mul powCap qpowCap) (fuel := 60)
        (bound := 2401) _ (by omega)
        (small_cert ⟨q, hqsmall⟩ hq h7q A B hA hB)
    intro d hpos hd
    rw [Nat.Coprime.gcd_mul d ((cop.pow_left _).pow_right _),
        Nat.Coprime.gcd_mul d ((cop.pow_left _).pow_right _)]
    rw [gcd_pow_cap p7 a 4 hd (by omega), gcd_pow_cap hq b 4
      (lt_of_lt_of_le hd (by nlinarith [Nat.pow_le_pow_left (le_of_lt h7q) 4])) (by omega)]
  · apply certificate_sound certifies hzero hsucc (powCap.trans (dvd_mul_right _ _)) (fuel := 25)
        (bound := 128) _ (by omega) (pure_cert A hA)
    intro d hpos hd
    have copdq : d.Coprime q := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr
      (fun h => (by have := Nat.le_of_dvd (by omega : 0 < d) h; omega)))
    rw [Nat.Coprime.gcd_mul d ((cop.pow_left _).pow_right _), (copdq.pow_right b).gcd_eq_one,
        mul_one, gcd_pow_cap p7 a 4 (by norm_num; omega) (by omega)]

lemma two_prime_factorization {q n : ℕ} (hn : n ≠ 0)
    (support : ∀ r, r.Prime → r ∣ n → r = 7 ∨ r = q) :
    ∃ a b : ℕ, n = 7^a * q^b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, 0, by simp [hn1]⟩
    let r := n.minFac
    have hr : r.Prime := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ : r ∣ n := Nat.minFac_dvd n
    have hmpos : 0 < m := by
      by_contra! hz
      exact hn (by simpa [show m = 0 by omega] using hm)
    have hmlt : m < n := by rw [hm]; nlinarith [hr.two_le]
    have hmn : m ∣ n := ⟨r, by simpa [mul_comm] using hm⟩
    obtain ⟨a,b,hab⟩ := ih m hmlt (by omega) (fun s hs hsm => support s hs (hsm.trans hmn))
    rcases support r hr (Nat.minFac_dvd n) with h | h
    · exact ⟨a+1,b, by rw [hm, h, hab, pow_succ]; ring⟩
    · exact ⟨a,b+1, by rw [hm, h, hab, pow_succ]; ring⟩

lemma seven_two_prime_support {q n : ℕ} (hq : q.Prime) (h7q : 7 < q)
    (h7n : 7 ∣ n) (hqn : q ∣ n) (support : ∀ r, r.Prime → r ∣ n → r = 7 ∨ r = q) :
    OMA.S_mo_487119.finalB n ≠ n := by
  have hn : n ≠ 0 := by
    rintro rfl
    have := support 2 (by decide) (dvd_zero 2)
    omega
  obtain ⟨a,b,hab⟩ := two_prime_factorization hn support
  have h7 : Nat.Prime 7 := by decide
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, pow_zero, one_mul] at hab
    rw [hab] at h7n
    exact (Nat.prime_dvd_prime_iff_eq h7 hq).mp (h7.dvd_of_dvd_pow h7n) |> (by omega : 7 ≠ q)
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, pow_zero, mul_one] at hab
    rw [hab] at hqn
    exact (by omega : q ≠ 7) ((Nat.prime_dvd_prime_iff_eq hq h7).mp (hq.dvd_of_dvd_pow hqn))
  rw [hab]
  exact seven_two_prime_powers hq h7q ha hb

open OMA.S_mo_487119

/-- The two-prime case. The larger prime has a nontrivial residue modulo the smaller one. -/
def H1 : Prop :=
  ∀ n p q : ℕ, n % 2 = 1 → p.Prime → q.Prime → p < q → p ≠ 7 →
    p ∣ n → q ∣ n → ¬ q ≡ 1 [MOD p] →
    (∀ r, r.Prime → r ∣ n → r = p ∨ r = q) → finalB n ≠ n

/-- The remaining numbers with at least three distinct prime factors. -/
def H2 : Prop :=
  ∀ n q r : ℕ, n % 2 = 1 → q.Prime → q ∣ n → n.minFac < q →
    ¬ q ≡ 1 [MOD n.minFac] → r.Prime → r ∣ n → n.minFac < r → r ≠ q →
    finalB n ≠ n

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1.H2 := by
  intro two several n odd hn finish
  by_contra composite
  have positive : 0 < n := by omega
  have prime := Nat.minFac_prime hn
  have divides := Nat.minFac_dvd n
  have oddp : Odd n.minFac := prime.odd_of_ne_two (by
    intro h
    rw [h] at divides
    omega)
  by_cases same : ∀ q, q.Prime → q ∣ n → q ≠ n.minFac → q ≡ 1 [MOD n.minFac]
  · apply finalB_ne_of_prime_class prime.one_lt oddp divides _ same finish
    simpa only [pow_two] using Nat.minFac_sq_le_self positive composite
  push Not at same
  obtain ⟨q, qp, qn, ne, residue⟩ := same
  have smaller : n.minFac < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd qp.one_lt qn) ne.symm
  by_cases support : ∀ r, r.Prime → r ∣ n → r = n.minFac ∨ r = q
  · by_cases h7 : n.minFac = 7
    · rw [h7] at smaller divides support
      exact seven_two_prime_support qp smaller divides qn support finish
    · exact two n n.minFac q odd prime qp smaller h7 divides qn residue support finish
  · push Not at support
    obtain ⟨r, rp, rn, rne, rq⟩ := support
    have rlt := lt_of_le_of_ne (Nat.minFac_le_of_dvd rp.one_lt rn) rne.symm
    exact several n q r odd qp qn smaller residue rp rn rlt rq finish

end OMA.R_mo_487119_R1_H2_R1_H2_R3
