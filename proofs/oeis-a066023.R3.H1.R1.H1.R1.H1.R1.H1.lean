import OMAReductions.R_oeis_a066023_R3_H1_R1_H1_R1_H1_R1
import Mathlib

namespace ProofA066023H1

private def Fnat (n : ℕ) : ℕ := n * (n - 1) * (n ^ 4 + n ^ 2 + 1) + 1

private def Fmod (n d : ℕ) : ℕ :=
  let r := n % d
  (r * (r + d - 1) * (r ^ 4 + r ^ 2 + 1) + 1) % d

private lemma Fnat_mod_eq (n d : ℕ) (hn : 1 ≤ n) (hd : 0 < d) :
    Fnat n % d = Fmod n d := by
  have hr : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
  have h1 : n - 1 ≡ n % d + d - 1 [MOD d] := by
    have hlt : n % d < d := Nat.mod_lt n hd
    have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    change (n - 1) % d = (n % d + d - 1) % d
    by_cases h0 : n % d = 0
    · have hq : 1 ≤ n / d := by
        by_cases hq0 : n / d = 0
        · rw [hq0, Nat.mul_zero, h0, Nat.add_zero] at hdiv
          omega
        · exact Nat.one_le_iff_ne_zero.mpr hq0
      have hmul : d * (n / d) = d * (n / d - 1) + d := by
        conv_lhs => rw [← Nat.sub_add_cancel hq]
        rw [Nat.mul_add, Nat.mul_one]
      have hsub : n - 1 = d * (n / d - 1) + (d - 1) := by omega
      rw [hsub, h0, Nat.zero_add, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    · have hsub : n - 1 = d * (n / d) + (n % d - 1) := by omega
      rw [hsub, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      have h2 : n % d + d - 1 = (n % d - 1) + d := by omega
      rw [h2, Nat.add_mod_right]
  have hpow4 : n ^ 4 ≡ (n % d) ^ 4 [MOD d] := hr.pow 4
  have hpow2 : n ^ 2 ≡ (n % d) ^ 2 [MOD d] := hr.pow 2
  have hpoly : n ^ 4 + n ^ 2 + 1 ≡ (n % d) ^ 4 + (n % d) ^ 2 + 1 [MOD d] :=
    (hpow4.add hpow2).add rfl
  exact ((hr.mul h1).mul hpoly).add rfl

private def validPair (d r : ℕ) : Bool :=
  (d == 7 && r == 6) ||
  (d == 29 && (r == 4 || r == 5 || r == 6 || r == 9 || r == 13 || r == 22)) ||
  (d == 43 && (r == 2 || r == 8 || r == 22 || r == 27 || r == 32 || r == 39))

private def checkValidDR : Bool :=
  (List.range 44).all fun d =>
    if d < 2 then true
    else (List.range d).all fun r =>
      if (r * (r + d - 1) * (r ^ 4 + r ^ 2 + 1) + 1) % d == 0 then validPair d r else true

private lemma checkValidDR_true : checkValidDR = true := by decide

private lemma dvd_Fnat_imp_valid (n d : ℕ) (hn : 1 ≤ n) (hd2 : 2 ≤ d) (hd43 : d ≤ 43)
    (hdvd : d ∣ Fnat n) : validPair d (n % d) = true := by
  have hmod0 : Fnat n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [Fnat_mod_eq n d hn (by omega)] at hmod0
  have hdmem : d ∈ List.range 44 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp checkValidDR_true d hdmem
  have hnotlt : ¬ (d < 2) := by omega
  simp only [hnotlt, ↓reduceIte] at h1
  have hrmem : n % d ∈ List.range d := List.mem_range.mpr (Nat.mod_lt n (by omega))
  have h2 := List.all_eq_true.mp h1 (n % d) hrmem
  unfold Fmod at hmod0
  simp only [hmod0, beq_self_eq_true, ↓reduceIte] at h2
  exact h2

private def checkMod (m mask D : ℕ) : Bool := (mask >>> (D % m)) % 2 == 0

private lemma checkMod_sound (m mask : ℕ) (hm : 0 < m)
    (hmask : (List.range m).all (fun x => (mask >>> ((x * x) % m)) % 2 == 1) = true)
    (D : ℕ) (h : checkMod m mask D = true) (s : ℕ) : s * s ≠ D := by
  intro hs
  subst hs
  have h1 : (mask >>> ((s * s) % m)) % 2 = 0 := by
    simpa [checkMod] using h
  have hmod : (s * s) % m = ((s % m) * (s % m)) % m := Nat.mul_mod s s m
  have hlt : s % m < m := Nat.mod_lt s hm
  have hmem : s % m ∈ List.range m := List.mem_range.mpr hlt
  have hall := List.all_eq_true.mp hmask (s % m) hmem
  have h2 : (mask >>> (((s % m) * (s % m)) % m)) % 2 = 1 := by
    simpa using hall
  rw [hmod] at h1
  omega

private def modList : List (ℕ × ℕ) :=
  [(16, 531), (9, 147), (5, 19), (7, 23), (11, 571), (13, 5659),
   (17, 107287), (19, 199411), (23, 340831), (29, 332473075),
   (31, 303908791), (37, 96068509339), (41, 1870503675703),
   (43, 3678700564051), (47, 4626135339999), (53, 5310023542746835),
   (59, 156326468341437115)]

private lemma modList_valid :
    modList.all (fun p => (0 < p.1) && (List.range p.1).all (fun x => (p.2 >>> ((x * x) % p.1)) % 2 == 1)) = true := by
  decide

private def notSq (D : ℕ) : Bool :=
  modList.any (fun p => checkMod p.1 p.2 D)

private lemma notSq_sound (D : ℕ) (h : notSq D = true) (s : ℕ) : s * s ≠ D := by
  unfold notSq at h
  obtain ⟨⟨m, mask⟩, hmem, hchk⟩ := List.any_eq_true.mp h
  have hval := List.all_eq_true.mp modList_valid (m, mask) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  exact checkMod_sound m mask hval.1 hval.2 D hchk s

private def disc (d n c : ℕ) : ℕ :=
  let c0 := n * n * (n - 1) + (n - 1)
  let b1 := n * c0 - 1
  let Q := Fnat n / d
  b1 * b1 + 4 * n * (c0 + c * Q)

private def checkC (d n : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => notSq (disc d n (c + 1)) && checkC d n c

private lemma checkC_sound (d n k : ℕ) (h : checkC d n k = true) :
    ∀ c, 1 ≤ c → c ≤ k → notSq (disc d n c) = true := by
  induction k with
  | zero => intro c h1 h2; omega
  | succ k ih =>
    intro c h1 h2
    simp only [checkC, Bool.and_eq_true] at h
    by_cases hc : c = k + 1
    · rw [hc]; exact h.1
    · exact ih h.2 c h1 (by omega)

private def checkRow (d r : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    let n := d * q + r
    (if n < 3 then true else checkC d n (d - 1)) && checkRow d r q

private lemma checkRow_sound (d r m : ℕ) (h : checkRow d r m = true) :
    ∀ q < m, 3 ≤ d * q + r → checkC d (d * q + r) (d - 1) = true := by
  induction m with
  | zero => intro q hq; omega
  | succ m ih =>
    intro q hq h3
    simp only [checkRow, Bool.and_eq_true] at h
    by_cases hqm : q = m
    · rw [hqm] at h3 ⊢
      have h1 := h.1
      have hlt : ¬ (d * m + r < 3) := by omega
      simp [hlt] at h1
      exact h1
    · exact ih h.2 q (by omega) h3

private lemma ok_d7 : checkRow 7 6 7 = true := by decide

private lemma ok_d29_4 : checkRow 29 4 29 = true := by decide
private lemma ok_d29_5 : checkRow 29 5 29 = true := by decide
private lemma ok_d29_6 : checkRow 29 6 29 = true := by decide
private lemma ok_d29_9 : checkRow 29 9 29 = true := by decide
private lemma ok_d29_13 : checkRow 29 13 29 = true := by decide
private lemma ok_d29_22 : checkRow 29 22 29 = true := by decide

private lemma ok_d43_2 : checkRow 43 2 43 = true := by decide
private lemma ok_d43_8 : checkRow 43 8 43 = true := by decide
private lemma ok_d43_22 : checkRow 43 22 43 = true := by decide
private lemma ok_d43_27 : checkRow 43 27 43 = true := by decide
private lemma ok_d43_32 : checkRow 43 32 43 = true := by decide
private lemma ok_d43_39 : checkRow 43 39 43 = true := by decide

private lemma disc_not_sq (d n c s : ℕ) (hn3 : 3 ≤ n) (hd2 : 2 ≤ d) (hd43 : d ≤ 43)
    (hnd : n < d * d) (hdvd : d ∣ Fnat n) (hc1 : 1 ≤ c) (hcd : c < d) :
    s * s ≠ disc d n c := by
  have hval := dvd_Fnat_imp_valid n d (by omega) hd2 hd43 hdvd
  have hq : n / d < d := Nat.div_lt_of_lt_mul hnd
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hchk : checkC d n (d - 1) = true := by
    unfold validPair at hval
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hval
    rcases hval with (⟨rfl, hr⟩ | ⟨rfl, hr⟩) | ⟨rfl, hr⟩
    · rw [← hdiv, hr] at hn3 ⊢
      exact checkRow_sound 7 6 7 ok_d7 (n / 7) hq hn3
    · rcases hr with ((((hr | hr) | hr) | hr) | hr) | hr <;>
        (rw [← hdiv, hr] at hn3 ⊢)
      · exact checkRow_sound 29 4 29 ok_d29_4 (n / 29) hq hn3
      · exact checkRow_sound 29 5 29 ok_d29_5 (n / 29) hq hn3
      · exact checkRow_sound 29 6 29 ok_d29_6 (n / 29) hq hn3
      · exact checkRow_sound 29 9 29 ok_d29_9 (n / 29) hq hn3
      · exact checkRow_sound 29 13 29 ok_d29_13 (n / 29) hq hn3
      · exact checkRow_sound 29 22 29 ok_d29_22 (n / 29) hq hn3
    · rcases hr with ((((hr | hr) | hr) | hr) | hr) | hr <;>
        (rw [← hdiv, hr] at hn3 ⊢)
      · exact checkRow_sound 43 2 43 ok_d43_2 (n / 43) hq hn3
      · exact checkRow_sound 43 8 43 ok_d43_8 (n / 43) hq hn3
      · exact checkRow_sound 43 22 43 ok_d43_22 (n / 43) hq hn3
      · exact checkRow_sound 43 27 43 ok_d43_27 (n / 43) hq hn3
      · exact checkRow_sound 43 32 43 ok_d43_32 (n / 43) hq hn3
      · exact checkRow_sound 43 39 43 ok_d43_39 (n / 43) hq hn3
  exact notSq_sound (disc d n c) (checkC_sound d n (d - 1) hchk c hc1 (by omega)) s

private lemma main_aux (n : ℕ) (hn : 1 < n) (t d q4 q6 : ℤ)
    (ht : 2 ≤ t) (htu : t ≤ (n : ℤ) ^ 2 - n)
    (hd : 1 < d) (hq4 : 1 < q4) (hq6 : 1 < q6)
    (hprod : ((Fnat n : ℕ) : ℤ) = d * q4 * q6)
    (h4 : q4 ∣ t - (1 + -(n : ℤ) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3))
    (h6 : q6 ∣ t - (1 + -(n : ℤ) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3 +
      (-(n : ℤ)) ^ 4 + (-(n : ℤ)) ^ 5))
    (hnd : (n : ℤ) < d ^ 2) (hd43 : d ≤ 43) : False := by
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hFCast : ((Fnat n : ℕ) : ℤ) =
      1 + (-(n : ℤ)) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3 +
      (-(n : ℤ)) ^ 4 + (-(n : ℤ)) ^ 5 + (-(n : ℤ)) ^ 6 := by
    unfold Fnat
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  have hq6F : q6 ∣ 1 + (-(n : ℤ)) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3 +
      (-(n : ℤ)) ^ 4 + (-(n : ℤ)) ^ 5 + (-(n : ℤ)) ^ 6 := by
    rw [← hFCast, hprod]
    exact ⟨d * q4, by ring⟩
  have hA_dvd : q4 ∣ (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + t := by
    rwa [show (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + t =
      t - (1 + -(n : ℤ) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3) by ring]
  have hB_dvd : q6 ∣ (n : ℤ) * t - 1 := by
    rw [show (n : ℤ) * t - 1 =
      (n : ℤ) * (t - (1 + -(n : ℤ) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3 +
        (-(n : ℤ)) ^ 4 + (-(n : ℤ)) ^ 5)) -
      (1 + -(n : ℤ) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3 +
        (-(n : ℤ)) ^ 4 + (-(n : ℤ)) ^ 5 + (-(n : ℤ)) ^ 6) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h6 (n : ℤ)) hq6F
  obtain ⟨cZ, hcZ⟩ := mul_dvd_mul hA_dvd hB_dvd
  have hA_pos : 0 < (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + t := by
    have : (n : ℤ) ^ 3 - (n : ℤ) ^ 2 = (n : ℤ) ^ 2 * ((n : ℤ) - 1) := by ring
    have : 0 ≤ (n : ℤ) ^ 2 * ((n : ℤ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hB_pos : 0 < (n : ℤ) * t - 1 := by nlinarith
  have hq46_pos : 0 < q4 * q6 := by nlinarith
  have hcZ_pos : 0 < cZ := by nlinarith
  have hA_le : (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + t ≤ (n : ℤ) ^ 3 - 1 := by linarith
  have hB_le : (n : ℤ) * t - 1 ≤ (n : ℤ) ^ 3 - (n : ℤ) ^ 2 - 1 := by nlinarith
  have hAB_lt_F : ((n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + t) * ((n : ℤ) * t - 1) <
      ((Fnat n : ℕ) : ℤ) := by
    rw [hFCast]
    have hmul : ((n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + t) * ((n : ℤ) * t - 1) ≤
        ((n : ℤ) ^ 3 - 1) * ((n : ℤ) ^ 3 - (n : ℤ) ^ 2 - 1) :=
      mul_le_mul hA_le hB_le (le_of_lt hB_pos) (by linarith)
    have hdiff : (1 + (-(n : ℤ)) + (-(n : ℤ)) ^ 2 + (-(n : ℤ)) ^ 3 +
        (-(n : ℤ)) ^ 4 + (-(n : ℤ)) ^ 5 + (-(n : ℤ)) ^ 6) -
        ((n : ℤ) ^ 3 - 1) * ((n : ℤ) ^ 3 - (n : ℤ) ^ 2 - 1) =
        (n : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) + 1) - 1) := by ring
    have hpos : 0 < (n : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) + 1) - 1) := by
      have hsq : 4 ≤ (n : ℤ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hcZ_lt_d : cZ < d := by
    have : (q4 * q6) * cZ < d * (q4 * q6) := by
      calc (q4 * q6) * cZ = ((n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + t) * ((n : ℤ) * t - 1) := hcZ.symm
        _ < ((Fnat n : ℕ) : ℤ) := hAB_lt_F
        _ = d * (q4 * q6) := by rw [hprod]; ring
    nlinarith
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn2 : n = 2 := by omega
    subst hn2
    have h43 : (43 : ℤ) = d * q4 * q6 := by simpa [Fnat] using hprod
    have hd_dvd : d ∣ 43 := ⟨q4 * q6, by linarith⟩
    have hd_nat : d.toNat ∣ 43 := by
      have h1 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
      have h2 : ((d.toNat : ℤ) ∣ (43 : ℕ)) := by simpa [h1] using hd_dvd
      exact Int.ofNat_dvd.mp h2
    have hd_eq43 : d.toNat = 43 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 43)).mp hd_nat with h | h
      · omega
      · exact h
    have : d = 43 := by omega
    nlinarith
  let dN : ℕ := d.toNat
  let cN : ℕ := cZ.toNat
  let tN : ℕ := t.toNat
  let qN : ℕ := (q4 * q6).toNat
  have hdN : (dN : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hcN : (cN : ℤ) = cZ := Int.toNat_of_nonneg (by omega)
  have htN : (tN : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have hqN : (qN : ℤ) = q4 * q6 := Int.toNat_of_nonneg (by omega)
  have hprodN : Fnat n = dN * qN := by
    have : ((Fnat n : ℕ) : ℤ) = ((dN * qN : ℕ) : ℤ) := by
      push_cast
      rw [hdN, hqN]
      linarith
    exact_mod_cast this
  have hdvdN : dN ∣ Fnat n := ⟨qN, hprodN⟩
  have hQeq : Fnat n / dN = qN := by
    rw [hprodN, Nat.mul_div_right qN (by omega : 0 < dN)]
  have hsqZ : (2 * (n : ℤ) * (tN : ℤ) + ((n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) - 1)) ^ 2 =
      ((n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) - 1) ^ 2 +
      4 * (n : ℤ) * (((n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1) + (cN : ℤ) * (qN : ℤ)) := by
    have hAB' : ((n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 + (tN : ℤ)) * ((n : ℤ) * (tN : ℤ) - 1) =
        (cN : ℤ) * (qN : ℤ) := by
      rw [htN, hcN, hqN]
      linarith [hcZ]
    linear_combination 4 * (n : ℤ) * hAB'
  let c0N : ℕ := n * n * (n - 1) + (n - 1)
  let b1N : ℕ := n * c0N - 1
  have hc0_cast : (c0N : ℤ) = (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) - 1 := by
    dsimp [c0N]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  have hb1_cast : (b1N : ℤ) = (n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) - 1 := by
    dsimp [b1N]
    have h1 : 1 ≤ n * c0N := by
      have hc0pos : 1 ≤ c0N := by dsimp [c0N]; omega
      exact Nat.mul_pos (by omega) hc0pos
    rw [Nat.cast_sub h1, Nat.cast_mul, hc0_cast]
    ring
  let sN : ℕ := 2 * n * tN + b1N
  have hs_eq : sN * sN = disc dN n cN := by
    have hZ : ((sN * sN : ℕ) : ℤ) = ((disc dN n cN : ℕ) : ℤ) := by
      unfold disc
      rw [hQeq]
      dsimp [sN]
      rw [← hb1_cast, ← hc0_cast] at hsqZ
      dsimp [b1N, c0N] at hsqZ ⊢
      linear_combination hsqZ
    exact_mod_cast hZ
  have hndN : n < dN * dN := by
    have : (n : ℤ) < (dN : ℤ) * (dN : ℤ) := by rw [hdN, ← sq]; exact hnd
    exact_mod_cast this
  exact disc_not_sq dN n cN sN hn3 (by omega) (by omega) hndN hdvdN (by omega) (by omega) hs_eq

end ProofA066023H1

theorem OMA.solution : OMA.R_oeis_a066023_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro n m hn _ _
  dsimp only
  intro _ _ _ _ t k d q4 q6 _ ht htu _ _ hd hq4 hq6 hprod _ h4 h6 _ _ hnd _ hd43 _
  exact ProofA066023H1.main_aux n hn t d q4 q6 ht htu hd hq4 hq6 hprod h4 h6 hnd hd43
