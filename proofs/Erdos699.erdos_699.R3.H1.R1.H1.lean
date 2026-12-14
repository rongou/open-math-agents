import OMAReductions.R_Erdos699_erdos_699_R3_H1_R1

/-!
# Erdős 699, band `3 * i < j ≤ 4 * i`, finite range `i < 50000`

Proves `OMA.R_Erdos699_erdos_699_R3_H1_R1.H1` using a wheel-210 prime-counting bound
(`35 * π'(x) ≤ 8 * x` for `x ≥ 202`), giving `n ^ 27 ≤ j ^ 35` and `n < 7,578,001`,
combined with a kernel-checked sparse prime chain (odd trial division up to `22,797` and
7-smooth Pocklington certificates above) and a compact carry-witness table for `i ≤ 33`.
-/

namespace OMA.P_Erdos699_R3_H1_R1_H1

/- ### Wheel-210 prime-counting bound: `35 * π'(x) ≤ 8 * x` for `x ≥ 202` -/

private def smallPrimes11 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def sieve11 (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes11.all (fun d => decide (m ≤ d) || (m % d != 0))

private theorem smallPrimes11_gt_one : ∀ d ∈ smallPrimes11, 1 < d := by decide

private theorem prime_imp_sieve11 {m : ℕ} (hm : m.Prime) : sieve11 m = true := by
  simp only [sieve11, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hm.two_le, fun d hd => ?_⟩
  by_cases hmd : m ≤ d
  · exact Or.inl hmd
  · right
    intro hmod
    exact E699B3.not_prime_of_dvd (smallPrimes11_gt_one d hd) (by omega)
      (Nat.dvd_of_mod_eq_zero hmod) hm

private def checkBound : ℕ → ℕ → ℕ → Bool
  | 0, x, c => decide (x < 202 || 35 * c ≤ 8 * x) && decide (c ≤ 176)
  | fuel + 1, x, c =>
    decide (x < 202 || 35 * c ≤ 8 * x) &&
    checkBound fuel (x + 1) (if sieve11 x then c + 1 else c)

private theorem checkBound_sound : ∀ (fuel x c : ℕ),
    Nat.primeCounting' x ≤ c → checkBound fuel x c = true →
    (∀ y, x ≤ y → y ≤ x + fuel → 202 ≤ y → 35 * Nat.primeCounting' y ≤ 8 * y) ∧
    Nat.primeCounting' (x + fuel) ≤ 176
  | 0, x, c, hxc, hcb => by
    simp only [checkBound, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcb
    refine ⟨fun y hxy hyx h202 => ?_, by rw [add_zero]; omega⟩
    have hy : y = x := by omega
    subst hy
    rcases hcb.1 with h | h <;> omega
  | fuel + 1, x, c, hxc, hcb => by
    simp only [checkBound, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcb
    have hstep : Nat.primeCounting' (x + 1) ≤ (if sieve11 x then c + 1 else c) := by
      unfold Nat.primeCounting' at hxc ⊢
      rw [Nat.count_succ]
      split_ifs with hp hs hs
      · omega
      · exact absurd (prime_imp_sieve11 hp) (by simp [hs])
      · omega
      · omega
    obtain ⟨ih1, ih2⟩ := checkBound_sound fuel (x + 1) (if sieve11 x then c + 1 else c) hstep hcb.2
    refine ⟨fun y hxy hyf h202 => ?_, ?_⟩
    · by_cases hyx : y = x
      · subst hyx; rcases hcb.1 with h | h <;> omega
      · exact ih1 y (by omega) (by omega) h202
    · rwa [show x + (fuel + 1) = x + 1 + fuel by omega]

private theorem checkBound_ok : checkBound 1050 0 0 = true := by decide +kernel

private theorem coprime210_card :
    ((Finset.range 210).filter (fun k => Nat.Coprime k 210)).card = 48 := by decide +kernel

private theorem wheel210_block (m : ℕ) :
    Nat.count (fun k => (210 * (m + 1) + k).Prime) 210 ≤ 48 := by
  rw [Nat.count_eq_card_filter_range, ← coprime210_card]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have hcop : Nat.Coprime (210 * (m + 1) + k) 210 := by
    rw [hk.2.coprime_iff_not_dvd]
    intro hd
    have hle : 210 * (m + 1) + k ≤ 210 := Nat.le_of_dvd (by norm_num) hd
    have heq : 210 * (m + 1) + k = 210 := by omega
    rw [heq] at hk
    exact E699B3.not_prime_of_dvd (p := 2) (by norm_num) (by norm_num) (by norm_num) hk.2
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_mul_left_add_right, Nat.gcd_comm] at hcop
  exact hcop

private theorem wheel210_step (m : ℕ) :
    Nat.primeCounting' (210 * (m + 1) + 210) ≤ Nat.primeCounting' (210 * (m + 1)) + 48 := by
  unfold Nat.primeCounting'
  rw [Nat.count_add]
  have := wheel210_block m
  omega

private theorem prime_bound_210 {x : ℕ} (hx : 202 ≤ x) : 35 * Nat.primeCounting' x ≤ 8 * x := by
  obtain ⟨hsmall, h1050⟩ := checkBound_sound 1050 0 0 (by simp [Nat.primeCounting']) checkBound_ok
  by_cases hle : x ≤ 1050
  · exact hsmall x (Nat.zero_le x) (by omega) hx
  · have base : ∀ m : ℕ, Nat.primeCounting' (210 * (m + 5)) ≤ 48 * (m + 5) - 64 := by
      intro m
      induction m with
      | zero => simpa using h1050
      | succ m ih =>
        have h := wheel210_step (m + 4)
        rw [show 210 * (m + 4 + 1) + 210 = 210 * (m + 1 + 5) by ring,
          show 210 * (m + 4 + 1) = 210 * (m + 5) by ring] at h
        omega
    have h := base (x / 210 + 1 - 5)
    rw [show x / 210 + 1 - 5 + 5 = x / 210 + 1 by omega] at h
    have h' := Nat.monotone_primeCounting' (show x ≤ 210 * (x / 210 + 1) by omega)
    omega

private theorem pow35_bound {n i j c : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hc : 35 * c ≤ 8 * i)
    (h : n ^ i ≤ n ^ c * j ^ i) : n ^ 27 ≤ j ^ 35 := by
  have h6 : n ^ (8 * i) * (n ^ 27) ^ i ≤ n ^ (8 * i) * (j ^ 35) ^ i :=
    calc n ^ (8 * i) * (n ^ 27) ^ i = (n ^ i) ^ 35 := by ring
      _ ≤ (n ^ c * j ^ i) ^ 35 := Nat.pow_le_pow_left h 35
      _ = n ^ (35 * c) * (j ^ 35) ^ i := by ring
      _ ≤ n ^ (8 * i) * (j ^ 35) ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hc)
  have h7 : (n ^ 27) ^ i ≤ (j ^ 35) ^ i := Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hn)
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h7

/- ### Kernel-checked primality: odd trial division and 7-smooth Pocklington -/

private def primeB (p : ℕ) : Bool :=
  decide (p = 2) || (decide (3 ≤ p) && (p % 2 != 0) &&
    (List.range ((Nat.sqrt p - 1) / 2)).all (fun k => p % (2 * k + 3) != 0))

private theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hdiv⟩
  · exact Nat.prime_two
  · rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun m hm2 hms hd => ?_⟩
    by_cases hev : m % 2 = 0
    · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hev
      exact hodd (Nat.mod_eq_zero_of_dvd (dvd_trans h2m hd))
    · have hk : (m - 3) / 2 < (Nat.sqrt p - 1) / 2 := by omega
      have hm_eq : 2 * ((m - 3) / 2) + 3 = m := by omega
      exact hdiv ((m - 3) / 2) hk (by rw [hm_eq]; exact Nat.mod_eq_zero_of_dvd hd)

private def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then (pm f (b * b % m) (e / 2) m) * b % m
    else pm f (b * b % m) (e / 2) m

private theorem pm_eq : ∀ (f b e m : ℕ), e < 2 ^ f → pm f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | f + 1, b, e, m, h => by
    have ih := pm_eq f (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    unfold pm
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih, key, h1, pow_one, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h2 : e % 2 = 0 := by omega
      rw [ih, key, h2, pow_zero, mul_one, ← Nat.pow_mod]

private def pockOK (p a e2 e3 e5 e7 : ℕ) : Bool :=
  let F := 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7
  decide (3 ≤ p) && decide (p < 2 ^ 24) &&
  decide (p < (F + 1) * (F + 1)) && ((p - 1) % F == 0) &&
  (pm 24 a (p - 1) p == 1) &&
  (decide (e2 = 0) || (Nat.gcd (pm 24 a ((p - 1) / 2) p - 1) p == 1)) &&
  (decide (e3 = 0) || (Nat.gcd (pm 24 a ((p - 1) / 3) p - 1) p == 1)) &&
  (decide (e5 = 0) || (Nat.gcd (pm 24 a ((p - 1) / 5) p - 1) p == 1)) &&
  (decide (e7 = 0) || (Nat.gcd (pm 24 a ((p - 1) / 7) p - 1) p == 1))

private theorem pow_ne_one_of_gcd_eq_one {p r a k : ℕ} (hp : 3 ≤ p) (hr : r.Prime) (hrp : r ∣ p)
    (hg : Nat.gcd (a ^ k % p - 1) p = 1) : ((a : ZMod r) ^ k) ≠ 1 := by
  intro h1
  have hmodr : a ^ k % r = 1 := (E699Luc.zmod_pow_eq_one hr.two_le).1 h1
  set v := a ^ k % p
  have hv0 : 1 ≤ v := by
    by_contra hv
    have hvz : v = 0 := by omega
    rw [hvz] at hg
    simp at hg
    omega
  have hvr : v % r = 1 := by
    rw [Nat.mod_mod_of_dvd _ hrp, hmodr]
  have hrv : r ∣ v - 1 := by
    have hdiv : v = r * (v / r) + v % r := (Nat.div_add_mod v r).symm
    have : v - 1 = r * (v / r) := by omega
    exact ⟨v / r, this⟩
  have hr1 : r ∣ 1 := hg ▸ Nat.dvd_gcd hrv hrp
  exact hr.not_dvd_one hr1

private theorem prime_pow_dvd_orderOf {M : Type*} [Monoid M] {x : M} {q e m : ℕ}
    (hq : q.Prime) (hqe : q ^ e ∣ m) (hord : orderOf x ∣ m)
    (hne : e = 0 ∨ x ^ (m / q) ≠ 1) : q ^ e ∣ orderOf x := by
  rcases hne with rfl | hne
  · simp
  · obtain ⟨k, hk⟩ := hord
    have hqnk : ¬ q ∣ k := by
      intro hqk
      obtain ⟨k', rfl⟩ := hqk
      have hmq : m / q = orderOf x * k' := by
        rw [hk, show orderOf x * (q * k') = q * (orderOf x * k') by ring,
          Nat.mul_div_cancel_left _ hq.pos]
      exact hne (orderOf_dvd_iff_pow_eq_one.1 ⟨k', hmq⟩)
    have hcop : Nat.Coprime (q ^ e) k := (hq.coprime_iff_not_dvd.2 hqnk).pow_left e
    rw [hk] at hqe
    exact hcop.dvd_of_dvd_mul_right hqe

private theorem pockOK_sound {p a e2 e3 e5 e7 : ℕ} (h : pockOK p a e2 e3 e5 e7 = true) :
    p.Prime := by
  simp only [pockOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h3, h24⟩, hsq⟩, hFdvd⟩, h1⟩, h2⟩, h3'⟩, h5⟩, h7⟩ := h
  set F := 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7
  have hFp : F ∣ p - 1 := Nat.dvd_of_mod_eq_zero hFdvd
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 24 := fun k hk => by omega
  rw [pm_eq 24 _ _ _ (hlt _ le_rfl)] at h1
  have hr_ge : ∀ r : ℕ, r.Prime → r ∣ p → F + 1 ≤ r := by
    intro r hr hrp
    have : Fact r.Prime := ⟨hr⟩
    set x : ZMod r := (a : ZMod r)
    have hx1 : x ^ (p - 1) = 1 := by
      rw [E699Luc.zmod_pow_eq_one hr.two_le, ← Nat.mod_mod_of_dvd _ hrp, h1,
        Nat.mod_eq_of_lt hr.one_lt]
    have hx0 : x ≠ 0 := by
      intro hx
      rw [hx, zero_pow (by omega)] at hx1
      exact zero_ne_one hx1
    have hord_p : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one hx1
    have hord_r : orderOf x ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
    have hd2 : 2 ^ e2 ∣ orderOf x := by
      refine prime_pow_dvd_orderOf Nat.prime_two (dvd_trans ⟨3 ^ e3 * 5 ^ e5 * 7 ^ e7, by ring⟩ hFp) hord_p ?_
      rcases h2 with he | hg
      · exact Or.inl he
      · rw [pm_eq 24 _ _ _ (hlt _ (Nat.div_le_self _ _))] at hg
        exact Or.inr (pow_ne_one_of_gcd_eq_one h3 hr hrp hg)
    have hd3 : 3 ^ e3 ∣ orderOf x := by
      refine prime_pow_dvd_orderOf Nat.prime_three (dvd_trans ⟨2 ^ e2 * 5 ^ e5 * 7 ^ e7, by ring⟩ hFp) hord_p ?_
      rcases h3' with he | hg
      · exact Or.inl he
      · rw [pm_eq 24 _ _ _ (hlt _ (Nat.div_le_self _ _))] at hg
        exact Or.inr (pow_ne_one_of_gcd_eq_one h3 hr hrp hg)
    have hd5 : 5 ^ e5 ∣ orderOf x := by
      refine prime_pow_dvd_orderOf Nat.prime_five (dvd_trans ⟨2 ^ e2 * 3 ^ e3 * 7 ^ e7, by ring⟩ hFp) hord_p ?_
      rcases h5 with he | hg
      · exact Or.inl he
      · rw [pm_eq 24 _ _ _ (hlt _ (Nat.div_le_self _ _))] at hg
        exact Or.inr (pow_ne_one_of_gcd_eq_one h3 hr hrp hg)
    have hd7 : 7 ^ e7 ∣ orderOf x := by
      refine prime_pow_dvd_orderOf (by norm_num) (dvd_trans ⟨2 ^ e2 * 3 ^ e3 * 5 ^ e5, by ring⟩ hFp) hord_p ?_
      rcases h7 with he | hg
      · exact Or.inl he
      · rw [pm_eq 24 _ _ _ (hlt _ (Nat.div_le_self _ _))] at hg
        exact Or.inr (pow_ne_one_of_gcd_eq_one h3 hr hrp hg)
    have hc23 : Nat.Coprime (2 ^ e2) (3 ^ e3) := (by decide : Nat.Coprime 2 3).pow e2 e3
    have hd23 : 2 ^ e2 * 3 ^ e3 ∣ orderOf x := hc23.mul_dvd_of_dvd_of_dvd hd2 hd3
    have hc235 : Nat.Coprime (2 ^ e2 * 3 ^ e3) (5 ^ e5) :=
      ((by decide : Nat.Coprime 2 5).pow e2 e5).mul_left ((by decide : Nat.Coprime 3 5).pow e3 e5)
    have hd235 : 2 ^ e2 * 3 ^ e3 * 5 ^ e5 ∣ orderOf x := hc235.mul_dvd_of_dvd_of_dvd hd23 hd5
    have hc2357 : Nat.Coprime (2 ^ e2 * 3 ^ e3 * 5 ^ e5) (7 ^ e7) :=
      (((by decide : Nat.Coprime 2 7).pow e2 e7).mul_left ((by decide : Nat.Coprime 3 7).pow e3 e7)).mul_left
        ((by decide : Nat.Coprime 5 7).pow e5 e7)
    have hFd : F ∣ orderOf x := hc2357.mul_dvd_of_dvd_of_dvd hd235 hd7
    have hFr : F ∣ r - 1 := dvd_trans hFd hord_r
    have hr2 : 2 ≤ r := hr.two_le
    have hle : F ≤ r - 1 := Nat.le_of_dvd (by omega) hFr
    omega
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun m hm2 hms hd => ?_⟩
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hrd : m.minFac ∣ p := dvd_trans (Nat.minFac_dvd m) hd
  have hrm : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hge := hr_ge m.minFac hrp hrd
  have hle : m.minFac * m.minFac ≤ p :=
    calc m.minFac * m.minFac ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul (le_trans hrm hms) (le_trans hrm hms)
      _ ≤ p := Nat.sqrt_le p
  have hge2 : (F + 1) * (F + 1) ≤ m.minFac * m.minFac := Nat.mul_le_mul hge hge
  omega

/- ### Carry witness, pairsAll cover, and small-`i` (`i ≤ 33`) table -/

private def carryB (n k p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, pe => decide (n % pe < k % pe) || carryB n k p f (pe * p)

private theorem carryB_sound {n k p : ℕ} : ∀ (f e : ℕ), 0 < e → carryB n k p f (p ^ e) = true →
    ∃ e', 0 < e' ∧ n % p ^ e' < k % p ^ e'
  | 0, e, _, h => by simp [carryB] at h
  | f + 1, e, he, h => by
    simp only [carryB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨e, he, h⟩
    · rw [← pow_succ] at h
      exact carryB_sound f (e + 1) (by omega) h

private def witnessB (L : List ℕ) (n i j : ℕ) : Bool :=
  L.any fun p => decide (i ≤ p) && carryB n i p 12 (p ^ 1) && carryB n j p 12 (p ^ 1)

private theorem witnessB_sound {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) {n i j : ℕ} (hin : i ≤ n)
    (hjn : j ≤ n) (h : witnessB L n i j = true) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  simp only [witnessB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ⟨hip, hci⟩, hcj⟩ := h
  obtain ⟨a, ha, ha'⟩ := carryB_sound 12 1 one_pos hci
  obtain ⟨b, hb, hb'⟩ := carryB_sound 12 1 one_pos hcj
  exact ⟨p, hL p hp, hip, Nat.dvd_gcd (E699B3.dvd_choose_of_digit (hL p hp) hin ha ha')
    (E699B3.dvd_choose_of_digit (hL p hp) hjn hb hb')⟩

private def pairsAll (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | a :: b :: rest => P a b && pairsAll P (b :: rest)
  | _ => true

private theorem pairsAll_append (P : ℕ → ℕ → Bool) : ∀ (L1 L2 : List ℕ),
    pairsAll P L1 = true → pairsAll P L2 = true →
    (∀ a b, L1.getLast? = some a → L2.head? = some b → P a b = true) →
    pairsAll P (L1 ++ L2) = true
  | [], L2, _, h2, _ => by simpa using h2
  | [a], [], _, _, _ => by simp [pairsAll]
  | [a], b :: rest, _, h2, hlink => by
    simp only [List.singleton_append, pairsAll, Bool.and_eq_true]
    exact ⟨hlink a b (by simp) (by simp), h2⟩
  | a :: b :: rest, L2, h1, h2, hlink => by
    simp only [List.cons_append, pairsAll, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, pairsAll_append P (b :: rest) L2 h1.2 h2 fun x y hx hy => ?_⟩
    exact hlink x y (by simpa [List.getLast?_cons_cons] using hx) hy

private theorem cover (P : ℕ → ℕ → Bool) (n : ℕ) : ∀ (L : List ℕ) (a : ℕ), pairsAll P (a :: L) = true →
    a ≤ n → (∃ b ∈ L, n < b) → ∃ a' ∈ a :: L, ∃ b, a' ≤ n ∧ n < b ∧ P a' b = true
  | [], a, _, _, ⟨b, hb, _⟩ => by simp at hb
  | b :: rest, a, h, han, hex => by
    simp only [pairsAll, Bool.and_eq_true] at h
    by_cases hnb : n < b
    · exact ⟨a, by simp, b, han, hnb, h.1⟩
    · have hex' : ∃ c ∈ rest, n < c := by
        obtain ⟨c, hc, hnc⟩ := hex
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact ⟨c, hc, hnc⟩
      obtain ⟨a', ha', b', h1, h2, h3⟩ := cover P n rest b h.2 (by omega) hex'
      exact ⟨a', List.mem_cons_of_mem _ ha', b', h1, h2, h3⟩

private def W67 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
private theorem W67_ok : W67.all primeB = true := by decide +kernel
private theorem W67_prime : ∀ p ∈ W67, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 W67_ok p hp)

private def pcT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11]
private def maxNT : List ℕ := [0, 4, 8, 41, 256, 147, 576, 340, 1024, 632, 467, 382, 762, 614, 1146, 919, 776, 679, 1094, 950, 1485, 1283, 1136, 1025, 1484, 1333, 1215, 1122, 1046, 985, 1314, 1231, 1625, 1516]

private def checkPcT : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, x, c => decide (c ≤ pcT.getD x 0) && checkPcT fuel (x + 1) (if sieve11 x then c + 1 else c)

private theorem checkPcT_sound : ∀ (fuel x c : ℕ), Nat.primeCounting' x ≤ c → checkPcT fuel x c = true →
    ∀ y, x ≤ y → y < x + fuel → Nat.primeCounting' y ≤ pcT.getD y 0
  | 0, x, c, _, _, y, hxy, hyx => by omega
  | fuel + 1, x, c, hxc, hcb, y, hxy, hyf => by
    simp only [checkPcT, Bool.and_eq_true, decide_eq_true_eq] at hcb
    by_cases hyx : y = x
    · subst hyx; omega
    · have hstep : Nat.primeCounting' (x + 1) ≤ (if sieve11 x then c + 1 else c) := by
        unfold Nat.primeCounting' at hxc ⊢; rw [Nat.count_succ]
        split_ifs with hp hs hs
        · omega
        · exact absurd (prime_imp_sieve11 hp) (by simp [hs])
        · omega
        · omega
      exact checkPcT_sound fuel (x + 1) _ hstep hcb.2 y (by omega) (by omega)

private theorem checkPcT_ok : checkPcT 34 0 0 = true := by decide +kernel

private theorem pcT_ge {i : ℕ} (hi : i < 34) : Nat.primeCounting' i ≤ pcT.getD i 0 :=
  checkPcT_sound 34 0 0 (by simp [Nat.primeCounting']) checkPcT_ok i (Nat.zero_le i) (by omega)

private theorem maxNT_ok :
    (List.range' 1 33).all (fun i => decide ((4 * i) ^ i < (maxNT.getD i 0 + 1) ^ (i - pcT.getD i 0)) &&
      decide (maxNT.getD i 0 ≤ 1625)) = true := by decide +kernel

private def tableOK (a b : ℕ) : Bool :=
  (List.range (b - a)).all fun d =>
    let n := a + d
    (List.range' 1 (min d 33)).all fun i =>
      !decide (n ≤ maxNT.getD i 0) ||
      let lo := max (3 * i + 1) (Nat.sqrt n)
      let hi := min (4 * i) (n / 2)
      (List.range' lo (hi + 1 - lo)).all fun j =>
        witnessB W67 n i j

private theorem tableOK_sound {a b n i j : ℕ} (h : tableOK a b = true) (han : a ≤ n)
    (hnb : n < b) (hi : 1 ≤ i) (hi33 : i ≤ 33) (hia : a + i ≤ n) (hnm : n ≤ maxNT.getD i 0)
    (hj3 : 3 * i < j) (hj4 : j ≤ 4 * i) (hjn : j ≤ n / 2) (hsq : n ≤ j ^ 2) :
    witnessB W67 n i j = true := by
  simp only [tableOK, List.all_eq_true, List.mem_range, List.mem_range'_1, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  have hs : Nat.sqrt n ≤ j :=
    calc Nat.sqrt n ≤ Nat.sqrt (j ^ 2) := Nat.sqrt_le_sqrt hsq
      _ = j := Nat.sqrt_eq' j
  have h1 := h (n - a) (by omega) i (by omega)
  rw [show a + (n - a) = n by omega] at h1
  rcases h1 with hbad | h2
  · exact absurd hnm hbad
  · exact h2 j (by omega)

private def gapOK (a b : ℕ) : Bool :=
  decide (b - a - 1 ≤ 33) ||
  (decide (a ≤ 22797) && decide (64 * (b - a - 1) ^ 3 < a ^ 2) && decide ((4 * (b - a - 1)) ^ 35 < a ^ 27)) ||
  (decide (22797 < a) && decide ((4 * (b - a - 1)) ^ 35 < a ^ 27))

/- ### Certified prime chain chunks -/

private def S0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]
private theorem S0_ok : S0.all primeB = true := by decide +kernel
private theorem S0_prime : ∀ p ∈ S0, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 S0_ok p hp)
private theorem S0_tab : pairsAll tableOK (2 :: S0) = true := by decide +kernel
private theorem S0_gap : pairsAll gapOK (2 :: S0) = true := by decide +kernel

private def S1 : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739]
private theorem S1_ok : S1.all primeB = true := by decide +kernel
private theorem S1_prime : ∀ p ∈ S1, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 S1_ok p hp)
private theorem S1_tab : pairsAll tableOK S1 = true := by decide +kernel
private theorem S1_gap : pairsAll gapOK S1 = true := by decide +kernel

private def S2 : List ℕ := [743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193]
private theorem S2_ok : S2.all primeB = true := by decide +kernel
private theorem S2_prime : ∀ p ∈ S2, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 S2_ok p hp)
private theorem S2_tab : pairsAll tableOK S2 = true := by decide +kernel
private theorem S2_gap : pairsAll gapOK S2 = true := by decide +kernel

private def S3 : List ℕ := [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627]
private theorem S3_ok : S3.all primeB = true := by decide +kernel
private theorem S3_prime : ∀ p ∈ S3, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 S3_ok p hp)
private theorem S3_tab : pairsAll tableOK S3 = true := by decide +kernel
private theorem S3_gap : pairsAll gapOK S3 = true := by decide +kernel

private def M0 : List ℕ := [1657, 1693, 1723, 1759, 1789, 1823, 1861, 1889, 1913, 1951, 1987, 2027, 2063, 2099, 2137, 2179, 2221, 2251, 2293, 2333, 2377, 2417, 2459, 2503, 2549, 2593, 2633, 2677, 2719, 2767, 2803, 2851, 2897, 2939, 2971, 3023, 3067, 3119, 3169, 3221, 3271, 3323, 3373, 3413, 3469, 3527, 3583, 3637, 3697, 3739, 3797, 3853, 3911, 3967, 4027, 4091, 4153, 4217, 4283, 4349, 4409, 4463, 4523, 4591, 4657, 4723, 4793, 4861, 4933, 5003, 5077, 5147, 5209, 5281, 5351]
private theorem M0_ok : M0.all primeB = true := by decide +kernel
private theorem M0_prime : ∀ p ∈ M0, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 M0_ok p hp)
private theorem M0_gap : pairsAll gapOK M0 = true := by decide +kernel

private def M1 : List ℕ := [5419, 5483, 5557, 5623, 5701, 5779, 5857, 5939, 6011, 6091, 6173, 6257, 6337, 6421, 6491, 6577, 6661, 6737, 6827, 6917, 7001, 7079, 7159, 7247, 7333, 7417, 7507, 7603, 7699, 7793, 7883, 7963, 8059, 8147, 8243, 8329, 8431, 8527, 8629, 8731, 8837, 8941, 9049, 9157, 9257, 9349, 9439, 9551, 9661, 9769, 9883, 9973, 10079, 10193, 10303, 10399, 10513, 10631, 10739, 10861, 10979, 11093, 11213, 11329, 11447, 11551, 11677, 11801, 11927, 12049, 12163, 12289, 12421, 12553, 12689]
private theorem M1_ok : M1.all primeB = true := by decide +kernel
private theorem M1_prime : ∀ p ∈ M1, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 M1_ok p hp)
private theorem M1_gap : pairsAll gapOK M1 = true := by decide +kernel

private def M2 : List ℕ := [12823, 12959, 13093, 13229, 13367, 13499, 13633, 13763, 13907, 14051, 14197, 14341, 14489, 14633, 14783, 14929, 15077, 15227, 15377, 15527, 15683, 15823, 15973, 16127, 16273, 16433, 16573, 16729, 16889, 17053, 17209, 17359, 17519, 17683, 17851, 18013, 18181, 18353, 18523, 18691, 18859, 19037, 19213, 19391, 19571, 19753, 19927, 20107, 20287, 20443, 20627, 20809, 20983, 21169, 21347, 21529, 21713, 21893, 22079, 22273, 22469, 22669]
private theorem M2_ok : M2.all primeB = true := by decide +kernel
private theorem M2_prime : ∀ p ∈ M2, p.Prime := fun p hp => primeB_sound (List.all_eq_true.1 M2_ok p hp)
private theorem M2_gap : pairsAll gapOK M2 = true := by decide +kernel

private def P0c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(22861, 2, 2, 2, 1, 0), (23311, 3, 1, 2, 1, 1), (23857, 5, 4, 1, 0, 1), (24251, 6, 1, 0, 3, 0), (24851, 2, 1, 0, 2, 1), (25453, 2, 2, 2, 0, 1), (26041, 13, 3, 1, 1, 1), (26641, 7, 4, 2, 1, 0), (27271, 6, 1, 3, 1, 0), (27901, 2, 2, 2, 2, 0), (28513, 5, 5, 4, 0, 0), (29191, 7, 1, 1, 1, 1), (29881, 7, 3, 2, 1, 0), (30577, 5, 4, 1, 0, 2), (31249, 23, 4, 2, 0, 1), (31873, 11, 7, 1, 0, 0), (32563, 2, 1, 5, 0, 0), (33301, 2, 2, 2, 2, 0), (33937, 5, 4, 1, 0, 1), (34693, 6, 2, 1, 0, 2), (35401, 13, 3, 1, 2, 0), (36161, 3, 6, 0, 1, 0), (36901, 2, 2, 2, 2, 0), (37633, 5, 8, 1, 0, 2), (38449, 13, 4, 3, 0, 0), (39301, 7, 2, 1, 2, 0), (40177, 10, 4, 4, 0, 0), (40993, 5, 5, 1, 0, 1), (41851, 15, 1, 3, 2, 0), (42751, 6, 1, 2, 3, 0), (43651, 2, 1, 2, 2, 0), (44501, 2, 2, 0, 3, 0), (45361, 11, 4, 4, 1, 1), (46337, 3, 8, 0, 0, 0), (47251, 10, 1, 3, 3, 1), (48049, 17, 4, 1, 0, 1), (49057, 5, 5, 1, 0, 1), (50051, 2, 1, 0, 2, 1), (51031, 3, 1, 6, 1, 1), (52081, 17, 4, 1, 1, 1), (53101, 2, 2, 2, 2, 0), (54181, 2, 2, 2, 1, 1), (55201, 7, 5, 1, 2, 0), (56197, 13, 2, 2, 0, 1), (57349, 2, 2, 5, 0, 0), (58451, 10, 1, 0, 2, 1), (59617, 5, 5, 4, 0, 0), (60761, 6, 3, 0, 1, 2), (61751, 7, 1, 0, 3, 0), (62801, 3, 4, 0, 2, 0)]
private theorem P0c_ok : P0c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P0 : List ℕ := P0c.map (·.1)
private theorem P0_prime : ∀ p ∈ P0, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P0c_ok t ht)
private theorem P0_gap : pairsAll gapOK P0 = true := by decide +kernel

private def P1c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(63901, 7, 2, 2, 2, 0), (65171, 2, 1, 0, 1, 3), (66361, 17, 3, 1, 1, 1), (67601, 3, 4, 0, 2, 0), (68881, 11, 4, 1, 1, 1), (70201, 11, 3, 3, 2, 0), (71569, 19, 4, 2, 0, 1), (72901, 2, 2, 6, 2, 0), (74257, 5, 4, 1, 0, 1), (75521, 3, 8, 0, 1, 0), (76801, 17, 10, 1, 2, 0), (78241, 19, 5, 1, 1, 0), (79633, 13, 4, 2, 0, 1), (81001, 11, 3, 4, 3, 0), (82531, 3, 1, 2, 1, 1), (83969, 3, 11, 0, 0, 0), (85429, 6, 2, 3, 0, 1), (86851, 2, 1, 2, 2, 0), (88321, 22, 8, 1, 1, 0), (89867, 2, 1, 0, 0, 3), (91393, 23, 8, 1, 0, 1), (93001, 14, 3, 1, 3, 0), (94561, 14, 5, 1, 1, 0), (96181, 6, 2, 1, 1, 1), (97861, 2, 2, 1, 1, 1), (99469, 2, 2, 4, 0, 0), (101221, 6, 2, 1, 1, 1), (103001, 7, 3, 0, 3, 0), (104801, 13, 5, 0, 2, 0), (106501, 2, 2, 1, 3, 0), (108379, 2, 1, 5, 0, 0), (110251, 7, 1, 2, 3, 2), (112129, 11, 9, 1, 0, 0), (114073, 5, 3, 1, 0, 2), (116047, 5, 1, 3, 0, 1), (117937, 5, 4, 4, 0, 1), (119953, 5, 4, 2, 0, 2), (122011, 2, 1, 1, 1, 2), (124097, 3, 6, 0, 0, 1), (126127, 5, 1, 2, 0, 2), (128257, 5, 8, 1, 0, 0), (130411, 2, 1, 4, 1, 1), (132049, 26, 4, 2, 0, 1), (134191, 3, 1, 3, 1, 1), (136417, 5, 5, 1, 0, 2), (138511, 6, 1, 6, 1, 0), (140729, 3, 3, 0, 0, 2), (142993, 13, 4, 3, 0, 0), (144961, 7, 6, 1, 1, 0), (147151, 3, 1, 3, 2, 0)]
private theorem P1c_ok : P1c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P1 : List ℕ := P1c.map (·.1)
private theorem P1_prime : ∀ p ∈ P1, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P1c_ok t ht)
private theorem P1_gap : pairsAll gapOK P1 = true := by decide +kernel

private def P2c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(149521, 17, 4, 1, 1, 1), (151901, 12, 2, 0, 2, 2), (154369, 7, 8, 2, 0, 0), (156817, 7, 4, 4, 0, 0), (159361, 7, 7, 1, 1, 0), (161921, 3, 7, 0, 1, 0), (164431, 6, 1, 4, 1, 1), (166861, 2, 2, 4, 1, 0), (169501, 2, 2, 1, 3, 0), (172001, 3, 5, 0, 3, 0), (174721, 11, 7, 1, 1, 1), (177409, 17, 8, 2, 0, 1), (180181, 6, 2, 2, 1, 1), (182953, 5, 3, 3, 0, 1), (185711, 7, 1, 0, 1, 2), (188609, 6, 6, 0, 0, 1), (191297, 3, 6, 0, 0, 2), (194113, 5, 6, 2, 0, 0), (197101, 2, 2, 3, 2, 0), (199921, 11, 4, 1, 1, 2), (202987, 2, 1, 4, 0, 1), (206081, 3, 8, 0, 1, 1), (209089, 7, 6, 3, 0, 0), (212161, 7, 6, 1, 1, 0), (214849, 17, 6, 2, 0, 0), (217981, 2, 2, 2, 1, 1), (221251, 2, 1, 1, 4, 0), (224501, 2, 2, 0, 3, 0), (227611, 2, 1, 4, 1, 0), (231001, 17, 3, 1, 3, 1), (234361, 11, 3, 3, 1, 1), (237331, 2, 1, 4, 1, 0), (240769, 29, 7, 2, 0, 0), (244301, 10, 2, 0, 2, 1), (247591, 6, 1, 3, 1, 1), (251201, 3, 6, 0, 2, 0), (254773, 2, 2, 3, 0, 1), (258337, 5, 5, 3, 0, 0), (261761, 3, 7, 0, 1, 0), (265483, 2, 1, 2, 0, 3), (269281, 7, 5, 2, 1, 0), (273029, 2, 2, 0, 0, 3), (276251, 2, 1, 0, 4, 0), (280099, 2, 1, 4, 0, 1), (284041, 19, 3, 3, 1, 0), (287821, 2, 2, 3, 1, 0), (291817, 5, 3, 3, 0, 1), (295751, 11, 1, 0, 3, 1), (299881, 22, 3, 2, 1, 2), (303997, 6, 2, 1, 0, 2)]
private theorem P2c_ok : P2c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P2 : List ℕ := P2c.map (·.1)
private theorem P2_prime : ∀ p ∈ P2, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P2c_ok t ht)
private theorem P2_gap : pairsAll gapOK P2 = true := by decide +kernel

private def P3c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(307969, 11, 8, 1, 0, 0), (312229, 2, 2, 3, 0, 2), (316501, 6, 2, 1, 3, 0), (320833, 5, 6, 2, 0, 0), (325249, 39, 7, 1, 0, 1), (329671, 3, 1, 4, 1, 0), (333721, 13, 3, 4, 1, 0), (338251, 3, 1, 1, 3, 0), (342469, 2, 2, 4, 0, 1), (347041, 11, 5, 2, 1, 0), (351457, 5, 5, 1, 0, 1), (356077, 2, 2, 4, 0, 1), (360289, 7, 5, 4, 0, 0), (364801, 7, 8, 1, 2, 0), (369409, 7, 8, 1, 0, 0), (373969, 11, 4, 2, 0, 2), (378901, 2, 2, 2, 2, 0), (383489, 3, 9, 0, 0, 1), (388481, 6, 7, 0, 1, 0), (393401, 11, 3, 0, 2, 1), (398273, 3, 6, 0, 0, 2), (403369, 11, 3, 1, 0, 5), (408241, 13, 4, 6, 1, 1), (413533, 5, 2, 3, 0, 1), (418771, 11, 1, 4, 1, 0), (424117, 2, 2, 4, 0, 1), (429409, 11, 5, 3, 0, 1), (434881, 11, 6, 2, 1, 0), (440371, 7, 1, 3, 1, 1), (445537, 29, 5, 2, 0, 1), (451201, 19, 7, 1, 2, 0), (456877, 2, 2, 2, 0, 3), (462673, 5, 4, 5, 0, 1), (468451, 2, 1, 3, 2, 0), (474337, 5, 5, 5, 0, 0), (480169, 11, 3, 5, 0, 0), (485731, 3, 1, 3, 1, 1), (491251, 2, 1, 1, 4, 0), (497351, 38, 1, 0, 2, 3), (503551, 6, 1, 3, 2, 0), (509797, 2, 2, 2, 0, 2), (515873, 3, 5, 0, 0, 3), (521641, 22, 3, 4, 1, 1), (528001, 13, 7, 1, 3, 0), (534241, 13, 5, 2, 1, 1), (540751, 3, 1, 1, 3, 1), (547237, 5, 2, 5, 0, 0), (553897, 15, 3, 2, 0, 2), (560561, 6, 4, 0, 1, 2), (566833, 5, 4, 1, 0, 2)]
private theorem P3c_ok : P3c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P3 : List ℕ := P3c.map (·.1)
private theorem P3_prime : ∀ p ∈ P3, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P3c_ok t ht)
private theorem P3_gap : pairsAll gapOK P3 = true := by decide +kernel

private def P4c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(573497, 3, 3, 0, 0, 3), (580357, 2, 2, 2, 0, 3), (587201, 3, 6, 0, 2, 0), (594241, 11, 6, 1, 1, 0), (601231, 6, 1, 1, 1, 2), (608401, 7, 4, 2, 2, 0), (615343, 5, 1, 1, 0, 3), (622351, 3, 1, 3, 2, 0), (629371, 2, 1, 5, 1, 1), (636721, 13, 4, 1, 1, 1), (643969, 11, 7, 2, 0, 0), (651251, 2, 1, 0, 4, 0), (658751, 11, 1, 0, 4, 0), (665857, 5, 8, 2, 0, 0), (673201, 19, 4, 2, 2, 0), (681001, 7, 3, 1, 3, 0), (688451, 6, 1, 0, 2, 2), (696361, 22, 3, 1, 1, 1), (704251, 2, 1, 2, 3, 0), (712321, 59, 7, 1, 1, 1), (720361, 7, 3, 3, 1, 0), (728281, 43, 3, 2, 1, 1), (736471, 3, 1, 2, 1, 2), (744661, 10, 2, 3, 1, 1), (753001, 13, 3, 1, 3, 0), (761251, 2, 1, 1, 4, 1), (769231, 11, 1, 3, 1, 1), (777421, 29, 2, 2, 1, 1), (786001, 7, 4, 1, 3, 0), (794641, 17, 4, 1, 1, 1), (803359, 6, 1, 6, 0, 0), (812033, 3, 10, 0, 0, 0), (820481, 6, 8, 0, 1, 0), (829501, 6, 2, 1, 3, 1), (838657, 20, 10, 2, 0, 1), (847729, 17, 4, 2, 0, 1), (857011, 2, 1, 1, 1, 2), (866161, 11, 4, 3, 1, 0), (875521, 14, 10, 2, 1, 0), (884353, 5, 7, 1, 0, 2), (893701, 2, 2, 3, 2, 0), (903421, 6, 2, 3, 1, 1), (912871, 6, 1, 4, 1, 2), (922601, 3, 3, 0, 2, 1), (932353, 10, 9, 1, 0, 0), (942401, 3, 6, 0, 2, 0), (952169, 19, 3, 0, 0, 3), (962011, 3, 1, 3, 1, 1), (972161, 3, 7, 0, 1, 2), (981961, 17, 3, 1, 1, 2)]
private theorem P4c_ok : P4c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P4 : List ℕ := P4c.map (·.1)
private theorem P4_prime : ∀ p ∈ P4, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P4c_ok t ht)
private theorem P4_gap : pairsAll gapOK P4 = true := by decide +kernel

private def P5c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(991957, 2, 2, 1, 0, 3), (1002457, 10, 3, 4, 0, 1), (1013041, 22, 4, 3, 1, 1), (1023751, 3, 1, 2, 4, 1), (1034489, 3, 3, 0, 0, 3), (1044751, 6, 1, 1, 3, 1), (1055489, 3, 8, 0, 0, 1), (1066339, 3, 1, 3, 0, 2), (1077301, 10, 2, 4, 2, 1), (1088389, 2, 2, 2, 0, 2), (1099393, 5, 7, 1, 0, 1), (1110817, 10, 5, 2, 0, 1), (1122241, 33, 6, 1, 1, 1), (1132993, 10, 6, 2, 0, 1), (1144249, 13, 3, 1, 0, 3), (1156033, 5, 6, 4, 0, 0), (1167841, 7, 5, 2, 1, 0), (1179649, 19, 17, 2, 0, 0), (1191601, 7, 4, 2, 2, 0), (1203661, 6, 2, 4, 1, 0), (1215649, 13, 5, 4, 0, 1), (1228001, 3, 5, 0, 3, 0), (1240273, 10, 4, 5, 0, 0), (1252609, 11, 8, 1, 0, 1), (1265041, 11, 4, 2, 1, 1), (1277569, 11, 7, 2, 0, 0), (1289401, 43, 3, 1, 2, 1), (1302029, 10, 2, 0, 0, 3), (1314769, 34, 4, 1, 0, 2), (1327201, 19, 5, 1, 2, 1), (1340401, 7, 4, 1, 2, 0), (1353241, 13, 3, 3, 1, 1), (1366471, 3, 1, 4, 1, 1), (1379449, 26, 3, 2, 0, 2), (1392553, 10, 3, 4, 0, 1), (1406161, 23, 4, 4, 1, 1), (1419251, 7, 1, 0, 3, 1), (1433041, 37, 4, 1, 1, 1), (1446901, 2, 2, 1, 2, 1), (1461001, 14, 3, 1, 3, 0), (1474901, 2, 2, 0, 2, 3), (1489153, 5, 8, 1, 0, 1), (1503233, 3, 12, 0, 0, 0), (1517671, 3, 1, 3, 1, 1), (1532161, 26, 8, 2, 1, 1), (1546273, 15, 5, 2, 0, 1), (1559521, 7, 5, 3, 1, 0), (1574401, 14, 9, 1, 2, 0), (1589281, 13, 5, 1, 1, 1), (1603801, 23, 3, 6, 2, 0)]
private theorem P5c_ok : P5c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P5 : List ℕ := P5c.map (·.1)
private theorem P5_prime : ∀ p ∈ P5, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P5c_ok t ht)
private theorem P5_gap : pairsAll gapOK P5 = true := by decide +kernel

private def P6c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1618849, 17, 5, 2, 0, 1), (1634257, 10, 4, 4, 0, 0), (1649341, 10, 2, 2, 1, 2), (1664713, 5, 3, 4, 0, 1), (1679833, 5, 3, 3, 0, 1), (1695457, 10, 5, 2, 0, 1), (1711207, 3, 1, 5, 0, 1), (1726957, 13, 2, 2, 0, 2), (1743127, 3, 1, 1, 0, 4), (1758709, 2, 2, 2, 0, 2), (1773997, 6, 2, 1, 0, 3), (1790401, 19, 6, 1, 2, 0), (1806841, 23, 3, 3, 1, 1), (1823401, 13, 3, 2, 2, 0), (1839997, 2, 2, 6, 0, 0), (1857001, 7, 3, 1, 3, 0), (1873441, 13, 5, 2, 1, 0), (1890617, 3, 3, 0, 0, 3), (1907767, 3, 1, 3, 0, 3), (1924721, 3, 4, 0, 1, 2), (1942273, 13, 8, 3, 0, 0), (1959751, 3, 1, 2, 3, 0), (1977601, 11, 8, 1, 2, 0), (1995031, 6, 1, 5, 1, 0), (2013001, 19, 3, 1, 3, 0), (2031121, 17, 4, 2, 1, 1), (2049409, 7, 7, 3, 0, 0), (2067661, 13, 2, 3, 1, 1), (2085931, 7, 1, 2, 1, 2), (2104381, 2, 2, 5, 1, 0), (2122753, 5, 10, 1, 0, 0), (2141693, 2, 2, 0, 0, 4), (2160001, 11, 7, 3, 4, 0), (2178751, 7, 1, 1, 4, 1), (2197693, 2, 2, 5, 0, 1), (2217001, 7, 3, 1, 3, 0), (2236573, 2, 2, 6, 0, 0), (2256251, 2, 1, 0, 5, 0), (2276101, 6, 2, 4, 2, 0), (2296081, 11, 4, 3, 1, 0), (2316133, 2, 2, 2, 0, 2), (2336251, 3, 1, 1, 4, 1), (2356411, 7, 1, 1, 1, 3), (2376961, 13, 8, 1, 1, 0), (2397601, 14, 5, 4, 2, 0), (2418001, 7, 4, 1, 3, 0), (2438101, 11, 2, 4, 2, 1), (2459201, 6, 6, 0, 2, 0), (2479751, 7, 1, 0, 3, 1), (2501101, 2, 2, 2, 2, 1)]
private theorem P6c_ok : P6c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P6 : List ℕ := P6c.map (·.1)
private theorem P6_prime : ∀ p ∈ P6, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P6c_ok t ht)
private theorem P6_gap : pairsAll gapOK P6 = true := by decide +kernel

private def P7c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2522017, 10, 5, 4, 0, 1), (2543617, 5, 12, 3, 0, 0), (2565151, 7, 1, 1, 2, 2), (2585521, 23, 4, 5, 1, 1), (2606311, 6, 1, 3, 1, 2), (2628481, 19, 7, 1, 1, 0), (2650369, 13, 8, 1, 0, 1), (2672881, 11, 4, 1, 1, 1), (2695141, 13, 2, 3, 1, 1), (2717821, 10, 2, 3, 1, 1), (2739241, 11, 3, 2, 1, 1), (2761729, 7, 10, 1, 0, 0), (2784961, 53, 6, 2, 1, 0), (2807407, 3, 1, 3, 0, 2), (2830801, 11, 4, 1, 2, 1), (2854447, 3, 1, 1, 0, 3), (2878093, 2, 2, 7, 0, 1), (2901601, 7, 5, 2, 2, 0), (2925721, 11, 3, 5, 1, 1), (2950001, 6, 4, 0, 5, 0), (2974001, 6, 4, 0, 3, 0), (2998081, 19, 6, 3, 1, 0), (3022849, 13, 13, 2, 0, 0), (3047311, 7, 1, 2, 1, 2), (3072301, 2, 2, 1, 2, 2), (3097291, 3, 1, 1, 1, 4), (3122551, 3, 1, 5, 2, 0), (3148001, 6, 5, 0, 3, 0), (3173633, 3, 8, 0, 0, 2), (3198977, 3, 12, 0, 0, 0), (3224593, 5, 4, 2, 0, 2), (3250801, 19, 4, 3, 2, 1), (3277121, 3, 6, 0, 1, 2), (3303343, 3, 1, 5, 0, 1), (3329761, 11, 5, 1, 1, 1), (3356641, 11, 5, 4, 1, 1), (3383297, 3, 13, 0, 0, 1), (3409201, 21, 4, 2, 2, 0), (3436561, 11, 4, 3, 1, 0), (3463601, 3, 4, 0, 2, 1), (3489793, 10, 14, 1, 0, 0), (3517441, 17, 10, 1, 1, 0), (3545281, 14, 6, 2, 1, 0), (3573001, 7, 3, 2, 3, 0), (3600913, 5, 4, 1, 0, 2), (3628033, 5, 10, 1, 0, 0), (3656251, 2, 1, 2, 6, 0), (3684353, 3, 11, 0, 0, 1), (3713041, 13, 4, 5, 1, 0), (3742201, 26, 3, 5, 2, 1)]
private theorem P7c_ok : P7c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P7 : List ℕ := P7c.map (·.1)
private theorem P7_prime : ∀ p ∈ P7, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P7c_ok t ht)
private theorem P7_gap : pairsAll gapOK P7 = true := by decide +kernel

private def P8c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(3770497, 5, 7, 3, 0, 0), (3799951, 6, 1, 1, 2, 2), (3829681, 19, 4, 5, 1, 0), (3859381, 6, 2, 3, 1, 1), (3889201, 19, 4, 1, 2, 1), (3919501, 7, 2, 2, 3, 0), (3949723, 2, 1, 8, 0, 1), (3980341, 6, 2, 7, 1, 1), (4011043, 3, 1, 1, 0, 3), (4042081, 11, 5, 2, 1, 1), (4072961, 3, 9, 0, 1, 0), (4104271, 13, 1, 6, 1, 0), (4134817, 5, 5, 2, 0, 2), (4166317, 2, 2, 4, 0, 1), (4197601, 17, 5, 2, 2, 0), (4228897, 5, 5, 1, 0, 2), (4260901, 2, 2, 1, 2, 1), (4292989, 2, 2, 1, 0, 4), (4325441, 11, 6, 0, 1, 1), (4358257, 5, 4, 1, 0, 2), (4391011, 2, 1, 5, 1, 0), (4424113, 10, 4, 3, 0, 2), (4457473, 7, 10, 1, 0, 0), (4490401, 13, 5, 1, 2, 0), (4523851, 2, 1, 4, 2, 0), (4555601, 3, 4, 0, 2, 1), (4588921, 19, 3, 3, 1, 1), (4622941, 10, 2, 3, 1, 1), (4656853, 5, 2, 6, 0, 0), (4691521, 17, 6, 4, 1, 0), (4726081, 11, 6, 3, 1, 0), (4761121, 22, 5, 1, 1, 1), (4795841, 6, 6, 0, 1, 1), (4830841, 13, 3, 5, 1, 1), (4866481, 17, 4, 4, 1, 0), (4902451, 3, 1, 1, 2, 2), (4938301, 2, 2, 3, 2, 0), (4974337, 15, 8, 2, 0, 0), (5010769, 19, 4, 3, 0, 1), (5047501, 2, 2, 1, 4, 0), (5083681, 31, 5, 1, 1, 1), (5119633, 5, 4, 3, 0, 1), (5156929, 11, 6, 2, 0, 1), (5194561, 13, 6, 1, 1, 1), (5231521, 23, 5, 3, 1, 1), (5269501, 2, 2, 2, 3, 0), (5306701, 2, 2, 1, 2, 2), (5344627, 2, 1, 1, 0, 5), (5383351, 14, 1, 2, 2, 1), (5421151, 7, 1, 2, 2, 1)]
private theorem P8c_ok : P8c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P8 : List ℕ := P8c.map (·.1)
private theorem P8_prime : ∀ p ∈ P8, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P8c_ok t ht)
private theorem P8_gap : pairsAll gapOK P8 = true := by decide +kernel

private def P9c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(5459401, 7, 3, 4, 2, 0), (5498641, 13, 4, 2, 1, 1), (5538079, 7, 1, 3, 0, 3), (5577769, 11, 3, 3, 0, 2), (5617459, 2, 1, 3, 0, 2), (5657051, 6, 1, 0, 2, 2), (5696641, 29, 7, 2, 1, 0), (5736193, 5, 8, 1, 0, 1), (5775841, 13, 5, 3, 1, 1), (5815223, 5, 1, 0, 0, 5), (5855977, 5, 3, 4, 0, 1), (5895181, 2, 2, 5, 1, 0), (5936351, 11, 1, 0, 2, 2), (5977801, 13, 3, 6, 2, 0), (6019201, 13, 7, 2, 2, 0), (6061441, 43, 7, 1, 1, 1), (6101677, 2, 2, 3, 0, 2), (6144001, 7, 14, 1, 3, 0), (6186781, 7, 2, 5, 1, 0), (6230017, 10, 12, 2, 0, 0), (6273121, 29, 5, 1, 1, 1), (6316801, 22, 8, 1, 2, 1), (6360593, 11, 4, 0, 0, 3), (6404401, 14, 4, 3, 2, 0), (6448681, 11, 3, 3, 1, 1), (6493441, 14, 8, 1, 1, 0), (6538267, 2, 1, 3, 0, 3), (6583249, 23, 4, 3, 0, 2), (6627601, 22, 4, 2, 2, 1), (6672331, 2, 1, 2, 1, 2), (6717001, 13, 3, 1, 3, 0), (6762001, 37, 4, 1, 3, 2), (6808159, 3, 1, 3, 0, 2), (6854401, 23, 8, 2, 2, 1), (6900601, 13, 3, 1, 2, 1), (6947641, 22, 3, 3, 1, 1), (6994751, 22, 1, 0, 3, 2), (7042001, 3, 4, 0, 3, 1), (7089769, 19, 3, 5, 0, 1), (7137601, 31, 6, 1, 2, 0), (7185151, 6, 1, 2, 2, 1), (7233001, 7, 3, 1, 3, 0), (7281751, 7, 1, 1, 3, 1), (7330501, 2, 2, 4, 3, 0), (7379401, 11, 3, 1, 2, 2), (7428401, 3, 4, 0, 2, 2), (7478017, 15, 8, 1, 0, 1), (7528141, 17, 2, 5, 1, 0), (7578001, 13, 4, 2, 3, 0)]
private theorem P9c_ok : P9c.all (fun t => pockOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by decide +kernel
private def P9 : List ℕ := P9c.map (·.1)
private theorem P9_prime : ∀ p ∈ P9, p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK_sound (List.all_eq_true.1 P9c_ok t ht)
private theorem P9_gap : pairsAll gapOK P9 = true := by decide +kernel

private def smallRest : List ℕ := S0 ++ S1 ++ S2 ++ S3
private def smallChain : List ℕ := 2 :: smallRest

private theorem smallRest_prime : ∀ p ∈ smallRest, p.Prime := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨S0_prime, S1_prime⟩, S2_prime⟩, S3_prime⟩
private theorem smallChain_prime : ∀ p ∈ smallChain, p.Prime := List.forall_mem_cons.2 ⟨Nat.prime_two, smallRest_prime⟩
private theorem smallRest_last : 1627 ∈ smallRest := List.mem_append_right _ (by simp [S3])

private theorem smallChain_tab : pairsAll tableOK smallChain = true := by
  change pairsAll tableOK ((2 :: S0) ++ S1 ++ S2 ++ S3) = true
  have h0 : pairsAll tableOK (2 :: S0) = true := S0_tab
  have h1 : pairsAll tableOK ((2 :: S0) ++ S1) = true := by
    refine pairsAll_append tableOK (2 :: S0) S1 h0 S1_tab ?_
    intro a b ha hb
    have ha' : 317 = a := by simpa [S0] using ha
    have hb' : 331 = b := by simpa [S1] using hb
    subst ha'; subst hb'; decide +kernel
  have h2 : pairsAll tableOK (((2 :: S0) ++ S1) ++ S2) = true := by
    refine pairsAll_append tableOK ((2 :: S0) ++ S1) S2 h1 S2_tab ?_
    intro a b ha hb
    have ha' : 739 = a := by simpa [S0, S1] using ha
    have hb' : 743 = b := by simpa [S2] using hb
    subst ha'; subst hb'; decide +kernel
  have h3 : pairsAll tableOK ((((2 :: S0) ++ S1) ++ S2) ++ S3) = true := by
    refine pairsAll_append tableOK (((2 :: S0) ++ S1) ++ S2) S3 h2 S3_tab ?_
    intro a b ha hb
    have ha' : 1193 = a := by simpa [S0, S1, S2] using ha
    have hb' : 1201 = b := by simpa [S3] using hb
    subst ha'; subst hb'; decide +kernel
  simpa [List.append_assoc] using h3

private def fullRest : List ℕ := S0 ++ S1 ++ S2 ++ S3 ++ M0 ++ M1 ++ M2 ++ P0 ++ P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P6 ++ P7 ++ P8 ++ P9
private def fullChain : List ℕ := 2 :: fullRest

private theorem fullRest_prime : ∀ p ∈ fullRest, p.Prime := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨S0_prime, S1_prime⟩, S2_prime⟩, S3_prime⟩, M0_prime⟩, M1_prime⟩, M2_prime⟩, P0_prime⟩, P1_prime⟩, P2_prime⟩, P3_prime⟩, P4_prime⟩, P5_prime⟩, P6_prime⟩, P7_prime⟩, P8_prime⟩, P9_prime⟩
private theorem fullChain_prime : ∀ p ∈ fullChain, p.Prime := List.forall_mem_cons.2 ⟨Nat.prime_two, fullRest_prime⟩
private theorem fullRest_last : 7578001 ∈ fullRest := List.mem_append_right _ (by simp [P9, P9c])

private theorem fullChain_gap : pairsAll gapOK fullChain = true := by
  have h0 : pairsAll gapOK (2 :: S0) = true := S0_gap
  have h1 : pairsAll gapOK ((2 :: S0) ++ S1) = true := by
    refine pairsAll_append gapOK (2 :: S0) S1 h0 S1_gap ?_
    intro a b ha hb
    have ha' : 317 = a := by simpa [S0] using ha
    have hb' : 331 = b := by simpa [S1] using hb
    subst ha'; subst hb'; decide +kernel
  have h2 : pairsAll gapOK (((2 :: S0) ++ S1) ++ S2) = true := by
    refine pairsAll_append gapOK ((2 :: S0) ++ S1) S2 h1 S2_gap ?_
    intro a b ha hb
    have hne : S1 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 739 = a := by simpa [S1] using ha
    have hb' : 743 = b := by simpa [S2] using hb
    subst ha'; subst hb'; decide +kernel
  have h3 : pairsAll gapOK ((((2 :: S0) ++ S1) ++ S2) ++ S3) = true := by
    refine pairsAll_append gapOK (((2 :: S0) ++ S1) ++ S2) S3 h2 S3_gap ?_
    intro a b ha hb
    have hne : S2 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 1193 = a := by simpa [S2] using ha
    have hb' : 1201 = b := by simpa [S3] using hb
    subst ha'; subst hb'; decide +kernel
  have h4 : pairsAll gapOK (((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) = true := by
    refine pairsAll_append gapOK ((((2 :: S0) ++ S1) ++ S2) ++ S3) M0 h3 M0_gap ?_
    intro a b ha hb
    have hne : S3 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 1627 = a := by simpa [S3] using ha
    have hb' : 1657 = b := by simpa [M0] using hb
    subst ha'; subst hb'; decide +kernel
  have h5 : pairsAll gapOK ((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) = true := by
    refine pairsAll_append gapOK (((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) M1 h4 M1_gap ?_
    intro a b ha hb
    have hne : M0 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 5351 = a := by simpa [M0] using ha
    have hb' : 5419 = b := by simpa [M1] using hb
    subst ha'; subst hb'; decide +kernel
  have h6 : pairsAll gapOK (((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) = true := by
    refine pairsAll_append gapOK ((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) M2 h5 M2_gap ?_
    intro a b ha hb
    have hne : M1 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 12689 = a := by simpa [M1] using ha
    have hb' : 12823 = b := by simpa [M2] using hb
    subst ha'; subst hb'; decide +kernel
  have h7 : pairsAll gapOK ((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) = true := by
    refine pairsAll_append gapOK (((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) P0 h6 P0_gap ?_
    intro a b ha hb
    have hne : M2 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 22669 = a := by simpa [M2] using ha
    have hb' : 22861 = b := by simpa [P0, P0c] using hb
    subst ha'; subst hb'; decide +kernel
  have h8 : pairsAll gapOK (((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) = true := by
    refine pairsAll_append gapOK ((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) P1 h7 P1_gap ?_
    intro a b ha hb
    have hne : P0 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 62801 = a := by simpa [P0, P0c] using ha
    have hb' : 63901 = b := by simpa [P1, P1c] using hb
    subst ha'; subst hb'; decide +kernel
  have h9 : pairsAll gapOK ((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) = true := by
    refine pairsAll_append gapOK (((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) P2 h8 P2_gap ?_
    intro a b ha hb
    have hne : P1 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 147151 = a := by simpa [P1, P1c] using ha
    have hb' : 149521 = b := by simpa [P2, P2c] using hb
    subst ha'; subst hb'; decide +kernel
  have h10 : pairsAll gapOK (((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) = true := by
    refine pairsAll_append gapOK ((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) P3 h9 P3_gap ?_
    intro a b ha hb
    have hne : P2 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 303997 = a := by simpa [P2, P2c] using ha
    have hb' : 307969 = b := by simpa [P3, P3c] using hb
    subst ha'; subst hb'; decide +kernel
  have h11 : pairsAll gapOK ((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) = true := by
    refine pairsAll_append gapOK (((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) P4 h10 P4_gap ?_
    intro a b ha hb
    have hne : P3 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 566833 = a := by simpa [P3, P3c] using ha
    have hb' : 573497 = b := by simpa [P4, P4c] using hb
    subst ha'; subst hb'; decide +kernel
  have h12 : pairsAll gapOK (((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) = true := by
    refine pairsAll_append gapOK ((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) P5 h11 P5_gap ?_
    intro a b ha hb
    have hne : P4 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 981961 = a := by simpa [P4, P4c] using ha
    have hb' : 991957 = b := by simpa [P5, P5c] using hb
    subst ha'; subst hb'; decide +kernel
  have h13 : pairsAll gapOK ((((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) = true := by
    refine pairsAll_append gapOK (((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) P6 h12 P6_gap ?_
    intro a b ha hb
    have hne : P5 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 1603801 = a := by simpa [P5, P5c] using ha
    have hb' : 1618849 = b := by simpa [P6, P6c] using hb
    subst ha'; subst hb'; decide +kernel
  have h14 : pairsAll gapOK (((((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) = true := by
    refine pairsAll_append gapOK ((((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) P7 h13 P7_gap ?_
    intro a b ha hb
    have hne : P6 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 2501101 = a := by simpa [P6, P6c] using ha
    have hb' : 2522017 = b := by simpa [P7, P7c] using hb
    subst ha'; subst hb'; decide +kernel
  have h15 : pairsAll gapOK ((((((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8) = true := by
    refine pairsAll_append gapOK (((((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) P8 h14 P8_gap ?_
    intro a b ha hb
    have hne : P7 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 3742201 = a := by simpa [P7, P7c] using ha
    have hb' : 3770497 = b := by simpa [P8, P8c] using hb
    subst ha'; subst hb'; decide +kernel
  have h16 : pairsAll gapOK (((((((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8) ++ P9) = true := by
    refine pairsAll_append gapOK ((((((((((((((((2 :: S0) ++ S1) ++ S2) ++ S3) ++ M0) ++ M1) ++ M2) ++ P0) ++ P1) ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8) P9 h15 P9_gap ?_
    intro a b ha hb
    have hne : P8 ≠ [] := by decide
    rw [List.getLast?_append_of_ne_nil _ hne] at ha
    have ha' : 5421151 = a := by simpa [P8, P8c] using ha
    have hb' : 5459401 = b := by simpa [P9, P9c] using hb
    subst ha'; subst hb'; decide +kernel
  simpa [fullChain, fullRest, List.append_assoc] using h16

private theorem max_n_bound : 199996 ^ 35 < 7578001 ^ 27 := by decide +kernel

theorem main : OMA.R_Erdos699_erdos_699_R3_H1_R1.H1 := by
  intro n i j hi hi50 hj3 hj4 hjn
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  have hij : i < j := by omega
  have hfalse : ∀ {q : ℕ}, q.Prime → q ≤ n → n < q + i → False := by
    intro q hq hqn hw
    obtain ⟨p, hp, hip, hd⟩ := E699B3.window hi hij hjn hq hqn hw
    exact hcon p hp hip hd
  obtain ⟨c, hc2, hcpi, hpow⟩ := E699B3.counting hi hij hjn hcon
  have hn0 : 0 < n := by omega
  have hsq := E699B3.sq_bound hn0 hi hc2 hpow
  by_cases hi33 : i ≤ 33
  · have hpcT : Nat.primeCounting' i ≤ pcT.getD i 0 := pcT_ge (by omega)
    have hpc : n ^ (i - pcT.getD i 0) ≤ (4 * i) ^ i := by
      have hci : c ≤ i := by omega
      have h1 : n ^ c * n ^ (i - c) ≤ n ^ c * j ^ i := by
        rw [← pow_add, Nat.add_sub_cancel' hci]; exact hpow
      have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hn0)
      exact le_trans (Nat.pow_le_pow_right hn0 (by omega)) (le_trans h2 (Nat.pow_le_pow_left hj4 i))
    have hmem : i ∈ List.range' 1 33 := List.mem_range'_1.2 ⟨hi, by omega⟩
    have hmx := List.all_eq_true.1 maxNT_ok i hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmx
    have hnm : n ≤ maxNT.getD i 0 := by
      by_contra hgt
      have hle : (maxNT.getD i 0 + 1) ^ (i - pcT.getD i 0) ≤ n ^ (i - pcT.getD i 0) :=
        Nat.pow_le_pow_left (by omega) _
      omega
    have hn1627 : n < 1627 := by omega
    obtain ⟨a, ha, b, han, hnb, hab⟩ := cover tableOK n smallRest 2 smallChain_tab (by omega)
      ⟨1627, smallRest_last, hn1627⟩
    have hap := smallChain_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · have hwit := tableOK_sound hab han hnb hi hi33 (by omega) hnm hj3 hj4 hjn hsq
      obtain ⟨p, hp, hip, hd⟩ := witnessB_sound W67_prime (by omega) (by omega) hwit
      exact hcon p hp hip hd
  · have hnX : n < 7578001 := by
      by_cases h202 : 202 ≤ i
      · have h35c : 35 * c ≤ 8 * i := le_trans (Nat.mul_le_mul_left 35 hcpi) (prime_bound_210 h202)
        have h2735 := pow35_bound hn0 hi h35c hpow
        have hlt : n ^ 27 < 7578001 ^ 27 :=
          calc n ^ 27 ≤ j ^ 35 := h2735
            _ ≤ 199996 ^ 35 := Nat.pow_le_pow_left (by omega) 35
            _ < 7578001 ^ 27 := max_n_bound
        exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 hlt
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (E699B3.prime_bound (by omega))
        have hcube := E699B3.cube_bound hn0 hi h3c hpow
        have hlt : n ^ 2 < 22798 ^ 2 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ 804 ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ < 22798 ^ 2 := by norm_num
        have : n < 22798 := (Nat.pow_lt_pow_iff_left (by norm_num)).1 hlt
        omega
    obtain ⟨a, ha, b, han, hnb, hab⟩ := cover gapOK n fullRest 2 fullChain_gap (by omega)
      ⟨7578001, fullRest_last, hnX⟩
    have hap := fullChain_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · have hig : i ≤ b - a - 1 := by omega
      simp only [gapOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
      by_cases h202 : 202 ≤ i
      · have h35c : 35 * c ≤ 8 * i := le_trans (Nat.mul_le_mul_left 35 hcpi) (prime_bound_210 h202)
        have h2735 := pow35_bound hn0 hi h35c hpow
        have hchain : a ^ 27 ≤ (4 * (b - a - 1)) ^ 35 :=
          calc a ^ 27 ≤ n ^ 27 := Nat.pow_le_pow_left han 27
            _ ≤ j ^ 35 := h2735
            _ ≤ (4 * (b - a - 1)) ^ 35 := Nat.pow_le_pow_left (by omega) 35
        rcases hab with (hg | ⟨⟨_, _⟩, hg⟩) | ⟨_, hg⟩ <;> omega
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (E699B3.prime_bound (by omega))
        have hcube := E699B3.cube_bound hn0 hi h3c hpow
        have hlt : n ^ 2 < 22798 ^ 2 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ 804 ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ < 22798 ^ 2 := by norm_num
        have hn22 : n < 22798 := (Nat.pow_lt_pow_iff_left (by norm_num)).1 hlt
        have hchain : a ^ 2 ≤ 64 * (b - a - 1) ^ 3 :=
          calc a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left han 2
            _ ≤ j ^ 3 := hcube
            _ ≤ (4 * (b - a - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ = 64 * (b - a - 1) ^ 3 := by ring
        rcases hab with (hg | ⟨⟨_, hg⟩, _⟩) | ⟨ha22, _⟩ <;> omega

end OMA.P_Erdos699_R3_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H1_R1.H1 :=
  OMA.P_Erdos699_R3_H1_R1_H1.main
