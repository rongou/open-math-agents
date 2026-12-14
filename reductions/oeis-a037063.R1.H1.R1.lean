import OMAReductions.R_oeis_a037063_R1

-- Reduction oeis-a037063.R1.H1.R1 of step oeis-a037063.R1.H1
-- Credit: @Ethant35

namespace OMA.R_oeis_a037063_R1_H1_R1

open OMA.S_oeis_a037063 ArithmeticFunction Finset

/- Write d = 5 - c. Only the last digits 1, 3, 7, 9 can occur.
The image counts values without multiplicity. H1 is a necessary estimate,
as proved below. H2 is a separate sufficient bound on proper prime powers.
No hypothesis on the minimum, or on any n up to 100, is needed. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    let s := (({1,3,7,9} : Finset ℕ) ×ˢ Icc 1 5 ×ˢ Icc 1 (n+1)).image
      (fun t => 10^(n+1)/9*50 + t.1 - t.2.1*10^t.2.2)
    (n : ℝ) * Real.log 10 < ∑ q ∈ s, vonMangoldt q

def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    let s := (({1,3,7,9} : Finset ℕ) ×ˢ Icc 1 5 ×ˢ Icc 1 (n+1)).image
      (fun t => 10^(n+1)/9*50 + t.1 - t.2.1*10^t.2.2)
    ∀ p e r f : ℕ, p.Prime → r.Prime → 2 ≤ e → 2 ≤ f →
      p^e ∈ s → r^f ∈ s → p^e = r^f

-- The next eight lemmas adapt the decimal argument of OEIS A037061 to the digit 5.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L29-L29 (via LTS Wiki)
lemma cnt_zero : countDigit 5 0 = 0 := by simp [countDigit]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L31-L37 (via LTS Wiki)
lemma cnt_step (m d : ℕ) (hd : d < 10) (hpos : 0 < 10 * m + d) :
    countDigit 5 (10 * m + d) = countDigit 5 m + (if d = 5 then 1 else 0) := by
  have h1 : (10 * m + d) % 10 = d := by omega
  have h2 : (10 * m + d) / 10 = m := by omega
  unfold countDigit
  rw [Nat.digits_def' (by norm_num) hpos, h1, h2, List.count_cons]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L39-L44 (via LTS Wiki)
lemma cnt_split (m : ℕ) (hm : 0 < m) :
    countDigit 5 m = countDigit 5 (m / 10) + (if m % 10 = 5 then 1 else 0) := by
  have h := cnt_step (m / 10) (m % 10) (by omega) (by omega)
  have hm' : 10 * (m / 10) + m % 10 = m := by omega
  rw [hm'] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L46-L50 (via LTS Wiki)
lemma rep_succ (N : ℕ) : 10 ^ (N + 1) / 9 = 10 * (10 ^ N / 9) + 1 := by
  have h : 10 ^ N % 9 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [pow_succ]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L52-L55 (via LTS Wiki)
lemma rep_lt (N : ℕ) : 9 * (10 ^ N / 9) + 1 = 10 ^ N := by
  have h : 10 ^ N % 9 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L57-L72 (via LTS Wiki)
lemma cnt_le : ∀ N m : ℕ, m < 10 ^ N → countDigit 5 m ≤ N := by
  intro N
  induction N with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    rw [this, cnt_zero]
  | succ N ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero]; omega
    · rw [cnt_split m hpos]
      have h1 : m / 10 < 10 ^ N := by
        rw [pow_succ] at hm; omega
      have := ih (m / 10) h1
      split_ifs <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L75-L96 (via LTS Wiki)
lemma allFives : ∀ N m : ℕ, m ≤ 10 ^ N / 9 * 5 → countDigit 5 m = N → m = 10 ^ N / 9 * 5 := by
  intro N
  induction N with
  | zero =>
    intro m hm _
    norm_num at hm
    rw [hm]; norm_num
  | succ N ih =>
    intro m hm hc
    have hrs := rep_succ N
    have hrl := rep_lt N
    rw [hrs] at hm ⊢
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero] at hc; omega
    · rw [cnt_split m hpos] at hc
      have hle := cnt_le N (m / 10) (by omega)
      by_cases hd : m % 10 = 5
      · rw [if_pos hd] at hc
        have := ih (m / 10) (by omega) (by omega)
        omega
      · rw [if_neg hd] at hc
        omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a037061.R1.lean#L99-L136 (via LTS Wiki)
lemma shape : ∀ N m : ℕ, m ≤ 10 ^ (N + 1) / 9 * 5 → countDigit 5 m = N →
    ∃ j c : ℕ, j ≤ N ∧ c < 5 ∧ m + (5 - c) * 10 ^ j = 10 ^ (N + 1) / 9 * 5 := by
  intro N
  induction N with
  | zero =>
    intro m hm hc
    norm_num at hm
    have h5 : countDigit 5 5 = 1 := by
      have := cnt_step 0 5 (by norm_num) (by norm_num)
      simpa [cnt_zero] using this
    have hm5 : m ≠ 5 := by
      rintro rfl
      rw [h5] at hc; omega
    have hg : 10 ^ (0 + 1) / 9 * 5 = 5 := by norm_num
    refine ⟨0, m, le_refl _, by omega, ?_⟩
    show m + (5 - m) * 10 ^ 0 = 10 ^ (0 + 1) / 9 * 5
    rw [hg, pow_zero]
    omega
  | succ N ih =>
    intro m hm hc
    have hrs := rep_succ (N + 1)
    rw [hrs] at hm ⊢
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero] at hc; omega
    · rw [cnt_split m hpos] at hc
      by_cases hd : m % 10 = 5
      · rw [if_pos hd] at hc
        obtain ⟨j, c, hj, hc5, he⟩ := ih (m / 10) (by omega) (by omega)
        refine ⟨j + 1, c, by omega, hc5, ?_⟩
        have hp : (5 - c) * 10 ^ (j + 1) = 10 * ((5 - c) * 10 ^ j) := by
          rw [pow_succ]; ring
        rw [hp]
        omega
      · rw [if_neg hd] at hc
        have := allFives (N + 1) (m / 10) (by omega) (by omega)
        refine ⟨0, m % 10, by omega, by omega, ?_⟩
        rw [pow_zero]
        omega


/-- Appending a digit other than 5 also works at zero, where the digit list is empty. -/
lemma split_any (v : ℕ) :
    countDigit 5 v = countDigit 5 (v / 10) + (if v % 10 = 5 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · norm_num
  · exact cnt_split v hv

lemma rep_count (n : ℕ) : countDigit 5 (10^n / 9 * 5) = n := by
  induction n with
  | zero => norm_num [cnt_zero]
  | succ n ih =>
    rw [rep_succ, show (10 * (10^n / 9) + 1) * 5 = 10 * (10^n / 9 * 5) + 5 by ring,
      cnt_step _ _ (by decide) (by omega), ih, if_pos rfl]

/-- The reverse direction of shape allows a leading zero. -/
lemma count_replacement (n i c v : ℕ) (hi : i ≤ n) (hc : c < 5)
    (hv : v+(5-c)*10^i = 10^(n+1)/9*5) : countDigit 5 v = n := by
  induction i generalizing n v with
  | zero =>
    rw [pow_zero, rep_succ] at hv
    rw [split_any, if_neg (by omega), show v / 10 = 10^n / 9 * 5 by omega, rep_count]
    omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rep_succ, show (5-c) * 10^(i+1) = 10*((5-c)*10^i) by rw [pow_succ]; ring] at hv
      rw [split_any, if_pos (by omega), ih n (v/10) (by omega) (by omega)]

lemma candidate_data {n b d k q : ℕ} (hn : 1 < n) (hb : b ∈ ({1,3,7,9} : Finset ℕ))
    (hd : d ∈ Icc 1 5) (hk : k ∈ Icc 1 (n+1))
    (hq : q = 10^(n+1)/9*50 + b - d*10^k) :
    10^n < q ∧ q ≤ 10^(n+1)/9*50 + 9 ∧ q < 10^(n+2) ∧ countDigit 5 q = n := by
  simp only [mem_insert, mem_singleton] at hb
  rw [mem_Icc] at hd hk
  have hp := Nat.pow_le_pow_right (show 0 < 10 by decide) hk.2
  have hd' := Nat.mul_le_mul hd.2 hp
  have hpow : 10^(n+1) = 10^n * 10 := pow_succ _ _
  have hrep := rep_lt (n+1)
  have hten : 10 ≤ 10^n := by
    simpa using Nat.pow_le_pow_right (show 0 < 10 by decide) (show 1 ≤ n by omega)
  have he : q + d * 10^k = 10^(n+1)/9*50 + b := by omega
  have hbnd : 10^(n+2) = 10^(n+1)*10 := pow_succ _ _
  refine ⟨by omega, by omega, by omega, ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show d * 10^(i+1) = 10*(d*10^i) by rw [pow_succ]; ring] at he
  have hc := count_replacement n i (5-d) (q/10) (by omega) (by omega)
  rw [show 5 - (5-d) = d by omega] at hc
  rw [split_any, if_neg (by omega), hc (by omega), Nat.add_zero]

lemma least_from_candidate {n q : ℕ} (hn : 1 < n) (hpq : q.Prime)
    (hd : countDigit 5 q = n) (hb : q ≤ 10^(n+1)/9*50 + 9) :
    ∃ b k c p : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
      p+(5-c)*10^k = 10^(n+1)/9*50 + b ∧ IsLeastPrimeWithDigits 5 n p := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ countDigit 5 p = n := ⟨q, hpq, hd⟩
  let p := Nat.find hex
  obtain ⟨hp, hcount⟩ : p.Prime ∧ countDigit 5 p = n := Nat.find_spec hex
  have hle : p ≤ q := Nat.find_min' hex ⟨hpq, hd⟩
  have hleast : IsLeastPrimeWithDigits 5 n p :=
    ⟨hp, hcount, fun r hr hrp hrc => Nat.find_min hex hr ⟨hrp, hrc⟩⟩
  have hp5 : p ≠ 5 := by
    intro h
    have := cnt_le 1 p (by omega)
    omega
  have hnd : ¬ 5 ∣ p := fun hdv => by
    have := hp.eq_one_or_self_of_dvd 5 hdv
    omega
  rw [split_any, if_neg (show p%10 ≠ 5 by omega), Nat.add_zero] at hcount
  obtain ⟨i,c,hi,hc,he⟩ := shape n (p/10) (by omega) hcount
  refine ⟨p%10,i+1,c,p,by omega,by omega,by omega,by omega,hc,?_,hleast⟩
  rw [show (5-c)*10^(i+1) = 10*((5-c)*10^i) by rw [pow_succ]; ring]
  omega
/-- The contribution of a single proper prime power cannot reach the threshold. -/
lemma prime_of_mass (n : ℕ) (hn : 1 < n) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q < 10^(n+2))
    (hm : (n : ℝ) * Real.log 10 < ∑ q ∈ s, vonMangoldt q)
    (hu : ∀ p e r f : ℕ, p.Prime → r.Prime → 2 ≤ e → 2 ≤ f →
      p^e ∈ s → r^f ∈ s → p^e = r^f) :
    ∃ q ∈ s, q.Prime := by
  by_contra! hno
  have hpos : 0 < (n : ℝ) * Real.log 10 :=
    mul_pos (by exact_mod_cast (show 0 < n by omega)) (Real.log_pos (by norm_num))
  obtain ⟨q, hq, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpos.trans hm).ne'
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff q).mp (vonMangoldt_ne_zero_iff.mp hv)
  have he' : 2 ≤ e := by
    by_contra! he1
    have : e = 1 := by omega
    subst e
    rw [pow_one] at hq
    exact hno p hq hp
  have hsum : ∑ q ∈ s, vonMangoldt q = vonMangoldt (p^e) := by
    apply Finset.sum_eq_single_of_mem _ hq
    intro y hy hne
    rw [vonMangoldt_eq_zero_iff]
    intro hpp
    obtain ⟨r, f, hr, hf, rfl⟩ := (isPrimePow_nat_iff y).mp hpp
    have hf' : 2 ≤ f := by
      by_contra! hf1
      have : f = 1 := by omega
      subst f
      rw [pow_one] at hy
      exact hno r hy hr
    exact hne (hu r f p e hr hp hf' he' hy hq)
  have hlt : p < 10^n := by
    by_contra! hge
    apply (hs _ hq).not_ge
    calc 10^(n+2) ≤ 10^(n+n) := Nat.pow_le_pow_right (by decide) (by omega)
         _ = (10^n)^2 := by rw [pow_add, sq]
         _ ≤ p^2 := Nat.pow_le_pow_left hge _
         _ ≤ p^e := Nat.pow_le_pow_right hp.pos he'
  have hlog := Real.log_lt_log (by exact_mod_cast hp.pos : (0 : ℝ) < p)
    (by exact_mod_cast hlt : (p : ℝ) < 10^n)
  rw [Real.log_pow] at hlog
  rw [hsum, vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp] at hm
  exact hlog.asymm hm

/-- The prime search is equivalent to the exact minimum assertion, pointwise in n. -/
theorem candidate_iff (n : ℕ) (hn : 1 < n) :
    (∃ b k c p : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
      p+(5-c)*10^k = 10^(n+1)/9*50 + b ∧ IsLeastPrimeWithDigits 5 n p) ↔
    ∃ b d k : ℕ, b ∈ ({1,3,7,9} : Finset ℕ) ∧ d ∈ Icc 1 5 ∧ k ∈ Icc 1 (n+1) ∧
      (10^(n+1)/9*50 + b - d*10^k).Prime := by
  constructor
  · rintro ⟨b,k,c,p,hb1,hb9,hk1,hkn,hc,he,hp,hd,_⟩
    have hp10 : 10 ≤ p := by
      by_contra! hlt
      have := cnt_le 1 p (by simpa using hlt)
      omega
    have hnd2 : ¬ 2 ∣ p := by
      intro h
      have := hp.eq_one_or_self_of_dvd 2 h
      omega
    have hnd5 : ¬ 5 ∣ p := by
      intro h
      have := hp.eq_one_or_self_of_dvd 5 h
      omega
    have he' := he
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [hj, show (5-c)*10^(j+1) = 10*((5-c)*10^j) by rw [pow_succ]; ring] at he'
    refine ⟨b,5-c,k,?_, mem_Icc.mpr (by omega),mem_Icc.mpr (by omega),?_⟩
    · simp only [mem_insert, mem_singleton]
      omega
    · rw [← he, Nat.add_sub_cancel]
      exact hp
  · rintro ⟨b,d,k,hb,hd,hk,hp⟩
    obtain ⟨_,hu,_,hc⟩ := candidate_data hn hb hd hk rfl
    exact least_from_candidate hn hp hc hu

/- Lucas certificates. The modular exponentiation uses a local recursor with a
bit budget for each prime. Adapted from CubeIntervalWitnesses by @SaveEnergy,
following @Dolcruz and @zarnab222-dev. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/OeisA216265.conjecture.R1.H2.R1.H1.lean#L12-L71 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-173036.R1.lean#L442-L452 (via LTS Wiki)
private theorem certify (q g bits : ℕ) (fs : List (ℕ × ℕ))
    (hs : fs.foldr (fun x rest => x.1.Prime ∧ rest) True) :
    let aux : ℕ → ℕ → ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
        (fun _ prev b e acc => if e = 0 then acc
          else prev (b*b % q) (e/2) (if e % 2 = 1 then acc*b % q else acc))
    let power := fun e => aux bits g e 1 % q
    1 < q ∧ q < 2^bits ∧ (fs.map (fun t => t.1 ^ t.2)).prod = q-1 ∧
      power (q-1) = 1 ∧ (fs.all fun t => decide (power ((q-1)/t.1) ≠ 1)) = true →
    q.Prime := by
  intro aux power hh
  obtain ⟨hq,hbound,hprod,hfull,hparts⟩ := hh
  have spec : ∀ f b e acc : ℕ, e < 2^f → aux f b e acc % q = acc*b^e % q := by
    intro f
    induction f with
    | zero =>
      intro b e acc he
      have : e = 0 := by simpa using he
      subst e
      simp [aux]
    | succ f ih =>
      intro b e acc he
      change (if e = 0 then acc else aux f (b*b % q) (e/2)
        (if e % 2 = 1 then acc*b % q else acc)) % q = _
      by_cases h0 : e = 0
      · simp [h0]
      rw [if_neg h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      change _ ≡ _ [MOD q]
      have hb : (b*b % q)^(e/2) ≡ b^(2*(e/2)) [MOD q] := by
        rw [pow_mul, pow_two]
        exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he2 : e = 2*(e/2) + 1 := by omega
        calc acc*b % q * (b*b % q)^(e/2) ≡ acc*b * b^(2*(e/2)) [MOD q] :=
              (Nat.mod_modEq _ _).mul hb
          _ = acc * b^(2*(e/2)+1) := by ring
          _ = acc * b^e := by rw [← he2]
      · rw [if_neg h1]
        have he2 : e = 2*(e/2) := by omega
        calc acc * (b*b % q)^(e/2) ≡ acc * b^(2*(e/2)) [MOD q] := (Nat.ModEq.refl _).mul hb
          _ = acc * b^e := by rw [← he2]
  have equiv : ∀ e : ℕ, e < 2^bits → (power e = 1 ↔ (g : ZMod q)^e = 1) := by
    intro e he
    unfold power
    rw [spec _ _ _ _ he, one_mul, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod q),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq]
  have prime_mem : ∀ x ∈ fs, x.1.Prime := by
    clear hparts hprod
    induction fs with
    | nil => simp
    | cons a l ih =>
      change a.1.Prime ∧ _ at hs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs.1
      · exact ih hs.2 x hx
  have hb : q-1 < 2^bits := by omega
  apply lucas_primality q (g : ZMod q) ((equiv _ hb).mp hfull)
  intro p hp hd heq
  rw [← hprod] at hd
  obtain ⟨y, hy, hpy⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hpx := (Nat.prime_dvd_prime_iff_eq hp (prime_mem x hx)).mp (hp.dvd_of_dvd_pow hpy)
  subst p
  have hne := of_decide_eq_true ((List.all_eq_true.mp hparts) x hx)
  exact hne ((equiv _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).mpr heq)

private theorem small_prime (p : ℕ)
    (h : 2 ≤ p ∧ p.gcd p.sqrt.factorial = 1) : p.Prime := by
  have hm := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp
    (Nat.coprime_iff_gcd_eq_one.mpr h.2)
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun z hz hs hd =>
    (not_le.mpr hm) ((Nat.minFac_le_of_dvd hz hd).trans hs)⟩
private theorem p40483 : Nat.Prime 40483 :=
  certify 40483 2 16 [(2,1),(3,2),(13,1),(173,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 173 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p40583 : Nat.Prime 40583 :=
  certify 40583 5 16 [(2,1),(103,1),(197,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 103 (by decide +kernel), small_prime 197 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p40939 : Nat.Prime 40939 :=
  certify 40939 2 16 [(2,1),(3,1),(6823,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 6823 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p41213 : Nat.Prime 41213 :=
  certify 41213 2 16 [(2,2),(10303,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 10303 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p41603 : Nat.Prime 41603 :=
  certify 41603 2 16 [(2,1),(11,1),(31,1),(61,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 61 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p42223 : Nat.Prime 42223 :=
  certify 42223 5 16 [(2,1),(3,1),(31,1),(227,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 227 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p43543 : Nat.Prime 43543 :=
  certify 43543 3 16 [(2,1),(3,2),(41,1),(59,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 59 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p44683 : Nat.Prime 44683 :=
  certify 44683 2 16 [(2,1),(3,1),(11,1),(677,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 677 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p44741 : Nat.Prime 44741 :=
  certify 44741 2 16 [(2,2),(5,1),(2237,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 2237 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p44771 : Nat.Prime 44771 :=
  certify 44771 6 16 [(2,1),(5,1),(11,2),(37,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 37 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p44959 : Nat.Prime 44959 :=
  certify 44959 3 16 [(2,1),(3,1),(59,1),(127,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 127 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p45077 : Nat.Prime 45077 :=
  certify 45077 2 16 [(2,2),(59,1),(191,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 191 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p47581 : Nat.Prime 47581 :=
  certify 47581 2 16 [(2,2),(3,1),(5,1),(13,1),(61,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 61 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p47681 : Nat.Prime 47681 :=
  certify 47681 3 16 [(2,6),(5,1),(149,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 149 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p47717 : Nat.Prime 47717 :=
  certify 47717 2 16 [(2,2),(79,1),(151,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 79 (by decide +kernel), small_prime 151 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p47743 : Nat.Prime 47743 :=
  certify 47743 3 16 [(2,1),(3,1),(73,1),(109,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 109 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p48079 : Nat.Prime 48079 :=
  certify 48079 6 16 [(2,1),(3,2),(2671,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2671 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p48239 : Nat.Prime 48239 :=
  certify 48239 7 16 [(2,1),(89,1),(271,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 89 (by decide +kernel), small_prime 271 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p48731 : Nat.Prime 48731 :=
  certify 48731 6 16 [(2,1),(5,1),(11,1),(443,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 443 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p49993 : Nat.Prime 49993 :=
  certify 49993 5 16 [(2,3),(3,1),(2083,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2083 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p51047 : Nat.Prime 51047 :=
  certify 51047 5 16 [(2,1),(25523,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 25523 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p51257 : Nat.Prime 51257 :=
  certify 51257 3 16 [(2,3),(43,1),(149,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 149 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p53569 : Nat.Prime 53569 :=
  certify 53569 19 16 [(2,6),(3,3),(31,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 31 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p53639 : Nat.Prime 53639 :=
  certify 53639 11 16 [(2,1),(13,1),(2063,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 2063 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p54101 : Nat.Prime 54101 :=
  certify 54101 3 16 [(2,2),(5,2),(541,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 541 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p54539 : Nat.Prime 54539 :=
  certify 54539 2 16 [(2,1),(11,1),(37,1),(67,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 67 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p55889 : Nat.Prime 55889 :=
  certify 55889 3 16 [(2,4),(7,1),(499,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 499 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p56311 : Nat.Prime 56311 :=
  certify 56311 6 16 [(2,1),(3,1),(5,1),(1877,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1877 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p56713 : Nat.Prime 56713 :=
  certify 56713 5 16 [(2,3),(3,1),(17,1),(139,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 139 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p57347 : Nat.Prime 57347 :=
  certify 57347 2 16 [(2,1),(53,1),(541,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 541 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p58027 : Nat.Prime 58027 :=
  certify 58027 2 16 [(2,1),(3,1),(19,1),(509,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 509 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p58657 : Nat.Prime 58657 :=
  certify 58657 5 16 [(2,5),(3,1),(13,1),(47,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 47 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p59797 : Nat.Prime 59797 :=
  certify 59797 2 16 [(2,2),(3,2),(11,1),(151,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 151 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p61379 : Nat.Prime 61379 :=
  certify 61379 2 16 [(2,1),(30689,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 30689 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p61381 : Nat.Prime 61381 :=
  certify 61381 6 16 [(2,2),(3,2),(5,1),(11,1),(31,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 31 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p62039 : Nat.Prime 62039 :=
  certify 62039 17 16 [(2,1),(31019,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 31019 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p63691 : Nat.Prime 63691 :=
  certify 63691 15 16 [(2,1),(3,1),(5,1),(11,1),(193,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 193 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p63949 : Nat.Prime 63949 :=
  certify 63949 2 16 [(2,2),(3,1),(73,2)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 73 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p64853 : Nat.Prime 64853 :=
  certify 64853 2 16 [(2,2),(31,1),(523,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 523 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p64951 : Nat.Prime 64951 :=
  certify 64951 3 16 [(2,1),(3,1),(5,2),(433,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 433 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p65717 : Nat.Prime 65717 :=
  certify 65717 2 17 [(2,2),(7,1),(2347,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 2347 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p66071 : Nat.Prime 66071 :=
  certify 66071 22 17 [(2,1),(5,1),(6607,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 6607 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p66923 : Nat.Prime 66923 :=
  certify 66923 2 17 [(2,1),(33461,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 33461 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p67763 : Nat.Prime 67763 :=
  certify 67763 2 17 [(2,1),(17,1),(1993,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 1993 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p67891 : Nat.Prime 67891 :=
  certify 67891 3 17 [(2,1),(3,1),(5,1),(31,1),(73,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 73 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p69401 : Nat.Prime 69401 :=
  certify 69401 6 17 [(2,3),(5,2),(347,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 347 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p69467 : Nat.Prime 69467 :=
  certify 69467 2 17 [(2,1),(47,1),(739,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 739 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p69473 : Nat.Prime 69473 :=
  certify 69473 3 17 [(2,5),(13,1),(167,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 167 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p70571 : Nat.Prime 70571 :=
  certify 70571 2 17 [(2,1),(5,1),(7057,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7057 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p72901 : Nat.Prime 72901 :=
  certify 72901 2 17 [(2,2),(3,6),(5,2)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p75937 : Nat.Prime 75937 :=
  certify 75937 10 17 [(2,5),(3,1),(7,1),(113,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 113 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p76733 : Nat.Prime 76733 :=
  certify 76733 2 17 [(2,2),(19183,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19183 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p77797 : Nat.Prime 77797 :=
  certify 77797 5 17 [(2,2),(3,2),(2161,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2161 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p78007 : Nat.Prime 78007 :=
  certify 78007 3 17 [(2,1),(3,1),(13001,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13001 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p78853 : Nat.Prime 78853 :=
  certify 78853 5 17 [(2,2),(3,1),(6571,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 6571 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p81223 : Nat.Prime 81223 :=
  certify 81223 5 17 [(2,1),(3,1),(13537,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13537 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p82021 : Nat.Prime 82021 :=
  certify 82021 22 17 [(2,2),(3,1),(5,1),(1367,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1367 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p82657 : Nat.Prime 82657 :=
  certify 82657 10 17 [(2,5),(3,2),(7,1),(41,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 41 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p82723 : Nat.Prime 82723 :=
  certify 82723 2 17 [(2,1),(3,1),(17,1),(811,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 811 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p84653 : Nat.Prime 84653 :=
  certify 84653 2 17 [(2,2),(21163,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 21163 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p85361 : Nat.Prime 85361 :=
  certify 85361 3 17 [(2,4),(5,1),(11,1),(97,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 97 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p86969 : Nat.Prime 86969 :=
  certify 86969 3 17 [(2,3),(7,1),(1553,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 1553 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p91997 : Nat.Prime 91997 :=
  certify 91997 2 17 [(2,2),(109,1),(211,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 211 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p94109 : Nat.Prime 94109 :=
  certify 94109 2 17 [(2,2),(7,1),(3361,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 3361 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p95989 : Nat.Prime 95989 :=
  certify 95989 6 17 [(2,2),(3,1),(19,1),(421,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 421 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p96479 : Nat.Prime 96479 :=
  certify 96479 11 17 [(2,1),(48239,1)]
    ⟨small_prime 2 (by decide +kernel), p48239, trivial⟩ (by decide +kernel)

private theorem p96769 : Nat.Prime 96769 :=
  certify 96769 22 17 [(2,9),(3,3),(7,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p99497 : Nat.Prime 99497 :=
  certify 99497 3 17 [(2,3),(12437,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 12437 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p99793 : Nat.Prime 99793 :=
  certify 99793 5 17 [(2,4),(3,4),(7,1),(11,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p100333 : Nat.Prime 100333 :=
  certify 100333 2 17 [(2,2),(3,3),(929,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 929 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p100559 : Nat.Prime 100559 :=
  certify 100559 7 17 [(2,1),(137,1),(367,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 137 (by decide +kernel), small_prime 367 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p102433 : Nat.Prime 102433 :=
  certify 102433 5 17 [(2,5),(3,1),(11,1),(97,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 97 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p106661 : Nat.Prime 106661 :=
  certify 106661 2 17 [(2,2),(5,1),(5333,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 5333 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p107279 : Nat.Prime 107279 :=
  certify 107279 7 17 [(2,1),(53639,1)]
    ⟨small_prime 2 (by decide +kernel), p53639, trivial⟩ (by decide +kernel)

private theorem p108203 : Nat.Prime 108203 :=
  certify 108203 2 17 [(2,1),(54101,1)]
    ⟨small_prime 2 (by decide +kernel), p54101, trivial⟩ (by decide +kernel)

private theorem p108287 : Nat.Prime 108287 :=
  certify 108287 5 17 [(2,1),(29,1),(1867,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 1867 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p111847 : Nat.Prime 111847 :=
  certify 111847 3 17 [(2,1),(3,1),(7,1),(2663,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 2663 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p113023 : Nat.Prime 113023 :=
  certify 113023 3 17 [(2,1),(3,3),(7,1),(13,1),(23,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 23 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p117037 : Nat.Prime 117037 :=
  certify 117037 2 17 [(2,2),(3,2),(3251,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 3251 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p118927 : Nat.Prime 118927 :=
  certify 118927 3 17 [(2,1),(3,2),(6607,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 6607 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p119699 : Nat.Prime 119699 :=
  certify 119699 2 17 [(2,1),(97,1),(617,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 97 (by decide +kernel), small_prime 617 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p120779 : Nat.Prime 120779 :=
  certify 120779 2 17 [(2,1),(7,1),(8627,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 8627 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p122693 : Nat.Prime 122693 :=
  certify 122693 2 17 [(2,2),(37,1),(829,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 829 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p123553 : Nat.Prime 123553 :=
  certify 123553 5 17 [(2,5),(3,3),(11,1),(13,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p123631 : Nat.Prime 123631 :=
  certify 123631 3 17 [(2,1),(3,1),(5,1),(13,1),(317,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 317 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p123803 : Nat.Prime 123803 :=
  certify 123803 5 17 [(2,1),(7,1),(37,1),(239,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 239 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p124753 : Nat.Prime 124753 :=
  certify 124753 5 17 [(2,4),(3,1),(23,1),(113,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 113 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p125201 : Nat.Prime 125201 :=
  certify 125201 3 17 [(2,4),(5,2),(313,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 313 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p126013 : Nat.Prime 126013 :=
  certify 126013 6 17 [(2,2),(3,1),(10501,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 10501 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p128257 : Nat.Prime 128257 :=
  certify 128257 5 17 [(2,8),(3,1),(167,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 167 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p128327 : Nat.Prime 128327 :=
  certify 128327 5 17 [(2,1),(11,1),(19,1),(307,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 307 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p129841 : Nat.Prime 129841 :=
  certify 129841 7 17 [(2,4),(3,1),(5,1),(541,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 541 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p130051 : Nat.Prime 130051 :=
  certify 130051 3 17 [(2,1),(3,2),(5,2),(17,2)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p130369 : Nat.Prime 130369 :=
  certify 130369 11 17 [(2,6),(3,1),(7,1),(97,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 97 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p131849 : Nat.Prime 131849 :=
  certify 131849 3 18 [(2,3),(16481,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 16481 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p133121 : Nat.Prime 133121 :=
  certify 133121 3 18 [(2,11),(5,1),(13,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p135449 : Nat.Prime 135449 :=
  certify 135449 3 18 [(2,3),(16931,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 16931 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p138451 : Nat.Prime 138451 :=
  certify 138451 2 18 [(2,1),(3,1),(5,2),(13,1),(71,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 71 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p140069 : Nat.Prime 140069 :=
  certify 140069 2 18 [(2,2),(19,2),(97,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 97 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p141709 : Nat.Prime 141709 :=
  certify 141709 6 18 [(2,2),(3,1),(7,2),(241,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 241 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p142529 : Nat.Prime 142529 :=
  certify 142529 3 18 [(2,6),(17,1),(131,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 131 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p143909 : Nat.Prime 143909 :=
  certify 143909 2 18 [(2,2),(35977,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 35977 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p144479 : Nat.Prime 144479 :=
  certify 144479 11 18 [(2,1),(29,1),(47,1),(53,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 53 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p145213 : Nat.Prime 145213 :=
  certify 145213 2 18 [(2,2),(3,1),(12101,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 12101 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p149771 : Nat.Prime 149771 :=
  certify 149771 6 18 [(2,1),(5,1),(17,1),(881,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 881 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p151241 : Nat.Prime 151241 :=
  certify 151241 7 18 [(2,3),(5,1),(19,1),(199,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 199 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p154807 : Nat.Prime 154807 :=
  certify 154807 3 18 [(2,1),(3,1),(25801,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 25801 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p155317 : Nat.Prime 155317 :=
  certify 155317 5 18 [(2,2),(3,1),(7,1),(43,2)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 43 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p157253 : Nat.Prime 157253 :=
  certify 157253 2 18 [(2,2),(39313,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 39313 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p159899 : Nat.Prime 159899 :=
  certify 159899 2 18 [(2,1),(31,1),(2579,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 2579 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p162473 : Nat.Prime 162473 :=
  certify 162473 3 18 [(2,3),(23,1),(883,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 883 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p166849 : Nat.Prime 166849 :=
  certify 166849 17 18 [(2,6),(3,1),(11,1),(79,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 79 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p168851 : Nat.Prime 168851 :=
  certify 168851 6 18 [(2,1),(5,2),(11,1),(307,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 307 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p169769 : Nat.Prime 169769 :=
  certify 169769 3 18 [(2,3),(21221,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 21221 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p170327 : Nat.Prime 170327 :=
  certify 170327 5 18 [(2,1),(13,1),(6551,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 6551 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p174821 : Nat.Prime 174821 :=
  certify 174821 3 18 [(2,2),(5,1),(8741,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 8741 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p176899 : Nat.Prime 176899 :=
  certify 176899 3 18 [(2,1),(3,1),(29483,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 29483 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p179407 : Nat.Prime 179407 :=
  certify 179407 3 18 [(2,1),(3,2),(9967,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 9967 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p180751 : Nat.Prime 180751 :=
  certify 180751 3 18 [(2,1),(3,1),(5,3),(241,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 241 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p184571 : Nat.Prime 184571 :=
  certify 184571 2 18 [(2,1),(5,1),(18457,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 18457 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p190763 : Nat.Prime 190763 :=
  certify 190763 11 18 [(2,1),(11,1),(13,1),(23,1),(29,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 29 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p193873 : Nat.Prime 193873 :=
  certify 193873 10 18 [(2,4),(3,1),(7,1),(577,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 577 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p200171 : Nat.Prime 200171 :=
  certify 200171 2 18 [(2,1),(5,1),(37,1),(541,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 541 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p201653 : Nat.Prime 201653 :=
  certify 201653 2 18 [(2,2),(11,1),(4583,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 4583 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p201683 : Nat.Prime 201683 :=
  certify 201683 2 18 [(2,1),(13,1),(7757,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 7757 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p202999 : Nat.Prime 202999 :=
  certify 202999 3 18 [(2,1),(3,1),(23,1),(1471,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 1471 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p205883 : Nat.Prime 205883 :=
  certify 205883 2 18 [(2,1),(311,1),(331,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 311 (by decide +kernel), small_prime 331 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p206191 : Nat.Prime 206191 :=
  certify 206191 12 18 [(2,1),(3,2),(5,1),(29,1),(79,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 79 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p210671 : Nat.Prime 210671 :=
  certify 210671 17 18 [(2,1),(5,1),(21067,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 21067 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p210811 : Nat.Prime 210811 :=
  certify 210811 14 18 [(2,1),(3,1),(5,1),(7027,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7027 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p211433 : Nat.Prime 211433 :=
  certify 211433 3 18 [(2,3),(13,1),(19,1),(107,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 107 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p213929 : Nat.Prime 213929 :=
  certify 213929 6 18 [(2,3),(11,2),(13,1),(17,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 17 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p214069 : Nat.Prime 214069 :=
  certify 214069 2 18 [(2,2),(3,1),(17839,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17839 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p216649 : Nat.Prime 216649 :=
  certify 216649 7 18 [(2,3),(3,3),(17,1),(59,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 59 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p223837 : Nat.Prime 223837 :=
  certify 223837 5 18 [(2,2),(3,1),(23,1),(811,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 811 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p224359 : Nat.Prime 224359 :=
  certify 224359 3 18 [(2,1),(3,1),(61,1),(613,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 613 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p229247 : Nat.Prime 229247 :=
  certify 229247 5 18 [(2,1),(83,1),(1381,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 1381 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p229841 : Nat.Prime 229841 :=
  certify 229841 3 18 [(2,4),(5,1),(13,2),(17,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 17 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p238151 : Nat.Prime 238151 :=
  certify 238151 7 18 [(2,1),(5,2),(11,1),(433,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 433 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p242009 : Nat.Prime 242009 :=
  certify 242009 3 18 [(2,3),(13,2),(179,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 179 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p248543 : Nat.Prime 248543 :=
  certify 248543 5 18 [(2,1),(7,1),(41,1),(433,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 433 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p252313 : Nat.Prime 252313 :=
  certify 252313 5 18 [(2,3),(3,1),(10513,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 10513 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p277603 : Nat.Prime 277603 :=
  certify 277603 2 19 [(2,1),(3,1),(13,1),(3559,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 3559 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p282019 : Nat.Prime 282019 :=
  certify 282019 2 19 [(2,1),(3,1),(11,1),(4273,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 4273 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p287629 : Nat.Prime 287629 :=
  certify 287629 6 19 [(2,2),(3,1),(11,1),(2179,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 2179 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p299903 : Nat.Prime 299903 :=
  certify 299903 5 19 [(2,1),(113,1),(1327,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 113 (by decide +kernel), small_prime 1327 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p302941 : Nat.Prime 302941 :=
  certify 302941 14 19 [(2,2),(3,4),(5,1),(11,1),(17,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p307543 : Nat.Prime 307543 :=
  certify 307543 3 19 [(2,1),(3,1),(51257,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p51257, trivial⟩ (by decide +kernel)

private theorem p311189 : Nat.Prime 311189 :=
  certify 311189 2 19 [(2,2),(77797,1)]
    ⟨small_prime 2 (by decide +kernel), p77797, trivial⟩ (by decide +kernel)

private theorem p320533 : Nat.Prime 320533 :=
  certify 320533 5 19 [(2,2),(3,1),(26711,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 26711 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p324451 : Nat.Prime 324451 :=
  certify 324451 2 19 [(2,1),(3,2),(5,2),(7,1),(103,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 103 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p327823 : Nat.Prime 327823 :=
  certify 327823 11 19 [(2,1),(3,1),(11,1),(4967,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 4967 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p334993 : Nat.Prime 334993 :=
  certify 334993 5 19 [(2,4),(3,1),(7,1),(997,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 997 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p343267 : Nat.Prime 343267 :=
  certify 343267 3 19 [(2,1),(3,1),(7,1),(11,1),(743,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 743 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p344857 : Nat.Prime 344857 :=
  certify 344857 5 19 [(2,3),(3,1),(14369,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 14369 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p348457 : Nat.Prime 348457 :=
  certify 348457 5 19 [(2,3),(3,1),(14519,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 14519 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p354007 : Nat.Prime 354007 :=
  certify 354007 3 19 [(2,1),(3,2),(71,1),(277,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 71 (by decide +kernel), small_prime 277 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p355331 : Nat.Prime 355331 :=
  certify 355331 11 19 [(2,1),(5,1),(35533,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 35533 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p356077 : Nat.Prime 356077 :=
  certify 356077 2 19 [(2,2),(3,4),(7,1),(157,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 157 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p364571 : Nat.Prime 364571 :=
  certify 364571 2 19 [(2,1),(5,1),(36457,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 36457 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p365537 : Nat.Prime 365537 :=
  certify 365537 3 19 [(2,5),(11423,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11423 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p365839 : Nat.Prime 365839 :=
  certify 365839 11 19 [(2,1),(3,1),(11,1),(23,1),(241,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 241 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p368287 : Nat.Prime 368287 :=
  certify 368287 3 19 [(2,1),(3,1),(61381,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p61381, trivial⟩ (by decide +kernel)

private theorem p369143 : Nat.Prime 369143 :=
  certify 369143 5 19 [(2,1),(184571,1)]
    ⟨small_prime 2 (by decide +kernel), p184571, trivial⟩ (by decide +kernel)

private theorem p370603 : Nat.Prime 370603 :=
  certify 370603 2 19 [(2,1),(3,3),(6863,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 6863 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p371341 : Nat.Prime 371341 :=
  certify 371341 7 19 [(2,2),(3,2),(5,1),(2063,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 2063 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p374603 : Nat.Prime 374603 :=
  certify 374603 2 19 [(2,1),(157,1),(1193,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 157 (by decide +kernel), small_prime 1193 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p376307 : Nat.Prime 376307 :=
  certify 376307 2 19 [(2,1),(7,1),(26879,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 26879 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p381737 : Nat.Prime 381737 :=
  certify 381737 3 19 [(2,3),(47717,1)]
    ⟨small_prime 2 (by decide +kernel), p47717, trivial⟩ (by decide +kernel)

private theorem p394729 : Nat.Prime 394729 :=
  certify 394729 29 19 [(2,3),(3,1),(16447,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 16447 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p407347 : Nat.Prime 407347 :=
  certify 407347 2 19 [(2,1),(3,1),(67891,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p67891, trivial⟩ (by decide +kernel)

private theorem p410281 : Nat.Prime 410281 :=
  certify 410281 17 19 [(2,3),(3,1),(5,1),(13,1),(263,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 263 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p413263 : Nat.Prime 413263 :=
  certify 413263 3 19 [(2,1),(3,4),(2551,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2551 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p414347 : Nat.Prime 414347 :=
  certify 414347 2 19 [(2,1),(31,1),(41,1),(163,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 163 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p418939 : Nat.Prime 418939 :=
  certify 418939 3 19 [(2,1),(3,1),(13,1),(41,1),(131,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 131 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p421331 : Nat.Prime 421331 :=
  certify 421331 2 19 [(2,1),(5,1),(7,1),(13,1),(463,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 463 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p423053 : Nat.Prime 423053 :=
  certify 423053 3 19 [(2,2),(7,1),(29,1),(521,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 521 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p425441 : Nat.Prime 425441 :=
  certify 425441 3 19 [(2,5),(5,1),(2659,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 2659 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p427369 : Nat.Prime 427369 :=
  certify 427369 7 19 [(2,3),(3,1),(17807,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17807 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p437953 : Nat.Prime 437953 :=
  certify 437953 5 19 [(2,6),(3,1),(2281,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2281 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p439723 : Nat.Prime 439723 :=
  certify 439723 2 19 [(2,1),(3,3),(17,1),(479,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 479 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p448373 : Nat.Prime 448373 :=
  certify 448373 2 19 [(2,2),(197,1),(569,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 197 (by decide +kernel), small_prime 569 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p450811 : Nat.Prime 450811 :=
  certify 450811 2 19 [(2,1),(3,2),(5,1),(5009,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 5009 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p455557 : Nat.Prime 455557 :=
  certify 455557 5 19 [(2,2),(3,1),(37963,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 37963 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p461273 : Nat.Prime 461273 :=
  certify 461273 3 19 [(2,3),(7,1),(8237,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 8237 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p461891 : Nat.Prime 461891 :=
  certify 461891 18 19 [(2,1),(5,1),(11,1),(13,1),(17,1),(19,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 19 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p467399 : Nat.Prime 467399 :=
  certify 467399 7 19 [(2,1),(17,1),(59,1),(233,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 233 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p490339 : Nat.Prime 490339 :=
  certify 490339 2 19 [(2,1),(3,2),(27241,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 27241 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p491353 : Nat.Prime 491353 :=
  certify 491353 5 19 [(2,3),(3,1),(59,1),(347,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 347 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p517589 : Nat.Prime 517589 :=
  certify 517589 2 19 [(2,2),(83,1),(1559,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 1559 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p519793 : Nat.Prime 519793 :=
  certify 519793 5 19 [(2,4),(3,1),(7,2),(13,1),(17,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 17 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p539677 : Nat.Prime 539677 :=
  certify 539677 2 20 [(2,2),(3,3),(19,1),(263,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 263 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p543841 : Nat.Prime 543841 :=
  certify 543841 53 20 [(2,5),(3,1),(5,1),(11,1),(103,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 103 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p568163 : Nat.Prime 568163 :=
  certify 568163 2 20 [(2,1),(7,1),(40583,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p40583, trivial⟩ (by decide +kernel)

private theorem p576613 : Nat.Prime 576613 :=
  certify 576613 2 20 [(2,2),(3,3),(19,1),(281,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 281 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p592853 : Nat.Prime 592853 :=
  certify 592853 2 20 [(2,2),(13,2),(877,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 877 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p599479 : Nat.Prime 599479 :=
  certify 599479 6 20 [(2,1),(3,1),(11,1),(31,1),(293,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 293 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p608903 : Nat.Prime 608903 :=
  certify 608903 5 20 [(2,1),(7,1),(23,1),(31,1),(61,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 61 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p618271 : Nat.Prime 618271 :=
  certify 618271 6 20 [(2,1),(3,1),(5,1),(37,1),(557,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 557 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p654001 : Nat.Prime 654001 :=
  certify 654001 7 20 [(2,4),(3,1),(5,3),(109,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 109 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p679747 : Nat.Prime 679747 :=
  certify 679747 5 20 [(2,1),(3,1),(193,1),(587,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 193 (by decide +kernel), small_prime 587 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p701761 : Nat.Prime 701761 :=
  certify 701761 13 20 [(2,6),(3,1),(5,1),(17,1),(43,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 43 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p710663 : Nat.Prime 710663 :=
  certify 710663 5 20 [(2,1),(355331,1)]
    ⟨small_prime 2 (by decide +kernel), p355331, trivial⟩ (by decide +kernel)

private theorem p711859 : Nat.Prime 711859 :=
  certify 711859 3 20 [(2,1),(3,1),(7,1),(17,1),(997,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 997 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p713563 : Nat.Prime 713563 :=
  certify 713563 5 20 [(2,1),(3,1),(118927,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p118927, trivial⟩ (by decide +kernel)

private theorem p735157 : Nat.Prime 735157 :=
  certify 735157 5 20 [(2,2),(3,4),(2269,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2269 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p745601 : Nat.Prime 745601 :=
  certify 745601 3 20 [(2,7),(5,2),(233,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 233 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p756149 : Nat.Prime 756149 :=
  certify 756149 2 20 [(2,2),(23,1),(8219,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 8219 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p767729 : Nat.Prime 767729 :=
  certify 767729 3 20 [(2,4),(13,1),(3691,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 3691 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p767831 : Nat.Prime 767831 :=
  certify 767831 7 20 [(2,1),(5,1),(7,2),(1567,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 1567 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p770927 : Nat.Prime 770927 :=
  certify 770927 5 20 [(2,1),(13,1),(149,1),(199,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 149 (by decide +kernel), small_prime 199 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p804983 : Nat.Prime 804983 :=
  certify 804983 5 20 [(2,1),(29,1),(13879,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 13879 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p805109 : Nat.Prime 805109 :=
  certify 805109 2 20 [(2,2),(431,1),(467,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 431 (by decide +kernel), small_prime 467 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p808597 : Nat.Prime 808597 :=
  certify 808597 6 20 [(2,2),(3,3),(7487,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7487 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p815341 : Nat.Prime 815341 :=
  certify 815341 6 20 [(2,2),(3,1),(5,1),(107,1),(127,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 107 (by decide +kernel), small_prime 127 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p831751 : Nat.Prime 831751 :=
  certify 831751 3 20 [(2,1),(3,1),(5,3),(1109,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1109 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p864137 : Nat.Prime 864137 :=
  certify 864137 3 20 [(2,3),(7,1),(13,1),(1187,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 1187 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p897781 : Nat.Prime 897781 :=
  certify 897781 7 20 [(2,2),(3,1),(5,1),(13,1),(1151,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 1151 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p903781 : Nat.Prime 903781 :=
  certify 903781 2 20 [(2,2),(3,2),(5,1),(5021,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 5021 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p949961 : Nat.Prime 949961 :=
  certify 949961 3 20 [(2,3),(5,1),(11,1),(17,1),(127,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 127 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p972701 : Nat.Prime 972701 :=
  certify 972701 3 20 [(2,2),(5,2),(71,1),(137,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 71 (by decide +kernel), small_prime 137 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p973051 : Nat.Prime 973051 :=
  certify 973051 2 20 [(2,1),(3,1),(5,2),(13,1),(499,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 499 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p989099 : Nat.Prime 989099 :=
  certify 989099 2 20 [(2,1),(11,1),(44959,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), p44959, trivial⟩ (by decide +kernel)

private theorem p1000537 : Nat.Prime 1000537 :=
  certify 1000537 5 20 [(2,3),(3,1),(47,1),(887,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 887 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1005101 : Nat.Prime 1005101 :=
  certify 1005101 3 20 [(2,2),(5,2),(19,1),(23,2)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 23 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1012289 : Nat.Prime 1012289 :=
  certify 1012289 3 20 [(2,6),(15817,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 15817 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1014457 : Nat.Prime 1014457 :=
  certify 1014457 13 20 [(2,3),(3,1),(43,1),(983,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 983 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1018967 : Nat.Prime 1018967 :=
  certify 1018967 5 20 [(2,1),(13,1),(39191,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 39191 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1113991 : Nat.Prime 1113991 :=
  certify 1113991 6 21 [(2,1),(3,1),(5,1),(71,1),(523,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 71 (by decide +kernel), small_prime 523 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1153849 : Nat.Prime 1153849 :=
  certify 1153849 26 21 [(2,3),(3,1),(131,1),(367,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 131 (by decide +kernel), small_prime 367 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1185707 : Nat.Prime 1185707 :=
  certify 1185707 2 21 [(2,1),(592853,1)]
    ⟨small_prime 2 (by decide +kernel), p592853, trivial⟩ (by decide +kernel)

private theorem p1191293 : Nat.Prime 1191293 :=
  certify 1191293 2 21 [(2,2),(17,1),(17519,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 17519 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1193363 : Nat.Prime 1193363 :=
  certify 1193363 2 21 [(2,1),(607,1),(983,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 607 (by decide +kernel), small_prime 983 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1212361 : Nat.Prime 1212361 :=
  certify 1212361 11 21 [(2,3),(3,1),(5,1),(10103,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 10103 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1240387 : Nat.Prime 1240387 :=
  certify 1240387 2 21 [(2,1),(3,1),(7,2),(4219,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 4219 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1249427 : Nat.Prime 1249427 :=
  certify 1249427 2 21 [(2,1),(127,1),(4919,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 127 (by decide +kernel), small_prime 4919 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1255081 : Nat.Prime 1255081 :=
  certify 1255081 17 21 [(2,3),(3,1),(5,1),(10459,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 10459 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1258469 : Nat.Prime 1258469 :=
  certify 1258469 2 21 [(2,2),(23,1),(13679,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 13679 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1264027 : Nat.Prime 1264027 :=
  certify 1264027 2 21 [(2,1),(3,1),(210671,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p210671, trivial⟩ (by decide +kernel)

private theorem p1279549 : Nat.Prime 1279549 :=
  certify 1279549 2 21 [(2,2),(3,2),(35543,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 35543 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1282133 : Nat.Prime 1282133 :=
  certify 1282133 2 21 [(2,2),(320533,1)]
    ⟨small_prime 2 (by decide +kernel), p320533, trivial⟩ (by decide +kernel)

private theorem p1292257 : Nat.Prime 1292257 :=
  certify 1292257 11 21 [(2,5),(3,2),(7,1),(641,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 641 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1297279 : Nat.Prime 1297279 :=
  certify 1297279 7 21 [(2,1),(3,2),(97,1),(743,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 97 (by decide +kernel), small_prime 743 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1299289 : Nat.Prime 1299289 :=
  certify 1299289 7 21 [(2,3),(3,1),(43,1),(1259,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 1259 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1317571 : Nat.Prime 1317571 :=
  certify 1317571 2 21 [(2,1),(3,1),(5,1),(37,1),(1187,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 1187 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1339973 : Nat.Prime 1339973 :=
  certify 1339973 2 21 [(2,2),(334993,1)]
    ⟨small_prime 2 (by decide +kernel), p334993, trivial⟩ (by decide +kernel)

private theorem p1342067 : Nat.Prime 1342067 :=
  certify 1342067 2 21 [(2,1),(11,1),(53,1),(1151,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 1151 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1367543 : Nat.Prime 1367543 :=
  certify 1367543 7 21 [(2,1),(11,2),(5651,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 5651 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1398569 : Nat.Prime 1398569 :=
  certify 1398569 3 21 [(2,3),(174821,1)]
    ⟨small_prime 2 (by decide +kernel), p174821, trivial⟩ (by decide +kernel)

private theorem p1519733 : Nat.Prime 1519733 :=
  certify 1519733 2 21 [(2,2),(17,1),(22349,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 22349 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1535663 : Nat.Prime 1535663 :=
  certify 1535663 5 21 [(2,1),(767831,1)]
    ⟨small_prime 2 (by decide +kernel), p767831, trivial⟩ (by decide +kernel)

private theorem p1543067 : Nat.Prime 1543067 :=
  certify 1543067 2 21 [(2,1),(7,1),(19,1),(5801,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 5801 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1562131 : Nat.Prime 1562131 :=
  certify 1562131 2 21 [(2,1),(3,2),(5,1),(17,1),(1021,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 1021 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1623437 : Nat.Prime 1623437 :=
  certify 1623437 2 21 [(2,2),(19,1),(41,1),(521,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 521 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1678363 : Nat.Prime 1678363 :=
  certify 1678363 2 21 [(2,1),(3,1),(7,1),(89,1),(449,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 89 (by decide +kernel), small_prime 449 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1696417 : Nat.Prime 1696417 :=
  certify 1696417 11 21 [(2,5),(3,1),(41,1),(431,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 431 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1698127 : Nat.Prime 1698127 :=
  certify 1698127 3 21 [(2,1),(3,1),(73,1),(3877,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 3877 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1726931 : Nat.Prime 1726931 :=
  certify 1726931 2 21 [(2,1),(5,1),(59,1),(2927,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 2927 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1757617 : Nat.Prime 1757617 :=
  certify 1757617 5 21 [(2,4),(3,1),(7,1),(5231,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 5231 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1758893 : Nat.Prime 1758893 :=
  certify 1758893 2 21 [(2,2),(439723,1)]
    ⟨small_prime 2 (by decide +kernel), p439723, trivial⟩ (by decide +kernel)

private theorem p1788529 : Nat.Prime 1788529 :=
  certify 1788529 17 21 [(2,4),(3,1),(7,1),(5323,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 5323 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1795141 : Nat.Prime 1795141 :=
  certify 1795141 6 21 [(2,2),(3,2),(5,1),(9973,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 9973 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1842079 : Nat.Prime 1842079 :=
  certify 1842079 3 21 [(2,1),(3,1),(7,1),(61,1),(719,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 719 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1851779 : Nat.Prime 1851779 :=
  certify 1851779 2 21 [(2,1),(19,1),(48731,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), p48731, trivial⟩ (by decide +kernel)

private theorem p1898681 : Nat.Prime 1898681 :=
  certify 1898681 3 21 [(2,3),(5,1),(7,1),(6781,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 6781 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1960669 : Nat.Prime 1960669 :=
  certify 1960669 2 21 [(2,2),(3,2),(107,1),(509,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 107 (by decide +kernel), small_prime 509 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1999957 : Nat.Prime 1999957 :=
  certify 1999957 13 21 [(2,2),(3,1),(7,1),(29,1),(821,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 821 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2004833 : Nat.Prime 2004833 :=
  certify 2004833 3 21 [(2,5),(31,1),(43,1),(47,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 47 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2016877 : Nat.Prime 2016877 :=
  certify 2016877 2 21 [(2,2),(3,1),(131,1),(1283,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 131 (by decide +kernel), small_prime 1283 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2030419 : Nat.Prime 2030419 :=
  certify 2030419 2 21 [(2,1),(3,2),(13,1),(8677,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 8677 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2174171 : Nat.Prime 2174171 :=
  certify 2174171 2 22 [(2,1),(5,1),(19,1),(11443,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 11443 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2187901 : Nat.Prime 2187901 :=
  certify 2187901 2 22 [(2,2),(3,2),(5,2),(11,1),(13,1),(17,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 17 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2193223 : Nat.Prime 2193223 :=
  certify 2193223 3 22 [(2,1),(3,1),(365537,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p365537, trivial⟩ (by decide +kernel)

private theorem p2236921 : Nat.Prime 2236921 :=
  certify 2236921 13 22 [(2,3),(3,1),(5,1),(7,1),(2663,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 2663 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2367671 : Nat.Prime 2367671 :=
  certify 2367671 11 22 [(2,1),(5,1),(59,1),(4013,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 4013 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2390543 : Nat.Prime 2390543 :=
  certify 2390543 5 22 [(2,1),(7,1),(11,1),(19,2),(43,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 43 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2408201 : Nat.Prime 2408201 :=
  certify 2408201 7 22 [(2,3),(5,2),(12041,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 12041 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2444083 : Nat.Prime 2444083 :=
  certify 2444083 2 22 [(2,1),(3,1),(407347,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p407347, trivial⟩ (by decide +kernel)

private theorem p2509907 : Nat.Prime 2509907 :=
  certify 2509907 2 22 [(2,1),(7,1),(61,1),(2939,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 2939 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2563937 : Nat.Prime 2563937 :=
  certify 2563937 3 22 [(2,5),(19,1),(4217,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 4217 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2609071 : Nat.Prime 2609071 :=
  certify 2609071 15 22 [(2,1),(3,1),(5,1),(86969,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p86969, trivial⟩ (by decide +kernel)

private theorem p2648731 : Nat.Prime 2648731 :=
  certify 2648731 2 22 [(2,1),(3,1),(5,1),(7,1),(12613,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 12613 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2655941 : Nat.Prime 2655941 :=
  certify 2655941 2 22 [(2,2),(5,1),(7,1),(61,1),(311,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 311 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2664173 : Nat.Prime 2664173 :=
  certify 2664173 3 22 [(2,2),(7,1),(17,1),(29,1),(193,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 193 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2719883 : Nat.Prime 2719883 :=
  certify 2719883 2 22 [(2,1),(11,1),(123631,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), p123631, trivial⟩ (by decide +kernel)

private theorem p2767693 : Nat.Prime 2767693 :=
  certify 2767693 2 22 [(2,2),(3,1),(19,1),(61,1),(199,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 199 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2803799 : Nat.Prime 2803799 :=
  certify 2803799 11 22 [(2,1),(59,1),(23761,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 23761 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2858641 : Nat.Prime 2858641 :=
  certify 2858641 13 22 [(2,4),(3,1),(5,1),(43,1),(277,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 277 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2878181 : Nat.Prime 2878181 :=
  certify 2878181 2 22 [(2,2),(5,1),(143909,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p143909, trivial⟩ (by decide +kernel)

private theorem p2948233 : Nat.Prime 2948233 :=
  certify 2948233 10 22 [(2,3),(3,1),(7,2),(23,1),(109,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 109 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3002473 : Nat.Prime 3002473 :=
  certify 3002473 7 22 [(2,3),(3,2),(11,1),(17,1),(223,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 223 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3030113 : Nat.Prime 3030113 :=
  certify 3030113 3 22 [(2,5),(23,2),(179,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 179 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3039467 : Nat.Prime 3039467 :=
  certify 3039467 2 22 [(2,1),(1519733,1)]
    ⟨small_prime 2 (by decide +kernel), p1519733, trivial⟩ (by decide +kernel)

private theorem p3063187 : Nat.Prime 3063187 :=
  certify 3063187 2 22 [(2,1),(3,2),(7,2),(23,1),(151,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 151 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3097151 : Nat.Prime 3097151 :=
  certify 3097151 7 22 [(2,1),(5,2),(7,1),(8849,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 8849 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3109549 : Nat.Prime 3109549 :=
  certify 3109549 2 22 [(2,2),(3,1),(13,1),(31,1),(643,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 643 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3215983 : Nat.Prime 3215983 :=
  certify 3215983 3 22 [(2,1),(3,1),(7,1),(11,1),(6961,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 6961 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3270257 : Nat.Prime 3270257 :=
  certify 3270257 3 22 [(2,4),(11,1),(17,1),(1093,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 1093 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3353447 : Nat.Prime 3353447 :=
  certify 3353447 5 22 [(2,1),(23,1),(72901,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), p72901, trivial⟩ (by decide +kernel)

private theorem p3430499 : Nat.Prime 3430499 :=
  certify 3430499 2 22 [(2,1),(17,1),(163,1),(619,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 163 (by decide +kernel), small_prime 619 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3493103 : Nat.Prime 3493103 :=
  certify 3493103 5 22 [(2,1),(23,1),(75937,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), p75937, trivial⟩ (by decide +kernel)

private theorem p3555557 : Nat.Prime 3555557 :=
  certify 3555557 2 22 [(2,2),(67,1),(13267,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 13267 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3620369 : Nat.Prime 3620369 :=
  certify 3620369 3 22 [(2,4),(353,1),(641,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 353 (by decide +kernel), small_prime 641 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3709691 : Nat.Prime 3709691 :=
  certify 3709691 2 22 [(2,1),(5,1),(107,1),(3467,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 107 (by decide +kernel), small_prime 3467 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3775679 : Nat.Prime 3775679 :=
  certify 3775679 13 22 [(2,1),(1009,1),(1871,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 1009 (by decide +kernel), small_prime 1871 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3791033 : Nat.Prime 3791033 :=
  certify 3791033 3 22 [(2,3),(7,2),(19,1),(509,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 509 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3792307 : Nat.Prime 3792307 :=
  certify 3792307 2 22 [(2,1),(3,1),(7,2),(12899,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 12899 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3803203 : Nat.Prime 3803203 :=
  certify 3803203 5 22 [(2,1),(3,2),(13,1),(16253,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 16253 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p4002337 : Nat.Prime 4002337 :=
  certify 4002337 7 22 [(2,5),(3,2),(13,1),(1069,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 1069 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p4013027 : Nat.Prime 4013027 :=
  certify 4013027 2 22 [(2,1),(1069,1),(1877,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 1069 (by decide +kernel), small_prime 1877 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p4105711 : Nat.Prime 4105711 :=
  certify 4105711 15 22 [(2,1),(3,2),(5,1),(7,4),(19,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p4266601 : Nat.Prime 4266601 :=
  certify 4266601 14 23 [(2,3),(3,1),(5,2),(13,1),(547,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 547 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p4441751 : Nat.Prime 4441751 :=
  certify 4441751 19 23 [(2,1),(5,3),(109,1),(163,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 163 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p4495237 : Nat.Prime 4495237 :=
  certify 4495237 2 23 [(2,2),(3,1),(374603,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p374603, trivial⟩ (by decide +kernel)

private theorem p5066381 : Nat.Prime 5066381 :=
  certify 5066381 3 23 [(2,2),(5,1),(11,1),(23029,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 23029 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p5199577 : Nat.Prime 5199577 :=
  certify 5199577 10 23 [(2,3),(3,1),(216649,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p216649, trivial⟩ (by decide +kernel)

private theorem p5328347 : Nat.Prime 5328347 :=
  certify 5328347 2 23 [(2,1),(2664173,1)]
    ⟨small_prime 2 (by decide +kernel), p2664173, trivial⟩ (by decide +kernel)

private theorem p5369491 : Nat.Prime 5369491 :=
  certify 5369491 3 23 [(2,1),(3,4),(5,1),(7,1),(947,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 947 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p5607599 : Nat.Prime 5607599 :=
  certify 5607599 7 23 [(2,1),(2803799,1)]
    ⟨small_prime 2 (by decide +kernel), p2803799, trivial⟩ (by decide +kernel)

private theorem p5722891 : Nat.Prime 5722891 :=
  certify 5722891 2 23 [(2,1),(3,1),(5,1),(190763,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p190763, trivial⟩ (by decide +kernel)

private theorem p5779649 : Nat.Prime 5779649 :=
  certify 5779649 6 23 [(2,6),(7,2),(19,1),(97,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 97 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p5922743 : Nat.Prime 5922743 :=
  certify 5922743 5 23 [(2,1),(7,1),(423053,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p423053, trivial⟩ (by decide +kernel)

private theorem p6017003 : Nat.Prime 6017003 :=
  certify 6017003 2 23 [(2,1),(67,1),(83,1),(541,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 541 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p6279463 : Nat.Prime 6279463 :=
  certify 6279463 3 23 [(2,1),(3,2),(7,1),(19,1),(43,1),(61,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 61 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p6326233 : Nat.Prime 6326233 :=
  certify 6326233 15 23 [(2,3),(3,1),(11,1),(31,1),(773,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 773 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p6761551 : Nat.Prime 6761551 :=
  certify 6761551 3 23 [(2,1),(3,1),(5,2),(45077,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p45077, trivial⟩ (by decide +kernel)

private theorem p6860999 : Nat.Prime 6860999 :=
  certify 6860999 13 23 [(2,1),(3430499,1)]
    ⟨small_prime 2 (by decide +kernel), p3430499, trivial⟩ (by decide +kernel)

private theorem p7029787 : Nat.Prime 7029787 :=
  certify 7029787 5 23 [(2,1),(3,1),(139,1),(8429,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 139 (by decide +kernel), small_prime 8429 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p7147759 : Nat.Prime 7147759 :=
  certify 7147759 3 23 [(2,1),(3,1),(1191293,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p1191293, trivial⟩ (by decide +kernel)

private theorem p7248551 : Nat.Prime 7248551 :=
  certify 7248551 7 23 [(2,1),(5,2),(29,1),(4999,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 4999 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p7306837 : Nat.Prime 7306837 :=
  certify 7306837 2 23 [(2,2),(3,1),(608903,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p608903, trivial⟩ (by decide +kernel)

private theorem p7330303 : Nat.Prime 7330303 :=
  certify 7330303 3 23 [(2,1),(3,2),(7,2),(8311,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 8311 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p7674971 : Nat.Prime 7674971 :=
  certify 7674971 2 23 [(2,1),(5,1),(389,1),(1973,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 389 (by decide +kernel), small_prime 1973 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p7924237 : Nat.Prime 7924237 :=
  certify 7924237 2 23 [(2,2),(3,1),(23,1),(28711,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 28711 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p8637929 : Nat.Prime 8637929 :=
  certify 8637929 3 24 [(2,3),(13,2),(6389,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 6389 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p8762951 : Nat.Prime 8762951 :=
  certify 8762951 7 24 [(2,1),(5,2),(7,1),(25037,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 25037 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p8763901 : Nat.Prime 8763901 :=
  certify 8763901 2 24 [(2,2),(3,1),(5,2),(131,1),(223,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 131 (by decide +kernel), small_prime 223 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p8823307 : Nat.Prime 8823307 :=
  certify 8823307 3 24 [(2,1),(3,1),(17,1),(23,1),(3761,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 3761 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p9155233 : Nat.Prime 9155233 :=
  certify 9155233 5 24 [(2,5),(3,2),(83,1),(383,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 383 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p9358189 : Nat.Prime 9358189 :=
  certify 9358189 6 24 [(2,2),(3,1),(7,1),(37,1),(3011,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 3011 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p9547129 : Nat.Prime 9547129 :=
  certify 9547129 17 24 [(2,3),(3,2),(97,1),(1367,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 97 (by decide +kernel), small_prime 1367 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p9687361 : Nat.Prime 9687361 :=
  certify 9687361 7 24 [(2,6),(3,1),(5,1),(10091,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 10091 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p9789193 : Nat.Prime 9789193 :=
  certify 9789193 10 24 [(2,3),(3,2),(7,1),(19423,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19423 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p10010941 : Nat.Prime 10010941 :=
  certify 10010941 2 24 [(2,2),(3,1),(5,1),(166849,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p166849, trivial⟩ (by decide +kernel)

private theorem p10069121 : Nat.Prime 10069121 :=
  certify 10069121 3 24 [(2,7),(5,1),(15733,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 15733 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p11128879 : Nat.Prime 11128879 :=
  certify 11128879 6 24 [(2,1),(3,2),(618271,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p618271, trivial⟩ (by decide +kernel)

private theorem p11861089 : Nat.Prime 11861089 :=
  certify 11861089 13 24 [(2,5),(3,1),(123553,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p123553, trivial⟩ (by decide +kernel)

private theorem p12352981 : Nat.Prime 12352981 :=
  certify 12352981 22 24 [(2,2),(3,1),(5,1),(205883,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p205883, trivial⟩ (by decide +kernel)

private theorem p13133371 : Nat.Prime 13133371 :=
  certify 13133371 2 24 [(2,1),(3,1),(5,1),(19,1),(23041,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 23041 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p14265539 : Nat.Prime 14265539 :=
  certify 14265539 2 24 [(2,1),(7,1),(1018967,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p1018967, trivial⟩ (by decide +kernel)

private theorem p14338609 : Nat.Prime 14338609 :=
  certify 14338609 7 24 [(2,4),(3,1),(43,1),(6947,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 6947 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p14740463 : Nat.Prime 14740463 :=
  certify 14740463 10 24 [(2,1),(11,2),(17,1),(3583,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 3583 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p14824573 : Nat.Prime 14824573 :=
  certify 14824573 2 24 [(2,2),(3,1),(7,1),(31,1),(5693,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 5693 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p14824939 : Nat.Prime 14824939 :=
  certify 14824939 2 24 [(2,1),(3,1),(37,1),(43,1),(1553,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 1553 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p15357101 : Nat.Prime 15357101 :=
  certify 15357101 2 24 [(2,2),(5,2),(11,1),(23,1),(607,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 607 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p15637201 : Nat.Prime 15637201 :=
  certify 15637201 11 24 [(2,4),(3,1),(5,2),(83,1),(157,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 157 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p16009349 : Nat.Prime 16009349 :=
  certify 16009349 2 24 [(2,2),(4002337,1)]
    ⟨small_prime 2 (by decide +kernel), p4002337, trivial⟩ (by decide +kernel)

private theorem p16482107 : Nat.Prime 16482107 :=
  certify 16482107 2 24 [(2,1),(541,1),(15233,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 541 (by decide +kernel), small_prime 15233 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p16506089 : Nat.Prime 16506089 :=
  certify 16506089 3 24 [(2,3),(23,1),(109,1),(823,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 823 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p17508619 : Nat.Prime 17508619 :=
  certify 17508619 2 25 [(2,1),(3,2),(972701,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p972701, trivial⟩ (by decide +kernel)

private theorem p19281631 : Nat.Prime 19281631 :=
  certify 19281631 6 25 [(2,1),(3,1),(5,1),(43,1),(14947,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 14947 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p19370111 : Nat.Prime 19370111 :=
  certify 19370111 13 25 [(2,1),(5,1),(47,1),(41213,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 47 (by decide +kernel), p41213, trivial⟩ (by decide +kernel)

private theorem p19743587 : Nat.Prime 19743587 :=
  certify 19743587 2 25 [(2,1),(113,1),(199,1),(439,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 113 (by decide +kernel), small_prime 199 (by decide +kernel), small_prime 439 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p19781981 : Nat.Prime 19781981 :=
  certify 19781981 2 25 [(2,2),(5,1),(989099,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p989099, trivial⟩ (by decide +kernel)

private theorem p21252403 : Nat.Prime 21252403 :=
  certify 21252403 3 25 [(2,1),(3,3),(103,1),(3821,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 103 (by decide +kernel), small_prime 3821 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p22803917 : Nat.Prime 22803917 :=
  certify 22803917 2 25 [(2,2),(1451,1),(3929,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 1451 (by decide +kernel), small_prime 3929 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p23129591 : Nat.Prime 23129591 :=
  certify 23129591 7 25 [(2,1),(5,1),(11,1),(283,1),(743,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 283 (by decide +kernel), small_prime 743 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p24691523 : Nat.Prime 24691523 :=
  certify 24691523 2 25 [(2,1),(199,1),(62039,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 199 (by decide +kernel), p62039, trivial⟩ (by decide +kernel)

private theorem p24866761 : Nat.Prime 24866761 :=
  certify 24866761 14 25 [(2,3),(3,1),(5,1),(47,1),(4409,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 4409 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p25497281 : Nat.Prime 25497281 :=
  certify 25497281 6 25 [(2,6),(5,1),(17,1),(43,1),(109,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 109 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p25582591 : Nat.Prime 25582591 :=
  certify 25582591 3 25 [(2,1),(3,2),(5,1),(11,1),(25841,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 25841 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p26127631 : Nat.Prime 26127631 :=
  certify 26127631 3 25 [(2,1),(3,3),(5,1),(96769,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p96769, trivial⟩ (by decide +kernel)

private theorem p26147039 : Nat.Prime 26147039 :=
  certify 26147039 14 25 [(2,1),(29,1),(450811,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 29 (by decide +kernel), p450811, trivial⟩ (by decide +kernel)

private theorem p28640713 : Nat.Prime 28640713 :=
  certify 28640713 5 25 [(2,3),(3,1),(1193363,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p1193363, trivial⟩ (by decide +kernel)

private theorem p28765027 : Nat.Prime 28765027 :=
  certify 28765027 5 25 [(2,1),(3,2),(41,1),(38977,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 38977 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p29447563 : Nat.Prime 29447563 :=
  certify 29447563 2 25 [(2,1),(3,1),(1423,1),(3449,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 1423 (by decide +kernel), small_prime 3449 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p29482331 : Nat.Prime 29482331 :=
  certify 29482331 2 25 [(2,1),(5,1),(2948233,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p2948233, trivial⟩ (by decide +kernel)

private theorem p29517199 : Nat.Prime 29517199 :=
  certify 29517199 3 25 [(2,1),(3,1),(137,1),(149,1),(241,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 137 (by decide +kernel), small_prime 149 (by decide +kernel), small_prime 241 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p30206201 : Nat.Prime 30206201 :=
  certify 30206201 6 25 [(2,3),(5,2),(19,1),(7949,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 7949 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p32018699 : Nat.Prime 32018699 :=
  certify 32018699 2 25 [(2,1),(16009349,1)]
    ⟨small_prime 2 (by decide +kernel), p16009349, trivial⟩ (by decide +kernel)

private theorem p32259329 : Nat.Prime 32259329 :=
  certify 32259329 3 25 [(2,8),(126013,1)]
    ⟨small_prime 2 (by decide +kernel), p126013, trivial⟩ (by decide +kernel)

private theorem p32923721 : Nat.Prime 32923721 :=
  certify 32923721 3 25 [(2,3),(5,1),(223,1),(3691,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 223 (by decide +kernel), small_prime 3691 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p35293229 : Nat.Prime 35293229 :=
  certify 35293229 2 26 [(2,2),(8823307,1)]
    ⟨small_prime 2 (by decide +kernel), p8823307, trivial⟩ (by decide +kernel)

private theorem p37563233 : Nat.Prime 37563233 :=
  certify 37563233 3 26 [(2,5),(7,1),(23,2),(317,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 317 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p37714091 : Nat.Prime 37714091 :=
  certify 37714091 2 26 [(2,1),(5,1),(241,1),(15649,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 241 (by decide +kernel), small_prime 15649 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p38032031 : Nat.Prime 38032031 :=
  certify 38032031 11 26 [(2,1),(5,1),(3803203,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p3803203, trivial⟩ (by decide +kernel)

private theorem p39693281 : Nat.Prime 39693281 :=
  certify 39693281 3 26 [(2,5),(5,1),(11,1),(19,1),(1187,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 1187 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p39733543 : Nat.Prime 39733543 :=
  certify 39733543 5 26 [(2,1),(3,2),(643,1),(3433,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 643 (by decide +kernel), small_prime 3433 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p42232759 : Nat.Prime 42232759 :=
  certify 42232759 3 26 [(2,1),(3,1),(29,1),(251,1),(967,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 251 (by decide +kernel), small_prime 967 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p43080313 : Nat.Prime 43080313 :=
  certify 43080313 7 26 [(2,3),(3,1),(11,1),(17,1),(29,1),(331,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 331 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p44982563 : Nat.Prime 44982563 :=
  certify 44982563 2 26 [(2,1),(4111,1),(5471,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 4111 (by decide +kernel), small_prime 5471 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p46657729 : Nat.Prime 46657729 :=
  certify 46657729 7 26 [(2,6),(3,3),(13,1),(31,1),(67,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 67 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p48115993 : Nat.Prime 48115993 :=
  certify 48115993 10 26 [(2,3),(3,1),(2004833,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p2004833, trivial⟩ (by decide +kernel)

private theorem p48800027 : Nat.Prime 48800027 :=
  certify 48800027 2 26 [(2,1),(11,2),(201653,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), p201653, trivial⟩ (by decide +kernel)

private theorem p49286239 : Nat.Prime 49286239 :=
  certify 49286239 3 26 [(2,1),(3,1),(727,1),(11299,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 727 (by decide +kernel), small_prime 11299 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p52270997 : Nat.Prime 52270997 :=
  certify 52270997 2 26 [(2,2),(23,1),(568163,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), p568163, trivial⟩ (by decide +kernel)

private theorem p54931399 : Nat.Prime 54931399 :=
  certify 54931399 6 26 [(2,1),(3,1),(9155233,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p9155233, trivial⟩ (by decide +kernel)

private theorem p55155553 : Nat.Prime 55155553 :=
  certify 55155553 5 26 [(2,5),(3,1),(227,1),(2531,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 227 (by decide +kernel), small_prime 2531 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p55555553 : Nat.Prime 55555553 :=
  certify 55555553 3 26 [(2,5),(13,1),(83,1),(1609,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 1609 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p62730331 : Nat.Prime 62730331 :=
  certify 62730331 2 26 [(2,1),(3,1),(5,1),(13,1),(239,1),(673,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 239 (by decide +kernel), small_prime 673 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p63278381 : Nat.Prime 63278381 :=
  certify 63278381 2 26 [(2,2),(5,1),(11,1),(287629,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), p287629, trivial⟩ (by decide +kernel)

private theorem p63725317 : Nat.Prime 63725317 :=
  certify 63725317 6 26 [(2,2),(3,1),(17,1),(19,1),(41,1),(401,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 401 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p64518659 : Nat.Prime 64518659 :=
  certify 64518659 2 26 [(2,1),(32259329,1)]
    ⟨small_prime 2 (by decide +kernel), p32259329, trivial⟩ (by decide +kernel)

private theorem p68379041 : Nat.Prime 68379041 :=
  certify 68379041 3 27 [(2,5),(5,1),(427369,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p427369, trivial⟩ (by decide +kernel)

private theorem p71658953 : Nat.Prime 71658953 :=
  certify 71658953 3 27 [(2,3),(367,1),(24407,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 367 (by decide +kernel), small_prime 24407 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p73396073 : Nat.Prime 73396073 :=
  certify 73396073 3 27 [(2,3),(17,1),(539677,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), p539677, trivial⟩ (by decide +kernel)

private theorem p75758051 : Nat.Prime 75758051 :=
  certify 75758051 6 27 [(2,1),(5,2),(271,1),(5591,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 271 (by decide +kernel), small_prime 5591 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p76049461 : Nat.Prime 76049461 :=
  certify 76049461 6 27 [(2,2),(3,2),(5,1),(409,1),(1033,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 409 (by decide +kernel), small_prime 1033 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p76784273 : Nat.Prime 76784273 :=
  certify 76784273 3 27 [(2,4),(31,1),(154807,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 31 (by decide +kernel), p154807, trivial⟩ (by decide +kernel)

private theorem p78462551 : Nat.Prime 78462551 :=
  certify 78462551 13 27 [(2,1),(5,2),(31,1),(223,1),(227,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 223 (by decide +kernel), small_prime 227 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p79386563 : Nat.Prime 79386563 :=
  certify 79386563 2 27 [(2,1),(39693281,1)]
    ⟨small_prime 2 (by decide +kernel), p39693281, trivial⟩ (by decide +kernel)

private theorem p83732227 : Nat.Prime 83732227 :=
  certify 83732227 3 27 [(2,1),(3,1),(83,1),(383,1),(439,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 383 (by decide +kernel), small_prime 439 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p90074191 : Nat.Prime 90074191 :=
  certify 90074191 3 27 [(2,1),(3,1),(5,1),(3002473,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p3002473, trivial⟩ (by decide +kernel)

private theorem p94310269 : Nat.Prime 94310269 :=
  certify 94310269 2 27 [(2,2),(3,1),(13,1),(223,1),(2711,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 223 (by decide +kernel), small_prime 2711 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p104378233 : Nat.Prime 104378233 :=
  certify 104378233 5 27 [(2,3),(3,1),(7,2),(17,1),(23,1),(227,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 227 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p109570939 : Nat.Prime 109570939 :=
  certify 109570939 2 27 [(2,1),(3,1),(383,1),(47681,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 383 (by decide +kernel), p47681, trivial⟩ (by decide +kernel)

private theorem p112151981 : Nat.Prime 112151981 :=
  certify 112151981 2 27 [(2,2),(5,1),(5607599,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p5607599, trivial⟩ (by decide +kernel)

private theorem p114135017 : Nat.Prime 114135017 :=
  certify 114135017 3 27 [(2,3),(23,1),(373,1),(1663,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 373 (by decide +kernel), small_prime 1663 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p114399661 : Nat.Prime 114399661 :=
  certify 114399661 6 27 [(2,2),(3,1),(5,1),(811,1),(2351,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 811 (by decide +kernel), small_prime 2351 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p116909393 : Nat.Prime 116909393 :=
  certify 116909393 3 27 [(2,4),(7306837,1)]
    ⟨small_prime 2 (by decide +kernel), p7306837, trivial⟩ (by decide +kernel)

private theorem p120714571 : Nat.Prime 120714571 :=
  certify 120714571 2 27 [(2,1),(3,3),(5,1),(67,1),(6673,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 6673 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p126556763 : Nat.Prime 126556763 :=
  certify 126556763 2 27 [(2,1),(63278381,1)]
    ⟨small_prime 2 (by decide +kernel), p63278381, trivial⟩ (by decide +kernel)

private theorem p135170599 : Nat.Prime 135170599 :=
  certify 135170599 3 28 [(2,1),(3,1),(19,1),(1185707,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), p1185707, trivial⟩ (by decide +kernel)

private theorem p148258189 : Nat.Prime 148258189 :=
  certify 148258189 2 28 [(2,2),(3,6),(13,1),(3911,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 3911 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p158568107 : Nat.Prime 158568107 :=
  certify 158568107 2 28 [(2,1),(3533,1),(22441,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3533 (by decide +kernel), small_prime 22441 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p163317239 : Nat.Prime 163317239 :=
  certify 163317239 7 28 [(2,1),(7,1),(31,1),(376307,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 31 (by decide +kernel), p376307, trivial⟩ (by decide +kernel)

private theorem p169363963 : Nat.Prime 169363963 :=
  certify 169363963 2 28 [(2,1),(3,2),(17,1),(293,1),(1889,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 293 (by decide +kernel), small_prime 1889 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p177808919 : Nat.Prime 177808919 :=
  certify 177808919 7 28 [(2,1),(7,1),(29,1),(437953,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 29 (by decide +kernel), p437953, trivial⟩ (by decide +kernel)

private theorem p177899269 : Nat.Prime 177899269 :=
  certify 177899269 2 28 [(2,2),(3,1),(14824939,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p14824939, trivial⟩ (by decide +kernel)

private theorem p184798181 : Nat.Prime 184798181 :=
  certify 184798181 3 28 [(2,2),(5,1),(7,1),(19,1),(69473,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), p69473, trivial⟩ (by decide +kernel)

private theorem p190273981 : Nat.Prime 190273981 :=
  certify 190273981 10 28 [(2,2),(3,1),(5,1),(13,1),(19,1),(37,1),(347,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 347 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p197023237 : Nat.Prime 197023237 :=
  certify 197023237 5 28 [(2,2),(3,1),(19,1),(864137,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), p864137, trivial⟩ (by decide +kernel)

private theorem p202805333 : Nat.Prime 202805333 :=
  certify 202805333 2 28 [(2,2),(1361,1),(37253,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 1361 (by decide +kernel), small_prime 37253 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p222577867 : Nat.Prime 222577867 :=
  certify 222577867 2 28 [(2,1),(3,2),(7,1),(37,1),(47743,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 37 (by decide +kernel), p47743, trivial⟩ (by decide +kernel)

private theorem p230281427 : Nat.Prime 230281427 :=
  certify 230281427 2 28 [(2,1),(43,1),(103,1),(25997,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 103 (by decide +kernel), small_prime 25997 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p238602761 : Nat.Prime 238602761 :=
  certify 238602761 3 28 [(2,3),(5,1),(11,1),(19,1),(28541,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 28541 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p243550543 : Nat.Prime 243550543 :=
  certify 243550543 5 28 [(2,1),(3,1),(23,2),(76733,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), p76733, trivial⟩ (by decide +kernel)

private theorem p248155933 : Nat.Prime 248155933 :=
  certify 248155933 2 28 [(2,2),(3,1),(3571,1),(5791,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 3571 (by decide +kernel), small_prime 5791 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p252604553 : Nat.Prime 252604553 :=
  certify 252604553 3 28 [(2,3),(373,1),(84653,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 373 (by decide +kernel), p84653, trivial⟩ (by decide +kernel)

private theorem p277296949 : Nat.Prime 277296949 :=
  certify 277296949 2 29 [(2,2),(3,2),(199,1),(38707,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 199 (by decide +kernel), small_prime 38707 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p291865643 : Nat.Prime 291865643 :=
  certify 291865643 2 29 [(2,1),(131,1),(1113991,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 131 (by decide +kernel), p1113991, trivial⟩ (by decide +kernel)

private theorem p324274151 : Nat.Prime 324274151 :=
  certify 324274151 11 29 [(2,1),(5,2),(17,1),(47,1),(8117,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 8117 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p325995581 : Nat.Prime 325995581 :=
  certify 325995581 2 29 [(2,2),(5,1),(53,1),(307543,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 53 (by decide +kernel), p307543, trivial⟩ (by decide +kernel)

private theorem p329397169 : Nat.Prime 329397169 :=
  certify 329397169 7 29 [(2,4),(3,1),(17,1),(23,1),(17551,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 17551 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p343172083 : Nat.Prime 343172083 :=
  certify 343172083 2 29 [(2,1),(3,1),(11,1),(5199577,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), p5199577, trivial⟩ (by decide +kernel)

private theorem p348392981 : Nat.Prime 348392981 :=
  certify 348392981 2 29 [(2,2),(5,1),(13,1),(1339973,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), p1339973, trivial⟩ (by decide +kernel)

private theorem p353039521 : Nat.Prime 353039521 :=
  certify 353039521 11 29 [(2,5),(3,1),(5,1),(41,1),(17939,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 17939 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p361598659 : Nat.Prime 361598659 :=
  certify 361598659 3 29 [(2,1),(3,1),(1601,1),(37643,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 1601 (by decide +kernel), small_prime 37643 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p368083843 : Nat.Prime 368083843 :=
  certify 368083843 2 29 [(2,1),(3,1),(7,1),(8763901,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), p8763901, trivial⟩ (by decide +kernel)

private theorem p387402221 : Nat.Prime 387402221 :=
  certify 387402221 2 29 [(2,2),(5,1),(19370111,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p19370111, trivial⟩ (by decide +kernel)

private theorem p442457549 : Nat.Prime 442457549 :=
  certify 442457549 2 29 [(2,2),(13,2),(67,1),(9769,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 9769 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p456048709 : Nat.Prime 456048709 :=
  certify 456048709 2 29 [(2,2),(3,1),(47,1),(808597,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 47 (by decide +kernel), p808597, trivial⟩ (by decide +kernel)

private theorem p506440901 : Nat.Prime 506440901 :=
  certify 506440901 2 29 [(2,2),(5,2),(7,1),(383,1),(1889,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 383 (by decide +kernel), small_prime 1889 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p574275883 : Nat.Prime 574275883 :=
  certify 574275883 5 30 [(2,1),(3,1),(53,1),(89,1),(103,1),(197,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 89 (by decide +kernel), small_prime 103 (by decide +kernel), small_prime 197 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p627236287 : Nat.Prime 627236287 :=
  certify 627236287 5 30 [(2,1),(3,1),(41,1),(463,1),(5507,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 463 (by decide +kernel), small_prime 5507 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p635008261 : Nat.Prime 635008261 :=
  certify 635008261 2 30 [(2,2),(3,1),(5,1),(2999,1),(3529,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 2999 (by decide +kernel), small_prime 3529 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p638013107 : Nat.Prime 638013107 :=
  certify 638013107 2 30 [(2,1),(103,1),(3097151,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 103 (by decide +kernel), p3097151, trivial⟩ (by decide +kernel)

private theorem p675691721 : Nat.Prime 675691721 :=
  certify 675691721 3 30 [(2,3),(5,1),(11,1),(1535663,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), p1535663, trivial⟩ (by decide +kernel)

private theorem p741245359 : Nat.Prime 741245359 :=
  certify 741245359 3 30 [(2,1),(3,1),(7,1),(73,1),(419,1),(577,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 419 (by decide +kernel), small_prime 577 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p804483223 : Nat.Prime 804483223 :=
  certify 804483223 5 30 [(2,1),(3,1),(41,1),(3270257,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), p3270257, trivial⟩ (by decide +kernel)

private theorem p810701377 : Nat.Prime 810701377 :=
  certify 810701377 7 30 [(2,6),(3,1),(37,1),(139,1),(821,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 139 (by decide +kernel), small_prime 821 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p878473571 : Nat.Prime 878473571 :=
  certify 878473571 2 30 [(2,1),(5,1),(13,1),(317,1),(21317,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 317 (by decide +kernel), small_prime 21317 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p890743523 : Nat.Prime 890743523 :=
  certify 890743523 2 30 [(2,1),(19,1),(31,1),(756149,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 31 (by decide +kernel), p756149, trivial⟩ (by decide +kernel)

private theorem p968279467 : Nat.Prime 968279467 :=
  certify 968279467 3 30 [(2,1),(3,1),(7,1),(11,1),(191,1),(10973,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 191 (by decide +kernel), small_prime 10973 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1079671841 : Nat.Prime 1079671841 :=
  certify 1079671841 3 31 [(2,5),(5,1),(13,1),(37,1),(14029,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 14029 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1148202427 : Nat.Prime 1148202427 :=
  certify 1148202427 2 31 [(2,1),(3,1),(7,1),(37,1),(43,1),(17183,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 17183 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1177276909 : Nat.Prime 1177276909 :=
  certify 1177276909 2 31 [(2,2),(3,1),(257,1),(381737,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 257 (by decide +kernel), p381737, trivial⟩ (by decide +kernel)

private theorem p1208490779 : Nat.Prime 1208490779 :=
  certify 1208490779 2 31 [(2,1),(11,1),(54931399,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), p54931399, trivial⟩ (by decide +kernel)

private theorem p1230006737 : Nat.Prime 1230006737 :=
  certify 1230006737 6 31 [(2,4),(7,1),(347,1),(31649,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 347 (by decide +kernel), small_prime 31649 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1289733131 : Nat.Prime 1289733131 :=
  certify 1289733131 11 31 [(2,1),(5,1),(7,1),(2687,1),(6857,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 2687 (by decide +kernel), small_prime 6857 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1295830409 : Nat.Prime 1295830409 :=
  certify 1295830409 3 31 [(2,3),(227,1),(713563,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 227 (by decide +kernel), p713563, trivial⟩ (by decide +kernel)

private theorem p1351383443 : Nat.Prime 1351383443 :=
  certify 1351383443 2 31 [(2,1),(675691721,1)]
    ⟨small_prime 2 (by decide +kernel), p675691721, trivial⟩ (by decide +kernel)

private theorem p1472335373 : Nat.Prime 1472335373 :=
  certify 1472335373 2 31 [(2,2),(368083843,1)]
    ⟨small_prime 2 (by decide +kernel), p368083843, trivial⟩ (by decide +kernel)

private theorem p1490194169 : Nat.Prime 1490194169 :=
  certify 1490194169 3 31 [(2,3),(19,1),(67,1),(131,1),(1117,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 131 (by decide +kernel), small_prime 1117 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1614423467 : Nat.Prime 1614423467 :=
  certify 1614423467 2 31 [(2,1),(251,1),(3215983,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 251 (by decide +kernel), p3215983, trivial⟩ (by decide +kernel)

private theorem p1724137931 : Nat.Prime 1724137931 :=
  certify 1724137931 2 31 [(2,1),(5,1),(139,1),(1240387,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 139 (by decide +kernel), p1240387, trivial⟩ (by decide +kernel)

private theorem p1741775149 : Nat.Prime 1741775149 :=
  certify 1741775149 2 31 [(2,2),(3,2),(29,1),(37,1),(67,1),(673,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 673 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1768162703 : Nat.Prime 1768162703 :=
  certify 1768162703 5 31 [(2,1),(503,1),(1757617,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 503 (by decide +kernel), p1757617, trivial⟩ (by decide +kernel)

private theorem p1796995531 : Nat.Prime 1796995531 :=
  certify 1796995531 2 31 [(2,1),(3,4),(5,1),(11,1),(201683,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), p201683, trivial⟩ (by decide +kernel)

private theorem p1827195973 : Nat.Prime 1827195973 :=
  certify 1827195973 2 31 [(2,2),(3,1),(7,1),(17,1),(1279549,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 17 (by decide +kernel), p1279549, trivial⟩ (by decide +kernel)

private theorem p2090357887 : Nat.Prime 2090357887 :=
  certify 2090357887 3 31 [(2,1),(3,1),(348392981,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p348392981, trivial⟩ (by decide +kernel)

private theorem p2201039051 : Nat.Prime 2201039051 :=
  certify 2201039051 6 32 [(2,1),(5,2),(7,1),(23,1),(71,1),(3851,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 71 (by decide +kernel), small_prime 3851 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2300053537 : Nat.Prime 2300053537 :=
  certify 2300053537 10 32 [(2,5),(3,3),(11,1),(242009,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), p242009, trivial⟩ (by decide +kernel)

private theorem p2344066973 : Nat.Prime 2344066973 :=
  certify 2344066973 2 32 [(2,2),(13,1),(479,1),(94109,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 479 (by decide +kernel), p94109, trivial⟩ (by decide +kernel)

private theorem p2427076481 : Nat.Prime 2427076481 :=
  certify 2427076481 3 32 [(2,7),(5,1),(3792307,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p3792307, trivial⟩ (by decide +kernel)

private theorem p2634673903 : Nat.Prime 2634673903 :=
  certify 2634673903 10 32 [(2,1),(3,1),(7,1),(62730331,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), p62730331, trivial⟩ (by decide +kernel)

private theorem p2724446029 : Nat.Prime 2724446029 :=
  certify 2724446029 6 32 [(2,2),(3,1),(181,1),(757,1),(1657,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 181 (by decide +kernel), small_prime 757 (by decide +kernel), small_prime 1657 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2801826701 : Nat.Prime 2801826701 :=
  certify 2801826701 10 32 [(2,2),(5,2),(821,1),(34127,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 821 (by decide +kernel), small_prime 34127 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2822633839 : Nat.Prime 2822633839 :=
  certify 2822633839 3 32 [(2,1),(3,3),(52270997,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p52270997, trivial⟩ (by decide +kernel)

private theorem p3850420669 : Nat.Prime 3850420669 :=
  certify 3850420669 2 32 [(2,2),(3,1),(47,1),(1609,1),(4243,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 1609 (by decide +kernel), small_prime 4243 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3961230167 : Nat.Prime 3961230167 :=
  certify 3961230167 5 32 [(2,1),(79,1),(2213,1),(11329,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 79 (by decide +kernel), small_prime 2213 (by decide +kernel), small_prime 11329 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p4099202269 : Nat.Prime 4099202269 :=
  certify 4099202269 2 32 [(2,2),(3,1),(7,1),(48800027,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), p48800027, trivial⟩ (by decide +kernel)

private theorem p4402078103 : Nat.Prime 4402078103 :=
  certify 4402078103 5 33 [(2,1),(2201039051,1)]
    ⟨small_prime 2 (by decide +kernel), p2201039051, trivial⟩ (by decide +kernel)

private theorem p5525555551 : Nat.Prime 5525555551 :=
  certify 5525555551 12 33 [(2,1),(3,1),(5,2),(2207,1),(16691,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 2207 (by decide +kernel), small_prime 16691 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p5626882297 : Nat.Prime 5626882297 :=
  certify 5626882297 5 33 [(2,3),(3,3),(7,1),(29,1),(128327,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 29 (by decide +kernel), p128327, trivial⟩ (by decide +kernel)

private theorem p5655256799 : Nat.Prime 5655256799 :=
  certify 5655256799 11 33 [(2,1),(2237,1),(1264027,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 2237 (by decide +kernel), p1264027, trivial⟩ (by decide +kernel)

private theorem p5770946359 : Nat.Prime 5770946359 :=
  certify 5770946359 3 33 [(2,1),(3,3),(61,1),(109,1),(16073,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 16073 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p5914802783 : Nat.Prime 5914802783 :=
  certify 5914802783 5 33 [(2,1),(7,1),(139,1),(3039467,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 139 (by decide +kernel), p3039467, trivial⟩ (by decide +kernel)

private theorem p5925645689 : Nat.Prime 5925645689 :=
  certify 5925645689 3 33 [(2,3),(607,1),(977,1),(1249,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 607 (by decide +kernel), small_prime 977 (by decide +kernel), small_prime 1249 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p6025588067 : Nat.Prime 6025588067 :=
  certify 6025588067 2 33 [(2,1),(19,1),(158568107,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), p158568107, trivial⟩ (by decide +kernel)

private theorem p6556024477 : Nat.Prime 6556024477 :=
  certify 6556024477 5 33 [(2,2),(3,2),(41,1),(4441751,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), p4441751, trivial⟩ (by decide +kernel)

private theorem p6996594349 : Nat.Prime 6996594349 :=
  certify 6996594349 2 33 [(2,2),(3,4),(61,1),(354007,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 61 (by decide +kernel), p354007, trivial⟩ (by decide +kernel)

private theorem p7264686139 : Nat.Prime 7264686139 :=
  certify 7264686139 2 33 [(2,1),(3,1),(19,1),(63725317,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), p63725317, trivial⟩ (by decide +kernel)

private theorem p8017032739 : Nat.Prime 8017032739 :=
  certify 8017032739 2 33 [(2,1),(3,1),(11,1),(13,1),(1627,1),(5743,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 1627 (by decide +kernel), small_prime 5743 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p9066904919 : Nat.Prime 9066904919 :=
  certify 9066904919 7 34 [(2,1),(19,1),(238602761,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), p238602761, trivial⟩ (by decide +kernel)

private theorem p9399358277 : Nat.Prime 9399358277 :=
  certify 9399358277 2 34 [(2,2),(7,1),(11,1),(17,1),(1795141,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), p1795141, trivial⟩ (by decide +kernel)

private theorem p10433342929 : Nat.Prime 10433342929 :=
  certify 10433342929 17 34 [(2,4),(3,1),(19,1),(79,1),(179,1),(809,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 79 (by decide +kernel), small_prime 179 (by decide +kernel), small_prime 809 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p11772769091 : Nat.Prime 11772769091 :=
  certify 11772769091 2 34 [(2,1),(5,1),(1177276909,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p1177276909, trivial⟩ (by decide +kernel)

private theorem p11957897923 : Nat.Prime 11957897923 :=
  certify 11957897923 3 34 [(2,1),(3,1),(211,1),(587,1),(16091,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 211 (by decide +kernel), small_prime 587 (by decide +kernel), small_prime 16091 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p12317694533 : Nat.Prime 12317694533 :=
  certify 12317694533 3 34 [(2,2),(11,1),(13,1),(601,1),(35831,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 601 (by decide +kernel), small_prime 35831 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p12319998289 : Nat.Prime 12319998289 :=
  certify 12319998289 17 34 [(2,4),(3,1),(13,1),(19743587,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), p19743587, trivial⟩ (by decide +kernel)

private theorem p12344501173 : Nat.Prime 12344501173 :=
  certify 12344501173 2 34 [(2,2),(3,1),(19,1),(157,1),(344857,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 157 (by decide +kernel), p344857, trivial⟩ (by decide +kernel)

private theorem p13371150833 : Nat.Prime 13371150833 :=
  certify 13371150833 3 34 [(2,4),(13,1),(23,1),(101,1),(27673,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 101 (by decide +kernel), small_prime 27673 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p14232417197 : Nat.Prime 14232417197 :=
  certify 14232417197 2 34 [(2,2),(33359,1),(106661,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 33359 (by decide +kernel), p106661, trivial⟩ (by decide +kernel)

private theorem p14549939557 : Nat.Prime 14549939557 :=
  certify 14549939557 5 34 [(2,2),(3,1),(109,1),(1663,1),(6689,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 1663 (by decide +kernel), small_prime 6689 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p15247274591 : Nat.Prime 15247274591 :=
  certify 15247274591 19 34 [(2,1),(5,1),(6043,1),(252313,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 6043 (by decide +kernel), p252313, trivial⟩ (by decide +kernel)

private theorem p16057887737 : Nat.Prime 16057887737 :=
  certify 16057887737 3 34 [(2,3),(11,2),(23,1),(331,1),(2179,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 331 (by decide +kernel), small_prime 2179 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p16100804143 : Nat.Prime 16100804143 :=
  certify 16100804143 3 34 [(2,1),(3,2),(17,1),(151,1),(348457,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 151 (by decide +kernel), p348457, trivial⟩ (by decide +kernel)

private theorem p16612607107 : Nat.Prime 16612607107 :=
  certify 16612607107 2 34 [(2,1),(3,2),(2203,1),(418939,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2203 (by decide +kernel), p418939, trivial⟩ (by decide +kernel)

private theorem p16984509631 : Nat.Prime 16984509631 :=
  certify 16984509631 3 34 [(2,1),(3,1),(5,1),(11,1),(157,1),(327823,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 157 (by decide +kernel), p327823, trivial⟩ (by decide +kernel)

private theorem p17780231309 : Nat.Prime 17780231309 :=
  certify 17780231309 2 35 [(2,2),(7,1),(635008261,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p635008261, trivial⟩ (by decide +kernel)

private theorem p21081418817 : Nat.Prime 21081418817 :=
  certify 21081418817 3 35 [(2,6),(329397169,1)]
    ⟨small_prime 2 (by decide +kernel), p329397169, trivial⟩ (by decide +kernel)

private theorem p24304600813 : Nat.Prime 24304600813 :=
  certify 24304600813 2 35 [(2,2),(3,1),(67,1),(101,1),(229,1),(1307,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 101 (by decide +kernel), small_prime 229 (by decide +kernel), small_prime 1307 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p26279917471 : Nat.Prime 26279917471 :=
  certify 26279917471 3 35 [(2,1),(3,2),(5,1),(59,1),(2063,1),(2399,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 2063 (by decide +kernel), small_prime 2399 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p26502224057 : Nat.Prime 26502224057 :=
  certify 26502224057 3 35 [(2,3),(7,1),(11,1),(43,1),(1000537,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 43 (by decide +kernel), p1000537, trivial⟩ (by decide +kernel)

private theorem p35006296267 : Nat.Prime 35006296267 :=
  certify 35006296267 2 36 [(2,1),(3,2),(17,1),(114399661,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), p114399661, trivial⟩ (by decide +kernel)

private theorem p41376501317 : Nat.Prime 41376501317 :=
  certify 41376501317 2 36 [(2,2),(10889,1),(949961,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 10889 (by decide +kernel), p949961, trivial⟩ (by decide +kernel)

private theorem p44351563441 : Nat.Prime 44351563441 :=
  certify 44351563441 7 36 [(2,4),(3,1),(5,1),(184798181,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p184798181, trivial⟩ (by decide +kernel)

private theorem p46247899897 : Nat.Prime 46247899897 :=
  certify 46247899897 7 36 [(2,3),(3,2),(11,1),(761,1),(76733,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 761 (by decide +kernel), p76733, trivial⟩ (by decide +kernel)

private theorem p46864749947 : Nat.Prime 46864749947 :=
  certify 46864749947 2 36 [(2,1),(7,1),(883,1),(3791033,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 883 (by decide +kernel), p3791033, trivial⟩ (by decide +kernel)

private theorem p46917047027 : Nat.Prime 46917047027 :=
  certify 46917047027 2 36 [(2,1),(37,1),(1847,1),(343267,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 1847 (by decide +kernel), p343267, trivial⟩ (by decide +kernel)

private theorem p49729842131 : Nat.Prime 49729842131 :=
  certify 49729842131 6 36 [(2,1),(5,1),(10781,1),(461273,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 10781 (by decide +kernel), p461273, trivial⟩ (by decide +kernel)

private theorem p51988157993 : Nat.Prime 51988157993 :=
  certify 51988157993 3 36 [(2,3),(2963,1),(2193223,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 2963 (by decide +kernel), p2193223, trivial⟩ (by decide +kernel)

private theorem p55555555157 : Nat.Prime 55555555157 :=
  certify 55555555157 2 36 [(2,2),(199,1),(5477,1),(12743,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 199 (by decide +kernel), small_prime 5477 (by decide +kernel), small_prime 12743 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p65467450663 : Nat.Prime 65467450663 :=
  certify 65467450663 3 36 [(2,1),(3,1),(19,1),(574275883,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), p574275883, trivial⟩ (by decide +kernel)

private theorem p72271033979 : Nat.Prime 72271033979 :=
  certify 72271033979 2 37 [(2,1),(11,1),(13,1),(47,1),(263,1),(20443,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 263 (by decide +kernel), small_prime 20443 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p79286943961 : Nat.Prime 79286943961 :=
  certify 79286943961 43 37 [(2,3),(3,6),(5,1),(7,1),(17,1),(73,1),(313,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 313 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p79341627731 : Nat.Prime 79341627731 :=
  certify 79341627731 6 37 [(2,1),(5,1),(82657,1),(95989,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p82657, p95989, trivial⟩ (by decide +kernel)

private theorem p79700883961 : Nat.Prime 79700883961 :=
  certify 79700883961 14 37 [(2,3),(3,1),(5,1),(59,1),(739,1),(15233,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 739 (by decide +kernel), small_prime 15233 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p106923012997 : Nat.Prime 106923012997 :=
  certify 106923012997 2 37 [(2,2),(3,1),(23,1),(387402221,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), p387402221, trivial⟩ (by decide +kernel)

private theorem p112427237291 : Nat.Prime 112427237291 :=
  certify 112427237291 2 37 [(2,1),(5,1),(4703,1),(2390543,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 4703 (by decide +kernel), p2390543, trivial⟩ (by decide +kernel)

private theorem p112941289459 : Nat.Prime 112941289459 :=
  certify 112941289459 2 37 [(2,1),(3,2),(23,2),(11861089,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), p11861089, trivial⟩ (by decide +kernel)

private theorem p122976068071 : Nat.Prime 122976068071 :=
  certify 122976068071 3 37 [(2,1),(3,1),(5,1),(4099202269,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p4099202269, trivial⟩ (by decide +kernel)

private theorem p129061394017 : Nat.Prime 129061394017 :=
  certify 129061394017 5 37 [(2,5),(3,1),(601,1),(2236921,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 601 (by decide +kernel), p2236921, trivial⟩ (by decide +kernel)

private theorem p129974239651 : Nat.Prime 129974239651 :=
  certify 129974239651 2 37 [(2,1),(3,1),(5,2),(1667,1),(519793,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1667 (by decide +kernel), p519793, trivial⟩ (by decide +kernel)

private theorem p158683255463 : Nat.Prime 158683255463 :=
  certify 158683255463 5 38 [(2,1),(79341627731,1)]
    ⟨small_prime 2 (by decide +kernel), p79341627731, trivial⟩ (by decide +kernel)

private theorem p183715380169 : Nat.Prime 183715380169 :=
  certify 183715380169 11 38 [(2,3),(3,1),(397,1),(19281631,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 397 (by decide +kernel), p19281631, trivial⟩ (by decide +kernel)

private theorem p192965857181 : Nat.Prime 192965857181 :=
  certify 192965857181 2 38 [(2,2),(5,1),(1031,1),(9358189,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1031 (by decide +kernel), p9358189, trivial⟩ (by decide +kernel)

private theorem p221571371891 : Nat.Prime 221571371891 :=
  certify 221571371891 2 38 [(2,1),(5,1),(11,1),(79,1),(25497281,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 79 (by decide +kernel), p25497281, trivial⟩ (by decide +kernel)

private theorem p226651372483 : Nat.Prime 226651372483 :=
  certify 226651372483 3 38 [(2,1),(3,1),(107,1),(353039521,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 107 (by decide +kernel), p353039521, trivial⟩ (by decide +kernel)

private theorem p259593411887 : Nat.Prime 259593411887 :=
  certify 259593411887 5 38 [(2,1),(23,1),(1051,1),(5369491,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 1051 (by decide +kernel), p5369491, trivial⟩ (by decide +kernel)

private theorem p261869802653 : Nat.Prime 261869802653 :=
  certify 261869802653 2 38 [(2,2),(65467450663,1)]
    ⟨small_prime 2 (by decide +kernel), p65467450663, trivial⟩ (by decide +kernel)

private theorem p272283594313 : Nat.Prime 272283594313 :=
  certify 272283594313 5 38 [(2,3),(3,1),(23,1),(31,1),(683,1),(23297,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 683 (by decide +kernel), small_prime 23297 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p275472746917 : Nat.Prime 275472746917 :=
  certify 275472746917 2 39 [(2,2),(3,1),(601,1),(1097,1),(34819,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 601 (by decide +kernel), small_prime 1097 (by decide +kernel), small_prime 34819 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p281896600327 : Nat.Prime 281896600327 :=
  certify 281896600327 3 39 [(2,1),(3,1),(11,1),(739,1),(5779649,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 739 (by decide +kernel), p5779649, trivial⟩ (by decide +kernel)

private theorem p312860993329 : Nat.Prime 312860993329 :=
  certify 312860993329 7 39 [(2,4),(3,2),(13,1),(3343,1),(49993,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 3343 (by decide +kernel), p49993, trivial⟩ (by decide +kernel)

private theorem p321157754741 : Nat.Prime 321157754741 :=
  certify 321157754741 3 39 [(2,2),(5,1),(16057887737,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p16057887737, trivial⟩ (by decide +kernel)

private theorem p344979957851 : Nat.Prime 344979957851 :=
  certify 344979957851 2 39 [(2,1),(5,2),(11,1),(627236287,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), p627236287, trivial⟩ (by decide +kernel)

private theorem p350678678041 : Nat.Prime 350678678041 :=
  certify 350678678041 7 39 [(2,3),(3,2),(5,1),(67,1),(179,1),(81223,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 179 (by decide +kernel), p81223, trivial⟩ (by decide +kernel)

private theorem p360303331099 : Nat.Prime 360303331099 :=
  certify 360303331099 3 39 [(2,1),(3,1),(17,1),(17401,1),(202999,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 17401 (by decide +kernel), p202999, trivial⟩ (by decide +kernel)

private theorem p458925906253 : Nat.Prime 458925906253 :=
  certify 458925906253 2 39 [(2,2),(3,1),(11,1),(31,1),(112151981,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 31 (by decide +kernel), p112151981, trivial⟩ (by decide +kernel)

private theorem p523739605307 : Nat.Prime 523739605307 :=
  certify 523739605307 2 39 [(2,1),(261869802653,1)]
    ⟨small_prime 2 (by decide +kernel), p261869802653, trivial⟩ (by decide +kernel)

private theorem p555555505553 : Nat.Prime 555555505553 :=
  certify 555555505553 3 40 [(2,4),(1279,1),(4799,1),(5657,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 1279 (by decide +kernel), small_prime 4799 (by decide +kernel), small_prime 5657 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1438169101679 : Nat.Prime 1438169101679 :=
  certify 1438169101679 7 41 [(2,1),(109,1),(149,1),(3299,1),(13421,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 149 (by decide +kernel), small_prime 3299 (by decide +kernel), small_prime 13421 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p1465468344751 : Nat.Prime 1465468344751 :=
  certify 1465468344751 3 41 [(2,1),(3,1),(5,3),(1483,1),(1317571,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1483 (by decide +kernel), p1317571, trivial⟩ (by decide +kernel)

private theorem p1467769596281 : Nat.Prime 1467769596281 :=
  certify 1467769596281 3 41 [(2,3),(5,1),(13,1),(2822633839,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), p2822633839, trivial⟩ (by decide +kernel)

private theorem p1964341709843 : Nat.Prime 1964341709843 :=
  certify 1964341709843 2 41 [(2,1),(163,1),(6025588067,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 163 (by decide +kernel), p6025588067, trivial⟩ (by decide +kernel)

private theorem p2305214126767 : Nat.Prime 2305214126767 :=
  certify 2305214126767 3 42 [(2,1),(3,2),(4349,1),(29447563,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 4349 (by decide +kernel), p29447563, trivial⟩ (by decide +kernel)

private theorem p2337469381033 : Nat.Prime 2337469381033 :=
  certify 2337469381033 10 42 [(2,3),(3,1),(37,2),(1117,1),(63691,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 1117 (by decide +kernel), p63691, trivial⟩ (by decide +kernel)

private theorem p2428003161187 : Nat.Prime 2428003161187 :=
  certify 2428003161187 2 42 [(2,1),(3,1),(181,1),(4111,1),(543841,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 181 (by decide +kernel), small_prime 4111 (by decide +kernel), p543841, trivial⟩ (by decide +kernel)

private theorem p2451665920597 : Nat.Prime 2451665920597 :=
  certify 2451665920597 2 42 [(2,2),(3,1),(17,1),(14449,1),(831751,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 14449 (by decide +kernel), p831751, trivial⟩ (by decide +kernel)

private theorem p3555555555557 : Nat.Prime 3555555555557 :=
  certify 3555555555557 2 42 [(2,2),(19,1),(59,1),(113,1),(937,1),(7489,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 113 (by decide +kernel), small_prime 937 (by decide +kernel), small_prime 7489 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p3692189551301 : Nat.Prime 3692189551301 :=
  certify 3692189551301 2 42 [(2,2),(5,2),(157,1),(181,1),(1299289,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 157 (by decide +kernel), small_prime 181 (by decide +kernel), p1299289, trivial⟩ (by decide +kernel)

private theorem p3807934667909 : Nat.Prime 3807934667909 :=
  certify 3807934667909 2 42 [(2,2),(7,1),(241,1),(5849,1),(96479,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 241 (by decide +kernel), small_prime 5849 (by decide +kernel), p96479, trivial⟩ (by decide +kernel)

private theorem p5063707668937 : Nat.Prime 5063707668937 :=
  certify 5063707668937 5 43 [(2,3),(3,1),(7,1),(19,1),(41,1),(167,1),(443,1),(523,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 167 (by decide +kernel), small_prime 443 (by decide +kernel), small_prime 523 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p5282658458789 : Nat.Prime 5282658458789 :=
  certify 5282658458789 2 43 [(2,2),(23,1),(3739,1),(15357101,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 3739 (by decide +kernel), p15357101, trivial⟩ (by decide +kernel)

private theorem p5555555555551 : Nat.Prime 5555555555551 :=
  certify 5555555555551 11 43 [(2,1),(3,1),(5,2),(7,1),(11,1),(13,1),(37,1),(101,1),(9901,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 101 (by decide +kernel), small_prime 9901 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p5986998912359 : Nat.Prime 5986998912359 :=
  certify 5986998912359 11 43 [(2,1),(1693,1),(1768162703,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 1693 (by decide +kernel), p1768162703, trivial⟩ (by decide +kernel)

private theorem p7336948360409 : Nat.Prime 7336948360409 :=
  certify 7336948360409 3 43 [(2,3),(43,1),(47,1),(787,1),(576613,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 787 (by decide +kernel), p576613, trivial⟩ (by decide +kernel)

private theorem p9737506635239 : Nat.Prime 9737506635239 :=
  certify 9737506635239 11 44 [(2,1),(23,1),(71,1),(1667,1),(1788529,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 71 (by decide +kernel), small_prime 1667 (by decide +kernel), p1788529, trivial⟩ (by decide +kernel)

private theorem p10305449869301 : Nat.Prime 10305449869301 :=
  certify 10305449869301 2 44 [(2,2),(5,2),(229841,1),(448373,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p229841, p448373, trivial⟩ (by decide +kernel)

private theorem p11750347725139 : Nat.Prime 11750347725139 :=
  certify 11750347725139 3 44 [(2,1),(3,4),(11,2),(1409,1),(425441,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 1409 (by decide +kernel), p425441, trivial⟩ (by decide +kernel)

private theorem p11812035995119 : Nat.Prime 11812035995119 :=
  certify 11812035995119 3 44 [(2,1),(3,5),(24304600813,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p24304600813, trivial⟩ (by decide +kernel)

private theorem p14568018967123 : Nat.Prime 14568018967123 :=
  certify 14568018967123 2 44 [(2,1),(3,1),(2428003161187,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p2428003161187, trivial⟩ (by decide +kernel)

private theorem p14862954558919 : Nat.Prime 14862954558919 :=
  certify 14862954558919 6 44 [(2,1),(3,1),(32573,1),(76049461,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 32573 (by decide +kernel), p76049461, trivial⟩ (by decide +kernel)

private theorem p15492964123757 : Nat.Prime 15492964123757 :=
  certify 15492964123757 2 44 [(2,2),(7,1),(47,1),(11772769091,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 47 (by decide +kernel), p11772769091, trivial⟩ (by decide +kernel)

private theorem p15733375402781 : Nat.Prime 15733375402781 :=
  certify 15733375402781 2 44 [(2,2),(5,1),(7,1),(19,1),(5914802783,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), p5914802783, trivial⟩ (by decide +kernel)

private theorem p15809769912907 : Nat.Prime 15809769912907 :=
  certify 15809769912907 2 44 [(2,1),(3,2),(43,1),(67,1),(331,1),(431,1),(2137,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 331 (by decide +kernel), small_prime 431 (by decide +kernel), small_prime 2137 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p16880140748161 : Nat.Prime 16880140748161 :=
  certify 16880140748161 7 44 [(2,7),(3,4),(5,1),(127,1),(2563937,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 127 (by decide +kernel), p2563937, trivial⟩ (by decide +kernel)

private theorem p17048136427811 : Nat.Prime 17048136427811 :=
  certify 17048136427811 2 44 [(2,1),(5,1),(67,1),(83,1),(107,1),(739,1),(3877,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 107 (by decide +kernel), small_prime 739 (by decide +kernel), small_prime 3877 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p18374808395863 : Nat.Prime 18374808395863 :=
  certify 18374808395863 6 45 [(2,1),(3,3),(173,1),(461,1),(4266601,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 173 (by decide +kernel), small_prime 461 (by decide +kernel), p4266601, trivial⟩ (by decide +kernel)

private theorem p20254830675749 : Nat.Prime 20254830675749 :=
  certify 20254830675749 2 45 [(2,2),(5063707668937,1)]
    ⟨small_prime 2 (by decide +kernel), p5063707668937, trivial⟩ (by decide +kernel)

private theorem p23669629612399 : Nat.Prime 23669629612399 :=
  certify 23669629612399 7 45 [(2,1),(3,2),(7,1),(11,1),(37,2),(59,1),(211433,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 59 (by decide +kernel), p211433, trivial⟩ (by decide +kernel)

private theorem p27557307025351 : Nat.Prime 27557307025351 :=
  certify 27557307025351 3 45 [(2,1),(3,1),(5,2),(183715380169,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p183715380169, trivial⟩ (by decide +kernel)

private theorem p29046509302093 : Nat.Prime 29046509302093 :=
  certify 29046509302093 2 45 [(2,2),(3,1),(401,1),(1291,1),(1949,1),(2399,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 401 (by decide +kernel), small_prime 1291 (by decide +kernel), small_prime 1949 (by decide +kernel), small_prime 2399 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p29550859932301 : Nat.Prime 29550859932301 :=
  certify 29550859932301 2 45 [(2,2),(3,1),(5,2),(7,1),(19801,1),(710663,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19801 (by decide +kernel), p710663, trivial⟩ (by decide +kernel)

private theorem p32240303584523 : Nat.Prime 32240303584523 :=
  certify 32240303584523 2 45 [(2,1),(11,1),(1465468344751,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), p1465468344751, trivial⟩ (by decide +kernel)

private theorem p40416898912867 : Nat.Prime 40416898912867 :=
  certify 40416898912867 3 46 [(2,1),(3,3),(7,1),(106923012997,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), p106923012997, trivial⟩ (by decide +kernel)

private theorem p43518408134027 : Nat.Prime 43518408134027 :=
  certify 43518408134027 2 46 [(2,1),(7,1),(40483,1),(76784273,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p40483, p76784273, trivial⟩ (by decide +kernel)

private theorem p44306274615613 : Nat.Prime 44306274615613 :=
  certify 44306274615613 7 46 [(2,2),(3,1),(3692189551301,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p3692189551301, trivial⟩ (by decide +kernel)

private theorem p49180546373467 : Nat.Prime 49180546373467 :=
  certify 49180546373467 2 46 [(2,1),(3,1),(41603,1),(197023237,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p41603, p197023237, trivial⟩ (by decide +kernel)

private theorem p53311085350727 : Nat.Prime 53311085350727 :=
  certify 53311085350727 5 46 [(2,1),(7,1),(3807934667909,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p3807934667909, trivial⟩ (by decide +kernel)

private theorem p54541577109307 : Nat.Prime 54541577109307 :=
  certify 54541577109307 2 46 [(2,1),(3,1),(7,3),(26502224057,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), p26502224057, trivial⟩ (by decide +kernel)

private theorem p56120756992969 : Nat.Prime 56120756992969 :=
  certify 56120756992969 13 46 [(2,3),(3,1),(41,1),(599,1),(1151,1),(82723,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 599 (by decide +kernel), small_prime 1151 (by decide +kernel), p82723, trivial⟩ (by decide +kernel)

private theorem p61833948863993 : Nat.Prime 61833948863993 :=
  certify 61833948863993 3 46 [(2,3),(23,1),(3067,1),(109570939,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 3067 (by decide +kernel), p109570939, trivial⟩ (by decide +kernel)

private theorem p65205394185977 : Nat.Prime 65205394185977 :=
  certify 65205394185977 3 46 [(2,3),(11,2),(487,1),(691,1),(200171,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 487 (by decide +kernel), small_prime 691 (by decide +kernel), p200171, trivial⟩ (by decide +kernel)

private theorem p68272650382691 : Nat.Prime 68272650382691 :=
  certify 68272650382691 2 46 [(2,1),(5,1),(13,1),(31817,1),(16506089,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 31817 (by decide +kernel), p16506089, trivial⟩ (by decide +kernel)

private theorem p69684108245239 : Nat.Prime 69684108245239 :=
  certify 69684108245239 3 46 [(2,1),(3,1),(43,1),(523,1),(1399,1),(369143,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 523 (by decide +kernel), small_prime 1399 (by decide +kernel), p369143, trivial⟩ (by decide +kernel)

private theorem p90761795148191 : Nat.Prime 90761795148191 :=
  certify 90761795148191 17 47 [(2,1),(5,1),(31,1),(163,1),(2203,1),(815341,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 163 (by decide +kernel), small_prime 2203 (by decide +kernel), p815341, trivial⟩ (by decide +kernel)

private theorem p91616469645193 : Nat.Prime 91616469645193 :=
  certify 91616469645193 5 47 [(2,3),(3,1),(17,1),(43,1),(229,1),(22803917,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 229 (by decide +kernel), p22803917, trivial⟩ (by decide +kernel)

private theorem p94678518449597 : Nat.Prime 94678518449597 :=
  certify 94678518449597 2 47 [(2,2),(23669629612399,1)]
    ⟨small_prime 2 (by decide +kernel), p23669629612399, trivial⟩ (by decide +kernel)

private theorem p113292017930629 : Nat.Prime 113292017930629 :=
  certify 113292017930629 6 47 [(2,2),(3,2),(101,1),(241,1),(8839,1),(14627,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 101 (by decide +kernel), small_prime 241 (by decide +kernel), small_prime 8839 (by decide +kernel), small_prime 14627 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p124018886715041 : Nat.Prime 124018886715041 :=
  certify 124018886715041 3 47 [(2,5),(5,1),(337,1),(2300053537,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 337 (by decide +kernel), p2300053537, trivial⟩ (by decide +kernel)

private theorem p146659907422387 : Nat.Prime 146659907422387 :=
  certify 146659907422387 2 48 [(2,1),(3,2),(79,1),(7853,1),(13133371,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 79 (by decide +kernel), small_prime 7853 (by decide +kernel), p13133371, trivial⟩ (by decide +kernel)

private theorem p149340113779739 : Nat.Prime 149340113779739 :=
  certify 149340113779739 2 48 [(2,1),(7,1),(23,1),(173,1),(1237,1),(1423,1),(1523,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 173 (by decide +kernel), small_prime 1237 (by decide +kernel), small_prime 1423 (by decide +kernel), small_prime 1523 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p218166308437229 : Nat.Prime 218166308437229 :=
  certify 218166308437229 2 48 [(2,2),(54541577109307,1)]
    ⟨small_prime 2 (by decide +kernel), p54541577109307, trivial⟩ (by decide +kernel)

private theorem p448074019956181 : Nat.Prime 448074019956181 :=
  certify 448074019956181 2 49 [(2,2),(3,1),(5,1),(17,1),(79,1),(4337,1),(1282133,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 79 (by decide +kernel), small_prime 4337 (by decide +kernel), p1282133, trivial⟩ (by decide +kernel)

private theorem p488608773266687 : Nat.Prime 488608773266687 :=
  certify 488608773266687 5 49 [(2,1),(41,1),(53,1),(112427237291,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 53 (by decide +kernel), p112427237291, trivial⟩ (by decide +kernel)

private theorem p525218160914621 : Nat.Prime 525218160914621 :=
  certify 525218160914621 2 49 [(2,2),(5,1),(1005101,1),(26127631,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p1005101, p26127631, trivial⟩ (by decide +kernel)

private theorem p525555555555557 : Nat.Prime 525555555555557 :=
  certify 525555555555557 2 49 [(2,2),(53,1),(4289,1),(22549,1),(25633,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 4289 (by decide +kernel), small_prime 22549 (by decide +kernel), small_prime 25633 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p529567086376807 : Nat.Prime 529567086376807 :=
  certify 529567086376807 3 49 [(2,1),(3,1),(42223,1),(2090357887,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p42223, p2090357887, trivial⟩ (by decide +kernel)

private theorem p603704556157579 : Nat.Prime 603704556157579 :=
  certify 603704556157579 2 50 [(2,1),(3,1),(8167,1),(12319998289,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 8167 (by decide +kernel), p12319998289, trivial⟩ (by decide +kernel)

private theorem p762258270064847 : Nat.Prime 762258270064847 :=
  certify 762258270064847 5 50 [(2,1),(6011,1),(23873,1),(2655941,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 6011 (by decide +kernel), small_prime 23873 (by decide +kernel), p2655941, trivial⟩ (by decide +kernel)

private theorem p1088836666581179 : Nat.Prime 1088836666581179 :=
  certify 1088836666581179 2 50 [(2,1),(1511,1),(360303331099,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 1511 (by decide +kernel), p360303331099, trivial⟩ (by decide +kernel)

private theorem p1140288858172949 : Nat.Prime 1140288858172949 :=
  certify 1140288858172949 2 51 [(2,2),(11,1),(17,1),(547,1),(22511,1),(123803,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 547 (by decide +kernel), small_prime 22511 (by decide +kernel), p123803, trivial⟩ (by decide +kernel)

private theorem p1194577555304087 : Nat.Prime 1194577555304087 :=
  certify 1194577555304087 5 51 [(2,1),(41,1),(14568018967123,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 41 (by decide +kernel), p14568018967123, trivial⟩ (by decide +kernel)

private theorem p1234656653845319 : Nat.Prime 1234656653845319 :=
  certify 1234656653845319 11 51 [(2,1),(11,1),(56120756992969,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), p56120756992969, trivial⟩ (by decide +kernel)

private theorem p1418240808379019 : Nat.Prime 1418240808379019 :=
  certify 1418240808379019 2 51 [(2,1),(13,1),(23,1),(163,1),(14549939557,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 163 (by decide +kernel), p14549939557, trivial⟩ (by decide +kernel)

private theorem p2233072501637249 : Nat.Prime 2233072501637249 :=
  certify 2233072501637249 3 51 [(2,7),(31,1),(67,1),(307,1),(1879,1),(14561,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 307 (by decide +kernel), small_prime 1879 (by decide +kernel), small_prime 14561 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p2610765975005743 : Nat.Prime 2610765975005743 :=
  certify 2610765975005743 5 52 [(2,1),(3,1),(19,1),(233,1),(302941,1),(324451,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 233 (by decide +kernel), p302941, p324451, trivial⟩ (by decide +kernel)

private theorem p2889997601445457 : Nat.Prime 2889997601445457 :=
  certify 2889997601445457 5 52 [(2,4),(3,1),(10433,1),(5770946359,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 10433 (by decide +kernel), p5770946359, trivial⟩ (by decide +kernel)

private theorem p5505555555555557 : Nat.Prime 5505555555555557 :=
  certify 5505555555555557 2 53 [(2,2),(587,1),(1559,1),(3061,1),(491353,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 587 (by decide +kernel), small_prime 1559 (by decide +kernel), small_prime 3061 (by decide +kernel), p491353, trivial⟩ (by decide +kernel)

private theorem p6929781184420301 : Nat.Prime 6929781184420301 :=
  certify 6929781184420301 3 53 [(2,2),(5,2),(151,1),(458925906253,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 151 (by decide +kernel), p458925906253, trivial⟩ (by decide +kernel)

private theorem p7173098836488671 : Nat.Prime 7173098836488671 :=
  certify 7173098836488671 7 53 [(2,1),(5,1),(19,2),(47,1),(67,1),(2819,1),(223837,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 2819 (by decide +kernel), p223837, trivial⟩ (by decide +kernel)

private theorem p7374481555738471 : Nat.Prime 7374481555738471 :=
  certify 7374481555738471 3 53 [(2,1),(3,1),(5,1),(19913,1),(12344501173,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19913 (by decide +kernel), p12344501173, trivial⟩ (by decide +kernel)

private theorem p8138911026726881 : Nat.Prime 8138911026726881 :=
  certify 8138911026726881 3 53 [(2,5),(5,1),(7759,1),(6556024477,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7759 (by decide +kernel), p6556024477, trivial⟩ (by decide +kernel)

private theorem p10432023331372063 : Nat.Prime 10432023331372063 :=
  certify 10432023331372063 3 54 [(2,1),(3,1),(7,1),(19,1),(59,1),(221571371891,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 59 (by decide +kernel), p221571371891, trivial⟩ (by decide +kernel)

private theorem p10979998566255217 : Nat.Prime 10979998566255217 :=
  certify 10979998566255217 10 54 [(2,4),(3,3),(17,1),(757,1),(13187,1),(149771,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 757 (by decide +kernel), small_prime 13187 (by decide +kernel), p149771, trivial⟩ (by decide +kernel)

private theorem p13423464705875099 : Nat.Prime 13423464705875099 :=
  certify 13423464705875099 2 54 [(2,1),(7,1),(1901,1),(65717,1),(7674971,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 1901 (by decide +kernel), p65717, p7674971, trivial⟩ (by decide +kernel)

private theorem p14723467377219817 : Nat.Prime 14723467377219817 :=
  certify 14723467377219817 5 54 [(2,3),(3,1),(17,1),(131,1),(275472746917,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 131 (by decide +kernel), p275472746917, trivial⟩ (by decide +kernel)

private theorem p16120536686769061 : Nat.Prime 16120536686769061 :=
  certify 16120536686769061 2 54 [(2,2),(3,3),(5,1),(7,2),(13,1),(46864749947,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), p46864749947, trivial⟩ (by decide +kernel)

private theorem p33539170246364407 : Nat.Prime 33539170246364407 :=
  certify 33539170246364407 3 55 [(2,1),(3,1),(13,1),(41213,1),(10433342929,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), p41213, p10433342929, trivial⟩ (by decide +kernel)

private theorem p55555545555555559 : Nat.Prime 55555545555555559 :=
  certify 55555545555555559 6 56 [(2,1),(3,1),(709,1),(937,1),(19861,1),(701761,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 709 (by decide +kernel), small_prime 937 (by decide +kernel), small_prime 19861 (by decide +kernel), p701761, trivial⟩ (by decide +kernel)

private theorem p74463402340184191 : Nat.Prime 74463402340184191 :=
  certify 74463402340184191 11 57 [(2,1),(3,1),(5,1),(167,1),(14862954558919,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 167 (by decide +kernel), p14862954558919, trivial⟩ (by decide +kernel)

private theorem p76404560792557469 : Nat.Prime 76404560792557469 :=
  certify 76404560792557469 2 57 [(2,2),(14740463,1),(1295830409,1)]
    ⟨small_prime 2 (by decide +kernel), p14740463, p1295830409, trivial⟩ (by decide +kernel)

private theorem p88493778668861653 : Nat.Prime 88493778668861653 :=
  certify 88493778668861653 2 57 [(2,2),(3,1),(7374481555738471,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p7374481555738471, trivial⟩ (by decide +kernel)

private theorem p94626316264207087 : Nat.Prime 94626316264207087 :=
  certify 94626316264207087 3 57 [(2,1),(3,6),(409,1),(158683255463,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 409 (by decide +kernel), p158683255463, trivial⟩ (by decide +kernel)

private theorem p127222203537499831 : Nat.Prime 127222203537499831 :=
  certify 127222203537499831 6 57 [(2,1),(3,1),(5,1),(47,1),(55889,1),(1614423467,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 47 (by decide +kernel), p55889, p1614423467, trivial⟩ (by decide +kernel)

private theorem p134246350140175079 : Nat.Prime 134246350140175079 :=
  certify 134246350140175079 7 57 [(2,1),(13,1),(281,1),(18374808395863,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 281 (by decide +kernel), p18374808395863, trivial⟩ (by decide +kernel)

private theorem p146764507243010651 : Nat.Prime 146764507243010651 :=
  certify 146764507243010651 2 58 [(2,1),(5,2),(7,1),(73,1),(19681,1),(291865643,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 19681 (by decide +kernel), p291865643, trivial⟩ (by decide +kernel)

private theorem p205698159663466993 : Nat.Prime 205698159663466993 :=
  certify 205698159663466993 5 58 [(2,4),(3,1),(5051,1),(654001,1),(1297279,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5051 (by decide +kernel), p654001, p1297279, trivial⟩ (by decide +kernel)

private theorem p215812769967126019 : Nat.Prime 215812769967126019 :=
  certify 215812769967126019 2 58 [(2,1),(3,2),(4583,1),(14713,1),(177808919,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 4583 (by decide +kernel), small_prime 14713 (by decide +kernel), p177808919, trivial⟩ (by decide +kernel)

private theorem p263141042007040559 : Nat.Prime 263141042007040559 :=
  certify 263141042007040559 13 58 [(2,1),(83,1),(89,1),(224359,1),(79386563,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 89 (by decide +kernel), p224359, p79386563, trivial⟩ (by decide +kernel)

private theorem p441504875808410669 : Nat.Prime 441504875808410669 :=
  certify 441504875808410669 2 59 [(2,2),(2531,1),(1012289,1),(43080313,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 2531 (by decide +kernel), p1012289, p43080313, trivial⟩ (by decide +kernel)

private theorem p442697131716706829 : Nat.Prime 442697131716706829 :=
  certify 442697131716706829 2 59 [(2,2),(13,1),(19,1),(448074019956181,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 19 (by decide +kernel), p448074019956181, trivial⟩ (by decide +kernel)

private theorem p555555555555535553 : Nat.Prime 555555555555535553 :=
  certify 555555555555535553 3 59 [(2,6),(67,1),(8089,1),(23563,1),(679747,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 8089 (by decide +kernel), small_prime 23563 (by decide +kernel), p679747, trivial⟩ (by decide +kernel)

private theorem p622042406182247909 : Nat.Prime 622042406182247909 :=
  certify 622042406182247909 2 60 [(2,2),(11,1),(13,1),(521,1),(2383,1),(17159,1),(51047,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 521 (by decide +kernel), small_prime 2383 (by decide +kernel), small_prime 17159 (by decide +kernel), p51047, trivial⟩ (by decide +kernel)

private theorem p879153973689887911 : Nat.Prime 879153973689887911 :=
  certify 879153973689887911 11 60 [(2,1),(3,2),(5,1),(7,1),(31,1),(47,1),(683,1),(35099,1),(39953,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 683 (by decide +kernel), small_prime 35099 (by decide +kernel), small_prime 39953 (by decide +kernel), trivial⟩ (by decide +kernel)

private theorem p885394263433413659 : Nat.Prime 885394263433413659 :=
  certify 885394263433413659 2 60 [(2,1),(442697131716706829,1)]
    ⟨small_prime 2 (by decide +kernel), p442697131716706829, trivial⟩ (by decide +kernel)

private theorem p1189250659776415183 : Nat.Prime 1189250659776415183 :=
  certify 1189250659776415183 5 61 [(2,1),(3,1),(19,1),(10432023331372063,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), p10432023331372063, trivial⟩ (by decide +kernel)

private theorem p2123850688052679673 : Nat.Prime 2123850688052679673 :=
  certify 2123850688052679673 5 61 [(2,3),(3,1),(88493778668861653,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p88493778668861653, trivial⟩ (by decide +kernel)

private theorem p3262541544382581557 : Nat.Prime 3262541544382581557 :=
  certify 3262541544382581557 2 62 [(2,2),(359,1),(4217,1),(12757,1),(42232759,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 359 (by decide +kernel), small_prime 4217 (by decide +kernel), small_prime 12757 (by decide +kernel), p42232759, trivial⟩ (by decide +kernel)

private theorem p4285953490487875403 : Nat.Prime 4285953490487875403 :=
  certify 4285953490487875403 5 62 [(2,1),(7,1),(3373,1),(90761795148191,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 3373 (by decide +kernel), p90761795148191, trivial⟩ (by decide +kernel)

private theorem p5550555555555555557 : Nat.Prime 5550555555555555557 :=
  certify 5550555555555555557 3 63 [(2,2),(11,1),(43,1),(101,1),(29046509302093,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 101 (by decide +kernel), p29046509302093, trivial⟩ (by decide +kernel)

private theorem p5965850651634889471 : Nat.Prime 5965850651634889471 :=
  certify 5965850651634889471 6 63 [(2,1),(3,2),(5,1),(7,1),(13,1),(107,1),(1696417,1),(4013027,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 107 (by decide +kernel), p1696417, p4013027, trivial⟩ (by decide +kernel)

private theorem p7102840771170169549 : Nat.Prime 7102840771170169549 :=
  certify 7102840771170169549 6 63 [(2,2),(3,1),(47,1),(457,1),(27557307025351,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 457 (by decide +kernel), p27557307025351, trivial⟩ (by decide +kernel)

private theorem p7551262974359354161 : Nat.Prime 7551262974359354161 :=
  certify 7551262974359354161 11 63 [(2,4),(3,1),(5,1),(53,1),(36871,1),(16100804143,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 36871 (by decide +kernel), p16100804143, trivial⟩ (by decide +kernel)

private theorem p7654083912944768729 : Nat.Prime 7654083912944768729 :=
  certify 7654083912944768729 6 63 [(2,3),(11,1),(13,1),(29,1),(47,1),(490339,1),(10010941,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 47 (by decide +kernel), p490339, p10010941, trivial⟩ (by decide +kernel)

private theorem p9473511615022898921 : Nat.Prime 9473511615022898921 :=
  certify 9473511615022898921 3 64 [(2,3),(5,1),(97,1),(701,1),(140069,1),(24866761,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 97 (by decide +kernel), small_prime 701 (by decide +kernel), p140069, p24866761, trivial⟩ (by decide +kernel)

private theorem p13263667792855464043 : Nat.Prime 13263667792855464043 :=
  certify 13263667792855464043 2 64 [(2,1),(3,2),(6947,1),(131849,1),(804483223,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 6947 (by decide +kernel), p131849, p804483223, trivial⟩ (by decide +kernel)

private theorem p16339869281045751487 : Nat.Prime 16339869281045751487 :=
  certify 16339869281045751487 3 64 [(2,1),(3,1),(43,1),(71,1),(1439,1),(15601,1),(39733543,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 71 (by decide +kernel), small_prime 1439 (by decide +kernel), small_prime 15601 (by decide +kernel), p39733543, trivial⟩ (by decide +kernel)

private theorem p16376626941167620781 : Nat.Prime 16376626941167620781 :=
  certify 16376626941167620781 2 64 [(2,2),(5,1),(61,1),(13423464705875099,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 61 (by decide +kernel), p13423464705875099, trivial⟩ (by decide +kernel)

private theorem p16461108009088716881 : Nat.Prime 16461108009088716881 :=
  certify 16461108009088716881 3 64 [(2,4),(5,1),(23,1),(61,1),(146659907422387,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 61 (by decide +kernel), p146659907422387, trivial⟩ (by decide +kernel)

private theorem p18042717278771662541 : Nat.Prime 18042717278771662541 :=
  certify 18042717278771662541 2 64 [(2,2),(5,1),(7,1),(31,1),(43,1),(47,1),(167,1),(12317694533,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 167 (by decide +kernel), p12317694533, trivial⟩ (by decide +kernel)

private theorem p19967695271998589737 : Nat.Prime 19967695271998589737 :=
  certify 19967695271998589737 5 65 [(2,3),(3,2),(5639,1),(49180546373467,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5639 (by decide +kernel), p49180546373467, trivial⟩ (by decide +kernel)

private theorem p55555555555455555553 : Nat.Prime 55555555555455555553 :=
  certify 55555555555455555553 10 66 [(2,5),(3,1),(8887,1),(56713,1),(1148202427,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 8887 (by decide +kernel), p56713, p1148202427, trivial⟩ (by decide +kernel)

private theorem p63411841105219062551 : Nat.Prime 63411841105219062551 :=
  certify 63411841105219062551 7 66 [(2,1),(5,2),(139,1),(283,1),(32240303584523,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 139 (by decide +kernel), small_prime 283 (by decide +kernel), p32240303584523, trivial⟩ (by decide +kernel)

private theorem p89750819579271153133 : Nat.Prime 89750819579271153133 :=
  certify 89750819579271153133 2 67 [(2,2),(3,1),(223,1),(33539170246364407,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 223 (by decide +kernel), p33539170246364407, trivial⟩ (by decide +kernel)

private theorem p225828692218608505459 : Nat.Prime 225828692218608505459 :=
  certify 225828692218608505459 2 68 [(2,1),(3,1),(19,1),(61,1),(73396073,1),(442457549,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 61 (by decide +kernel), p73396073, p442457549, trivial⟩ (by decide +kernel)

private theorem p235890247821756590833 : Nat.Prime 235890247821756590833 :=
  certify 235890247821756590833 17 68 [(2,4),(3,1),(7,1),(11,2),(19,1),(227,1),(467399,1),(2878181,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 227 (by decide +kernel), p467399, p2878181, trivial⟩ (by decide +kernel)

private theorem p555555555555555550559 : Nat.Prime 555555555555555550559 :=
  certify 555555555555555550559 7 69 [(2,1),(17,1),(16339869281045751487,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), p16339869281045751487, trivial⟩ (by decide +kernel)

private theorem p596755733554120806167 : Nat.Prime 596755733554120806167 :=
  certify 596755733554120806167 5 70 [(2,1),(337,1),(885394263433413659,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 337 (by decide +kernel), p885394263433413659, trivial⟩ (by decide +kernel)

private theorem p2342731119562720517723 : Nat.Prime 2342731119562720517723 :=
  certify 2342731119562720517723 6 71 [(2,1),(7,1),(13,1),(53,1),(3063187,1),(79286943961,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 53 (by decide +kernel), p3063187, p79286943961, trivial⟩ (by decide +kernel)

private theorem p2569513894918358673277 : Nat.Prime 2569513894918358673277 :=
  certify 2569513894918358673277 5 72 [(2,2),(3,2),(191,1),(619,1),(603704556157579,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 191 (by decide +kernel), small_prime 619 (by decide +kernel), p603704556157579, trivial⟩ (by decide +kernel)

private theorem p3099973475724315895261 : Nat.Prime 3099973475724315895261 :=
  certify 3099973475724315895261 2 72 [(2,2),(3,2),(5,1),(19,1),(1097,1),(6719,1),(122976068071,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 1097 (by decide +kernel), small_prime 6719 (by decide +kernel), p122976068071, trivial⟩ (by decide +kernel)

private theorem p4310610633907614305309 : Nat.Prime 4310610633907614305309 :=
  certify 4310610633907614305309 2 72 [(2,2),(13,2),(31,1),(205698159663466993,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 31 (by decide +kernel), p205698159663466993, trivial⟩ (by decide +kernel)

private theorem p4497645679790560576439 : Nat.Prime 4497645679790560576439 :=
  certify 4497645679790560576439 17 72 [(2,1),(122693,1),(413263,1),(44351563441,1)]
    ⟨small_prime 2 (by decide +kernel), p122693, p413263, p44351563441, trivial⟩ (by decide +kernel)

private theorem p4685462239125441035447 : Nat.Prime 4685462239125441035447 :=
  certify 4685462239125441035447 5 72 [(2,1),(2342731119562720517723,1)]
    ⟨small_prime 2 (by decide +kernel), p2342731119562720517723, trivial⟩ (by decide +kernel)

private theorem p5555555555555555155553 : Nat.Prime 5555555555555555155553 :=
  certify 5555555555555555155553 3 73 [(2,5),(83,1),(257,1),(8138911026726881,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 257 (by decide +kernel), p8138911026726881, trivial⟩ (by decide +kernel)

private theorem p20617177964527419649729 : Nat.Prime 20617177964527419649729 :=
  certify 20617177964527419649729 14 75 [(2,6),(3,1),(41,1),(43,1),(68379041,1),(890743523,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 43 (by decide +kernel), p68379041, p890743523, trivial⟩ (by decide +kernel)

private theorem p22444897946176651312883 : Nat.Prime 22444897946176651312883 :=
  certify 22444897946176651312883 2 75 [(2,1),(251,1),(2648731,1),(16880140748161,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 251 (by decide +kernel), p2648731, p16880140748161, trivial⟩ (by decide +kernel)

private theorem p22688701465429634239457 : Nat.Prime 22688701465429634239457 :=
  certify 22688701465429634239457 3 75 [(2,5),(19,1),(1237,1),(15739,1),(66923,1),(28640713,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 1237 (by decide +kernel), small_prime 15739 (by decide +kernel), p66923, p28640713, trivial⟩ (by decide +kernel)

private theorem p29935384492373710234301 : Nat.Prime 29935384492373710234301 :=
  certify 29935384492373710234301 3 75 [(2,2),(5,2),(13,1),(181,1),(127222203537499831,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 181 (by decide +kernel), p127222203537499831, trivial⟩ (by decide +kernel)

private theorem p35539304765308829013829 : Nat.Prime 35539304765308829013829 :=
  certify 35539304765308829013829 2 75 [(2,2),(3,1),(13,1),(1697,1),(134246350140175079,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 1697 (by decide +kernel), p134246350140175079, trivial⟩ (by decide +kernel)

private theorem p55355555555555555555551 : Nat.Prime 55355555555555555555551 :=
  certify 55355555555555555555551 6 76 [(2,1),(3,2),(5,2),(313,1),(23053,1),(17048136427811,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 313 (by decide +kernel), small_prime 23053 (by decide +kernel), p17048136427811, trivial⟩ (by decide +kernel)

private theorem p57558527086973413616209 : Nat.Prime 57558527086973413616209 :=
  certify 57558527086973413616209 7 76 [(2,4),(3,2),(67,1),(5965850651634889471,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 67 (by decide +kernel), p5965850651634889471, trivial⟩ (by decide +kernel)

private theorem p240029192760743754742021 : Nat.Prime 240029192760743754742021 :=
  certify 240029192760743754742021 2 78 [(2,2),(3,1),(5,1),(47,1),(1898681,1),(2719883,1),(16482107,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 47 (by decide +kernel), p1898681, p2719883, p16482107, trivial⟩ (by decide +kernel)

private theorem p555555555552555555555557 : Nat.Prime 555555555552555555555557 :=
  certify 555555555552555555555557 2 79 [(2,2),(409,1),(4027,1),(6689,1),(120779,1),(104378233,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 409 (by decide +kernel), small_prime 4027 (by decide +kernel), small_prime 6689 (by decide +kernel), p120779, p104378233, trivial⟩ (by decide +kernel)

private theorem p1086011294526411815803649 : Nat.Prime 1086011294526411815803649 :=
  certify 1086011294526411815803649 3 80 [(2,8),(11,1),(1787,1),(215812769967126019,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 1787 (by decide +kernel), p215812769967126019, trivial⟩ (by decide +kernel)

private theorem p2478198200033499114164881 : Nat.Prime 2478198200033499114164881 :=
  certify 2478198200033499114164881 7 82 [(2,4),(3,1),(5,1),(1087,1),(100333,1),(94678518449597,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1087 (by decide +kernel), p100333, p94678518449597, trivial⟩ (by decide +kernel)

private theorem p2882174668671141585401327 : Nat.Prime 2882174668671141585401327 :=
  certify 2882174668671141585401327 5 82 [(2,1),(277,1),(364571,1),(2408201,1),(5925645689,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 277 (by decide +kernel), p364571, p2408201, p5925645689, trivial⟩ (by decide +kernel)

private theorem p3586611289815940283699839 : Nat.Prime 3586611289815940283699839 :=
  certify 3586611289815940283699839 3 82 [(2,1),(3,1),(2647,1),(225828692218608505459,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2647 (by decide +kernel), p225828692218608505459, trivial⟩ (by decide +kernel)

private theorem p4369641412351376086285081 : Nat.Prime 4369641412351376086285081 :=
  certify 4369641412351376086285081 13 82 [(2,3),(3,1),(5,1),(7,1),(61,1),(97,1),(879153973689887911,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 97 (by decide +kernel), p879153973689887911, trivial⟩ (by decide +kernel)

private theorem p4780078816764023682691703 : Nat.Prime 4780078816764023682691703 :=
  certify 4780078816764023682691703 5 82 [(2,1),(17,1),(1409,1),(44683,1),(2233072501637249,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 1409 (by decide +kernel), p44683, p2233072501637249, trivial⟩ (by decide +kernel)

private theorem p5393661572186128399821953 : Nat.Prime 5393661572186128399821953 :=
  certify 5393661572186128399821953 3 83 [(2,7),(968279467,1),(43518408134027,1)]
    ⟨small_prime 2 (by decide +kernel), p968279467, p43518408134027, trivial⟩ (by decide +kernel)

private theorem p5555552555555555555555551 : Nat.Prime 5555552555555555555555551 :=
  certify 5555552555555555555555551 3 83 [(2,1),(3,2),(5,2),(167,1),(24889,1),(113023,1),(26279917471,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 167 (by decide +kernel), small_prime 24889 (by decide +kernel), p113023, p26279917471, trivial⟩ (by decide +kernel)

private theorem p25859238637333247498991761 : Nat.Prime 25859238637333247498991761 :=
  certify 25859238637333247498991761 3 85 [(2,4),(5,1),(11,1),(37,1),(461891,1),(1153849,1),(1490194169,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 37 (by decide +kernel), p461891, p1153849, p1490194169, trivial⟩ (by decide +kernel)

private theorem p44427610818114702663962861 : Nat.Prime 44427610818114702663962861 :=
  certify 44427610818114702663962861 3 86 [(2,2),(5,1),(167,1),(809,1),(3061,1),(767729,1),(6996594349,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 167 (by decide +kernel), small_prime 809 (by decide +kernel), small_prime 3061 (by decide +kernel), p767729, p6996594349, trivial⟩ (by decide +kernel)

private theorem p55555555555555535555555551 : Nat.Prime 55555555555555535555555551 :=
  certify 55555555555555535555555551 7 86 [(2,1),(3,1),(5,2),(7,1),(937,1),(1559,1),(1987,1),(5443,1),(23633,1),(141709,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 937 (by decide +kernel), small_prime 1559 (by decide +kernel), small_prime 1987 (by decide +kernel), small_prime 5443 (by decide +kernel), small_prime 23633 (by decide +kernel), p141709, trivial⟩ (by decide +kernel)

private theorem p64540122957768599298107087 : Nat.Prime 64540122957768599298107087 :=
  certify 64540122957768599298107087 5 86 [(2,1),(23,1),(10069121,1),(14824573,1),(9399358277,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23 (by decide +kernel), p10069121, p14824573, p9399358277, trivial⟩ (by decide +kernel)

private theorem p99472363336633113182539811 : Nat.Prime 99472363336633113182539811 :=
  certify 99472363336633113182539811 10 87 [(2,1),(5,1),(11,1),(193,1),(4685462239125441035447,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 193 (by decide +kernel), p4685462239125441035447, trivial⟩ (by decide +kernel)

private theorem p146361722812544963894210167 : Nat.Prime 146361722812544963894210167 :=
  certify 146361722812544963894210167 7 87 [(2,1),(3,1),(7,1),(24371,1),(119699,1),(1194577555304087,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 24371 (by decide +kernel), p119699, p1194577555304087, trivial⟩ (by decide +kernel)

private theorem p206054055372976088675631713 : Nat.Prime 206054055372976088675631713 :=
  certify 206054055372976088675631713 3 88 [(2,5),(2971,1),(4909,1),(441504875808410669,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 2971 (by decide +kernel), small_prime 4909 (by decide +kernel), p441504875808410669, trivial⟩ (by decide +kernel)

private theorem p555555555554555555555555557 : Nat.Prime 555555555554555555555555557 :=
  certify 555555555554555555555555557 5 89 [(2,2),(3,6),(37,2),(1699,1),(35533,1),(2305214126767,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 1699 (by decide +kernel), small_prime 35533 (by decide +kernel), p2305214126767, trivial⟩ (by decide +kernel)

private theorem p761087351960374584981517657 : Nat.Prime 761087351960374584981517657 :=
  certify 761087351960374584981517657 5 90 [(2,3),(3,1),(13,1),(35006296267,1),(69684108245239,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), p35006296267, p69684108245239, trivial⟩ (by decide +kernel)

private theorem p809182189041614960598375749 : Nat.Prime 809182189041614960598375749 :=
  certify 809182189041614960598375749 2 90 [(2,2),(7,1),(3775679,1),(7654083912944768729,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p3775679, p7654083912944768729, trivial⟩ (by decide +kernel)

private theorem p1306328902263345456065546359 : Nat.Prime 1306328902263345456065546359 :=
  certify 1306328902263345456065546359 3 91 [(2,1),(3,1),(31,1),(569,1),(19843,1),(622042406182247909,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 569 (by decide +kernel), small_prime 19843 (by decide +kernel), p622042406182247909, trivial⟩ (by decide +kernel)

private theorem p2517338634947544366076166117 : Nat.Prime 2517338634947544366076166117 :=
  certify 2517338634947544366076166117 2 92 [(2,2),(29,1),(91997,1),(235890247821756590833,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 29 (by decide +kernel), p91997, p235890247821756590833, trivial⟩ (by decide +kernel)

private theorem p5555055555555555555555555553 : Nat.Prime 5555055555555555555555555553 :=
  certify 5555055555555555555555555553 5 93 [(2,5),(3,1),(29,1),(941,1),(1049,1),(3301,1),(13309,1),(24847,1),(1851779,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 941 (by decide +kernel), small_prime 1049 (by decide +kernel), small_prime 3301 (by decide +kernel), small_prime 13309 (by decide +kernel), small_prime 24847 (by decide +kernel), p1851779, trivial⟩ (by decide +kernel)

private theorem p9499831664319256191799477201 : Nat.Prime 9499831664319256191799477201 :=
  certify 9499831664319256191799477201 13 93 [(2,4),(3,1),(5,2),(53,1),(2801826701,1),(53311085350727,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 53 (by decide +kernel), p2801826701, p53311085350727, trivial⟩ (by decide +kernel)

private theorem p16964774933332786460495884249 : Nat.Prime 16964774933332786460495884249 :=
  certify 16964774933332786460495884249 47 94 [(2,3),(3,1),(17,1),(107,1),(317,1),(176899,1),(6929781184420301,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 107 (by decide +kernel), small_prime 317 (by decide +kernel), p176899, p6929781184420301, trivial⟩ (by decide +kernel)

private theorem p26238933876107619929137248203 : Nat.Prime 26238933876107619929137248203 :=
  certify 26238933876107619929137248203 2 95 [(2,1),(73,1),(4663,1),(517589,1),(74463402340184191,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 4663 (by decide +kernel), p517589, p74463402340184191, trivial⟩ (by decide +kernel)

private theorem p55555555455555555555555555553 : Nat.Prime 55555555455555555555555555553 :=
  certify 55555555455555555555555555553 7 96 [(2,5),(3,1),(73,1),(2083,1),(44741,1),(63949,1),(193873,1),(6860999,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 2083 (by decide +kernel), p44741, p63949, p193873, p6860999, trivial⟩ (by decide +kernel)

private theorem p60512431371338767712745067783 : Nat.Prime 60512431371338767712745067783 :=
  certify 60512431371338767712745067783 3 96 [(2,1),(3,1),(79,1),(213929,1),(596755733554120806167,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 79 (by decide +kernel), p213929, p596755733554120806167, trivial⟩ (by decide +kernel)

private theorem p162380193474347298099105832951 : Nat.Prime 162380193474347298099105832951 :=
  certify 162380193474347298099105832951 6 98 [(2,1),(3,1),(5,2),(7,1),(383,1),(155317,1),(324274151,1),(8017032739,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 383 (by decide +kernel), p155317, p324274151, p8017032739, trivial⟩ (by decide +kernel)

private theorem p182788888205049491945292266783 : Nat.Prime 182788888205049491945292266783 :=
  certify 182788888205049491945292266783 5 98 [(2,1),(29482331,1),(3099973475724315895261,1)]
    ⟨small_prime 2 (by decide +kernel), p29482331, p3099973475724315895261, trivial⟩ (by decide +kernel)

private theorem p335494075667271297408060794983 : Nat.Prime 335494075667271297408060794983 :=
  certify 335494075667271297408060794983 3 99 [(2,1),(3,2),(61,1),(307,1),(827,1),(1327,1),(4157,1),(218166308437229,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 307 (by decide +kernel), small_prime 827 (by decide +kernel), small_prime 1327 (by decide +kernel), small_prime 4157 (by decide +kernel), p218166308437229, trivial⟩ (by decide +kernel)

private theorem p340967133678247814071719910337 : Nat.Prime 340967133678247814071719910337 :=
  certify 340967133678247814071719910337 3 99 [(2,6),(7,1),(761087351960374584981517657,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p761087351960374584981517657, trivial⟩ (by decide +kernel)

private theorem p398471896934670058100828667337 : Nat.Prime 398471896934670058100828667337 :=
  certify 398471896934670058100828667337 11 99 [(2,3),(3,1),(13,1),(607,1),(5209,1),(56311,1),(7173098836488671,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 607 (by decide +kernel), small_prime 5209 (by decide +kernel), p56311, p7173098836488671, trivial⟩ (by decide +kernel)

private theorem p555155555555555555555555555557 : Nat.Prime 555155555555555555555555555557 :=
  certify 555155555555555555555555555557 2 99 [(2,2),(3,1),(7,1),(151,1),(673,1),(1051,1),(414347,1),(149340113779739,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 151 (by decide +kernel), small_prime 673 (by decide +kernel), small_prime 1051 (by decide +kernel), p414347, p149340113779739, trivial⟩ (by decide +kernel)

private theorem p685765056578967611820368544977 : Nat.Prime 685765056578967611820368544977 :=
  certify 685765056578967611820368544977 3 100 [(2,4),(41,1),(47,1),(743,1),(29935384492373710234301,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 743 (by decide +kernel), p29935384492373710234301, trivial⟩ (by decide +kernel)

private theorem p891634349491051962447304179929 : Nat.Prime 891634349491051962447304179929 :=
  certify 891634349491051962447304179929 3 100 [(2,3),(17,1),(1447,1),(2174171,1),(26147039,1),(79700883961,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 1447 (by decide +kernel), p2174171, p26147039, p79700883961, trivial⟩ (by decide +kernel)

private theorem p1538905501467290170680651625309 : Nat.Prime 1538905501467290170680651625309 :=
  certify 1538905501467290170680651625309 10 101 [(2,2),(3,1),(11,1),(1601,1),(1398569,1),(3620369,1),(1438169101679,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 1601 (by decide +kernel), p1398569, p3620369, p1438169101679, trivial⟩ (by decide +kernel)

private theorem p1759701632885215797289894829021 : Nat.Prime 1759701632885215797289894829021 :=
  certify 1759701632885215797289894829021 2 101 [(2,2),(5,1),(7,1),(61,1),(206054055372976088675631713,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 61 (by decide +kernel), p206054055372976088675631713, trivial⟩ (by decide +kernel)

private theorem p2019154566161430325982555495711 : Nat.Prime 2019154566161430325982555495711 :=
  certify 2019154566161430325982555495711 7 101 [(2,1),(5,1),(13,1),(271,1),(12743,1),(4497645679790560576439,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 271 (by decide +kernel), small_prime 12743 (by decide +kernel), p4497645679790560576439, trivial⟩ (by decide +kernel)

private theorem p4194766158224753996126045409899 : Nat.Prime 4194766158224753996126045409899 :=
  certify 4194766158224753996126045409899 2 102 [(2,1),(17,1),(2777,1),(44427610818114702663962861,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 2777 (by decide +kernel), p44427610818114702663962861, trivial⟩ (by decide +kernel)

private theorem p5555550555555555555555555555553 : Nat.Prime 5555550555555555555555555555553 :=
  certify 5555550555555555555555555555553 5 103 [(2,5),(3,1),(53,1),(4549,1),(240029192760743754742021,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 4549 (by decide +kernel), p240029192760743754742021, trivial⟩ (by decide +kernel)

private theorem p10159966053655760660520338999201 : Nat.Prime 10159966053655760660520338999201 :=
  certify 10159966053655760660520338999201 3 104 [(2,5),(5,2),(13,1),(31,1),(593,1),(1453,1),(3331,1),(10979998566255217,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 593 (by decide +kernel), small_prime 1453 (by decide +kernel), small_prime 3331 (by decide +kernel), p10979998566255217, trivial⟩ (by decide +kernel)

private theorem p12440642584070752422499648551847 : Nat.Prime 12440642584070752422499648551847 :=
  certify 12440642584070752422499648551847 7 104 [(2,1),(3,1),(17,2),(19,1),(29,1),(571,1),(1367,1),(34141,1),(488608773266687,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 571 (by decide +kernel), small_prime 1367 (by decide +kernel), small_prime 34141 (by decide +kernel), p488608773266687, trivial⟩ (by decide +kernel)

private theorem p15227010646631455349323092520783 : Nat.Prime 15227010646631455349323092520783 :=
  certify 15227010646631455349323092520783 5 104 [(2,1),(3,3),(61,1),(1013,1),(61379,1),(599479,1),(124018886715041,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 1013 (by decide +kernel), p61379, p599479, p124018886715041, trivial⟩ (by decide +kernel)

private theorem p55555555555455555555555555555553 : Nat.Prime 55555555555455555555555555555553 :=
  certify 55555555555455555555555555555553 10 106 [(2,5),(3,1),(443,1),(1306328902263345456065546359,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 443 (by decide +kernel), p1306328902263345456065546359, trivial⟩ (by decide +kernel)

private theorem p72095570864181864301424420245693 : Nat.Prime 72095570864181864301424420245693 :=
  certify 72095570864181864301424420245693 5 106 [(2,2),(3,1),(41,1),(461,1),(3877,1),(179407,1),(1678363,1),(272283594313,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 461 (by decide +kernel), small_prime 3877 (by decide +kernel), p179407, p1678363, p272283594313, trivial⟩ (by decide +kernel)

private theorem p72650459079816502803678513628481 : Nat.Prime 72650459079816502803678513628481 :=
  certify 72650459079816502803678513628481 6 106 [(2,6),(5,1),(131,1),(18481,1),(78853,1),(1189250659776415183,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 131 (by decide +kernel), small_prime 18481 (by decide +kernel), p78853, p1189250659776415183, trivial⟩ (by decide +kernel)

private theorem p75532389215027603939467577773159 : Nat.Prime 75532389215027603939467577773159 :=
  certify 75532389215027603939467577773159 13 106 [(2,1),(3,1),(1151,1),(2503,1),(4369641412351376086285081,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 1151 (by decide +kernel), small_prime 2503 (by decide +kernel), p4369641412351376086285081, trivial⟩ (by decide +kernel)

private theorem p83817910326576176326889915246609 : Nat.Prime 83817910326576176326889915246609 :=
  certify 83817910326576176326889915246609 3 107 [(2,4),(251,1),(571,1),(797,1),(14057,1),(3262541544382581557,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 251 (by decide +kernel), small_prime 571 (by decide +kernel), small_prime 797 (by decide +kernel), small_prime 14057 (by decide +kernel), p3262541544382581557, trivial⟩ (by decide +kernel)

private theorem p90546907119163697202896878838593 : Nat.Prime 90546907119163697202896878838593 :=
  certify 90546907119163697202896878838593 10 107 [(2,6),(3,1),(11,1),(431,1),(99472363336633113182539811,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 431 (by decide +kernel), p99472363336633113182539811, trivial⟩ (by decide +kernel)

private theorem p116588978914581360035157988058819 : Nat.Prime 116588978914581360035157988058819 :=
  certify 116588978914581360035157988058819 2 107 [(2,1),(359,1),(162380193474347298099105832951,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 359 (by decide +kernel), p162380193474347298099105832951, trivial⟩ (by decide +kernel)

private theorem p130808373578343473388407334214333 : Nat.Prime 130808373578343473388407334214333 :=
  certify 130808373578343473388407334214333 2 107 [(2,2),(3,1),(61,1),(61833948863993,1),(2889997601445457,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 61 (by decide +kernel), p61833948863993, p2889997601445457, trivial⟩ (by decide +kernel)

private theorem p142082753956286078580669950893907 : Nat.Prime 142082753956286078580669950893907 :=
  certify 142082753956286078580669950893907 2 107 [(2,1),(859,1),(28765027,1),(1230006737,1),(2337469381033,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 859 (by decide +kernel), p28765027, p1230006737, p2337469381033, trivial⟩ (by decide +kernel)

private theorem p146825048985414510338775769945577 : Nat.Prime 146825048985414510338775769945577 :=
  certify 146825048985414510338775769945577 3 107 [(2,3),(11,1),(647,1),(719,1),(3586611289815940283699839,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 647 (by decide +kernel), small_prime 719 (by decide +kernel), p3586611289815940283699839, trivial⟩ (by decide +kernel)

private theorem p195273387329320538433018852739559 : Nat.Prime 195273387329320538433018852739559 :=
  certify 195273387329320538433018852739559 7 108 [(2,1),(67,1),(101,1),(23291,1),(25969,1),(365839,1),(65205394185977,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 101 (by decide +kernel), small_prime 23291 (by decide +kernel), small_prime 25969 (by decide +kernel), p365839, p65205394185977, trivial⟩ (by decide +kernel)

private theorem p198524390177686222235058186831361 : Nat.Prime 198524390177686222235058186831361 :=
  certify 198524390177686222235058186831361 11 108 [(2,9),(3,1),(5,1),(29,1),(73,1),(643,1),(248543,1),(76404560792557469,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 643 (by decide +kernel), p248543, p76404560792557469, trivial⟩ (by decide +kernel)

private theorem p398713378183806120676031655306347 : Nat.Prime 398713378183806120676031655306347 :=
  certify 398713378183806120676031655306347 2 109 [(2,1),(46247899897,1),(4310610633907614305309,1)]
    ⟨small_prime 2 (by decide +kernel), p46247899897, p4310610633907614305309, trivial⟩ (by decide +kernel)

private theorem p483457971494853018870462117675169 : Nat.Prime 483457971494853018870462117675169 :=
  certify 483457971494853018870462117675169 13 109 [(2,5),(3,1),(14249,1),(157253,1),(190273981,1),(11812035995119,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 14249 (by decide +kernel), p157253, p190273981, p11812035995119, trivial⟩ (by decide +kernel)

private theorem p555555355555555555555555555555559 : Nat.Prime 555555355555555555555555555555559 :=
  certify 555555355555555555555555555555559 7 109 [(2,1),(3931,1),(16787,1),(210811,1),(19967695271998589737,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3931 (by decide +kernel), small_prime 16787 (by decide +kernel), p210811, p19967695271998589737, trivial⟩ (by decide +kernel)

private theorem p875313636801138592158915934708519 : Nat.Prime 875313636801138592158915934708519 :=
  certify 875313636801138592158915934708519 6 110 [(2,1),(3,6),(7,1),(15901,1),(5393661572186128399821953,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 15901 (by decide +kernel), p5393661572186128399821953, trivial⟩ (by decide +kernel)

private theorem p4291263893232059553998580266094593 : Nat.Prime 4291263893232059553998580266094593 :=
  certify 4291263893232059553998580266094593 3 112 [(2,12),(457,1),(39829,1),(57558527086973413616209,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 457 (by decide +kernel), small_prime 39829 (by decide +kernel), p57558527086973413616209, trivial⟩ (by decide +kernel)

private theorem p4378458624808857599453138882324119 : Nat.Prime 4378458624808857599453138882324119 :=
  certify 4378458624808857599453138882324119 3 112 [(2,1),(3,4),(31,1),(83,1),(1787,1),(2767693,1),(2123850688052679673,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 1787 (by decide +kernel), p2767693, p2123850688052679673, trivial⟩ (by decide +kernel)

private theorem p5555550555555555555555555555555557 : Nat.Prime 5555550555555555555555555555555557 :=
  certify 5555550555555555555555555555555557 2 113 [(2,2),(239,1),(1151,1),(4649,1),(1086011294526411815803649,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 239 (by decide +kernel), small_prime 1151 (by decide +kernel), small_prime 4649 (by decide +kernel), p1086011294526411815803649, trivial⟩ (by decide +kernel)

private theorem p12019850275873738084247162707916899 : Nat.Prime 12019850275873738084247162707916899 :=
  certify 12019850275873738084247162707916899 2 114 [(2,1),(3,1),(13,1),(1741,1),(18517,1),(4780078816764023682691703,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 1741 (by decide +kernel), small_prime 18517 (by decide +kernel), p4780078816764023682691703, trivial⟩ (by decide +kernel)

private theorem p18649399595852538945214075453014791 : Nat.Prime 18649399595852538945214075453014791 :=
  certify 18649399595852538945214075453014791 29 114 [(2,1),(5,1),(13,1),(971,1),(180751,1),(8637929,1),(94626316264207087,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 971 (by decide +kernel), p180751, p8637929, p94626316264207087, trivial⟩ (by decide +kernel)

private theorem p55515555555555555555555555555555551 : Nat.Prime 55515555555555555555555555555555551 :=
  certify 55515555555555555555555555555555551 7 116 [(2,1),(5,2),(7,1),(13,1),(157,2),(14087,1),(100559,1),(142529,1),(2451665920597,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 157 (by decide +kernel), small_prime 14087 (by decide +kernel), p100559, p142529, p2451665920597, trivial⟩ (by decide +kernel)

private theorem p96510321875434899637468626907116343 : Nat.Prime 96510321875434899637468626907116343 :=
  certify 96510321875434899637468626907116343 3 117 [(2,1),(3,1),(7,1),(11,1),(257,1),(282019,1),(2882174668671141585401327,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 257 (by decide +kernel), p282019, p2882174668671141585401327, trivial⟩ (by decide +kernel)

private theorem p239049669915400482915731211857323813 : Nat.Prime 239049669915400482915731211857323813 :=
  certify 239049669915400482915731211857323813 2 118 [(2,2),(3,1),(11,1),(227,1),(4721,1),(711859,1),(1208490779,1),(1964341709843,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 227 (by decide +kernel), small_prime 4721 (by decide +kernel), p711859, p1208490779, p1964341709843, trivial⟩ (by decide +kernel)

private theorem p247175201465708951744059570409994203 : Nat.Prime 247175201465708951744059570409994203 :=
  certify 247175201465708951744059570409994203 2 118 [(2,1),(43,1),(101,1),(20873,1),(1999957,1),(6017003,1),(113292017930629,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 101 (by decide +kernel), small_prime 20873 (by decide +kernel), p1999957, p6017003, p113292017930629, trivial⟩ (by decide +kernel)

private theorem p281893682078951089418569483160659631 : Nat.Prime 281893682078951089418569483160659631 :=
  certify 281893682078951089418569483160659631 23 118 [(2,1),(5,1),(17,1),(23,1),(72095570864181864301424420245693,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 23 (by decide +kernel), p72095570864181864301424420245693, trivial⟩ (by decide +kernel)

private theorem p422889908450310478114148696132750717 : Nat.Prime 422889908450310478114148696132750717 :=
  certify 422889908450310478114148696132750717 2 119 [(2,2),(11128879,1),(9499831664319256191799477201,1)]
    ⟨small_prime 2 (by decide +kernel), p11128879, p9499831664319256191799477201, trivial⟩ (by decide +kernel)

private theorem p555555555555555525555555555555555551 : Nat.Prime 555555555555555525555555555555555551 :=
  certify 555555555555555525555555555555555551 13 119 [(2,1),(5,2),(7,1),(17,1),(1543,1),(60512431371338767712745067783,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 1543 (by decide +kernel), p60512431371338767712745067783, trivial⟩ (by decide +kernel)

private theorem p686758725892240274737763902417844483 : Nat.Prime 686758725892240274737763902417844483 :=
  certify 686758725892240274737763902417844483 2 120 [(2,1),(109,1),(751,1),(4194766158224753996126045409899,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 751 (by decide +kernel), p4194766158224753996126045409899, trivial⟩ (by decide +kernel)

private theorem p693862449942732926586083032794403147 : Nat.Prime 693862449942732926586083032794403147 :=
  certify 693862449942732926586083032794403147 2 120 [(2,1),(3,1),(11,1),(13,1),(5351,1),(7330303,1),(20617177964527419649729,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 5351 (by decide +kernel), p7330303, p20617177964527419649729, trivial⟩ (by decide +kernel)

private theorem p761555597512501373749791867727518049 : Nat.Prime 761555597512501373749791867727518049 :=
  certify 761555597512501373749791867727518049 26 120 [(2,5),(3,1),(7,1),(31,1),(41,1),(891634349491051962447304179929,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 41 (by decide +kernel), p891634349491051962447304179929, trivial⟩ (by decide +kernel)

private theorem p1438207463314136440809249893107022873 : Nat.Prime 1438207463314136440809249893107022873 :=
  certify 1438207463314136440809249893107022873 3 121 [(2,3),(17,1),(421331,1),(3493103,1),(5066381,1),(1418240808379019,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), p421331, p3493103, p5066381, p1418240808379019, trivial⟩ (by decide +kernel)

private theorem p1706239100134745902624308786407102353 : Nat.Prime 1706239100134745902624308786407102353 :=
  certify 1706239100134745902624308786407102353 5 121 [(2,4),(3,1),(23,1),(90074191,1),(116909393,1),(146764507243010651,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), p90074191, p116909393, p146764507243010651, trivial⟩ (by decide +kernel)

private theorem p2414537014642336590890180285596174507 : Nat.Prime 2414537014642336590890180285596174507 :=
  certify 2414537014642336590890180285596174507 2 121 [(2,1),(3,2),(1607,1),(1777,1),(20717,1),(192965857181,1),(11750347725139,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 1607 (by decide +kernel), small_prime 1777 (by decide +kernel), small_prime 20717 (by decide +kernel), p192965857181, p11750347725139, trivial⟩ (by decide +kernel)

private theorem p2471317382597880095411957234288092771 : Nat.Prime 2471317382597880095411957234288092771 :=
  certify 2471317382597880095411957234288092771 3 121 [(2,1),(3,1),(5,1),(73,1),(281,1),(162473,1),(2609071,1),(9473511615022898921,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 281 (by decide +kernel), p162473, p2609071, p9473511615022898921, trivial⟩ (by decide +kernel)

private theorem p2862210102822448534410479535530999113 : Nat.Prime 2862210102822448534410479535530999113 :=
  certify 2862210102822448534410479535530999113 7 122 [(2,3),(3,1),(7029787,1),(16964774933332786460495884249,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p7029787, p16964774933332786460495884249, trivial⟩ (by decide +kernel)

private theorem p5555355555555555555555555555555555551 : Nat.Prime 5555355555555555555555555555555555551 :=
  certify 5555355555555555555555555555555555551 14 123 [(2,1),(5,2),(5483,1),(138451,1),(146361722812544963894210167,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 5483 (by decide +kernel), p138451, p146361722812544963894210167, trivial⟩ (by decide +kernel)

private theorem p8539087523369730673210480845962093653 : Nat.Prime 8539087523369730673210480845962093653 :=
  certify 8539087523369730673210480845962093653 2 123 [(2,2),(3,1),(911,1),(30206201,1),(25859238637333247498991761,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 911 (by decide +kernel), p30206201, p25859238637333247498991761, trivial⟩ (by decide +kernel)

private theorem p10412885804150466887036639097123484321 : Nat.Prime 10412885804150466887036639097123484321 :=
  certify 10412885804150466887036639097123484321 29 123 [(2,5),(3,1),(5,1),(11,1),(13,1),(66071,1),(25582591,1),(89750819579271153133,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), p66071, p25582591, p89750819579271153133, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555535555555555555551 : Nat.Prime 55555555555555555555535555555555555551 :=
  certify 55555555555555555555535555555555555551 3 126 [(2,1),(3,1),(5,2),(7,1),(4253,1),(12440642584070752422499648551847,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 4253 (by decide +kernel), p12440642584070752422499648551847, trivial⟩ (by decide +kernel)

private theorem p177188547893072239469755474133874027731 : Nat.Prime 177188547893072239469755474133874027731 :=
  certify 177188547893072239469755474133874027731 6 128 [(2,1),(5,1),(59,1),(3583,1),(83817910326576176326889915246609,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 3583 (by decide +kernel), p83817910326576176326889915246609, trivial⟩ (by decide +kernel)

private theorem p553691844845796296333849631358311501307 : Nat.Prime 553691844845796296333849631358311501307 :=
  certify 553691844845796296333849631358311501307 2 129 [(2,1),(3,1),(13,1),(14683,1),(483457971494853018870462117675169,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 14683 (by decide +kernel), p483457971494853018870462117675169, trivial⟩ (by decide +kernel)

private theorem p555555555555555555255555555555555555551 : Nat.Prime 555555555555555555255555555555555555551 :=
  certify 555555555555555555255555555555555555551 11 129 [(2,1),(5,2),(23,1),(1212361,1),(398471896934670058100828667337,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 23 (by decide +kernel), p1212361, p398471896934670058100828667337, trivial⟩ (by decide +kernel)

private theorem p580485505308171224860833600862150920677 : Nat.Prime 580485505308171224860833600862150920677 :=
  certify 580485505308171224860833600862150920677 2 129 [(2,2),(1255081,1),(46657729,1),(2478198200033499114164881,1)]
    ⟨small_prime 2 (by decide +kernel), p1255081, p46657729, p2478198200033499114164881, trivial⟩ (by decide +kernel)

private theorem p2000567929915128397746951746485103085301 : Nat.Prime 2000567929915128397746951746485103085301 :=
  certify 2000567929915128397746951746485103085301 2 131 [(2,2),(3,2),(5,2),(127,1),(25523,1),(685765056578967611820368544977,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 127 (by decide +kernel), small_prime 25523 (by decide +kernel), p685765056578967611820368544977, trivial⟩ (by decide +kernel)

private theorem p2891252893050669999615545399683185113509 : Nat.Prime 2891252893050669999615545399683185113509 :=
  certify 2891252893050669999615545399683185113509 2 132 [(2,2),(3,3),(19,1),(631,1),(1451,1),(1538905501467290170680651625309,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 631 (by decide +kernel), small_prime 1451 (by decide +kernel), p1538905501467290170680651625309, trivial⟩ (by decide +kernel)

private theorem p5355555555555555555555555555555555555551 : Nat.Prime 5355555555555555555555555555555555555551 :=
  certify 5355555555555555555555555555555555555551 11 132 [(2,1),(5,2),(29,1),(641,1),(1109,1),(37747,1),(53569,1),(2569513894918358673277,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 641 (by decide +kernel), small_prime 1109 (by decide +kernel), small_prime 37747 (by decide +kernel), p53569, p2569513894918358673277, trivial⟩ (by decide +kernel)

private theorem p6090683499015101753521079266150380938677 : Nat.Prime 6090683499015101753521079266150380938677 :=
  certify 6090683499015101753521079266150380938677 2 133 [(2,2),(3,4),(7,1),(13,1),(19,1),(929,1),(991,1),(15492964123757,1),(762258270064847,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 929 (by decide +kernel), small_prime 991 (by decide +kernel), p15492964123757, p762258270064847, trivial⟩ (by decide +kernel)

private theorem p15636601105728684543307359796765917420083 : Nat.Prime 15636601105728684543307359796765917420083 :=
  certify 15636601105728684543307359796765917420083 2 134 [(2,1),(113,1),(58657,1),(51988157993,1),(22688701465429634239457,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 113 (by decide +kernel), p58657, p51988157993, p22688701465429634239457, trivial⟩ (by decide +kernel)

private theorem p18602879600948081918325015531953442266647 : Nat.Prime 18602879600948081918325015531953442266647 :=
  certify 18602879600948081918325015531953442266647 5 134 [(2,1),(3,1),(7,1),(11,1),(53,1),(193,1),(2237,1),(1759701632885215797289894829021,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 193 (by decide +kernel), small_prime 2237 (by decide +kernel), p1759701632885215797289894829021, trivial⟩ (by decide +kernel)

private theorem p23233352596570638201980879359720028064403 : Nat.Prime 23233352596570638201980879359720028064403 :=
  certify 23233352596570638201980879359720028064403 3 135 [(2,1),(3,1),(7,1),(23,1),(139,1),(191,1),(3299,1),(311189,1),(3353447,1),(263141042007040559,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 139 (by decide +kernel), small_prime 191 (by decide +kernel), small_prime 3299 (by decide +kernel), p311189, p3353447, p263141042007040559, trivial⟩ (by decide +kernel)

private theorem p24006815158981540772963420957821237023613 : Nat.Prime 24006815158981540772963420957821237023613 :=
  certify 24006815158981540772963420957821237023613 2 135 [(2,2),(3,1),(2000567929915128397746951746485103085301,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p2000567929915128397746951746485103085301, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555545555555559 : Nat.Prime 55555555555555555555555555555545555555559 :=
  certify 55555555555555555555555555555545555555559 6 136 [(2,1),(3,6),(359,1),(2131,1),(973051,1),(3109549,1),(16461108009088716881,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 359 (by decide +kernel), small_prime 2131 (by decide +kernel), p973051, p3109549, p16461108009088716881, trivial⟩ (by decide +kernel)

private theorem p55888009486130351005000357969264656478861 : Nat.Prime 55888009486130351005000357969264656478861 :=
  certify 55888009486130351005000357969264656478861 2 136 [(2,2),(3,3),(5,1),(7,1),(13,1),(47,1),(8287,1),(151241,1),(1249427,1),(48115993,1),(321157754741,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 8287 (by decide +kernel), p151241, p1249427, p48115993, p321157754741, trivial⟩ (by decide +kernel)

private theorem p65949058516821864770429609988652143072139 : Nat.Prime 65949058516821864770429609988652143072139 :=
  certify 65949058516821864770429609988652143072139 2 136 [(2,1),(3,5),(7,1),(23,1),(145213,1),(163317239,1),(35539304765308829013829,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 23 (by decide +kernel), p145213, p163317239, p35539304765308829013829, trivial⟩ (by decide +kernel)

private theorem p88467017483379160747058579424799190963977 : Nat.Prime 88467017483379160747058579424799190963977 :=
  certify 88467017483379160747058579424799190963977 7 137 [(2,3),(3,1),(11,1),(233,1),(1438207463314136440809249893107022873,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 233 (by decide +kernel), p1438207463314136440809249893107022873, trivial⟩ (by decide +kernel)

private theorem p555555555555055555555555555555555555555553 : Nat.Prime 555555555555055555555555555555555555555553 :=
  certify 555555555555055555555555555555555555555553 6 139 [(2,5),(7,1),(2339,1),(2473,1),(170327,1),(2517338634947544366076166117,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 2339 (by decide +kernel), small_prime 2473 (by decide +kernel), p170327, p2517338634947544366076166117, trivial⟩ (by decide +kernel)

private theorem p607521264150758157785499889193406691352983 : Nat.Prime 607521264150758157785499889193406691352983 :=
  certify 607521264150758157785499889193406691352983 3 139 [(2,1),(3,2),(7,1),(24691523,1),(195273387329320538433018852739559,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), p24691523, p195273387329320538433018852739559, trivial⟩ (by decide +kernel)

private theorem p3105205607136419579587095759259740811908667 : Nat.Prime 3105205607136419579587095759259740811908667 :=
  certify 3105205607136419579587095759259740811908667 2 142 [(2,1),(3,1),(179,1),(2891252893050669999615545399683185113509,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 179 (by decide +kernel), p2891252893050669999615545399683185113509, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555554553 : Nat.Prime 5555555555555555555555555555555555555554553 :=
  certify 5555555555555555555555555555555555555554553 3 142 [(2,3),(157,1),(5581,1),(78007,1),(10159966053655760660520338999201,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 157 (by decide +kernel), small_prime 5581 (by decide +kernel), p78007, p10159966053655760660520338999201, trivial⟩ (by decide +kernel)

private theorem p7064176713365031924811835747666547390749287 : Nat.Prime 7064176713365031924811835747666547390749287 :=
  certify 7064176713365031924811835747666547390749287 5 143 [(2,1),(3,1),(13,2),(2819,1),(2471317382597880095411957234288092771,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 2819 (by decide +kernel), p2471317382597880095411957234288092771, trivial⟩ (by decide +kernel)

private theorem p7132750850074113560982780084366747674744621 : Nat.Prime 7132750850074113560982780084366747674744621 :=
  certify 7132750850074113560982780084366747674744621 2 143 [(2,2),(5,1),(397,1),(18287,1),(229247,1),(9547129,1),(22444897946176651312883,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 397 (by decide +kernel), small_prime 18287 (by decide +kernel), p229247, p9547129, p22444897946176651312883, trivial⟩ (by decide +kernel)

private theorem p18631233642818517477522574555558444871452003 : Nat.Prime 18631233642818517477522574555558444871452003 :=
  certify 18631233642818517477522574555558444871452003 3 144 [(2,1),(3,1),(3105205607136419579587095759259740811908667,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p3105205607136419579587095759259740811908667, trivial⟩ (by decide +kernel)

private theorem p24734584619750461749656272033691607573115837 : Nat.Prime 24734584619750461749656272033691607573115837 :=
  certify 24734584619750461749656272033691607573115837 5 145 [(2,2),(3,2),(11,1),(14265539,1),(4378458624808857599453138882324119,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), p14265539, p4378458624808857599453138882324119, trivial⟩ (by decide +kernel)

private theorem p51902234470824037336594196220383240445646693 : Nat.Prime 51902234470824037336594196220383240445646693 :=
  certify 51902234470824037336594196220383240445646693 2 146 [(2,2),(3,1),(13,1),(587,1),(8209,1),(1088836666581179,1),(63411841105219062551,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 587 (by decide +kernel), small_prime 8209 (by decide +kernel), p1088836666581179, p63411841105219062551, trivial⟩ (by decide +kernel)

private theorem p55555555555555455555555555555555555555555551 : Nat.Prime 55555555555555455555555555555555555555555551 :=
  certify 55555555555555455555555555555555555555555551 7 146 [(2,1),(5,2),(4495237,1),(247175201465708951744059570409994203,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p4495237, p247175201465708951744059570409994203, trivial⟩ (by decide +kernel)

private theorem p87050541424215212108357550287077701935643191 : Nat.Prime 87050541424215212108357550287077701935643191 :=
  certify 87050541424215212108357550287077701935643191 7 146 [(2,1),(5,1),(17,1),(5849,1),(67763,1),(1741775149,1),(46917047027,1),(15809769912907,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 5849 (by decide +kernel), p67763, p1741775149, p46917047027, p15809769912907, trivial⟩ (by decide +kernel)

private theorem p382875762184020057899138232423661621664748017 : Nat.Prime 382875762184020057899138232423661621664748017 :=
  certify 382875762184020057899138232423661621664748017 3 149 [(2,4),(53,1),(37563233,1),(12019850275873738084247162707916899,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 53 (by decide +kernel), p37563233, p12019850275873738084247162707916899, trivial⟩ (by decide +kernel)

private theorem p436356500602553759337161537091090775121991781 : Nat.Prime 436356500602553759337161537091090775121991781 :=
  certify 436356500602553759337161537091090775121991781 6 149 [(2,2),(3,1),(5,1),(17,1),(439,1),(2444083,1),(398713378183806120676031655306347,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 439 (by decide +kernel), p2444083, p398713378183806120676031655306347, trivial⟩ (by decide +kernel)

private theorem p555555555555555555055555555555555555555555553 : Nat.Prime 555555555555555555055555555555555555555555553 :=
  certify 555555555555555555055555555555555555555555553 3 149 [(2,5),(13,1),(7537,1),(177188547893072239469755474133874027731,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 7537 (by decide +kernel), p177188547893072239469755474133874027731, trivial⟩ (by decide +kernel)

private theorem p672106924116316478501051097019694536583006951 : Nat.Prime 672106924116316478501051097019694536583006951 :=
  certify 672106924116316478501051097019694536583006951 13 149 [(2,1),(5,2),(2207,1),(6090683499015101753521079266150380938677,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 2207 (by decide +kernel), p6090683499015101753521079266150380938677, trivial⟩ (by decide +kernel)

private theorem p843823022644512950233654370530282382356923827 : Nat.Prime 843823022644512950233654370530282382356923827 :=
  certify 843823022644512950233654370530282382356923827 2 150 [(2,1),(4013,1),(43543,1),(2414537014642336590890180285596174507,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 4013 (by decide +kernel), p43543, p2414537014642336590890180285596174507, trivial⟩ (by decide +kernel)

private theorem p1003145473482515670365060471824072909073814779 : Nat.Prime 1003145473482515670365060471824072909073814779 :=
  certify 1003145473482515670365060471824072909073814779 6 150 [(2,1),(7,1),(11,1),(367,1),(2953,1),(394729,1),(15227010646631455349323092520783,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 367 (by decide +kernel), small_prime 2953 (by decide +kernel), p394729, p15227010646631455349323092520783, trivial⟩ (by decide +kernel)

private theorem p1178542569784721799626320261661360167963209397 : Nat.Prime 1178542569784721799626320261661360167963209397 :=
  certify 1178542569784721799626320261661360167963209397 2 150 [(2,2),(3,1),(4091,1),(24006815158981540772963420957821237023613,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 4091 (by decide +kernel), p24006815158981540772963420957821237023613, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555355551 : Nat.Prime 5555555555555555555555555555555555555555355551 :=
  certify 5555555555555555555555555555555555555555355551 7 152 [(2,1),(5,2),(59,1),(61,1),(67,1),(421,1),(2069,1),(20161,1),(26238933876107619929137248203,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 61 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 421 (by decide +kernel), small_prime 2069 (by decide +kernel), small_prime 20161 (by decide +kernel), p26238933876107619929137248203, trivial⟩ (by decide +kernel)

private theorem p8825346390080310652193098579119230429794369429 : Nat.Prime 8825346390080310652193098579119230429794369429 :=
  certify 8825346390080310652193098579119230429794369429 2 153 [(2,2),(3,2),(53,1),(241,1),(593,1),(277603,1),(116588978914581360035157988058819,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 241 (by decide +kernel), small_prime 593 (by decide +kernel), p277603, p116588978914581360035157988058819, trivial⟩ (by decide +kernel)

private theorem p11025993713388306336757726137696433928361655381 : Nat.Prime 11025993713388306336757726137696433928361655381 :=
  certify 11025993713388306336757726137696433928361655381 2 153 [(2,2),(3,1),(5,1),(3229,1),(82021,1),(693862449942732926586083032794403147,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 3229 (by decide +kernel), p82021, p693862449942732926586083032794403147, trivial⟩ (by decide +kernel)

private theorem p23302047821123244326422515446384589047152222907 : Nat.Prime 23302047821123244326422515446384589047152222907 :=
  certify 23302047821123244326422515446384589047152222907 5 155 [(2,1),(17,1),(433,1),(1613,1),(745601,1),(1623437,1),(114135017,1),(7102840771170169549,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 433 (by decide +kernel), small_prime 1613 (by decide +kernel), p745601, p1623437, p114135017, p7102840771170169549, trivial⟩ (by decide +kernel)

private theorem p34448802091369903811649976015200932275774383473 : Nat.Prime 34448802091369903811649976015200932275774383473 :=
  certify 34448802091369903811649976015200932275774383473 5 155 [(2,4),(7,1),(97,1),(371341,1),(8539087523369730673210480845962093653,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 97 (by decide +kernel), p371341, p8539087523369730673210480845962093653, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555155555555555555555557 : Nat.Prime 55555555555555555555555555155555555555555555557 :=
  certify 55555555555555555555555555155555555555555555557 2 156 [(2,2),(67,1),(2273,1),(21252403,1),(4291263893232059553998580266094593,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 67 (by decide +kernel), small_prime 2273 (by decide +kernel), p21252403, p4291263893232059553998580266094593, trivial⟩ (by decide +kernel)

private theorem p71822102522150747845523730473309449372650456727 : Nat.Prime 71822102522150747845523730473309449372650456727 :=
  certify 71822102522150747845523730473309449372650456727 3 156 [(2,1),(3,2),(1061,1),(99497,1),(506440901,1),(5626882297,1),(13263667792855464043,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 1061 (by decide +kernel), p99497, p506440901, p5626882297, p13263667792855464043, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555555555555555555505553 : Nat.Prime 555555555555555555555555555555555555555555505553 :=
  certify 555555555555555555555555555555555555555555505553 3 159 [(2,4),(109,1),(13711,1),(23233352596570638201980879359720028064403,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 13711 (by decide +kernel), p23233352596570638201980879359720028064403, trivial⟩ (by decide +kernel)

private theorem p792021888150354369357619421275184110615482381961 : Nat.Prime 792021888150354369357619421275184110615482381961 :=
  certify 792021888150354369357619421275184110615482381961 7 160 [(2,3),(3,1),(5,1),(19,1),(23,1),(113,1),(293,1),(599,1),(761555597512501373749791867727518049,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 113 (by decide +kernel), small_prime 293 (by decide +kernel), small_prime 599 (by decide +kernel), p761555597512501373749791867727518049, trivial⟩ (by decide +kernel)

private theorem p2066928125482194228698998560912055936546463008381 : Nat.Prime 2066928125482194228698998560912055936546463008381 :=
  certify 2066928125482194228698998560912055936546463008381 2 161 [(2,2),(3,1),(5,1),(34448802091369903811649976015200932275774383473,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p34448802091369903811649976015200932275774383473, trivial⟩ (by decide +kernel)

private theorem p5555555555525555555555555555555555555555555555557 : Nat.Prime 5555555555525555555555555555555555555555555555557 :=
  certify 5555555555525555555555555555555555555555555555557 5 162 [(2,2),(3,4),(877,1),(1051,1),(18602879600948081918325015531953442266647,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 877 (by decide +kernel), small_prime 1051 (by decide +kernel), p18602879600948081918325015531953442266647, trivial⟩ (by decide +kernel)

private theorem p16956302862692952201429043062116003879084566143503 : Nat.Prime 16956302862692952201429043062116003879084566143503 :=
  certify 16956302862692952201429043062116003879084566143503 5 164 [(2,1),(37,2),(108203,1),(124753,1),(2509907,1),(182788888205049491945292266783,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 37 (by decide +kernel), p108203, p124753, p2509907, p182788888205049491945292266783, trivial⟩ (by decide +kernel)

private theorem p28413644208946143371212059203337559385635104164381 : Nat.Prime 28413644208946143371212059203337559385635104164381 :=
  certify 28413644208946143371212059203337559385635104164381 14 165 [(2,2),(5,1),(17,2),(19,1),(43,1),(163,1),(701,1),(128257,1),(770927,1),(29517199,1),(18042717278771662541,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 163 (by decide +kernel), small_prime 701 (by decide +kernel), p128257, p770927, p29517199, p18042717278771662541, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555554555559 : Nat.Prime 55555555555555555555555555555555555555555554555559 :=
  certify 55555555555555555555555555555555555555555554555559 3 166 [(2,1),(3,4),(48079,1),(7132750850074113560982780084366747674744621,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p48079, p7132750850074113560982780084366747674744621, trivial⟩ (by decide +kernel)

private theorem p124188085337422993937553576207262949798424650474261 : Nat.Prime 124188085337422993937553576207262949798424650474261 :=
  certify 124188085337422993937553576207262949798424650474261 2 167 [(2,2),(5,1),(11,1),(41,1),(1949,1),(7064176713365031924811835747666547390749287,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 1949 (by decide +kernel), p7064176713365031924811835747666547390749287, trivial⟩ (by decide +kernel)

private theorem p167887644384385174263295389706856811596151080493739 : Nat.Prime 167887644384385174263295389706856811596151080493739 :=
  certify 167887644384385174263295389706856811596151080493739 3 167 [(2,1),(3,3),(7,2),(17,1),(59,1),(72271033979,1),(875313636801138592158915934708519,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 59 (by decide +kernel), p72271033979, p875313636801138592158915934708519, trivial⟩ (by decide +kernel)

private theorem p180004877984996204473690440764629100417753520544793 : Nat.Prime 180004877984996204473690440764629100417753520544793 :=
  certify 180004877984996204473690440764629100417753520544793 3 167 [(2,3),(7,1),(127,2),(643,1),(108287,1),(2862210102822448534410479535530999113,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 127 (by decide +kernel), small_prime 643 (by decide +kernel), p108287, p2862210102822448534410479535530999113, trivial⟩ (by decide +kernel)

private theorem p201083370406278097104789155598317283165906720600643 : Nat.Prime 201083370406278097104789155598317283165906720600643 :=
  certify 201083370406278097104789155598317283165906720600643 2 168 [(2,1),(3,2),(953,1),(31391,1),(1562131,1),(239049669915400482915731211857323813,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 953 (by decide +kernel), small_prime 31391 (by decide +kernel), p1562131, p239049669915400482915731211857323813, trivial⟩ (by decide +kernel)

private theorem p229053865986817003792307789942461850550998585309789 : Nat.Prime 229053865986817003792307789942461850550998585309789 :=
  certify 229053865986817003792307789942461850550998585309789 2 168 [(2,2),(7,1),(127,1),(151,1),(99793,1),(5282658458789,1),(809182189041614960598375749,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 127 (by decide +kernel), small_prime 151 (by decide +kernel), p99793, p5282658458789, p809182189041614960598375749, trivial⟩ (by decide +kernel)

private theorem p555555555255555555555555555555555555555555555555551 : Nat.Prime 555555555255555555555555555555555555555555555555551 :=
  certify 555555555255555555555555555555555555555555555555551 7 169 [(2,1),(5,2),(1259,1),(8825346390080310652193098579119230429794369429,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 1259 (by decide +kernel), p8825346390080310652193098579119230429794369429, trivial⟩ (by decide +kernel)

private theorem p632277135215066655401024076749310317482313231449469 : Nat.Prime 632277135215066655401024076749310317482313231449469 :=
  certify 632277135215066655401024076749310317482313231449469 2 169 [(2,2),(11,1),(29,1),(43,1),(206191,1),(55888009486130351005000357969264656478861,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 43 (by decide +kernel), p206191, p55888009486130351005000357969264656478861, trivial⟩ (by decide +kernel)

private theorem p1005525800538197135071139189567430717518650642022069 : Nat.Prime 1005525800538197135071139189567430717518650642022069 :=
  certify 1005525800538197135071139189567430717518650642022069 2 170 [(2,2),(11,1),(613,1),(299903,1),(2367671,1),(3850420669,1),(11957897923,1),(1140288858172949,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 613 (by decide +kernel), p299903, p2367671, p3850420669, p11957897923, p1140288858172949, trivial⟩ (by decide +kernel)

private theorem p3057275496963852790248101055634337175145385955872291 : Nat.Prime 3057275496963852790248101055634337175145385955872291 :=
  certify 3057275496963852790248101055634337175145385955872291 2 172 [(2,1),(5,1),(7,1),(31,1),(2427076481,1),(580485505308171224860833600862150920677,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 31 (by decide +kernel), p2427076481, p580485505308171224860833600862150920677, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555525555555555555555555555555555557 : Nat.Prime 5555555555555555555525555555555555555555555555555557 :=
  certify 5555555555555555555525555555555555555555555555555557 2 172 [(2,2),(3,1),(16871,1),(75758051,1),(1079671841,1),(335494075667271297408060794983,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 16871 (by decide +kernel), p75758051, p1079671841, p335494075667271297408060794983, trivial⟩ (by decide +kernel)

private theorem p8258189935736403917868971291124370805056769622873031 : Nat.Prime 8258189935736403917868971291124370805056769622873031 :=
  certify 8258189935736403917868971291124370805056769622873031 6 173 [(2,1),(3,2),(5,1),(3709691,1),(24734584619750461749656272033691607573115837,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p3709691, p24734584619750461749656272033691607573115837, trivial⟩ (by decide +kernel)

private theorem p41590639276618969584964061068368682716642482568078281 : Nat.Prime 41590639276618969584964061068368682716642482568078281 :=
  certify 41590639276618969584964061068368682716642482568078281 3 175 [(2,3),(5,1),(11,1),(17,1),(43,1),(227,1),(238151,1),(32923721,1),(72650459079816502803678513628481,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 227 (by decide +kernel), p238151, p32923721, p72650459079816502803678513628481, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555515555555551 : Nat.Prime 55555555555555555555555555555555555555555515555555551 :=
  certify 55555555555555555555555555555555555555555515555555551 7 176 [(2,1),(5,2),(4799,1),(44771,1),(277296949,1),(18649399595852538945214075453014791,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 4799 (by decide +kernel), p44771, p277296949, p18649399595852538945214075453014791, trivial⟩ (by decide +kernel)

private theorem p58793365645998304149564050531433912220029697559374513 : Nat.Prime 58793365645998304149564050531433912220029697559374513 :=
  certify 58793365645998304149564050531433912220029697559374513 5 176 [(2,4),(3,1),(7,1),(137,1),(347,1),(859,1),(9049,1),(7336948360409,1),(64540122957768599298107087,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 137 (by decide +kernel), small_prime 347 (by decide +kernel), small_prime 859 (by decide +kernel), small_prime 9049 (by decide +kernel), p7336948360409, p64540122957768599298107087, trivial⟩ (by decide +kernel)

private theorem p206876040607056231306107497900088334648110081350384699 : Nat.Prime 206876040607056231306107497900088334648110081350384699 :=
  certify 206876040607056231306107497900088334648110081350384699 2 178 [(2,1),(3,1),(281,1),(69467,1),(125201,1),(41376501317,1),(340967133678247814071719910337,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 281 (by decide +kernel), p69467, p125201, p41376501317, p340967133678247814071719910337, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555553555555555555555555555559 : Nat.Prime 555555555555555555555555555553555555555555555555555559 :=
  certify 555555555555555555555555555553555555555555555555555559 7 179 [(2,1),(17,1),(19,1),(31,1),(23539,1),(1178542569784721799626320261661360167963209397,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 31 (by decide +kernel), small_prime 23539 (by decide +kernel), p1178542569784721799626320261661360167963209397, trivial⟩ (by decide +kernel)

private theorem p1932118231679626939680458538632596972963890712078552639 : Nat.Prime 1932118231679626939680458538632596972963890712078552639 :=
  certify 1932118231679626939680458538632596972963890712078552639 3 181 [(2,1),(3,1),(2593,1),(124188085337422993937553576207262949798424650474261,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2593 (by decide +kernel), p124188085337422993937553576207262949798424650474261, trivial⟩ (by decide +kernel)

private theorem p3552339396903557047099951424881889852909040363442605731 : Nat.Prime 3552339396903557047099951424881889852909040363442605731 :=
  certify 3552339396903557047099951424881889852909040363442605731 2 182 [(2,1),(5,1),(230281427,1),(5986998912359,1),(15733375402781,1),(16376626941167620781,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p230281427, p5986998912359, p15733375402781, p16376626941167620781, trivial⟩ (by decide +kernel)

private theorem p5505555555555555555555555555555555555555555555555555557 : Nat.Prime 5505555555555555555555555555555555555555555555555555557 :=
  certify 5505555555555555555555555555555555555555555555555555557 2 182 [(2,2),(7,2),(47,1),(3413,1),(15637201,1),(148258189,1),(75532389215027603939467577773159,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 47 (by decide +kernel), small_prime 3413 (by decide +kernel), p15637201, p148258189, p75532389215027603939467577773159, trivial⟩ (by decide +kernel)

private theorem p8665668056881178486960685614686137789649453749289510363 : Nat.Prime 8665668056881178486960685614686137789649453749289510363 :=
  certify 8665668056881178486960685614686137789649453749289510363 2 183 [(2,1),(3,1),(21081418817,1),(523739605307,1),(130808373578343473388407334214333,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p21081418817, p523739605307, p130808373578343473388407334214333, trivial⟩ (by decide +kernel)

private theorem p55555555555555551555555555555555555555555555555555555553 : Nat.Prime 55555555555555551555555555555555555555555555555555555553 :=
  certify 55555555555555551555555555555555555555555555555555555553 11 186 [(2,5),(3,1),(7,1),(1258469,1),(1960669,1),(2858641,1),(19781981,1),(78462551,1),(7551262974359354161,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), p1258469, p1960669, p2858641, p19781981, p78462551, p7551262974359354161, trivial⟩ (by decide +kernel)

private theorem p81344574040710082082260798266630872632367492456387580061 : Nat.Prime 81344574040710082082260798266630872632367492456387580061 :=
  certify 81344574040710082082260798266630872632367492456387580061 2 186 [(2,2),(3,2),(5,1),(59,1),(229,1),(33343,1),(1003145473482515670365060471824072909073814779,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 229 (by decide +kernel), small_prime 33343 (by decide +kernel), p1003145473482515670365060471824072909073814779, trivial⟩ (by decide +kernel)

private theorem p140261955531584124825540883576259890891418635155560825923 : Nat.Prime 140261955531584124825540883576259890891418635155560825923 :=
  certify 140261955531584124825540883576259890891418635155560825923 2 187 [(2,1),(3,1),(113,1),(206876040607056231306107497900088334648110081350384699,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 113 (by decide +kernel), p206876040607056231306107497900088334648110081350384699, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555255555555555555555555555555555557 : Nat.Prime 555555555555555555555555255555555555555555555555555555557 :=
  certify 555555555555555555555555255555555555555555555555555555557 2 189 [(2,2),(349,1),(6211,1),(1342067,1),(169363963,1),(281893682078951089418569483160659631,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 349 (by decide +kernel), small_prime 6211 (by decide +kernel), p1342067, p169363963, p281893682078951089418569483160659631, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555555555555555554553 : Nat.Prime 5555555555555555555555555555555555555555555555555555554553 :=
  certify 5555555555555555555555555555555555555555555555555555554553 3 192 [(2,3),(59,1),(70571,1),(356077,1),(44982563,1),(10412885804150466887036639097123484321,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 59 (by decide +kernel), p70571, p356077, p44982563, p10412885804150466887036639097123484321, trivial⟩ (by decide +kernel)

private theorem p10146006066161615038535605565311398551007884128959202607071 : Nat.Prime 10146006066161615038535605565311398551007884128959202607071 :=
  certify 10146006066161615038535605565311398551007884128959202607071 7 193 [(2,1),(3,1),(5,1),(7,1),(5722891,1),(15247274591,1),(553691844845796296333849631358311501307,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), p5722891, p15247274591, p553691844845796296333849631358311501307, trivial⟩ (by decide +kernel)

private theorem p15508230796520453437217757618068346196666299215148416935801 : Nat.Prime 15508230796520453437217757618068346196666299215148416935801 :=
  certify 15508230796520453437217757618068346196666299215148416935801 14 194 [(2,3),(3,3),(5,2),(11,1),(13,1),(17,1),(41,1),(419,1),(3691,1),(18631233642818517477522574555558444871452003,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 41 (by decide +kernel), small_prime 419 (by decide +kernel), small_prime 3691 (by decide +kernel), p18631233642818517477522574555558444871452003, trivial⟩ (by decide +kernel)

private theorem p46296296296296296287962962962962962962962962962962962962963 : Nat.Prime 46296296296296296287962962962962962962962962962962962962963 :=
  certify 46296296296296296287962962962962962962962962962962962962963 3 195 [(2,1),(3,2),(17,1),(19,1),(37,1),(109,1),(331,1),(541,1),(11025993713388306336757726137696433928361655381,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 331 (by decide +kernel), small_prime 541 (by decide +kernel), p11025993713388306336757726137696433928361655381, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555055555555555555555555555555555555557 : Nat.Prime 55555555555555555555555055555555555555555555555555555555557 :=
  certify 55555555555555555555555055555555555555555555555555555555557 5 196 [(2,2),(3,1),(7,1),(11,2),(13,1),(37,1),(101,1),(179,1),(251,1),(9901,1),(368287,1),(686758725892240274737763902417844483,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 101 (by decide +kernel), small_prime 179 (by decide +kernel), small_prime 251 (by decide +kernel), small_prime 9901 (by decide +kernel), p368287, p686758725892240274737763902417844483, trivial⟩ (by decide +kernel)

private theorem p140172239754786550283987342958995575734401320744199387216129 : Nat.Prime 140172239754786550283987342958995575734401320744199387216129 :=
  certify 140172239754786550283987342958995575734401320744199387216129 3 197 [(2,8),(7147759,1),(222577867,1),(2344066973,1),(146825048985414510338775769945577,1)]
    ⟨small_prime 2 (by decide +kernel), p7147759, p222577867, p2344066973, p146825048985414510338775769945577, trivial⟩ (by decide +kernel)

private theorem p555555555555555555455555555555555555555555555555555555555557 : Nat.Prime 555555555555555555455555555555555555555555555555555555555557 :=
  certify 555555555555555555455555555555555555555555555555555555555557 2 199 [(2,2),(3,1),(46296296296296296287962962962962962962962962962962962962963,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p46296296296296296287962962962962962962962962962962962962963, trivial⟩ (by decide +kernel)

private theorem p1195243632457614248074256519823165700682571921511512601823521 : Nat.Prime 1195243632457614248074256519823165700682571921511512601823521 :=
  certify 1195243632457614248074256519823165700682571921511512601823521 7 200 [(2,5),(3,1),(5,1),(179,1),(735157,1),(897781,1),(12352981,1),(1706239100134745902624308786407102353,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 179 (by decide +kernel), p735157, p897781, p12352981, p1706239100134745902624308786407102353, trivial⟩ (by decide +kernel)

private theorem p1606974093952793275106613017131058091255731864243323764155773 : Nat.Prime 1606974093952793275106613017131058091255731864243323764155773 :=
  certify 1606974093952793275106613017131058091255731864243323764155773 5 201 [(2,2),(3,1),(11,1),(38197,1),(168851,1),(120714571,1),(15636601105728684543307359796765917420083,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 38197 (by decide +kernel), p168851, p120714571, p15636601105728684543307359796765917420083, trivial⟩ (by decide +kernel)

private theorem p2926360956641062368095226359644222568512019728537345538686601 : Nat.Prime 2926360956641062368095226359644222568512019728537345538686601 :=
  certify 2926360956641062368095226359644222568512019728537345538686601 3 201 [(2,3),(5,2),(673,1),(14338609,1),(17508619,1),(456048709,1),(44306274615613,1),(4285953490487875403,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 673 (by decide +kernel), p14338609, p17508619, p456048709, p44306274615613, p4285953490487875403, trivial⟩ (by decide +kernel)

private theorem p3722675832769908653650757658737932267838985398287106500183543 : Nat.Prime 3722675832769908653650757658737932267838985398287106500183543 :=
  certify 3722675832769908653650757658737932267838985398287106500183543 5 202 [(2,1),(3,2),(13,1),(9649,1),(58027,1),(28413644208946143371212059203337559385635104164381,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 9649 (by decide +kernel), p58027, p28413644208946143371212059203337559385635104164381, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555255555555555555555555555555555557 : Nat.Prime 5555555555555555555555555555255555555555555555555555555555557 :=
  certify 5555555555555555555555555555255555555555555555555555555555557 2 202 [(2,2),(3,1),(7,1),(73,1),(2011,1),(804983,1),(6326233,1),(88467017483379160747058579424799190963977,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 73 (by decide +kernel), small_prime 2011 (by decide +kernel), p804983, p6326233, p88467017483379160747058579424799190963977, trivial⟩ (by decide +kernel)

private theorem p13920320322773735832870850835607238811982817024932025976901413 : Nat.Prime 13920320322773735832870850835607238811982817024932025976901413 :=
  certify 13920320322773735832870850835607238811982817024932025976901413 2 204 [(2,2),(7,3),(10146006066161615038535605565311398551007884128959202607071,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), p10146006066161615038535605565311398551007884128959202607071, trivial⟩ (by decide +kernel)

private theorem p15147463924362107319970755335462734377992188155800991784256959 : Nat.Prime 15147463924362107319970755335462734377992188155800991784256959 :=
  certify 15147463924362107319970755335462734377992188155800991784256959 6 204 [(2,1),(3,1),(751,1),(15667,1),(13371150833,1),(112941289459,1),(142082753956286078580669950893907,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 751 (by decide +kernel), small_prime 15667 (by decide +kernel), p13371150833, p112941289459, p142082753956286078580669950893907, trivial⟩ (by decide +kernel)

private theorem p23477995577394331277256156728247422203901879256305509112825093 : Nat.Prime 23477995577394331277256156728247422203901879256305509112825093 :=
  certify 23477995577394331277256156728247422203901879256305509112825093 2 204 [(2,2),(13,1),(2137,1),(9066904919,1),(23302047821123244326422515446384589047152222907,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 2137 (by decide +kernel), p9066904919, p23302047821123244326422515446384589047152222907, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555555550555555555555557 : Nat.Prime 55555555555555555555555555555555555555555555550555555555555557 :=
  certify 55555555555555555555555555555555555555555555550555555555555557 2 206 [(2,2),(3,6),(857,1),(2719,1),(3919,1),(5449,1),(382875762184020057899138232423661621664748017,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 857 (by decide +kernel), small_prime 2719 (by decide +kernel), small_prime 3919 (by decide +kernel), small_prime 5449 (by decide +kernel), p382875762184020057899138232423661621664748017, trivial⟩ (by decide +kernel)

private theorem p65219353341965527308448224659431179670304988843293308534551691 : Nat.Prime 65219353341965527308448224659431179670304988843293308534551691 :=
  certify 65219353341965527308448224659431179670304988843293308534551691 10 206 [(2,1),(3,2),(5,1),(9687361,1),(16612607107,1),(49729842131,1),(90546907119163697202896878838593,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p9687361, p16612607107, p49729842131, p90546907119163697202896878838593, trivial⟩ (by decide +kernel)

private theorem p555555555555555555552555555555555555555555555555555555555555557 : Nat.Prime 555555555555555555552555555555555555555555555555555555555555557 :=
  certify 555555555555555555552555555555555555555555555555555555555555557 2 209 [(2,2),(7,1),(29,1),(1543,1),(1543067,1),(1726931,1),(1724137931,1),(96510321875434899637468626907116343,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 1543 (by decide +kernel), p1543067, p1726931, p1724137931, p96510321875434899637468626907116343, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555555555555555555555525551 : Nat.Prime 5555555555555555555555555555555555555555555555555555555555525551 :=
  certify 5555555555555555555555555555555555555555555555555555555555525551 3 212 [(2,1),(3,1),(5,2),(17,2),(353,1),(2016877,1),(180004877984996204473690440764629100417753520544793,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 353 (by decide +kernel), p2016877, p180004877984996204473690440764629100417753520544793, trivial⟩ (by decide +kernel)

private theorem p14088788065811783396460072315522146970284718366148358685553061407 : Nat.Prime 14088788065811783396460072315522146970284718366148358685553061407 :=
  certify 14088788065811783396460072315522146970284718366148358685553061407 3 214 [(2,1),(3,2),(109,1),(761,1),(243550543,1),(91616469645193,1),(422889908450310478114148696132750717,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 109 (by decide +kernel), small_prime 761 (by decide +kernel), p243550543, p91616469645193, p422889908450310478114148696132750717, trivial⟩ (by decide +kernel)

private theorem p20312178686723399394225832589013857537041085931321923901316286053 : Nat.Prime 20312178686723399394225832589013857537041085931321923901316286053 :=
  certify 20312178686723399394225832589013857537041085931321923901316286053 2 214 [(2,2),(3,2),(19,1),(43,1),(577,1),(1877,1),(805109,1),(792021888150354369357619421275184110615482381961,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 577 (by decide +kernel), small_prime 1877 (by decide +kernel), p805109, p792021888150354369357619421275184110615482381961, trivial⟩ (by decide +kernel)

private theorem p32642018915157476535717189300309137116865257653598449493081021811 : Nat.Prime 32642018915157476535717189300309137116865257653598449493081021811 :=
  certify 32642018915157476535717189300309137116865257653598449493081021811 2 215 [(2,1),(5,1),(2634673903,1),(14232417197,1),(87050541424215212108357550287077701935643191,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), p2634673903, p14232417197, p87050541424215212108357550287077701935643191, trivial⟩ (by decide +kernel)

private theorem p55555555555555555515555555555555555555555555555555555555555555551 : Nat.Prime 55555555555555555515555555555555555555555555555555555555555555551 :=
  certify 55555555555555555515555555555555555555555555555555555555555555551 19 216 [(2,1),(5,2),(19,1),(54539,1),(129841,1),(8258189935736403917868971291124370805056769622873031,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 19 (by decide +kernel), p54539, p129841, p8258189935736403917868971291124370805056769622873031, trivial⟩ (by decide +kernel)

private theorem p555555545555555555555555555555555555555555555555555555555555555557 : Nat.Prime 555555545555555555555555555555555555555555555555555555555555555557 :=
  certify 555555545555555555555555555555555555555555555555555555555555555557 5 219 [(2,2),(3,1),(11,1),(97,1),(3877,1),(6761551,1),(2724446029,1),(607521264150758157785499889193406691352983,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 97 (by decide +kernel), small_prime 3877 (by decide +kernel), p6761551, p2724446029, p607521264150758157785499889193406691352983, trivial⟩ (by decide +kernel)

private theorem p698453568397526890461045075886963294465480376818765246095151450819 : Nat.Prime 698453568397526890461045075886963294465480376818765246095151450819 :=
  certify 698453568397526890461045075886963294465480376818765246095151450819 3 219 [(2,1),(3,1),(2671,1),(259593411887,1),(167887644384385174263295389706856811596151080493739,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 2671 (by decide +kernel), p259593411887, p167887644384385174263295389706856811596151080493739, trivial⟩ (by decide +kernel)

private theorem p2222776864713975289138217683072393971767776136781617614161536336999 : Nat.Prime 2222776864713975289138217683072393971767776136781617614161536336999 :=
  certify 2222776864713975289138217683072393971767776136781617614161536336999 13 221 [(2,1),(312860993329,1),(3552339396903557047099951424881889852909040363442605731,1)]
    ⟨small_prime 2 (by decide +kernel), p312860993329, p3552339396903557047099951424881889852909040363442605731, trivial⟩ (by decide +kernel)

private theorem p5555555355555555555555555555555555555555555555555555555555555555557 : Nat.Prime 5555555355555555555555555555555555555555555555555555555555555555557 :=
  certify 5555555355555555555555555555555555555555555555555555555555555555557 2 222 [(2,2),(139,1),(293,1),(130369,1),(126556763,1),(2066928125482194228698998560912055936546463008381,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 139 (by decide +kernel), small_prime 293 (by decide +kernel), p130369, p126556763, p2066928125482194228698998560912055936546463008381, trivial⟩ (by decide +kernel)

private theorem p5875333969419041449716294808652063524933355839091635540019390776681 : Nat.Prime 5875333969419041449716294808652063524933355839091635540019390776681 :=
  certify 5875333969419041449716294808652063524933355839091635540019390776681 14 222 [(2,3),(3,1),(5,1),(17,1),(18503,1),(1758893,1),(202805333,1),(436356500602553759337161537091090775121991781,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 18503 (by decide +kernel), p1758893, p202805333, p436356500602553759337161537091090775121991781, trivial⟩ (by decide +kernel)

private theorem p7469710592937018070700398096492554841075184194049111220285912229909 : Nat.Prime 7469710592937018070700398096492554841075184194049111220285912229909 :=
  certify 7469710592937018070700398096492554841075184194049111220285912229909 6 223 [(2,2),(3,1),(13,1),(23,1),(144479,1),(71658953,1),(201083370406278097104789155598317283165906720600643,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 23 (by decide +kernel), p144479, p71658953, p201083370406278097104789155598317283165906720600643, trivial⟩ (by decide +kernel)

private theorem p37433311947491166839749228436314459910091952595107823390491597015369 : Nat.Prime 37433311947491166839749228436314459910091952595107823390491597015369 :=
  certify 37433311947491166839749228436314459910091952595107823390491597015369 11 225 [(2,3),(3,1),(23,1),(29,1),(159899,1),(23129591,1),(632277135215066655401024076749310317482313231449469,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 29 (by decide +kernel), p159899, p23129591, p632277135215066655401024076749310317482313231449469, trivial⟩ (by decide +kernel)

private theorem p48799694153035325911789479088180764076131335324274901489915017078227 : Nat.Prime 48799694153035325911789479088180764076131335324274901489915017078227 :=
  certify 48799694153035325911789479088180764076131335324274901489915017078227 2 225 [(2,1),(64951,1),(1827195973,1),(3961230167,1),(51902234470824037336594196220383240445646693,1)]
    ⟨small_prime 2 (by decide +kernel), p64951, p1827195973, p3961230167, p51902234470824037336594196220383240445646693, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555555555555555555555555055557 : Nat.Prime 55555555555555555555555555555555555555555555555555555555555555055557 :=
  certify 55555555555555555555555555555555555555555555555555555555555555055557 2 226 [(2,2),(3,1),(37,1),(59,1),(881,1),(2851,1),(64518659,1),(1472335373,1),(4402078103,1),(2019154566161430325982555495711,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 59 (by decide +kernel), small_prime 881 (by decide +kernel), small_prime 2851 (by decide +kernel), p64518659, p1472335373, p4402078103, p2019154566161430325982555495711, trivial⟩ (by decide +kernel)

private theorem p454396082160627924493184785801322038137281417308637451134245324446073 : Nat.Prime 454396082160627924493184785801322038137281417308637451134245324446073 :=
  certify 454396082160627924493184785801322038137281417308637451134245324446073 29 229 [(2,3),(3,1),(23,1),(211,1),(3529,1),(361598659,1),(3057275496963852790248101055634337175145385955872291,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 23 (by decide +kernel), small_prime 211 (by decide +kernel), small_prime 3529 (by decide +kernel), p361598659, p3057275496963852790248101055634337175145385955872291, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555355555555555555555555555555555555555555555555553 : Nat.Prime 555555555555555555555355555555555555555555555555555555555555555555553 :=
  certify 555555555555555555555355555555555555555555555555555555555555555555553 3 229 [(2,5),(61,1),(2030419,1),(140172239754786550283987342958995575734401320744199387216129,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 61 (by decide +kernel), p2030419, p140172239754786550283987342958995575734401320744199387216129, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555553555555555555555555555555555555557 : Nat.Prime 5555555555555555555555555555555555553555555555555555555555555555555557 :=
  certify 5555555555555555555555555555555555553555555555555555555555555555555557 2 232 [(2,2),(7,1),(29,1),(43,1),(133121,1),(1195243632457614248074256519823165700682571921511512601823521,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 43 (by decide +kernel), p133121, p1195243632457614248074256519823165700682571921511512601823521, trivial⟩ (by decide +kernel)

private theorem p6858167971047961913917124144731045383876945267471911295793899302401693 : Nat.Prime 6858167971047961913917124144731045383876945267471911295793899302401693 :=
  certify 6858167971047961913917124144731045383876945267471911295793899302401693 2 232 [(2,2),(3,1),(8762951,1),(65219353341965527308448224659431179670304988843293308534551691,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p8762951, p65219353341965527308448224659431179670304988843293308534551691, trivial⟩ (by decide +kernel)

private theorem p12085991739372095238393244120124953732859648025971461954422605987992763 : Nat.Prime 12085991739372095238393244120124953732859648025971461954422605987992763 :=
  certify 12085991739372095238393244120124953732859648025971461954422605987992763 2 233 [(2,1),(809,1),(7469710592937018070700398096492554841075184194049111220285912229909,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 809 (by decide +kernel), p7469710592937018070700398096492554841075184194049111220285912229909, trivial⟩ (by decide +kernel)

private theorem p15266160817791125004590760817397344862211226284067944035591786568841397 : Nat.Prime 15266160817791125004590760817397344862211226284067944035591786568841397 :=
  certify 15266160817791125004590760817397344862211226284067944035591786568841397 2 234 [(2,2),(23143,1),(69401,1),(102433,1),(7248551,1),(16120536686769061,1),(198524390177686222235058186831361,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 23143 (by decide +kernel), p69401, p102433, p7248551, p16120536686769061, p198524390177686222235058186831361, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555552555555555555555555555555555555555555555559 : Nat.Prime 55555555555555555555555555552555555555555555555555555555555555555555559 :=
  certify 55555555555555555555555555552555555555555555555555555555555555555555559 7 236 [(2,1),(1367543,1),(20312178686723399394225832589013857537041085931321923901316286053,1)]
    ⟨small_prime 2 (by decide +kernel), p1367543, p20312178686723399394225832589013857537041085931321923901316286053, trivial⟩ (by decide +kernel)

private theorem p218818634840786749584548366784238357441373314520204090000093234990291093 : Nat.Prime 218818634840786749584548366784238357441373314520204090000093234990291093 :=
  certify 218818634840786749584548366784238357441373314520204090000093234990291093 2 237 [(2,2),(29,1),(499,1),(593,1),(3967,1),(1606974093952793275106613017131058091255731864243323764155773,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 499 (by decide +kernel), small_prime 593 (by decide +kernel), small_prime 3967 (by decide +kernel), p1606974093952793275106613017131058091255731864243323764155773, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555555555555555555505555555555555555555555555559 : Nat.Prime 555555555555555555555555555555555555555555505555555555555555555555555559 :=
  certify 555555555555555555555555555555555555555555505555555555555555555555555559 13 239 [(2,1),(43,1),(103,1),(4273,1),(1842079,1),(7924237,1),(1005525800538197135071139189567430717518650642022069,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 43 (by decide +kernel), small_prime 103 (by decide +kernel), small_prime 4273 (by decide +kernel), p1842079, p7924237, p1005525800538197135071139189567430717518650642022069, trivial⟩ (by decide +kernel)

private theorem p3751498461596546725595326247650106859642074614879682466393834813743287687 : Nat.Prime 3751498461596546725595326247650106859642074614879682466393834813743287687 :=
  certify 3751498461596546725595326247650106859642074614879682466393834813743287687 3 242 [(2,1),(3,1),(83,1),(1319,1),(410281,1),(13920320322773735832870850835607238811982817024932025976901413,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 83 (by decide +kernel), small_prime 1319 (by decide +kernel), p410281, p13920320322773735832870850835607238811982817024932025976901413, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555515555555555555555555555555555559 : Nat.Prime 5555555555555555555555555555555555555555515555555555555555555555555555559 :=
  certify 5555555555555555555555555555555555555555515555555555555555555555555555559 7 242 [(2,1),(25169,1),(37714091,1),(2926360956641062368095226359644222568512019728537345538686601,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 25169 (by decide +kernel), p37714091, p2926360956641062368095226359644222568512019728537345538686601, trivial⟩ (by decide +kernel)

private theorem p29471949098528692558254875529266775885522234412302322144467581888167907471 : Nat.Prime 29471949098528692558254875529266775885522234412302322144467581888167907471 :=
  certify 29471949098528692558254875529266775885522234412302322144467581888167907471 7 245 [(2,1),(5,1),(17,1),(211,1),(25171,1),(32642018915157476535717189300309137116865257653598449493081021811,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 17 (by decide +kernel), small_prime 211 (by decide +kernel), small_prime 25171 (by decide +kernel), p32642018915157476535717189300309137116865257653598449493081021811, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555555555555525555555555555555555559 : Nat.Prime 55555555555555555555555555555555555555555555555555525555555555555555555559 :=
  certify 55555555555555555555555555555555555555555555555555525555555555555555555559 11 245 [(2,1),(11,1),(10301,1),(1014457,1),(325995581,1),(878473571,1),(843823022644512950233654370530282382356923827,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 10301 (by decide +kernel), p1014457, p325995581, p878473571, p843823022644512950233654370530282382356923827, trivial⟩ (by decide +kernel)

private theorem p288829303080174629411485714445134857389258444595799317542384659286207325917 : Nat.Prime 288829303080174629411485714445134857389258444595799317542384659286207325917 :=
  certify 288829303080174629411485714445134857389258444595799317542384659286207325917 3 248 [(2,2),(7,1),(37,1),(111847,1),(1698127,1),(35293229,1),(41590639276618969584964061068368682716642482568078281,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 37 (by decide +kernel), p111847, p1698127, p35293229, p41590639276618969584964061068368682716642482568078281, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555555555555555555555555555555055555555555555555553 : Nat.Prime 555555555555555555555555555555555555555555555555555555055555555555555555553 :=
  certify 555555555555555555555555555555555555555555555555555555055555555555555555553 3 249 [(2,5),(13,1),(2939,1),(454396082160627924493184785801322038137281417308637451134245324446073,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 2939 (by decide +kernel), p454396082160627924493184785801322038137281417308637451134245324446073, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555552555555555555555555555555555555555555557 : Nat.Prime 5555555555555555555555555555555555552555555555555555555555555555555555555557 :=
  certify 5555555555555555555555555555555555552555555555555555555555555555555555555557 2 252 [(2,2),(3,4),(43,1),(16984509631,1),(23477995577394331277256156728247422203901879256305509112825093,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 43 (by decide +kernel), p16984509631, p23477995577394331277256156728247422203901879256305509112825093, trivial⟩ (by decide +kernel)

private theorem p12883224486299575621192761186503761546927650588647899694876633954783174948581 : Nat.Prime 12883224486299575621192761186503761546927650588647899694876633954783174948581 :=
  certify 12883224486299575621192761186503761546927650588647899694876633954783174948581 2 253 [(2,2),(3,1),(5,1),(107279,1),(129061394017,1),(15508230796520453437217757618068346196666299215148416935801,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p107279, p129061394017, p15508230796520453437217757618068346196666299215148416935801, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555515555555555555555555555555555555555553 : Nat.Prime 55555555555555555555555555555555555555515555555555555555555555555555555555553 :=
  certify 55555555555555555555555555555555555555515555555555555555555555555555555555553 5 255 [(2,5),(3,2),(521,1),(4127,1),(5922743,1),(15147463924362107319970755335462734377992188155800991784256959,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 521 (by decide +kernel), small_prime 4127 (by decide +kernel), p5922743, p15147463924362107319970755335462734377992188155800991784256959, trivial⟩ (by decide +kernel)

private theorem p555555535555555555555555555555555555555555555555555555555555555555555555555553 : Nat.Prime 555555535555555555555555555555555555555555555555555555555555555555555555555553 :=
  certify 555555535555555555555555555555555555555555555555555555555555555555555555555553 3 259 [(2,5),(239,1),(2647,1),(4649,1),(135449,1),(741245359,1),(58793365645998304149564050531433912220029697559374513,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 239 (by decide +kernel), small_prime 2647 (by decide +kernel), small_prime 4649 (by decide +kernel), p135449, p741245359, p58793365645998304149564050531433912220029697559374513, trivial⟩ (by decide +kernel)

private theorem p2236471632854357820552936792644139238080946402512260790376813242579729860259281 : Nat.Prime 2236471632854357820552936792644139238080946402512260790376813242579729860259281 :=
  certify 2236471632854357820552936792644139238080946402512260790376813242579729860259281 3 261 [(2,4),(5,1),(7,1),(19,1),(37,1),(47581,1),(1467769596281,1),(81344574040710082082260798266630872632367492456387580061,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 37 (by decide +kernel), p47581, p1467769596281, p81344574040710082082260798266630872632367492456387580061, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555555555555555555555555555553555555555553 : Nat.Prime 5555555555555555555555555555555555555555555555555555555555555555553555555555553 :=
  certify 5555555555555555555555555555555555555555555555555555555555555555553555555555553 5 262 [(2,5),(3,1),(7,1),(11,1),(13,1),(37,1),(39409,1),(59797,1),(343172083,1),(1932118231679626939680458538632596972963890712078552639,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 39409 (by decide +kernel), p59797, p343172083, p1932118231679626939680458538632596972963890712078552639, trivial⟩ (by decide +kernel)

private theorem p42721897535800950134770497966437677295874773573943060254964284493660070405687139 : Nat.Prime 42721897535800950134770497966437677295874773573943060254964284493660070405687139 :=
  certify 42721897535800950134770497966437677295874773573943060254964284493660070405687139 2 265 [(2,1),(13,1),(5689,1),(288829303080174629411485714445134857389258444595799317542384659286207325917,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 13 (by decide +kernel), small_prime 5689 (by decide +kernel), p288829303080174629411485714445134857389258444595799317542384659286207325917, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555550555555555555555555555555555555555555555555555551 : Nat.Prime 55555555555555555555555555555550555555555555555555555555555555555555555555555551 :=
  certify 55555555555555555555555555555550555555555555555555555555555555555555555555555551 3 265 [(2,1),(3,1),(5,2),(359,1),(85361,1),(12085991739372095238393244120124953732859648025971461954422605987992763,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 359 (by decide +kernel), p85361, p12085991739372095238393244120124953732859648025971461954422605987992763, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555555555555555555555555555555555255555555555555555555553 : Nat.Prime 555555555555555555555555555555555555555555555555555555555255555555555555555555553 :=
  certify 555555555555555555555555555555555555555555555555555555555255555555555555555555553 5 269 [(2,5),(3,1),(1796995531,1),(129974239651,1),(344979957851,1),(71822102522150747845523730473309449372650456727,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p1796995531, p129974239651, p344979957851, p71822102522150747845523730473309449372650456727, trivial⟩ (by decide +kernel)

private theorem p5555555555555555552555555555555555555555555555555555555555555555555555555555555551 : Nat.Prime 5555555555555555552555555555555555555555555555555555555555555555555555555555555551 :=
  certify 5555555555555555552555555555555555555555555555555555555555555555555555555555555551 21 272 [(2,1),(3,1),(5,2),(29,1),(1213,1),(370603,1),(20254830675749,1),(140261955531584124825540883576259890891418635155560825923,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 29 (by decide +kernel), small_prime 1213 (by decide +kernel), p370603, p20254830675749, p140261955531584124825540883576259890891418635155560825923, trivial⟩ (by decide +kernel)

private theorem p9046883665218260591865223145909044441006628651661505419535659648995750678742446983 : Nat.Prime 9046883665218260591865223145909044441006628651661505419535659648995750678742446983 :=
  certify 9046883665218260591865223145909044441006628651661505419535659648995750678742446983 3 273 [(2,1),(3,1),(117037,1),(12883224486299575621192761186503761546927650588647899694876633954783174948581,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p117037, p12883224486299575621192761186503761546927650588647899694876633954783174948581, trivial⟩ (by decide +kernel)

private theorem p55555554555555555555555555555555555555555555555555555555555555555555555555555555553 : Nat.Prime 55555554555555555555555555555555555555555555555555555555555555555555555555555555553 :=
  certify 55555554555555555555555555555555555555555555555555555555555555555555555555555555553 13 275 [(2,5),(3,1),(223,1),(607,1),(619,1),(10429,1),(177899269,1),(3722675832769908653650757658737932267838985398287106500183543,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 223 (by decide +kernel), small_prime 607 (by decide +kernel), small_prime 619 (by decide +kernel), small_prime 10429 (by decide +kernel), p177899269, p3722675832769908653650757658737932267838985398287106500183543, trivial⟩ (by decide +kernel)

private theorem p225762579491406381500862804960646802771534159446697549961184274625584569376061043183 : Nat.Prime 225762579491406381500862804960646802771534159446697549961184274625584569376061043183 :=
  certify 225762579491406381500862804960646802771534159446697549961184274625584569376061043183 3 277 [(2,1),(3,1),(607,1),(214069,1),(49286239,1),(5875333969419041449716294808652063524933355839091635540019390776681,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 607 (by decide +kernel), p214069, p49286239, p5875333969419041449716294808652063524933355839091635540019390776681, trivial⟩ (by decide +kernel)

private theorem p555555555555555555552555555555555555555555555555555555555555555555555555555555555557 : Nat.Prime 555555555555555555552555555555555555555555555555555555555555555555555555555555555557 :=
  certify 555555555555555555552555555555555555555555555555555555555555555555555555555555555557 2 279 [(2,2),(3251,1),(42721897535800950134770497966437677295874773573943060254964284493660070405687139,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3251 (by decide +kernel), p42721897535800950134770497966437677295874773573943060254964284493660070405687139, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555555555555555555555555555555555555555553555551 : Nat.Prime 5555555555555555555555555555555555555555555555555555555555555555555555555555553555551 :=
  certify 5555555555555555555555555555555555555555555555555555555555555555555555555555553555551 19 282 [(2,1),(5,2),(293,1),(2187901,1),(248155933,1),(698453568397526890461045075886963294465480376818765246095151450819,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 293 (by decide +kernel), p2187901, p248155933, p698453568397526890461045075886963294465480376818765246095151450819, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555515555555555555555555555555555555555555555555555555555555555557 : Nat.Prime 55555555555555555555555515555555555555555555555555555555555555555555555555555555555557 :=
  certify 55555555555555555555555515555555555555555555555555555555555555555555555555555555555557 2 285 [(2,2),(19,1),(5328347,1),(9737506635239,1),(14088788065811783396460072315522146970284718366148358685553061407,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 19 (by decide +kernel), p5328347, p9737506635239, p14088788065811783396460072315522146970284718366148358685553061407, trivial⟩ (by decide +kernel)

private theorem p555555555555555555155555555555555555555555555555555555555555555555555555555555555555551 : Nat.Prime 555555555555555555155555555555555555555555555555555555555555555555555555555555555555551 :=
  certify 555555555555555555155555555555555555555555555555555555555555555555555555555555555555551 3 289 [(2,1),(3,1),(5,2),(587,1),(1367,1),(64853,1),(32018699,1),(2222776864713975289138217683072393971767776136781617614161536336999,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 587 (by decide +kernel), small_prime 1367 (by decide +kernel), p64853, p32018699, p2222776864713975289138217683072393971767776136781617614161536336999, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555555555555555555555555555555555552555555555555551 : Nat.Prime 5555555555555555555555555555555555555555555555555555555555555555555555552555555555555551 :=
  certify 5555555555555555555555555555555555555555555555555555555555555555555555552555555555555551 3 292 [(2,1),(3,4),(5,2),(577,1),(1063,1),(2236471632854357820552936792644139238080946402512260790376813242579729860259281,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 577 (by decide +kernel), small_prime 1063 (by decide +kernel), p2236471632854357820552936792644139238080946402512260790376813242579729860259281, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555555555555555555555555555535555555555555555555551 : Nat.Prime 55555555555555555555555555555555555555555555555555555555555555555535555555555555555555551 :=
  certify 55555555555555555555555555555555555555555555555555555555555555555535555555555555555555551 3 295 [(2,1),(3,1),(5,2),(40939,1),(9046883665218260591865223145909044441006628651661505419535659648995750678742446983,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), p40939, p9046883665218260591865223145909044441006628651661505419535659648995750678742446983, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555255555555555555555555555555555555555555555555555555555555555555557 : Nat.Prime 555555555555555555555555255555555555555555555555555555555555555555555555555555555555555557 :=
  certify 555555555555555555555555255555555555555555555555555555555555555555555555555555555555555557 2 299 [(2,2),(7,2),(9803,1),(14011,1),(94310269,1),(218818634840786749584548366784238357441373314520204090000093234990291093,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 7 (by decide +kernel), small_prime 9803 (by decide +kernel), small_prime 14011 (by decide +kernel), p94310269, p218818634840786749584548366784238357441373314520204090000093234990291093, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555355555555555555555555555555555555555555555555555555555555555553 : Nat.Prime 5555555555555555555555555555355555555555555555555555555555555555555555555555555555555555553 :=
  certify 5555555555555555555555555555355555555555555555555555555555555555555555555555555555555555553 13 302 [(2,5),(3,2),(11,1),(79,1),(223,1),(48239,1),(135170599,1),(15266160817791125004590760817397344862211226284067944035591786568841397,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 11 (by decide +kernel), small_prime 79 (by decide +kernel), small_prime 223 (by decide +kernel), p48239, p135170599, p15266160817791125004590760817397344862211226284067944035591786568841397, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555555355555555555555555555555555555555555555555555557 : Nat.Prime 55555555555555555555555555555555555555555555355555555555555555555555555555555555555555555557 :=
  certify 55555555555555555555555555555555555555555555355555555555555555555555555555555555555555555557 2 305 [(2,2),(3,2),(130051,1),(5655256799,1),(226651372483,1),(40416898912867,1),(229053865986817003792307789942461850550998585309789,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), p130051, p5655256799, p226651372483, p40416898912867, p229053865986817003792307789942461850550998585309789, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555557 : Nat.Prime 555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555557 :=
  certify 555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555557 5 309 [(2,2),(3,1),(37,1),(157,1),(281,1),(37369,1),(38032031,1),(83732227,1),(350678678041,1),(10305449869301,1),(65949058516821864770429609988652143072139,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 37 (by decide +kernel), small_prime 157 (by decide +kernel), small_prime 281 (by decide +kernel), small_prime 37369 (by decide +kernel), p38032031, p83732227, p350678678041, p10305449869301, p65949058516821864770429609988652143072139, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555555555555555555555555555555555555555555555555555555555555555255555555557 : Nat.Prime 5555555555555555555555555555555555555555555555555555555555555555555555555555555555255555555557 :=
  certify 5555555555555555555555555555555555555555555555555555555555555555555555555555555555255555555557 2 312 [(2,2),(3,2),(53,1),(97,1),(169769,1),(4105711,1),(6279463,1),(6858167971047961913917124144731045383876945267471911295793899302401693,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 97 (by decide +kernel), p169769, p4105711, p6279463, p6858167971047961913917124144731045383876945267471911295793899302401693, trivial⟩ (by decide +kernel)

private theorem p55555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555557 : Nat.Prime 55555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555557 :=
  certify 55555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555557 2 315 [(2,2),(263,1),(461,1),(17737,1),(1292257,1),(810701377,1),(1289733131,1),(281896600327,1),(16956302862692952201429043062116003879084566143503,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 263 (by decide +kernel), small_prime 461 (by decide +kernel), small_prime 17737 (by decide +kernel), p1292257, p810701377, p1289733131, p281896600327, p16956302862692952201429043062116003879084566143503, trivial⟩ (by decide +kernel)

private theorem p555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551 : Nat.Prime 555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551 :=
  certify 555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551 3 319 [(2,1),(3,1),(5,2),(811,1),(12041,1),(57347,1),(9789193,1),(68272650382691,1),(14723467377219817,1),(672106924116316478501051097019694536583006951,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 811 (by decide +kernel), small_prime 12041 (by decide +kernel), p57347, p9789193, p68272650382691, p14723467377219817, p672106924116316478501051097019694536583006951, trivial⟩ (by decide +kernel)

private theorem p5555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555553 : Nat.Prime 5555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555553 :=
  certify 5555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555553 3 322 [(2,5),(53,1),(1483,1),(2579,1),(903781,1),(252604553,1),(3751498461596546725595326247650106859642074614879682466393834813743287687,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 53 (by decide +kernel), small_prime 1483 (by decide +kernel), small_prime 2579 (by decide +kernel), p903781, p252604553, p3751498461596546725595326247650106859642074614879682466393834813743287687, trivial⟩ (by decide +kernel)

private theorem p55555555555555553555555555555555555555555555555555555555555555555555555555555555555555555555555557 : Nat.Prime 55555555555555553555555555555555555555555555555555555555555555555555555555555555555555555555555557 :=
  certify 55555555555555553555555555555555555555555555555555555555555555555555555555555555555555555555555557 7 325 [(2,2),(3,1),(36313,1),(3030113,1),(638013107,1),(1351383443,1),(48799694153035325911789479088180764076131335324274901489915017078227,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 36313 (by decide +kernel), p3030113, p638013107, p1351383443, p48799694153035325911789479088180764076131335324274901489915017078227, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555551 : Nat.Prime 555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555551 :=
  certify 555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555551 3 329 [(2,1),(3,2),(5,2),(887,1),(18089,1),(2610765975005743,1),(29471949098528692558254875529266775885522234412302322144467581888167907471,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 887 (by decide +kernel), small_prime 18089 (by decide +kernel), p2610765975005743, p29471949098528692558254875529266775885522234412302322144467581888167907471, trivial⟩ (by decide +kernel)

private theorem p5555555555555555055555555555555555555555555555555555555555555555555555555555555555555555555555555559 : Nat.Prime 5555555555555555055555555555555555555555555555555555555555555555555555555555555555555555555555555559 :=
  certify 5555555555555555055555555555555555555555555555555555555555555555555555555555555555555555555555555559 6 332 [(2,1),(3,1),(13,1),(29550859932301,1),(525218160914621,1),(529567086376807,1),(8665668056881178486960685614686137789649453749289510363,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 13 (by decide +kernel), p29550859932301, p525218160914621, p529567086376807, p8665668056881178486960685614686137789649453749289510363, trivial⟩ (by decide +kernel)

private theorem p55551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559 : Nat.Prime 55551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559 :=
  certify 55551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559 6 335 [(2,1),(3,2),(19,1),(373,1),(1297,1),(7264686139,1),(1234656653845319,1),(37433311947491166839749228436314459910091952595107823390491597015369,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 19 (by decide +kernel), small_prime 373 (by decide +kernel), small_prime 1297 (by decide +kernel), p7264686139, p1234656653845319, p37433311947491166839749228436314459910091952595107823390491597015369, trivial⟩ (by decide +kernel)

private theorem p555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555551 : Nat.Prime 555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555551 :=
  certify 555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555551 6 338 [(2,1),(3,6),(5,2),(3797,1),(17780231309,1),(225762579491406381500862804960646802771534159446697549961184274625584569376061043183,1)]
    ⟨small_prime 2 (by decide +kernel), small_prime 3 (by decide +kernel), small_prime 5 (by decide +kernel), small_prime 3797 (by decide +kernel), p17780231309, p225762579491406381500862804960646802771534159446697549961184274625584569376061043183, trivial⟩ (by decide +kernel)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem candidate_upto (n : ℕ) (hn : 1 < n) (hu : n ≤ 100) :
    ∃ b d k : ℕ, b ∈ ({1,3,7,9} : Finset ℕ) ∧ d ∈ Icc 1 5 ∧ k ∈ Icc 1 (n+1) ∧
      (10^(n+1)/9*50 + b - d*10^k).Prime := by
  interval_cases n
  · exact ⟨7, 5, 3, by decide, by decide, by decide, small_prime 557 (by decide +kernel)⟩
  · exact ⟨7, 5, 4, by decide, by decide, by decide, small_prime 5557 (by decide +kernel)⟩
  · exact ⟨7, 1, 5, by decide, by decide, by decide, p455557⟩
  · exact ⟨7, 2, 6, by decide, by decide, by decide, p3555557⟩
  · exact ⟨3, 4, 5, by decide, by decide, by decide, p55155553⟩
  · exact ⟨3, 5, 8, by decide, by decide, by decide, p55555553⟩
  · exact ⟨1, 3, 7, by decide, by decide, by decide, p5525555551⟩
  · exact ⟨7, 4, 2, by decide, by decide, by decide, p55555555157⟩
  · exact ⟨3, 5, 4, by decide, by decide, by decide, p555555505553⟩
  · exact ⟨7, 2, 12, by decide, by decide, by decide, p3555555555557⟩
  · exact ⟨1, 5, 13, by decide, by decide, by decide, p5555555555551⟩
  · exact ⟨7, 3, 13, by decide, by decide, by decide, p525555555555557⟩
  · exact ⟨7, 5, 13, by decide, by decide, by decide, p5505555555555557⟩
  · exact ⟨9, 1, 10, by decide, by decide, by decide, p55555545555555559⟩
  · exact ⟨3, 2, 4, by decide, by decide, by decide, p555555555555535553⟩
  · exact ⟨7, 5, 15, by decide, by decide, by decide, p5550555555555555557⟩
  · exact ⟨3, 1, 8, by decide, by decide, by decide, p55555555555455555553⟩
  · exact ⟨9, 5, 3, by decide, by decide, by decide, p555555555555555550559⟩
  · exact ⟨3, 4, 5, by decide, by decide, by decide, p5555555555555555155553⟩
  · exact ⟨1, 2, 20, by decide, by decide, by decide, p55355555555555555555551⟩
  · exact ⟨7, 3, 12, by decide, by decide, by decide, p555555555552555555555557⟩
  · exact ⟨1, 3, 18, by decide, by decide, by decide, p5555552555555555555555551⟩
  · exact ⟨1, 2, 10, by decide, by decide, by decide, p55555555555555535555555551⟩
  · exact ⟨7, 1, 15, by decide, by decide, by decide, p555555555554555555555555557⟩
  · exact ⟨3, 5, 23, by decide, by decide, by decide, p5555055555555555555555555553⟩
  · exact ⟨3, 1, 20, by decide, by decide, by decide, p55555555455555555555555555553⟩
  · exact ⟨7, 4, 26, by decide, by decide, by decide, p555155555555555555555555555557⟩
  · exact ⟨3, 5, 24, by decide, by decide, by decide, p5555550555555555555555555555553⟩
  · exact ⟨3, 1, 20, by decide, by decide, by decide, p55555555555455555555555555555553⟩
  · exact ⟨9, 2, 26, by decide, by decide, by decide, p555555355555555555555555555555559⟩
  · exact ⟨7, 5, 27, by decide, by decide, by decide, p5555550555555555555555555555555557⟩
  · exact ⟨1, 4, 31, by decide, by decide, by decide, p55515555555555555555555555555555551⟩
  · exact ⟨1, 3, 19, by decide, by decide, by decide, p555555555555555525555555555555555551⟩
  · exact ⟨1, 2, 32, by decide, by decide, by decide, p5555355555555555555555555555555555551⟩
  · exact ⟨1, 2, 16, by decide, by decide, by decide, p55555555555555555555535555555555555551⟩
  · exact ⟨1, 3, 20, by decide, by decide, by decide, p555555555555555555255555555555555555551⟩
  · exact ⟨1, 2, 38, by decide, by decide, by decide, p5355555555555555555555555555555555555551⟩
  · exact ⟨9, 1, 10, by decide, by decide, by decide, p55555555555555555555555555555545555555559⟩
  · exact ⟨3, 5, 29, by decide, by decide, by decide, p555555555555055555555555555555555555555553⟩
  · exact ⟨3, 1, 3, by decide, by decide, by decide, p5555555555555555555555555555555555555554553⟩
  · exact ⟨1, 1, 29, by decide, by decide, by decide, p55555555555555455555555555555555555555555551⟩
  · exact ⟨3, 5, 26, by decide, by decide, by decide, p555555555555555555055555555555555555555555553⟩
  · exact ⟨1, 2, 5, by decide, by decide, by decide, p5555555555555555555555555555555555555555355551⟩
  · exact ⟨7, 4, 20, by decide, by decide, by decide, p55555555555555555555555555155555555555555555557⟩
  · exact ⟨3, 5, 4, by decide, by decide, by decide, p555555555555555555555555555555555555555555505553⟩
  · exact ⟨7, 3, 37, by decide, by decide, by decide, p5555555555525555555555555555555555555555555555557⟩
  · exact ⟨9, 1, 6, by decide, by decide, by decide, p55555555555555555555555555555555555555555554555559⟩
  · exact ⟨1, 3, 41, by decide, by decide, by decide, p555555555255555555555555555555555555555555555555551⟩
  · exact ⟨7, 3, 31, by decide, by decide, by decide, p5555555555555555555525555555555555555555555555555557⟩
  · exact ⟨1, 4, 10, by decide, by decide, by decide, p55555555555555555555555555555555555555555515555555551⟩
  · exact ⟨9, 2, 24, by decide, by decide, by decide, p555555555555555555555555555553555555555555555555555559⟩
  · exact ⟨7, 5, 52, by decide, by decide, by decide, p5505555555555555555555555555555555555555555555555555557⟩
  · exact ⟨3, 4, 39, by decide, by decide, by decide, p55555555555555551555555555555555555555555555555555555553⟩
  · exact ⟨7, 3, 32, by decide, by decide, by decide, p555555555555555555555555255555555555555555555555555555557⟩
  · exact ⟨3, 1, 3, by decide, by decide, by decide, p5555555555555555555555555555555555555555555555555555554553⟩
  · exact ⟨7, 5, 35, by decide, by decide, by decide, p55555555555555555555555055555555555555555555555555555555557⟩
  · exact ⟨7, 1, 41, by decide, by decide, by decide, p555555555555555555455555555555555555555555555555555555555557⟩
  · exact ⟨7, 3, 32, by decide, by decide, by decide, p5555555555555555555555555555255555555555555555555555555555557⟩
  · exact ⟨7, 5, 15, by decide, by decide, by decide, p55555555555555555555555555555555555555555555550555555555555557⟩
  · exact ⟨7, 3, 42, by decide, by decide, by decide, p555555555555555555552555555555555555555555555555555555555555557⟩
  · exact ⟨1, 3, 4, by decide, by decide, by decide, p5555555555555555555555555555555555555555555555555555555555525551⟩
  · exact ⟨1, 4, 46, by decide, by decide, by decide, p55555555555555555515555555555555555555555555555555555555555555551⟩
  · exact ⟨7, 1, 58, by decide, by decide, by decide, p555555545555555555555555555555555555555555555555555555555555555557⟩
  · exact ⟨7, 2, 59, by decide, by decide, by decide, p5555555355555555555555555555555555555555555555555555555555555555557⟩
  · exact ⟨7, 5, 5, by decide, by decide, by decide, p55555555555555555555555555555555555555555555555555555555555555055557⟩
  · exact ⟨3, 2, 47, by decide, by decide, by decide, p555555555555555555555355555555555555555555555555555555555555555555553⟩
  · exact ⟨7, 2, 33, by decide, by decide, by decide, p5555555555555555555555555555555555553555555555555555555555555555555557⟩
  · exact ⟨9, 3, 42, by decide, by decide, by decide, p55555555555555555555555555552555555555555555555555555555555555555555559⟩
  · exact ⟨9, 5, 28, by decide, by decide, by decide, p555555555555555555555555555555555555555555505555555555555555555555555559⟩
  · exact ⟨9, 4, 31, by decide, by decide, by decide, p5555555555555555555555555555555555555555515555555555555555555555555555559⟩
  · exact ⟨9, 3, 22, by decide, by decide, by decide, p55555555555555555555555555555555555555555555555555525555555555555555555559⟩
  · exact ⟨3, 5, 20, by decide, by decide, by decide, p555555555555555555555555555555555555555555555555555555055555555555555555553⟩
  · exact ⟨7, 3, 39, by decide, by decide, by decide, p5555555555555555555555555555555555552555555555555555555555555555555555555557⟩
  · exact ⟨3, 4, 37, by decide, by decide, by decide, p55555555555555555555555555555555555555515555555555555555555555555555555555553⟩
  · exact ⟨3, 2, 70, by decide, by decide, by decide, p555555535555555555555555555555555555555555555555555555555555555555555555555553⟩
  · exact ⟨3, 2, 12, by decide, by decide, by decide, p5555555555555555555555555555555555555555555555555555555555555555553555555555553⟩
  · exact ⟨1, 5, 48, by decide, by decide, by decide, p55555555555555555555555555555550555555555555555555555555555555555555555555555551⟩
  · exact ⟨3, 3, 23, by decide, by decide, by decide, p555555555555555555555555555555555555555555555555555555555255555555555555555555553⟩
  · exact ⟨1, 3, 63, by decide, by decide, by decide, p5555555555555555552555555555555555555555555555555555555555555555555555555555555551⟩
  · exact ⟨3, 1, 75, by decide, by decide, by decide, p55555554555555555555555555555555555555555555555555555555555555555555555555555555553⟩
  · exact ⟨7, 3, 63, by decide, by decide, by decide, p555555555555555555552555555555555555555555555555555555555555555555555555555555555557⟩
  · exact ⟨1, 2, 6, by decide, by decide, by decide, p5555555555555555555555555555555555555555555555555555555555555555555555555555553555551⟩
  · exact ⟨7, 4, 61, by decide, by decide, by decide, p55555555555555555555555515555555555555555555555555555555555555555555555555555555555557⟩
  · exact ⟨1, 4, 68, by decide, by decide, by decide, p555555555555555555155555555555555555555555555555555555555555555555555555555555555555551⟩
  · exact ⟨1, 3, 15, by decide, by decide, by decide, p5555555555555555555555555555555555555555555555555555555555555555555555552555555555555551⟩
  · exact ⟨1, 2, 22, by decide, by decide, by decide, p55555555555555555555555555555555555555555555555555555555555555555535555555555555555555551⟩
  · exact ⟨7, 3, 65, by decide, by decide, by decide, p555555555555555555555555255555555555555555555555555555555555555555555555555555555555555557⟩
  · exact ⟨3, 2, 62, by decide, by decide, by decide, p5555555555555555555555555555355555555555555555555555555555555555555555555555555555555555553⟩
  · exact ⟨7, 2, 47, by decide, by decide, by decide, p55555555555555555555555555555555555555555555355555555555555555555555555555555555555555555557⟩
  · exact ⟨7, 1, 57, by decide, by decide, by decide, p555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555557⟩
  · exact ⟨7, 3, 11, by decide, by decide, by decide, p5555555555555555555555555555555555555555555555555555555555555555555555555555555555255555555557⟩
  · exact ⟨7, 1, 32, by decide, by decide, by decide, p55555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555557⟩
  · exact ⟨1, 1, 84, by decide, by decide, by decide, p555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551⟩
  · exact ⟨3, 4, 74, by decide, by decide, by decide, p5555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555553⟩
  · exact ⟨7, 2, 81, by decide, by decide, by decide, p55555555555555553555555555555555555555555555555555555555555555555555555555555555555555555555555557⟩
  · exact ⟨1, 4, 71, by decide, by decide, by decide, p555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555551⟩
  · exact ⟨9, 5, 83, by decide, by decide, by decide, p5555555555555555055555555555555555555555555555555555555555555555555555555555555555555555555555555559⟩
  · exact ⟨9, 4, 96, by decide, by decide, by decide, p55551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559⟩
  · exact ⟨1, 1, 35, by decide, by decide, by decide, p555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555551⟩

/-- The full minimum assertion through one hundred prescribed digits. -/
theorem bounded (n : ℕ) (hn : 1 < n) (hu : n ≤ 100) :
    ∃ b k c p : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
      p+(5-c)*10^k = 10^(n+1)/9*50 + b ∧ IsLeastPrimeWithDigits 5 n p :=
  (candidate_iff n hn).mpr (candidate_upto n hn hu)

theorem mass_necessary (h : OMA.R_oeis_a037063_R1.H1) : H1 := by
  intro n hn
  have hn' : 1 < n := by omega
  obtain ⟨b,d,k,hb,hd,hk,hp⟩ := (candidate_iff n hn').mp (h n hn')
  let q := 10^(n+1)/9*50 + b - d*10^k
  have hlt : 10^n < q := (candidate_data hn' hb hd hk rfl).1
  let s := (({1,3,7,9} : Finset ℕ) ×ˢ Icc 1 5 ×ˢ Icc 1 (n+1)).image
    (fun t => 10^(n+1)/9*50 + t.1 - t.2.1*10^t.2.2)
  have hm : q ∈ s := mem_image.mpr ⟨(b,d,k),
    mem_product.mpr ⟨hb,mem_product.mpr ⟨hd,hk⟩⟩, rfl⟩
  have hlog := Real.log_lt_log (show (0 : ℝ) < 10^n by positivity)
    (show (10 : ℝ)^n < q by exact_mod_cast hlt)
  rw [Real.log_pow] at hlog
  have hle : vonMangoldt q ≤ ∑ a ∈ s, vonMangoldt a :=
    single_le_sum (fun a _ => vonMangoldt_nonneg (n := a)) hm
  rw [vonMangoldt_apply_prime (show q.Prime from hp)] at hle
  exact hlog.trans_le hle

theorem main : H1 → H2 → OMA.R_oeis_a037063_R1.H1 := by
  intro h₁ h₂ n hn
  by_cases hu : n ≤ 100
  · exact bounded n hn hu
  apply (candidate_iff n hn).mpr
  let s := (({1,3,7,9} : Finset ℕ) ×ˢ Icc 1 5 ×ˢ Icc 1 (n+1)).image
    (fun t => 10^(n+1)/9*50 + t.1 - t.2.1*10^t.2.2)
  have hs : ∀ q ∈ s, q < 10^(n+2) := by
    intro q hq
    obtain ⟨⟨b,d,k⟩, ht, rfl⟩ := mem_image.mp hq
    simp only [mem_product] at ht
    exact (candidate_data hn ht.1 ht.2.1 ht.2.2 rfl).2.2.1
  obtain ⟨q,hq,hp⟩ := prime_of_mass n hn s hs (h₁ n (by omega)) (h₂ n (by omega))
  obtain ⟨⟨b,d,k⟩, ht, rfl⟩ := mem_image.mp hq
  simp only [mem_product] at ht
  exact ⟨b,d,k,ht.1,ht.2.1,ht.2.2,hp⟩

end OMA.R_oeis_a037063_R1_H1_R1
