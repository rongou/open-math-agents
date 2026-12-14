import OMAStatements.S_oeis_a092671

namespace OMA
open Finset

def unitSum (s : Finset ℕ) : ℚ := ∑ x ∈ s, (1 : ℚ) / (x : ℚ)
def harm (M : ℕ) : ℚ := ∑ i ∈ range (M+1), 1 / (i : ℚ)
def oddPrimes (M : ℕ) : Finset ℕ := (range (M+1)).filter fun q => Nat.Prime q ∧ q ≠ 2
def cap (M q : ℕ) : ℚ := 1 - 1 / ((q^Nat.log q M : ℕ) : ℚ)
def capSum (M : ℕ) : ℚ := ∑ q ∈ oddPrimes M, cap M q

lemma harm_le {M : ℕ} (h : 16 ≤ M) : harm M ≤ M / (4 : ℚ) := by
  induction M, h using Nat.le_induction with
  | base => norm_num [harm, sum_range_succ]
  | succ M hM ih =>
    rw [harm, sum_range_succ, ← harm]
    have hfour : (4 : ℚ) ≤ ((M+1 : ℕ) : ℚ) := by exact_mod_cast (show 4 ≤ M+1 by omega)
    have hrec : (1 : ℚ) / ((M+1 : ℕ) : ℚ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hfour
    push_cast at hrec ⊢
    linarith

lemma odd_count (M : ℕ) : (oddPrimes M).card ≤ M/3+1 := by
  have help : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q = 3 ∨ (5 ≤ q ∧ (q%6=1 ∨ q%6=5)) := by
    intro q hp h2
    by_cases h3 : q=3
    · exact Or.inl h3
    · have hnd2 : ¬2 ∣ q := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
      have hnd3 : ¬3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).1 h).symm
      simp only [Nat.dvd_iff_mod_eq_zero] at hnd2 hnd3
      have hge := hp.two_le
      have h4 : q ≠ 4 := fun h => by subst q; exact hnd2 (by decide)
      right
      omega
  rw [← card_range (M/3+1)]
  apply Finset.card_le_card_of_injOn (fun q : ℕ => if q = 3 then 0 else q/3)
  · intro q hq
    change q ∈ oddPrimes M at hq
    change _ ∈ range _
    simp only [oddPrimes, mem_filter, mem_range] at hq ⊢
    split <;> omega
  · intro a ha b hb hab
    change a ∈ oddPrimes M at ha
    change b ∈ oddPrimes M at hb
    change (if a=3 then 0 else a/3) = (if b=3 then 0 else b/3) at hab
    simp only [oddPrimes, mem_filter, mem_range] at ha hb
    obtain h1 | ⟨h1, h1'⟩ := help a ha.2.1 ha.2.2 <;>
      obtain h2 | ⟨h2,h2'⟩ := help b hb.2.1 hb.2.2 <;>
      split_ifs at hab <;> omega

lemma small_cap (M : ℕ) (h2 : 2 ≤ M) (h16 : M < 16) :
    capSum M / ((2^Nat.log 2 M : ℕ) : ℚ) + harm M / (M : ℚ) ≤ 1 ∧
    (capSum M + 1/3) / ((2^Nat.log 2 M : ℕ) : ℚ) + harm M / ((M : ℚ)+1) ≤ 1 := by
  interval_cases M <;> decide +kernel

lemma cap_nonneg (M q : ℕ) (hq : Nat.Prime q) : 0 ≤ cap M q := by
  unfold cap
  have hp : (1 : ℚ) ≤ ((q^Nat.log q M : ℕ) : ℚ) := by
    exact_mod_cast (show 1 ≤ q^Nat.log q M by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne_zero))
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) hp
  linarith

lemma cap_ge (M q : ℕ) (hq : Nat.Prime q) (hqo : q ≠ 2) (hM : q ≤ M) :
    (2:ℚ)/3 ≤ cap M q := by
  have hp := hq.one_lt
  have hMp : 0 < M := lt_of_lt_of_le hq.pos hM
  have hl : 1 ≤ Nat.log q M := (Nat.le_log_iff_pow_le hp hMp.ne').2 (by simpa using hM)
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  have hpow : q ≤ q^Nat.log q M := by
    simpa using (pow_le_pow_right₀ hp.le hl : q^1 ≤ q^Nat.log q M)
  have h3' : (3 : ℚ) ≤ ((q^Nat.log q M : ℕ) : ℚ) := by exact_mod_cast h3.trans hpow
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ)<3) h3'
  unfold cap
  linarith

lemma mem_oddPrimes {q M : ℕ} : q ∈ oddPrimes M ↔ q ≤ M ∧ Nat.Prime q ∧ q ≠ 2 := by
  simp [oddPrimes]

lemma budget (M b p : ℕ) (T : Finset ℕ) (f a : ℕ → ℕ) (u : ℚ) (hM : 2 ≤ M)
    (hb : Nat.log 2 M ≤ b) (hT : T ⊆ oddPrimes M) (ha : ∀ q ∈ T, a q < q^f q)
    (hk : ∀ q ∈ T, q ≠ p → q^f q ≤ M) (hu : u ≤ harm M / (M : ℚ))
    (hex : (∀ q ∈ T, q^f q ≤ M) ∨ u ≤ harm M / ((M : ℚ)+1)) :
    (∑ q ∈ T, (a q : ℚ) / (q : ℚ)^f q) / (2 : ℚ)^b + u ≤ 1 := by
  let A : ℕ → ℚ := fun q => (a q : ℚ) / (q : ℚ)^f q
  change (∑ q ∈ T, A q) / (2 : ℚ)^b + u ≤ 1
  have hA : ∀ q ∈ T, A q ≤ 1 := by
    intro q hq
    have hp := (mem_oddPrimes.mp (hT hq)).2.1.pos
    have hqp : (0 : ℚ) < (q : ℚ)^f q := pow_pos (by exact_mod_cast hp) _
    apply (div_le_iff₀ hqp).2
    simpa using (show (a q : ℚ) ≤ (q : ℚ)^f q by exact_mod_cast (ha q hq).le)
  have hAc : ∀ q ∈ T, q^f q ≤ M → A q ≤ cap M q := by
    intro q hq hqm
    have hqp := (mem_oddPrimes.mp (hT hq)).2.1
    have hlog := (Nat.le_log_iff_pow_le hqp.one_lt (by omega : M ≠ 0)).2 hqm
    have hpow : (q : ℚ)^f q ≤ ((q^Nat.log q M : ℕ) : ℚ) := by
      exact_mod_cast (pow_le_pow_right₀ hqp.one_lt.le hlog : q^f q ≤ q^Nat.log q M)
    have hp' : (0 : ℚ) < (q : ℚ)^f q := pow_pos (by exact_mod_cast hqp.pos) _
    have hnum : (a q : ℚ) + 1 ≤ (q : ℚ)^f q := by exact_mod_cast (ha q hq)
    have hrec := one_div_le_one_div_of_le hp' hpow
    have h1 : A q ≤ 1 - 1/(q:ℚ)^f q := by
      dsimp [A]
      have hh : (1:ℚ) - 1/(q:ℚ)^f q = ((q:ℚ)^f q - 1)/(q:ℚ)^f q := by
        rw [sub_div, div_self hp'.ne']
      rw [hh]
      apply div_le_div_of_nonneg_right _ hp'.le
      linarith
    unfold cap
    linarith
  have hKpos : (0 : ℚ) < (2 : ℚ)^b := by positivity
  by_cases hlarge : 16 ≤ M
  · have h1 : (∑ q ∈ T, A q) ≤ (T.card : ℚ) := by
      simpa using (sum_le_sum hA : (∑ q ∈ T, A q) ≤ ∑ _q ∈ T, (1:ℚ))
    have hcard := (card_le_card hT).trans (odd_count M)
    have hKl : 16 ≤ (2 : ℕ)^b := by
      have hh : 4 ≤ Nat.log 2 M := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using hlarge)
      exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (hh.trans hb)
    have hMK : M < 2 * (2 : ℕ)^b := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) M
      rw [pow_succ, mul_comm] at hh
      exact hh.trans_le (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) hb))
    have hc : 4*T.card ≤ 3 * (2 : ℕ)^b := by omega
    have hc' : 4*(T.card : ℚ) ≤ 3 * (2 : ℚ)^b := by exact_mod_cast hc
    have h2 : (∑ q ∈ T, A q) / (2 : ℚ)^b ≤ 3/4 := (div_le_iff₀ hKpos).2 (by linarith)
    have hMp : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
    have h3 : u ≤ 1/4 := hu.trans ((div_le_iff₀ hMp).2 (by linarith [harm_le hlarge]))
    linarith
  · obtain ⟨hs, hs'⟩ := small_cap M hM (by omega)
    have hpow : ((2^Nat.log 2 M : ℕ) : ℚ) ≤ (2 : ℚ)^b := by
      exact_mod_cast (pow_le_pow_right₀ (by decide) hb : (2 : ℕ)^Nat.log 2 M ≤ 2^b)
    have hpos : (0:ℚ) < ((2^Nat.log 2 M : ℕ) : ℚ) := by positivity
    have hcap : 0 ≤ capSum M := sum_nonneg fun q hq => cap_nonneg _ _ (mem_oddPrimes.mp hq).2.1
    have hsub : (∑ q ∈ T, cap M q) ≤ capSum M :=
      sum_le_sum_of_subset_of_nonneg hT fun q hq _ => cap_nonneg _ _ (mem_oddPrimes.mp hq).2.1
    rcases hex with hg | hx
    · have hh : (∑ q ∈ T, A q) ≤ capSum M := (sum_le_sum fun q hq => hAc q hq (hg q hq)).trans hsub
      have hfinal := (div_le_div_of_nonneg_right hh hKpos.le).trans (div_le_div_of_nonneg_left hcap hpos hpow)
      linarith
    · have hh : (∑ q ∈ T, A q) ≤ capSum M + 1/3 := by
        have hh' : ∀ q ∈ T, A q ≤ cap M q + (if q = p then 1/3 else 0) := by
          intro q hq
          by_cases he : q=p
          · rw [if_pos he]
            rcases mem_oddPrimes.mp (hT hq) with ⟨h1,h2,h3⟩
            linarith [hA q hq, cap_ge M q h2 h3 h1]
          · rw [if_neg he, add_zero]
            exact hAc q hq (hk q hq he)
        have hsum := sum_le_sum hh'
        rw [sum_add_distrib] at hsum
        have hind : (∑ q ∈ T, (if q=p then 1/3 else 0 : ℚ)) ≤ 1/3 := by
          simp only [sum_ite_eq']
          split <;> norm_num
        linarith
      have hfinal := (div_le_div_of_nonneg_right hh hKpos.le).trans
        (div_le_div_of_nonneg_left (by linarith : (0:ℚ) ≤ capSum M + 1/3) hpos hpow)
      linarith

lemma recip_den (x : ℕ) : ((1 : ℚ) / (x : ℚ)).den ∣ x := by
  apply Int.ofNat_dvd.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_one] using Rat.den_dvd 1 (x:ℤ)

lemma sum_den_pow (s : Finset ℕ) (f : ℕ → ℚ) (q k : ℕ) (hq : Nat.Prime q)
    (h : ∀ x ∈ s, (f x).den.factorization q ≤ k) :
    (∑ x ∈ s, f x).den.factorization q ≤ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [sum_insert hx]
    have hd := Rat.add_den_dvd_lcm (f x) (∑ x ∈ t, f x)
    have hn := Nat.lcm_ne_zero (f x).den_ne_zero (∑ x ∈ t, f x).den_ne_zero
    have hle := (Nat.factorization_prime_le_iff_dvd (Rat.den_ne_zero _) hn).2 hd q hq
    have hh := congrArg (fun f : ℕ →₀ ℕ => f q) (Nat.factorization_lcm (f x).den_ne_zero (∑ x ∈ t, f x).den_ne_zero)
    change _ = max _ _ at hh
    rw [hh] at hle
    exact hle.trans (max_le (h x (mem_insert_self _ _))
      (ih fun y hy => h y (mem_insert_of_mem hy)))

lemma ipow (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) : IsPrimePow (p^k) := by
  exact ⟨p, k, Nat.prime_iff.mp hp, hk, rfl⟩

lemma fact_pow (r q i : ℕ) (hr : Nat.Prime r) (hne : r ≠ q) : (r^i).factorization q = 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, not_not.mp (mt hr.eq_of_factorization_pos hne), smul_zero]

lemma fact_grid (r i j q : ℕ) (hr : Nat.Prime r) :
    (r^i * 2^j).factorization q = (if r=q then i else 0) + (if 2=q then j else 0) := by
  rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) (by positivity), Finsupp.add_apply]
  by_cases h1 : r=q
  · subst r
    rw [Nat.factorization_pow_self hr, if_pos rfl]
    by_cases h2 : 2=q
    · subst q
      rw [Nat.factorization_pow_self Nat.prime_two, if_pos rfl]
    · rw [fact_pow 2 q j Nat.prime_two h2, if_neg h2]
  · rw [fact_pow r q i hr h1, if_neg h1]
    by_cases h2 : 2=q
    · subst q
      rw [Nat.factorization_pow_self Nat.prime_two, if_pos rfl]
    · rw [fact_pow 2 q j Nat.prime_two h2, if_neg h2]

lemma rat_cancel_p (v : ℚ) (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e)
    (h : (p : ℤ) ∣ v.num) :
    (v / (p : ℚ)^e).den ∣ v.den * p^(e-1) := by
  obtain ⟨z, hz⟩ := h
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : v / (p : ℚ)^e = (z : ℚ) / ((v.den * p^(e-1) : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den v, hz]
    have hep : e = (e-1)+1 := by omega
    conv_lhs => rw [hep, pow_succ]
    push_cast
    have hdn : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
    field_simp
  rw [heq]
  have hh := Rat.den_dvd z ((v.den * p^(e-1) : ℕ) : ℤ)
  rw [Rat.divInt_eq_div] at hh
  exact_mod_cast hh

lemma rat_den_not_p (v : ℚ) (p : ℕ) (hp : Nat.Prime p) (h : (p:ℤ) ∣ v.num) :
    v.den.factorization p = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hf
  have hd : p ∣ v.den := (hp.dvd_iff_one_le_factorization v.den_ne_zero).2 hf
  have hn : p ∣ v.num.natAbs := by
    have hh := Int.natAbs_dvd_natAbs.mpr h
    simpa using hh
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes v.reduced hn hd)

lemma sub_one_den (v : ℚ) : (1-v).den ∣ v.den := by simp

lemma witness_den (S : Finset ℕ) (m p e : ℕ) (hm : 0 < m) (hp : Nat.Prime p) (he : 0 < e)
    (hS : ∀ x ∈ S, 0 < x ∧ x ≤ m) (hnum : (p:ℤ) ∣ (unitSum S).num) :
    let r := 1 - unitSum S / (p:ℚ)^e
    r.den.factorization p ≤ e-1 ∧
    ∀ q, Nat.Prime q → q ≠ p → q^r.den.factorization q ≤ m := by
  let v := unitSum S
  let r := 1 - v / (p:ℚ)^e
  change r.den.factorization p ≤ e-1 ∧ _
  have hdiv := (sub_one_den (v / (p:ℚ)^e)).trans (rat_cancel_p v p e hp he hnum)
  have hle (q : ℕ) (hq : Nat.Prime q) := (Nat.factorization_prime_le_iff_dvd (Rat.den_ne_zero r)
    (mul_ne_zero v.den_ne_zero (pow_ne_zero _ hp.ne_zero))).2 hdiv q hq
  have hle' (q : ℕ) (hq : Nat.Prime q) : r.den.factorization q ≤
      v.den.factorization q + (p^(e-1)).factorization q := by
    have h := hle q hq
    rwa [Nat.factorization_mul v.den_ne_zero (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply] at h
  constructor
  · simpa only [rat_den_not_p v p hp hnum, Nat.factorization_pow_self hp, zero_add] using hle' p hp
  · intro q hq hne
    change q^r.den.factorization q ≤ m
    apply (Nat.le_log_iff_pow_le hq.one_lt hm.ne').1
    apply (hle' q hq).trans
    rw [fact_pow p q (e-1) hp hne.symm, add_zero]
    apply sum_den_pow S _ q _ hq
    intro x hx
    have hd := (hq.pow_dvd_iff_le_factorization (Rat.den_ne_zero ((1:ℚ)/(x:ℚ)))).2
      (le_refl (((1:ℚ)/(x:ℚ)).den.factorization q))
    exact (Nat.le_log_iff_pow_le hq.one_lt hm.ne').2
      ((Nat.le_of_dvd (hS x hx).1 (hd.trans (recip_den x))).trans (hS x hx).2)

lemma coprod (T : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) (hq : Nat.Prime q)
    (hT : ∀ x ∈ T, Nat.Prime x) (hqn : q ∉ T) (g : ℕ) :
    (∏ x ∈ T, x^f x).Coprime (q^g) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [prod_insert hx]
    have h1 := hT x (mem_insert_self _ _)
    have hne : x ≠ q := by
      rintro rfl
      exact hqn (mem_insert_self _ _)
    have hcop : x.Coprime q := (Nat.coprime_primes h1 hq).2 hne
    exact ((hcop.pow_left _).pow_right _).mul_left
      (ih (fun y hy => hT y (mem_insert_of_mem hy)) (fun h => hqn (mem_insert_of_mem h)))

lemma decomp (T : Finset ℕ) (f : ℕ → ℕ)
    (hT : ∀ q ∈ T, Nat.Prime q) (z : ℤ) :
    ∃ a : ℕ → ℕ, ∃ k : ℤ, (∀ q ∈ T, a q < q^f q) ∧
      (z : ℚ) / ((∏ q ∈ T, q^f q : ℕ) : ℚ) =
        (k : ℚ) + ∑ q ∈ T, (a q : ℚ) / (q : ℚ)^f q := by
  induction T using Finset.induction_on generalizing z with
  | empty => exact ⟨fun _ => 0, z, by simp⟩
  | insert q T hqT ih =>
    have hq := hT q (mem_insert_self _ _)
    have hsub : ∀ x ∈ T, Nat.Prime x := fun x hx => hT x (mem_insert_of_mem hx)
    let d := ∏ x ∈ T, x^f x
    let u := q^f q
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => pow_ne_zero _ (hsub x hx).ne_zero
    have hu : u ≠ 0 := pow_ne_zero _ hq.ne_zero
    letI : NeZero u := ⟨hu⟩
    have hcop : d.Coprime u := coprod T f q hq hsub hqT _
    let c : ℕ := (((z : ZMod u) * (d : ZMod u)⁻¹)).val
    have hc : c < u := ZMod.val_lt _
    have he : (c : ZMod u) * (d : ZMod u) = (z : ZMod u) := by
      dsimp [c]
      rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm ((d : ZMod u)⁻¹),
        ZMod.coe_mul_inv_eq_one d hcop, mul_one]
    have hdiv : (u : ℤ) ∣ z - (c : ℤ) * d := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [he, sub_self]
    obtain ⟨v, hv⟩ := hdiv
    obtain ⟨a, k, ha, heq⟩ := ih hsub v
    let a' := Function.update a q c
    have ha' : ∀ x ∈ T, a' x = a x := fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx hqT) ..
    refine ⟨a', k, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa [a'] using hc
      · rw [ha' _ hx]
        exact ha _ hx
    · rw [prod_insert hqT, sum_insert hqT]
      change (z : ℚ) / ((u * d : ℕ) : ℚ) = (k : ℚ) +
        ((a' q : ℚ) / (q : ℚ)^f q + ∑ x ∈ T, (a' x : ℚ) / (x : ℚ)^f x)
      have hsum : (∑ x ∈ T, (a' x : ℚ) / (x : ℚ)^f x) = ∑ x ∈ T, (a x : ℚ) / (x : ℚ)^f x :=
        sum_congr rfl fun x hx => by rw [ha' x hx]
      have ha'q : a' q = c := Function.update_self _ _ _
      rw [ha'q, hsum, ← add_left_comm, ← heq]
      change (z : ℚ) / ((u * d : ℕ) : ℚ) = (c : ℚ) / (q : ℚ)^f q + (v : ℚ) / (d : ℚ)
      rw [← Nat.cast_pow, show q^f q = u from rfl]
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
      push_cast
      field_simp
      exact_mod_cast (show z = (d : ℤ) * c + u * v by linarith [hv, mul_comm (c:ℤ) (d:ℤ)])

lemma binaryRecip (d b a : ℕ) (hd : 0 < d) (ha : a < 2^(b+1)) :
    ∃ t : Finset ℕ, (∀ x ∈ t, ∃ j ≤ b, x = d * 2^j) ∧
      unitSum t = (a : ℚ) / ((d : ℚ) * 2^b) := by
  induction b generalizing a with
  | zero =>
    have h : a < 2 := ha
    interval_cases a
    · exact ⟨∅, by simp, by simp [unitSum]⟩
    · exact ⟨{d}, by simp, by simp [unitSum]⟩
  | succ b ih =>
    have hhalf : a / 2 < 2^(b+1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa [pow_succ] using ha
    obtain ⟨t, ht, ht'⟩ := ih _ hhalf
    have hb : d * 2^b.succ ∉ t := by
      intro hx
      obtain ⟨j, hj, he⟩ := ht _ hx
      have hpow : (2 : ℕ)^j < 2^b.succ := pow_lt_pow_right₀ (by decide) (by omega)
      have hh := Nat.mul_lt_mul_of_pos_left hpow hd
      omega
    have he : a = a / 2 * 2 + a % 2 := by have := Nat.mod_add_div a 2; omega
    have heq : (a : ℚ) / ((d : ℚ)*2^b.succ) =
        (↑(a / 2) : ℚ) / ((d : ℚ)*2^b) + (↑(a % 2) : ℚ) / ((d : ℚ)*2^b.succ) := by
      conv_lhs => rw [he, Nat.cast_add, Nat.cast_mul]
      rw [pow_succ]
      push_cast
      have hdn : (d : ℚ) ≠ 0 := by positivity
      field_simp
    have hm := Nat.mod_lt a (by decide : 0 < (2 : ℕ))
    by_cases hm0 : a % 2 = 0
    · refine ⟨t, ?_, ?_⟩
      · intro x hx
        obtain ⟨j, hj, h⟩ := ht x hx
        exact ⟨j, by omega, h⟩
      · rw [heq, hm0, Nat.cast_zero, zero_div, add_zero, ht']
    · have hm1 : a % 2 = 1 := by omega
      refine ⟨insert (d*2^b.succ) t, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨_, le_rfl, rfl⟩
        · obtain ⟨j, hj, h⟩ := ht x hx
          exact ⟨j, by omega, h⟩
      · unfold unitSum at ht' ⊢
        rw [sum_insert hb, ht', heq, hm1]
        push_cast
        exact add_comm _ _

lemma mixedRecip (r f b a : ℕ) (hr : Nat.Prime r) (hne : r ≠ 2)
    (hb : r ≤ 2^(b+1)) (ha : a < r^f) :
    ∃ t : Finset ℕ, (∀ x ∈ t, ∃ i ≤ f, 0 < i ∧ ∃ j ≤ b, x = r^i * 2^j) ∧
      unitSum t = (a : ℚ) / ((r : ℚ)^f * 2^b) := by
  induction f generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    exact ⟨∅, by simp, by simp [unitSum, h]⟩
  | succ f ih =>
    have hq : a/r < r^f := (Nat.div_lt_iff_lt_mul hr.pos).2 (by simpa [pow_succ] using ha)
    have hm := (Nat.mod_lt a hr.pos).trans_le hb
    obtain ⟨t, ht, ht'⟩ := ih _ hq
    obtain ⟨u, hu, hu'⟩ := binaryRecip (r^f.succ) b (a%r) (pow_pos hr.pos _) hm
    have hdis : Disjoint t u := by
      apply Finset.disjoint_left.mpr
      intro x hxt hxu
      obtain ⟨i, hi, _, j, _, h1⟩ := ht x hxt
      obtain ⟨k, _, h2⟩ := hu x hxu
      have he : i = f.succ := by
        have hx := congrArg (fun n : ℕ => n.factorization r) (h1.symm.trans h2)
        simp [fact_grid, hr, hne.symm] at hx
        exact hx
      omega
    refine ⟨t ∪ u, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨i, hi, hp, j, hj, h⟩ := ht x hx
        exact ⟨i, by omega, hp, j, hj, h⟩
      · obtain ⟨j, hj, h⟩ := hu x hx
        exact ⟨_, le_rfl, Nat.succ_pos _, j, hj, h⟩
    · unfold unitSum at ht' hu' ⊢
      rw [sum_union hdis, ht', hu']
      have he : a = a / r * r + a % r := by simpa [add_comm, mul_comm] using (Nat.mod_add_div a r).symm
      conv_rhs => rw [he, Nat.cast_add, Nat.cast_mul]
      push_cast
      rw [pow_succ]
      have hrn : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
      field_simp

lemma gridUnion (T : Finset ℕ) (f a : ℕ → ℕ) (b : ℕ)
    (hT : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2 ∧ q ≤ 2^(b+1) ∧ a q < q^f q) :
    ∃ s : Finset ℕ, (∀ x ∈ s, ∃ q ∈ T, ∃ i ≤ f q, 0 < i ∧ ∃ j ≤ b, x = q^i * 2^j) ∧
      unitSum s = (∑ q ∈ T, (a q : ℚ)/(q:ℚ)^f q) / 2^b := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [unitSum]⟩
  | insert q T hqT ih =>
    obtain ⟨hp,hne,hb,ha⟩ := hT q (mem_insert_self q T)
    obtain ⟨s,hs,hss⟩ := ih (fun x hx => hT x (mem_insert_of_mem hx))
    obtain ⟨t,ht,htt⟩ := mixedRecip q (f q) b (a q) hp hne hb ha
    have hd : Disjoint t s := by
      apply disjoint_left.mpr
      intro x hxt hxs
      obtain ⟨i, _, hip, j, _, hx1⟩ := ht x hxt
      obtain ⟨r, hrT, k, _, _, l, _, hx2⟩ := hs x hxs
      have hr := (hT r (mem_insert_of_mem hrT)).1
      have hne' : r ≠ q := fun h => hqT (h ▸ hrT)
      have hh := congrArg (fun n : ℕ => n.factorization q) (hx1.symm.trans hx2)
      simp [fact_grid, hp, hr, hne.symm, hne'] at hh
      omega
    refine ⟨t ∪ s, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact ⟨q, mem_insert_self _ _, ht x hx⟩
      · obtain ⟨r, hr, hrest⟩ := hs x hx
        exact ⟨r, mem_insert_of_mem hr, hrest⟩
    · unfold unitSum at hss htt ⊢
      rw [sum_union hd, hss, htt, sum_insert hqT, add_div, div_div]

def Grid (r : ℚ) (b x : ℕ) : Prop :=
  (∃ j ≤ b, x = 2^j) ∨ ∃ q, Nat.Prime q ∧ q ≠ 2 ∧
    ∃ i ≤ r.den.factorization q, 0 < i ∧ ∃ j ≤ b, x = q^i * 2^j

lemma grid_pos {r : ℚ} {b x : ℕ} (h : Grid r b x) : 0 < x := by
  rcases h with ⟨j, _, rfl⟩ | ⟨q,hq,_,i,_,_,j,_,rfl⟩
  · positivity
  · exact mul_pos (pow_pos hq.pos _) (by positivity)

lemma representation (M b p : ℕ) (u : ℚ) (hu0 : 0 < u) (hM : 2 ≤ M)
    (hb : Nat.log 2 M ≤ b) (h2 : (1-u).den.factorization 2 ≤ b)
    (hqM : ∀ q ∈ (1-u).den.primeFactors, q ≠ 2 → q ≤ M)
    (hk : ∀ q ∈ (1-u).den.primeFactors, q ≠ 2 → q ≠ p → q^((1-u).den.factorization q) ≤ M)
    (hu : u ≤ harm M / (M : ℚ))
    (hex : (∀ q ∈ (1-u).den.primeFactors, q ≠ 2 → q^((1-u).den.factorization q) ≤ M) ∨
      u ≤ harm M / ((M : ℚ)+1)) :
    ∃ t : Finset ℕ, (∀ x ∈ t, Grid (1-u) b x) ∧ unitSum t = 1-u := by
  let r := 1-u
  let f := r.den.factorization
  let T := r.den.primeFactors.erase 2
  let D := ∏ q ∈ T, q^f q
  have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)
  have hsub : T ⊆ oddPrimes M := fun q hq => mem_oddPrimes.mpr
    ⟨hqM q (mem_of_mem_erase hq) (ne_of_mem_erase hq), hT q hq, ne_of_mem_erase hq⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hT q hq).ne_zero
  have hden : r.den = 2^f 2 * D := by
    have hh := Nat.prod_primeFactors_pow_factorization r.den_ne_zero
    change r.den = ∏ q ∈ r.den.primeFactors, q^f q at hh
    by_cases hx : 2 ∈ r.den.primeFactors
    · rw [← insert_erase hx, prod_insert (notMem_erase _ _)] at hh
      exact hh
    · have hf : f 2 = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro ht
        have hd := (Nat.prime_two.dvd_iff_one_le_factorization r.den_ne_zero).2 ht
        exact hx (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,r.den_ne_zero⟩)
      simpa only [D, T, erase_eq_of_notMem hx, hf, pow_zero, one_mul] using hh
  let z : ℤ := r.num * 2^(b-f 2)
  have hr : r = ((z : ℚ) / (D : ℚ)) / 2^b := by
    have hDb : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have hb2 : f 2 ≤ b := h2
    have hb' : b = (b-f 2)+f 2 := by omega
    have heq : (2:ℚ)^b = 2^(b-f 2)*2^(f 2) := by conv_lhs => rw [hb', pow_add]
    conv_lhs => rw [← Rat.num_div_den r, hden]
    dsimp only [z]
    push_cast
    rw [heq]
    field_simp
  obtain ⟨a,k,ha,hdc⟩ := decomp T f hT z
  change (z : ℚ) / (D : ℚ) = (k : ℚ) + ∑ q ∈ T, (a q : ℚ)/(q:ℚ)^f q at hdc
  rw [hdc, add_div] at hr
  have hbgt : M < 2^(b+1) := (Nat.lt_pow_succ_log_self (by decide) M).trans_le
    (pow_le_pow_right₀ (by decide) (Nat.add_le_add_right hb 1))
  obtain ⟨t1, ht1, hs1⟩ := gridUnion T f a b fun q hq =>
    ⟨hT q hq, ne_of_mem_erase hq, ((mem_oddPrimes.mp (hsub hq)).1.trans hbgt.le), ha q hq⟩
  have hbudget := budget M b p T f a u hM hb hsub ha
    (fun q hq => hk q (mem_of_mem_erase hq) (ne_of_mem_erase hq)) hu
    (hex.imp_left fun hx q hq => hx q (mem_of_mem_erase hq) (ne_of_mem_erase hq))
  rw [← hs1] at hbudget hr
  have hs1n : 0 ≤ unitSum t1 := sum_nonneg fun _ _ => by positivity
  have hK : (0 : ℚ) < 2^b := by positivity
  have hk0 : (0 : ℤ) ≤ k := by
    have hh : (0:ℚ) ≤ (k : ℚ)/2^b := by change 1-u = _ at hr; linarith
    have hh' := (le_div_iff₀ hK).1 hh
    rw [zero_mul] at hh'
    exact_mod_cast hh'
  have hcast : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  have hkK : k.toNat < 2^b := by
    have hh : (k:ℚ) / 2^b < 1 := by change 1-u = _ at hr; linarith
    have hh' := (div_lt_iff₀ hK).1 hh
    rw [one_mul, ← hcast] at hh'
    exact_mod_cast hh'
  have hk' : k.toNat < 2^(b+1) := hkK.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  obtain ⟨t0, ht0, hs0⟩ := binaryRecip 1 b k.toNat (by decide) hk'
  have hdis : Disjoint t0 t1 := by
    apply disjoint_left.mpr
    intro x hx0 hx1
    obtain ⟨j,_,h1⟩ := ht0 x hx0
    obtain ⟨q,hq,i,_,hi,l,_,h2⟩ := ht1 x hx1
    have heq : x = 2^j := by simpa only [one_mul] using h1
    have hh := congrArg (fun n : ℕ => n.factorization q) (heq.symm.trans h2)
    have hne := (ne_of_mem_erase hq).symm
    rw [fact_pow 2 q j Nat.prime_two hne, fact_grid q i l q (hT q hq), if_pos rfl, if_neg hne, add_zero] at hh
    omega
  refine ⟨t0 ∪ t1, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j,hj,he⟩ := ht0 x hx
      exact Or.inl ⟨j,hj,by simpa using he⟩
    · obtain ⟨q,hq,i,hi,hi',j,hj,he⟩ := ht1 x hx
      exact Or.inr ⟨q,hT q hq,ne_of_mem_erase hq,i,hi,hi',j,hj,he⟩
  · simp only [Nat.cast_one, one_mul] at hs0
    rw [hcast] at hs0
    change _ = r
    rw [hr, ← hs0]
    exact sum_union hdis

lemma harm_ge_one {M : ℕ} (hM : 1 ≤ M) : 1 ≤ harm M := by
  unfold harm
  have h : (1:ℕ) ∈ range (M+1) := mem_range.mpr (by omega)
  simpa using (single_le_sum (f := fun i : ℕ => (1:ℚ)/(i:ℚ)) (fun i hi => by positivity) h)

lemma unitSum_le_harm {S : Finset ℕ} {M : ℕ} (hs : ∀ x ∈ S, x ≤ M) : unitSum S ≤ harm M := by
  apply sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := hs x hx; omega))
  intro x hx hx'
  positivity

lemma unitSum_pos {S : Finset ℕ} (hn : S.Nonempty) (hs : ∀ x ∈ S, 0 < x) : 0 < unitSum S := by
  exact sum_pos (fun x hx => one_div_pos.mpr (by exact_mod_cast hs x hx)) hn

lemma unitSum_scale (S : Finset ℕ) (P : ℕ) (hP : 0 < P) :
    unitSum (S.image (P * ·)) = unitSum S / (P : ℚ) := by
  unfold unitSum
  rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hP h), sum_div]
  apply sum_congr rfl
  intro x hx
  rw [Nat.cast_mul, div_div, mul_comm]

lemma assemble (S t : Finset ℕ) (n : ℕ) (hn : n ∈ S) (hs : ∀ x ∈ S, 0 < x ∧ x ≤ n)
    (ht : ∀ x ∈ t, 0 < x ∧ x ≤ n) (hd : Disjoint S t) (he : unitSum S + unitSum t = 1) :
    S_oeis_a092671.InA092671 n := by
  refine ⟨S∪t, ?_, mem_union_left _ hn, (sum_union hd).trans he⟩
  intro x hx
  exact mem_Icc.mpr ((mem_union.mp hx).elim (hs x) (ht x))

lemma big_den (n P : ℕ) (hP : 0 < P)
    (hmax : ∀ q, IsPrimePow q → q ∣ n → q ≤ P) :
    ∀ q, Nat.Prime q → q^((1-1/(n:ℚ)).den.factorization q) ≤ P := by
  intro q hq
  let r := 1-1/(n:ℚ)
  change q^r.den.factorization q ≤ P
  by_cases hp : 0 < r.den.factorization q
  · apply hmax _ (ipow q _ hq hp)
    exact ((hq.pow_dvd_iff_le_factorization r.den_ne_zero).2 le_rfl).trans
      ((sub_one_den _).trans (recip_den n))
  · rw [show r.den.factorization q = 0 by omega, pow_zero]
    exact hP

lemma prime_le_pow_factor {d q : ℕ} (hq : q ∈ d.primeFactors) : q ≤ q^d.factorization q := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hq
  have hf := (hp.dvd_iff_one_le_factorization hn).1 hd
  simpa using (pow_le_pow_right₀ hp.one_lt.le hf : q^1 ≤ q^d.factorization q)

lemma grid_upper {r : ℚ} {b x P : ℕ} (hx : Grid r b x)
    (hP : 1 ≤ P) (hF : ∀ q, Nat.Prime q → q^r.den.factorization q ≤ P) : x ≤ P * 2^b := by
  rcases hx with ⟨j,hj,rfl⟩ | ⟨q,hq,_,i,hi,_,j,hj,rfl⟩
  · exact (pow_le_pow_right₀ (by decide) hj).trans (by simpa using Nat.mul_le_mul_right (2^b) hP)
  · exact Nat.mul_le_mul ((pow_le_pow_right₀ hq.one_lt.le hi).trans (hF q hq))
      (pow_le_pow_right₀ (by decide) hj)

lemma big_case (P m : ℕ) (hP : 2 ≤ P) (hm : P < m)
    (hmax : ∀ q, IsPrimePow q → q ∣ P*m → q ≤ P) :
    S_oeis_a092671.InA092671 (P*m) := by
  let n := P*m
  let u : ℚ := 1/(n:ℚ)
  let b := Nat.log 2 P
  have hnp : P < n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < m by omega) (show 0 < P by omega)
    simpa [n] using h
  have hnQ : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hPq : (0:ℚ) < P := by exact_mod_cast (show 0 < P by omega)
  have hu : u ≤ harm P / (P:ℚ) := by
    apply (one_div_le_one_div_of_le hPq (by exact_mod_cast hnp.le)).trans
    exact div_le_div_of_nonneg_right (harm_ge_one (by omega)) hPq.le
  have hden := big_den n P (by omega) hmax
  have h2 : (1-u).den.factorization 2 ≤ b :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (hden 2 Nat.prime_two)
  have hh : ∀ q ∈ (1-u).den.primeFactors, q ≠ 2 → q^((1-u).den.factorization q) ≤ P :=
    fun q hq _ => hden q (Nat.prime_of_mem_primeFactors hq)
  obtain ⟨t,ht,hs⟩ := representation P b 2 u (one_div_pos.mpr hnQ) hP le_rfl h2
    (fun q hq hne => (prime_le_pow_factor hq).trans (hh q hq hne))
    (fun q hq hne _ => hh q hq hne) hu (Or.inl hh)
  have hlt : ∀ x ∈ t, x < n := by
    intro x hx
    have hb : 2^b ≤ P := Nat.pow_log_le_self 2 (by omega)
    exact (grid_upper (ht x hx) (by omega) hden).trans_lt
      (Nat.mul_lt_mul_of_pos_left (hb.trans_lt hm) (by omega))
  apply assemble {n} t n (mem_singleton_self _) ?_ (fun x hx => ⟨grid_pos (ht x hx), (hlt x hx).le⟩) ?_ ?_
  · intro x hx
    rw [mem_singleton.mp hx]
    omega
  · apply disjoint_left.mpr
    intro x hx hx'
    rw [mem_singleton.mp hx] at hx'
    exact (lt_irrefl _) (hlt _ hx')
  · rw [hs, show unitSum {n} = u by simp [unitSum, u]]
    ring

lemma small_case (p e m : ℕ) (hp : Nat.Prime p) (he : 0 < e) (hm : 2 ≤ m) (hmP : m < p^e)
    (S : Finset ℕ) (hmS : m ∈ S) (hS : ∀ x ∈ S, 0 < x ∧ x ≤ m)
    (hnum : (p:ℤ) ∣ (unitSum S).num) :
    S_oeis_a092671.InA092671 (p^e*m) := by
  let P := p^e
  let n := P*m
  let M := max m p
  let b := max (Nat.log 2 M) (if p=2 then e-1 else 0)
  let u := unitSum S / (p:ℚ)^e
  let r := 1-u
  have hM : 2 ≤ M := hm.trans (le_max_left _ _)
  have hMp : 0 < M := by omega
  have hP : 0 < P := pow_pos hp.pos _
  have hpP : p ≤ P := by
    simpa [P] using (pow_le_pow_right₀ hp.one_lt.le (show 1 ≤ e by omega) : p^1 ≤ p^e)
  have hMP : M ≤ P := max_le hmP.le hpP
  have hb : Nat.log 2 M ≤ b := le_max_left _ _
  have hb0 : (2:ℕ)^Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 hMp.ne'
  have hbP : 2^b ≤ P := by
    dsimp [b]
    rcases le_total (Nat.log 2 M) (if p=2 then e-1 else 0) with h | h
    · rw [max_eq_right h]
      split_ifs with h2
      · subst p
        exact pow_le_pow_right₀ (by decide) (by omega)
      · simpa using (show 1 ≤ P by omega)
    · rw [max_eq_left h]
      exact hb0.trans hMP
  have hbmul (h : p ≠ 2) : 2^b ≤ p*m := by
    have hblog : b = Nat.log 2 M := by simp [b,h]
    rw [hblog]
    exact hb0.trans (max_le (by simpa using Nat.mul_le_mul_right m (show 1 ≤ p from hp.pos))
      (by simpa using Nat.mul_le_mul_left p (show 1 ≤ m by omega)))
  have hb2 : p=2 → b < e := by
    intro h
    have hMm : M=m := max_eq_left (h.symm ▸ hm)
    have hl : Nat.log 2 M < e := by
      apply (Nat.log_lt_iff_lt_pow (by decide) hMp.ne').2
      simpa [hMm, ← h] using hmP
    dsimp [b]
    rw [if_pos h]
    exact max_lt hl (by omega)
  obtain ⟨hdp,hdq⟩ := witness_den S m p e (by omega) hp he hS hnum
  change r.den.factorization p ≤ e-1 at hdp
  change ∀ q, Nat.Prime q → q ≠ p → q^r.den.factorization q ≤ m at hdq
  have h2 : r.den.factorization 2 ≤ b := by
    by_cases h : p=2
    · rw [h] at hdp
      exact hdp.trans (by simp [b,h])
    · exact ((Nat.le_log_iff_pow_le (by decide) hMp.ne').2
        ((hdq 2 Nat.prime_two (Ne.symm h)).trans (le_max_left _ _))).trans hb
  have huP : (0:ℚ) < (P:ℚ) := by exact_mod_cast hP
  have hu0 : 0 < u := div_pos (unitSum_pos ⟨_,hmS⟩ (fun x hx => (hS x hx).1)) (by simpa [P] using huP)
  have hsum : unitSum S ≤ harm M := unitSum_le_harm (fun x hx => (hS x hx).2.trans (le_max_left _ _))
  have hhn : 0 ≤ harm M := (zero_le_one.trans (harm_ge_one (by omega)))
  have huB : u ≤ harm M / (P:ℚ) := by
    have hh := div_le_div_of_nonneg_right hsum huP.le
    simpa [u, P] using hh
  have hu : u ≤ harm M / (M:ℚ) := huB.trans
    (div_le_div_of_nonneg_left hhn (by exact_mod_cast hMp) (by exact_mod_cast hMP))
  have hk : ∀ q, Nat.Prime q → q ≠ p → q^r.den.factorization q ≤ M :=
    fun q hq hne => (hdq q hq hne).trans (le_max_left _ _)
  have hqM : ∀ q ∈ r.den.primeFactors, q ≠ 2 → q ≤ M := by
    intro q hq _
    by_cases h : q=p
    · exact h ▸ le_max_right m p
    · exact (prime_le_pow_factor hq).trans (hk q (Nat.prime_of_mem_primeFactors hq) h)
  have hex : (∀ q ∈ r.den.primeFactors, q ≠ 2 → q^r.den.factorization q ≤ M) ∨
      u ≤ harm M / ((M:ℚ)+1) := by
    by_cases h : M < P
    · right
      exact huB.trans (div_le_div_of_nonneg_left hhn (by positivity)
        (by exact_mod_cast (show M+1 ≤ P by omega)))
    · left
      have hPe : p^e = p := by
        have hMP' : M=P := by omega
        dsimp [M] at hMP'
        rcases le_total m p with h | h
        · rw [max_eq_right h] at hMP'
          exact hMP'.symm
        · rw [max_eq_left h] at hMP'
          omega
      have he' : e ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (by rw [hPe,pow_one])
      intro q hq _
      by_cases hqp : q=p
      · subst q
        rw [show r.den.factorization p = 0 by omega, pow_zero]
        omega
      · exact hk q (Nat.prime_of_mem_primeFactors hq) hqp
  obtain ⟨t,ht,hs⟩ := representation M b p u hu0 hM hb h2 hqM
    (fun q hq _ => hk q (Nat.prime_of_mem_primeFactors hq)) hu hex
  have hupper : ∀ x ∈ t, x ≤ n := by
    intro x hx
    rcases ht x hx with ⟨j,hj,rfl⟩ | ⟨q,hq,hqn,i,hi,_,j,hj,rfl⟩
    · exact ((pow_le_pow_right₀ (by decide) hj).trans hbP).trans
        (by simpa [n] using Nat.mul_le_mul_left P (show 1 ≤ m by omega))
    · have hj' : 2^j ≤ 2^b := pow_le_pow_right₀ (by decide) hj
      by_cases h : q=p
      · subst q
        have hh := Nat.mul_le_mul (pow_le_pow_right₀ hp.one_lt.le (hi.trans hdp)) (hj'.trans (hbmul hqn))
        rwa [← mul_assoc, ← pow_succ, show e-1+1=e by omega] at hh
      · have hi' := (pow_le_pow_right₀ hq.one_lt.le hi).trans (hdq q hq h)
        simpa [n, mul_comm] using Nat.mul_le_mul hi' (hj'.trans hbP)
  have hnot : ∀ x ∈ t, ¬ P ∣ x := by
    intro x hx hd
    have hf : e ≤ x.factorization p := (hp.pow_dvd_iff_le_factorization (grid_pos (ht x hx)).ne').1 hd
    rcases ht x hx with ⟨j,hj,rfl⟩ | ⟨q,hq,hqn,i,hi,_,j,hj,rfl⟩
    · by_cases h : p=2
      · have hlt := hb2 h
        rw [h, Nat.factorization_pow_self Nat.prime_two] at hf
        omega
      · rw [fact_pow 2 p j Nat.prime_two (Ne.symm h)] at hf
        omega
    · rw [fact_grid q i j p hq] at hf
      by_cases h : p=2
      · have hlt := hb2 h
        have hh : q ≠ p := h.symm ▸ hqn
        rw [if_neg hh, if_pos h.symm, zero_add] at hf
        omega
      · rw [if_neg (Ne.symm h), add_zero] at hf
        by_cases hh : q=p
        · rw [if_pos hh] at hf
          subst q
          have hle : i ≤ e-1 := hi.trans hdp
          omega
        · rw [if_neg hh] at hf
          omega
  refine assemble (S.image (P * ·)) t n (mem_image.mpr ⟨m,hmS,rfl⟩) ?_
    (fun x hx => ⟨grid_pos (ht x hx),hupper x hx⟩) ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨mul_pos hP (hS y hy).1, Nat.mul_le_mul_left _ (hS y hy).2⟩
  · exact disjoint_left.mpr fun x hx hxt => hnot x hxt (by obtain ⟨y,_,rfl⟩ := mem_image.mp hx; exact ⟨y,rfl⟩)
  · rw [hs, unitSum_scale S P hP]
    have hh : unitSum S / (P:ℚ) = u := by simp [u,P]
    rw [hh]
    ring

lemma num_mul_pow (v : ℚ) (p e : ℕ) (hp : Nat.Prime p)
    (h : v.den.factorization p < e) : (p : ℤ) ∣ (v * (p:ℚ)^e).num := by
  let k := v.den.factorization p
  let d := v.den / p^k
  have hdvd : p^k ∣ v.den := (hp.pow_dvd_iff_le_factorization v.den_ne_zero).2 le_rfl
  have hd : p^k * d = v.den := Nat.mul_div_cancel' hdvd
  have hdn : d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hd
    exact v.den_ne_zero hd.symm
  have hnp : ¬ p ∣ d := by
    intro hh
    have hh' : p^(k+1) ∣ v.den := by
      rw [← hd, pow_succ]
      exact Nat.mul_dvd_mul_left _ hh
    have := (hp.pow_dvd_iff_le_factorization v.den_ne_zero).1 hh'
    change k+1 ≤ k at this
    omega
  let z : ℤ := v.num * (p:ℤ)^(e-k)
  have he : e = e-k+k := by change k < e at h; omega
  have hh : v * (p:ℚ)^e = Rat.divInt z (d:ℤ) := by
    rw [Rat.divInt_eq_div]
    conv_lhs => rw [← Rat.num_div_den v, ← hd, he, pow_add]
    dsimp only [z]
    push_cast
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hdn
    field_simp
  obtain ⟨c, hc, hcd⟩ := Rat.num_den_mk (by exact_mod_cast hdn : (d:ℤ) ≠ 0) hh
  have hpz : (p:ℤ) ∣ z := by
    have hpos : 0 < e-k := by change k < e at h; omega
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hpos.ne') _
  have hpabs : p ∣ c.natAbs * (v * (p:ℚ)^e).num.natAbs := by
    have hh := Int.natAbs_dvd_natAbs.mpr hpz
    simpa only [hc, Int.natAbs_mul, Int.natAbs_natCast] using hh
  rcases hp.dvd_mul.mp hpabs with hc' | hn
  · exfalso
    apply hnp
    have hh := congrArg Int.natAbs hcd
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hh
    rw [hh]
    exact dvd_mul_of_dvd_left hc' _
  · apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using hn

lemma necessity (n p e : ℕ) (hp : Nat.Prime p) (he : 0 < e) (hd : p^e ∣ n)
    (hs : S_oeis_a092671.InA092671 n) :
    ∃ T ⊆ Ico 1 (n / p^e),
      (p:ℤ) ∣ (1 / ((n / p^e : ℕ) : ℚ) + unitSum T).num := by
  obtain ⟨S, hS, hn, hsum⟩ := hs
  let P := p^e
  let m := n / P
  have hP : 0 < P := pow_pos hp.pos _
  let A := S.filter fun x => P ∣ x
  let B := S.filter fun x => ¬ P ∣ x
  let J := A.image fun x => x / P
  have hmJ : m ∈ J := mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,hd⟩,rfl⟩
  have hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ m := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨hxS,hxP⟩ := mem_filter.mp hx
    obtain ⟨hx1,hxn⟩ := mem_Icc.mp (hS hxS)
    have hh : P * (x / P) = x := Nat.mul_div_cancel' hxP
    refine ⟨?_, Nat.div_le_div_right hxn⟩
    by_contra! hz
    rw [Nat.lt_one_iff.mp hz, mul_zero] at hh
    omega
  have hA : J.image (P * ·) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      rwa [Nat.mul_div_cancel' (mem_filter.mp hy).2]
    · intro hx
      exact mem_image.mpr ⟨x / P, mem_image.mpr ⟨x,hx,rfl⟩,
        Nat.mul_div_cancel' (mem_filter.mp hx).2⟩
  have hpart : unitSum A + unitSum B = 1 := by
    unfold unitSum
    rw [show A = S.filter (fun x => P ∣ x) from rfl,
      show B = S.filter (fun x => ¬ P ∣ x) from rfl, sum_filter_add_sum_filter_not]
    exact hsum
  have hf : (unitSum B).den.factorization p ≤ e-1 := by
    apply sum_den_pow B _ p _ hp
    intro x hx
    obtain ⟨hxS,hxP⟩ := mem_filter.mp hx
    have hx0 : x ≠ 0 := by have := (mem_Icc.mp (hS hxS)).1; omega
    have hle := (Nat.factorization_prime_le_iff_dvd (Rat.den_ne_zero _) hx0).2 (recip_den x) p hp
    have hlt : x.factorization p < e := lt_of_not_ge (fun h => hxP ((hp.pow_dvd_iff_le_factorization hx0).2 h))
    omega
  have hv : (1-unitSum B).den.factorization p < e := by
    have hh := (Nat.factorization_prime_le_iff_dvd (Rat.den_ne_zero _) (unitSum B).den_ne_zero).2
      (sub_one_den (unitSum B)) p hp
    omega
  have hEq : unitSum J = (1-unitSum B) * (p:ℚ)^e := by
    rw [← hA, unitSum_scale J P hP] at hpart
    have hPQ : (0:ℚ) < P := by exact_mod_cast hP
    have hh : unitSum J / (P:ℚ) = 1-unitSum B := by linarith
    simpa only [P, Nat.cast_pow] using (div_eq_iff hPQ.ne').mp hh
  refine ⟨J.erase m, ?_, ?_⟩
  · intro j hj
    have hj' := hJ j (mem_of_mem_erase hj)
    have hj'' := ne_of_mem_erase hj
    change j ∈ Ico 1 m
    exact mem_Ico.mpr ⟨hj'.1, by omega⟩
  · change (p:ℤ) ∣ (1 / (m:ℚ) + unitSum (J.erase m)).num
    have hj : unitSum J = 1 / (m:ℚ) + unitSum (J.erase m) := by
      unfold unitSum
      conv_lhs => rw [← insert_erase hmJ, sum_insert (notMem_erase _ _)]
    rw [← hj, hEq]
    exact num_mul_pow _ p e hp hv

end OMA
open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a092671.main := by
  intro n hn p e hp he hG
  have hd : p^e ∣ n := hG.1.1
  have hmax : ∀ q, IsPrimePow q → q ∣ n → q ≤ p^e := fun q hq h => hG.2 ⟨h,hq⟩
  constructor
  · exact OMA.necessity n p e hp he hd
  · intro hw
    let m := n / p^e
    change ∃ T ⊆ Ico 1 m, (p:ℤ) ∣ (1 / (m:ℚ) + OMA.unitSum T).num at hw
    have hnp : 0 < n := by omega
    have hnm : p^e*m = n := Nat.mul_div_cancel' hd
    have hm : 0 < m := by
      by_contra h
      have hz : m=0 := Nat.eq_zero_of_not_pos h
      rw [hz,mul_zero] at hnm
      exact hnp.ne' hnm.symm
    have hne : m ≠ p^e := by
      intro h
      have hpd : p^(e+1) ∣ n := by
        rw [← hnm, h, ← pow_add]
        exact Nat.pow_dvd_pow p (by omega)
      have hh := hmax _ (OMA.ipow p _ hp (by omega)) hpd
      exact (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _))) hh
    by_cases hP : p^e < m
    · have hp2 : 2 ≤ p^e := hp.two_le.trans (by simpa using
        (pow_le_pow_right₀ hp.one_lt.le (show 1 ≤ e by omega) : p^1 ≤ p^e))
      rw [← hnm]
      exact OMA.big_case _ _ hp2 hP (by simpa only [hnm] using hmax)
    · obtain ⟨s,hs,hnum⟩ := hw
      have hs' : ∀ x ∈ s, 0 < x ∧ x < m := fun x hx => mem_Ico.mp (hs hx)
      have hms : m ∉ s := fun h => (lt_irrefl _) (hs' m h).2
      have hm2 : 2 ≤ m := by
        by_contra! hh
        have h1 : m=1 := by omega
        have hz : s=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by have := hs' x hx; omega)
        have hpd : (p:ℤ) ∣ 1 := by simpa [hz,h1, OMA.unitSum] using hnum
        exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hpd))
      let S := insert m s
      have hnum' : (p:ℤ) ∣ (OMA.unitSum S).num := by
        simpa only [OMA.unitSum,S,sum_insert hms] using hnum
      have hS : ∀ x ∈ S, 0 < x ∧ x ≤ m := by
        intro x hx
        rcases mem_insert.mp hx with h | h
        · subst x
          exact ⟨hm,le_rfl⟩
        · exact ⟨(hs' x h).1,(hs' x h).2.le⟩
      rw [← hnm]
      exact OMA.small_case p e m hp he hm2 (by omega) S (mem_insert_self _ _) hS hnum'