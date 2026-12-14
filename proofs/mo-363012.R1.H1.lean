import OMAReductions.R_mo_363012_R1

-- Step mo-363012.R1.H1: hypothesis H1 of reduction mo-363012.R1
-- Credit: @pankajarm (maha2)
-- Finite anchored prime-sieve proof for all 2 <= x and 2 <= y <= 390.

namespace OMA.Maha2_mo_363012_R1_H1

open OMA.S_mo_363012

private def isTwin (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

private instance (p : ℕ) : Decidable (isTwin p) := by
  unfold isTwin
  infer_instance

private lemma pi2_mono : Monotone pi2 := by
  intro a b hab
  unfold pi2
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

private lemma pi2_add_eq (x y : ℕ) :
    pi2 (x + y) = pi2 x + ((Finset.Ioc x (x + y)).filter isTwin).card := by
  unfold pi2
  have hunion : Finset.range (x + y + 1) = Finset.range (x + 1) ∪ Finset.Ioc x (x + y) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (x + 1)) (Finset.Ioc x (x + y)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Ioc] at hk2
    omega
  have hdisjF : Disjoint ((Finset.range (x + 1)).filter isTwin)
      ((Finset.Ioc x (x + y)).filter isTwin) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
  change ((Finset.range (x + y + 1)).filter isTwin).card =
    ((Finset.range (x + 1)).filter isTwin).card + ((Finset.Ioc x (x + y)).filter isTwin).card
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisjF]

private def okMod (p t k : ℕ) : Bool :=
  (t + k) % p != 0 && (t + k + 2) % p != 0

private def ok30 (r k : ℕ) : Bool :=
  okMod 2 r k && okMod 3 r k && okMod 5 r k

private def baseList (r L : ℕ) : List ℕ :=
  (List.range L).filter (ok30 r)

private def sieveCheck : List ℕ → List ℕ → ℕ → Bool
  | [], surv, lim => decide (surv.length ≤ lim)
  | p :: ps, surv, lim =>
    if surv.length ≤ lim then true
    else (List.range p).all fun t =>
      if t == 0 || t + 2 == p then true
      else sieveCheck ps (surv.filter (okMod p t)) lim

private lemma sieveCheck_sound :
    ∀ (ps : List ℕ) (surv : List ℕ) (lim a : ℕ),
      (∀ p ∈ ps, 2 < p ∧ a % p ≠ 0 ∧ (a + 2) % p ≠ 0) →
      sieveCheck ps surv lim = true →
      (surv.filter fun k => ps.all fun p => okMod p (a % p) k).length ≤ lim
  | [], surv, lim, _, _, hok => by
    simp only [List.all_nil, List.filter_true]
    simpa [sieveCheck] using hok
  | p :: ps, surv, lim, a, ha, hok => by
    unfold sieveCheck at hok
    by_cases hle : surv.length ≤ lim
    · exact le_trans (List.length_filter_le _ _) hle
    · rw [if_neg hle] at hok
      have hp := ha p (by simp)
      have ht_mem : a % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt a (by omega))
      have hall := List.all_eq_true.mp hok (a % p) ht_mem
      have ht0 : (a % p == 0) = false := beq_false_of_ne hp.2.1
      have ht2 : (a % p + 2 == p) = false := by
        apply beq_false_of_ne
        intro heq
        have hdiv : (a + 2) % p = 0 := by
          rw [← Nat.mod_add_mod, heq, Nat.mod_self]
        exact hp.2.2 hdiv
      rw [ht0, ht2] at hall
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hall
      have ih := sieveCheck_sound ps (surv.filter (okMod p (a % p))) lim a
        (fun q hq => ha q (by simp [hq])) hall
      have hfilt :
          (surv.filter fun k => (p :: ps).all fun q => okMod q (a % q) k) =
          (surv.filter (okMod p (a % p))).filter fun k => ps.all fun q => okMod q (a % q) k := by
        rw [List.filter_filter]
        congr 1
        funext k
        simp [List.all_cons, Bool.and_comm]
      rw [hfilt]
      exact ih

private lemma twin_not_dvd {a p : ℕ} (ha : isTwin a) (hp : p.Prime) (hlt : p < a) :
    a % p ≠ 0 ∧ (a + 2) % p ≠ 0 := by
  constructor
  · intro h0
    have hd : p ∣ a := Nat.dvd_of_mod_eq_zero h0
    rcases ha.1.eq_one_or_self_of_dvd p hd with rfl | rfl
    · exact hp.ne_one rfl
    · omega
  · intro h0
    have hd : p ∣ a + 2 := Nat.dvd_of_mod_eq_zero h0
    rcases ha.2.eq_one_or_self_of_dvd p hd with rfl | rfl
    · exact hp.ne_one rfl
    · omega

private lemma okMod_of_twin {a q p : ℕ} (haq : a ≤ q) (hq : isTwin q) (hp : p.Prime) (hlt : p < q) :
    okMod p (a % p) (q - a) = true := by
  have hnd := twin_not_dvd hq hp hlt
  have h1 : (a % p + (q - a)) % p = q % p := by
    rw [Nat.mod_add_mod, Nat.add_sub_cancel' haq]
  have h2 : (a % p + (q - a) + 2) % p = (q + 2) % p := by
    have : a % p + (q - a) + 2 = a % p + (q - a + 2) := by omega
    rw [this, Nat.mod_add_mod]
    congr 1
    omega
  unfold okMod
  rw [h1, h2]
  simp [hnd.1, hnd.2]

private lemma ok30_of_twin {a q : ℕ} (haq : a ≤ q) (hq : isTwin q) (hlt : 5 < q) :
    ok30 (a % 30) (q - a) = true := by
  have hnd2 := twin_not_dvd hq (by decide : Nat.Prime 2) (by omega)
  have hnd3 := twin_not_dvd hq (by decide : Nat.Prime 3) (by omega)
  have hnd5 := twin_not_dvd hq (by decide : Nat.Prime 5) (by omega)
  have hmod : ∀ p : ℕ, p ∣ 30 → (a % 30 + (q - a)) % p = q % p ∧
      (a % 30 + (q - a) + 2) % p = (q + 2) % p := by
    intro p hp
    have h1 : (a % 30) % p = a % p := Nat.mod_mod_of_dvd a hp
    constructor
    · rw [Nat.add_mod, h1, ← Nat.add_mod, Nat.add_sub_cancel' haq]
    · have : a % 30 + (q - a) + 2 = a % 30 + (q - a + 2) := by omega
      rw [this, Nat.add_mod, h1, ← Nat.add_mod]
      congr 1
      omega
  have m2 := hmod 2 (by decide)
  have m3 := hmod 3 (by decide)
  have m5 := hmod 5 (by decide)
  have hq2 : q % 2 = 1 := by omega
  have hq2' : (q + 2) % 2 = 1 := by omega
  unfold ok30 okMod
  rw [m2.1, m2.2, m3.1, m3.2, m5.1, m5.2, hq2, hq2']
  simp [hnd3.1, hnd3.2, hnd5.1, hnd5.2]

private lemma mod30_check :
    ∀ r : Fin 30, r.val % 2 ≠ 0 → r.val % 3 ≠ 0 → (r.val + 2) % 3 ≠ 0 →
      r.val % 5 ≠ 0 → (r.val + 2) % 5 ≠ 0 →
      r.val = 11 ∨ r.val = 17 ∨ r.val = 29 := by
  intro r
  fin_cases r <;> decide

private lemma mod30_of_twin {a : ℕ} (ha : isTwin a) (hlt : 5 < a) :
    a % 30 = 11 ∨ a % 30 = 17 ∨ a % 30 = 29 := by
  have h2 := twin_not_dvd ha (by decide : Nat.Prime 2) (by omega)
  have h3 := twin_not_dvd ha (by decide : Nat.Prime 3) (by omega)
  have h5 := twin_not_dvd ha (by decide : Nat.Prime 5) (by omega)
  have hr2 : (a % 30) % 2 ≠ 0 := by rw [Nat.mod_mod_of_dvd a (by decide)]; exact h2.1
  have hr3 : (a % 30) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd a (by decide)]; exact h3.1
  have hr3' : (a % 30 + 2) % 3 ≠ 0 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd a (by decide), ← Nat.add_mod]; exact h3.2
  have hr5 : (a % 30) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd a (by decide)]; exact h5.1
  have hr5' : (a % 30 + 2) % 5 ≠ 0 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd a (by decide), ← Nat.add_mod]; exact h5.2
  exact mod30_check ⟨a % 30, Nat.mod_lt a (by decide)⟩ hr2 hr3 hr3' hr5 hr5'

private lemma sieve_interval_bound {x L lim : ℕ} (hx : 17 ≤ x)
    (hsieve : ([11, 17, 29] : List ℕ).all
      (fun r => sieveCheck [7, 11, 13, 17] (baseList r L) lim) = true) :
    ((Finset.Ioc x (x + L)).filter isTwin).card ≤ lim := by
  set S := (Finset.Ioc x (x + L)).filter isTwin
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have ha_ioc := (Finset.mem_filter.mp ha_mem).1
    have ha_twin : isTwin a := (Finset.mem_filter.mp ha_mem).2
    have hxa : x < a := (Finset.mem_Ioc.mp ha_ioc).1
    have h17a : 17 < a := by omega
    have hmod30 := mod30_of_twin ha_twin (by omega)
    have hsc : sieveCheck [7, 11, 13, 17] (baseList (a % 30) L) lim = true := by
      have hall := List.all_eq_true.mp hsieve
      rcases hmod30 with h | h | h <;> rw [h] <;> exact hall _ (by simp)
    have haps : ∀ p ∈ ([7, 11, 13, 17] : List ℕ), 2 < p ∧ a % p ≠ 0 ∧ (a + 2) % p ≠ 0 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by decide, twin_not_dvd ha_twin (by decide) (by omega)⟩
      · exact ⟨by decide, twin_not_dvd ha_twin (by decide) (by omega)⟩
      · exact ⟨by decide, twin_not_dvd ha_twin (by decide) (by omega)⟩
      · exact ⟨by decide, twin_not_dvd ha_twin (by decide) (by omega)⟩
    have hlen := sieveCheck_sound [7, 11, 13, 17] (baseList (a % 30) L) lim a haps hsc
    set F := (baseList (a % 30) L).filter
      fun k => ([7, 11, 13, 17] : List ℕ).all fun p => okMod p (a % p) k
    have hcard : S.card ≤ F.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun q => q - a)
      · intro q hq
        have hq_ioc := (Finset.mem_filter.mp hq).1
        have hq_twin : isTwin q := (Finset.mem_filter.mp hq).2
        have haq : a ≤ q := Finset.min'_le S q hq
        have hq_le : q ≤ x + L := (Finset.mem_Ioc.mp hq_ioc).2
        have hq_lt : q - a < L := by omega
        simp only [Finset.mem_coe, List.mem_toFinset, F, List.mem_filter, baseList,
          List.mem_range, List.all_eq_true]
        refine ⟨⟨hq_lt, ok30_of_twin haq hq_twin (by omega)⟩, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact okMod_of_twin haq hq_twin (by decide) (by omega)
        · exact okMod_of_twin haq hq_twin (by decide) (by omega)
        · exact okMod_of_twin haq hq_twin (by decide) (by omega)
        · exact okMod_of_twin haq hq_twin (by decide) (by omega)
      · intro q1 hq1 q2 hq2 heq
        have h1 : a ≤ q1 := Finset.min'_le S q1 hq1
        have h2 : a ≤ q2 := Finset.min'_le S q2 hq2
        dsimp at heq
        omega
    exact le_trans hcard (le_trans (List.toFinset_card_le F) hlen)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private def plateaus : List (ℕ × ℕ × ℕ) :=
  [ (2, 2, 1), (3, 4, 2), (5, 10, 3), (11, 16, 4), (17, 28, 5), (29, 40, 6),
    (41, 58, 7), (59, 70, 8), (71, 100, 9), (101, 106, 10), (107, 136, 11),
    (137, 148, 12), (149, 178, 13), (179, 190, 14), (191, 196, 15),
    (197, 226, 16), (227, 238, 17), (239, 268, 18), (269, 280, 19),
    (281, 310, 20), (311, 346, 21), (347, 390, 22) ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma plateaus_sieve_ok :
    plateaus.all (fun t =>
      ([11, 17, 29] : List ℕ).all
        (fun r => sieveCheck [7, 11, 13, 17] (baseList r t.2.1) t.2.2)) = true := by
  decide

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all fun p => p == n || n % p != 0

private lemma prime_mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 20) :
    p ∈ smallPrimes := by
  have h : ∀ k : Fin 21, k.val.Prime → k.val ∈ smallPrimes := by decide
  exact h ⟨p, by omega⟩ hp

private lemma isPrimeFast_iff {n : ℕ} (hn : n < 441) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hn2, hall⟩
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le : n.minFac ≤ 20 := by nlinarith
    have hmf_mem : n.minFac ∈ smallPrimes := prime_mem_smallPrimes hmf_p hmf_le
    rcases hall n.minFac hmf_mem with heq | hmod
    · rw [heq] at hmf_p
      exact hnp hmf_p
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hnp
    refine ⟨hnp.two_le, fun p hp => ?_⟩
    have hp_prime : p.Prime := by
      have : smallPrimes.all (fun q => decide q.Prime) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp this p hp)
    by_cases hpn : p = n
    · exact Or.inl hpn
    · right
      intro h0
      rcases hnp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl
      · exact hp_prime.ne_one rfl
      · exact hpn rfl

private def pi2StepFast (n : ℕ) : ℕ :=
  if isPrimeFast n && isPrimeFast (n + 2) then 1 else 0

private lemma pi2_succ_fast {n : ℕ} (hn : n + 1 ≤ 410) :
    pi2 (n + 1) = pi2 n + pi2StepFast (n + 1) := by
  unfold pi2 pi2StepFast
  rw [Finset.range_add_one, Finset.filter_insert]
  have hiff : (isPrimeFast (n + 1) && isPrimeFast (n + 1 + 2)) = true ↔
      (n + 1).Prime ∧ (n + 1 + 2).Prime := by
    rw [Bool.and_eq_true, isPrimeFast_iff (by omega), isPrimeFast_iff (by omega)]
  by_cases h : (n + 1).Prime ∧ (n + 1 + 2).Prime
  · have hb : (isPrimeFast (n + 1) && isPrimeFast (n + 1 + 2)) = true := hiff.mpr h
    rw [if_pos h, if_pos hb, Finset.card_insert_of_notMem (by simp)]
  · have hb : ¬ (isPrimeFast (n + 1) && isPrimeFast (n + 1 + 2)) = true := mt hiff.mp h
    rw [if_neg h, if_neg hb]
    simp

private def pi2ListAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | n + 1, k, acc =>
    let prev := acc.headD 0
    pi2ListAux n (k + 1) ((prev + pi2StepFast (k + 1)) :: acc)

private def pi2Table (N : ℕ) : List ℕ :=
  pi2ListAux N 0 [0]

private lemma pi2ListAux_get (m k : ℕ) (acc : List ℕ)
    (hbound : k + m ≤ 410)
    (hlen : acc.length = k + 1)
    (hacc : ∀ j, j ≤ k → acc.reverse[j]?.getD 0 = pi2 j) :
    ∀ j, j ≤ k + m → (pi2ListAux m k acc)[j]?.getD 0 = pi2 j := by
  induction m generalizing k acc with
  | zero =>
    intro j hj
    exact hacc j (by omega)
  | succ m ih =>
    intro j hj
    unfold pi2ListAux
    apply ih (k + 1) ((acc.headD 0 + pi2StepFast (k + 1)) :: acc) (by omega)
    · simp [hlen]
    · intro i hi
      have hne : acc ≠ [] := by
        intro hemp; simp [hemp] at hlen
      have hrev : ((acc.headD 0 + pi2StepFast (k + 1)) :: acc).reverse =
          acc.reverse ++ [acc.headD 0 + pi2StepFast (k + 1)] := by
        simp
      rw [hrev]
      by_cases hik : i ≤ k
      · have hlt : i < acc.reverse.length := by simp [hlen]; omega
        rw [List.getElem?_append_left hlt]
        exact hacc i hik
      · have hieq : i = k + 1 := by omega
        subst hieq
        have hlenr : acc.reverse.length = k + 1 := by simp [hlen]
        rw [List.getElem?_append_right (by omega), hlenr, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        have hhead : acc.headD 0 = pi2 k := by
          have hk := hacc k (le_refl k)
          cases acc with
          | nil => exact absurd rfl hne
          | cons hd tl =>
            simp only [List.headD_cons]
            simp only [List.reverse_cons] at hk
            have htl : tl.reverse.length = k := by
              rw [List.length_reverse]
              simp only [List.length_cons] at hlen
              omega
            rw [List.getElem?_append_right (by omega), htl, Nat.sub_self] at hk
            simpa using hk
        rw [hhead, pi2_succ_fast (by omega)]
    · omega

private lemma pi2Table_eq (j : ℕ) (hj : j ≤ 410) :
    (pi2Table 410)[j]?.getD 0 = pi2 j := by
  apply pi2ListAux_get 410 0 [0] (by omega) rfl
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    decide
  · omega

private def checkSmallAndPlateaus : Bool :=
  let tab := pi2Table 410
  let p := fun n => tab[n]?.getD 0
  plateaus.all fun t =>
    let lo := t.1
    let hi := t.2.1
    let lim := t.2.2
    (p lo + 1 == lim) &&
    ((List.range 17).all fun x =>
      if x < 2 then true
      else decide (p (x + hi) ≤ p x + lim))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma checkSmallAndPlateaus_ok : checkSmallAndPlateaus = true := by
  decide

private lemma plateau_cover (y : ℕ) (hy2 : 2 ≤ y) (hy390 : y ≤ 390) :
    ∃ t ∈ plateaus, t.1 ≤ y ∧ y ≤ t.2.1 := by
  simp only [plateaus, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  omega

private lemma main_proof : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → y ≤ 390 →
    pi2 (x + y) ≤ pi2 x + pi2 y + 1 := by
  intro x y hx hy2 hy390
  obtain ⟨⟨lo, hi, lim⟩, hmem, hlo, hhi⟩ := plateau_cover y hy2 hy390
  dsimp at hlo hhi
  have hsp := List.all_eq_true.mp checkSmallAndPlateaus_ok (lo, hi, lim) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hsp
  have hlo_le : lo ≤ 410 := by omega
  have hhi_le : hi ≤ 390 := by
    have : plateaus.all (fun t => decide (t.2.1 ≤ 390)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this (lo, hi, lim) hmem)
  have hlim : pi2 lo + 1 = lim := by
    rw [← pi2Table_eq lo hlo_le]
    exact hsp.1
  have hpi_lo : pi2 lo ≤ pi2 y := pi2_mono hlo
  by_cases hx17 : x < 17
  · have hsmall := List.all_eq_true.mp hsp.2 x (List.mem_range.mpr hx17)
    have hnot : ¬ x < 2 := by omega
    simp only [hnot, ↓reduceIte, decide_eq_true_eq] at hsmall
    rw [pi2Table_eq (x + hi) (by omega), pi2Table_eq x (by omega)] at hsmall
    have hmono : pi2 (x + y) ≤ pi2 (x + hi) := pi2_mono (by omega)
    omega
  · have hsieve := List.all_eq_true.mp plateaus_sieve_ok (lo, hi, lim) hmem
    have hint := sieve_interval_bound (x := x) (L := hi) (lim := lim) (by omega) hsieve
    have hmono : pi2 (x + y) ≤ pi2 (x + hi) := pi2_mono (by omega)
    have hadd := pi2_add_eq x hi
    omega

end OMA.Maha2_mo_363012_R1_H1

theorem OMA.solution : OMA.R_mo_363012_R1.H1 :=
  OMA.Maha2_mo_363012_R1_H1.main_proof
