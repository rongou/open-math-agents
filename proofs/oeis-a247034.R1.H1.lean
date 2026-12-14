import OMAReductions.R_oeis_a247034_R1

open OMA.S_oeis_a247034

private def peelPow (p : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ
  | 0, m, sumPow, k => k m sumPow
  | fuel + 1, m, sumPow, k =>
    if Nat.beq (Nat.mod m p) 0 then
      peelPow p fuel (Nat.div m p) (Nat.add (Nat.mul sumPow p) 1) k
    else k m sumPow

private def sigmaPrimes : List ℕ → ℕ → ℕ → ℕ
  | _, 1, acc => acc
  | [], m, acc => Nat.mul acc (Nat.add m 1)
  | p :: ps, m, acc =>
    if Nat.blt m (Nat.mul p p) then
      Nat.mul acc (Nat.add m 1)
    else
      if Nat.beq (Nat.mod m p) 0 then
        peelPow p m (Nat.div m p) (Nat.add 1 p) (fun m' sumPow => sigmaPrimes ps m' (Nat.mul acc sumPow))
      else
        sigmaPrimes ps m acc

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def fastSigma (m : ℕ) : ℕ :=
  if Nat.beq m 0 then 0 else sigmaPrimes smallPrimes m 1

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_beq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]

private lemma nat_blt_eq (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.blt_eq]

private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private def geom (p r : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), p ^ i

private lemma geom_one (p : ℕ) : geom p 1 = 1 + p := by
  simp [geom, Finset.sum_range_succ]

private lemma geom_succ (p r : ℕ) : geom p (r + 1) = geom p r * p + 1 := by
  simp only [geom, Finset.sum_range_succ', pow_zero, pow_succ, ← Finset.sum_mul]

private lemma sigma_one_prime_pow {p : ℕ} (hp : Nat.Prime p) (r : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ r) = geom p r := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp [geom]

private lemma sigma_one_prime {p : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := sigma_one_prime_pow hp 1
  rw [pow_one, geom_one, add_comm] at h
  exact h

private lemma peelPow_spec (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel m s k, 1 ≤ m → m ≤ fuel →
      ∃ t m0, m = p ^ t * m0 ∧ ¬ p ∣ m0 ∧ 1 ≤ m0 ∧ m0 ≤ m ∧
        peelPow p fuel m (geom p s) k = k m0 (geom p (s + t))
  | 0, m, _, _, hm1, hm0 => by omega
  | fuel + 1, m, s, k, hm1, hmle => by
    unfold peelPow
    simp only [nat_mod_eq, nat_div_eq, nat_add_eq, nat_mul_eq, nat_beq_eq]
    by_cases hd : p ∣ m
    · have hbeq : decide (m % p = 0) = true := by simp [Nat.dvd_iff_mod_eq_zero.mp hd]
      rw [if_pos hbeq]
      have hdiv_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm1 hd) (by omega)
      have hdiv_lt : m / p < m := Nat.div_lt_self hm1 hp
      have hdiv_le : m / p ≤ fuel := by omega
      rw [← geom_succ p s]
      obtain ⟨t, m0, hm0_eq, hnd, hm0_pos, hm0_le, hk⟩ :=
        peelPow_spec p hp fuel (m / p) (s + 1) k hdiv_pos hdiv_le
      refine ⟨t + 1, m0, ?_, hnd, hm0_pos, by omega, ?_⟩
      · calc m = p * (m / p) := (Nat.mul_div_cancel' hd).symm
          _ = p * (p ^ t * m0) := by rw [hm0_eq]
          _ = p ^ (t + 1) * m0 := by rw [pow_succ', mul_assoc]
      · simpa [add_assoc, add_comm, add_left_comm] using hk
    · have hbeq : decide (m % p = 0) = false := by
        simp; exact mt Nat.dvd_of_mod_eq_zero hd
      rw [if_neg (by simp [hbeq])]
      exact ⟨0, m, by simp, hd, hm1, le_rfl, rfl⟩

private lemma prime_of_minFac_ge {m : ℕ} (hm1 : 1 < m) (hm2 : m < 103 * 103)
    (hall : ∀ q, Nat.Prime q → q ∣ m → 103 ≤ q) : Nat.Prime m := by
  by_contra hnp
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm1.le hnp
  have hle : 103 ≤ m.minFac := hall m.minFac (Nat.minFac_prime hm1.ne') (Nat.minFac_dvd m)
  nlinarith

private lemma sigmaPrimes_spec :
    ∀ ps : List ℕ, List.Pairwise (· < ·) ps → (∀ p ∈ ps, Nat.Prime p ∧ p ≤ 101) →
      ∀ m acc, 1 ≤ m → m < 10609 →
        (∀ q, Nat.Prime q → q ∣ m → q ∈ ps ∨ 103 ≤ q) →
        sigmaPrimes ps m acc = acc * ArithmeticFunction.sigma 1 m
  | [], _, _, m, acc, hm1, hm_lt, hall => by
    rcases m with _ | _ | m2
    · omega
    · simp [sigmaPrimes, ArithmeticFunction.isMultiplicative_sigma.map_one]
    · have hmgt : 1 < m2 + 2 := by omega
      have hpr : Nat.Prime (m2 + 2) := prime_of_minFac_ge hmgt hm_lt (fun q hq hd => by
        rcases hall q hq hd with hmem | hge
        · simp at hmem
        · exact hge)
      unfold sigmaPrimes
      simp only [nat_mul_eq, nat_add_eq]
      rw [sigma_one_prime hpr]
  | p :: ps, hpair, hpr_ps, m, acc, hm1, hm_lt, hall => by
    rcases m with _ | _ | m2
    · omega
    · simp [sigmaPrimes, ArithmeticFunction.isMultiplicative_sigma.map_one]
    · have hmgt : 1 < m2 + 2 := by omega
      have hp_mem : p ∈ p :: ps := by simp
      obtain ⟨hp_prime, hp_le⟩ := hpr_ps p hp_mem
      have hpair_tail : List.Pairwise (· < ·) ps := (List.pairwise_cons.mp hpair).2
      have hlt_tail : ∀ q ∈ ps, p < q := (List.pairwise_cons.mp hpair).1
      have hpr_tail : ∀ q ∈ ps, Nat.Prime q ∧ q ≤ 101 := fun q hq => hpr_ps q (by simp [hq])
      unfold sigmaPrimes
      simp only [nat_blt_eq, nat_mul_eq, nat_add_eq, nat_beq_eq, nat_mod_eq, nat_div_eq]
      by_cases hlt : m2 + 2 < p * p
      · rw [if_pos (by simp [hlt])]
        have hpr_m : Nat.Prime (m2 + 2) := by
          by_contra hnp
          have hsq : (m2 + 2).minFac ^ 2 ≤ m2 + 2 := Nat.minFac_sq_le_self hm1 hnp
          have hq_le : p ≤ (m2 + 2).minFac := by
            rcases hall (m2 + 2).minFac (Nat.minFac_prime hmgt.ne') (Nat.minFac_dvd (m2 + 2)) with hmem | hge
            · rcases List.mem_cons.mp hmem with h_eq | h_tail
              · rw [h_eq]
              · exact (hlt_tail _ h_tail).le
            · omega
          nlinarith
        rw [sigma_one_prime hpr_m]
      · rw [if_neg (by simp [hlt])]
        by_cases hd : p ∣ m2 + 2
        · have hbeq : decide ((m2 + 2) % p = 0) = true := by simp [Nat.dvd_iff_mod_eq_zero.mp hd]
          rw [if_pos hbeq]
          have hdiv_pos : 1 ≤ (m2 + 2) / p := Nat.div_pos (Nat.le_of_dvd hm1 hd) hp_prime.pos
          have hdiv_le_m : (m2 + 2) / p ≤ m2 + 2 := Nat.div_le_self (m2 + 2) p
          rw [← geom_one p]
          obtain ⟨t, m0, hm0_eq, hnd, hm0_pos, hm0_le, hpeel⟩ :=
            peelPow_spec p hp_prime.two_le (m2 + 2) ((m2 + 2) / p) 1
              (fun m' sumPow => sigmaPrimes ps m' (acc * sumPow)) hdiv_pos hdiv_le_m
          rw [hpeel]
          have hm_eq : m2 + 2 = p ^ (t + 1) * m0 := by
            calc m2 + 2 = p * ((m2 + 2) / p) := (Nat.mul_div_cancel' hd).symm
              _ = p * (p ^ t * m0) := by rw [hm0_eq]
              _ = p ^ (t + 1) * m0 := by rw [pow_succ', mul_assoc]
          have hm0_lt : m0 < 10609 := by
            have hp_pos : 1 ≤ p ^ (t + 1) := Nat.one_le_pow _ _ hp_prime.pos
            nlinarith
          have hall0 : ∀ q, Nat.Prime q → q ∣ m0 → q ∈ ps ∨ 103 ≤ q := by
            intro q hq hqdm0
            have hqdm : q ∣ m2 + 2 := hm_eq ▸ dvd_mul_of_dvd_right hqdm0 _
            rcases hall q hq hqdm with hmem | hge
            · rcases List.mem_cons.mp hmem with rfl | htail
              · exact absurd hqdm0 hnd
              · exact Or.inl htail
            · exact Or.inr hge
          have ih := sigmaPrimes_spec ps hpair_tail hpr_tail m0 (acc * geom p (1 + t))
            hm0_pos hm0_lt hall0
          rw [ih]
          have hcop : Nat.Coprime (p ^ (t + 1)) m0 :=
            (hp_prime.coprime_iff_not_dvd.mpr hnd).pow_left (t + 1)
          have hsig_mul : ArithmeticFunction.sigma 1 (m2 + 2) =
              ArithmeticFunction.sigma 1 (p ^ (t + 1)) * ArithmeticFunction.sigma 1 m0 := by
            rw [hm_eq]
            exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
          rw [hsig_mul, sigma_one_prime_pow hp_prime (t + 1)]
          simp [add_comm, mul_assoc]
        · have hbeq : decide ((m2 + 2) % p = 0) = false := by
            simp; exact mt Nat.dvd_of_mod_eq_zero hd
          rw [if_neg (by simp [hbeq])]
          have hall_tail : ∀ q, Nat.Prime q → q ∣ m2 + 2 → q ∈ ps ∨ 103 ≤ q := by
            intro q hq hqd
            rcases hall q hq hqd with hmem | hge
            · rcases List.mem_cons.mp hmem with rfl | htail
              · exact absurd hqd hd
              · exact Or.inl htail
            · exact Or.inr hge
          exact sigmaPrimes_spec ps hpair_tail hpr_tail (m2 + 2) acc hm1 hm_lt hall_tail

private lemma smallPrimes_sorted : List.Pairwise (· < ·) smallPrimes := by decide

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p ∧ p ≤ 101 := by decide

private lemma smallPrimes_dvd_check :
    (List.range 103).all (fun q => decide (q < 2) || smallPrimes.any (fun p => q % p == 0)) = true := rfl

private lemma smallPrimes_cover {q : ℕ} (hq : Nat.Prime q) (hqle : q ≤ 102) : q ∈ smallPrimes := by
  have hmem : q ∈ List.range 103 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp smallPrimes_dvd_check q hmem
  have hq2 : ¬ q < 2 := by have := hq.two_le; omega
  simp [hq2] at hall
  obtain ⟨p, hp_mem, hp_dvd⟩ := hall
  have hp_prime := (smallPrimes_prime p hp_mem).1
  rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hp_dvd) with rfl | rfl
  · exact absurd hp_prime Nat.not_prime_one
  · exact hp_mem

private lemma fastSigma_eq {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < 10609) :
    fastSigma m = ArithmeticFunction.sigma 1 m := by
  unfold fastSigma
  simp only [nat_beq_eq]
  have hbeq : decide (m = 0) = false := by simp; omega
  rw [if_neg (by simp [hbeq])]
  have hall : ∀ q, Nat.Prime q → q ∣ m → q ∈ smallPrimes ∨ 103 ≤ q := by
    intro q hq _
    by_cases hle : q ≤ 102
    · exact Or.inl (smallPrimes_cover hq hle)
    · exact Or.inr (by omega)
  simpa using sigmaPrimes_spec smallPrimes smallPrimes_sorted smallPrimes_prime m 1 hm1 hm_lt hall

private lemma fastSigma_pos {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < 10609) : 1 ≤ fastSigma m := by
  rw [fastSigma_eq hm1 hm_lt]
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsum : 1 ≤ ∑ d ∈ m.divisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1
  simpa [ArithmeticFunction.sigma_apply] using hsum

private def stepY (y sy : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → List ℕ
  | (_, w, sw) :: ws, c :: cs =>
    if Nat.blt y w then
      let c' := if Nat.blt (Nat.mul sw y) (Nat.mul sy w) then Nat.add c 1 else c
      c' :: stepY y sy ws cs
    else c :: cs
  | (_, w, sw) :: ws, [] =>
    if Nat.blt y w then
      let c' := if Nat.blt (Nat.mul sw y) (Nat.mul sy w) then 1 else 0
      c' :: stepY y sy ws []
    else []
  | _, _ => []

private def withSigma (y : ℕ) (ws : List (ℕ × ℕ × ℕ)) (acc : List ℕ) : List ℕ :=
  match fastSigma y with
  | 0 => acc
  | s + 1 => stepY y (Nat.add s 1) ws acc

private def addLists : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (Nat.add a b) :: addLists as bs
  | as, [] => as
  | [], bs => bs

private def runBlock (ws : List (ℕ × ℕ × ℕ)) (y : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc =>
    if Nat.blt y 10440 then
      runBlock ws (Nat.add y 1) k (withSigma y ws acc)
    else acc

private def runTree (ws : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → List ℕ
  | 0, y => runBlock ws y 8 []
  | d + 1, y =>
    if Nat.blt y 10440 then
      addLists (runTree ws d y) (runTree ws d (Nat.add y (Nat.mul 8 (Nat.pow 2 d))))
    else []

private def checkSigs : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, w, sw) :: rest => (Nat.beq (fastSigma w) sw) && checkSigs rest

private def checkChunk : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && checkChunk as bs
  | _, _ => false

private lemma stepY_getD (y sy : ℕ) :
    ∀ (ws : List (ℕ × ℕ × ℕ)) (acc : List ℕ),
      List.Pairwise (fun a b => b.2.1 ≤ a.2.1) ws →
      ∀ (i : ℕ) (hi : i < ws.length),
        (stepY y sy ws acc).getD i 0 =
          acc.getD i 0 + if y < (ws[i]'hi).2.1 ∧ (ws[i]'hi).2.2 * y < sy * (ws[i]'hi).2.1 then 1 else 0
  | [], _, _, i, hi => by simp at hi
  | (n0, w0, sw0) :: ws, acc, hpair, i, hi => by
    have hdesc : ∀ x ∈ ws, x.2.1 ≤ w0 := (List.pairwise_cons.mp hpair).1
    have hpair_tail : List.Pairwise (fun a b => b.2.1 ≤ a.2.1) ws := (List.pairwise_cons.mp hpair).2
    cases acc with
    | nil =>
      unfold stepY
      simp only [nat_blt_eq, nat_mul_eq]
      by_cases hyw : y < w0
      · rw [if_pos (by simp [hyw])]
        cases i with
        | zero => simp [hyw]
        | succ j =>
          have hj : j < ws.length := by simpa using hi
          simpa using stepY_getD y sy ws [] hpair_tail j hj
      · rw [if_neg (by simp [hyw])]
        cases i with
        | zero => simp [hyw]
        | succ j =>
          have hj : j < ws.length := by simpa using hi
          have hmem : ws[j] ∈ ws := List.getElem_mem hj
          have hle : (ws[j]).2.1 ≤ w0 := hdesc _ hmem
          have hny : ¬ y < (ws[j]).2.1 := by omega
          simp [hny]
    | cons c cs =>
      unfold stepY
      simp only [nat_blt_eq, nat_mul_eq, nat_add_eq]
      by_cases hyw : y < w0
      · rw [if_pos (by simp [hyw])]
        cases i with
        | zero =>
          by_cases hcmp : sw0 * y < sy * w0 <;> simp [hyw, hcmp]
        | succ j =>
          have hj : j < ws.length := by simpa using hi
          simpa using stepY_getD y sy ws cs hpair_tail j hj
      · rw [if_neg (by simp [hyw])]
        cases i with
        | zero => simp [hyw]
        | succ j =>
          have hj : j < ws.length := by simpa using hi
          have hmem : ws[j] ∈ ws := List.getElem_mem hj
          have hle : (ws[j]).2.1 ≤ w0 := hdesc _ hmem
          have hny : ¬ y < (ws[j]).2.1 := by omega
          simp [hny]

private lemma withSigma_eq (y : ℕ) (hy1 : 1 ≤ y) (hylt : y < 10440)
    (ws : List (ℕ × ℕ × ℕ)) (acc : List ℕ) :
    withSigma y ws acc = stepY y (fastSigma y) ws acc := by
  have hpos : 1 ≤ fastSigma y := fastSigma_pos hy1 (by omega)
  unfold withSigma
  cases hfs : fastSigma y with
  | zero => omega
  | succ s => simp

private lemma addLists_getD : ∀ (as bs : List ℕ) (i : ℕ),
    (addLists as bs).getD i 0 = as.getD i 0 + bs.getD i 0
  | [], [], _ => by simp [addLists]
  | [], b :: bs, i => by cases i <;> simp [addLists]
  | a :: as, [], i => by cases i <;> simp [addLists]
  | a :: as, b :: bs, 0 => by simp [addLists]
  | a :: as, b :: bs, i + 1 => by simpa [addLists] using addLists_getD as bs i

private def rangeCnt (w sw lo len : ℕ) : ℕ :=
  ((Finset.Ico lo (min (lo + len) 10440)).filter (fun y => y < w ∧ sw * y < fastSigma y * w)).card

private lemma runBlock_getD (ws : List (ℕ × ℕ × ℕ))
    (hpair : List.Pairwise (fun a b => b.2.1 ≤ a.2.1) ws)
    (i : ℕ) (hi : i < ws.length) :
    ∀ (k y : ℕ) (acc : List ℕ), 1 ≤ y →
      (runBlock ws y k acc).getD i 0 = acc.getD i 0 + rangeCnt (ws[i]'hi).2.1 (ws[i]'hi).2.2 y k
  | 0, y, acc, _ => by simp [runBlock, rangeCnt]
  | k + 1, y, acc, hy1 => by
    unfold runBlock
    simp only [nat_blt_eq, nat_add_eq]
    by_cases hylt : y < 10440
    · rw [if_pos (by simp [hylt])]
      rw [runBlock_getD ws hpair i hi k (y + 1) (withSigma y ws acc) (by omega)]
      rw [withSigma_eq y hy1 hylt ws acc]
      rw [stepY_getD y (fastSigma y) ws acc hpair i hi]
      have hico : Finset.Ico y (min (y + (k + 1)) 10440) =
          insert y (Finset.Ico (y + 1) (min (y + 1 + k) 10440)) := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : y ∉ Finset.Ico (y + 1) (min (y + 1 + k) 10440) := by
        simp
      have hcard : rangeCnt (ws[i]'hi).2.1 (ws[i]'hi).2.2 y (k + 1) =
          (if y < (ws[i]'hi).2.1 ∧ (ws[i]'hi).2.2 * y < fastSigma y * (ws[i]'hi).2.1 then 1 else 0) +
          rangeCnt (ws[i]'hi).2.1 (ws[i]'hi).2.2 (y + 1) k := by
        unfold rangeCnt
        rw [hico, Finset.filter_insert]
        split_ifs with hcond
        · rw [Finset.card_insert_of_notMem (by simp [hnot])]; omega
        · omega
      omega
    · rw [if_neg (by simp [hylt])]
      have hmin : Finset.Ico y (min (y + (k + 1)) 10440) = ∅ := by
        ext z; simp; omega
      simp [rangeCnt, hmin]

private lemma rangeCnt_add (w sw lo a b : ℕ) :
    rangeCnt w sw lo (a + b) = rangeCnt w sw lo a + rangeCnt w sw (lo + a) b := by
  unfold rangeCnt
  have h1 : Disjoint
      ((Finset.Ico lo (min (lo + a) 10440)).filter (fun y => y < w ∧ sw * y < fastSigma y * w))
      ((Finset.Ico (lo + a) (min (lo + a + b) 10440)).filter (fun y => y < w ∧ sw * y < fastSigma y * w)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hz1 hz2
    omega
  have h2 :
      ((Finset.Ico lo (min (lo + (a + b)) 10440)).filter (fun y => y < w ∧ sw * y < fastSigma y * w)) =
      ((Finset.Ico lo (min (lo + a) 10440)).filter (fun y => y < w ∧ sw * y < fastSigma y * w)) ∪
      ((Finset.Ico (lo + a) (min (lo + a + b) 10440)).filter (fun y => y < w ∧ sw * y < fastSigma y * w)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [h2, Finset.card_union_of_disjoint h1]

private lemma runTree_getD (ws : List (ℕ × ℕ × ℕ))
    (hpair : List.Pairwise (fun a b => b.2.1 ≤ a.2.1) ws)
    (i : ℕ) (hi : i < ws.length) :
    ∀ (d y : ℕ), 1 ≤ y →
      (runTree ws d y).getD i 0 = rangeCnt (ws[i]'hi).2.1 (ws[i]'hi).2.2 y (8 * 2 ^ d)
  | 0, y, hy1 => by
    unfold runTree
    rw [runBlock_getD ws hpair i hi 8 y [] hy1]
    simp
  | d + 1, y, hy1 => by
    unfold runTree
    simp only [nat_blt_eq, nat_add_eq, nat_mul_eq, nat_pow_eq]
    by_cases hylt : y < 10440
    · rw [if_pos (by simp [hylt])]
      rw [addLists_getD]
      rw [runTree_getD ws hpair i hi d y hy1]
      rw [runTree_getD ws hpair i hi d (y + 8 * 2 ^ d) (by omega)]
      have hpow : 8 * 2 ^ (d + 1) = 8 * 2 ^ d + 8 * 2 ^ d := by ring
      rw [hpow, rangeCnt_add]
    · rw [if_neg (by simp [hylt])]
      have hmin : Finset.Ico y (min (y + 8 * 2 ^ (d + 1)) 10440) = ∅ := by
        ext z; simp; omega
      simp [rangeCnt, hmin]

private lemma checkChunk_eq : ∀ {as bs : List ℕ}, checkChunk as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    unfold checkChunk at h
    simp only [nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, checkChunk_eq h.2]
  | [], _ :: _, h => by simp [checkChunk] at h
  | _ :: _, [], h => by simp [checkChunk] at h

private lemma checkSigs_spec : ∀ {ws : List (ℕ × ℕ × ℕ)},
    checkSigs ws = true → ∀ t ∈ ws, fastSigma t.2.1 = t.2.2
  | [], _, _, ht => by simp at ht
  | (_, w, sw) :: rest, h, t, ht => by
    unfold checkSigs at h
    simp only [nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp ht with rfl | hrest
    · exact h.1
    · exact checkSigs_spec h.2 t hrest

private lemma count_eq_rangeCnt {w sw : ℕ} (hw1 : 1 ≤ w) (hwle : w ≤ 10440)
    (hsw : sw = ArithmeticFunction.sigma 1 w) :
    count w = rangeCnt w sw 1 10439 := by
  unfold count rangeCnt
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hy1, hyw⟩, hab⟩
    refine ⟨⟨hy1, by omega⟩, hyw, ?_⟩
    have hy_pos : (0 : ℚ) < y := Nat.cast_pos.mpr (by omega)
    have hw_pos : (0 : ℚ) < w := Nat.cast_pos.mpr (by omega)
    have hab' : (ArithmeticFunction.sigma 1 w : ℚ) / w < (ArithmeticFunction.sigma 1 y : ℚ) / y := hab
    rw [div_lt_div_iff₀ hw_pos hy_pos] at hab'
    have hnat : ArithmeticFunction.sigma 1 w * y < ArithmeticFunction.sigma 1 y * w := by
      exact_mod_cast hab'
    rw [← hsw] at hnat
    rw [fastSigma_eq hy1 (by omega)]
    exact hnat
  · rintro ⟨⟨hy1, _⟩, hyw, hcmp⟩
    refine ⟨⟨hy1, hyw⟩, ?_⟩
    rw [fastSigma_eq hy1 (by omega), hsw] at hcmp
    have hy_pos : (0 : ℚ) < y := Nat.cast_pos.mpr (by omega)
    have hw_pos : (0 : ℚ) < w := Nat.cast_pos.mpr (by omega)
    show (ArithmeticFunction.sigma 1 w : ℚ) / w < (ArithmeticFunction.sigma 1 y : ℚ) / y
    rw [div_lt_div_iff₀ hw_pos hy_pos]
    exact_mod_cast hcmp


private def isDesc : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble b.2.1 a.2.1 && isDesc (b :: rest)

private lemma isDesc_pairwise : ∀ {ws : List (ℕ × ℕ × ℕ)},
    isDesc ws = true → List.Pairwise (fun a b => b.2.1 ≤ a.2.1) ws
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: rest, h => by
    unfold isDesc at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    have htail := isDesc_pairwise h.2
    refine List.pairwise_cons.mpr ⟨?_, htail⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact h.1
    · exact le_trans ((List.pairwise_cons.mp htail).1 c hrest) h.1

private def checkCountsMatch : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (n, _, _) :: ws, [] => Nat.beq n 0 && checkCountsMatch ws []
  | (n, _, _) :: ws, c :: cs => Nat.beq n c && checkCountsMatch ws cs
  | [], _ :: _ => false

private lemma checkCountsMatch_getD :
    ∀ {ws : List (ℕ × ℕ × ℕ)} {cs : List ℕ},
      checkCountsMatch ws cs = true →
      ∀ (i : ℕ) (hi : i < ws.length), cs.getD i 0 = (ws[i]'hi).1
  | [], [], _, i, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp [checkCountsMatch] at h
  | (n, w, sw) :: ws, [], h, i, hi => by
    unfold checkCountsMatch at h
    simp only [nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1.symm
    | succ j =>
      have hj : j < ws.length := by simpa using hi
      simpa using checkCountsMatch_getD h.2 j hj
  | (n, w, sw) :: ws, c :: cs, h, i, hi => by
    unfold checkCountsMatch at h
    simp only [nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1.symm
    | succ j =>
      have hj : j < ws.length := by simpa using hi
      simpa using checkCountsMatch_getD h.2 j hj

private lemma rangeCnt_10439_eq_chunks (w sw : ℕ) :
    rangeCnt w sw 1 10439 =
      rangeCnt w sw 1 1024 + rangeCnt w sw 1025 1024 + rangeCnt w sw 2049 1024 +
      rangeCnt w sw 3073 1024 + rangeCnt w sw 4097 1024 + rangeCnt w sw 5121 1024 +
      rangeCnt w sw 6145 1024 + rangeCnt w sw 7169 1024 + rangeCnt w sw 8193 1024 +
      rangeCnt w sw 9217 1024 + rangeCnt w sw 10241 1024 := by
  have htop : rangeCnt w sw 1 10439 = rangeCnt w sw 1 11264 := by
    unfold rangeCnt
    congr 2
  rw [htop]
  have h1 : 11264 = 1024 + 10240 := rfl
  have h2 : 10240 = 1024 + 9216 := rfl
  have h3 : 9216 = 1024 + 8192 := rfl
  have h4 : 8192 = 1024 + 7168 := rfl
  have h5 : 7168 = 1024 + 6144 := rfl
  have h6 : 6144 = 1024 + 5120 := rfl
  have h7 : 5120 = 1024 + 4096 := rfl
  have h8 : 4096 = 1024 + 3072 := rfl
  have h9 : 3072 = 1024 + 2048 := rfl
  have h10 : 2048 = 1024 + 1024 := rfl
  rw [h1, rangeCnt_add, h2, rangeCnt_add, h3, rangeCnt_add, h4, rangeCnt_add,
      h5, rangeCnt_add, h6, rangeCnt_add, h7, rangeCnt_add, h8, rangeCnt_add,
      h9, rangeCnt_add, h10, rangeCnt_add]
  norm_num
  omega

private lemma solve_from_checks
    (ws : List (ℕ × ℕ × ℕ))
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : List ℕ)
    (h_desc : isDesc ws = true)
    (h_bounds : ws.all (fun t => Nat.ble 1 t.2.1 && Nat.ble t.2.1 10440) = true)
    (h_sigs : checkSigs ws = true)
    (h_c0 : checkChunk (runTree ws 7 1) e0 = true)
    (h_c1 : checkChunk (runTree ws 7 1025) e1 = true)
    (h_c2 : checkChunk (runTree ws 7 2049) e2 = true)
    (h_c3 : checkChunk (runTree ws 7 3073) e3 = true)
    (h_c4 : checkChunk (runTree ws 7 4097) e4 = true)
    (h_c5 : checkChunk (runTree ws 7 5121) e5 = true)
    (h_c6 : checkChunk (runTree ws 7 6145) e6 = true)
    (h_c7 : checkChunk (runTree ws 7 7169) e7 = true)
    (h_c8 : checkChunk (runTree ws 7 8193) e8 = true)
    (h_c9 : checkChunk (runTree ws 7 9217) e9 = true)
    (h_c10 : checkChunk (runTree ws 7 10241) e10 = true)
    (h_match : checkCountsMatch ws
      (addLists e0 (addLists e1 (addLists e2 (addLists e3 (addLists e4
        (addLists e5 (addLists e6 (addLists e7 (addLists e8 (addLists e9 e10)))))))))) = true)
    (h_cover : (List.range 101).all (fun n => ws.any (fun t => Nat.beq t.1 n)) = true) :
    OMA.R_oeis_a247034_R1.H1 := by
  intro n hn
  have hn_mem : n ∈ List.range 101 := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp h_cover n hn_mem
  simp only [List.any_eq_true, nat_beq_eq, decide_eq_true_eq] at hany
  obtain ⟨t, ht_mem, htn⟩ := hany
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht_mem
  have hpair := isDesc_pairwise h_desc
  have hb := List.all_eq_true.mp h_bounds (ws[i]'hi) (List.getElem_mem hi)
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  obtain ⟨hw1, hwle⟩ := hb
  have hfs : fastSigma (ws[i]'hi).2.1 = (ws[i]'hi).2.2 :=
    checkSigs_spec h_sigs (ws[i]'hi) (List.getElem_mem hi)
  have hsw : (ws[i]'hi).2.2 = ArithmeticFunction.sigma 1 (ws[i]'hi).2.1 := by
    rw [← hfs, fastSigma_eq hw1 (by omega)]
  refine ⟨(ws[i]'hi).2.1, hw1, ?_⟩
  rw [count_eq_rangeCnt hw1 hwle hsw, rangeCnt_10439_eq_chunks]
  have htree := fun y hy1 => runTree_getD ws hpair i hi 7 y hy1
  have hpow : 8 * 2 ^ 7 = 1024 := by norm_num
  simp only [hpow] at htree
  rw [← htree 1 (by omega), ← htree 1025 (by omega), ← htree 2049 (by omega),
      ← htree 3073 (by omega), ← htree 4097 (by omega), ← htree 5121 (by omega),
      ← htree 6145 (by omega), ← htree 7169 (by omega), ← htree 8193 (by omega),
      ← htree 9217 (by omega), ← htree 10241 (by omega)]
  rw [checkChunk_eq h_c0, checkChunk_eq h_c1, checkChunk_eq h_c2, checkChunk_eq h_c3,
      checkChunk_eq h_c4, checkChunk_eq h_c5, checkChunk_eq h_c6, checkChunk_eq h_c7,
      checkChunk_eq h_c8, checkChunk_eq h_c9, checkChunk_eq h_c10]
  have hadd := checkCountsMatch_getD h_match i hi
  simp only [addLists_getD] at hadd
  omega

private def witnesses : List (ℕ × ℕ × ℕ) := [(46, 10440, 35100), (90, 4896, 14742), (68, 1944, 5460), (72, 1392, 3720), (40, 1170, 3276), (84, 1040, 2604), (91, 980, 2394), (98, 804, 1904), (75, 800, 1953), (52, 744, 1920), (96, 728, 1680), (74, 616, 1440), (83, 558, 1248), (50, 520, 1260), (86, 368, 744), (61, 352, 756), (62, 350, 744), (97, 310, 576), (82, 296, 570), (34, 260, 588), (76, 250, 468), (92, 244, 434), (26, 234, 546), (30, 224, 504), (48, 222, 456), (28, 220, 504), (79, 212, 378), (20, 198, 468), (42, 196, 399), (55, 190, 360), (70, 188, 336), (58, 182, 336), (100, 178, 270), (94, 171, 260), (63, 165, 288), (47, 154, 288), (53, 148, 266), (80, 146, 222), (78, 142, 216), (33, 136, 270), (8, 132, 336), (85, 129, 176), (89, 125, 156), (93, 121, 133), (88, 119, 144), (64, 118, 180), (73, 111, 152), (99, 101, 102), (95, 97, 98), (67, 95, 120), (49, 94, 144), (60, 93, 128), (66, 91, 112), (87, 89, 90), (56, 87, 120), (81, 83, 84), (43, 82, 126), (77, 79, 80), (54, 77, 96), (25, 76, 140), (38, 74, 114), (71, 73, 74), (69, 71, 72), (13, 70, 144), (44, 69, 96), (65, 67, 68), (31, 62, 96), (59, 61, 62), (57, 59, 60), (36, 57, 80), (37, 55, 72), (51, 53, 54), (14, 52, 98), (32, 51, 72), (45, 47, 48), (23, 46, 72), (12, 44, 84), (41, 43, 44), (39, 41, 42), (24, 39, 56), (18, 38, 60), (35, 37, 38), (22, 35, 48), (19, 33, 48), (7, 32, 63), (29, 31, 32), (27, 29, 30), (16, 25, 31), (21, 23, 24), (10, 21, 32), (17, 19, 20), (15, 17, 18), (6, 15, 24), (11, 13, 14), (9, 11, 12), (2, 10, 18), (4, 9, 13), (5, 7, 8), (3, 5, 6), (1, 3, 4), (0, 1, 1)]
private def exp_0 : List ℕ := [1, 15, 33, 50, 34, 83, 91, 98, 75, 52, 96, 74, 83, 50, 86, 61, 62, 97, 82, 34, 76, 92, 26, 30, 48, 28, 79, 20, 42, 55, 70, 58, 100, 94, 63, 47, 53, 80, 78, 33, 8, 85, 89, 93, 88, 64, 73, 99, 95, 67, 49, 60, 66, 87, 56, 81, 43, 77, 54, 25, 38, 71, 69, 13, 44, 65, 31, 59, 57, 36, 37, 51, 14, 32, 45, 23, 12, 41, 39, 24, 18, 35, 22, 19, 7, 29, 27, 16, 21, 10, 17, 15, 6, 11, 9, 2, 4, 5, 3, 1]
private def exp_1 : List ℕ := [3, 19, 35, 22, 6, 1]
private def exp_2 : List ℕ := [4, 19]
private def exp_3 : List ℕ := [4, 20]
private def exp_4 : List ℕ := [5, 17]
private def exp_5 : List ℕ := [8]
private def exp_6 : List ℕ := [7]
private def exp_7 : List ℕ := [4]
private def exp_8 : List ℕ := [5]
private def exp_9 : List ℕ := [5]
private def exp_10 : List ℕ := [0]

private lemma chk_desc : isDesc witnesses = true := rfl
private lemma chk_bounds : witnesses.all (fun t => Nat.ble 1 t.2.1 && Nat.ble t.2.1 10440) = true := rfl
private lemma chk_sigs : checkSigs witnesses = true := rfl
set_option maxRecDepth 2048 in
private lemma chk_0 : checkChunk (runTree witnesses 7 1) exp_0 = true := rfl
private lemma chk_1 : checkChunk (runTree witnesses 7 1025) exp_1 = true := rfl
private lemma chk_2 : checkChunk (runTree witnesses 7 2049) exp_2 = true := rfl
private lemma chk_3 : checkChunk (runTree witnesses 7 3073) exp_3 = true := rfl
private lemma chk_4 : checkChunk (runTree witnesses 7 4097) exp_4 = true := rfl
private lemma chk_5 : checkChunk (runTree witnesses 7 5121) exp_5 = true := rfl
private lemma chk_6 : checkChunk (runTree witnesses 7 6145) exp_6 = true := rfl
private lemma chk_7 : checkChunk (runTree witnesses 7 7169) exp_7 = true := rfl
private lemma chk_8 : checkChunk (runTree witnesses 7 8193) exp_8 = true := rfl
private lemma chk_9 : checkChunk (runTree witnesses 7 9217) exp_9 = true := rfl
private lemma chk_10 : checkChunk (runTree witnesses 7 10241) exp_10 = true := rfl

private lemma chk_match : checkCountsMatch witnesses
    (addLists exp_0 (addLists exp_1 (addLists exp_2 (addLists exp_3 (addLists exp_4
      (addLists exp_5 (addLists exp_6 (addLists exp_7 (addLists exp_8 (addLists exp_9 exp_10)))))))))) = true := rfl

private lemma chk_cover : (List.range 101).all (fun n => witnesses.any (fun t => Nat.beq t.1 n)) = true := rfl

theorem OMA.solution : OMA.R_oeis_a247034_R1.H1 := by
  exact solve_from_checks witnesses exp_0 exp_1 exp_2 exp_3 exp_4 exp_5 exp_6 exp_7 exp_8 exp_9 exp_10
    chk_desc chk_bounds chk_sigs
    chk_0 chk_1 chk_2 chk_3 chk_4 chk_5 chk_6 chk_7 chk_8 chk_9 chk_10
    chk_match chk_cover
