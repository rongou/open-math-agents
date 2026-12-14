import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1

/- Formalization of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H1. -/

namespace Erdos470H1

/- ### Part 1: Divisor sums and multiplicativity -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma prod_sigmaPE_mul_sub_lt : ∀ (l : List (ℕ × ℕ)) {b : ℕ},
    2 ≤ b → l ≠ [] → (∀ x ∈ l, x.1.Prime ∧ b ≤ x.1) →
    (l.map fun x => sigmaPE x.1 x.2).prod * (b - 1) ^ l.length <
      (l.map fun x => x.1 ^ x.2).prod * b ^ l.length
  | [], _, _, hne, _ => absurd rfl hne
  | [x], b, hb, _, hl => by
    have hx := hl x (List.mem_cons_self ..)
    simpa using sigmaPE_mul_sub_lt_of_le hb hx.2 x.2
  | x :: y :: rest, b, hb, _, hl => by
    have hx := hl x (List.mem_cons_self ..)
    have h1 : sigmaPE x.1 x.2 * (b - 1) < x.1 ^ x.2 * b :=
      sigmaPE_mul_sub_lt_of_le hb hx.2 x.2
    have ih := prod_sigmaPE_mul_sub_lt (y :: rest) hb (List.cons_ne_nil y rest)
      (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc sigmaPE x.1 x.2 * ((y :: rest).map fun z => sigmaPE z.1 z.2).prod *
          ((b - 1) ^ (y :: rest).length * (b - 1))
        = (sigmaPE x.1 x.2 * (b - 1)) *
            (((y :: rest).map fun z => sigmaPE z.1 z.2).prod * (b - 1) ^ (y :: rest).length) := by ring
      _ < (x.1 ^ x.2 * b) *
            (((y :: rest).map fun z => z.1 ^ z.2).prod * b ^ (y :: rest).length) :=
          Nat.mul_lt_mul'' h1 ih
      _ = x.1 ^ x.2 * ((y :: rest).map fun z => z.1 ^ z.2).prod *
            (b ^ (y :: rest).length * b) := by ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma not_dvd_mul_pow {q M p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p < q)
    (h : ¬ q ∣ M) : ¬ q ∣ M * p ^ e := by
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp (by omega) h1

private lemma sum_divisors_27 : ∑ d ∈ (27 : ℕ).divisors, d = 40 := by decide

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih, show p ^ (e + 2) = p * p ^ (e + 1) by rw [pow_succ']]
    ring

private lemma sum_divisors_135 : ∑ d ∈ (135 : ℕ).divisors, d = 240 := by
  rw [show (135 : ℕ) = 27 * 5 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by decide) 1,
    sum_divisors_27]
  norm_num [sigmaPE]

private lemma sum_proper_675 : ∑ d ∈ (675 : ℕ).properDivisors, d = 565 := by
  have hsig : ∑ d ∈ (675 : ℕ).divisors, d = 1240 := by
    rw [show (675 : ℕ) = 27 * 5 ^ 2 by norm_num, sig_mul_pow (by norm_num) (by decide) 2,
      sum_divisors_27]
    norm_num [sigmaPE]
  have hp := propsum (N := 675) (by norm_num)
  rw [hsig] at hp
  exact Nat.add_right_cancel (hp.trans (by norm_num : 1240 = 565 + 675))

private lemma sum_divisors_945 : ∑ d ∈ (945 : ℕ).divisors, d = 1920 := by
  rw [show (945 : ℕ) = 135 * 7 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by decide) 1,
    sum_divisors_135]
  norm_num [sigmaPE]

private lemma sum_divisors_7425 : ∑ d ∈ (7425 : ℕ).divisors, d = 14880 := by
  have h675 : ∑ d ∈ (675 : ℕ).divisors, d = 1240 := by
    have := propsum (N := 675) (by norm_num); rw [sum_proper_675] at this; omega
  rw [show (7425 : ℕ) = 675 * 11 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by decide) 1, h675]
  norm_num [sigmaPE]

private lemma bernoulli_nat (q m : ℕ) (hq : 1 ≤ q) :
    q ^ m * (q - (m + 1)) ≤ (q - 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hqm : q ≤ m + 2
    · have : q - (m + 2) = 0 := by omega
      rw [this]; simp
    · have hstep : q * (q - (m + 2)) ≤ (q - 1) * (q - (m + 1)) := by
        zify [show m + 2 ≤ q by omega, show m + 1 ≤ q by omega, hq]
        nlinarith
      calc q ^ (m + 1) * (q - (m + 2))
          = q ^ m * (q * (q - (m + 2))) := by ring
        _ ≤ q ^ m * ((q - 1) * (q - (m + 1))) := Nat.mul_le_mul_left _ hstep
        _ = (q - 1) * (q ^ m * (q - (m + 1))) := by ring
        _ ≤ (q - 1) * (q - 1) ^ (m + 1) := Nat.mul_le_mul_left _ ih
        _ = (q - 1) ^ (m + 2) := by ring

private lemma rem_primes_bound {M sM q : ℕ} (hq : 2 ≤ q) (hs0 : 0 < sM) (hdef : sM < 2 * M)
    (l : List (ℕ × ℕ)) (hne : l ≠ []) (hl : ∀ x ∈ l, x.1.Prime ∧ q ≤ x.1)
    (hAb : 2 * (M * (l.map fun x => x.1 ^ x.2).prod) <
      sM * (l.map fun x => sigmaPE x.1 x.2).prod) :
    q * (2 * M - sM) < 2 * l.length * M := by
  set T := (l.map fun x => x.1 ^ x.2).prod
  set W := (l.map fun x => sigmaPE x.1 x.2).prod
  have hTpos : 0 < T := List.prod_pos fun t ht => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact pow_pos (hl x hx).1.pos _
  have hratio : W * (q - 1) ^ l.length < T * q ^ l.length :=
    prod_sigmaPE_mul_sub_lt l hq hne hl
  have h1 : 2 * M * T * (q - 1) ^ l.length < sM * (W * (q - 1) ^ l.length) := by
    have : 2 * M * T < sM * W := by simpa [mul_assoc] using hAb
    have hpow0 : 0 < (q - 1) ^ l.length := pow_pos (by omega) _
    calc 2 * M * T * (q - 1) ^ l.length < (sM * W) * (q - 1) ^ l.length :=
        Nat.mul_lt_mul_of_pos_right this hpow0
      _ = sM * (W * (q - 1) ^ l.length) := by ring
  have h2 : sM * (W * (q - 1) ^ l.length) < sM * (T * q ^ l.length) :=
    Nat.mul_lt_mul_of_pos_left hratio hs0
  have h3 : (2 * M * (q - 1) ^ l.length) * T < (sM * q ^ l.length) * T := by
    calc (2 * M * (q - 1) ^ l.length) * T = 2 * M * T * (q - 1) ^ l.length := by ring
      _ < sM * (T * q ^ l.length) := lt_trans h1 h2
      _ = (sM * q ^ l.length) * T := by ring
  have h4 : 2 * M * (q - 1) ^ l.length < sM * q ^ l.length := Nat.lt_of_mul_lt_mul_right h3
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 :=
    ⟨l.length - 1, (Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil hne)).symm⟩
  rw [hm] at h4 ⊢
  have hber := bernoulli_nat q m (by omega)
  have h5 : q ^ m * (2 * M * (q - (m + 1))) < q ^ m * (sM * q) := by
    calc q ^ m * (2 * M * (q - (m + 1)))
        = 2 * M * (q ^ m * (q - (m + 1))) := by ring
      _ ≤ 2 * M * (q - 1) ^ (m + 1) := Nat.mul_le_mul_left _ hber
      _ < sM * q ^ (m + 1) := h4
      _ = q ^ m * (sM * q) := by ring
  have h6 : 2 * M * (q - (m + 1)) < sM * q := Nat.lt_of_mul_lt_mul_left h5
  by_cases hqm : q ≤ m + 1
  · have hsub : 2 * M - sM < 2 * M := by omega
    have hqpos : q * (2 * M - sM) < q * (2 * M) := Nat.mul_lt_mul_of_pos_left hsub (by omega)
    have hmul : q * (2 * M) ≤ (m + 1) * (2 * M) := Nat.mul_le_mul_right _ hqm
    have heq : (m + 1) * (2 * M) = 2 * (m + 1) * M := by ring
    omega
  · have hle : m + 1 ≤ q := by omega
    zify [hle, show sM ≤ 2 * M by omega] at h6 ⊢
    nlinarith

/- ### Part 2: Verified interval-list subset-sum certifier -/

private abbrev ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def memIvs (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any fun iv => Nat.ble iv.1 t && Nat.ble t iv.2

private lemma memIvs_sound {S : Finset ℕ} {ivs : List (ℕ × ℕ)} (hV : ValidIvs S ivs)
    {t : ℕ} (hm : memIvs ivs t = true) : ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp hm
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  exact hV iv hiv t hc.1 hc.2

private def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => f lo && allRange f (lo + 1) n

private lemma allRange_sound (f : ℕ → Bool) :
    ∀ lo n, allRange f lo n = true → ∀ k, lo ≤ k → k < lo + n → f k = true
  | _, 0, _, _, hk1, hk2 => by omega
  | lo, n + 1, h, k, hk1, hk2 => by
    simp only [allRange, Bool.and_eq_true] at h
    by_cases heq : k = lo
    · subst heq; exact h.1
    · exact allRange_sound f (lo + 1) n h.2 k (by omega) (by omega)

/- ### Part 3: Coverage, base blocks, and 68-interval lifting -/

private abbrev Cov (N : ℕ) : Prop :=
  ∀ t, 68 ≤ t → t + 68 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private def L135 : List ℕ := [135, 45, 27, 15, 9, 5, 3, 1]
private def ivs135 : List (ℕ × ℕ) := subsetSumIvs L135

private lemma L135_chk :
    nodupBool L135 = true ∧
    (allRange (fun j => memIvs ivs135 j || memIvs ivs135 (j - 1)) 0 69) = true ∧
    (allRange (fun u => memIvs ivs135 u || memIvs ivs135 (u + 1)) 0 68) = true ∧
    ([10, 20, 30, 40, 50, 60].all (memIvs ivs135)) = true := by decide +kernel

private lemma L135_sub_dvd {M : ℕ} (h135 : 135 ∣ M) (hM : 0 < M) :
    L135.toFinset ⊆ M.divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  have hd135 : d ∣ 135 := by
    simp only [L135, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hd135.trans h135, hM.ne'⟩

private lemma L135_sub_prop {M : ℕ} (h135 : 135 ∣ M) (hbig : 135 < M) :
    L135.toFinset ⊆ M.properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors]
  have hm := L135_sub_dvd h135 (by omega) hd
  have hle : d ≤ 135 := by
    simp only [L135, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨(Nat.mem_divisors.mp hm).1, by omega⟩

private lemma L135_propsum_ge {M : ℕ} (h135 : 135 ∣ M) (hbig : 135 < M) :
    240 ≤ ∑ d ∈ M.properDivisors, d := by
  have hsub := L135_sub_prop h135 hbig
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  have hsum : ∑ d ∈ L135.toFinset, d = 240 := by decide
  omega

private lemma mem_S135_prop {M : ℕ} (h135 : 135 ∣ M) (hbig : 135 < M) {t : ℕ}
    (hm : memIvs ivs135 t = true) : ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t := by
  have hV := validIvs_subsetSumIvs L135 (nodup_of_nodupBool L135_chk.1)
  obtain ⟨T, hT, hs⟩ := memIvs_sound hV hm
  exact ⟨T, hT.trans (L135_sub_prop h135 hbig), hs⟩

private lemma small_excess_135 {M : ℕ} (h135 : 135 ∣ M) (hbig : 135 < M) {E : ℕ}
    (hEpos : 0 < E) (hEdvd : 10 ∣ E) (hElt : E < 68) :
    ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = E := by
  obtain ⟨k, hk_eq⟩ := hEdvd
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  have hmem : E ∈ [10, 20, 30, 40, 50, 60] := by
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hk_eq]
  exact mem_S135_prop h135 hbig (List.all_eq_true.mp L135_chk.2.2.2 E hmem)

private lemma step_prop {M : ℕ} (h135 : 135 ∣ M) (hbig : 135 < M) (hcov : Cov M)
    {j : ℕ} (hj : j ≤ ∑ d ∈ M.properDivisors, d) :
    ∃ T ⊆ M.properDivisors, j - 1 ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ j := by
  have h240 := L135_propsum_ge h135 hbig
  by_cases hlo : j ≤ 68
  · have hor := allRange_sound _ 0 69 L135_chk.2.1 j (by omega) (by omega)
    rcases Bool.or_eq_true_iff.mp hor with h1 | h1
    · obtain ⟨T, hT, hs⟩ := mem_S135_prop h135 hbig h1
      exact ⟨T, hT, by omega, by omega⟩
    · obtain ⟨T, hT, hs⟩ := mem_S135_prop h135 hbig h1
      exact ⟨T, hT, by omega, by omega⟩
  · by_cases hmid : j + 68 ≤ ∑ d ∈ M.properDivisors, d
    · obtain ⟨T, hT, hs⟩ := hcov j (by omega) hmid
      exact ⟨T, hT, by omega, by omega⟩
    · set u := (∑ d ∈ M.properDivisors, d) - j
      have hu : u ≤ 67 := by omega
      have hor := allRange_sound _ 0 68 L135_chk.2.2.1 u (by omega) (by omega)
      rcases Bool.or_eq_true_iff.mp hor with h1 | h1
      · obtain ⟨T, hT, hs⟩ := mem_S135_prop h135 hbig h1
        have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hT
        exact ⟨M.properDivisors \ T, Finset.sdiff_subset, by omega, by omega⟩
      · obtain ⟨T, hT, hs⟩ := mem_S135_prop h135 hbig h1
        have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hT
        exact ⟨M.properDivisors \ T, Finset.sdiff_subset, by omega, by omega⟩

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (Nat.succ_ne_zero k) p)
      nlinarith
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      refine ⟨?_, ?_⟩
      · rw [hpow]; exact Nat.mul_dvd_mul_left p hy.1
      · rw [hpow]; exact Nat.mul_lt_mul_of_pos_left hy.2 hp.pos
  have hinj : ∀ x ∈ (m * p ^ k).properDivisors, ∀ y ∈ (m * p ^ k).properDivisors,
      p * x = p * y → x = y := fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have himg : ∑ d ∈ ((m * p ^ k).properDivisors).image (p * ·), d =
      p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h), Finset.mul_sum]
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, himg]
  have hsig0 : ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k :=
    sig_mul_pow hp hnd k
  have hsig1 : ∑ d ∈ (m * p ^ (k + 1)).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p (k + 1) :=
    sig_mul_pow hp hnd (k + 1)
  have hps0 : ∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k = ∑ d ∈ (m * p ^ k).divisors, d :=
    propsum hN'
  have hps1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
      ∑ d ∈ (m * p ^ (k + 1)).divisors, d := by
    rw [← hpow]; exact propsum hN
  have hsuc : sigmaPE p (k + 1) = 1 + p * sigmaPE p k := sigmaPE_succ_eq p k
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [hsig1, hsuc] at hps1; linarith
    rw [← hsig0, ← hps0] at e1
    linarith
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma half_complement {N : ℕ}
    (h : ∀ t, 68 ≤ t → 2 * t ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t) :
    Cov N := by
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ N.properDivisors, d
  · exact h t ht1 hh
  · obtain ⟨T, hT, hs⟩ := h (∑ d ∈ N.properDivisors, d - t) (by omega) (by omega)
    refine ⟨N.properDivisors \ T, Finset.sdiff_subset, ?_⟩
    have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma cov_qlift_step {m p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hnd : ¬ p ∣ m)
    (h135 : 135 ∣ m) (hbig : 135 < m)
    (hcovM : Cov m) (hcovX : Cov (m * p ^ k))
    (hgap : 2 * p + 135 ≤ ∑ d ∈ m.properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  have hm : 0 < m := by omega
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hmpk135 : 135 ∣ m * p ^ k := dvd_mul_of_dvd_left h135 _
  have hmpk_big : 135 < m * p ^ k := lt_of_lt_of_le hbig (Nat.le_mul_of_pos_right m hpk)
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  set A := m.divisors
  set X := (m * p ^ k).properDivisors
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp.pos h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := fun S hS => by
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have h3m : 3 ∣ m := dvd_trans (⟨45, by norm_num⟩ : 3 ∣ 135) h135
  have h3prop : m ≤ 3 * ∑ d ∈ m.properDivisors, d := by
    obtain ⟨j, rfl⟩ := h3m
    have hj : j ∈ (3 * j).properDivisors := by
      rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
    have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
    omega
  have hsig_le : ∑ d ∈ A, d ≤ 4 * ∑ d ∈ m.properDivisors, d := by
    have := propsum hm
    dsimp only [A]
    omega
  have hX_mono : ∑ d ∈ m.properDivisors, d ≤ ∑ d ∈ X, d :=
    propsum_mono ⟨p ^ k, rfl⟩ (Nat.mul_ne_zero hm.ne' hpk.ne')
  have hApX : ∑ d ∈ A, d ≤ p * ∑ d ∈ X, d := by nlinarith
  apply half_complement
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  by_cases hsm : t + 68 ≤ ∑ d ∈ m.properDivisors, d
  · obtain ⟨T, hT, hs⟩ := hcovM t ht1 hsm
    exact ⟨T, (hT.trans Nat.properDivisors_subset_divisors).trans Finset.subset_union_left, hs⟩
  · have ht_lo : 2 * p + 68 ≤ t := by omega
    have htpX : t ≤ p * ∑ d ∈ X, d := by omega
    set j := (t - 68) / p
    have hj_pos : 1 ≤ j := by
      rw [Nat.le_div_iff_mul_le hp.pos]; omega
    have hj_le : j ≤ ∑ d ∈ X, d := Nat.div_le_of_le_mul (by omega)
    obtain ⟨T2, hT2, hs2_lo, hs2_hi⟩ := step_prop hmpk135 hmpk_big hcovX hj_le
    set s2 := ∑ d ∈ T2, d
    have hmod : p * j + (t - 68) % p = t - 68 := Nat.div_add_mod (t - 68) p
    have hmod_lt : (t - 68) % p < p := Nat.mod_lt (t - 68) hp.pos
    have hp_s2_le : p * s2 ≤ p * j := Nat.mul_le_mul_left p hs2_hi
    have hp_j_le : p * j ≤ p * s2 + p := by
      have h1 : j ≤ s2 + 1 := by omega
      calc p * j ≤ p * (s2 + 1) := Nat.mul_le_mul_left p h1
        _ = p * s2 + p := by ring
    have hr1 : 68 ≤ t - p * s2 := by omega
    have hr2 : t - p * s2 + 68 ≤ ∑ d ∈ m.properDivisors, d := by omega
    obtain ⟨T1, hT1, hs1⟩ := hcovM (t - p * s2) hr1 hr2
    have hT1A : T1 ⊆ A := hT1.trans Nat.properDivisors_subset_divisors
    have hdj : Disjoint T1 (T2.image (p * ·)) :=
      Disjoint.mono hT1A (Finset.image_subset_image hT2) hdisj
    refine ⟨T1 ∪ T2.image (p * ·), Finset.union_subset_union hT1A (Finset.image_subset_image hT2), ?_⟩
    rw [Finset.sum_union hdj, himg T2 hT2, hs1]
    exact Nat.sub_add_cancel (by omega : p * s2 ≤ t)

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hnd : ¬ q ∣ M)
    (h135 : 135 ∣ M) (hbig : 135 < M) (hcov : Cov M)
    (hgap : 2 * q + 135 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => cov_qlift_step hq hq7 hnd h135 hbig hcov (cov_qlift hq hq7 hnd h135 hbig hcov hgap k) hgap

/- ### Part 4: Base families 27 * 5^a (a ≥ 2) and 135 * p^c (p ∈ {11..31}, c ≥ 1) -/

private def L675 : List ℕ := [225, 135, 75, 45, 27, 25, 15, 9, 5, 3, 1]
private def L5 : List ℕ := [675, 225, 135, 75, 45, 27, 25, 15, 9, 5, 3, 1]

private lemma L675_chk :
    nodupBool L675 = true ∧
    (subsetSumIvs L675).any (fun iv => Nat.ble iv.1 68 && Nat.ble 497 iv.2) = true ∧
    nodupBool L5 = true ∧
    (subsetSumIvs L5).any (fun iv => Nat.ble iv.1 68 && Nat.ble 352 iv.2) = true := by decide +kernel

private lemma cov_675 : Cov 675 := by
  have hsub : L675.toFinset ⊆ (675 : ℕ).properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors]
    simp only [L675, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsum := sum_proper_675
  have hV := validIvs_subsetSumIvs L675 (nodup_of_nodupBool L675_chk.1)
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp L675_chk.2.1
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  intro t ht1 ht2
  rw [hsum] at ht2
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma five_res27 (t : ℕ) :
    ∃ R ⊆ (27 : ℕ).divisors, ∑ d ∈ R, d ≤ 12 ∧ (∑ d ∈ R, d) % 5 = t % 5 := by
  have h5 : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp [h]⟩
  · exact ⟨{1}, by decide, by simp, by simp [h]⟩
  · exact ⟨{3, 9}, by decide, by decide, by rw [h]; decide⟩
  · exact ⟨{3}, by decide, by simp, by simp [h]⟩
  · exact ⟨{1, 3}, by decide, by decide, by simp [h]⟩

private lemma cov_five_pow : ∀ k, Cov (27 * 5 ^ (k + 2))
  | 0 => by simpa using cov_675
  | k + 1 => by
    set M := 27 * 5 ^ (k + 2)
    have ih := cov_five_pow k
    have h675dvd : 675 ∣ M := ⟨5 ^ k, by simp [M]; ring⟩
    have hMpos : 0 < M := by positivity
    have hXge : 565 ≤ ∑ d ∈ M.properDivisors, d := by
      calc 565 = ∑ d ∈ (675 : ℕ).properDivisors, d := sum_proper_675.symm
        _ ≤ ∑ d ∈ M.properDivisors, d := propsum_mono h675dvd hMpos.ne'
    have h135dvd : 135 ∣ M := dvd_trans ⟨5, by norm_num⟩ h675dvd
    have h135lt : 135 < M := lt_of_lt_of_le (by norm_num : 135 < 675) (Nat.le_of_dvd hMpos h675dvd)
    have hp5 : (5 : ℕ).Prime := by norm_num
    have hnd5 : ¬ 5 ∣ 27 := by decide
    obtain ⟨hY, hS⟩ := prop_eq (k := k + 2) hp5 hnd5 (by norm_num)
    set A := (27 : ℕ).divisors
    set X := M.properDivisors
    have hinj : ∀ x ∈ X, ∀ y ∈ X, 5 * x = 5 * y → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_left (by norm_num) h
    have himg : ∀ S ⊆ X, ∑ d ∈ S.image (5 * ·), d = 5 * ∑ d ∈ S, d := fun S hS => by
      rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
    have hdisj : Disjoint A (X.image (5 * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd himg'
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
      exact hnd5 ((dvd_mul_right 5 y).trans (Nat.dvd_of_mem_divisors hd))
    apply half_complement
    intro t ht1 ht2
    rw [show 27 * 5 ^ (k + 2 + 1) = 27 * 5 ^ (k + 2 + 1) from rfl]
    rw [hS, sum_divisors_27] at ht2
    rw [hY]
    by_cases hlow : t ≤ 352
    · have hV := validIvs_subsetSumIvs L5 (nodup_of_nodupBool L675_chk.2.2.1)
      obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp L675_chk.2.2.2
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
      have hsub : L5.toFinset ⊆ A ∪ X.image (5 * ·) := by
        intro d hd
        simp only [L5, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨135, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨45, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨27, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨15, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨9, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨5, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨3, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, ?_, by norm_num⟩)
          exact L135_sub_prop h135dvd h135lt (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
      exact ⟨T, hT.trans hsub, hs⟩
    · obtain ⟨R, hR, hRW, hRc⟩ := five_res27 t
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hrt).mp hRc
      have hj1 : 68 ≤ j := by omega
      have hj2 : j + 68 ≤ ∑ d ∈ X, d := by omega
      obtain ⟨T2, hT2, hs2⟩ := ih j hj1 hj2
      have hdj : Disjoint R (T2.image (5 * ·)) :=
        Disjoint.mono hR (Finset.image_subset_image hT2) hdisj
      refine ⟨R ∪ T2.image (5 * ·), Finset.union_subset_union hR (Finset.image_subset_image hT2), ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]; omega

private def LpList (p : ℕ) : List ℕ :=
  [135 * p, 45 * p, 27 * p, 135, 15 * p, 9 * p, 45, 5 * p, 27, 3 * p, 15, p, 9, 5, 3, 1].tail

private def LStepList (p : ℕ) : List ℕ :=
  [135 * p, 45 * p, 27 * p, 135, 15 * p, 9 * p, 45, 5 * p, 27, 3 * p, 15, p, 9, 5, 3, 1]

private def chkP (p hi : ℕ) : Bool :=
  let Lp := LpList p
  let Ls := LStepList p
  let U := 240 * (p + 1) - 135 * p - 68
  nodupBool Lp &&
  nodupBool Ls &&
  (subsetSumIvs Lp).any (fun iv => Nat.ble iv.1 68 && Nat.ble U iv.2) &&
  (subsetSumIvs Ls).any (fun iv => Nat.ble iv.1 68 && Nat.ble (68 * p + hi) iv.2) &&
  (List.range p).all fun c => (List.range (hi + 1)).any fun r => (r % p == c) && memIvs ivs135 r

private lemma okPs :
    chkP 11 49 = true ∧ chkP 13 51 = true ∧ chkP 17 55 = true ∧ chkP 19 57 = true ∧
    chkP 23 61 = true ∧ chkP 29 100 = true ∧ chkP 31 69 = true := by decide +kernel

private lemma LpList_sub {p : ℕ} (hp : 11 ≤ p) :
    (LpList p).toFinset ⊆ (135 * p).properDivisors := by
  intro d hd
  simp only [LpList, List.tail_cons, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rw [Nat.mem_properDivisors]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨3, by ring⟩, by omega⟩
  · exact ⟨⟨5, by ring⟩, by omega⟩
  · exact ⟨⟨p, by ring⟩, by omega⟩
  · exact ⟨⟨9, by ring⟩, by omega⟩
  · exact ⟨⟨15, by ring⟩, by omega⟩
  · exact ⟨⟨3 * p, by ring⟩, by omega⟩
  · exact ⟨⟨27, by ring⟩, by omega⟩
  · exact ⟨⟨5 * p, by ring⟩, by omega⟩
  · exact ⟨⟨45, by ring⟩, by omega⟩
  · exact ⟨⟨9 * p, by ring⟩, by omega⟩
  · exact ⟨⟨135, by ring⟩, by omega⟩
  · exact ⟨⟨15 * p, by ring⟩, by omega⟩
  · exact ⟨⟨27 * p, by ring⟩, by omega⟩
  · exact ⟨⟨45 * p, by ring⟩, by omega⟩
  · exact ⟨⟨135 * p, by ring⟩, by omega⟩

private lemma LStepList_sub {p M : ℕ} (hp : 11 ≤ p) (h135 : 135 ∣ M) (hbig : 135 < M) :
    (LStepList p).toFinset ⊆ (135 : ℕ).divisors ∪ M.properDivisors.image (p * ·) := by
  intro d hd
  simp only [LStepList, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨135, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨45, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨27, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨15, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨9, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨5, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨3, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, L135_sub_prop h135 hbig (by decide), by ring⟩)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_left _ (by decide)

private lemma cov_135_p_pow {p hi : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hnd : ¬ p ∣ 135)
    (hchk : chkP p hi = true) : ∀ c, 1 ≤ c → Cov (135 * p ^ c)
  | 0, hc => by omega
  | 1, _ => by
    simp only [chkP, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨hnd1, _⟩, hiv1⟩, _⟩, _⟩ := hchk
    have hV := validIvs_subsetSumIvs (LpList p) (nodup_of_nodupBool hnd1)
    obtain ⟨iv, hiv, hbc⟩ := List.any_eq_true.mp hiv1
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbc
    have hsig1 : ∑ d ∈ (135 * p ^ 1).divisors, d = 240 * (p + 1) := by
      rw [sig_mul_pow hp hnd 1, sum_divisors_135]
      simp [sigmaPE]
      ring
    have hps1 : ∑ d ∈ (135 * p ^ 1).properDivisors, d = 240 * (p + 1) - 135 * p := by
      have hp_eq := propsum (N := 135 * p ^ 1) (by positivity)
      have hpow1 : 135 * p ^ 1 = 135 * p := by ring
      rw [hsig1] at hp_eq
      omega
    intro t ht1 ht2
    rw [hps1] at ht2
    obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
    have hsub : (LpList p).toFinset ⊆ (135 * p ^ 1).properDivisors := by
      rw [pow_one]; exact LpList_sub hp11
    exact ⟨T, hT.trans hsub, hs⟩
  | c + 2, _ => by
    have ih := cov_135_p_pow hp hp11 hnd hchk (c + 1) (by omega)
    simp only [chkP, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨_, hnd2⟩, _⟩, hiv2⟩, hres⟩ := hchk
    set M := 135 * p ^ (c + 1)
    have hMpos : 0 < M := Nat.mul_pos (by norm_num) (pow_pos hp.pos _)
    have h135dvd : 135 ∣ M := ⟨p ^ (c + 1), rfl⟩
    have hp_pow : 11 ≤ p ^ (c + 1) := le_trans hp11 (Nat.le_self_pow (Nat.succ_ne_zero c) p)
    have h135lt : 135 < M := by
      calc 135 < 135 * 11 := by norm_num
        _ ≤ 135 * p ^ (c + 1) := Nat.mul_le_mul_left 135 hp_pow
    have h1pdvd : 135 * p ∣ M := ⟨p ^ c, by simp [M, pow_succ]; ring⟩
    have hsig1p : ∑ d ∈ (135 * p).divisors, d = 240 * (p + 1) := by
      rw [show (135 * p : ℕ) = 135 * p ^ 1 by ring, sig_mul_pow hp hnd 1, sum_divisors_135]
      simp [sigmaPE]
      ring
    have hps1p : ∑ d ∈ (135 * p).properDivisors, d = 105 * p + 240 := by
      have hp_eq := propsum (N := 135 * p) (Nat.mul_pos (by norm_num) hp.pos)
      rw [hsig1p] at hp_eq; omega
    have hXge : 105 * p + 240 ≤ ∑ d ∈ M.properDivisors, d := by
      calc 105 * p + 240 = ∑ d ∈ (135 * p).properDivisors, d := hps1p.symm
        _ ≤ ∑ d ∈ M.properDivisors, d := propsum_mono h1pdvd hMpos.ne'
    obtain ⟨hY, hS⟩ := prop_eq (k := c + 1) hp hnd (by norm_num)
    set A := (135 : ℕ).divisors
    set X := M.properDivisors
    have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_left hp.pos h
    have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := fun S hS => by
      rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
    have hdisj : Disjoint A (X.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd himg'
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
      exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
    apply half_complement
    intro t ht1 ht2
    rw [hS, sum_divisors_135] at ht2
    rw [hY]
    by_cases hlow : t ≤ 68 * p + hi
    · have hV := validIvs_subsetSumIvs (LStepList p) (nodup_of_nodupBool hnd2)
      obtain ⟨iv, hiv, hbc⟩ := List.any_eq_true.mp hiv2
      simp only [Bool.and_eq_true, Nat.ble_eq] at hbc
      obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
      exact ⟨T, hT.trans (LStepList_sub hp11 h135dvd h135lt), hs⟩
    · have hrchk := List.all_eq_true.mp hres (t % p) (List.mem_range.mpr (Nat.mod_lt t hp.pos))
      obtain ⟨r, hr_mem, hrb⟩ := List.any_eq_true.mp hrchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hrb
      have hrle : r ≤ hi := Nat.lt_succ_iff.mp (List.mem_range.mp hr_mem)
      have hV135 := validIvs_subsetSumIvs L135 (nodup_of_nodupBool L135_chk.1)
      obtain ⟨R, hR135, hsR⟩ := memIvs_sound hV135 hrb.2
      have hRA : R ⊆ A := hR135.trans (L135_sub_dvd dvd_rfl (by norm_num))
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hmod_R : (∑ d ∈ R, d) ≡ t [MOD p] := by
        change (∑ d ∈ R, d) % p = t % p
        rw [hsR]
        exact hrb.1
      obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hrt).mp hmod_R
      have hj1 : 68 ≤ j := by
        have hlo : p * 68 ≤ p * j := by omega
        exact Nat.le_of_mul_le_mul_left hlo hp.pos
      have hj2 : j + 68 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * j) ≤ 240 + p * ∑ d ∈ X, d := by omega
        have hXge' : 105 * p + 240 ≤ ∑ d ∈ X, d := hXge
        have h2a : 240 + 136 * p ≤ p * 250 + 136 * p := by omega
        have h2b : p * (105 * 11 + 240) ≤ p * (∑ d ∈ X, d) := Nat.mul_le_mul_left p (by omega)
        have h2c : 240 + 136 * p ≤ p * ∑ d ∈ X, d := by
          have : p * 250 + 136 * p = p * 386 := by ring
          have : 386 ≤ 105 * 11 + 240 := by norm_num
          have : p * 386 ≤ p * (105 * 11 + 240) := Nat.mul_le_mul_left p this
          omega
        have h3 : p * (2 * (j + 68)) ≤ p * (2 * ∑ d ∈ X, d) := by
          calc p * (2 * (j + 68)) = 2 * (p * j) + 136 * p := by ring
            _ ≤ 240 + p * ∑ d ∈ X, d + 136 * p := by omega
            _ ≤ p * ∑ d ∈ X, d + p * ∑ d ∈ X, d := by omega
            _ = p * (2 * ∑ d ∈ X, d) := by ring
        have := Nat.le_of_mul_le_mul_left h3 hp.pos
        omega
      obtain ⟨T2, hT2, hs2⟩ := ih j hj1 hj2
      have hdj : Disjoint R (T2.image (p * ·)) :=
        Disjoint.mono hRA (Finset.image_subset_image hT2) hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hRA (Finset.image_subset_image hT2), ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2, ← hj]
      exact Nat.add_sub_of_le hrt

/- ### Part 5: No small 4-prime prefix has gap 10, and prime-factor bounds -/

private def p2Primes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private lemma mem_p2Primes {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (h61 : p ≤ 61) :
    p ∈ p2Primes := by
  have h : (List.range 62).all (fun q => Nat.ble q 10 || !decide (Nat.Prime q) || p2Primes.contains q) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, decide_eq_false_iff_not,
    List.contains_iff_mem] at h1
  rcases h1 with (hlt | hnp) | hmem
  · omega
  · exact absurd hp hnp
  · exact hmem

private def chkP4 : Bool :=
  [1, 2].all fun a =>
    p2Primes.all fun p2 =>
      (List.range 101).all fun k =>
        let p3 := 2 * k + 13
        if Nat.ble (p2 + 2) p3 then
          let P4 := 27 * 5 ^ a * p2 * p3
          if Nat.ble (P4 + 1) 300000 then
            let S4 := 40 * sigmaPE 5 a * (p2 + 1) * (p3 + 1)
            Nat.ble (2 * P4) S4 || Nat.ble 30 (2 * P4 - S4)
          else true
        else true

private lemma chkP4_ok : chkP4 = true := by decide +kernel

private lemma no_small_p4_gap10 {a p2 c2 p3 c3 : ℕ} (ha : 1 ≤ a) (hc2 : 1 ≤ c2) (hc3 : 1 ≤ c3)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp2_11 : 11 ≤ p2) (hp2_61 : p2 ≤ 61) (hp23 : p2 < p3)
    (hlt : 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 < 300000)
    (hdef : 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3 < 2 * (27 * 5 ^ a * p2 ^ c2 * p3 ^ c3)) :
    30 ≤ 2 * (27 * 5 ^ a * p2 ^ c2 * p3 ^ c3) - 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3 := by
  have hp2_mem := mem_p2Primes hp2 hp2_11 hp2_61
  have hp2_odd : p2 % 2 = 1 := hp2.eq_two_or_odd.resolve_left (by omega)
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp3_13 : 13 ≤ p3 := by omega
  have hp23_odd : p2 + 2 ≤ p3 := by omega
  have ha_le : a ≤ 2 := by
    by_contra h
    have h4 : 125 ≤ 5 ^ a := le_trans (by norm_num : 125 ≤ 5 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : 11 ≤ p2 ^ c2 := le_trans hp2_11 (Nat.le_self_pow (by omega) p2)
    have h3 : 13 ≤ p3 ^ c3 := le_trans hp3_13 (Nat.le_self_pow (by omega) p3)
    have hm1 : 125 * 11 ≤ 5 ^ a * p2 ^ c2 := Nat.mul_le_mul h4 h2
    have hm2 : 125 * 11 * 13 ≤ 5 ^ a * p2 ^ c2 * p3 ^ c3 := Nat.mul_le_mul hm1 h3
    have hm3 : 27 * (125 * 11 * 13) ≤ 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 := by
      have := Nat.mul_le_mul_left 27 hm2; linarith
    omega
  have hc2_eq : c2 = 1 := by
    by_contra hc2_2
    have hc2_ge2 : 2 ≤ c2 := by omega
    have hp2_lt13 : p2 = 11 := by
      by_contra hne
      have hp13 : 13 ≤ p2 := by omega
      have h15 : p3 ≠ 15 := fun heq => by subst heq; exact absurd hp3 (by decide)
      have h17 : 17 ≤ p3 := by omega
      have h5 : 5 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
      have h2 : 169 ≤ p2 ^ c2 := by
        calc 169 = 13 ^ 2 := by norm_num
          _ ≤ p2 ^ 2 := Nat.pow_le_pow_left hp13 2
          _ ≤ p2 ^ c2 := Nat.pow_le_pow_right (by omega) hc2_ge2
      have h3 : 17 ≤ p3 ^ c3 := le_trans h17 (Nat.le_self_pow (by omega) p3)
      have hm1 : 5 * 169 ≤ 5 ^ a * p2 ^ c2 := Nat.mul_le_mul h5 h2
      have hm2 : 5 * 169 * 17 ≤ 5 ^ a * p2 ^ c2 * p3 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (5 * 169 * 17) ≤ 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    subst hp2_lt13
    have ha1 : a = 1 := by
      by_contra h
      have h5 : 25 ≤ 5 ^ a := le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : 121 ≤ 11 ^ c2 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc2_ge2)
      have h3 : 13 ≤ p3 ^ c3 := le_trans hp3_13 (Nat.le_self_pow (by omega) p3)
      have hm1 : 25 * 121 ≤ 5 ^ a * 11 ^ c2 := Nat.mul_le_mul h5 h2
      have hm2 : 25 * 121 * 13 ≤ 5 ^ a * 11 ^ c2 * p3 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (25 * 121 * 13) ≤ 27 * 5 ^ a * 11 ^ c2 * p3 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    have hc2_val : c2 = 2 := by
      by_contra h
      have h5 : 5 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
      have h2 : 1331 ≤ 11 ^ c2 := le_trans (by norm_num : 1331 ≤ 11 ^ 3)
        (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ c2))
      have h3 : 13 ≤ p3 ^ c3 := le_trans hp3_13 (Nat.le_self_pow (by omega) p3)
      have hm1 : 5 * 1331 ≤ 5 ^ a * 11 ^ c2 := Nat.mul_le_mul h5 h2
      have hm2 : 5 * 1331 * 13 ≤ 5 ^ a * 11 ^ c2 * p3 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (5 * 1331 * 13) ≤ 27 * 5 ^ a * 11 ^ c2 * p3 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    have hc3_val : c3 = 1 := by
      by_contra h
      have h2 : 121 ≤ 11 ^ c2 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc2_ge2)
      have h3 : 169 ≤ p3 ^ c3 := by
        calc 169 = 13 ^ 2 := by norm_num
          _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hp3_13 2
          _ ≤ p3 ^ c3 := Nat.pow_le_pow_right (by omega) (by omega)
      have hm1 : 5 * 121 ≤ 5 ^ a * 11 ^ c2 := Nat.mul_le_mul (by rw [ha1]; norm_num) h2
      have hm2 : 5 * 121 * 169 ≤ 5 ^ a * 11 ^ c2 * p3 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (5 * 121 * 169) ≤ 27 * 5 ^ a * 11 ^ c2 * p3 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    have hp3_val : p3 = 13 ∨ p3 = 17 := by
      by_contra h
      have hp19 : 19 ≤ p3 := by
        have h15 : p3 ≠ 15 := fun heq => by subst heq; exact absurd hp3 (by decide)
        omega
      have h3 : 19 ≤ p3 ^ c3 := le_trans hp19 (Nat.le_self_pow (by omega) p3)
      have hm1 : 5 * 121 ≤ 5 ^ a * 11 ^ c2 := Nat.mul_le_mul (by rw [ha1]; norm_num) (by rw [hc2_val]; norm_num)
      have hm2 : 5 * 121 * 19 ≤ 5 ^ a * 11 ^ c2 * p3 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (5 * 121 * 19) ≤ 27 * 5 ^ a * 11 ^ c2 * p3 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    rcases hp3_val with rfl | rfl <;> (rw [ha1, hc2_val, hc3_val] at hdef; norm_num [sigmaPE] at hdef)
  have hc3_eq : c3 = 1 := by
    by_contra hc3_2
    have hc3_ge2 : 2 ≤ c3 := by omega
    have hp3_13' : p3 = 13 := by
      by_contra hne
      have hp17 : 17 ≤ p3 := by
        have h15 : p3 ≠ 15 := fun heq => by subst heq; exact absurd hp3 (by decide)
        omega
      have h5 : 5 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
      have h2 : 11 ≤ p2 ^ c2 := le_trans hp2_11 (Nat.le_self_pow (by omega) p2)
      have h3 : 289 ≤ p3 ^ c3 := by
        calc 289 = 17 ^ 2 := by norm_num
          _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hp17 2
          _ ≤ p3 ^ c3 := Nat.pow_le_pow_right (by omega) hc3_ge2
      have hm1 : 5 * 11 ≤ 5 ^ a * p2 ^ c2 := Nat.mul_le_mul h5 h2
      have hm2 : 5 * 11 * 289 ≤ 5 ^ a * p2 ^ c2 * p3 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (5 * 11 * 289) ≤ 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    subst hp3_13'
    have hp2_11' : p2 = 11 := by omega
    subst hp2_11'
    have ha1 : a = 1 := by
      by_contra h
      have h5 : 25 ≤ 5 ^ a := le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : 169 ≤ 13 ^ c3 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc3_ge2)
      have hm1 : 25 * 11 ≤ 5 ^ a * 11 ^ c2 := Nat.mul_le_mul h5 (by rw [hc2_eq]; norm_num)
      have hm2 : 25 * 11 * 169 ≤ 5 ^ a * 11 ^ c2 * 13 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (25 * 11 * 169) ≤ 27 * 5 ^ a * 11 ^ c2 * 13 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    have hc3_val : c3 = 2 := by
      by_contra h
      have h3 : 2197 ≤ 13 ^ c3 := le_trans (by norm_num : 2197 ≤ 13 ^ 3)
        (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ c3))
      have hm1 : 5 * 11 ≤ 5 ^ a * 11 ^ c2 := Nat.mul_le_mul (by rw [ha1]; norm_num) (by rw [hc2_eq]; norm_num)
      have hm2 : 5 * 11 * 2197 ≤ 5 ^ a * 11 ^ c2 * 13 ^ c3 := Nat.mul_le_mul hm1 h3
      have hm3 : 27 * (5 * 11 * 2197) ≤ 27 * 5 ^ a * 11 ^ c2 * 13 ^ c3 := by
        have := Nat.mul_le_mul_left 27 hm2; linarith
      omega
    rw [ha1, hc2_eq, hc3_val] at hdef
    norm_num [sigmaPE] at hdef
  have hp3_le : p3 ≤ 213 := by
    have h5 : 5 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
    have h2 : 11 ≤ p2 := hp2_11
    have hm1 : 5 * 11 ≤ 5 ^ a * p2 := Nat.mul_le_mul h5 h2
    have hm2 : 5 * 11 * p3 ≤ 5 ^ a * p2 * p3 := Nat.mul_le_mul_right p3 hm1
    rw [hc2_eq, hc3_eq, pow_one, pow_one] at hlt
    have hm3 : 27 * (5 * 11 * p3) ≤ 27 * 5 ^ a * p2 * p3 := by
      have := Nat.mul_le_mul_left 27 hm2; linarith
    omega
  have ha_mem : a ∈ [1, 2] := by
    have : a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl <;> simp
  obtain ⟨k, hk⟩ : ∃ k, p3 = 2 * k + 13 ∧ k < 101 := ⟨(p3 - 13) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp chkP4_ok a ha_mem
  have h2 := List.all_eq_true.mp h1 p2 hp2_mem
  have h3 := List.all_eq_true.mp h2 k (List.mem_range.mpr hk.2)
  have hp3k : 2 * k + 13 = p3 := hk.1.symm
  dsimp only at h3
  rw [hp3k] at h3
  have hcond1 : Nat.ble (p2 + 2) p3 = true := Nat.ble_eq.mpr hp23_odd
  rw [if_pos hcond1] at h3
  rw [hc2_eq, hc3_eq, pow_one, pow_one] at hlt hdef ⊢
  have hcond2 : Nat.ble (27 * 5 ^ a * p2 * p3 + 1) 300000 = true := Nat.ble_eq.mpr hlt
  rw [if_pos hcond2] at h3
  have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
  have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
  rw [hsp2, hsp3] at hdef ⊢
  simp only [Bool.or_eq_true, Nat.ble_eq] at h3
  omega

/- ### Part 6: Decomposition of `n` and solution of H1 -/

private lemma odd_of_dvd {m n : ℕ} (h : m ∣ n) (hn : Odd n) : Odd m := by
  obtain ⟨k, rfl⟩ := h
  exact (Nat.odd_mul.mp hn).1

private lemma mod10_gap {M m : ℕ} (hM : M = 27 * m) (hm3 : ¬ 3 ∣ m) (hm5 : 5 ∣ m) (hmodd : Odd m) :
    10 ∣ ∑ d ∈ M.divisors, d ∧ 10 ∣ 2 * M ∧
    (∑ d ∈ M.divisors, d) % 20 = 0 ∧ (2 * M) % 20 = 10 := by
  have hcop : Nat.Coprime 27 m := by
    have h3cop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm3
    simpa [show (27 : ℕ) = 3 ^ 3 by norm_num] using h3cop.pow_left 3
  have hsig : ∑ d ∈ M.divisors, d = 40 * ∑ d ∈ m.divisors, d := by
    rw [hM, sum_divisors_mul_coprime hcop, sum_divisors_27]
  obtain ⟨t, hm5_eq⟩ := hm5
  have htodd : Odd t := by
    by_cases hte : Even t
    · obtain ⟨u, hu⟩ := hte
      have hev : Even m := ⟨5 * u, by rw [hm5_eq, hu]; ring⟩
      exact absurd hev (Nat.not_even_iff_odd.mpr hmodd)
    · exact Nat.not_even_iff_odd.mp hte
  obtain ⟨u, hu_eq⟩ := htodd
  have hm_eq : m = 5 * (2 * u + 1) := by rw [hm5_eq, hu_eq]
  refine ⟨⟨4 * ∑ d ∈ m.divisors, d, by rw [hsig]; ring⟩, ?_, ?_, ?_⟩
  · refine ⟨27 * (2 * u + 1), ?_⟩; rw [hM, hm_eq]; ring
  · rw [hsig, show 40 * ∑ d ∈ m.divisors, d = 20 * (2 * ∑ d ∈ m.divisors, d) by ring]
    exact Nat.mul_mod_right 20 _
  · rw [hM, hm_eq, show 2 * (27 * (5 * (2 * u + 1))) = 20 * (27 * u + 13) + 10 by ring]
    omega

private lemma sum_divisors_570375 : ∑ d ∈ (570375 : ℕ).divisors, d = 1141920 := by
  have h1 : (570375 : ℕ) = 27 * 5 ^ 3 * 13 ^ 2 := by norm_num
  have h2 : ¬ (5 : ℕ) ∣ 27 := by decide
  have h3 : ¬ (13 : ℕ) ∣ 27 * 5 ^ 3 := by decide
  rw [h1, sig_mul_pow (by norm_num) h3 2, sig_mul_pow (by norm_num) h2 3, sum_divisors_27]
  norm_num [sigmaPE]

private lemma h74_lift {M q c sM sN : ℕ} (h74 : 7 * M ≤ 4 * sM)
    (hsN : sN = sM * sigmaPE q c) (hc : 1 ≤ c) :
    7 * (M * q ^ c) ≤ 4 * sN := by
  have hge : q ^ c ≤ sigmaPE q c := by
    obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
    simp only [sigmaPE]; exact Nat.le_add_left _ _
  have h1 : 4 * (sM * q ^ c) ≤ 4 * sN := by
    rw [hsN]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left sM hge)
  have h2 : 7 * (M * q ^ c) ≤ 4 * (sM * q ^ c) := by
    calc 7 * (M * q ^ c) = (7 * M) * q ^ c := by ring
      _ ≤ (4 * sM) * q ^ c := Nat.mul_le_mul_right _ h74
      _ = 4 * (sM * q ^ c) := by ring
  exact le_trans h2 h1

private lemma mod10_of_prefix {n M m tail a : ℕ}
    (hn_pos : 0 < n) (hodd : Odd n) (hv3 : n.factorization 3 = 3) (ha : 1 ≤ a)
    (hM : M = 27 * m) (hn : n = M * tail) (hm5 : 5 ^ a ∣ m) :
    10 ∣ ∑ d ∈ M.divisors, d ∧ 10 ∣ 2 * M ∧
    (∑ d ∈ M.divisors, d) % 20 = 0 ∧ (2 * M) % 20 = 10 := by
  refine mod10_gap hM ?_ ?_ (odd_of_dvd ⟨27 * tail, by rw [hn, hM]; ring⟩ hodd)
  · intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h81 : 81 ∣ n := ⟨k * tail, by rw [hn, hM, hk]; ring⟩
    have hv4 : 4 ≤ n.factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hn_pos.ne').mp h81
    omega
  · obtain ⟨j, hj⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    have h5 : 5 ∣ 5 ^ a := ⟨5 ^ j, by rw [hj]; ring⟩
    exact dvd_trans h5 hm5

private lemma m3_300k_gap10 {M3 n p4 c4 p5 c5 p6 c6 : ℕ}
    (hn : n < 10 ^ 21) (hM3_300k : 300000 ≤ M3)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hc6 : 1 ≤ c6) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hn_eq : n = M3 * (p4 ^ c4 * p5 ^ c5 * p6 ^ c6)) :
    2 * p4 + 135 ≤ M3 - 10 := by
  by_contra hbig_p4
  have hle1 : M3 - 144 ≤ 2 * p4 := by omega
  have hpow_le : (M3 - 144) ^ 3 ≤ (2 * p4) ^ 3 := Nat.pow_le_pow_left hle1 3
  have hn_lt : M3 * p4 ^ 3 ≤ n := by
    have hp5_ge : p4 ≤ p5 ^ c5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hp6_ge : p4 ≤ p6 ^ c6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
    have hp4_ge : p4 ≤ p4 ^ c4 := Nat.le_self_pow (by omega) p4
    have hp45_le : p4 ^ 2 ≤ p4 ^ c4 * p5 ^ c5 := by
      calc p4 ^ 2 = p4 * p4 := by ring
        _ ≤ p4 ^ c4 * p5 ^ c5 := Nat.mul_le_mul hp4_ge hp5_ge
    have hp3_le : p4 ^ 3 ≤ p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by
      calc p4 ^ 3 = p4 ^ 2 * p4 := by ring
        _ ≤ p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := Nat.mul_le_mul hp45_le hp6_ge
    rw [hn_eq]
    exact Nat.mul_le_mul_left M3 hp3_le
  have hlt_8 : M3 * (M3 - 144) ^ 3 < 8 * 10 ^ 21 := by
    calc M3 * (M3 - 144) ^ 3 ≤ M3 * (2 * p4) ^ 3 := Nat.mul_le_mul_left _ hpow_le
      _ = 8 * (M3 * p4 ^ 3) := by ring
      _ ≤ 8 * n := Nat.mul_le_mul_left 8 hn_lt
      _ < 8 * 10 ^ 21 := by omega
  have hbig_8 : 8 * 10 ^ 21 ≤ M3 * (M3 - 144) ^ 3 := by
    have hsub : 299856 ≤ M3 - 144 := by omega
    have hcub : 299856 ^ 3 ≤ (M3 - 144) ^ 3 := Nat.pow_le_pow_left hsub 3
    have hmin : 8 * 10 ^ 21 ≤ 300000 * 299856 ^ 3 := by norm_num
    have hmul : 300000 * 299856 ^ 3 ≤ M3 * (M3 - 144) ^ 3 := Nat.mul_le_mul hM3_300k hcub
    omega
  omega

private lemma ne_seven_of_odd_weird {n a p2 c2 tail : ℕ}
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : 1 ≤ a) (hc2 : 1 ≤ c2) (htail : 2 ≤ tail)
    (hn_eq : n = 27 * 5 ^ a * p2 ^ c2 * tail) :
    p2 ≠ 7 := by
  intro hp7
  subst hp7
  have h945_dvd : 945 ∣ n := by
    obtain ⟨j, hj⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, c2 = k + 1 := ⟨c2 - 1, by omega⟩
    exact ⟨5 ^ j * 7 ^ k * tail, by rw [hn_eq, hj, hk]; ring⟩
  have h945_lt : 945 < n := by
    have h5 : 5 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
    have h7 : 7 ≤ 7 ^ c2 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc2)
    have hm1 : 35 ≤ 5 ^ a * 7 ^ c2 := Nat.mul_le_mul h5 h7
    have hm2 : 945 ≤ 27 * (5 ^ a * 7 ^ c2) := by
      have := Nat.mul_le_mul_left 27 hm1; linarith
    have hm3 : 945 * 2 ≤ (27 * 5 ^ a * 7 ^ c2) * tail := by
      calc 945 * 2 ≤ (27 * (5 ^ a * 7 ^ c2)) * tail := Nat.mul_le_mul hm2 htail
        _ = 27 * 5 ^ a * 7 ^ c2 * tail := by ring
    rw [hn_eq]; omega
  have h945_def := def_sig (by norm_num) (hdef 945 (Nat.mem_properDivisors.mpr ⟨h945_dvd, h945_lt⟩))
  have h945_sig := sum_divisors_945
  omega

private lemma p2_bad_case_a1 {n sN p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 k2 k3 k4 k5 k6 : ℕ}
    (hk2 : k2 ≤ p2) (hk3 : k3 ≤ p3) (hk4 : k4 ≤ p4) (hk5 : k5 ≤ p5) (hk6 : k6 ≤ p6)
    (hk2_2 : 2 ≤ k2) (hk3_2 : 2 ≤ k3) (hk4_2 : 2 ≤ k4) (hk5_2 : 2 ≤ k5) (hk6_2 : 2 ≤ k6)
    (hn_eq : n = 135 * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6)
    (hs_eq : sN = 240 * sigmaPE p2 c2 * sigmaPE p3 c3 * sigmaPE p4 c4 * sigmaPE p5 c5 * sigmaPE p6 c6)
    (hAb : 2 * n < sN)
    (hcoef : 16 * k2 * k3 * k4 * k5 * k6 < 2 * ((k2 - 1) * (k3 - 1) * (k4 - 1) * (k5 - 1) * (k6 - 1) * 9)) :
    False := by
  have e2 := sigmaPE_mul_sub_lt_of_le hk2_2 hk2 c2
  have e3 := sigmaPE_mul_sub_lt_of_le hk3_2 hk3 c3
  have e4 := sigmaPE_mul_sub_lt_of_le hk4_2 hk4 c4
  have e5 := sigmaPE_mul_sub_lt_of_le hk5_2 hk5 c5
  have e6 := sigmaPE_mul_sub_lt_of_le hk6_2 hk6 c6
  have p12 := Nat.mul_lt_mul'' e2 e3
  have p34 := Nat.mul_lt_mul'' e4 e5
  have p1234 := Nat.mul_lt_mul'' p12 p34
  have p12345 := Nat.mul_lt_mul'' p1234 e6
  have hbig : sN * ((k2 - 1) * (k3 - 1) * (k4 - 1) * (k5 - 1) * (k6 - 1) * 9) <
      (16 * k2 * k3 * k4 * k5 * k6) * n := by
    calc sN * ((k2 - 1) * (k3 - 1) * (k4 - 1) * (k5 - 1) * (k6 - 1) * 9)
        = (16 * 135) * ((sigmaPE p2 c2 * (k2 - 1)) * (sigmaPE p3 c3 * (k3 - 1)) *
            ((sigmaPE p4 c4 * (k4 - 1)) * (sigmaPE p5 c5 * (k5 - 1))) * (sigmaPE p6 c6 * (k6 - 1))) := by
          rw [hs_eq]; ring
      _ < (16 * 135) * ((p2 ^ c2 * k2) * (p3 ^ c3 * k3) *
            ((p4 ^ c4 * k4) * (p5 ^ c5 * k5)) * (p6 ^ c6 * k6)) :=
          Nat.mul_lt_mul_of_pos_left p12345 (by norm_num)
      _ = (16 * k2 * k3 * k4 * k5 * k6) * n := by rw [hn_eq]; ring
  have hpos_n : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
      (pow_pos (by omega) _)) (pow_pos (by omega) _)) (pow_pos (by omega) _))
      (pow_pos (by omega) _)) (pow_pos (by omega) _)
  have h2n : (16 * k2 * k3 * k4 * k5 * k6) * n <
      (2 * n) * ((k2 - 1) * (k3 - 1) * (k4 - 1) * (k5 - 1) * (k6 - 1) * 9) := by
    calc (16 * k2 * k3 * k4 * k5 * k6) * n
        < (2 * ((k2 - 1) * (k3 - 1) * (k4 - 1) * (k5 - 1) * (k6 - 1) * 9)) * n :=
          Nat.mul_lt_mul_of_pos_right hcoef hpos_n
      _ = (2 * n) * ((k2 - 1) * (k3 - 1) * (k4 - 1) * (k5 - 1) * (k6 - 1) * 9) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_right (lt_trans hbig h2n)
  omega

private lemma p2_le_31_of_a1 {n sN p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 : ℕ}
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp2_11 : 11 ≤ p2) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hn_eq : n = 135 * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6)
    (hs_eq : sN = 240 * sigmaPE p2 c2 * sigmaPE p3 c3 * sigmaPE p4 c4 * sigmaPE p5 c5 * sigmaPE p6 c6)
    (hAb : 2 * n < sN) :
    p2 ≤ 31 := by
  by_contra hp37
  have hp37' : 37 ≤ p2 := by
    have h33 : p2 ≠ 33 := fun h => by subst h; exact absurd hp2 (by decide)
    have h35 : p2 ≠ 35 := fun h => by subst h; exact absurd hp2 (by decide)
    have := hp2.eq_two_or_odd.resolve_left (by omega)
    omega
  by_cases hp43 : 43 ≤ p2
  · exact p2_bad_case_a1 (k2 := 43) (k3 := 43) (k4 := 43) (k5 := 43) (k6 := 43)
      hp43 (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hn_eq hs_eq hAb (by norm_num)
  · have hp37_41 : p2 = 37 ∨ p2 = 41 := by
      have h39 : p2 ≠ 39 := fun h => by subst h; exact absurd hp2 (by decide)
      have := hp2.eq_two_or_odd.resolve_left (by omega)
      omega
    rcases hp37_41 with rfl | rfl
    · have hp3_41 : 41 ≤ p3 := by
        have h39 : p3 ≠ 39 := fun h => by subst h; exact absurd hp3 (by decide)
        have := hp3.eq_two_or_odd.resolve_left (by omega); omega
      have hp4_43 : 43 ≤ p4 := by
        have := hp4.eq_two_or_odd.resolve_left (by omega); omega
      have hp5_47 : 47 ≤ p5 := by
        have h45 : p5 ≠ 45 := fun h => by subst h; exact absurd hp5 (by decide)
        have := hp5.eq_two_or_odd.resolve_left (by omega); omega
      have hp6_53 : 53 ≤ p6 := by
        have h49 : p6 ≠ 49 := fun h => by subst h; exact absurd hp6 (by decide)
        have h51 : p6 ≠ 51 := fun h => by subst h; exact absurd hp6 (by decide)
        have := hp6.eq_two_or_odd.resolve_left (by omega); omega
      exact p2_bad_case_a1 (k2 := 37) (k3 := 41) (k4 := 43) (k5 := 47) (k6 := 53)
        le_rfl hp3_41 hp4_43 hp5_47 hp6_53
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hn_eq hs_eq hAb (by norm_num)
    · have hp3_43 : 43 ≤ p3 := by
        have := hp3.eq_two_or_odd.resolve_left (by omega); omega
      have hp4_47 : 47 ≤ p4 := by
        have h45 : p4 ≠ 45 := fun h => by subst h; exact absurd hp4 (by decide)
        have := hp4.eq_two_or_odd.resolve_left (by omega); omega
      have hp5_53 : 53 ≤ p5 := by
        have h49 : p5 ≠ 49 := fun h => by subst h; exact absurd hp5 (by decide)
        have h51 : p5 ≠ 51 := fun h => by subst h; exact absurd hp5 (by decide)
        have := hp5.eq_two_or_odd.resolve_left (by omega); omega
      have hp6_59 : 59 ≤ p6 := by
        have h55 : p6 ≠ 55 := fun h => by subst h; exact absurd hp6 (by decide)
        have h57 : p6 ≠ 57 := fun h => by subst h; exact absurd hp6 (by decide)
        have := hp6.eq_two_or_odd.resolve_left (by omega); omega
      exact p2_bad_case_a1 (k2 := 41) (k3 := 43) (k4 := 47) (k5 := 53) (k6 := 59)
        le_rfl hp3_43 hp4_47 hp5_53 hp6_59
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hn_eq hs_eq hAb (by norm_num)

private lemma cov_m2_of_a1 {p2 c2 : ℕ} (hp2 : p2.Prime) (hp2_11 : 11 ≤ p2) (hp2_31 : p2 ≤ 31)
    (hc2 : 1 ≤ c2) : Cov (135 * p2 ^ c2) := by
  have hp2_mem : p2 ∈ [11, 13, 17, 19, 23, 29, 31] := by
    have : (List.range 32).all (fun q => Nat.ble q 10 || !decide (Nat.Prime q) ||
        [11, 13, 17, 19, 23, 29, 31].contains q) = true := by decide +kernel
    have h1 := List.all_eq_true.mp this p2 (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, decide_eq_false_iff_not,
      List.contains_iff_mem] at h1
    rcases h1 with (hlt | hnp) | hmem
    · omega
    · exact absurd hp2 hnp
    · exact hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp2_mem
  rcases hp2_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cov_135_p_pow hp2 hp2_11 (by decide) okPs.1 c2 hc2
  · exact cov_135_p_pow hp2 hp2_11 (by decide) okPs.2.1 c2 hc2
  · exact cov_135_p_pow hp2 hp2_11 (by decide) okPs.2.2.1 c2 hc2
  · exact cov_135_p_pow hp2 hp2_11 (by decide) okPs.2.2.2.1 c2 hc2
  · exact cov_135_p_pow hp2 hp2_11 (by decide) okPs.2.2.2.2.1 c2 hc2
  · exact cov_135_p_pow hp2 hp2_11 (by decide) okPs.2.2.2.2.2.1 c2 hc2
  · exact cov_135_p_pow hp2 hp2_11 (by decide) okPs.2.2.2.2.2.2 c2 hc2

private lemma m2_bounds_of_a1 {M2 s2 p2 c2 : ℕ}
    (hp2_11 : 11 ≤ p2) (hc2 : 1 ≤ c2)
    (hM2 : M2 = 135 * p2 ^ c2) (hs2 : s2 = 240 * sigmaPE p2 c2) :
    30 ≤ 2 * M2 - s2 ∧ 135 ∣ M2 ∧ 135 < M2 ∧ 7 * M2 ≤ 4 * s2 := by
  have hp2_sub := sigmaPE_mul_sub_lt_of_le (by norm_num) hp2_11 c2
  have h45 : 45 * s2 < 88 * M2 := by
    calc 45 * s2 = 1080 * (sigmaPE p2 c2 * 10) := by rw [hs2]; ring
      _ < 1080 * (p2 ^ c2 * 11) := Nat.mul_lt_mul_of_pos_left hp2_sub (by norm_num)
      _ = 88 * M2 := by rw [hM2]; ring
  have hp2_pow : 11 ≤ p2 ^ c2 := le_trans hp2_11 (Nat.le_self_pow (by omega) p2)
  have h1485 : 1485 ≤ M2 := by
    have := Nat.mul_le_mul_left 135 hp2_pow
    rw [hM2]; linarith
  have h74 : 7 * M2 ≤ 4 * s2 := by
    have hp_ge : p2 ^ c2 ≤ sigmaPE p2 c2 := by
      obtain ⟨j, rfl⟩ : ∃ j, c2 = j + 1 := ⟨c2 - 1, by omega⟩
      simp only [sigmaPE]; exact Nat.le_add_left _ _
    have h16_9 : 16 * M2 ≤ 9 * s2 := by
      calc 16 * M2 = 2160 * p2 ^ c2 := by rw [hM2]; ring
        _ ≤ 2160 * sigmaPE p2 c2 := Nat.mul_le_mul_left 2160 hp_ge
        _ = 9 * s2 := by rw [hs2]; ring
    omega
  exact ⟨by omega, ⟨p2 ^ c2, hM2⟩, by omega, h74⟩

private lemma p2_le_61 {n sN a p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 : ℕ}
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hn_eq : n = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6)
    (hs_eq : sN = 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3 * sigmaPE p4 c4 * sigmaPE p5 c5 * sigmaPE p6 c6)
    (hAb : 2 * n < sN) :
    p2 ≤ 61 := by
  by_contra hp67'
  have hp67 : 67 ≤ p2 := by
    have h63 : p2 ≠ 63 := fun h => by subst h; exact absurd hp2 (by decide)
    have h65 : p2 ≠ 65 := fun h => by subst h; exact absurd hp2 (by decide)
    have := hp2.eq_two_or_odd.resolve_left (by omega)
    omega
  have h5_lt : sigmaPE 5 a * 4 < 5 * 5 ^ a := sigmaPE_mul_sub_lt (by norm_num) a
  have hM1_lt : 27 * (40 * sigmaPE 5 a) < 50 * (27 * 5 ^ a) := by
    calc 27 * (40 * sigmaPE 5 a) = 270 * (sigmaPE 5 a * 4) := by ring
      _ < 270 * (5 * 5 ^ a) := Nat.mul_lt_mul_of_pos_left h5_lt (by norm_num)
      _ = 50 * (27 * 5 ^ a) := by ring
  have hrat := prod_sigmaPE_mul_sub_lt [(p2, c2), (p3, c3), (p4, c4), (p5, c5), (p6, c6)]
    (b := 67) (by norm_num) (by simp) (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hp2, hp67⟩
      · exact ⟨hp3, by omega⟩
      · exact ⟨hp4, by omega⟩
      · exact ⟨hp5, by omega⟩
      · exact ⟨hp6, by omega⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_cons, List.length_nil] at hrat
  have hmul_prod := Nat.mul_lt_mul'' hM1_lt hrat
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
      (pow_pos (by norm_num) a)) (pow_pos hp2.pos c2)) (pow_pos hp3.pos c3))
      (pow_pos hp4.pos c4)) (pow_pos hp5.pos c5)) (pow_pos hp6.pos c6)
  have hcoef : 50 * 67 ^ 5 < 2 * 27 * 66 ^ 5 := by norm_num
  have hcontr : sN * (27 * 66 ^ 5) < 2 * n * (27 * 66 ^ 5) := by
    calc sN * (27 * 66 ^ 5)
        = (27 * (40 * sigmaPE 5 a)) *
            ((sigmaPE p2 c2 * (sigmaPE p3 c3 * (sigmaPE p4 c4 * (sigmaPE p5 c5 * sigmaPE p6 c6)))) * 66 ^ 5) := by
          rw [hs_eq]; ring
      _ < (50 * (27 * 5 ^ a)) *
            ((p2 ^ c2 * (p3 ^ c3 * (p4 ^ c4 * (p5 ^ c5 * p6 ^ c6)))) * 67 ^ 5) := hmul_prod
      _ = (50 * 67 ^ 5) * n := by rw [hn_eq]; ring
      _ < (2 * 27 * 66 ^ 5) * n := Nat.mul_lt_mul_of_pos_right hcoef hn_pos
      _ = 2 * n * (27 * 66 ^ 5) := by ring
  have := Nat.lt_of_mul_lt_mul_right hcontr
  omega

private lemma p2_13_of_a2 {n a p2 c2 tail : ℕ}
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha2 : 2 ≤ a) (hc2 : 1 ≤ c2) (hp2 : p2.Prime) (hp2_11 : 11 ≤ p2) (htail : 13 ≤ tail)
    (hn_eq : n = 27 * 5 ^ a * p2 ^ c2 * tail) :
    13 ≤ p2 := by
  by_contra hp11
  have hp2_odd := hp2.eq_two_or_odd.resolve_left (by omega)
  have hp_eq : p2 = 11 := by omega
  subst hp_eq
  have h7425_dvd : 7425 ∣ n := by
    obtain ⟨j, hj⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, c2 = k + 1 := ⟨c2 - 1, by omega⟩
    exact ⟨5 ^ j * 11 ^ k * tail, by rw [hn_eq, hj, hk]; ring⟩
  have h7425_lt : 7425 < n := by
    have h5 : 25 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha2)
    have h11 : 11 ≤ 11 ^ c2 := Nat.le_self_pow (by omega) 11
    have hm1 : 275 ≤ 5 ^ a * 11 ^ c2 := Nat.mul_le_mul h5 h11
    have hm2 : 7425 ≤ 27 * (5 ^ a * 11 ^ c2) := by
      have := Nat.mul_le_mul_left 27 hm1; linarith
    have hm3 : 7425 * 13 ≤ (27 * (5 ^ a * 11 ^ c2)) * tail := Nat.mul_le_mul hm2 htail
    have hne : (27 * (5 ^ a * 11 ^ c2)) * tail = n := by rw [hn_eq]; ring
    omega
  have h7425_def := def_sig (by norm_num) (hdef 7425 (Nat.mem_properDivisors.mpr ⟨h7425_dvd, h7425_lt⟩))
  have h7425_sig := sum_divisors_7425
  omega

private lemma hd2_30_of_a2 {n M2 s2 a p2 c2 tail : ℕ}
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha2 : 2 ≤ a) (hc2 : 1 ≤ c2) (hp2 : p2.Prime) (hp2_13 : 13 ≤ p2) (htail : 17 ≤ tail)
    (hn_eq : n = M2 * tail) (hM2 : M2 = 27 * 5 ^ a * p2 ^ c2)
    (hs2 : s2 = 40 * sigmaPE 5 a * sigmaPE p2 c2) :
    30 ≤ 2 * M2 - s2 ∧ 7 * M2 ≤ 4 * s2 := by
  have h5_lt : sigmaPE 5 a * 4 < 5 * 5 ^ a := sigmaPE_mul_sub_lt (by norm_num) a
  have hd2_30 : 30 ≤ 2 * M2 - s2 := by
    by_cases hp17 : 17 ≤ p2
    · have hp_lt := sigmaPE_mul_sub_lt_of_le (by norm_num) hp17 c2
      have h1 : 40 * sigmaPE 5 a * 4 < 200 * 5 ^ a := by
        calc 40 * sigmaPE 5 a * 4 = 40 * (sigmaPE 5 a * 4) := by ring
          _ < 40 * (5 * 5 ^ a) := Nat.mul_lt_mul_of_pos_left h5_lt (by norm_num)
          _ = 200 * 5 ^ a := by ring
      have h2 := Nat.mul_lt_mul'' h1 hp_lt
      have h432 : 216 * s2 < 425 * M2 := by
        have hmul8 : 216 * s2 * 8 < 425 * M2 * 8 := by
          calc 216 * s2 * 8 = 27 * ((40 * sigmaPE 5 a * 4) * (sigmaPE p2 c2 * 16)) := by rw [hs2]; ring
            _ < 27 * ((200 * 5 ^ a) * (p2 ^ c2 * 17)) := Nat.mul_lt_mul_of_pos_left h2 (by norm_num)
            _ = 425 * M2 * 8 := by rw [hM2]; ring
        exact Nat.lt_of_mul_lt_mul_right hmul8
      have hM2_big : 11475 ≤ M2 := by
        have h5 : 25 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha2)
        have hp : 17 ≤ p2 ^ c2 := le_trans hp17 (Nat.le_self_pow (by omega) p2)
        have hm1 : 425 ≤ 5 ^ a * p2 ^ c2 := Nat.mul_le_mul h5 hp
        have hm2 := Nat.mul_le_mul_left 27 hm1
        rw [hM2]; linarith
      omega
    · have hp2_odd := hp2.eq_two_or_odd.resolve_left (by omega)
      have h15 : p2 ≠ 15 := fun h => by subst h; exact absurd hp2 (by decide)
      have hp13 : p2 = 13 := by omega
      subst hp13
      by_cases ha2_eq : a = 2
      · have hp_lt := sigmaPE_mul_sub_lt_of_le (by norm_num) (by norm_num : 13 ≤ 13) c2
        have hs2_1240 : s2 = 1240 * sigmaPE 13 c2 := by
          rw [hs2, ha2_eq]; norm_num [sigmaPE]
        have hM2_675 : M2 = 675 * 13 ^ c2 := by rw [hM2, ha2_eq]; norm_num
        have h405 : 405 * s2 < 806 * M2 := by
          have hmul12 : 405 * s2 * 12 < 806 * M2 * 12 := by
            calc 405 * s2 * 12 = (405 * 1240) * (sigmaPE 13 c2 * 12) := by rw [hs2_1240]; ring
              _ < (405 * 1240) * (13 ^ c2 * 13) := Nat.mul_lt_mul_of_pos_left hp_lt (by norm_num)
              _ = 806 * M2 * 12 := by rw [hM2_675]; ring
          exact Nat.lt_of_mul_lt_mul_right hmul12
        have hM2_8775 : 8775 ≤ M2 := by
          have := Nat.mul_le_mul_left 675 (Nat.le_self_pow (by omega) 13 : 13 ≤ 13 ^ c2)
          rw [hM2_675]; linarith
        omega
      · have ha3 : 3 ≤ a := by omega
        have hc2_eq : c2 = 1 := by
          by_contra hc2_2
          have hc2_ge2 : 2 ≤ c2 := by omega
          have h570375_dvd : 570375 ∣ n := by
            obtain ⟨j, hj⟩ : ∃ j, a = j + 3 := ⟨a - 3, by omega⟩
            obtain ⟨k, hk⟩ : ∃ k, c2 = k + 2 := ⟨c2 - 2, by omega⟩
            exact ⟨5 ^ j * 13 ^ k * tail, by rw [hn_eq, hM2, hj, hk]; ring⟩
          have h570375_lt : 570375 < n := by
            have h5 : 125 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha3)
            have h13 : 169 ≤ 13 ^ c2 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc2_ge2)
            have hle : 570375 ≤ M2 := by
              have hm1 : 125 * 169 ≤ 5 ^ a * 13 ^ c2 := Nat.mul_le_mul h5 h13
              have hm2 := Nat.mul_le_mul_left 27 hm1
              rw [hM2]; linarith
            have hm3 : 570375 * 17 ≤ M2 * tail := Nat.mul_le_mul hle htail
            rw [hn_eq]; omega
          have h570375_def := def_sig (by norm_num)
            (hdef 570375 (Nat.mem_properDivisors.mpr ⟨h570375_dvd, h570375_lt⟩))
          have h570375_sig := sum_divisors_570375
          omega
        have hs2_560 : s2 = 560 * sigmaPE 5 a := by
          rw [hs2, hc2_eq, show sigmaPE 13 1 = 14 by norm_num [sigmaPE]]; ring
        have hM2_351 : M2 = 351 * 5 ^ a := by rw [hM2, hc2_eq]; ring
        have h351 : 351 * s2 < 700 * M2 := by
          have hmul4 : 351 * s2 * 4 < 700 * M2 * 4 := by
            calc 351 * s2 * 4 = (351 * 560) * (sigmaPE 5 a * 4) := by rw [hs2_560]; ring
              _ < (351 * 560) * (5 * 5 ^ a) := Nat.mul_lt_mul_of_pos_left h5_lt (by norm_num)
              _ = 700 * M2 * 4 := by rw [hM2_351]; ring
          exact Nat.lt_of_mul_lt_mul_right hmul4
        have hM2_43875 : 43875 ≤ M2 := by
          have h5 : 125 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha3)
          have hm1 := Nat.mul_le_mul_left 351 h5
          rw [hM2_351]; linarith
        omega
  have h74 : 7 * M2 ≤ 4 * s2 := by
    have h65 : 6 * 5 ^ a ≤ 5 * sigmaPE 5 a := by
      obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      have hgj : 5 ^ j ≤ sigmaPE 5 j := by
        cases j with
        | zero => simp [sigmaPE]
        | succ j => simp only [sigmaPE]; exact Nat.le_add_left _ _
      have : sigmaPE 5 (j + 1) = sigmaPE 5 j + 5 ^ (j + 1) := rfl
      rw [this, pow_succ]; omega
    have hp2_ge : p2 ^ c2 ≤ sigmaPE p2 c2 := by
      obtain ⟨j, rfl⟩ : ∃ j, c2 = j + 1 := ⟨c2 - 1, by omega⟩
      simp only [sigmaPE]; exact Nat.le_add_left _ _
    have h16_9 : 16 * M2 ≤ 9 * s2 := by
      have hm := Nat.mul_le_mul h65 hp2_ge
      calc 16 * M2 = 16 * (27 * 5 ^ a * p2 ^ c2) := by rw [hM2]
        _ = 72 * ((6 * 5 ^ a) * p2 ^ c2) := by ring
        _ ≤ 72 * ((5 * sigmaPE 5 a) * sigmaPE p2 c2) := Nat.mul_le_mul_left 72 hm
        _ = 9 * s2 := by rw [hs2]; ring
    omega
  exact ⟨hd2_30, h74⟩

private lemma mul_gt_left {a b : ℕ} (ha : 0 < a) (hb : 2 ≤ b) : a < a * b := by
  calc a = a * 1 := (mul_one a).symm
    _ < a * b := Nat.mul_lt_mul_of_pos_left (by omega) ha

private lemma sub_two_mul_eq {sp n s : ℕ} (h : sp + n = s) : sp - n = s - 2 * n := by omega

private lemma ab_sig_of_prop {n sp s : ℕ} (hprop : sp + n = s) (hAb : n < sp) : 2 * n < s := by
  omega

private lemma mod20_gap_cases {M s : ℕ} (hdef : s < 2 * M)
    (hs : s % 20 = 0) (hM : (2 * M) % 20 = 10) :
    2 * M - s = 10 ∨ 30 ≤ 2 * M - s := by omega

private lemma mod20_gap_ge10 {M s : ℕ} (hdef : s < 2 * M)
    (hs : s % 20 = 0) (hM : (2 * M) % 20 = 10) :
    10 ≤ 2 * M - s := by omega

private lemma gap_p3_arith {M2 s2 sp2 p3 : ℕ} (hprop : sp2 + M2 = s2)
    (h74 : 7 * M2 ≤ 4 * s2) (hd : 30 ≤ 2 * M2 - s2)
    (hp_bd : p3 * (2 * M2 - s2) < 8 * M2) (hmin : 1485 ≤ M2) :
    2 * p3 + 135 ≤ sp2 := by
  have h30p : 30 * p3 < 8 * M2 := by
    calc 30 * p3 = p3 * 30 := by ring
      _ ≤ p3 * (2 * M2 - s2) := Nat.mul_le_mul_left p3 hd
      _ < 8 * M2 := hp_bd
  omega

private lemma gap_p4_arith {M3 s3 sp3 p4 : ℕ} (hprop : sp3 + M3 = s3)
    (h74 : 7 * M3 ≤ 4 * s3) (hd : 30 ≤ 2 * M3 - s3)
    (hp_bd : p4 * (2 * M3 - s3) < 6 * M3) (hmin : 19305 ≤ M3) :
    2 * p4 + 135 ≤ sp3 := by
  have h30p : 30 * p4 < 6 * M3 := by
    calc 30 * p4 = p4 * 30 := by ring
      _ ≤ p4 * (2 * M3 - s3) := Nat.mul_le_mul_left p4 hd
      _ < 6 * M3 := hp_bd
  omega

private lemma gap_p5_arith10 {M4 s4 sp4 p5 : ℕ} (hprop : sp4 + M4 = s4)
    (hd : 2 * M4 - s4 = 10) (hp_bd : p5 * (2 * M4 - s4) < 4 * M4) (hmin : 328185 ≤ M4) :
    2 * p5 + 135 ≤ sp4 := by
  have h10p : 10 * p5 < 4 * M4 := by
    calc 10 * p5 = p5 * 10 := by ring
      _ = p5 * (2 * M4 - s4) := by rw [hd]
      _ < 4 * M4 := hp_bd
  omega

private lemma gap_p5_arith30 {M4 s4 sp4 p5 : ℕ} (hprop : sp4 + M4 = s4)
    (h74 : 7 * M4 ≤ 4 * s4) (hd : 30 ≤ 2 * M4 - s4)
    (hp_bd : p5 * (2 * M4 - s4) < 4 * M4) (hmin : 328185 ≤ M4) :
    2 * p5 + 135 ≤ sp4 := by
  have h30p : 30 * p5 < 4 * M4 := by
    calc 30 * p5 = p5 * 30 := by ring
      _ ≤ p5 * (2 * M4 - s4) := Nat.mul_le_mul_left p5 hd
      _ < 4 * M4 := hp_bd
  omega

private lemma gap_p6_arith {M5 s5 sp5 p6 : ℕ} (hprop : sp5 + M5 = s5)
    (h74 : 7 * M5 ≤ 4 * s5) (hd : 10 ≤ 2 * M5 - s5)
    (hp_bd : p6 * (2 * M5 - s5) < 2 * M5) (hmin : 6235515 ≤ M5) :
    2 * p6 + 135 ≤ sp5 := by
  have h10p : 10 * p6 < 2 * M5 := by
    calc 10 * p6 = p6 * 10 := by ring
      _ ≤ p6 * (2 * M5 - s5) := Nat.mul_le_mul_left p6 hd
      _ < 2 * M5 := hp_bd
  omega

private lemma pseudoperfect_of_small_excess {n s6 : ℕ} (hn_pos : 0 < n) (hAb : n.Abundant)
    (h135 : 135 ∣ n) (h135_lt : 135 < n) (hs6 : ∑ d ∈ n.divisors, d = s6)
    (hm_1 : 10 ∣ s6) (hm_2 : 10 ∣ 2 * n)
    (hE_sm : (∑ d ∈ n.properDivisors, d) - n < 68) :
    n.Pseudoperfect := by
  have hAb' : n < ∑ d ∈ n.properDivisors, d := hAb
  set sp := ∑ d ∈ n.properDivisors, d
  set E := sp - n
  have hprop : sp + n = s6 := by rw [← hs6]; exact propsum hn_pos
  have hE_s6 : E = s6 - 2 * n := sub_two_mul_eq hprop
  have hE_pos : 0 < E := by omega
  have hE_dvd10 : 10 ∣ E := by rw [hE_s6]; exact Nat.dvd_sub hm_1 hm_2
  obtain ⟨T, hT, hs⟩ := small_excess_135 h135 h135_lt hE_pos hE_dvd10 hE_sm
  exact ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, by
    have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hT; omega⟩

private lemma pseudoperfect_of_cov {n : ℕ} (hn_pos : 0 < n) (h135_lt : 135 < n)
    (hAb : n.Abundant) (hE_ge : 68 ≤ (∑ d ∈ n.properDivisors, d) - n) (hcov : Cov n) :
    n.Pseudoperfect := by
  have hAb' : n < ∑ d ∈ n.properDivisors, d := hAb
  set sp := ∑ d ∈ n.properDivisors, d
  set E := sp - n
  have hE_hi : E + 68 ≤ sp := by omega
  obtain ⟨T, hT, hs⟩ := hcov E hE_ge hE_hi
  exact ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, by
    have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hT; omega⟩

private lemma gap_p4_step {n M3 s3 a p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 : ℕ}
    (hn : n < 10 ^ 21) (ha : 1 ≤ a) (hc2 : 1 ≤ c2) (hc3 : 1 ≤ c3)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hc6 : 1 ≤ c6)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp2_11 : 11 ≤ p2) (hp2_61 : p2 ≤ 61)
    (hp23 : p2 < p3) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hM3_pos : 0 < M3) (hM3_eq : M3 = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3)
    (hs3_div : ∑ d ∈ M3.divisors, d = s3)
    (hs3_val : s3 = 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3)
    (hn_M3 : n = M3 * (p4 ^ c4 * p5 ^ c5 * p6 ^ c6))
    (hM3_def : s3 < 2 * M3)
    (hd3_cases : 2 * M3 - s3 = 10 ∨ 30 ≤ 2 * M3 - s3)
    (hp4_bd : p4 * (2 * M3 - s3) < 6 * M3)
    (h74_M3 : 7 * M3 ≤ 4 * s3) (hM3_19305 : 19305 ≤ M3) :
    2 * p4 + 135 ≤ ∑ d ∈ M3.properDivisors, d := by
  have hM3_prop : ∑ d ∈ M3.properDivisors, d + M3 = s3 := by
    rw [← hs3_div]; exact propsum hM3_pos
  rcases hd3_cases with hd3_10 | hd3_30
  · by_cases hM3_sm : M3 < 300000
    · rw [hM3_eq] at hM3_sm
      have hM3_def' : 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3 <
          2 * (27 * 5 ^ a * p2 ^ c2 * p3 ^ c3) := by
        rw [← hs3_val, ← hM3_eq]; exact hM3_def
      have h30 := no_small_p4_gap10 ha hc2 hc3 hp2 hp3 hp2_11 hp2_61 hp23 hM3_sm hM3_def'
      rw [← hs3_val, ← hM3_eq] at h30
      omega
    · have hM3_300k : 300000 ≤ M3 := by omega
      have hbd := m3_300k_gap10 hn hM3_300k hc4 hc5 hc6 hp45 hp56 hn_M3
      have hsp_eq : M3 - 10 = ∑ d ∈ M3.properDivisors, d := by omega
      exact hsp_eq ▸ hbd
  · exact gap_p4_arith hM3_prop h74_M3 hd3_30 hp4_bd hM3_19305

private lemma build_m2_facts {n M1 M2 s2 s6 a p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 : ℕ}
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : 1 ≤ a) (hc2 : 1 ≤ c2) (hc3 : 1 ≤ c3)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp2_11 : 11 ≤ p2) (hp3_13 : 13 ≤ p3) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hM1_pos : 0 < M1) (hM1_eq : M1 = 27 * 5 ^ a) (hM2_eq : M2 = M1 * p2 ^ c2)
    (hn_eq : n = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6)
    (hn_M2 : n = M2 * (p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6))
    (hs2_flat : s2 = 40 * sigmaPE 5 a * sigmaPE p2 c2)
    (hs6_flat : s6 = 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3 *
      sigmaPE p4 c4 * sigmaPE p5 c5 * sigmaPE p6 c6)
    (hnd_p2_M1 : ¬ p2 ∣ M1) (hAb_sig : 2 * n < s6) :
    Cov M2 ∧ 30 ≤ 2 * M2 - s2 ∧ 135 ∣ M2 ∧ 135 < M2 ∧ 7 * M2 ≤ 4 * s2 ∧ p2 ≤ 61 := by
  have hc2_pos : 0 < p2 ^ c2 := pow_pos hp2.pos c2
  have hc4_pos : 0 < p4 ^ c4 := pow_pos hp4.pos c4
  have hc5_pos : 0 < p5 ^ c5 := pow_pos hp5.pos c5
  have hc6_pos : 0 < p6 ^ c6 := pow_pos hp6.pos c6
  have hM2_flat : M2 = 27 * 5 ^ a * p2 ^ c2 := by rw [hM2_eq, hM1_eq]
  by_cases ha1 : a = 1
  · have hn_135 : n = 135 * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by
      rw [hn_eq, ha1]; ring
    have hs_240 : s6 = 240 * sigmaPE p2 c2 * sigmaPE p3 c3 * sigmaPE p4 c4 * sigmaPE p5 c5 * sigmaPE p6 c6 := by
      rw [hs6_flat, ha1, show sigmaPE 5 1 = 6 by norm_num [sigmaPE]]
    have hp2_31 := p2_le_31_of_a1 hp2 hp3 hp4 hp5 hp6 hp2_11 hp23 hp34 hp45 hp56 hn_135 hs_240 hAb_sig
    have hM2_135 : M2 = 135 * p2 ^ c2 := by rw [hM2_flat, ha1]; ring
    have hs2_240 : s2 = 240 * sigmaPE p2 c2 := by
      rw [hs2_flat, ha1, show sigmaPE 5 1 = 6 by norm_num [sigmaPE]]
    have hcov : Cov M2 := by rw [hM2_135]; exact cov_m2_of_a1 hp2 hp2_11 hp2_31 hc2
    have hbd := m2_bounds_of_a1 hp2_11 hc2 hM2_135 hs2_240
    exact ⟨hcov, hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2, le_trans hp2_31 (by norm_num)⟩
  · have ha2 : 2 ≤ a := by omega
    have hp2_13 : 13 ≤ p2 := by
      have ht13 : 13 ≤ p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by
        have hp3_pow : 13 ≤ p3 ^ c3 := le_trans hp3_13 (Nat.le_self_pow (by omega) p3)
        have hrest : 1 ≤ p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := Nat.mul_pos (Nat.mul_pos hc4_pos hc5_pos) hc6_pos
        calc 13 ≤ p3 ^ c3 := hp3_pow
          _ ≤ p3 ^ c3 * (p4 ^ c4 * p5 ^ c5 * p6 ^ c6) := Nat.le_mul_of_pos_right _ hrest
          _ = p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by ring
      exact p2_13_of_a2 hdef ha2 hc2 hp2 hp2_11 ht13 (by rw [hn_eq]; ring)
    have hp2_61 := p2_le_61 hp2 hp3 hp4 hp5 hp6 hp23 hp34 hp45 hp56 hn_eq hs6_flat hAb_sig
    have hM1_cov : Cov M1 := by
      obtain ⟨k, hk⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      rw [hM1_eq, hk]; exact cov_five_pow k
    have h675_M1 : 675 ∣ M1 := by
      obtain ⟨j, hj⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
      exact ⟨5 ^ j, by rw [hM1_eq, hj]; ring⟩
    have h135_M1 : 135 ∣ M1 := dvd_trans ⟨5, by norm_num⟩ h675_M1
    have h135_lt_M1 : 135 < M1 := lt_of_lt_of_le (by norm_num : 135 < 675) (Nat.le_of_dvd hM1_pos h675_M1)
    have hM1_propsum : 565 ≤ ∑ d ∈ M1.properDivisors, d := by
      calc 565 = ∑ d ∈ (675 : ℕ).properDivisors, d := sum_proper_675.symm
        _ ≤ ∑ d ∈ M1.properDivisors, d := propsum_mono h675_M1 hM1_pos.ne'
    have hgap_p2 : 2 * p2 + 135 ≤ ∑ d ∈ M1.properDivisors, d := by
      have h1 : 2 * p2 + 135 ≤ 565 := by omega
      exact le_trans h1 hM1_propsum
    have hM2_cov : Cov M2 := by
      rw [hM2_eq]
      exact cov_qlift hp2 (by omega) hnd_p2_M1 h135_M1 h135_lt_M1 hM1_cov hgap_p2 c2
    have ht17 : 17 ≤ p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by
      have hp3_17 : 17 ≤ p3 ^ c3 := by
        have h15 : p3 ≠ 15 := fun h => by subst h; exact absurd hp3 (by decide)
        have := hp3.eq_two_or_odd.resolve_left (by omega)
        exact le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have hrest : 1 ≤ p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := Nat.mul_pos (Nat.mul_pos hc4_pos hc5_pos) hc6_pos
      calc 17 ≤ p3 ^ c3 := hp3_17
        _ ≤ p3 ^ c3 * (p4 ^ c4 * p5 ^ c5 * p6 ^ c6) := Nat.le_mul_of_pos_right _ hrest
        _ = p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by ring
    have hbd := hd2_30_of_a2 hdef ha2 hc2 hp2 hp2_13 ht17 hn_M2 hM2_flat hs2_flat
    have h135_M2 : 135 ∣ M2 := by rw [hM2_eq]; exact dvd_mul_of_dvd_left h135_M1 _
    have h135_lt_M2 : 135 < M2 :=
      lt_of_lt_of_le h135_lt_M1 (by rw [hM2_eq]; exact Nat.le_mul_of_pos_right M1 hc2_pos)
    exact ⟨hM2_cov, hbd.1, h135_M2, h135_lt_M2, hbd.2, hp2_61⟩

private lemma chain_m2_to_m4 {n M2 M3 M4 s2 s3 s4 s5 s6 a p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 : ℕ}
    (hn : n < 10 ^ 21) (hn_pos : 0 < n) (hodd : Odd n) (hv3 : n.factorization 3 = 3)
    (ha : 1 ≤ a) (hc2 : 1 ≤ c2) (hc3 : 1 ≤ c3) (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hc6 : 1 ≤ c6)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp2_11 : 11 ≤ p2) (hp3_13 : 13 ≤ p3) (hp4_17 : 17 ≤ p4) (hp2_61 : p2 ≤ 61)
    (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hM2_pos : 0 < M2) (hM3_pos : 0 < M3) (hM2_1485 : 1485 ≤ M2)
    (hM3_eq : M3 = M2 * p3 ^ c3) (hM4_eq : M4 = M3 * p4 ^ c4)
    (hM3_flat : M3 = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3)
    (hn_M2 : n = M2 * (p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6))
    (hn_M3 : n = M3 * (p4 ^ c4 * p5 ^ c5 * p6 ^ c6))
    (hs2_pos : 0 < s2) (hs3_pos : 0 < s3)
    (hs2 : ∑ d ∈ M2.divisors, d = s2) (hs3 : ∑ d ∈ M3.divisors, d = s3)
    (hs3_val : s3 = s2 * sigmaPE p3 c3) (hs4_val : s4 = s3 * sigmaPE p4 c4)
    (hs5_val : s5 = s4 * sigmaPE p5 c5) (hs6_val : s6 = s5 * sigmaPE p6 c6)
    (hs3_flat : s3 = 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3)
    (hM2_def : s2 < 2 * M2) (hM3_def : s3 < 2 * M3) (hAb_sig : 2 * n < s6)
    (hnd_p3_M2 : ¬ p3 ∣ M2) (hnd_p4_M3 : ¬ p4 ∣ M3)
    (hcovM2 : Cov M2) (hd2_30 : 30 ≤ 2 * M2 - s2)
    (h135_M2 : 135 ∣ M2) (h135_lt_M2 : 135 < M2) (h74_M2 : 7 * M2 ≤ 4 * s2) :
    Cov M4 ∧ 135 ∣ M4 ∧ 135 < M4 ∧ 7 * M4 ≤ 4 * s4 ∧ 328185 ≤ M4 := by
  have hc3_pos : 0 < p3 ^ c3 := pow_pos hp3.pos c3
  have hc4_pos : 0 < p4 ^ c4 := pow_pos hp4.pos c4
  have hp3_bd : p3 * (2 * M2 - s2) < 8 * M2 := by
    refine rem_primes_bound (by omega) hs2_pos hM2_def
      [(p3, c3), (p4, c4), (p5, c5), (p6, c6)] (by simp) (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨hp3, le_rfl⟩
        · exact ⟨hp4, by omega⟩
        · exact ⟨hp5, by omega⟩
        · exact ⟨hp6, by omega⟩) ?_
    have hln : M2 * ([(p3, c3), (p4, c4), (p5, c5), (p6, c6)].map fun x => x.1 ^ x.2).prod = n := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hn_M2]; ring
    have hls : s2 * ([(p3, c3), (p4, c4), (p5, c5), (p6, c6)].map fun x => sigmaPE x.1 x.2).prod = s6 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hs6_val, hs5_val, hs4_val, hs3_val]; ring
    rw [hln, hls]; exact hAb_sig
  have hM2_prop : ∑ d ∈ M2.properDivisors, d + M2 = s2 := by rw [← hs2]; exact propsum hM2_pos
  have hgap_p3 : 2 * p3 + 135 ≤ ∑ d ∈ M2.properDivisors, d :=
    gap_p3_arith hM2_prop h74_M2 hd2_30 hp3_bd hM2_1485
  have hcovM3 : Cov M3 := by
    rw [hM3_eq]; exact cov_qlift hp3 (by omega) hnd_p3_M2 h135_M2 h135_lt_M2 hcovM2 hgap_p3 c3
  have h135_M3 : 135 ∣ M3 := by rw [hM3_eq]; exact dvd_mul_of_dvd_left h135_M2 _
  have h135_lt_M3 : 135 < M3 :=
    lt_of_lt_of_le h135_lt_M2 (by rw [hM3_eq]; exact Nat.le_mul_of_pos_right M2 hc3_pos)
  have h74_M3 : 7 * M3 ≤ 4 * s3 := by rw [hM3_eq]; exact h74_lift h74_M2 hs3_val hc3
  have hM3_19305 : 19305 ≤ M3 := by
    have h13 : 13 ≤ p3 ^ c3 := le_trans hp3_13 (Nat.le_self_pow (by omega) p3)
    have := Nat.mul_le_mul hM2_1485 h13
    rw [hM3_eq]; linarith
  have hM3_mod := mod10_of_prefix hn_pos hodd hv3 ha
    (M := M3) (m := 5 ^ a * p2 ^ c2 * p3 ^ c3) (tail := p4 ^ c4 * p5 ^ c5 * p6 ^ c6)
    (by rw [hM3_flat]; ring) hn_M3 ⟨p2 ^ c2 * p3 ^ c3, by ring⟩
  rw [hs3] at hM3_mod
  have hd3_cases := mod20_gap_cases hM3_def hM3_mod.2.2.1 hM3_mod.2.2.2
  have hp4_bd : p4 * (2 * M3 - s3) < 6 * M3 := by
    refine rem_primes_bound (by omega) hs3_pos hM3_def
      [(p4, c4), (p5, c5), (p6, c6)] (by simp) (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hp4, le_rfl⟩
        · exact ⟨hp5, by omega⟩
        · exact ⟨hp6, by omega⟩) ?_
    have hln : M3 * ([(p4, c4), (p5, c5), (p6, c6)].map fun x => x.1 ^ x.2).prod = n := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hn_M3]; ring
    have hls : s3 * ([(p4, c4), (p5, c5), (p6, c6)].map fun x => sigmaPE x.1 x.2).prod = s6 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hs6_val, hs5_val, hs4_val]; ring
    rw [hln, hls]; exact hAb_sig
  have hgap_p4 : 2 * p4 + 135 ≤ ∑ d ∈ M3.properDivisors, d :=
    gap_p4_step hn ha hc2 hc3 hc4 hc5 hc6 hp2 hp3 hp2_11 hp2_61 hp23 hp45 hp56
      hM3_pos hM3_flat hs3 hs3_flat hn_M3 hM3_def hd3_cases hp4_bd h74_M3 hM3_19305
  have hcovM4 : Cov M4 := by
    rw [hM4_eq]; exact cov_qlift hp4 (by omega) hnd_p4_M3 h135_M3 h135_lt_M3 hcovM3 hgap_p4 c4
  have h135_M4 : 135 ∣ M4 := by rw [hM4_eq]; exact dvd_mul_of_dvd_left h135_M3 _
  have h135_lt_M4 : 135 < M4 :=
    lt_of_lt_of_le h135_lt_M3 (by rw [hM4_eq]; exact Nat.le_mul_of_pos_right M3 hc4_pos)
  have h74_M4 : 7 * M4 ≤ 4 * s4 := by rw [hM4_eq]; exact h74_lift h74_M3 hs4_val hc4
  have hM4_328k : 328185 ≤ M4 := by
    have h17 : 17 ≤ p4 ^ c4 := le_trans hp4_17 (Nat.le_self_pow (by omega) p4)
    have := Nat.mul_le_mul hM3_19305 h17
    rw [hM4_eq]; linarith
  exact ⟨hcovM4, h135_M4, h135_lt_M4, h74_M4, hM4_328k⟩

private lemma chain_m4_to_n {n M4 M5 s4 s5 s6 a p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 : ℕ}
    (hn_pos : 0 < n) (hodd : Odd n) (hv3 : n.factorization 3 = 3)
    (ha : 1 ≤ a) (hc5 : 1 ≤ c5) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_19 : 19 ≤ p5) (hp56 : p5 < p6)
    (hM4_pos : 0 < M4) (hM5_pos : 0 < M5) (hM4_328k : 328185 ≤ M4)
    (hM5_eq : M5 = M4 * p5 ^ c5)
    (hM4_flat : M4 = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4)
    (hn_M4 : n = M4 * (p5 ^ c5 * p6 ^ c6)) (hn_M5 : n = M5 * p6 ^ c6)
    (hs4_pos : 0 < s4) (hs5_pos : 0 < s5)
    (hs4 : ∑ d ∈ M4.divisors, d = s4) (hs5 : ∑ d ∈ M5.divisors, d = s5)
    (hs5_val : s5 = s4 * sigmaPE p5 c5) (hs6_val : s6 = s5 * sigmaPE p6 c6)
    (hM4_def : s4 < 2 * M4) (hM5_def : s5 < 2 * M5) (hAb_sig : 2 * n < s6)
    (hnd_p5_M4 : ¬ p5 ∣ M4) (hnd_p6_M5 : ¬ p6 ∣ M5)
    (hcovM4 : Cov M4) (h135_M4 : 135 ∣ M4) (h135_lt_M4 : 135 < M4) (h74_M4 : 7 * M4 ≤ 4 * s4) :
    Cov n := by
  have hc5_pos : 0 < p5 ^ c5 := pow_pos hp5.pos c5
  have hM4_mod := mod10_of_prefix hn_pos hodd hv3 ha
    (M := M4) (m := 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4) (tail := p5 ^ c5 * p6 ^ c6)
    (by rw [hM4_flat]; ring) hn_M4 ⟨p2 ^ c2 * p3 ^ c3 * p4 ^ c4, by ring⟩
  rw [hs4] at hM4_mod
  have hd4_cases := mod20_gap_cases hM4_def hM4_mod.2.2.1 hM4_mod.2.2.2
  have hp5_bd : p5 * (2 * M4 - s4) < 4 * M4 := by
    refine rem_primes_bound (by omega) hs4_pos hM4_def
      [(p5, c5), (p6, c6)] (by simp) (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hp5, le_rfl⟩
        · exact ⟨hp6, by omega⟩) ?_
    have hln : M4 * ([(p5, c5), (p6, c6)].map fun x => x.1 ^ x.2).prod = n := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hn_M4]
    have hls : s4 * ([(p5, c5), (p6, c6)].map fun x => sigmaPE x.1 x.2).prod = s6 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hs6_val, hs5_val]; ring
    rw [hln, hls]; exact hAb_sig
  have hM4_prop : ∑ d ∈ M4.properDivisors, d + M4 = s4 := by rw [← hs4]; exact propsum hM4_pos
  have hgap_p5 : 2 * p5 + 135 ≤ ∑ d ∈ M4.properDivisors, d := by
    rcases hd4_cases with hd4_10 | hd4_30
    · exact gap_p5_arith10 hM4_prop hd4_10 hp5_bd hM4_328k
    · exact gap_p5_arith30 hM4_prop h74_M4 hd4_30 hp5_bd hM4_328k
  have hcovM5 : Cov M5 := by
    rw [hM5_eq]; exact cov_qlift hp5 (by omega) hnd_p5_M4 h135_M4 h135_lt_M4 hcovM4 hgap_p5 c5
  have h135_M5 : 135 ∣ M5 := by rw [hM5_eq]; exact dvd_mul_of_dvd_left h135_M4 _
  have h135_lt_M5 : 135 < M5 :=
    lt_of_lt_of_le h135_lt_M4 (by rw [hM5_eq]; exact Nat.le_mul_of_pos_right M4 hc5_pos)
  have h74_M5 : 7 * M5 ≤ 4 * s5 := by rw [hM5_eq]; exact h74_lift h74_M4 hs5_val hc5
  have hM5_6M : 6235515 ≤ M5 := by
    have h19 : 19 ≤ p5 ^ c5 := le_trans hp5_19 (Nat.le_self_pow (by omega) p5)
    have := Nat.mul_le_mul hM4_328k h19
    rw [hM5_eq]; linarith
  have hM5_mod := mod10_of_prefix hn_pos hodd hv3 ha
    (M := M5) (m := 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5) (tail := p6 ^ c6)
    (by rw [hM5_eq, hM4_flat]; ring) hn_M5 ⟨p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5, by ring⟩
  rw [hs5] at hM5_mod
  have hd5_10 := mod20_gap_ge10 hM5_def hM5_mod.2.2.1 hM5_mod.2.2.2
  have hp6_bd : p6 * (2 * M5 - s5) < 2 * M5 := by
    refine rem_primes_bound (by omega) hs5_pos hM5_def
      [(p6, c6)] (by simp) (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl
        exact ⟨hp6, le_rfl⟩) ?_
    have hln : M5 * ([(p6, c6)].map fun x => x.1 ^ x.2).prod = n := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hn_M5]
    have hls : s5 * ([(p6, c6)].map fun x => sigmaPE x.1 x.2).prod = s6 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hs6_val]
    rw [hln, hls]; exact hAb_sig
  have hM5_prop : ∑ d ∈ M5.properDivisors, d + M5 = s5 := by rw [← hs5]; exact propsum hM5_pos
  have hgap_p6 : 2 * p6 + 135 ≤ ∑ d ∈ M5.properDivisors, d :=
    gap_p6_arith hM5_prop h74_M5 hd5_10 hp6_bd hM5_6M
  rw [hn_M5]
  exact cov_qlift hp6 (by omega) hnd_p6_M5 h135_M5 h135_lt_M5 hcovM5 hgap_p6 c6

private lemma h1_core (n : ℕ) (hn : n < 10 ^ 21) (hodd : Odd n) (hAb : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hv3 : n.factorization 3 = 3)
    (a p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 : ℕ)
    (ha : 1 ≤ a) (hc2 : 1 ≤ c2) (hc3 : 1 ≤ c3) (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hc6 : 1 ≤ c6)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp2_lo : 5 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hn_eq : n = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6) :
    n.Pseudoperfect := by
  have h5p : (5 : ℕ).Prime := by norm_num
  have h3p : (3 : ℕ).Prime := by norm_num
  have h27pos : 0 < (27 : ℕ) := by norm_num
  have ha_pos : 0 < 5 ^ a := pow_pos h5p.pos a
  have hc2_pos : 0 < p2 ^ c2 := pow_pos hp2.pos c2
  have hc3_pos : 0 < p3 ^ c3 := pow_pos hp3.pos c3
  have hc4_pos : 0 < p4 ^ c4 := pow_pos hp4.pos c4
  have hc5_pos : 0 < p5 ^ c5 := pow_pos hp5.pos c5
  have hc6_pos : 0 < p6 ^ c6 := pow_pos hp6.pos c6
  -- Opaque prefix variables
  obtain ⟨M1, hM1_eq⟩ : ∃ M1, M1 = 27 * 5 ^ a := ⟨_, rfl⟩
  obtain ⟨M2, hM2_eq⟩ : ∃ M2, M2 = M1 * p2 ^ c2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3_eq⟩ : ∃ M3, M3 = M2 * p3 ^ c3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4_eq⟩ : ∃ M4, M4 = M3 * p4 ^ c4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5_eq⟩ : ∃ M5, M5 = M4 * p5 ^ c5 := ⟨_, rfl⟩
  have hM2_flat : M2 = 27 * 5 ^ a * p2 ^ c2 := by rw [hM2_eq, hM1_eq]
  have hM3_flat : M3 = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 := by rw [hM3_eq, hM2_flat]
  have hM4_flat : M4 = 27 * 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 := by rw [hM4_eq, hM3_flat]
  have hn_M1 : n = M1 * (p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6) := by
    rw [hn_eq, hM1_eq]; ring
  have hn_M2 : n = M2 * (p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6) := by
    rw [hn_eq, hM2_flat]; ring
  have hn_M3 : n = M3 * (p4 ^ c4 * p5 ^ c5 * p6 ^ c6) := by
    rw [hn_eq, hM3_flat]; ring
  have hn_M4 : n = M4 * (p5 ^ c5 * p6 ^ c6) := by
    rw [hn_eq, hM4_flat]; ring
  have hn_M5 : n = M5 * p6 ^ c6 := by
    rw [hn_eq, hM5_eq, hM4_flat]
  have hM1_pos : 0 < M1 := by rw [hM1_eq]; positivity
  have hM2_pos : 0 < M2 := by rw [hM2_eq]; positivity
  have hM3_pos : 0 < M3 := by rw [hM3_eq]; positivity
  have hM4_pos : 0 < M4 := by rw [hM4_eq]; positivity
  have hM5_pos : 0 < M5 := by rw [hM5_eq]; positivity
  have hn_pos : 0 < n := by rw [hn_M5]; positivity
  -- Non-divisibility chain
  have hnd5_27 : ¬ 5 ∣ 27 := by decide
  have hnd_p2_27 : ¬ p2 ∣ 27 := fun h =>
    not_dvd_pow hp2 h3p (by omega) ((show (27 : ℕ) = 3 ^ 3 by norm_num) ▸ h)
  have hnd_p3_27 : ¬ p3 ∣ 27 := fun h =>
    not_dvd_pow hp3 h3p (by omega) ((show (27 : ℕ) = 3 ^ 3 by norm_num) ▸ h)
  have hnd_p4_27 : ¬ p4 ∣ 27 := fun h =>
    not_dvd_pow hp4 h3p (by omega) ((show (27 : ℕ) = 3 ^ 3 by norm_num) ▸ h)
  have hnd_p5_27 : ¬ p5 ∣ 27 := fun h =>
    not_dvd_pow hp5 h3p (by omega) ((show (27 : ℕ) = 3 ^ 3 by norm_num) ▸ h)
  have hnd_p6_27 : ¬ p6 ∣ 27 := fun h =>
    not_dvd_pow hp6 h3p (by omega) ((show (27 : ℕ) = 3 ^ 3 by norm_num) ▸ h)
  have hnd_p2_M1 : ¬ p2 ∣ M1 := by
    rw [hM1_eq]; exact not_dvd_mul_pow hp2 h5p hp2_lo hnd_p2_27
  have hnd_p3_M2 : ¬ p3 ∣ M2 := by
    rw [hM2_eq, hM1_eq]; exact not_dvd_mul_pow hp3 hp2 hp23 (not_dvd_mul_pow hp3 h5p (by omega) hnd_p3_27)
  have hnd_p4_M3 : ¬ p4 ∣ M3 := by
    rw [hM3_eq, hM2_eq, hM1_eq]
    exact not_dvd_mul_pow hp4 hp3 hp34
      (not_dvd_mul_pow hp4 hp2 (by omega) (not_dvd_mul_pow hp4 h5p (by omega) hnd_p4_27))
  have hnd_p5_M4 : ¬ p5 ∣ M4 := by
    rw [hM4_eq, hM3_eq, hM2_eq, hM1_eq]
    exact not_dvd_mul_pow hp5 hp4 hp45
      (not_dvd_mul_pow hp5 hp3 (by omega) (not_dvd_mul_pow hp5 hp2 (by omega) (not_dvd_mul_pow hp5 h5p (by omega) hnd_p5_27)))
  have hnd_p6_M5 : ¬ p6 ∣ M5 := by
    rw [hM5_eq, hM4_eq, hM3_eq, hM2_eq, hM1_eq]
    exact not_dvd_mul_pow hp6 hp5 hp56
      (not_dvd_mul_pow hp6 hp4 (by omega) (not_dvd_mul_pow hp6 hp3 (by omega)
        (not_dvd_mul_pow hp6 hp2 (by omega) (not_dvd_mul_pow hp6 h5p (by omega) hnd_p6_27))))
  -- Opaque divisor sums
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = 40 * sigmaPE 5 a := ⟨_, rfl⟩
  have hs1 : ∑ d ∈ M1.divisors, d = s1 := by
    have hdiv := sig_mul_pow h5p hnd5_27 a
    rw [sum_divisors_27, ← hM1_eq] at hdiv
    exact hdiv.trans hs1_val.symm
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = s1 * sigmaPE p2 c2 := ⟨_, rfl⟩
  have hs2 : ∑ d ∈ M2.divisors, d = s2 := by
    rw [hM2_eq, sig_mul_pow hp2 hnd_p2_M1 c2, hs1, hs2_val]
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = s2 * sigmaPE p3 c3 := ⟨_, rfl⟩
  have hs3 : ∑ d ∈ M3.divisors, d = s3 := by
    rw [hM3_eq, sig_mul_pow hp3 hnd_p3_M2 c3, hs2, hs3_val]
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = s3 * sigmaPE p4 c4 := ⟨_, rfl⟩
  have hs4 : ∑ d ∈ M4.divisors, d = s4 := by
    rw [hM4_eq, sig_mul_pow hp4 hnd_p4_M3 c4, hs3, hs4_val]
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = s4 * sigmaPE p5 c5 := ⟨_, rfl⟩
  have hs5 : ∑ d ∈ M5.divisors, d = s5 := by
    rw [hM5_eq, sig_mul_pow hp5 hnd_p5_M4 c5, hs4, hs5_val]
  obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = s5 * sigmaPE p6 c6 := ⟨_, rfl⟩
  have hs6 : ∑ d ∈ n.divisors, d = s6 := by
    rw [hn_M5, sig_mul_pow hp6 hnd_p6_M5 c6, hs5, hs6_val]
  have hs1_pos : 0 < s1 := by rw [hs1_val]; exact Nat.mul_pos (by norm_num) (sigmaPE_pos _ _)
  have hs2_pos : 0 < s2 := by rw [hs2_val]; exact Nat.mul_pos hs1_pos (sigmaPE_pos _ _)
  have hs3_pos : 0 < s3 := by rw [hs3_val]; exact Nat.mul_pos hs2_pos (sigmaPE_pos _ _)
  have hs4_pos : 0 < s4 := by rw [hs4_val]; exact Nat.mul_pos hs3_pos (sigmaPE_pos _ _)
  have hs5_pos : 0 < s5 := by rw [hs5_val]; exact Nat.mul_pos hs4_pos (sigmaPE_pos _ _)
  have hs2_flat : s2 = 40 * sigmaPE 5 a * sigmaPE p2 c2 := by rw [hs2_val, hs1_val]
  have hs3_flat : s3 = 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3 := by rw [hs3_val, hs2_flat]
  have hs6_flat : s6 = 40 * sigmaPE 5 a * sigmaPE p2 c2 * sigmaPE p3 c3 *
      sigmaPE p4 c4 * sigmaPE p5 c5 * sigmaPE p6 c6 := by
    rw [hs6_val, hs5_val, hs4_val, hs3_flat]
  -- Proper-divisor deficiencies of M2, M3, M4, M5
  have htail2 : 2 ≤ p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by
    have h3ge : 2 ≤ p3 ^ c3 := le_trans hp3.two_le (Nat.le_self_pow (by omega) p3)
    have hrest : 1 ≤ p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := Nat.mul_pos (Nat.mul_pos hc4_pos hc5_pos) hc6_pos
    calc 2 ≤ p3 ^ c3 := h3ge
      _ ≤ p3 ^ c3 * (p4 ^ c4 * p5 ^ c5 * p6 ^ c6) := Nat.le_mul_of_pos_right _ hrest
      _ = p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by ring
  have hM2_lt_n : M2 < n := by
    rw [hn_M2]; exact mul_gt_left hM2_pos htail2
  have hM2_def : s2 < 2 * M2 := by
    rw [← hs2]
    exact def_sig hM2_pos (hdef M2 (Nat.mem_properDivisors.mpr
      ⟨⟨p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6, hn_M2⟩, hM2_lt_n⟩))
  have htail3 : 2 ≤ p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by
    have h4ge : 2 ≤ p4 ^ c4 := le_trans hp4.two_le (Nat.le_self_pow (by omega) p4)
    have hrest : 1 ≤ p5 ^ c5 * p6 ^ c6 := Nat.mul_pos hc5_pos hc6_pos
    calc 2 ≤ p4 ^ c4 := h4ge
      _ ≤ p4 ^ c4 * (p5 ^ c5 * p6 ^ c6) := Nat.le_mul_of_pos_right _ hrest
      _ = p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := by ring
  have hM3_def : s3 < 2 * M3 := by
    rw [← hs3]
    exact def_sig hM3_pos (hdef M3 (Nat.mem_properDivisors.mpr
      ⟨⟨p4 ^ c4 * p5 ^ c5 * p6 ^ c6, hn_M3⟩, by
        rw [hn_M3]; exact mul_gt_left hM3_pos htail3⟩))
  have htail4 : 2 ≤ p5 ^ c5 * p6 ^ c6 := by
    have h5ge : 2 ≤ p5 ^ c5 := le_trans hp5.two_le (Nat.le_self_pow (by omega) p5)
    exact le_trans h5ge (Nat.le_mul_of_pos_right _ hc6_pos)
  have hM4_def : s4 < 2 * M4 := by
    rw [← hs4]
    exact def_sig hM4_pos (hdef M4 (Nat.mem_properDivisors.mpr
      ⟨⟨p5 ^ c5 * p6 ^ c6, hn_M4⟩, by
        rw [hn_M4]; exact mul_gt_left hM4_pos htail4⟩))
  have hM5_def : s5 < 2 * M5 := by
    rw [← hs5]
    exact def_sig hM5_pos (hdef M5 (Nat.mem_properDivisors.mpr
      ⟨⟨p6 ^ c6, hn_M5⟩, by
        have ht5 : 2 ≤ p6 ^ c6 := le_trans hp6.two_le (Nat.le_self_pow (by omega) p6)
        rw [hn_M5]; exact mul_gt_left hM5_pos ht5⟩))
  -- Lower bounds on p2, p3, p4, p5
  have hp2_ne7 : p2 ≠ 7 := by
    have ht2 : 2 ≤ p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 := htail2
    exact ne_seven_of_odd_weird hdef ha hc2 ht2 (by rw [hn_eq]; ring)
  have hp2_11 : 11 ≤ p2 := by
    have h9 : p2 ≠ 9 := fun h => by subst h; exact absurd hp2 (by decide)
    have := hp2.eq_two_or_odd.resolve_left (by omega)
    omega
  have hp3_13 : 13 ≤ p3 := by
    have := hp3.eq_two_or_odd.resolve_left (by omega)
    omega
  have hp4_17 : 17 ≤ p4 := by
    have h15 : p4 ≠ 15 := fun h => by subst h; exact absurd hp4 (by decide)
    have := hp4.eq_two_or_odd.resolve_left (by omega)
    omega
  have hp5_19 : 19 ≤ p5 := by
    have := hp5.eq_two_or_odd.resolve_left (by omega)
    omega
  have hAb_sig : 2 * n < s6 := ab_sig_of_prop (by rw [← hs6]; exact propsum hn_pos) hAb
  -- Small excess < 68 case handled via 135 | n
  have h135_n : 135 ∣ n := by
    obtain ⟨j, hj⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    exact ⟨5 ^ j * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6, by rw [hn_eq, hj]; ring⟩
  have h135_lt_n : 135 < n := by
    have hle : 135 ≤ M1 := by
      have h5 : 5 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
      have := Nat.mul_le_mul_left 27 h5
      rw [hM1_eq]; linarith
    have hp2_pow : 11 ≤ p2 ^ c2 := le_trans hp2_11 (Nat.le_self_pow (by omega) p2)
    have hrest : 1 ≤ p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc3_pos hc4_pos) hc5_pos) hc6_pos
    have hm := Nat.mul_le_mul hle (Nat.mul_le_mul hp2_pow hrest)
    calc 135 < 135 * (11 * 1) := by norm_num
      _ ≤ M1 * (p2 ^ c2 * (p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6)) := hm
      _ = n := by rw [hn_M1]; ring
  have hm_n_mod := mod10_of_prefix hn_pos hodd hv3 ha
    (M := n) (m := 5 ^ a * p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6) (tail := 1)
    (by rw [hn_eq]; ring) (by ring) ⟨p2 ^ c2 * p3 ^ c3 * p4 ^ c4 * p5 ^ c5 * p6 ^ c6, by ring⟩
  rw [hs6] at hm_n_mod
  by_cases hE_sm : (∑ d ∈ n.properDivisors, d) - n < 68
  · exact pseudoperfect_of_small_excess hn_pos hAb h135_n h135_lt_n hs6 hm_n_mod.1 hm_n_mod.2.1 hE_sm
  have hE_ge : 68 ≤ (∑ d ∈ n.properDivisors, d) - n := Nat.le_of_not_lt hE_sm
  refine pseudoperfect_of_cov hn_pos h135_lt_n hAb hE_ge ?_
  have hM2_facts := build_m2_facts hdef ha hc2 hc3 hp2 hp3 hp4 hp5 hp6
    hp2_11 hp3_13 hp23 hp34 hp45 hp56 hM1_pos hM1_eq hM2_eq hn_eq hn_M2 hs2_flat hs6_flat hnd_p2_M1 hAb_sig
  rcases hM2_facts with ⟨hcovM2, hd2_30, h135_M2, h135_lt_M2, h74_M2, hp2_61_all⟩
  have hM2_1485 : 1485 ≤ M2 := by
    have h5 : 5 ≤ 5 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
    have h2 : 11 ≤ p2 ^ c2 := le_trans hp2_11 (Nat.le_self_pow (by omega) p2)
    have hm1 := Nat.mul_le_mul_left 27 (Nat.mul_le_mul h5 h2)
    rw [hM2_flat]; linarith
  rcases chain_m2_to_m4 hn hn_pos hodd hv3 ha hc2 hc3 hc4 hc5 hc6 hp2 hp3 hp4 hp5 hp6
      hp2_11 hp3_13 hp4_17 hp2_61_all hp23 hp34 hp45 hp56
      hM2_pos hM3_pos hM2_1485 hM3_eq hM4_eq hM3_flat hn_M2 hn_M3
      hs2_pos hs3_pos hs2 hs3 hs3_val hs4_val hs5_val hs6_val hs3_flat
      hM2_def hM3_def hAb_sig hnd_p3_M2 hnd_p4_M3 hcovM2 hd2_30 h135_M2 h135_lt_M2 h74_M2 with
    ⟨hcovM4, h135_M4, h135_lt_M4, h74_M4, hM4_328k⟩
  exact chain_m4_to_n hn_pos hodd hv3 ha hc5 hp5 hp6 hp5_19 hp56
    hM4_pos hM5_pos hM4_328k hM5_eq hM4_flat hn_M4 hn_M5
    hs4_pos hs5_pos hs4 hs5 hs5_val hs6_val hM4_def hM5_def hAb_sig
    hnd_p5_M4 hnd_p6_M5 hcovM4 h135_M4 h135_lt_M4 h74_M4

end Erdos470H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1.H1 := by
  intro n hn hodd hAb hdef h3 hcard h5 hv3
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    subst hz; simp at hcard
  set ps := n.primeFactors.sort (· ≤ ·)
  have hlen : ps.length = 7 := by rw [Finset.length_sort, hcard]
  rcases hps : ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩⟩
  · simp [hps] at hlen
  · simp [hps] at hlen
  · simp [hps] at hlen
  · simp [hps] at hlen
  · simp [hps] at hlen
  · simp [hps] at hlen
  · simp [hps] at hlen
  · have hnodup : ps.Nodup := Finset.sort_nodup _ _
    have hsort : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    rw [hps] at hnodup hsort
    have hlt_pw : [p0, p1, p2, p3, p4, p5, p6].Pairwise (· < ·) := by
      have aux : ∀ l : List ℕ, l.Nodup → l.Pairwise (· ≤ ·) → l.Pairwise (· < ·) := by
        intro l hl1 hl2
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hl1
          rw [List.pairwise_cons] at hl2 ⊢
          exact ⟨fun y hy => lt_of_le_of_ne (hl2.1 y hy) (fun h => hl1.1 (h ▸ hy)),
            ih hl1.2 hl2.2⟩
      exact aux _ hnodup hsort
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hlt_pw
    have hp01 : p0 < p1 := hlt_pw.1.1
    have hp12 : p1 < p2 := hlt_pw.2.1.1
    have hp23 : p2 < p3 := hlt_pw.2.2.1.1
    have hp34 : p3 < p4 := hlt_pw.2.2.2.1.1
    have hp45 : p4 < p5 := hlt_pw.2.2.2.2.1.1
    have hp56 : p5 < p6 := hlt_pw.2.2.2.2.2.1
    have hmem : ∀ p ∈ [p0, p1, p2, p3, p4, p5, p6], p ∈ n.primeFactors := by
      intro p hp
      have : p ∈ ps := hps ▸ hp
      exact (Finset.mem_sort _).mp this
    have hpr : ∀ p ∈ [p0, p1, p2, p3, p4, p5, p6], p.Prime ∧ 3 ≤ p := by
      intro p hp
      have hm := hmem p hp
      have hpp := Nat.prime_of_mem_primeFactors hm
      have hdvd := Nat.dvd_of_mem_primeFactors hm
      have hne2 : p ≠ 2 := by
        intro h2; subst h2
        exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd) hodd
      have hge2 := hpp.two_le
      exact ⟨hpp, by omega⟩
    have h3mem : 3 ∈ [p0, p1, p2, p3, p4, p5, p6] := by
      rw [← hps, Finset.mem_sort]
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hn_pos.ne'⟩
    have h5mem : 5 ∈ [p0, p1, p2, p3, p4, p5, p6] := by
      rw [← hps, Finset.mem_sort]
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn_pos.ne'⟩
    have hp0_eq : p0 = 3 := by
      have hp0_ge := (hpr p0 (by simp)).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3mem
      rcases h3mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hp0_eq
    have hp1_eq : p1 = 5 := by
      have hp1_pr := (hpr p1 (by simp)).1
      have hne4 : p1 ≠ 4 := fun h => by subst h; exact absurd hp1_pr (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h5mem
      rcases h5mem with h | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hp1_eq
    have hfac_ge : ∀ p ∈ [p2, p3, p4, p5, p6], 1 ≤ n.factorization p := by
      intro p hp
      have hm := hmem p (by simp [hp])
      have hpp := Nat.prime_of_mem_primeFactors hm
      have hdvd := Nat.dvd_of_mem_primeFactors hm
      exact (hpp.pow_dvd_iff_le_factorization hn_pos.ne').mp (by simpa using hdvd)
    have ha_ge : 1 ≤ n.factorization 5 :=
      ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hn_pos.ne').mp (by simpa using h5)
    have htofin : [3, 5, p2, p3, p4, p5, p6].toFinset = n.primeFactors := by
      rw [← hps]; exact Finset.sort_toFinset _ _
    have hn_eq : n = 27 * 5 ^ n.factorization 5 * p2 ^ n.factorization p2 *
        p3 ^ n.factorization p3 * p4 ^ n.factorization p4 *
        p5 ^ n.factorization p5 * p6 ^ n.factorization p6 := by
      have hprod := (Nat.prod_primeFactors_pow_factorization hn_pos.ne').symm
      rw [← htofin, List.prod_toFinset _ hnodup] at hprod
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hv3] at hprod
      calc n = 3 ^ 3 * (5 ^ n.factorization 5 * (p2 ^ n.factorization p2 *
            (p3 ^ n.factorization p3 * (p4 ^ n.factorization p4 *
              (p5 ^ n.factorization p5 * p6 ^ n.factorization p6))))) := hprod.symm
        _ = 27 * 5 ^ n.factorization 5 * p2 ^ n.factorization p2 *
            p3 ^ n.factorization p3 * p4 ^ n.factorization p4 *
            p5 ^ n.factorization p5 * p6 ^ n.factorization p6 := by ring
    exact Erdos470H1.h1_core n hn hodd hAb hdef hv3 (n.factorization 5)
      p2 (n.factorization p2) p3 (n.factorization p3) p4 (n.factorization p4)
      p5 (n.factorization p5) p6 (n.factorization p6)
      ha_ge (hfac_ge p2 (by simp)) (hfac_ge p3 (by simp)) (hfac_ge p4 (by simp))
      (hfac_ge p5 (by simp)) (hfac_ge p6 (by simp))
      (hpr p2 (by simp)).1 (hpr p3 (by simp)).1 (hpr p4 (by simp)).1
      (hpr p5 (by simp)).1 (hpr p6 (by simp)).1
      hp12 hp23 hp34 hp45 hp56 hn_eq
  · simp [hps] at hlen
