import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1
-- Credit: @tic-top
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (5, 1, true), (7, 1, true), (311, 1, false)] 313 5 (10 ^ 21)

/-! n = 315 * 311^e * (5 more primes). Same generic chain as the merged sibling band step
(first prime in [107, 308)), restricted to targets divisible by 3: for A = 315 * 311^e the subset
sums of divisors miss 307 and 310 (never reachable), but every multiple of 3 in
[3, sigma(A) - A - 3] is reachable (kernel check, e = 1, 2). The property "every multiple of 3 in
range is a subset sum of proper divisors" passes from A to A * q^j (write t = a + q*b with
3 | b, a in [3, 3q + 2]); 3 divides sigma(n) - 2n, so n is pseudoperfect. -/

-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.lean
namespace Erdos470S311

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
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

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

/-- Every multiple of 3 in `[c, hi]` lies in one of the (sorted) intervals. -/
private def cov3 : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], c, hi => decide (hi < c)
  | (a, b) :: rest, c, hi =>
    decide (hi < c) || (decide (a ≤ c) && cov3 rest (max c (3 * (b / 3 + 1))) hi)

private lemma cov3_sound : ∀ (ivs : List (ℕ × ℕ)) (c hi : ℕ), cov3 ivs c hi = true →
    ∀ t, 3 ∣ t → c ≤ t → t ≤ hi → ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2
  | [], c, hi, h, t, _, h1, h2 => by
    simp only [cov3, decide_eq_true_eq] at h; omega
  | (a, b) :: rest, c, hi, h, t, h3, h1, h2 => by
    simp only [cov3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨ha, hr⟩
    · omega
    · by_cases htb : t ≤ b
      · exact ⟨(a, b), List.mem_cons_self .., by simp only; omega, htb⟩
      · obtain ⟨iv, hiv, hh⟩ := cov3_sound rest _ hi hr t h3
          (Nat.max_le.mpr ⟨h1, by omega⟩) h2
        exact ⟨iv, List.mem_cons_of_mem _ hiv, hh⟩

/- ### Subset sums divisible by 3 grow along a coprime prime power -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 3 ∣ t → 3 ≤ t → t + 3 + A ≤ ∑ d ∈ A.divisors, d →
    ∃ T ⊆ A.properDivisors, ∑ d ∈ T, d = t

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma half_core {A q B : ℕ} (hA : 1 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 5 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 6 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 3 ≤ t) (htd : 3 ∣ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = t := by
  have hq2 := hq.two_le
  obtain ⟨a, b, hab, ha3, haq, hb3, hbt⟩ : ∃ a b, t = a + q * b ∧ 3 ≤ a ∧ a ≤ 3 * q + 2 ∧
      3 ∣ b ∧ q * b + 3 ≤ t := by
    have hdm := Nat.div_add_mod (t - 3) (3 * q)
    have hml := Nat.mod_lt (t - 3) (show 0 < 3 * q by omega)
    have hre : q * (3 * ((t - 3) / (3 * q))) = 3 * q * ((t - 3) / (3 * q)) := by ring
    exact ⟨3 + (t - 3) % (3 * q), 3 * ((t - 3) / (3 * q)), by omega, by omega, by omega,
      dvd_mul_right 3 _, by omega⟩
  have hqb : 3 ∣ q * b := Dvd.dvd.mul_left hb3 q
  obtain ⟨U, hU, hUs⟩ := hPA a (by omega) ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact ⟨∅, Finset.empty_subset _, by simp [hb]⟩
    · refine hPB b hb3 (by omega) ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 3 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨T, hT, hTs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨T, hT, by rw [hTs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 1 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 5 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 6 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (h3A : 3 ∣ A) (h3σ : 3 ∣ ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := by positivity
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have k1 : 3 ∣ q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [hσB]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right h3σ _) _
    have k2 : 3 ∣ q * (A * q ^ j) := Dvd.dvd.mul_left (Dvd.dvd.mul_right h3A _) _
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by positivity)
    intro t ht3d ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 ht3d hh
    · obtain ⟨T, hT, hTs⟩ := half_core hA hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ T, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
      omega

/- ### The base 315 * 311 ^ e, checked by subset-sum intervals -/

private def baseOK (e : ℕ) : Bool :=
  nodupBool (divsD [(3, 2), (5, 1), (7, 1), (311, e)]) &&
  (divsD [(3, 2), (5, 1), (7, 1), (311, e)]).all (fun d => decide (315 * 311 ^ e % d = 0)) &&
  cov3 (subsetSumIvs (divsD [(3, 2), (5, 1), (7, 1), (311, e)])) 3
    (624 * sigmaPE 311 e - 315 * 311 ^ e - 3) &&
  decide (624 * sigmaPE 311 e < 630 * 311 ^ e + 3)

private lemma sig315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide

private lemma ndvd315 {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : ¬ p ∣ 315 := by
  intro hd
  have h' : p ∣ 3 ^ 2 * 5 * 7 := by norm_num; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp h' with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

private lemma cop315 {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : Nat.Coprime 315 p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr (ndvd315 hp h7)).symm

private lemma pp_base {e : ℕ} (hok : baseOK e = true) : PP (315 * 311 ^ e) := by
  have hp : (311 : ℕ).Prime := by norm_num
  have hσ : ∑ d ∈ (315 * 311 ^ e).divisors, d = 624 * sigmaPE 311 e := by
    rw [sum_divisors_mul_coprime (Nat.Coprime.pow_right _ (cop315 hp (by norm_num))), sig315,
      sum_divisors_prime_pow_eq_sigmaPE hp]
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hlt⟩ := hok
  have hNpos : 0 < 315 * 311 ^ e := by positivity
  have hv : ValidIvs (315 * 311 ^ e).divisors
      (subsetSumIvs (divsD [(3, 2), (5, 1), (7, 1), (311, e)])) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_nodupBool hnd))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hNpos.ne'⟩
  intro t ht3d ht3 htle
  rw [hσ] at htle
  obtain ⟨iv, hiv, hiv1, hiv2⟩ := cov3_sound _ 3 _ hc t ht3d ht3 (by omega)
  obtain ⟨T, hT, hs⟩ := hv iv hiv t hiv1 hiv2
  refine ⟨T, ?_, hs⟩
  intro d hd
  have hdd := Nat.mem_divisors.mp (hT hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hdd.1, lt_of_le_of_ne (Nat.le_of_dvd hNpos hdd.1) ?_⟩
  rintro rfl
  have := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  omega

private def B1 : PLift (baseOK 1 = true) := ⟨by decide +kernel⟩
private def B2 : PLift (baseOK 2 = true) := ⟨by decide +kernel⟩

private lemma base_311 {e : ℕ} (he : 0 < e) (hsz : 315 * 311 ^ (e + 5) < 10 ^ 21) :
    PP (315 * 311 ^ e) := by
  have he3 : e < 3 := by
    by_contra hc
    have k2 : 311 ^ 8 ≤ 311 ^ (e + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (10 : ℕ) ^ 21 ≤ 315 * 311 ^ 8 := by norm_num
    omega
  interval_cases e
  · exact pp_base B1.down
  · exact pp_base B2.down

/- ### The chain 315 * m, the size caps and the last prime -/

private lemma inv315 {m : ℕ} (hm : 0 < m) (hc : Nat.Coprime 315 m) :
    ∑ d ∈ (315 * m).divisors, d = 624 * ∑ d ∈ m.divisors, d ∧ m ≤ ∑ d ∈ m.divisors, d :=
  ⟨by rw [sum_divisors_mul_coprime hc, sig315],
   Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
     (Nat.mem_divisors_self m hm.ne')⟩

private lemma cond2 {m q : ℕ} (hm : 0 < m) (hc : Nat.Coprime 315 m) (hq : 11 ≤ q) :
    (∑ d ∈ (315 * m).divisors, d) + 6 * q + q * (315 * m) ≤ q * ∑ d ∈ (315 * m).divisors, d := by
  obtain ⟨h1, h2⟩ := inv315 hm hc
  rw [h1]
  have h3 : q * m ≤ q * ∑ d ∈ m.divisors, d := Nat.mul_le_mul_left q h2
  have h4 : 1 ≤ ∑ d ∈ m.divisors, d := by omega
  have h5 : 11 * (∑ d ∈ m.divisors, d) ≤ q * ∑ d ∈ m.divisors, d := Nat.mul_le_mul_right _ hq
  have h6 : q * 1 ≤ q * ∑ d ∈ m.divisors, d := Nat.mul_le_mul_left q h4
  have e1 : q * (315 * m) = 315 * (q * m) := by ring
  have e2 : q * (624 * ∑ d ∈ m.divisors, d) = 624 * (q * ∑ d ∈ m.divisors, d) := by ring
  rw [e1, e2]
  omega

private lemma ndvd_A {m q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) (hqm : ¬ q ∣ m) : ¬ q ∣ 315 * m := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact ndvd315 hq (by omega) h
  · exact hqm h

private lemma grow {m q : ℕ} (hm : 0 < m) (hc : Nat.Coprime 315 m) (hP : PP (315 * m))
    (hq : q.Prime) (h11 : 11 ≤ q) (hqm : ¬ q ∣ m) (hsz : 3 * q + 5 ≤ 309 * m) (e : ℕ) :
    PP (315 * (m * q ^ e)) := by
  obtain ⟨h1, h2⟩ := inv315 hm hc
  have := step (A := 315 * m) (q := q) (by omega) hq (ndvd_A hq h11 hqm) hP (by rw [h1]; omega)
    (cond2 hm hc h11) (Dvd.dvd.mul_right (by norm_num) _)
    (by rw [h1]; exact Dvd.dvd.mul_right (by norm_num) _) e
  rwa [mul_assoc] at this

private lemma cop_grow {m q e : ℕ} (hc : Nat.Coprime 315 m) (hq : q.Prime) (h11 : 11 ≤ q) :
    Nat.Coprime 315 (m * q ^ e) :=
  Nat.Coprime.mul_right hc (Nat.Coprime.pow_right _ (cop315 hq (by omega)))

private lemma finish {m r e : ℕ} (hm : 0 < m) (hc : Nat.Coprime 315 m) (hP : PP (315 * m))
    (hr : r.Prime) (h11 : 11 ≤ r) (hrm : ¬ r ∣ m) (hsz : 3 * r + 5 ≤ 309 * m)
    (hab : (315 * (m * r ^ e)).Abundant) :
    (315 * (m * r ^ e)).Pseudoperfect := by
  have hPN := grow hm hc hP hr h11 hrm hsz e
  have hmpos : 0 < m * r ^ e := Nat.mul_pos hm (Nat.pow_pos hr.pos)
  obtain ⟨hσN, _⟩ := inv315 hmpos (cop_grow hc hr h11)
  have hNpos : 0 < 315 * (m * r ^ e) := by positivity
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  rw [hσN] at hsN
  obtain ⟨T, hT, hTs⟩ := hPN (∑ d ∈ (315 * (m * r ^ e)).divisors, d - 2 * (315 * (m * r ^ e)))
    (by rw [hσN]; omega) (by rw [hσN]; omega) (by rw [hσN]; omega)
  exact pseudoperfect_of_complement hNpos (by rw [hσN]; omega) hT hTs

private lemma size_ok {m q k M : ℕ} (h : 315 * m * q ^ k < 10 ^ 21) (hM : M ≤ m) (h4 : 4 ≤ M)
    (hbig : 10 ^ 21 ≤ 315 * M * (102 * M) ^ k) : 3 * q + 5 ≤ 309 * m := by
  by_contra hc
  have hq : 102 * M ≤ q := by omega
  have : 315 * M * (102 * M) ^ k ≤ 315 * m * q ^ k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 315 hM) (Nat.pow_le_pow_left hq k)
  omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

lemma mainD {p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h311 : p1 = 311) (h2 : p1 + 2 ≤ p2) (h3 : p2 + 2 ≤ p3) (h4 : p3 + 2 ≤ p4) (h5 : p4 + 2 ≤ p5) (h6 : p5 + 2 ≤ p6)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6)
    (hlt : 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < 10 ^ 21)
    (hab : (315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)).Abundant) :
    (315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)).Pseudoperfect := by
  have q1 := Nat.le_self_pow he1.ne' p1
  have hq1 := hp1.pos
  have q2 := Nat.le_self_pow he2.ne' p2
  have hq2 := hp2.pos
  have q3 := Nat.le_self_pow he3.ne' p3
  have hq3 := hp3.pos
  have q4 := Nat.le_self_pow he4.ne' p4
  have hq4 := hp4.pos
  have q5 := Nat.le_self_pow he5.ne' p5
  have hq5 := hp5.pos
  have q6 := Nat.le_self_pow he6.ne' p6
  have hq6 := hp6.pos
  have m1pos : 0 < p1 ^ e1 := by positivity
  have m2pos : 0 < p1 ^ e1 * p2 ^ e2 := by positivity
  have m3pos : 0 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by positivity
  have m4pos : 0 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by positivity
  have m5pos : 0 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by positivity
  have s1 : 315 * p1 ^ (e1 + 5) < 10 ^ 21 := by
    have hh : p1 * p1 * p1 * p1 * p1 ≤ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show p1 ≤ p2 ^ e2 by omega) (show p1 ≤ p3 ^ e3 by omega)) (show p1 ≤ p4 ^ e4 by omega)) (show p1 ≤ p5 ^ e5 by omega)) (show p1 ≤ p6 ^ e6 by omega))
    calc 315 * p1 ^ (e1 + 5) = 315 * p1 ^ e1 * (p1 * p1 * p1 * p1 * p1) := by ring
      _ ≤ 315 * p1 ^ e1 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := Nat.mul_le_mul_left _ hh
      _ = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
      _ < 10 ^ 21 := hlt
  have s2 : 315 * (p1 ^ e1) * p2 ^ 5 < 10 ^ 21 := by
    have hh : p2 * p2 * p2 * p2 * p2 ≤ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (q2) (by omega)) (by omega)) (by omega)) (by omega)
    calc 315 * (p1 ^ e1) * p2 ^ 5 = 315 * (p1 ^ e1) * (p2 * p2 * p2 * p2 * p2) := by ring
      _ ≤ 315 * (p1 ^ e1) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := Nat.mul_le_mul_left _ hh
      _ = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
      _ < 10 ^ 21 := hlt
  have s3 : 315 * (p1 ^ e1 * p2 ^ e2) * p3 ^ 4 < 10 ^ 21 := by
    have hh : p3 * p3 * p3 * p3 ≤ p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (q3) (by omega)) (by omega)) (by omega)
    calc 315 * (p1 ^ e1 * p2 ^ e2) * p3 ^ 4 = 315 * (p1 ^ e1 * p2 ^ e2) * (p3 * p3 * p3 * p3) := by ring
      _ ≤ 315 * (p1 ^ e1 * p2 ^ e2) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := Nat.mul_le_mul_left _ hh
      _ = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
      _ < 10 ^ 21 := hlt
  have s4 : 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * p4 ^ 3 < 10 ^ 21 := by
    have hh : p4 * p4 * p4 ≤ p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := Nat.mul_le_mul (Nat.mul_le_mul (q4) (by omega)) (by omega)
    calc 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * p4 ^ 3 = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * (p4 * p4 * p4) := by ring
      _ ≤ 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := Nat.mul_le_mul_left _ hh
      _ = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
      _ < 10 ^ 21 := hlt
  have s5 : 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * p5 ^ 2 < 10 ^ 21 := by
    have hh : p5 * p5 ≤ p5 ^ e5 * p6 ^ e6 := Nat.mul_le_mul (q5) (by omega)
    calc 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * p5 ^ 2 = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p5 * p5) := by ring
      _ ≤ 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p5 ^ e5 * p6 ^ e6) := Nat.mul_le_mul_left _ hh
      _ = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
      _ < 10 ^ 21 := hlt
  have s6 : 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ 1 < 10 ^ 21 := by
    calc 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ 1 ≤ 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 := Nat.mul_le_mul_left _ (by rw [pow_one]; exact q6)
      _ = 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 311 ≤ p1 ^ e1 := (show 311 ≤ p1 ^ e1 by omega)
  have M2 : 311 * 313 ≤ p1 ^ e1 * p2 ^ e2 := (Nat.mul_le_mul (show 311 ≤ p1 ^ e1 by omega) (show 313 ≤ p2 ^ e2 by omega))
  have M3 : 311 * 313 * 315 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := (Nat.mul_le_mul (Nat.mul_le_mul (show 311 ≤ p1 ^ e1 by omega) (show 313 ≤ p2 ^ e2 by omega)) (show 315 ≤ p3 ^ e3 by omega))
  have M4 : 311 * 313 * 315 * 317 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 311 ≤ p1 ^ e1 by omega) (show 313 ≤ p2 ^ e2 by omega)) (show 315 ≤ p3 ^ e3 by omega)) (show 317 ≤ p4 ^ e4 by omega))
  have M5 : 311 * 313 * 315 * 317 * 319 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 311 ≤ p1 ^ e1 by omega) (show 313 ≤ p2 ^ e2 by omega)) (show 315 ≤ p3 ^ e3 by omega)) (show 317 ≤ p4 ^ e4 by omega)) (show 319 ≤ p5 ^ e5 by omega))
  have P1 : PP (315 * (p1 ^ e1)) := by subst h311; exact base_311 he1 s1
  have c1 : Nat.Coprime 315 (p1 ^ e1) := Nat.Coprime.pow_right _ (cop315 hp1 (by omega))
  have P2 : PP (315 * (p1 ^ e1 * p2 ^ e2)) := grow m1pos c1 P1 hp2 (by omega) (ndvd_pow hp2 hp1 (by omega))
      (size_ok s2 M1 (by norm_num) (by norm_num)) e2
  have c2 : Nat.Coprime 315 (p1 ^ e1 * p2 ^ e2) := cop_grow c1 hp2 (by omega)
  have P3 : PP (315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3)) := grow m2pos c2 P2 hp3 (by omega) (ndvd_mul2 hp3 (ndvd_pow hp3 hp1 (by omega)) (ndvd_pow hp3 hp2 (by omega)))
      (size_ok s3 M2 (by norm_num) (by norm_num)) e3
  have c3 : Nat.Coprime 315 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) := cop_grow c2 hp3 (by omega)
  have P4 : PP (315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) := grow m3pos c3 P3 hp4 (by omega) (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_pow hp4 hp1 (by omega)) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
      (size_ok s4 M3 (by norm_num) (by norm_num)) e4
  have c4 : Nat.Coprime 315 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := cop_grow c3 hp4 (by omega)
  have P5 : PP (315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)) := grow m4pos c4 P4 hp5 (by omega) (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_pow hp5 hp1 (by omega)) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
      (size_ok s5 M4 (by norm_num) (by norm_num)) e5
  have c5 : Nat.Coprime 315 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := cop_grow c4 hp5 (by omega)
  exact finish m5pos c5 P5 hp6 (by omega) (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_pow hp6 hp1 (by omega)) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega)))
    (size_ok s6 M5 (by norm_num) (by norm_num)) hab

end Erdos470S311

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1]
  intro xs ys hm _hpw
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb1⟩, ⟨-, rfl, -, hb2⟩, ⟨-, rfl, -, hb3⟩, ⟨-, rfl, hb4⟩⟩ := hs
  subst hb1 hb2 hb3
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hc1, -, hp1, -, hf1, ⟨hc2, -, hp2, -, hf2, ⟨hc3, -, hp3, -, hf3, ⟨hc4, -, hp4, -, hf4, ⟨hc5, -, hp5, -, hf5, -⟩⟩⟩⟩⟩ := ht
  suffices H : ∀ N : ℕ, N = 315 * (311 ^ b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) →
      N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact H _ (by simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hlt hw _
  exact hw.2 (Erdos470S311.mainD (by norm_num) hp1 hp2 hp3 hp4 hp5 rfl (by omega) hc2 hc3 hc4 hc5
    (by omega) hf1 hf2 hf3 hf4 hf5 hlt hw.1)
