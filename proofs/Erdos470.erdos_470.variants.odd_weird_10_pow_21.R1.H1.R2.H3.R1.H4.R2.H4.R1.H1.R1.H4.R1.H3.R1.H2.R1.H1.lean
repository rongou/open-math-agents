import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1: odd weird numbers below 10^21 with prefix 3^2*5*7, first new prime in [107, 308) and exactly 6 new primes. Generic argument, no search over the later primes (s185). Write n = 315*m. Every subset sum t of proper divisors with 3 <= t and t + 3 + A <= sigma(A) is shown to be reachable (PP) for A = 315*p^e by a kernel check over the first prime, and PP passes from A to A*q^j for each further prime q by a step lemma (proper divisors of q*B contain the divisors of A and q times the proper divisors of B), whose size condition follows from n < 10^21. For the last prime r, 6 divides sigma(n) - 2n, so abundance of n and deficiency of n/r give sigma(A) >= 6r + 6, which feeds the last step; then n is pseudoperfect by the complement lemma, contradicting weirdness. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S185D

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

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

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

/- ### Part 3: subset sums grow along a coprime prime power (s185) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 3 ≤ t → t + 3 + A ≤ ∑ d ∈ A.divisors, d → ∃ T ⊆ A.properDivisors, ∑ d ∈ T, d = t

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
    (h1 : 2 * q + 5 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 6 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 3 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 3) q
  have hml := Nat.mod_lt (t - 3) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hb2, hbt⟩ : ∃ a b, t = a + q * b ∧ 3 ≤ a ∧ a ≤ 2 * q + 2 ∧
      b ≠ 2 ∧ q * b + 3 ≤ t := by
    by_cases h2b : (t - 3) / q = 2
    · rw [h2b] at hdm
      exact ⟨t - q, 1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨3 + (t - 3) % q, (t - 3) / q, by omega, by omega, by omega, h2b, by omega⟩
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 3 with hb | hb
    · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · refine ⟨{1}, ?_, by simp⟩
        rw [Finset.singleton_subset_iff, Nat.one_mem_properDivisors_iff_one_lt]
        omega
    · refine hPB b hb ?_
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
    (h1 : 2 * q + 5 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 6 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by positivity)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨T, hT, hTs⟩ := half_core hA hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ T, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
      omega

/- ### Part 4: the base 315 * p ^ e, checked by subset-sum intervals -/

private def baseOK (p e : ℕ) : Bool :=
  nodupBool (divsD [(3, 2), (5, 1), (7, 1), (p, e)]) &&
  (divsD [(3, 2), (5, 1), (7, 1), (p, e)]).all (fun d => decide (315 * p ^ e % d = 0)) &&
  containedB [(3, 624 * sigmaPE p e - 315 * p ^ e - 3)]
    (subsetSumIvs (divsD [(3, 2), (5, 1), (7, 1), (p, e)])) &&
  decide (624 * sigmaPE p e < 630 * p ^ e + 3)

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

private lemma pp_base {p e : ℕ} (hp : p.Prime) (h7 : 7 < p) (hok : baseOK p e = true) :
    PP (315 * p ^ e) := by
  have hσ : ∑ d ∈ (315 * p ^ e).divisors, d = 624 * sigmaPE p e := by
    rw [sum_divisors_mul_coprime (Nat.Coprime.pow_right _ (cop315 hp h7)), sig315,
      sum_divisors_prime_pow_eq_sigmaPE hp]
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hlt⟩ := hok
  have hNpos : 0 < 315 * p ^ e := by have := hp.pos; positivity
  have hv : ValidIvs (315 * p ^ e).divisors
      (subsetSumIvs (divsD [(3, 2), (5, 1), (7, 1), (p, e)])) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_nodupBool hnd))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hNpos.ne'⟩
  have hv2 := validIvs_contained hv hc
  intro t ht3 htle
  rw [hσ] at htle
  obtain ⟨T, hT, hs⟩ := hv2 _ (List.mem_singleton_self _) t ht3 (by simp only; omega)
  refine ⟨T, ?_, hs⟩
  intro d hd
  have hdd := Nat.mem_divisors.mp (hT hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hdd.1, lt_of_le_of_ne (Nat.le_of_dvd hNpos hdd.1) ?_⟩
  rintro rfl
  have := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  omega

/- ### Part 5: the base table, for every odd p in [107, 308) prime to 210 -/

private def baseRange (lo n : ℕ) : Bool :=
  (List.range' lo n).all (fun p =>
    p % 2 == 0 || p % 3 == 0 || p % 5 == 0 || p % 7 == 0 ||
    (List.range' 1 5).all (fun e => !decide (315 * p ^ (e + 4) < 10 ^ 21) || baseOK p e))

private def B1 : PLift (baseRange 107 3 = true) := ⟨by decide +kernel⟩
private def B2 : PLift (baseRange 110 3 = true) := ⟨by decide +kernel⟩
private def B3 : PLift (baseRange 113 3 = true) := ⟨by decide +kernel⟩
private def B4 : PLift (baseRange 116 3 = true) := ⟨by decide +kernel⟩
private def B5 : PLift (baseRange 119 3 = true) := ⟨by decide +kernel⟩
private def B6 : PLift (baseRange 122 3 = true) := ⟨by decide +kernel⟩
private def B7 : PLift (baseRange 125 3 = true) := ⟨by decide +kernel⟩
private def B8 : PLift (baseRange 128 3 = true) := ⟨by decide +kernel⟩
private def B9 : PLift (baseRange 131 3 = true) := ⟨by decide +kernel⟩
private def B10 : PLift (baseRange 134 3 = true) := ⟨by decide +kernel⟩
private def B11 : PLift (baseRange 137 3 = true) := ⟨by decide +kernel⟩
private def B12 : PLift (baseRange 140 3 = true) := ⟨by decide +kernel⟩
private def B13 : PLift (baseRange 143 3 = true) := ⟨by decide +kernel⟩
private def B14 : PLift (baseRange 146 3 = true) := ⟨by decide +kernel⟩
private def B15 : PLift (baseRange 149 3 = true) := ⟨by decide +kernel⟩
private def B16 : PLift (baseRange 152 3 = true) := ⟨by decide +kernel⟩
private def B17 : PLift (baseRange 155 3 = true) := ⟨by decide +kernel⟩
private def B18 : PLift (baseRange 158 3 = true) := ⟨by decide +kernel⟩
private def B19 : PLift (baseRange 161 3 = true) := ⟨by decide +kernel⟩
private def B20 : PLift (baseRange 164 3 = true) := ⟨by decide +kernel⟩
private def B21 : PLift (baseRange 167 3 = true) := ⟨by decide +kernel⟩
private def B22 : PLift (baseRange 170 3 = true) := ⟨by decide +kernel⟩
private def B23 : PLift (baseRange 173 3 = true) := ⟨by decide +kernel⟩
private def B24 : PLift (baseRange 176 3 = true) := ⟨by decide +kernel⟩
private def B25 : PLift (baseRange 179 3 = true) := ⟨by decide +kernel⟩
private def B26 : PLift (baseRange 182 3 = true) := ⟨by decide +kernel⟩
private def B27 : PLift (baseRange 185 3 = true) := ⟨by decide +kernel⟩
private def B28 : PLift (baseRange 188 3 = true) := ⟨by decide +kernel⟩
private def B29 : PLift (baseRange 191 3 = true) := ⟨by decide +kernel⟩
private def B30 : PLift (baseRange 194 3 = true) := ⟨by decide +kernel⟩
private def B31 : PLift (baseRange 197 3 = true) := ⟨by decide +kernel⟩
private def B32 : PLift (baseRange 200 3 = true) := ⟨by decide +kernel⟩
private def B33 : PLift (baseRange 203 3 = true) := ⟨by decide +kernel⟩
private def B34 : PLift (baseRange 206 3 = true) := ⟨by decide +kernel⟩
private def B35 : PLift (baseRange 209 3 = true) := ⟨by decide +kernel⟩
private def B36 : PLift (baseRange 212 3 = true) := ⟨by decide +kernel⟩
private def B37 : PLift (baseRange 215 3 = true) := ⟨by decide +kernel⟩
private def B38 : PLift (baseRange 218 3 = true) := ⟨by decide +kernel⟩
private def B39 : PLift (baseRange 221 3 = true) := ⟨by decide +kernel⟩
private def B40 : PLift (baseRange 224 3 = true) := ⟨by decide +kernel⟩
private def B41 : PLift (baseRange 227 3 = true) := ⟨by decide +kernel⟩
private def B42 : PLift (baseRange 230 3 = true) := ⟨by decide +kernel⟩
private def B43 : PLift (baseRange 233 3 = true) := ⟨by decide +kernel⟩
private def B44 : PLift (baseRange 236 3 = true) := ⟨by decide +kernel⟩
private def B45 : PLift (baseRange 239 3 = true) := ⟨by decide +kernel⟩
private def B46 : PLift (baseRange 242 3 = true) := ⟨by decide +kernel⟩
private def B47 : PLift (baseRange 245 3 = true) := ⟨by decide +kernel⟩
private def B48 : PLift (baseRange 248 3 = true) := ⟨by decide +kernel⟩
private def B49 : PLift (baseRange 251 3 = true) := ⟨by decide +kernel⟩
private def B50 : PLift (baseRange 254 3 = true) := ⟨by decide +kernel⟩
private def B51 : PLift (baseRange 257 3 = true) := ⟨by decide +kernel⟩
private def B52 : PLift (baseRange 260 3 = true) := ⟨by decide +kernel⟩
private def B53 : PLift (baseRange 263 3 = true) := ⟨by decide +kernel⟩
private def B54 : PLift (baseRange 266 3 = true) := ⟨by decide +kernel⟩
private def B55 : PLift (baseRange 269 3 = true) := ⟨by decide +kernel⟩
private def B56 : PLift (baseRange 272 3 = true) := ⟨by decide +kernel⟩
private def B57 : PLift (baseRange 275 3 = true) := ⟨by decide +kernel⟩
private def B58 : PLift (baseRange 278 3 = true) := ⟨by decide +kernel⟩
private def B59 : PLift (baseRange 281 3 = true) := ⟨by decide +kernel⟩
private def B60 : PLift (baseRange 284 3 = true) := ⟨by decide +kernel⟩
private def B61 : PLift (baseRange 287 3 = true) := ⟨by decide +kernel⟩
private def B62 : PLift (baseRange 290 3 = true) := ⟨by decide +kernel⟩
private def B63 : PLift (baseRange 293 3 = true) := ⟨by decide +kernel⟩
private def B64 : PLift (baseRange 296 3 = true) := ⟨by decide +kernel⟩
private def B65 : PLift (baseRange 299 3 = true) := ⟨by decide +kernel⟩
private def B66 : PLift (baseRange 302 3 = true) := ⟨by decide +kernel⟩
private def B67 : PLift (baseRange 305 3 = true) := ⟨by decide +kernel⟩

private lemma baseRange_ok {lo n p e : ℕ} (h : baseRange lo n = true) (hp : p.Prime) (h107 : 107 ≤ p)
    (hlo : lo ≤ p) (hhi : p < lo + n) (he : 0 < e) (hsz : 315 * p ^ (e + 4) < 10 ^ 21) :
    baseOK p e = true := by
  have he5 : e < 6 := by
    by_contra hc
    have k1 : 107 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left h107 10
    have k2 : p ^ 10 ≤ p ^ (e + 4) := Nat.pow_le_pow_right hp.pos (by omega)
    have : (10 : ℕ) ^ 21 ≤ 315 * 107 ^ 10 := by norm_num
    omega
  have hm : ∀ k, 1 < k → k < 8 → k ∣ 210 → ¬ p % k = 0 := by
    intro k hk1 hk8 _ h0
    rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h2 := hm 2 (by norm_num) (by norm_num) (by norm_num)
  have h3 := hm 3 (by norm_num) (by norm_num) (by norm_num)
  have h5 := hm 5 (by norm_num) (by norm_num) (by norm_num)
  have h7 := hm 7 (by norm_num) (by norm_num) (by norm_num)
  have hx := List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨hlo, hhi⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, h2, h3, h5, h7, false_or, List.all_eq_true,
    List.mem_range'_1, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hx
  rcases hx e ⟨by omega, by omega⟩ with hx | hx
  · omega
  · exact hx


private lemma br_app {lo n mid m k : ℕ} (h1 : baseRange lo n = true) (h2 : baseRange mid m = true)
    (hmid : lo + n = mid) (hk : n + m = k) : baseRange lo k = true := by
  subst hmid hk
  unfold baseRange at *
  rw [← List.range'_append_1, List.all_append, h1, h2]; rfl

private lemma A67 : baseRange 305 3 = true := B67.down
private lemma A66 : baseRange 302 6 = true := br_app B66.down A67 (by norm_num) (by norm_num)
private lemma A65 : baseRange 299 9 = true := br_app B65.down A66 (by norm_num) (by norm_num)
private lemma A64 : baseRange 296 12 = true := br_app B64.down A65 (by norm_num) (by norm_num)
private lemma A63 : baseRange 293 15 = true := br_app B63.down A64 (by norm_num) (by norm_num)
private lemma A62 : baseRange 290 18 = true := br_app B62.down A63 (by norm_num) (by norm_num)
private lemma A61 : baseRange 287 21 = true := br_app B61.down A62 (by norm_num) (by norm_num)
private lemma A60 : baseRange 284 24 = true := br_app B60.down A61 (by norm_num) (by norm_num)
private lemma A59 : baseRange 281 27 = true := br_app B59.down A60 (by norm_num) (by norm_num)
private lemma A58 : baseRange 278 30 = true := br_app B58.down A59 (by norm_num) (by norm_num)
private lemma A57 : baseRange 275 33 = true := br_app B57.down A58 (by norm_num) (by norm_num)
private lemma A56 : baseRange 272 36 = true := br_app B56.down A57 (by norm_num) (by norm_num)
private lemma A55 : baseRange 269 39 = true := br_app B55.down A56 (by norm_num) (by norm_num)
private lemma A54 : baseRange 266 42 = true := br_app B54.down A55 (by norm_num) (by norm_num)
private lemma A53 : baseRange 263 45 = true := br_app B53.down A54 (by norm_num) (by norm_num)
private lemma A52 : baseRange 260 48 = true := br_app B52.down A53 (by norm_num) (by norm_num)
private lemma A51 : baseRange 257 51 = true := br_app B51.down A52 (by norm_num) (by norm_num)
private lemma A50 : baseRange 254 54 = true := br_app B50.down A51 (by norm_num) (by norm_num)
private lemma A49 : baseRange 251 57 = true := br_app B49.down A50 (by norm_num) (by norm_num)
private lemma A48 : baseRange 248 60 = true := br_app B48.down A49 (by norm_num) (by norm_num)
private lemma A47 : baseRange 245 63 = true := br_app B47.down A48 (by norm_num) (by norm_num)
private lemma A46 : baseRange 242 66 = true := br_app B46.down A47 (by norm_num) (by norm_num)
private lemma A45 : baseRange 239 69 = true := br_app B45.down A46 (by norm_num) (by norm_num)
private lemma A44 : baseRange 236 72 = true := br_app B44.down A45 (by norm_num) (by norm_num)
private lemma A43 : baseRange 233 75 = true := br_app B43.down A44 (by norm_num) (by norm_num)
private lemma A42 : baseRange 230 78 = true := br_app B42.down A43 (by norm_num) (by norm_num)
private lemma A41 : baseRange 227 81 = true := br_app B41.down A42 (by norm_num) (by norm_num)
private lemma A40 : baseRange 224 84 = true := br_app B40.down A41 (by norm_num) (by norm_num)
private lemma A39 : baseRange 221 87 = true := br_app B39.down A40 (by norm_num) (by norm_num)
private lemma A38 : baseRange 218 90 = true := br_app B38.down A39 (by norm_num) (by norm_num)
private lemma A37 : baseRange 215 93 = true := br_app B37.down A38 (by norm_num) (by norm_num)
private lemma A36 : baseRange 212 96 = true := br_app B36.down A37 (by norm_num) (by norm_num)
private lemma A35 : baseRange 209 99 = true := br_app B35.down A36 (by norm_num) (by norm_num)
private lemma A34 : baseRange 206 102 = true := br_app B34.down A35 (by norm_num) (by norm_num)
private lemma A33 : baseRange 203 105 = true := br_app B33.down A34 (by norm_num) (by norm_num)
private lemma A32 : baseRange 200 108 = true := br_app B32.down A33 (by norm_num) (by norm_num)
private lemma A31 : baseRange 197 111 = true := br_app B31.down A32 (by norm_num) (by norm_num)
private lemma A30 : baseRange 194 114 = true := br_app B30.down A31 (by norm_num) (by norm_num)
private lemma A29 : baseRange 191 117 = true := br_app B29.down A30 (by norm_num) (by norm_num)
private lemma A28 : baseRange 188 120 = true := br_app B28.down A29 (by norm_num) (by norm_num)
private lemma A27 : baseRange 185 123 = true := br_app B27.down A28 (by norm_num) (by norm_num)
private lemma A26 : baseRange 182 126 = true := br_app B26.down A27 (by norm_num) (by norm_num)
private lemma A25 : baseRange 179 129 = true := br_app B25.down A26 (by norm_num) (by norm_num)
private lemma A24 : baseRange 176 132 = true := br_app B24.down A25 (by norm_num) (by norm_num)
private lemma A23 : baseRange 173 135 = true := br_app B23.down A24 (by norm_num) (by norm_num)
private lemma A22 : baseRange 170 138 = true := br_app B22.down A23 (by norm_num) (by norm_num)
private lemma A21 : baseRange 167 141 = true := br_app B21.down A22 (by norm_num) (by norm_num)
private lemma A20 : baseRange 164 144 = true := br_app B20.down A21 (by norm_num) (by norm_num)
private lemma A19 : baseRange 161 147 = true := br_app B19.down A20 (by norm_num) (by norm_num)
private lemma A18 : baseRange 158 150 = true := br_app B18.down A19 (by norm_num) (by norm_num)
private lemma A17 : baseRange 155 153 = true := br_app B17.down A18 (by norm_num) (by norm_num)
private lemma A16 : baseRange 152 156 = true := br_app B16.down A17 (by norm_num) (by norm_num)
private lemma A15 : baseRange 149 159 = true := br_app B15.down A16 (by norm_num) (by norm_num)
private lemma A14 : baseRange 146 162 = true := br_app B14.down A15 (by norm_num) (by norm_num)
private lemma A13 : baseRange 143 165 = true := br_app B13.down A14 (by norm_num) (by norm_num)
private lemma A12 : baseRange 140 168 = true := br_app B12.down A13 (by norm_num) (by norm_num)
private lemma A11 : baseRange 137 171 = true := br_app B11.down A12 (by norm_num) (by norm_num)
private lemma A10 : baseRange 134 174 = true := br_app B10.down A11 (by norm_num) (by norm_num)
private lemma A9 : baseRange 131 177 = true := br_app B9.down A10 (by norm_num) (by norm_num)
private lemma A8 : baseRange 128 180 = true := br_app B8.down A9 (by norm_num) (by norm_num)
private lemma A7 : baseRange 125 183 = true := br_app B7.down A8 (by norm_num) (by norm_num)
private lemma A6 : baseRange 122 186 = true := br_app B6.down A7 (by norm_num) (by norm_num)
private lemma A5 : baseRange 119 189 = true := br_app B5.down A6 (by norm_num) (by norm_num)
private lemma A4 : baseRange 116 192 = true := br_app B4.down A5 (by norm_num) (by norm_num)
private lemma A3 : baseRange 113 195 = true := br_app B3.down A4 (by norm_num) (by norm_num)
private lemma A2 : baseRange 110 198 = true := br_app B2.down A3 (by norm_num) (by norm_num)
private lemma A1 : baseRange 107 201 = true := br_app B1.down A2 (by norm_num) (by norm_num)

private lemma base_all {p e : ℕ} (hp : p.Prime) (h107 : 107 ≤ p) (h308 : p < 308) (he : 0 < e)
    (hsz : 315 * p ^ (e + 4) < 10 ^ 21) : PP (315 * p ^ e) := by
  refine pp_base hp (by omega) ?_
  exact baseRange_ok A1 hp h107 h107 (by omega) he hsz

/- ### Part 6: the chain 315 * m, the size caps and the last prime -/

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
    (hq : q.Prime) (h11 : 11 ≤ q) (hqm : ¬ q ∣ m) (hsz : 2 * q + 5 ≤ 309 * m) (e : ℕ) :
    PP (315 * (m * q ^ e)) := by
  obtain ⟨h1, h2⟩ := inv315 hm hc
  have := step (A := 315 * m) (q := q) (by omega) hq (ndvd_A hq h11 hqm) hP (by rw [h1]; omega)
    (cond2 hm hc h11) e
  rwa [mul_assoc] at this

private lemma cop_grow {m q e : ℕ} (hc : Nat.Coprime 315 m) (hq : q.Prime) (h11 : 11 ≤ q) :
    Nat.Coprime 315 (m * q ^ e) :=
  Nat.Coprime.mul_right hc (Nat.Coprime.pow_right _ (cop315 hq (by omega)))

private lemma finish {m r e : ℕ} (hm : 0 < m) (hc : Nat.Coprime 315 m) (hP : PP (315 * m))
    (hr : r.Prime) (h11 : 11 ≤ r) (hrm : ¬ r ∣ m) (he : 0 < e)
    (hab : (315 * (m * r ^ e)).Abundant)
    (hdef : ∀ d ∈ (315 * (m * r ^ e)).properDivisors, d.Deficient) :
    (315 * (m * r ^ e)).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hrA := ndvd_A hr h11 hrm
  obtain ⟨hσA, hmσ⟩ := inv315 hm hc
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hNeq : 315 * (m * r ^ (k + 1)) = 315 * m * r ^ (k + 1) := by ring
  rw [hNeq] at hab hdef ⊢
  have hBpos : 0 < 315 * m * r ^ k := by positivity
  have hNpos : 0 < 315 * m * r ^ (k + 1) := by positivity
  have hBmem : 315 * m * r ^ k ∈ (315 * m * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨r, by rw [pow_succ]; ring⟩, ?_⟩
    have : 315 * m * r ^ (k + 1) = r * (315 * m * r ^ k) := by rw [pow_succ]; ring
    rw [this]; nlinarith
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have F1 : ∑ d ∈ (315 * m * r ^ (k + 1)).divisors, d =
      624 * (∑ d ∈ m.divisors, d) + 624 * (r * ((∑ d ∈ m.divisors, d) * sigmaPE r k)) := by
    rw [sig_mul_pow hr hrA (k + 1), hσA, sigmaPE_succ_eq]; ring
  have F2 : 315 * m * r ^ (k + 1) = 315 * (r * (m * r ^ k)) := by rw [pow_succ]; ring
  have F3 : ∑ d ∈ (315 * m * r ^ k).divisors, d = 624 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) := by
    rw [sig_mul_pow hr hrA k, hσA]; ring
  have F4 : 315 * m * r ^ k = 315 * (m * r ^ k) := by ring
  have G1 : 624 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) + 6 ≤ 630 * (m * r ^ k) := by
    rw [F3, F4] at hsB; rw [F4] at hBdef; omega
  have G2 : r * (624 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) + 6) ≤ r * (630 * (m * r ^ k)) :=
    Nat.mul_le_mul_left r G1
  have G3 : r * (624 * ((∑ d ∈ m.divisors, d) * sigmaPE r k) + 6) =
      624 * (r * ((∑ d ∈ m.divisors, d) * sigmaPE r k)) + 6 * r := by ring
  have G4 : r * (630 * (m * r ^ k)) = 630 * (r * (m * r ^ k)) := by ring
  rw [G3, G4] at G2
  rw [F1, F2] at hsN
  rw [F2] at hab
  have G5 : 6 * r + 6 ≤ 624 * ∑ d ∈ m.divisors, d := by omega
  have hPN := step (A := 315 * m) (q := r) (by omega) hr hrA hP (by rw [hσA]; omega)
    (cond2 hm hc h11) (k + 1)
  have hsN2 := sum_div_split hNpos
  obtain ⟨T, hT, hTs⟩ := hPN (∑ d ∈ (315 * m * r ^ (k + 1)).divisors, d - 2 * (315 * m * r ^ (k + 1)))
    (by rw [F1, F2]; omega) (by rw [F1, F2]; omega)
  exact pseudoperfect_of_complement hNpos (by rw [F1, F2]; omega) hT hTs

private lemma size_ok {m q k M : ℕ} (h : 315 * m * q ^ k < 10 ^ 21) (hM : M ≤ m) (h4 : 4 ≤ M)
    (hbig : 10 ^ 21 ≤ 315 * M * (154 * M) ^ k) : 2 * q + 5 ≤ 309 * m := by
  by_contra hc
  have hq : 154 * M ≤ q := by omega
  have : 315 * M * (154 * M) ^ k ≤ 315 * m * q ^ k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 315 hM) (Nat.pow_le_pow_left hq k)
  omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma mainD {p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h107 : 107 ≤ p1) (h308 : p1 < 308) (h2 : p1 + 2 ≤ p2) (h3 : p2 + 2 ≤ p3) (h4 : p3 + 2 ≤ p4) (h5 : p4 + 2 ≤ p5) (h6 : p5 + 2 ≤ p6)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6)
    (hlt : 315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < 10 ^ 21)
    (hab : (315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)).Abundant)
    (hdef : ∀ d ∈ (315 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)).properDivisors, d.Deficient) :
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
  have M1 : 107 ≤ p1 ^ e1 := (show 107 ≤ p1 ^ e1 by omega)
  have M2 : 107 * 109 ≤ p1 ^ e1 * p2 ^ e2 := (Nat.mul_le_mul (show 107 ≤ p1 ^ e1 by omega) (show 109 ≤ p2 ^ e2 by omega))
  have M3 : 107 * 109 * 111 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := (Nat.mul_le_mul (Nat.mul_le_mul (show 107 ≤ p1 ^ e1 by omega) (show 109 ≤ p2 ^ e2 by omega)) (show 111 ≤ p3 ^ e3 by omega))
  have M4 : 107 * 109 * 111 * 113 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 107 ≤ p1 ^ e1 by omega) (show 109 ≤ p2 ^ e2 by omega)) (show 111 ≤ p3 ^ e3 by omega)) (show 113 ≤ p4 ^ e4 by omega))
  have P1 : PP (315 * (p1 ^ e1)) := base_all hp1 h107 h308 he1 (lt_of_le_of_lt (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right hq1 (by omega))) s1)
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
  exact finish m5pos c5 P5 hp6 (by omega) (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_pow hp6 hp1 (by omega)) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))) he6 hab hdef

end Erdos470S185D

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1]
  intro xs ys hup hm _hpw
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb1⟩, ⟨-, rfl, -, hb2⟩, ⟨-, rfl, -, hb3⟩⟩ := hs
  subst hb1 hb2 hb3
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hc1, -, hp1, -, hf1, ⟨hc2, -, hp2, -, hf2, ⟨hc3, -, hp3, -, hf3, ⟨hc4, -, hp4, -, hf4, ⟨hc5, -, hp5, -, hf5, ⟨hc6, -, hp6, -, hf6, -⟩⟩⟩⟩⟩⟩ := ht
  have h308 : q1 < 308 := by simpa using hup
  suffices H : ∀ N : ℕ, N = 315 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) → N < 10 ^ 21 → N.Weird →
      (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact H _ (by simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hlt hw hdef
  exact hw.2 (Erdos470S185D.mainD hp1 hp2 hp3 hp4 hp5 hp6 hc1 h308 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 hlt hw.1 hdef)
