import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 33. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 27, small sums other than 2, 5, 6, 26 come from divisors of 2079) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A38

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


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 27) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 26]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [9, 11]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 9, 11]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2079 % x = 0 ∧ x < 2079 := by decide

private lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 2079 ∣ B) (hB : 2079 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 27 ≤ a ∧ a ≤ 3 * q + 26 ∧
      (b < 27 → bad b = false) ∧ q * b + 27 ≤ t := by
    by_cases hbad : (t - 27) / q < 27 ∧ bad ((t - 27) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 27) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 27) / q) ≤ q * ((t - 27) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 27) / q - shf ((t - 27) / q)) =
          q * ((t - 27) / q) - q * shf ((t - 27) / q) := Nat.mul_sub _ _ _
      exact ⟨27 + (t - 27) % q + q * shf ((t - 27) / q), (t - 27) / q - shf ((t - 27) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨27 + (t - 27) % q, (t - 27) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 27) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 27 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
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
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1847/1000 -/

private lemma grow' {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1847 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1847 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1847 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 33 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 2079 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1847 * A) = 1847 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1847 * (A * q ^ e) = (1847 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1847 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q) (hs : 4 * q + 63 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1847 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 63 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 63 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr0 : 1847 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 41 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 14 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 53 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 2079 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 2079 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 27 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1847 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1847 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [List.any_eq_false]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (14 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 53 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) || decide (num * tN q j ≤ 2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, Bool.and_eq_true] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1847 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := Nat.le_self_pow hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (Nat.le_self_pow he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := Nat.mul_le_mul k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 2079 ≤ A → 2079 ∣ A → 41 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 14 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (Nat.le_mul_of_pos_right A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := Nat.mul_lt_mul_of_pos_left K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact Nat.mul_le_mul_left S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := Nat.pow_le_pow_right hr hfF
      omega
    · rcases Nat.eq_or_lt_of_le hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 53 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 3 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← Nat.mul_add, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := Nat.mul_pos (by omega) hd0
  rcases Nat.lt_or_ge f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := List.contains_iff_mem.mp hb
      have h2 := List.all_eq_true.mp hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := Nat.mod_lt S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := Nat.mul_le_mul_right d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [Nat.mul_comm d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [Nat.mul_comm d r, Nat.mul_add, Nat.mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left c1
      have := Nat.lt_of_mul_lt_mul_left c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr0 : 1847 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 33 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hNpos : 0 < A * r ^ f := Nat.mul_pos hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := Nat.mul_le_mul_left A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold Nat.Deficient at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := Nat.mul_pos hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [Nat.mem_properDivisors]
      have k1 : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hr2
      refine ⟨Nat.mul_dvd_mul_left A (dvd_pow_self r (by omega)), ?_⟩
      have := Nat.mul_le_mul_left A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold Nat.Deficient at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 2079 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 2079 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 27 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact Nat.mul_pos (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := Nat.mul_le_mul_left _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (Nat.lt_of_mul_lt_mul_right k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private def tailA : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailA k (q + 2) (A * q ^ e) N

private lemma tail_sigA : ∀ (k lo A N : ℕ), tailA k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 2079 ≤ A → 2079 ∣ A → 33 ≤ lo → 41 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, Nat.mul_div_cancel_left _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (Nat.le_self_pow (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 2079 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^e * 7^e * 11^e times 5 further primes, the first at least 33. -/

private def PF (b0 b1 b2 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 11 ^ b2

private def SF (b0 b1 b2 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 11 b2

private lemma sigPF (b0 b1 b2 : ℕ) : ∑ d ∈ (PF b0 b1 b2).divisors, d = SF b0 b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 q : ℕ} (hq : q.Prime) (h : 11 < q) : ¬ q ∣ PF b0 b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 2079 ≤ PF b0 b1 b2 := by
  unfold PF
  calc (2079 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 11 ^ b2 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 2079 ∣ PF b0 b1 b2 := by
  unfold PF
  rw [show (2079 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 b1 _b2 q : ℕ) : Bool :=
  (q == 37) ||
  ((q == 41) ||
  ((q == 47) ||
  ((b1 == 1 && decide (53 ≤ q)) ||
  ((decide (2 ≤ b1) && q == 59) ||
  ((decide (2 ≤ b1) && q == 61) ||
  ((decide (2 ≤ b1) && decide (69 ≤ q))))))))

private def caseOK (b0 b1 b2 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 q ||
  decide (SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 3) ||
  (decide (4 * q + 63 ≤ PF b0 b1 b2) && (
  (decide (14 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e)))

private def qsR (b0 b1 b2 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 7).all (fun e => caseOK b0 b1 b2 q e))

private def qsOK (b0 b1 b2 : ℕ) : Bool := qsR b0 b1 b2 33 1701

private def boxOK (b0 b1 b2 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * 68333265 < 10 ^ 21) || decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2) ||
    (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (11, b2)] && qsOK b0 b1 b2)

private lemma qs_cut {b0 b1 b2 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 33 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b1 b2 * (33 + 2 * c) * RQ (33 + 2 * c)) : qsOK b0 b1 b2 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 33 + 2 * c ≤ 33 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 33 + 2 * i ≤ (33 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b0 b1 b2 * (33 + 2 * c) * RQ (33 + 2 * c) ≤ PF b0 b1 b2 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b1 b2 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b0 b1 b2 : ℕ) : Bool := baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (11, b2)]

private lemma box_of {b0 b1 b2 : ℕ} (hb : baseB b0 b1 b2 = true) (hq : qsOK b0 b1 b2 = true) : boxOK b0 b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b0 b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 lo a = true) (h2 : qsR b0 b1 b2 (lo + 2 * a) c = true) : qsR b0 b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 q e : ℕ} (hk : 4 * q + 63 ≤ PF b0 b1 b2) (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true) : caseOK b0 b1 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 3 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 3 1 1 33 444 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 3 1 1 921 500 = true) := ⟨by decide +kernel⟩
private def QS4 : PLift (qsR 3 1 1 1921 500 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 3 1 1 2921 257 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 3 1 1 = true) := ⟨box_of XB1.down (qs_split 33 444 1257 QS2.down (qs_split 921 500 757 QS3.down (qs_split 1921 500 257 QS4.down QS5.down)))⟩

private def XB6 : PLift (baseB 3 1 2 = true) := ⟨by decide +kernel⟩
private def QS7 : PLift (qsR 3 1 2 33 500 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 3 1 2 1033 500 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 3 1 2 2033 46 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB6.down (qs_cut 1046 (qs_split 33 500 546 QS7.down (qs_split 1033 500 46 QS8.down QS9.down)) (by decide +kernel))⟩

private def XB10 : PLift (baseB 3 1 3 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 3 1 3 33 474 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 3 1 3 981 167 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 3 1 3 = true) := ⟨box_of XB10.down (qs_cut 641 (qs_split 33 474 167 QS11.down QS12.down) (by decide +kernel))⟩

private def XB13 : PLift (baseB 3 1 4 = true) := ⟨by decide +kernel⟩
private def QS14 : PLift (qsR 3 1 4 33 175 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 3 1 4 383 215 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 3 1 4 = true) := ⟨box_of XB13.down (qs_cut 390 (qs_split 33 175 215 QS14.down QS15.down) (by decide +kernel))⟩

private def X4 : PLift (boxOK 3 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 235 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 3 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 138 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 3 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 79 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 3 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 3 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 3 1 10 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB16 : PLift (baseB 3 2 1 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 3 2 1 33 500 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 3 2 1 1033 500 = true) := ⟨by decide +kernel⟩
private def QS19 : PLift (qsR 3 2 1 2033 147 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 3 2 1 = true) := ⟨box_of XB16.down (qs_cut 1147 (qs_split 33 500 647 QS17.down (qs_split 1033 500 147 QS18.down QS19.down)) (by decide +kernel))⟩

private def XB20 : PLift (baseB 3 2 2 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 3 2 2 33 500 = true) := ⟨by decide +kernel⟩
private def QS22 : PLift (qsR 3 2 2 1033 203 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB20.down (qs_cut 703 (qs_split 33 500 203 QS21.down QS22.down) (by decide +kernel))⟩

private def X12 : PLift (boxOK 3 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 429 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 3 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 258 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 3 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 153 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 3 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 3 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 3 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 3 2 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB23 : PLift (baseB 3 3 1 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 3 3 1 33 73 = true) := ⟨by decide +kernel⟩
private def QS25 : PLift (qsR 3 3 1 179 500 = true) := ⟨by decide +kernel⟩
private def QS26 : PLift (qsR 3 3 1 1179 199 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 3 1 = true) := ⟨box_of XB23.down (qs_cut 772 (qs_split 33 73 699 QS24.down (qs_split 179 500 199 QS25.down QS26.down)) (by decide +kernel))⟩

private def X20 : PLift (boxOK 3 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 471 (by decide +kernel) (by decide +kernel))⟩
private def XB27 : PLift (baseB 3 3 3 = true) := ⟨by decide +kernel⟩
private def QS28 : PLift (qsR 3 3 3 33 164 = true) := ⟨by decide +kernel⟩
private def QS29 : PLift (qsR 3 3 3 361 121 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 3 3 3 = true) := ⟨box_of XB27.down (qs_cut 285 (qs_split 33 164 121 QS28.down QS29.down) (by decide +kernel))⟩

private def XB30 : PLift (baseB 3 3 4 = true) := ⟨by decide +kernel⟩
private def QS31 : PLift (qsR 3 3 4 33 5 = true) := ⟨by decide +kernel⟩
private def C32 : PLift (caseOK 3 3 4 43 1 = true) := ⟨by decide +kernel⟩
private def T33 : PLift (qloop (gBB 2) 3 99951 143 3988728387 487788240000 250706466549 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 2) 3 3988728387 487788240000 250706466549 32 79 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 2) 3 3988728387 487788240000 250706466549 6 67 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 2) 3 3988728387 487788240000 250706466549 11 45 = true) := ⟨by decide +kernel⟩
private lemma O37 : gBB 3 45 3988728387 487788240000 250706466549 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3988728387 487788240000 250706466549 11 99989 45 S36.down (qloop_seg (gBB 2) 3 3988728387 487788240000 250706466549 6 99983 67 S35.down (qloop_seg (gBB 2) 3 3988728387 487788240000 250706466549 32 99951 79 S34.down T33.down)))

private def C38 : PLift (caseOK 3 3 4 43 3 = true) := ⟨by decide +kernel⟩
private def C39 : PLift (caseOK 3 3 4 43 4 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 3 3 4 43 5 = true) := ⟨by decide +kernel⟩
private def C41 : PLift (caseOK 3 3 4 43 6 = true) := ⟨by decide +kernel⟩
private def C42 : PLift (caseOK 3 3 4 43 7 = true) := ⟨by decide +kernel⟩
private lemma QH43 : qsR 3 3 4 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 3 4 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C32.down
    · exact (caseOK_of (q := 43) (e := 2) (by norm_num [PF]) O37)
    · exact C38.down
    · exact C39.down
    · exact C40.down
    · exact C41.down
    · exact C42.down
  show (smallDiv 43 || (List.range' 1 7).all (fun e => caseOK 3 3 4 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS44 : PLift (qsR 3 3 4 45 163 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 3 3 4 = true) := ⟨box_of XB30.down (qs_cut 169 (qs_split 33 5 164 QS31.down (qs_split 43 1 163 QH43 QS44.down)) (by decide +kernel))⟩

private def X23 : PLift (boxOK 3 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 3 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 3 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 3 3 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB45 : PLift (baseB 3 4 1 = true) := ⟨by decide +kernel⟩
private def QS46 : PLift (qsR 3 4 1 33 166 = true) := ⟨by decide +kernel⟩
private def QS47 : PLift (qsR 3 4 1 365 351 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 3 4 1 = true) := ⟨box_of XB45.down (qs_cut 517 (qs_split 33 166 351 QS46.down QS47.down) (by decide +kernel))⟩

private def X28 : PLift (boxOK 3 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 313 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 3 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 187 (by decide +kernel) (by decide +kernel))⟩
private def XB48 : PLift (baseB 3 4 4 = true) := ⟨by decide +kernel⟩
private def QS49 : PLift (qsR 3 4 4 33 17 = true) := ⟨by decide +kernel⟩
private def QS50 : PLift (qsR 3 4 4 67 92 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 3 4 4 = true) := ⟨box_of XB48.down (qs_cut 109 (qs_split 33 17 92 QS49.down QS50.down) (by decide +kernel))⟩

private def X31 : PLift (boxOK 3 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 3 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 3 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 3 4 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 3 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 345 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 3 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 206 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 3 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 121 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 3 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 3 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 3 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 3 5 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 3 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 228 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 3 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 134 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 3 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 3 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 3 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 3 6 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 3 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 148 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 3 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 85 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 3 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 3 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 3 7 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 3 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 95 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 3 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 3 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 3 8 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 3 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 3 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 3 9 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 3 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 3 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 3 10 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 3 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 3 11 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 3 12 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB51 : PLift (baseB 4 1 1 = true) := ⟨by decide +kernel⟩
private def QS52 : PLift (qsR 4 1 1 33 500 = true) := ⟨by decide +kernel⟩
private def QS53 : PLift (qsR 4 1 1 1033 500 = true) := ⟨by decide +kernel⟩
private def QS54 : PLift (qsR 4 1 1 2033 362 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB51.down (qs_cut 1362 (qs_split 33 500 862 QS52.down (qs_split 1033 500 362 QS53.down QS54.down)) (by decide +kernel))⟩

private def XB55 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def QS56 : PLift (qsR 4 1 2 33 500 = true) := ⟨by decide +kernel⟩
private def QS57 : PLift (qsR 4 1 2 1033 336 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB55.down (qs_cut 836 (qs_split 33 500 336 QS56.down QS57.down) (by decide +kernel))⟩

private def XB58 : PLift (baseB 4 1 3 = true) := ⟨by decide +kernel⟩
private def QS59 : PLift (qsR 4 1 3 33 500 = true) := ⟨by decide +kernel⟩
private def QS60 : PLift (qsR 4 1 3 1033 11 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB58.down (qs_cut 511 (qs_split 33 500 11 QS59.down QS60.down) (by decide +kernel))⟩

private def X69 : PLift (boxOK 4 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 309 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 4 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 185 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 4 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 107 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 4 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 4 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 4 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB61 : PLift (baseB 4 2 1 = true) := ⟨by decide +kernel⟩
private def QS62 : PLift (qsR 4 2 1 33 500 = true) := ⟨by decide +kernel⟩
private def QS63 : PLift (qsR 4 2 1 1033 417 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 4 2 1 = true) := ⟨box_of XB61.down (qs_cut 917 (qs_split 33 500 417 QS62.down QS63.down) (by decide +kernel))⟩

private def XB64 : PLift (baseB 4 2 2 = true) := ⟨by decide +kernel⟩
private def QS65 : PLift (qsR 4 2 2 33 500 = true) := ⟨by decide +kernel⟩
private def QS66 : PLift (qsR 4 2 2 1033 61 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB64.down (qs_cut 561 (qs_split 33 500 61 QS65.down QS66.down) (by decide +kernel))⟩

private def X77 : PLift (boxOK 4 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 340 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 4 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 204 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 4 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 119 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 4 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 4 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 4 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 4 2 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB67 : PLift (baseB 4 3 1 = true) := ⟨by decide +kernel⟩
private def QS68 : PLift (qsR 4 3 1 33 500 = true) := ⟨by decide +kernel⟩
private def QS69 : PLift (qsR 4 3 1 1033 116 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB67.down (qs_cut 616 (qs_split 33 500 116 QS68.down QS69.down) (by decide +kernel))⟩

private def X85 : PLift (boxOK 4 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 374 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 4 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 225 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 4 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 132 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 4 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 4 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 4 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 4 3 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 4 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 411 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 4 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 248 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 4 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 147 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 4 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 84 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 4 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 4 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 4 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 4 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 273 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 4 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 162 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 4 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 94 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 4 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 4 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 4 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 4 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 179 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 4 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 104 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 4 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 4 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 4 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 4 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 116 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 4 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 4 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 4 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 4 7 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 4 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 4 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 4 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 4 8 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 4 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 4 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 4 9 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 4 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 4 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 4 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 4 12 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB70 : PLift (baseB 5 1 1 = true) := ⟨by decide +kernel⟩
private def QS71 : PLift (qsR 5 1 1 33 500 = true) := ⟨by decide +kernel⟩
private def QS72 : PLift (qsR 5 1 1 1033 500 = true) := ⟨by decide +kernel⟩
private def QS73 : PLift (qsR 5 1 1 2033 90 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 5 1 1 = true) := ⟨box_of XB70.down (qs_cut 1090 (qs_split 33 500 590 QS71.down (qs_split 1033 500 90 QS72.down QS73.down)) (by decide +kernel))⟩

private def XB74 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS75 : PLift (qsR 5 1 2 33 500 = true) := ⟨by decide +kernel⟩
private def QS76 : PLift (qsR 5 1 2 1033 168 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB74.down (qs_cut 668 (qs_split 33 500 168 QS75.down QS76.down) (by decide +kernel))⟩

private def X128 : PLift (boxOK 5 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 407 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 5 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 245 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 5 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 145 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 5 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 5 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 5 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 5 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB77 : PLift (baseB 5 2 1 = true) := ⟨by decide +kernel⟩
private def QS78 : PLift (qsR 5 2 1 33 500 = true) := ⟨by decide +kernel⟩
private def QS79 : PLift (qsR 5 2 1 1033 233 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 5 2 1 = true) := ⟨box_of XB77.down (qs_cut 733 (qs_split 33 500 233 QS78.down QS79.down) (by decide +kernel))⟩

private def X136 : PLift (boxOK 5 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 447 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 5 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 270 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 5 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 160 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 5 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 5 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 5 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 5 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 5 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 491 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 5 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 297 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 5 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 177 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 5 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 103 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 5 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 5 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 5 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 5 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 327 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 5 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 195 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 5 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 114 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 5 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 5 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 5 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 5 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 5 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 216 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 5 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 127 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 5 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 5 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 5 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 5 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 5 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 140 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 5 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 5 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 5 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 5 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 5 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 5 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 5 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 5 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 5 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 5 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 5 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 5 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 5 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 5 9 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 5 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 5 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 5 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB80 : PLift (baseB 6 1 1 = true) := ⟨by decide +kernel⟩
private def QS81 : PLift (qsR 6 1 1 33 297 = true) := ⟨by decide +kernel⟩
private def QS82 : PLift (qsR 6 1 1 627 500 = true) := ⟨by decide +kernel⟩
private def QS83 : PLift (qsR 6 1 1 1627 74 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 6 1 1 = true) := ⟨box_of XB80.down (qs_cut 871 (qs_split 33 297 574 QS81.down (qs_split 627 500 74 QS82.down QS83.down)) (by decide +kernel))⟩

private def XB84 : PLift (baseB 6 1 2 = true) := ⟨by decide +kernel⟩
private def QS85 : PLift (qsR 6 1 2 33 500 = true) := ⟨by decide +kernel⟩
private def QS86 : PLift (qsR 6 1 2 1033 33 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB84.down (qs_cut 533 (qs_split 33 500 33 QS85.down QS86.down) (by decide +kernel))⟩

private def X183 : PLift (boxOK 6 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 323 (by decide +kernel) (by decide +kernel))⟩
private def XB87 : PLift (baseB 6 1 4 = true) := ⟨by decide +kernel⟩
private def QS88 : PLift (qsR 6 1 4 33 76 = true) := ⟨by decide +kernel⟩
private def QS89 : PLift (qsR 6 1 4 185 117 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 6 1 4 = true) := ⟨box_of XB87.down (qs_cut 193 (qs_split 33 76 117 QS88.down QS89.down) (by decide +kernel))⟩

private def X185 : PLift (boxOK 6 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 6 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 6 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 6 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 6 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB90 : PLift (baseB 6 2 1 = true) := ⟨by decide +kernel⟩
private def QS91 : PLift (qsR 6 2 1 33 500 = true) := ⟨by decide +kernel⟩
private def QS92 : PLift (qsR 6 2 1 1033 85 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB90.down (qs_cut 585 (qs_split 33 500 85 QS91.down QS92.down) (by decide +kernel))⟩

private def X191 : PLift (boxOK 6 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 355 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 6 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 213 (by decide +kernel) (by decide +kernel))⟩
private def XB93 : PLift (baseB 6 2 4 = true) := ⟨by decide +kernel⟩
private def QS94 : PLift (qsR 6 2 4 33 17 = true) := ⟨by decide +kernel⟩
private def T95 : PLift (qloop (gBB 2) 3 99961 147 28538480661 68228317140 35040407787 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 2) 3 28538480661 68228317140 35040407787 34 79 = true) := ⟨by decide +kernel⟩
private def S97 : PLift (segQ (gBB 2) 3 28538480661 68228317140 35040407787 5 69 = true) := ⟨by decide +kernel⟩
private lemma O98 : gBB 3 69 28538480661 68228317140 35040407787 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 28538480661 68228317140 35040407787 5 99995 69 S97.down (qloop_seg (gBB 2) 3 28538480661 68228317140 35040407787 34 99961 79 S96.down T95.down))

private def C99 : PLift (caseOK 6 2 4 67 2 = true) := ⟨by decide +kernel⟩
private def C100 : PLift (caseOK 6 2 4 67 3 = true) := ⟨by decide +kernel⟩
private def C101 : PLift (caseOK 6 2 4 67 4 = true) := ⟨by decide +kernel⟩
private def C102 : PLift (caseOK 6 2 4 67 5 = true) := ⟨by decide +kernel⟩
private def C103 : PLift (caseOK 6 2 4 67 6 = true) := ⟨by decide +kernel⟩
private def C104 : PLift (caseOK 6 2 4 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH105 : qsR 6 2 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 2 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O98)
    · exact C99.down
    · exact C100.down
    · exact C101.down
    · exact C102.down
    · exact C103.down
    · exact C104.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 6 2 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS106 : PLift (qsR 6 2 4 69 107 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 6 2 4 = true) := ⟨box_of XB93.down (qs_cut 125 (qs_split 33 17 108 QS94.down (qs_split 67 1 107 QH105 QS106.down)) (by decide +kernel))⟩

private def X194 : PLift (boxOK 6 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 6 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 6 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 6 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB107 : PLift (baseB 6 3 1 = true) := ⟨by decide +kernel⟩
private def QS108 : PLift (qsR 6 3 1 33 17 = true) := ⟨by decide +kernel⟩
private def T109 : PLift (qloop (gBB 2) 3 99974 121 5426388251491 356755200 184284639 = true) := ⟨by decide +kernel⟩
private def S110 : PLift (segQ (gBB 2) 3 5426388251491 356755200 184284639 21 79 = true) := ⟨by decide +kernel⟩
private def S111 : PLift (segQ (gBB 2) 3 5426388251491 356755200 184284639 5 69 = true) := ⟨by decide +kernel⟩
private lemma O112 : gBB 3 69 5426388251491 356755200 184284639 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5426388251491 356755200 184284639 5 99995 69 S111.down (qloop_seg (gBB 2) 3 5426388251491 356755200 184284639 21 99974 79 S110.down T109.down))

private def C113 : PLift (caseOK 6 3 1 67 2 = true) := ⟨by decide +kernel⟩
private def C114 : PLift (caseOK 6 3 1 67 3 = true) := ⟨by decide +kernel⟩
private def C115 : PLift (caseOK 6 3 1 67 4 = true) := ⟨by decide +kernel⟩
private def C116 : PLift (caseOK 6 3 1 67 5 = true) := ⟨by decide +kernel⟩
private def C117 : PLift (caseOK 6 3 1 67 6 = true) := ⟨by decide +kernel⟩
private def C118 : PLift (caseOK 6 3 1 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH119 : qsR 6 3 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 3 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O112)
    · exact C113.down
    · exact C114.down
    · exact C115.down
    · exact C116.down
    · exact C117.down
    · exact C118.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 6 3 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS120 : PLift (qsR 6 3 1 69 372 = true) := ⟨by decide +kernel⟩
private def X198 : PLift (boxOK 6 3 1 = true) := ⟨box_of XB107.down (qs_cut 390 (qs_split 33 17 373 QS108.down (qs_split 67 1 372 QH119 QS120.down)) (by decide +kernel))⟩

private def X199 : PLift (boxOK 6 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 235 (by decide +kernel) (by decide +kernel))⟩
private def XB121 : PLift (baseB 6 3 3 = true) := ⟨by decide +kernel⟩
private def QS122 : PLift (qsR 6 3 3 33 17 = true) := ⟨by decide +kernel⟩
private def T123 : PLift (qloop (gBB 2) 3 99953 163 44846183896 43524134400 22298441319 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 2) 3 44846183896 43524134400 22298441319 25 113 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 2) 3 44846183896 43524134400 22298441319 17 79 = true) := ⟨by decide +kernel⟩
private def S126 : PLift (segQ (gBB 2) 3 44846183896 43524134400 22298441319 3 73 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 2) 3 44846183896 43524134400 22298441319 2 69 = true) := ⟨by decide +kernel⟩
private lemma O128 : gBB 3 69 44846183896 43524134400 22298441319 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 44846183896 43524134400 22298441319 2 99998 69 S127.down (qloop_seg (gBB 2) 3 44846183896 43524134400 22298441319 3 99995 73 S126.down (qloop_seg (gBB 2) 3 44846183896 43524134400 22298441319 17 99978 79 S125.down (qloop_seg (gBB 2) 3 44846183896 43524134400 22298441319 25 99953 113 S124.down T123.down))))

private def C129 : PLift (caseOK 6 3 3 67 2 = true) := ⟨by decide +kernel⟩
private def C130 : PLift (caseOK 6 3 3 67 3 = true) := ⟨by decide +kernel⟩
private def C131 : PLift (caseOK 6 3 3 67 4 = true) := ⟨by decide +kernel⟩
private def C132 : PLift (caseOK 6 3 3 67 5 = true) := ⟨by decide +kernel⟩
private def C133 : PLift (caseOK 6 3 3 67 6 = true) := ⟨by decide +kernel⟩
private def C134 : PLift (caseOK 6 3 3 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH135 : qsR 6 3 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 3 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O128)
    · exact C129.down
    · exact C130.down
    · exact C131.down
    · exact C132.down
    · exact C133.down
    · exact C134.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 6 3 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS136 : PLift (qsR 6 3 3 69 121 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 6 3 3 = true) := ⟨box_of XB121.down (qs_cut 139 (qs_split 33 17 122 QS122.down (qs_split 67 1 121 QH135 QS136.down)) (by decide +kernel))⟩

private def XB137 : PLift (baseB 6 3 4 = true) := ⟨by decide +kernel⟩
private def QS138 : PLift (qsR 6 3 4 33 17 = true) := ⟨by decide +kernel⟩
private def T139 : PLift (qloop (gBB 1) 2 99897 281 55848298 35430845392000 17905648379157 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 1) 2 55848298 35430845392000 17905648379157 45 191 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 1) 2 55848298 35430845392000 17905648379157 58 75 = true) := ⟨by decide +kernel⟩
private lemma O142 : gBB 2 75 55848298 35430845392000 17905648379157 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 55848298 35430845392000 17905648379157 58 99942 75 S141.down (qloop_seg (gBB 1) 2 55848298 35430845392000 17905648379157 45 99897 191 S140.down T139.down))

private def H143 : PLift ((gtest 2586930508824000 1307112331678461 || gBB 2 75 765045 2586930508824000 1307112331678461) = true) := ⟨by decide +kernel⟩
private def E144 : PLift (eloop (gBB 2) 3 73 4076925808 478795208000 245282854509 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T145 : PLift (qloop (gBB 2) 3 99953 163 4076925808 478795208000 245282854509 = true) := ⟨by decide +kernel⟩
private def S146 : PLift (segQ (gBB 2) 3 4076925808 478795208000 245282854509 31 101 = true) := ⟨by decide +kernel⟩
private def S147 : PLift (segQ (gBB 2) 3 4076925808 478795208000 245282854509 13 75 = true) := ⟨by decide +kernel⟩
private def S148 : PLift (segQ (gBB 2) 3 4076925808 478795208000 245282854509 2 69 = true) := ⟨by decide +kernel⟩
private lemma O149 : gBB 3 69 4076925808 478795208000 245282854509 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 4076925808 478795208000 245282854509 2 99998 69 S148.down (qloop_seg (gBB 2) 3 4076925808 478795208000 245282854509 1 99997 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 4076925808) (num := 478795208000) (den := 245282854509) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 4076925808) (num := 478795208000) (den := 245282854509) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 35430845392000 17905648379157) O142) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 4076925808) (num := 478795208000) (den := 245282854509) (n := 98) (pw := 5329) (s := 5403) H143.down E144.down))) (qloop_seg (gBB 2) 3 4076925808 478795208000 245282854509 13 99984 75 S147.down (qloop_seg (gBB 2) 3 4076925808 478795208000 245282854509 31 99953 101 S146.down T145.down))))

private def C150 : PLift (caseOK 6 3 4 67 2 = true) := ⟨by decide +kernel⟩
private def C151 : PLift (caseOK 6 3 4 67 3 = true) := ⟨by decide +kernel⟩
private def C152 : PLift (caseOK 6 3 4 67 4 = true) := ⟨by decide +kernel⟩
private def C153 : PLift (caseOK 6 3 4 67 5 = true) := ⟨by decide +kernel⟩
private def C154 : PLift (caseOK 6 3 4 67 6 = true) := ⟨by decide +kernel⟩
private def C155 : PLift (caseOK 6 3 4 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH156 : qsR 6 3 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 3 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O149)
    · exact C150.down
    · exact C151.down
    · exact C152.down
    · exact C153.down
    · exact C154.down
    · exact C155.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 6 3 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS157 : PLift (qsR 6 3 4 69 61 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 6 3 4 = true) := ⟨box_of XB137.down (qs_cut 79 (qs_split 33 17 62 QS138.down (qs_split 67 1 61 QH156 QS157.down)) (by decide +kernel))⟩

private def X202 : PLift (boxOK 6 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 6 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 6 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB158 : PLift (baseB 6 4 1 = true) := ⟨by decide +kernel⟩
private def QS159 : PLift (qsR 6 4 1 33 17 = true) := ⟨by decide +kernel⟩
private def C160 : PLift (caseOK 6 4 1 67 1 = true) := ⟨by decide +kernel⟩
private def C161 : PLift (caseOK 6 4 1 67 2 = true) := ⟨by decide +kernel⟩
private def C162 : PLift (caseOK 6 4 1 67 3 = true) := ⟨by decide +kernel⟩
private def C163 : PLift (caseOK 6 4 1 67 4 = true) := ⟨by decide +kernel⟩
private def C164 : PLift (caseOK 6 4 1 67 5 = true) := ⟨by decide +kernel⟩
private def C165 : PLift (caseOK 6 4 1 67 6 = true) := ⟨by decide +kernel⟩
private def C166 : PLift (caseOK 6 4 1 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH167 : qsR 6 4 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 4 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C160.down
    · exact C161.down
    · exact C162.down
    · exact C163.down
    · exact C164.down
    · exact C165.down
    · exact C166.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 6 4 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS168 : PLift (qsR 6 4 1 69 241 = true) := ⟨by decide +kernel⟩
private def X205 : PLift (boxOK 6 4 1 = true) := ⟨box_of XB158.down (qs_cut 259 (qs_split 33 17 242 QS159.down (qs_split 67 1 241 QH167 QS168.down)) (by decide +kernel))⟩

private def X206 : PLift (boxOK 6 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 153 (by decide +kernel) (by decide +kernel))⟩
private def XB169 : PLift (baseB 6 4 3 = true) := ⟨by decide +kernel⟩
private def QS170 : PLift (qsR 6 4 3 33 17 = true) := ⟨by decide +kernel⟩
private def T171 : PLift (qloop (gBB 2) 3 99952 165 6406597699 304777751136 156089089233 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 2) 3 6406597699 304777751136 156089089233 43 79 = true) := ⟨by decide +kernel⟩
private def S173 : PLift (segQ (gBB 2) 3 6406597699 304777751136 156089089233 5 69 = true) := ⟨by decide +kernel⟩
private lemma O174 : gBB 3 69 6406597699 304777751136 156089089233 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6406597699 304777751136 156089089233 5 99995 69 S173.down (qloop_seg (gBB 2) 3 6406597699 304777751136 156089089233 43 99952 79 S172.down T171.down))

private def C175 : PLift (caseOK 6 4 3 67 2 = true) := ⟨by decide +kernel⟩
private def C176 : PLift (caseOK 6 4 3 67 3 = true) := ⟨by decide +kernel⟩
private def C177 : PLift (caseOK 6 4 3 67 4 = true) := ⟨by decide +kernel⟩
private def C178 : PLift (caseOK 6 4 3 67 5 = true) := ⟨by decide +kernel⟩
private def C179 : PLift (caseOK 6 4 3 67 6 = true) := ⟨by decide +kernel⟩
private def C180 : PLift (caseOK 6 4 3 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH181 : qsR 6 4 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 4 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O174)
    · exact C175.down
    · exact C176.down
    · exact C177.down
    · exact C178.down
    · exact C179.down
    · exact C180.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 6 4 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS182 : PLift (qsR 6 4 3 69 70 = true) := ⟨by decide +kernel⟩
private def X207 : PLift (boxOK 6 4 3 = true) := ⟨box_of XB169.down (qs_cut 88 (qs_split 33 17 71 QS170.down (qs_split 67 1 70 QH181 QS182.down)) (by decide +kernel))⟩

private def X208 : PLift (boxOK 6 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 6 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 6 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 6 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 170 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 6 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 6 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 6 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 6 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 6 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 109 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 6 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 6 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 6 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 6 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 6 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 6 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 6 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 6 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 6 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 6 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 6 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 6 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 6 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 6 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB183 : PLift (baseB 7 1 1 = true) := ⟨by decide +kernel⟩
private def QS184 : PLift (qsR 7 1 1 33 412 = true) := ⟨by decide +kernel⟩
private def QS185 : PLift (qsR 7 1 1 857 284 = true) := ⟨by decide +kernel⟩
private def X231 : PLift (boxOK 7 1 1 = true) := ⟨box_of XB183.down (qs_cut 696 (qs_split 33 412 284 QS184.down QS185.down) (by decide +kernel))⟩

private def X232 : PLift (boxOK 7 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 424 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 7 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 256 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 7 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 151 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 7 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 87 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 7 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 7 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 7 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 7 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 466 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 7 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 282 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 7 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 167 (by decide +kernel) (by decide +kernel))⟩
private def XB186 : PLift (baseB 7 2 4 = true) := ⟨by decide +kernel⟩
private def QS187 : PLift (qsR 7 2 4 33 17 = true) := ⟨by decide +kernel⟩
private def QS188 : PLift (qsR 7 2 4 67 10 = true) := ⟨by decide +kernel⟩
private def QS189 : PLift (qsR 7 2 4 87 70 = true) := ⟨by decide +kernel⟩
private def X242 : PLift (boxOK 7 2 4 = true) := ⟨box_of XB186.down (qs_cut 97 (qs_split 33 17 80 QS187.down (qs_split 67 10 70 QS188.down QS189.down)) (by decide +kernel))⟩

private def X243 : PLift (boxOK 7 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 7 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 7 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB190 : PLift (baseB 7 3 1 = true) := ⟨by decide +kernel⟩
private def QS191 : PLift (qsR 7 3 1 33 17 = true) := ⟨by decide +kernel⟩
private def T192 : PLift (qloop (gBB 2) 3 99973 123 1808796083830 1070592000 552853917 = true) := ⟨by decide +kernel⟩
private def S193 : PLift (segQ (gBB 2) 3 1808796083830 1070592000 552853917 22 79 = true) := ⟨by decide +kernel⟩
private def S194 : PLift (segQ (gBB 2) 3 1808796083830 1070592000 552853917 5 69 = true) := ⟨by decide +kernel⟩
private lemma O195 : gBB 3 69 1808796083830 1070592000 552853917 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1808796083830 1070592000 552853917 5 99995 69 S194.down (qloop_seg (gBB 2) 3 1808796083830 1070592000 552853917 22 99973 79 S193.down T192.down))

private def C196 : PLift (caseOK 7 3 1 67 2 = true) := ⟨by decide +kernel⟩
private def C197 : PLift (caseOK 7 3 1 67 3 = true) := ⟨by decide +kernel⟩
private def C198 : PLift (caseOK 7 3 1 67 4 = true) := ⟨by decide +kernel⟩
private def C199 : PLift (caseOK 7 3 1 67 5 = true) := ⟨by decide +kernel⟩
private def C200 : PLift (caseOK 7 3 1 67 6 = true) := ⟨by decide +kernel⟩
private def C201 : PLift (caseOK 7 3 1 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH202 : qsR 7 3 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 3 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O195)
    · exact C196.down
    · exact C197.down
    · exact C198.down
    · exact C199.down
    · exact C200.down
    · exact C201.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 7 3 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS203 : PLift (qsR 7 3 1 69 292 = true) := ⟨by decide +kernel⟩
private def X246 : PLift (boxOK 7 3 1 = true) := ⟨box_of XB190.down (qs_cut 310 (qs_split 33 17 293 QS191.down (qs_split 67 1 292 QH202 QS203.down)) (by decide +kernel))⟩

private def X247 : PLift (boxOK 7 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 185 (by decide +kernel) (by decide +kernel))⟩
private def XB204 : PLift (baseB 7 3 3 = true) := ⟨by decide +kernel⟩
private def QS205 : PLift (qsR 7 3 3 33 17 = true) := ⟨by decide +kernel⟩
private def T206 : PLift (qloop (gBB 2) 3 99952 165 14948727965 130612224000 66895323957 = true) := ⟨by decide +kernel⟩
private def S207 : PLift (segQ (gBB 2) 3 14948727965 130612224000 66895323957 43 79 = true) := ⟨by decide +kernel⟩
private def S208 : PLift (segQ (gBB 2) 3 14948727965 130612224000 66895323957 5 69 = true) := ⟨by decide +kernel⟩
private lemma O209 : gBB 3 69 14948727965 130612224000 66895323957 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 14948727965 130612224000 66895323957 5 99995 69 S208.down (qloop_seg (gBB 2) 3 14948727965 130612224000 66895323957 43 99952 79 S207.down T206.down))

private def C210 : PLift (caseOK 7 3 3 67 2 = true) := ⟨by decide +kernel⟩
private def C211 : PLift (caseOK 7 3 3 67 3 = true) := ⟨by decide +kernel⟩
private def C212 : PLift (caseOK 7 3 3 67 4 = true) := ⟨by decide +kernel⟩
private def C213 : PLift (caseOK 7 3 3 67 5 = true) := ⟨by decide +kernel⟩
private def C214 : PLift (caseOK 7 3 3 67 6 = true) := ⟨by decide +kernel⟩
private def C215 : PLift (caseOK 7 3 3 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH216 : qsR 7 3 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 3 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O209)
    · exact C210.down
    · exact C211.down
    · exact C212.down
    · exact C213.down
    · exact C214.down
    · exact C215.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 7 3 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS217 : PLift (qsR 7 3 3 69 90 = true) := ⟨by decide +kernel⟩
private def X248 : PLift (boxOK 7 3 3 = true) := ⟨box_of XB204.down (qs_cut 108 (qs_split 33 17 91 QS205.down (qs_split 67 1 90 QH216 QS217.down)) (by decide +kernel))⟩

private def XB218 : PLift (baseB 7 3 4 = true) := ⟨by decide +kernel⟩
private def QS219 : PLift (qsR 7 3 4 33 17 = true) := ⟨by decide +kernel⟩
private def T220 : PLift (qloop (gBB 2) 3 99952 165 1358975269 1436823680000 735848563527 = true) := ⟨by decide +kernel⟩
private def S221 : PLift (segQ (gBB 2) 3 1358975269 1436823680000 735848563527 31 103 = true) := ⟨by decide +kernel⟩
private def S222 : PLift (segQ (gBB 2) 3 1358975269 1436823680000 735848563527 12 79 = true) := ⟨by decide +kernel⟩
private def S223 : PLift (segQ (gBB 2) 3 1358975269 1436823680000 735848563527 5 69 = true) := ⟨by decide +kernel⟩
private lemma O224 : gBB 3 69 1358975269 1436823680000 735848563527 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1358975269 1436823680000 735848563527 5 99995 69 S223.down (qloop_seg (gBB 2) 3 1358975269 1436823680000 735848563527 12 99983 79 S222.down (qloop_seg (gBB 2) 3 1358975269 1436823680000 735848563527 31 99952 103 S221.down T220.down)))

private def C225 : PLift (caseOK 7 3 4 67 2 = true) := ⟨by decide +kernel⟩
private def C226 : PLift (caseOK 7 3 4 67 3 = true) := ⟨by decide +kernel⟩
private def C227 : PLift (caseOK 7 3 4 67 4 = true) := ⟨by decide +kernel⟩
private def C228 : PLift (caseOK 7 3 4 67 5 = true) := ⟨by decide +kernel⟩
private def C229 : PLift (caseOK 7 3 4 67 6 = true) := ⟨by decide +kernel⟩
private def C230 : PLift (caseOK 7 3 4 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH231 : qsR 7 3 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 3 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O224)
    · exact C225.down
    · exact C226.down
    · exact C227.down
    · exact C228.down
    · exact C229.down
    · exact C230.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 7 3 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS232 : PLift (qsR 7 3 4 69 42 = true) := ⟨by decide +kernel⟩
private def X249 : PLift (boxOK 7 3 4 = true) := ⟨box_of XB218.down (qs_cut 60 (qs_split 33 17 43 QS219.down (qs_split 67 1 42 QH231 QS232.down)) (by decide +kernel))⟩

private def X250 : PLift (boxOK 7 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 7 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 7 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB233 : PLift (baseB 7 4 1 = true) := ⟨by decide +kernel⟩
private def QS234 : PLift (qsR 7 4 1 33 32 = true) := ⟨by decide +kernel⟩
private def QS235 : PLift (qsR 7 4 1 97 172 = true) := ⟨by decide +kernel⟩
private def X253 : PLift (boxOK 7 4 1 = true) := ⟨box_of XB233.down (qs_cut 204 (qs_split 33 32 172 QS234.down QS235.down) (by decide +kernel))⟩

private def X254 : PLift (boxOK 7 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 120 (by decide +kernel) (by decide +kernel))⟩
private def XB236 : PLift (baseB 7 4 3 = true) := ⟨by decide +kernel⟩
private def QS237 : PLift (qsR 7 4 3 33 17 = true) := ⟨by decide +kernel⟩
private def T238 : PLift (qloop (gBB 2) 3 99951 167 2135532566 914612098560 468267267699 = true) := ⟨by decide +kernel⟩
private def S239 : PLift (segQ (gBB 2) 3 2135532566 914612098560 468267267699 32 103 = true) := ⟨by decide +kernel⟩
private def S240 : PLift (segQ (gBB 2) 3 2135532566 914612098560 468267267699 17 69 = true) := ⟨by decide +kernel⟩
private lemma O241 : gBB 3 69 2135532566 914612098560 468267267699 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2135532566 914612098560 468267267699 17 99983 69 S240.down (qloop_seg (gBB 2) 3 2135532566 914612098560 468267267699 32 99951 103 S239.down T238.down))

private def C242 : PLift (caseOK 7 4 3 67 2 = true) := ⟨by decide +kernel⟩
private def C243 : PLift (caseOK 7 4 3 67 3 = true) := ⟨by decide +kernel⟩
private def C244 : PLift (caseOK 7 4 3 67 4 = true) := ⟨by decide +kernel⟩
private def C245 : PLift (caseOK 7 4 3 67 5 = true) := ⟨by decide +kernel⟩
private def C246 : PLift (caseOK 7 4 3 67 6 = true) := ⟨by decide +kernel⟩
private def C247 : PLift (caseOK 7 4 3 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH248 : qsR 7 4 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 4 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O241)
    · exact C242.down
    · exact C243.down
    · exact C244.down
    · exact C245.down
    · exact C246.down
    · exact C247.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 7 4 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS249 : PLift (qsR 7 4 3 69 49 = true) := ⟨by decide +kernel⟩
private def X255 : PLift (boxOK 7 4 3 = true) := ⟨box_of XB236.down (qs_cut 67 (qs_split 33 17 50 QS237.down (qs_split 67 1 49 QH248 QS249.down)) (by decide +kernel))⟩

private def X256 : PLift (boxOK 7 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 7 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 7 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 7 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 133 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 7 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 7 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 7 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 7 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 7 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 84 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 7 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 7 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 7 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 7 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 7 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 7 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 7 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 7 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 7 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 7 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 7 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB250 : PLift (baseB 8 1 1 = true) := ⟨by decide +kernel⟩
private def QS251 : PLift (qsR 8 1 1 33 436 = true) := ⟨by decide +kernel⟩
private def QS252 : PLift (qsR 8 1 1 905 119 = true) := ⟨by decide +kernel⟩
private def X276 : PLift (boxOK 8 1 1 = true) := ⟨box_of XB250.down (qs_cut 555 (qs_split 33 436 119 QS251.down QS252.down) (by decide +kernel))⟩

private def X277 : PLift (boxOK 8 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 337 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 8 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 202 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 8 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 118 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 8 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 8 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 8 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 8 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 8 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 370 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 8 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 222 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 8 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 131 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 8 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 8 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 8 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 8 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB253 : PLift (baseB 8 3 1 = true) := ⟨by decide +kernel⟩
private def QS254 : PLift (qsR 8 3 1 33 17 = true) := ⟨by decide +kernel⟩
private def C255 : PLift (caseOK 8 3 1 67 1 = true) := ⟨by decide +kernel⟩
private def C256 : PLift (caseOK 8 3 1 67 2 = true) := ⟨by decide +kernel⟩
private def C257 : PLift (caseOK 8 3 1 67 3 = true) := ⟨by decide +kernel⟩
private def C258 : PLift (caseOK 8 3 1 67 4 = true) := ⟨by decide +kernel⟩
private def C259 : PLift (caseOK 8 3 1 67 5 = true) := ⟨by decide +kernel⟩
private def C260 : PLift (caseOK 8 3 1 67 6 = true) := ⟨by decide +kernel⟩
private def C261 : PLift (caseOK 8 3 1 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH262 : qsR 8 3 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 8 3 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C255.down
    · exact C256.down
    · exact C257.down
    · exact C258.down
    · exact C259.down
    · exact C260.down
    · exact C261.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 8 3 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS263 : PLift (qsR 8 3 1 69 227 = true) := ⟨by decide +kernel⟩
private def X291 : PLift (boxOK 8 3 1 = true) := ⟨box_of XB253.down (qs_cut 245 (qs_split 33 17 228 QS254.down (qs_split 67 1 227 QH262 QS263.down)) (by decide +kernel))⟩

private def X292 : PLift (boxOK 8 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 145 (by decide +kernel) (by decide +kernel))⟩
private def XB264 : PLift (baseB 8 3 3 = true) := ⟨by decide +kernel⟩
private def QS265 : PLift (qsR 8 3 3 33 17 = true) := ⟨by decide +kernel⟩
private def T266 : PLift (qloop (gBB 2) 3 99952 165 4982909321 391876492800 200685971871 = true) := ⟨by decide +kernel⟩
private def S267 : PLift (segQ (gBB 2) 3 4982909321 391876492800 200685971871 43 79 = true) := ⟨by decide +kernel⟩
private def S268 : PLift (segQ (gBB 2) 3 4982909321 391876492800 200685971871 5 69 = true) := ⟨by decide +kernel⟩
private lemma O269 : gBB 3 69 4982909321 391876492800 200685971871 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 4982909321 391876492800 200685971871 5 99995 69 S268.down (qloop_seg (gBB 2) 3 4982909321 391876492800 200685971871 43 99952 79 S267.down T266.down))

private def C270 : PLift (caseOK 8 3 3 67 2 = true) := ⟨by decide +kernel⟩
private def C271 : PLift (caseOK 8 3 3 67 3 = true) := ⟨by decide +kernel⟩
private def C272 : PLift (caseOK 8 3 3 67 4 = true) := ⟨by decide +kernel⟩
private def C273 : PLift (caseOK 8 3 3 67 5 = true) := ⟨by decide +kernel⟩
private def C274 : PLift (caseOK 8 3 3 67 6 = true) := ⟨by decide +kernel⟩
private def C275 : PLift (caseOK 8 3 3 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH276 : qsR 8 3 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 8 3 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O269)
    · exact C270.down
    · exact C271.down
    · exact C272.down
    · exact C273.down
    · exact C274.down
    · exact C275.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 8 3 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS277 : PLift (qsR 8 3 3 69 65 = true) := ⟨by decide +kernel⟩
private def X293 : PLift (boxOK 8 3 3 = true) := ⟨box_of XB264.down (qs_cut 83 (qs_split 33 17 66 QS265.down (qs_split 67 1 65 QH276 QS277.down)) (by decide +kernel))⟩

private def X294 : PLift (boxOK 8 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 8 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 8 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB278 : PLift (baseB 8 4 1 = true) := ⟨by decide +kernel⟩
private def QS279 : PLift (qsR 8 4 1 33 36 = true) := ⟨by decide +kernel⟩
private def QS280 : PLift (qsR 8 4 1 105 124 = true) := ⟨by decide +kernel⟩
private def X297 : PLift (boxOK 8 4 1 = true) := ⟨box_of XB278.down (qs_cut 160 (qs_split 33 36 124 QS279.down QS280.down) (by decide +kernel))⟩

private def X298 : PLift (boxOK 8 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 8 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 8 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 8 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 8 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 103 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 8 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 8 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 8 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 8 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 8 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 8 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 8 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 8 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 8 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 8 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 8 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 8 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 8 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 9 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 442 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 9 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 267 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 9 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 158 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 9 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 91 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 9 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 9 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 9 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 9 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 294 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 9 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 175 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 9 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 9 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 9 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 9 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 9 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 193 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 9 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 9 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 9 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 9 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 9 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 9 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 125 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 9 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 9 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 9 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 9 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 9 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 79 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 9 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 9 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 9 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 9 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 9 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 9 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 9 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 9 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 9 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 9 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 9 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 10 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 351 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 10 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 211 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 10 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 124 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 10 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 10 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 10 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 10 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 10 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 232 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 10 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 137 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 10 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 10 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 10 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 10 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB281 : PLift (baseB 10 3 1 = true) := ⟨by decide +kernel⟩
private def QS282 : PLift (qsR 10 3 1 33 74 = true) := ⟨by decide +kernel⟩
private def QS283 : PLift (qsR 10 3 1 181 78 = true) := ⟨by decide +kernel⟩
private def X365 : PLift (boxOK 10 3 1 = true) := ⟨box_of XB281.down (qs_cut 152 (qs_split 33 74 78 QS282.down QS283.down) (by decide +kernel))⟩

private def X366 : PLift (boxOK 10 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 87 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 10 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 10 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 10 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 10 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 97 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 10 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 10 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 10 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 10 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 10 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 10 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 10 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 10 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 10 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 10 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 10 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 10 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 10 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 11 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 278 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 11 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 166 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 11 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 96 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 11 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 11 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 11 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 11 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 183 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 11 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 106 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 11 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 11 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 11 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 11 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 118 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 11 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X397 : PLift (boxOK 11 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X398 : PLift (boxOK 11 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 11 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 11 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 11 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 11 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 11 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 11 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 11 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X406 : PLift (boxOK 11 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X407 : PLift (boxOK 11 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X408 : PLift (boxOK 11 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X409 : PLift (boxOK 11 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X410 : PLift (boxOK 11 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X411 : PLift (boxOK 12 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 220 (by decide +kernel) (by decide +kernel))⟩
private def X412 : PLift (boxOK 12 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 129 (by decide +kernel) (by decide +kernel))⟩
private def X413 : PLift (boxOK 12 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def X414 : PLift (boxOK 12 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X415 : PLift (boxOK 12 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X416 : PLift (boxOK 12 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X417 : PLift (boxOK 12 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 143 (by decide +kernel) (by decide +kernel))⟩
private def X418 : PLift (boxOK 12 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X419 : PLift (boxOK 12 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X420 : PLift (boxOK 12 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X421 : PLift (boxOK 12 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X422 : PLift (boxOK 12 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 91 (by decide +kernel) (by decide +kernel))⟩
private def X423 : PLift (boxOK 12 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X424 : PLift (boxOK 12 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X425 : PLift (boxOK 12 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X426 : PLift (boxOK 12 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X427 : PLift (boxOK 12 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X428 : PLift (boxOK 12 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X429 : PLift (boxOK 12 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X430 : PLift (boxOK 12 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X431 : PLift (boxOK 12 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X432 : PLift (boxOK 12 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X433 : PLift (boxOK 12 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X434 : PLift (boxOK 12 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X435 : PLift (boxOK 13 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 173 (by decide +kernel) (by decide +kernel))⟩
private def X436 : PLift (boxOK 13 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 100 (by decide +kernel) (by decide +kernel))⟩
private def X437 : PLift (boxOK 13 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X438 : PLift (boxOK 13 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X439 : PLift (boxOK 13 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X440 : PLift (boxOK 13 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 111 (by decide +kernel) (by decide +kernel))⟩
private def X441 : PLift (boxOK 13 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X442 : PLift (boxOK 13 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X443 : PLift (boxOK 13 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X444 : PLift (boxOK 13 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X445 : PLift (boxOK 13 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X446 : PLift (boxOK 13 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X447 : PLift (boxOK 13 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X448 : PLift (boxOK 13 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X449 : PLift (boxOK 13 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X450 : PLift (boxOK 13 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X451 : PLift (boxOK 13 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X452 : PLift (boxOK 13 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X453 : PLift (boxOK 13 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X454 : PLift (boxOK 13 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X455 : PLift (boxOK 13 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X456 : PLift (boxOK 14 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 135 (by decide +kernel) (by decide +kernel))⟩
private def X457 : PLift (boxOK 14 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 77 (by decide +kernel) (by decide +kernel))⟩
private def X458 : PLift (boxOK 14 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X459 : PLift (boxOK 14 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X460 : PLift (boxOK 14 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X461 : PLift (boxOK 14 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 86 (by decide +kernel) (by decide +kernel))⟩
private def X462 : PLift (boxOK 14 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X463 : PLift (boxOK 14 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X464 : PLift (boxOK 14 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X465 : PLift (boxOK 14 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X466 : PLift (boxOK 14 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X467 : PLift (boxOK 14 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X468 : PLift (boxOK 14 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X469 : PLift (boxOK 14 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X470 : PLift (boxOK 14 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X471 : PLift (boxOK 14 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X472 : PLift (boxOK 14 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X473 : PLift (boxOK 15 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 105 (by decide +kernel) (by decide +kernel))⟩
private def X474 : PLift (boxOK 15 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X475 : PLift (boxOK 15 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X476 : PLift (boxOK 15 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X477 : PLift (boxOK 15 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X478 : PLift (boxOK 15 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X479 : PLift (boxOK 15 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X480 : PLift (boxOK 15 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X481 : PLift (boxOK 15 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X482 : PLift (boxOK 15 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X483 : PLift (boxOK 15 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X484 : PLift (boxOK 15 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X485 : PLift (boxOK 15 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X486 : PLift (boxOK 15 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X487 : PLift (boxOK 16 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X488 : PLift (boxOK 16 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X489 : PLift (boxOK 16 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X490 : PLift (boxOK 16 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X491 : PLift (boxOK 16 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X492 : PLift (boxOK 16 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X493 : PLift (boxOK 16 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X494 : PLift (boxOK 16 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X495 : PLift (boxOK 16 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X496 : PLift (boxOK 16 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X497 : PLift (boxOK 16 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X498 : PLift (boxOK 16 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X499 : PLift (boxOK 17 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X500 : PLift (boxOK 17 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X501 : PLift (boxOK 17 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X502 : PLift (boxOK 17 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X503 : PLift (boxOK 17 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X504 : PLift (boxOK 17 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X505 : PLift (boxOK 17 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X506 : PLift (boxOK 17 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X507 : PLift (boxOK 17 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X508 : PLift (boxOK 17 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X509 : PLift (boxOK 18 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X510 : PLift (boxOK 18 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X511 : PLift (boxOK 18 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X512 : PLift (boxOK 18 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X513 : PLift (boxOK 18 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X514 : PLift (boxOK 18 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X515 : PLift (boxOK 18 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X516 : PLift (boxOK 19 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X517 : PLift (boxOK 19 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X518 : PLift (boxOK 19 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X519 : PLift (boxOK 19 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X520 : PLift (boxOK 19 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X521 : PLift (boxOK 19 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X522 : PLift (boxOK 20 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X523 : PLift (boxOK 20 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X524 : PLift (boxOK 20 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X525 : PLift (boxOK 20 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X526 : PLift (boxOK 21 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X527 : PLift (boxOK 21 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X528 : PLift (boxOK 21 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X529 : PLift (boxOK 22 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X530 : PLift (boxOK 23 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2] => boxOK b0 b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2] => decide (PF b0 b1 b2 * 68333265 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 1, 8], [3, 1, 9], [3, 1, 10], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 2, 8], [3, 2, 9], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 3, 7], [3, 3, 8], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 4, 8], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 5, 5]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[3, 5, 6], [3, 5, 7], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 6, 4], [3, 6, 5], [3, 6, 6], [3, 7, 1], [3, 7, 2], [3, 7, 3], [3, 7, 4], [3, 7, 5], [3, 8, 1], [3, 8, 2], [3, 8, 3], [3, 8, 4], [3, 9, 1], [3, 9, 2], [3, 9, 3], [3, 10, 1], [3, 10, 2], [3, 10, 3], [3, 11, 1], [3, 11, 2], [3, 12, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 12).flatMap (fun b1 => (List.range' 1 10).map (fun b2 => [3, b1, b2]))

private def cover3 : PLift ((allB3).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 3 b1 b2 < 2 * PF 3 b1 b2) (hs : PF 3 b1 b2 * 68333265 < 10 ^ 21) : boxOK 3 b1 b2 = true := by
  have u1 : b1 ≤ 12 := by
    by_contra hc
    have k1 : PF 3 13 1 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 13 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 3 1 11 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 11 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [3, b1, b2] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [3, b1, b2] ∈ liveL0 ++ (liveL1) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [3, b1, b2] h
  exact LC1 [3, b1, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 1, 8], [4, 1, 9], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 2, 7], [4, 2, 8], [4, 2, 9], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 3, 6], [4, 3, 7], [4, 3, 8], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 4, 6], [4, 4, 7], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 5, 5], [4, 5, 6], [4, 6, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[4, 6, 2], [4, 6, 3], [4, 6, 4], [4, 6, 5], [4, 7, 1], [4, 7, 2], [4, 7, 3], [4, 7, 4], [4, 7, 5], [4, 8, 1], [4, 8, 2], [4, 8, 3], [4, 8, 4], [4, 9, 1], [4, 9, 2], [4, 9, 3], [4, 10, 1], [4, 10, 2], [4, 11, 1], [4, 12, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 12).flatMap (fun b1 => (List.range' 1 9).map (fun b2 => [4, b1, b2]))

private def cover4 : PLift ((allB4).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 4 b1 b2 < 2 * PF 4 b1 b2) (hs : PF 4 b1 b2 * 68333265 < 10 ^ 21) : boxOK 4 b1 b2 = true := by
  have u1 : b1 ≤ 12 := by
    by_contra hc
    have k1 : PF 4 13 1 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 13 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 1 10 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 10 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [4, b1, b2] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [4, b1, b2] ∈ liveL2 ++ (liveL3) := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [4, b1, b2] h
  exact LC3 [4, b1, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 1, 7], [5, 1, 8], [5, 1, 9], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 2, 6], [5, 2, 7], [5, 2, 8], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 3, 6], [5, 3, 7], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 4, 5], [5, 4, 6], [5, 4, 7], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 5, 4], [5, 5, 5], [5, 5, 6], [5, 6, 1], [5, 6, 2], [5, 6, 3]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL5 : List (List ℕ) :=
  [[5, 6, 4], [5, 6, 5], [5, 7, 1], [5, 7, 2], [5, 7, 3], [5, 7, 4], [5, 8, 1], [5, 8, 2], [5, 8, 3], [5, 9, 1], [5, 9, 2], [5, 9, 3], [5, 10, 1], [5, 10, 2], [5, 11, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 11).flatMap (fun b1 => (List.range' 1 9).map (fun b2 => [5, b1, b2]))

private def cover5 : PLift ((allB5).filter liveP = liveL4 ++ (liveL5)) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 5 b1 b2 < 2 * PF 5 b1 b2) (hs : PF 5 b1 b2 * 68333265 < 10 ^ 21) : boxOK 5 b1 b2 = true := by
  have u1 : b1 ≤ 11 := by
    by_contra hc
    have k1 : PF 5 12 1 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 12 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 5 1 10 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 10 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [5, b1, b2] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [5, b1, b2] ∈ liveL4 ++ (liveL5) := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC4 [5, b1, b2] h
  exact LC5 [5, b1, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 1, 6], [6, 1, 7], [6, 1, 8], [6, 1, 9], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 2, 6], [6, 2, 7], [6, 2, 8], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 3, 5], [6, 3, 6], [6, 3, 7], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 4, 4], [6, 4, 5], [6, 4, 6], [6, 5, 1], [6, 5, 2], [6, 5, 3], [6, 5, 4], [6, 5, 5], [6, 6, 1], [6, 6, 2], [6, 6, 3], [6, 6, 4], [6, 6, 5]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL7 : List (List ℕ) :=
  [[6, 7, 1], [6, 7, 2], [6, 7, 3], [6, 7, 4], [6, 8, 1], [6, 8, 2], [6, 8, 3], [6, 9, 1], [6, 9, 2], [6, 10, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 9).map (fun b2 => [6, b1, b2]))

private def cover6 : PLift ((allB6).filter liveP = liveL6 ++ (liveL7)) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 6 b1 b2 < 2 * PF 6 b1 b2) (hs : PF 6 b1 b2 * 68333265 < 10 ^ 21) : boxOK 6 b1 b2 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 6 11 1 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 11 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 6 1 10 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 10 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [6, b1, b2] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [6, b1, b2] ∈ liveL6 ++ (liveL7) := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC6 [6, b1, b2] h
  exact LC7 [6, b1, b2] hlv

private def liveL8 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 1, 6], [7, 1, 7], [7, 1, 8], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 2, 5], [7, 2, 6], [7, 2, 7], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 3, 4], [7, 3, 5], [7, 3, 6], [7, 3, 7], [7, 4, 1], [7, 4, 2], [7, 4, 3], [7, 4, 4], [7, 4, 5], [7, 4, 6], [7, 5, 1], [7, 5, 2], [7, 5, 3], [7, 5, 4], [7, 5, 5], [7, 6, 1], [7, 6, 2], [7, 6, 3], [7, 6, 4], [7, 7, 1], [7, 7, 2], [7, 7, 3]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL9 : List (List ℕ) :=
  [[7, 8, 1], [7, 8, 2], [7, 9, 1], [7, 9, 2], [7, 10, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 8).map (fun b2 => [7, b1, b2]))

private def cover7 : PLift ((allB7).filter liveP = liveL8 ++ (liveL9)) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 7 b1 b2 < 2 * PF 7 b1 b2) (hs : PF 7 b1 b2 * 68333265 < 10 ^ 21) : boxOK 7 b1 b2 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 7 11 1 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 11 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 7 1 9 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 9 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [7, b1, b2] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [7, b1, b2] ∈ liveL8 ++ (liveL9) := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC8 [7, b1, b2] h
  exact LC9 [7, b1, b2] hlv

private def liveL10 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 1, 5], [8, 1, 6], [8, 1, 7], [8, 1, 8], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 2, 4], [8, 2, 5], [8, 2, 6], [8, 2, 7], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 3, 4], [8, 3, 5], [8, 3, 6], [8, 4, 1], [8, 4, 2], [8, 4, 3], [8, 4, 4], [8, 4, 5], [8, 5, 1], [8, 5, 2], [8, 5, 3], [8, 5, 4], [8, 6, 1], [8, 6, 2], [8, 6, 3], [8, 6, 4], [8, 7, 1], [8, 7, 2], [8, 7, 3], [8, 8, 1], [8, 8, 2], [8, 9, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 8).map (fun b2 => [8, b1, b2]))

private def cover8 : PLift ((allB8).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 8 b1 b2 < 2 * PF 8 b1 b2) (hs : PF 8 b1 b2 * 68333265 < 10 ^ 21) : boxOK 8 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 8 10 1 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 10 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 8 1 9 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 9 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [8, b1, b2] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [8, b1, b2] ∈ liveL10 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [8, b1, b2] hlv

private def liveL11 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 1, 5], [9, 1, 6], [9, 1, 7], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 2, 4], [9, 2, 5], [9, 2, 6], [9, 3, 1], [9, 3, 2], [9, 3, 3], [9, 3, 4], [9, 3, 5], [9, 3, 6], [9, 4, 1], [9, 4, 2], [9, 4, 3], [9, 4, 4], [9, 4, 5], [9, 5, 1], [9, 5, 2], [9, 5, 3], [9, 5, 4], [9, 6, 1], [9, 6, 2], [9, 6, 3], [9, 7, 1], [9, 7, 2], [9, 8, 1], [9, 8, 2], [9, 9, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, List.forall_mem_cons.mpr ⟨X351.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).map (fun b2 => [9, b1, b2]))

private def cover9 : PLift ((allB9).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 9 b1 b2 < 2 * PF 9 b1 b2) (hs : PF 9 b1 b2 * 68333265 < 10 ^ 21) : boxOK 9 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 9 10 1 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 10 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 9 1 8 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 8 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [9, b1, b2] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [9, b1, b2] ∈ liveL11 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [9, b1, b2] hlv

private def liveL12 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 1, 4], [10, 1, 5], [10, 1, 6], [10, 1, 7], [10, 2, 1], [10, 2, 2], [10, 2, 3], [10, 2, 4], [10, 2, 5], [10, 2, 6], [10, 3, 1], [10, 3, 2], [10, 3, 3], [10, 3, 4], [10, 3, 5], [10, 4, 1], [10, 4, 2], [10, 4, 3], [10, 4, 4], [10, 5, 1], [10, 5, 2], [10, 5, 3], [10, 5, 4], [10, 6, 1], [10, 6, 2], [10, 6, 3], [10, 7, 1], [10, 7, 2], [10, 8, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, List.forall_mem_cons.mpr ⟨X381.down, List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 7).map (fun b2 => [10, b1, b2]))

private def cover10 : PLift ((allB10).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 10 b1 b2 < 2 * PF 10 b1 b2) (hs : PF 10 b1 b2 * 68333265 < 10 ^ 21) : boxOK 10 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 10 9 1 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 9 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 10 1 8 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 8 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [10, b1, b2] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [10, b1, b2] ∈ liveL12 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [10, b1, b2] hlv

private def liveL13 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 1, 3], [11, 1, 4], [11, 1, 5], [11, 1, 6], [11, 2, 1], [11, 2, 2], [11, 2, 3], [11, 2, 4], [11, 2, 5], [11, 3, 1], [11, 3, 2], [11, 3, 3], [11, 3, 4], [11, 3, 5], [11, 4, 1], [11, 4, 2], [11, 4, 3], [11, 4, 4], [11, 5, 1], [11, 5, 2], [11, 5, 3], [11, 6, 1], [11, 6, 2], [11, 7, 1], [11, 8, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, List.forall_mem_cons.mpr ⟨X386.down, List.forall_mem_cons.mpr ⟨X387.down, List.forall_mem_cons.mpr ⟨X388.down, List.forall_mem_cons.mpr ⟨X389.down, List.forall_mem_cons.mpr ⟨X390.down, List.forall_mem_cons.mpr ⟨X391.down, List.forall_mem_cons.mpr ⟨X392.down, List.forall_mem_cons.mpr ⟨X393.down, List.forall_mem_cons.mpr ⟨X394.down, List.forall_mem_cons.mpr ⟨X395.down, List.forall_mem_cons.mpr ⟨X396.down, List.forall_mem_cons.mpr ⟨X397.down, List.forall_mem_cons.mpr ⟨X398.down, List.forall_mem_cons.mpr ⟨X399.down, List.forall_mem_cons.mpr ⟨X400.down, List.forall_mem_cons.mpr ⟨X401.down, List.forall_mem_cons.mpr ⟨X402.down, List.forall_mem_cons.mpr ⟨X403.down, List.forall_mem_cons.mpr ⟨X404.down, List.forall_mem_cons.mpr ⟨X405.down, List.forall_mem_cons.mpr ⟨X406.down, List.forall_mem_cons.mpr ⟨X407.down, List.forall_mem_cons.mpr ⟨X408.down, List.forall_mem_cons.mpr ⟨X409.down, List.forall_mem_cons.mpr ⟨X410.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [11, b1, b2]))

private def cover11 : PLift ((allB11).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 11 b1 b2 < 2 * PF 11 b1 b2) (hs : PF 11 b1 b2 * 68333265 < 10 ^ 21) : boxOK 11 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 11 9 1 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 9 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 11 1 7 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 7 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [11, b1, b2] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [11, b1, b2] ∈ liveL13 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [11, b1, b2] hlv

private def liveL14 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 1, 3], [12, 1, 4], [12, 1, 5], [12, 1, 6], [12, 2, 1], [12, 2, 2], [12, 2, 3], [12, 2, 4], [12, 2, 5], [12, 3, 1], [12, 3, 2], [12, 3, 3], [12, 3, 4], [12, 4, 1], [12, 4, 2], [12, 4, 3], [12, 5, 1], [12, 5, 2], [12, 5, 3], [12, 6, 1], [12, 6, 2], [12, 7, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X411.down, List.forall_mem_cons.mpr ⟨X412.down, List.forall_mem_cons.mpr ⟨X413.down, List.forall_mem_cons.mpr ⟨X414.down, List.forall_mem_cons.mpr ⟨X415.down, List.forall_mem_cons.mpr ⟨X416.down, List.forall_mem_cons.mpr ⟨X417.down, List.forall_mem_cons.mpr ⟨X418.down, List.forall_mem_cons.mpr ⟨X419.down, List.forall_mem_cons.mpr ⟨X420.down, List.forall_mem_cons.mpr ⟨X421.down, List.forall_mem_cons.mpr ⟨X422.down, List.forall_mem_cons.mpr ⟨X423.down, List.forall_mem_cons.mpr ⟨X424.down, List.forall_mem_cons.mpr ⟨X425.down, List.forall_mem_cons.mpr ⟨X426.down, List.forall_mem_cons.mpr ⟨X427.down, List.forall_mem_cons.mpr ⟨X428.down, List.forall_mem_cons.mpr ⟨X429.down, List.forall_mem_cons.mpr ⟨X430.down, List.forall_mem_cons.mpr ⟨X431.down, List.forall_mem_cons.mpr ⟨X432.down, List.forall_mem_cons.mpr ⟨X433.down, List.forall_mem_cons.mpr ⟨X434.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [12, b1, b2]))

private def cover12 : PLift ((allB12).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 12 b1 b2 < 2 * PF 12 b1 b2) (hs : PF 12 b1 b2 * 68333265 < 10 ^ 21) : boxOK 12 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 12 8 1 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 8 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 12 1 7 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 7 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [12, b1, b2] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [12, b1, b2] ∈ liveL14 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [12, b1, b2] hlv

private def liveL15 : List (List ℕ) :=
  [[13, 1, 1], [13, 1, 2], [13, 1, 3], [13, 1, 4], [13, 1, 5], [13, 2, 1], [13, 2, 2], [13, 2, 3], [13, 2, 4], [13, 2, 5], [13, 3, 1], [13, 3, 2], [13, 3, 3], [13, 3, 4], [13, 4, 1], [13, 4, 2], [13, 4, 3], [13, 5, 1], [13, 5, 2], [13, 6, 1], [13, 7, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X435.down, List.forall_mem_cons.mpr ⟨X436.down, List.forall_mem_cons.mpr ⟨X437.down, List.forall_mem_cons.mpr ⟨X438.down, List.forall_mem_cons.mpr ⟨X439.down, List.forall_mem_cons.mpr ⟨X440.down, List.forall_mem_cons.mpr ⟨X441.down, List.forall_mem_cons.mpr ⟨X442.down, List.forall_mem_cons.mpr ⟨X443.down, List.forall_mem_cons.mpr ⟨X444.down, List.forall_mem_cons.mpr ⟨X445.down, List.forall_mem_cons.mpr ⟨X446.down, List.forall_mem_cons.mpr ⟨X447.down, List.forall_mem_cons.mpr ⟨X448.down, List.forall_mem_cons.mpr ⟨X449.down, List.forall_mem_cons.mpr ⟨X450.down, List.forall_mem_cons.mpr ⟨X451.down, List.forall_mem_cons.mpr ⟨X452.down, List.forall_mem_cons.mpr ⟨X453.down, List.forall_mem_cons.mpr ⟨X454.down, List.forall_mem_cons.mpr ⟨X455.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [13, b1, b2]))

private def cover13 : PLift ((allB13).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 13 b1 b2 < 2 * PF 13 b1 b2) (hs : PF 13 b1 b2 * 68333265 < 10 ^ 21) : boxOK 13 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 13 8 1 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 8 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 13 1 6 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 6 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [13, b1, b2] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [13, b1, b2] ∈ liveL15 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [13, b1, b2] hlv

private def liveL16 : List (List ℕ) :=
  [[14, 1, 1], [14, 1, 2], [14, 1, 3], [14, 1, 4], [14, 1, 5], [14, 2, 1], [14, 2, 2], [14, 2, 3], [14, 2, 4], [14, 3, 1], [14, 3, 2], [14, 3, 3], [14, 4, 1], [14, 4, 2], [14, 5, 1], [14, 5, 2], [14, 6, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X456.down, List.forall_mem_cons.mpr ⟨X457.down, List.forall_mem_cons.mpr ⟨X458.down, List.forall_mem_cons.mpr ⟨X459.down, List.forall_mem_cons.mpr ⟨X460.down, List.forall_mem_cons.mpr ⟨X461.down, List.forall_mem_cons.mpr ⟨X462.down, List.forall_mem_cons.mpr ⟨X463.down, List.forall_mem_cons.mpr ⟨X464.down, List.forall_mem_cons.mpr ⟨X465.down, List.forall_mem_cons.mpr ⟨X466.down, List.forall_mem_cons.mpr ⟨X467.down, List.forall_mem_cons.mpr ⟨X468.down, List.forall_mem_cons.mpr ⟨X469.down, List.forall_mem_cons.mpr ⟨X470.down, List.forall_mem_cons.mpr ⟨X471.down, List.forall_mem_cons.mpr ⟨X472.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [14, b1, b2]))

private def cover14 : PLift ((allB14).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 14 b1 b2 < 2 * PF 14 b1 b2) (hs : PF 14 b1 b2 * 68333265 < 10 ^ 21) : boxOK 14 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 14 7 1 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 7 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 14 1 6 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 6 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [14, b1, b2] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [14, b1, b2] ∈ liveL16 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [14, b1, b2] hlv

private def liveL17 : List (List ℕ) :=
  [[15, 1, 1], [15, 1, 2], [15, 1, 3], [15, 1, 4], [15, 2, 1], [15, 2, 2], [15, 2, 3], [15, 2, 4], [15, 3, 1], [15, 3, 2], [15, 3, 3], [15, 4, 1], [15, 4, 2], [15, 5, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X473.down, List.forall_mem_cons.mpr ⟨X474.down, List.forall_mem_cons.mpr ⟨X475.down, List.forall_mem_cons.mpr ⟨X476.down, List.forall_mem_cons.mpr ⟨X477.down, List.forall_mem_cons.mpr ⟨X478.down, List.forall_mem_cons.mpr ⟨X479.down, List.forall_mem_cons.mpr ⟨X480.down, List.forall_mem_cons.mpr ⟨X481.down, List.forall_mem_cons.mpr ⟨X482.down, List.forall_mem_cons.mpr ⟨X483.down, List.forall_mem_cons.mpr ⟨X484.down, List.forall_mem_cons.mpr ⟨X485.down, List.forall_mem_cons.mpr ⟨X486.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [15, b1, b2]))

private def cover15 : PLift ((allB15).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 15 b1 b2 < 2 * PF 15 b1 b2) (hs : PF 15 b1 b2 * 68333265 < 10 ^ 21) : boxOK 15 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 15 6 1 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 6 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 15 1 5 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 5 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [15, b1, b2] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [15, b1, b2] ∈ liveL17 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [15, b1, b2] hlv

private def liveL18 : List (List ℕ) :=
  [[16, 1, 1], [16, 1, 2], [16, 1, 3], [16, 1, 4], [16, 2, 1], [16, 2, 2], [16, 2, 3], [16, 3, 1], [16, 3, 2], [16, 4, 1], [16, 4, 2], [16, 5, 1]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X487.down, List.forall_mem_cons.mpr ⟨X488.down, List.forall_mem_cons.mpr ⟨X489.down, List.forall_mem_cons.mpr ⟨X490.down, List.forall_mem_cons.mpr ⟨X491.down, List.forall_mem_cons.mpr ⟨X492.down, List.forall_mem_cons.mpr ⟨X493.down, List.forall_mem_cons.mpr ⟨X494.down, List.forall_mem_cons.mpr ⟨X495.down, List.forall_mem_cons.mpr ⟨X496.down, List.forall_mem_cons.mpr ⟨X497.down, List.forall_mem_cons.mpr ⟨X498.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [16, b1, b2]))

private def cover16 : PLift ((allB16).filter liveP = liveL18) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 16 b1 b2 < 2 * PF 16 b1 b2) (hs : PF 16 b1 b2 * 68333265 < 10 ^ 21) : boxOK 16 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 16 6 1 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 6 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 16 1 5 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 5 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [16, b1, b2] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [16, b1, b2] ∈ liveL18 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC18 [16, b1, b2] hlv

private def liveL19 : List (List ℕ) :=
  [[17, 1, 1], [17, 1, 2], [17, 1, 3], [17, 1, 4], [17, 2, 1], [17, 2, 2], [17, 2, 3], [17, 3, 1], [17, 3, 2], [17, 4, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X499.down, List.forall_mem_cons.mpr ⟨X500.down, List.forall_mem_cons.mpr ⟨X501.down, List.forall_mem_cons.mpr ⟨X502.down, List.forall_mem_cons.mpr ⟨X503.down, List.forall_mem_cons.mpr ⟨X504.down, List.forall_mem_cons.mpr ⟨X505.down, List.forall_mem_cons.mpr ⟨X506.down, List.forall_mem_cons.mpr ⟨X507.down, List.forall_mem_cons.mpr ⟨X508.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [17, b1, b2]))

private def cover17 : PLift ((allB17).filter liveP = liveL19) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 17 b1 b2 < 2 * PF 17 b1 b2) (hs : PF 17 b1 b2 * 68333265 < 10 ^ 21) : boxOK 17 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 17 5 1 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 5 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 17 1 5 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 5 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [17, b1, b2] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [17, b1, b2] ∈ liveL19 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC19 [17, b1, b2] hlv

private def liveL20 : List (List ℕ) :=
  [[18, 1, 1], [18, 1, 2], [18, 1, 3], [18, 2, 1], [18, 2, 2], [18, 3, 1], [18, 4, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X509.down, List.forall_mem_cons.mpr ⟨X510.down, List.forall_mem_cons.mpr ⟨X511.down, List.forall_mem_cons.mpr ⟨X512.down, List.forall_mem_cons.mpr ⟨X513.down, List.forall_mem_cons.mpr ⟨X514.down, List.forall_mem_cons.mpr ⟨X515.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [18, b1, b2]))

private def cover18 : PLift ((allB18).filter liveP = liveL20) := ⟨by decide +kernel⟩

private lemma boxv18 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 18 b1 b2 < 2 * PF 18 b1 b2) (hs : PF 18 b1 b2 * 68333265 < 10 ^ 21) : boxOK 18 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 18 5 1 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 5 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 18 1 4 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 4 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [18, b1, b2] ∈ allB18 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [18, b1, b2] ∈ liveL20 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC20 [18, b1, b2] hlv

private def liveL21 : List (List ℕ) :=
  [[19, 1, 1], [19, 1, 2], [19, 1, 3], [19, 2, 1], [19, 2, 2], [19, 3, 1]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X516.down, List.forall_mem_cons.mpr ⟨X517.down, List.forall_mem_cons.mpr ⟨X518.down, List.forall_mem_cons.mpr ⟨X519.down, List.forall_mem_cons.mpr ⟨X520.down, List.forall_mem_cons.mpr ⟨X521.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB19 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [19, b1, b2]))

private def cover19 : PLift ((allB19).filter liveP = liveL21) := ⟨by decide +kernel⟩

private lemma boxv19 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 19 b1 b2 < 2 * PF 19 b1 b2) (hs : PF 19 b1 b2 * 68333265 < 10 ^ 21) : boxOK 19 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 19 4 1 ≤ PF 19 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 4 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 19 1 4 ≤ PF 19 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 4 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [19, b1, b2] ∈ allB19 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [19, b1, b2] ∈ liveL21 := by
    rw [← cover19.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC21 [19, b1, b2] hlv

private def liveL22 : List (List ℕ) :=
  [[20, 1, 1], [20, 1, 2], [20, 2, 1], [20, 3, 1]]

private lemma LC22 : ∀ l ∈ liveL22, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X522.down, List.forall_mem_cons.mpr ⟨X523.down, List.forall_mem_cons.mpr ⟨X524.down, List.forall_mem_cons.mpr ⟨X525.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB20 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [20, b1, b2]))

private def cover20 : PLift ((allB20).filter liveP = liveL22) := ⟨by decide +kernel⟩

private lemma boxv20 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 20 b1 b2 < 2 * PF 20 b1 b2) (hs : PF 20 b1 b2 * 68333265 < 10 ^ 21) : boxOK 20 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 20 4 1 ≤ PF 20 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 4 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 1 3 ≤ PF 20 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 3 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [20, b1, b2] ∈ allB20 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [20, b1, b2] ∈ liveL22 := by
    rw [← cover20.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC22 [20, b1, b2] hlv

private def liveL23 : List (List ℕ) :=
  [[21, 1, 1], [21, 1, 2], [21, 2, 1]]

private lemma LC23 : ∀ l ∈ liveL23, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X526.down, List.forall_mem_cons.mpr ⟨X527.down, List.forall_mem_cons.mpr ⟨X528.down, fun _ h => nomatch h⟩⟩⟩

private def allB21 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [21, b1, b2]))

private def cover21 : PLift ((allB21).filter liveP = liveL23) := ⟨by decide +kernel⟩

private lemma boxv21 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 21 b1 b2 < 2 * PF 21 b1 b2) (hs : PF 21 b1 b2 * 68333265 < 10 ^ 21) : boxOK 21 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 21 3 1 ≤ PF 21 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 3 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 21 1 3 ≤ PF 21 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 1 3 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [21, b1, b2] ∈ allB21 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [21, b1, b2] ∈ liveL23 := by
    rw [← cover21.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC23 [21, b1, b2] hlv

private def liveL24 : List (List ℕ) :=
  [[22, 1, 1]]

private lemma LC24 : ∀ l ∈ liveL24, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X529.down, fun _ h => nomatch h⟩

private def allB22 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [22, b1, b2]))

private def cover22 : PLift ((allB22).filter liveP = liveL24) := ⟨by decide +kernel⟩

private lemma boxv22 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 22 b1 b2 < 2 * PF 22 b1 b2) (hs : PF 22 b1 b2 * 68333265 < 10 ^ 21) : boxOK 22 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 2 1 ≤ PF 22 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 2 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 1 2 ≤ PF 22 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 1 2 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [22, b1, b2] ∈ allB22 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [22, b1, b2] ∈ liveL24 := by
    rw [← cover22.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC24 [22, b1, b2] hlv

private def liveL25 : List (List ℕ) :=
  [[23, 1, 1]]

private lemma LC25 : ∀ l ∈ liveL25, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X530.down, fun _ h => nomatch h⟩

private def allB23 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [23, b1, b2]))

private def cover23 : PLift ((allB23).filter liveP = liveL25) := ⟨by decide +kernel⟩

private lemma boxv23 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 23 b1 b2 < 2 * PF 23 b1 b2) (hs : PF 23 b1 b2 * 68333265 < 10 ^ 21) : boxOK 23 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 23 2 1 ≤ PF 23 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 23 2 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 23 1 2 ≤ PF 23 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 23 1 2 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  have hm : [23, b1, b2] ∈ allB23 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [23, b1, b2] ∈ liveL25 := by
    rw [← cover23.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC25 [23, b1, b2] hlv

private lemma box_all {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b0 b1 b2 * 68333265 < 10 ^ 21) : boxOK b0 b1 b2 = true := by
  have u0 : b0 ≤ 23 := by
    by_contra hc
    have k1 : PF 24 1 1 ≤ PF b0 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 24 1 1 * 68333265 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 68333265 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2) (2 * PF b0 b1 b2) with hna | hab
  · interval_cases b0
    · exact boxv3 hb1 hb2 hna hs
    · exact boxv4 hb1 hb2 hna hs
    · exact boxv5 hb1 hb2 hna hs
    · exact boxv6 hb1 hb2 hna hs
    · exact boxv7 hb1 hb2 hna hs
    · exact boxv8 hb1 hb2 hna hs
    · exact boxv9 hb1 hb2 hna hs
    · exact boxv10 hb1 hb2 hna hs
    · exact boxv11 hb1 hb2 hna hs
    · exact boxv12 hb1 hb2 hna hs
    · exact boxv13 hb1 hb2 hna hs
    · exact boxv14 hb1 hb2 hna hs
    · exact boxv15 hb1 hb2 hna hs
    · exact boxv16 hb1 hb2 hna hs
    · exact boxv17 hb1 hb2 hna hs
    · exact boxv18 hb1 hb2 hna hs
    · exact boxv19 hb1 hb2 hna hs
    · exact boxv20 hb1 hb2 hna hs
    · exact boxv21 hb1 hb2 hna hs
    · exact boxv22 hb1 hb2 hna hs
    · exact boxv23 hb1 hb2 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 q e : ℕ} (h : qsOK b0 b1 b2 = true) (hq : q.Prime) (hlo : 33 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 2079 ≤ PF b0 b1 b2) : caseOK b0 b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 3434 := by
    by_contra hc
    have k1 : 3435 * RQ 3435 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 2079 * (q * RQ q) ≤ PF b0 b1 b2 * q ^ e * RQ q := by
      calc 2079 * (q * RQ q) = 2079 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 2079 * (3435 * RQ 3435) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 2079 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 33 ^ 8 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 2079 * 33 ^ 8 * RQ 33 ≤ PF b0 b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 2079 * 33 ^ 8 * RQ 33 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 33 1701 2 := List.mem_range'.mpr ⟨(q - 33) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 q e : ℕ} (h : caseOK b0 b1 b2 q e = true) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 q = false) :
    SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 3 ∨ (4 * q + 63 ≤ PF b0 b1 b2 ∧ (
    (14 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 : ℕ} (h : boxOK b0 b1 b2 = true) (hs : PF b0 b1 b2 * 68333265 < 10 ^ 21) :
    2 * PF b0 b1 b2 ≤ SF b0 b1 b2 ∨ (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (11, b2)] = true ∧ qsOK b0 b1 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 33 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 q1 = false)
    (hlt : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 35 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 37 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 39 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 41 ≤ q5 := by omega
  have hP := P0_le hb0 hb1 hb2
  have hPd := P0_dvd hb0 hb1 hb2
  have hPpos : 0 < PF b0 b1 b2 := by omega
  have s0 : PF b0 b1 b2 * 68333265 < 10 ^ 21 := by
    calc PF b0 b1 b2 * 68333265 = PF b0 b1 b2 * (33 * 35 * 37 * 39 * 41) := by norm_num
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 33 ≤ q1 ^ f1 by omega)) (show 35 ≤ q2 ^ f2 by omega)) (show 37 ≤ q3 ^ f3 by omega)) (show 39 ≤ q4 ^ f4 by omega)) (show 41 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ 5 = PF b0 b1 b2 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ 4 = PF b0 b1 b2 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 2079 * 33 ≤ PF b0 b1 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 33 ≤ q1 ^ f1 by omega)
  have M2 : 2079 * 33 * 35 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 35 ≤ q2 ^ f2 by omega)
  have M3 : 2079 * 33 * 35 * 37 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 37 ≤ q3 ^ f3 by omega)
  have M4 : 2079 * 33 * 35 * 37 * 39 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 39 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d = SF b0 b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 3 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 10988) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 74678) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 3354911) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 10988) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 74678) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 3354911) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A38

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, prem4, prem5, prem6⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A38.covB b0 b1 b2 q1 = true
  · simp only [Erdos470S210A38.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · subst hx0
      exact prem0 [(3, b0), (7, b1), (11, b2), (37, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem1 [(3, b0), (7, b1), (11, b2), (41, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem2 [(3, b0), (7, b1), (11, b2), (47, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · exact prem3 [(3, b0), (7, b1), (11, b2)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx1
      exact prem4 [(3, b0), (7, b1), (11, b2), (59, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem5 [(3, b0), (7, b1), (11, b2), (61, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · exact prem6 [(3, b0), (7, b1), (11, b2)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S210A38.covB b0 b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A38.PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A38.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A38.mainC hb0 hb1 hb2 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
