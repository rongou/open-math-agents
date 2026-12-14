import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H3_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 25. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 50, small sums other than 2, 5, 6, 9, 13, 16, 17, 46, 49 come from divisors of 4389) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 22 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A92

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

/- ### Subset sums grow along a coprime prime power (threshold 50) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 50 ≤ t → t + 50 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 9, 13, 16, 17, 46, 49]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 10 => [3, 7]
  | 11 => [11]
  | 12 => [1, 11]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 18 => [7, 11]
  | 19 => [19]
  | 20 => [1, 19]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [1, 3, 19]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | 26 => [7, 19]
  | 27 => [1, 7, 19]
  | 28 => [7, 21]
  | 29 => [1, 7, 21]
  | 30 => [11, 19]
  | 31 => [1, 11, 19]
  | 32 => [11, 21]
  | 33 => [33]
  | 34 => [1, 33]
  | 35 => [3, 11, 21]
  | 36 => [3, 33]
  | 37 => [1, 3, 33]
  | 38 => [1, 7, 11, 19]
  | 39 => [7, 11, 21]
  | 40 => [7, 33]
  | 41 => [1, 7, 33]
  | 42 => [3, 7, 11, 21]
  | 43 => [3, 7, 33]
  | 44 => [11, 33]
  | 45 => [1, 11, 33]
  | 47 => [3, 11, 33]
  | 48 => [1, 3, 11, 33]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 9 => 1
  | 13 => 1
  | 16 => 1
  | 17 => 2
  | 46 => 1
  | 49 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 50 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 4389 % x = 0 ∧ x < 4389 := by decide

private lemma shift_ok : ∀ b, b < 50 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 4389 ∣ B) (hB : 4389 ≤ B) (hb : b < 50) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 4389 ≤ A) (hP0 : 4389 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 99 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 50 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 50) q
  have hml := Nat.mod_lt (t - 50) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 50 ≤ a ∧ a ≤ 3 * q + 49 ∧
      (b < 50 → bad b = false) ∧ q * b + 50 ≤ t := by
    by_cases hbad : (t - 50) / q < 50 ∧ bad ((t - 50) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 50) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 50) / q) ≤ q * ((t - 50) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 50) / q - shf ((t - 50) / q)) =
          q * ((t - 50) / q) - q * shf ((t - 50) / q) := Nat.mul_sub _ _ _
      exact ⟨50 + (t - 50) % q + q * shf ((t - 50) / q), (t - 50) / q - shf ((t - 50) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨50 + (t - 50) % q, (t - 50) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 50) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 50 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 50 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 4389 ≤ A) (hP0 : 4389 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 99 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1749/1000 -/

private lemma grow' {A q : ℕ} (hA : 4389 ≤ A) (hP0 : 4389 ∣ A) (hP : PP A)
    (hr : 1749 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q)
    (h1 : 3 * q + 99 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1749 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1749 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 25 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 4389 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1749 * A) = 1749 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1749 * (A * q ^ e) = (1749 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 4389 ≤ A) (hP0 : 4389 ∣ A) (hP : PP A)
    (hr : 1749 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q) (hs : 5 * q + 133 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1749 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 133 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 133 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 4389 ≤ A) (hP0 : 4389 ∣ A) (hP : PP A)
    (hr0 : 1749 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 33 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 22 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 22 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 99 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 4389 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 4389 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 50 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 100) ||
    containedB [(50, S - P - 50)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1749 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1749 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  decide (2 * den ≤ num) || (decide (22 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 99 + A ≤ S) &&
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
      PP A ∧ 1749 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 4389 ≤ A → 4389 ∣ A → 33 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 22 ≤ g → holesOK g = true →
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
    3 * r + 99 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 4389 ≤ A) (hP0 : 4389 ∣ A) (hP : PP A)
    (hr0 : 1749 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 25 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 4389 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 4389 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 50 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 4389 ≤ A → 4389 ∣ A → 25 ≤ lo → 33 ≤ lo + 2 * k →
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
    have hAq : 4389 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 7^e * 11^e * 19^e times 5 further primes, the first at least 25. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 19 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 19 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 11 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 4389 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (4389 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 4389 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (4389 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 _q : ℕ) : Bool :=
  false

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  decide (SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3) ||
  (decide (5 * q + 133 ≤ PF b1 b2 b3) && (
  (decide (22 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)))

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 8).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 25 1467

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 20025225 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (19, b3)] && qsOK b1 b2 b3)

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (19, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (hk : 5 * q + 133 ≤ PF b1 b2 b3) (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 1 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 1 1 1 25 891 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 1 1 1 1807 576 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 1 = true) := ⟨box_of XB1.down (qs_split 25 891 576 QS2.down QS3.down)⟩

private def XB4 : PLift (baseB 1 1 2 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 1 1 2 25 892 = true) := ⟨by decide +kernel⟩
private def QS6 : PLift (qsR 1 1 2 1809 575 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 2 = true) := ⟨box_of XB4.down (qs_split 25 892 575 QS5.down QS6.down)⟩

private def XB7 : PLift (baseB 1 1 3 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 1 1 3 25 927 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 1 1 3 1879 540 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 1 3 = true) := ⟨box_of XB7.down (qs_split 25 927 540 QS8.down QS9.down)⟩

private def XB10 : PLift (baseB 1 1 4 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 1 1 4 25 951 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 1 1 4 1927 516 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 1 4 = true) := ⟨box_of XB10.down (qs_split 25 951 516 QS11.down QS12.down)⟩

private def XB13 : PLift (baseB 1 1 5 = true) := ⟨by decide +kernel⟩
private def QS14 : PLift (qsR 1 1 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 1 1 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 1 1 5 = true) := ⟨box_of XB13.down (qs_split 25 1000 467 QS14.down QS15.down)⟩

private def XB16 : PLift (baseB 1 1 6 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 1 1 6 25 978 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 1 1 6 1981 489 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 1 1 6 = true) := ⟨box_of XB16.down (qs_split 25 978 489 QS17.down QS18.down)⟩

private def XB19 : PLift (baseB 1 1 7 = true) := ⟨by decide +kernel⟩
private def QS20 : PLift (qsR 1 1 7 25 988 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 1 1 7 2001 479 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 1 1 7 = true) := ⟨box_of XB19.down (qs_split 25 988 479 QS20.down QS21.down)⟩

private def XB22 : PLift (baseB 1 1 8 = true) := ⟨by decide +kernel⟩
private def QS23 : PLift (qsR 1 1 8 25 996 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 1 1 8 2017 471 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 1 1 8 = true) := ⟨box_of XB22.down (qs_split 25 996 471 QS23.down QS24.down)⟩

private def XB25 : PLift (baseB 1 2 1 = true) := ⟨by decide +kernel⟩
private def QS26 : PLift (qsR 1 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS27 : PLift (qsR 1 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 1 2 1 = true) := ⟨box_of XB25.down (qs_split 25 1000 467 QS26.down QS27.down)⟩

private def XB28 : PLift (baseB 1 2 2 = true) := ⟨by decide +kernel⟩
private def QS29 : PLift (qsR 1 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS30 : PLift (qsR 1 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 1 2 2 = true) := ⟨box_of XB28.down (qs_split 25 1000 467 QS29.down QS30.down)⟩

private def XB31 : PLift (baseB 1 2 3 = true) := ⟨by decide +kernel⟩
private def QS32 : PLift (qsR 1 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS33 : PLift (qsR 1 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 1 2 3 = true) := ⟨box_of XB31.down (qs_split 25 1000 467 QS32.down QS33.down)⟩

private def XB34 : PLift (baseB 1 2 4 = true) := ⟨by decide +kernel⟩
private def QS35 : PLift (qsR 1 2 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS36 : PLift (qsR 1 2 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 1 2 4 = true) := ⟨box_of XB34.down (qs_split 25 1000 467 QS35.down QS36.down)⟩

private def XB37 : PLift (baseB 1 2 5 = true) := ⟨by decide +kernel⟩
private def QS38 : PLift (qsR 1 2 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS39 : PLift (qsR 1 2 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 1 2 5 = true) := ⟨box_of XB37.down (qs_split 25 1000 467 QS38.down QS39.down)⟩

private def XB40 : PLift (baseB 1 2 6 = true) := ⟨by decide +kernel⟩
private def QS41 : PLift (qsR 1 2 6 25 1000 = true) := ⟨by decide +kernel⟩
private def QS42 : PLift (qsR 1 2 6 2025 467 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 1 2 6 = true) := ⟨box_of XB40.down (qs_split 25 1000 467 QS41.down QS42.down)⟩

private def XB43 : PLift (baseB 1 2 7 = true) := ⟨by decide +kernel⟩
private def QS44 : PLift (qsR 1 2 7 25 1000 = true) := ⟨by decide +kernel⟩
private def QS45 : PLift (qsR 1 2 7 2025 467 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 1 2 7 = true) := ⟨box_of XB43.down (qs_split 25 1000 467 QS44.down QS45.down)⟩

private def XB46 : PLift (baseB 1 2 8 = true) := ⟨by decide +kernel⟩
private def QS47 : PLift (qsR 1 2 8 25 1000 = true) := ⟨by decide +kernel⟩
private def QS48 : PLift (qsR 1 2 8 2025 467 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 1 2 8 = true) := ⟨box_of XB46.down (qs_split 25 1000 467 QS47.down QS48.down)⟩

private def XB49 : PLift (baseB 1 3 1 = true) := ⟨by decide +kernel⟩
private def QS50 : PLift (qsR 1 3 1 25 856 = true) := ⟨by decide +kernel⟩
private def QS51 : PLift (qsR 1 3 1 1737 611 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 1 3 1 = true) := ⟨box_of XB49.down (qs_split 25 856 611 QS50.down QS51.down)⟩

private def XB52 : PLift (baseB 1 3 2 = true) := ⟨by decide +kernel⟩
private def QS53 : PLift (qsR 1 3 2 25 858 = true) := ⟨by decide +kernel⟩
private def QS54 : PLift (qsR 1 3 2 1741 609 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 1 3 2 = true) := ⟨box_of XB52.down (qs_split 25 858 609 QS53.down QS54.down)⟩

private def XB55 : PLift (baseB 1 3 3 = true) := ⟨by decide +kernel⟩
private def QS56 : PLift (qsR 1 3 3 25 899 = true) := ⟨by decide +kernel⟩
private def QS57 : PLift (qsR 1 3 3 1823 568 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 1 3 3 = true) := ⟨box_of XB55.down (qs_split 25 899 568 QS56.down QS57.down)⟩

private def XB58 : PLift (baseB 1 3 4 = true) := ⟨by decide +kernel⟩
private def QS59 : PLift (qsR 1 3 4 25 939 = true) := ⟨by decide +kernel⟩
private def QS60 : PLift (qsR 1 3 4 1903 528 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 1 3 4 = true) := ⟨box_of XB58.down (qs_split 25 939 528 QS59.down QS60.down)⟩

private def XB61 : PLift (baseB 1 3 5 = true) := ⟨by decide +kernel⟩
private def QS62 : PLift (qsR 1 3 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS63 : PLift (qsR 1 3 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 1 3 5 = true) := ⟨box_of XB61.down (qs_split 25 1000 467 QS62.down QS63.down)⟩

private def XB64 : PLift (baseB 1 3 6 = true) := ⟨by decide +kernel⟩
private def QS65 : PLift (qsR 1 3 6 25 993 = true) := ⟨by decide +kernel⟩
private def QS66 : PLift (qsR 1 3 6 2011 474 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 1 3 6 = true) := ⟨box_of XB64.down (qs_split 25 993 474 QS65.down QS66.down)⟩

private def XB67 : PLift (baseB 1 3 7 = true) := ⟨by decide +kernel⟩
private def QS68 : PLift (qsR 1 3 7 25 999 = true) := ⟨by decide +kernel⟩
private def QS69 : PLift (qsR 1 3 7 2023 468 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 1 3 7 = true) := ⟨box_of XB67.down (qs_split 25 999 468 QS68.down QS69.down)⟩

private def XB70 : PLift (baseB 1 4 1 = true) := ⟨by decide +kernel⟩
private def QS71 : PLift (qsR 1 4 1 25 879 = true) := ⟨by decide +kernel⟩
private def QS72 : PLift (qsR 1 4 1 1783 588 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 1 4 1 = true) := ⟨box_of XB70.down (qs_split 25 879 588 QS71.down QS72.down)⟩

private def XB73 : PLift (baseB 1 4 2 = true) := ⟨by decide +kernel⟩
private def QS74 : PLift (qsR 1 4 2 25 884 = true) := ⟨by decide +kernel⟩
private def QS75 : PLift (qsR 1 4 2 1793 583 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 1 4 2 = true) := ⟨box_of XB73.down (qs_split 25 884 583 QS74.down QS75.down)⟩

private def XB76 : PLift (baseB 1 4 3 = true) := ⟨by decide +kernel⟩
private def QS77 : PLift (qsR 1 4 3 25 938 = true) := ⟨by decide +kernel⟩
private def QS78 : PLift (qsR 1 4 3 1901 529 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 1 4 3 = true) := ⟨box_of XB76.down (qs_split 25 938 529 QS77.down QS78.down)⟩

private def XB79 : PLift (baseB 1 4 4 = true) := ⟨by decide +kernel⟩
private def QS80 : PLift (qsR 1 4 4 25 974 = true) := ⟨by decide +kernel⟩
private def QS81 : PLift (qsR 1 4 4 1973 493 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 1 4 4 = true) := ⟨box_of XB79.down (qs_split 25 974 493 QS80.down QS81.down)⟩

private def XB82 : PLift (baseB 1 4 5 = true) := ⟨by decide +kernel⟩
private def QS83 : PLift (qsR 1 4 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS84 : PLift (qsR 1 4 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 1 4 5 = true) := ⟨box_of XB82.down (qs_split 25 1000 467 QS83.down QS84.down)⟩

private def XB85 : PLift (baseB 1 4 6 = true) := ⟨by decide +kernel⟩
private def QS86 : PLift (qsR 1 4 6 25 996 = true) := ⟨by decide +kernel⟩
private def QS87 : PLift (qsR 1 4 6 2017 471 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 1 4 6 = true) := ⟨box_of XB85.down (qs_split 25 996 471 QS86.down QS87.down)⟩

private def XB88 : PLift (baseB 1 5 1 = true) := ⟨by decide +kernel⟩
private def QS89 : PLift (qsR 1 5 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS90 : PLift (qsR 1 5 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 1 5 1 = true) := ⟨box_of XB88.down (qs_split 25 1000 467 QS89.down QS90.down)⟩

private def XB91 : PLift (baseB 1 5 2 = true) := ⟨by decide +kernel⟩
private def QS92 : PLift (qsR 1 5 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS93 : PLift (qsR 1 5 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 1 5 2 = true) := ⟨box_of XB91.down (qs_split 25 1000 467 QS92.down QS93.down)⟩

private def XB94 : PLift (baseB 1 5 3 = true) := ⟨by decide +kernel⟩
private def QS95 : PLift (qsR 1 5 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS96 : PLift (qsR 1 5 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 1 5 3 = true) := ⟨box_of XB94.down (qs_split 25 1000 467 QS95.down QS96.down)⟩

private def XB97 : PLift (baseB 1 5 4 = true) := ⟨by decide +kernel⟩
private def QS98 : PLift (qsR 1 5 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS99 : PLift (qsR 1 5 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 1 5 4 = true) := ⟨box_of XB97.down (qs_split 25 1000 467 QS98.down QS99.down)⟩

private def XB100 : PLift (baseB 1 5 5 = true) := ⟨by decide +kernel⟩
private def QS101 : PLift (qsR 1 5 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS102 : PLift (qsR 1 5 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 1 5 5 = true) := ⟨box_of XB100.down (qs_split 25 1000 467 QS101.down QS102.down)⟩

private def XB103 : PLift (baseB 1 6 1 = true) := ⟨by decide +kernel⟩
private def QS104 : PLift (qsR 1 6 1 25 958 = true) := ⟨by decide +kernel⟩
private def QS105 : PLift (qsR 1 6 1 1941 509 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 1 6 1 = true) := ⟨box_of XB103.down (qs_split 25 958 509 QS104.down QS105.down)⟩

private def XB106 : PLift (baseB 1 6 2 = true) := ⟨by decide +kernel⟩
private def QS107 : PLift (qsR 1 6 2 25 968 = true) := ⟨by decide +kernel⟩
private def QS108 : PLift (qsR 1 6 2 1961 499 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 1 6 2 = true) := ⟨box_of XB106.down (qs_split 25 968 499 QS107.down QS108.down)⟩

private def XB109 : PLift (baseB 1 6 3 = true) := ⟨by decide +kernel⟩
private def QS110 : PLift (qsR 1 6 3 25 981 = true) := ⟨by decide +kernel⟩
private def QS111 : PLift (qsR 1 6 3 1987 486 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 1 6 3 = true) := ⟨box_of XB109.down (qs_split 25 981 486 QS110.down QS111.down)⟩

private def XB112 : PLift (baseB 1 6 4 = true) := ⟨by decide +kernel⟩
private def QS113 : PLift (qsR 1 6 4 25 993 = true) := ⟨by decide +kernel⟩
private def QS114 : PLift (qsR 1 6 4 2011 474 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 1 6 4 = true) := ⟨box_of XB112.down (qs_split 25 993 474 QS113.down QS114.down)⟩

private def XB115 : PLift (baseB 1 7 1 = true) := ⟨by decide +kernel⟩
private def QS116 : PLift (qsR 1 7 1 25 963 = true) := ⟨by decide +kernel⟩
private def QS117 : PLift (qsR 1 7 1 1951 504 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 1 7 1 = true) := ⟨box_of XB115.down (qs_split 25 963 504 QS116.down QS117.down)⟩

private def XB118 : PLift (baseB 1 7 2 = true) := ⟨by decide +kernel⟩
private def QS119 : PLift (qsR 1 7 2 25 975 = true) := ⟨by decide +kernel⟩
private def QS120 : PLift (qsR 1 7 2 1975 492 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 1 7 2 = true) := ⟨box_of XB118.down (qs_split 25 975 492 QS119.down QS120.down)⟩

private def XB121 : PLift (baseB 1 7 3 = true) := ⟨by decide +kernel⟩
private def QS122 : PLift (qsR 1 7 3 25 993 = true) := ⟨by decide +kernel⟩
private def QS123 : PLift (qsR 1 7 3 2011 474 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 1 7 3 = true) := ⟨box_of XB121.down (qs_split 25 993 474 QS122.down QS123.down)⟩

private def XB124 : PLift (baseB 1 8 1 = true) := ⟨by decide +kernel⟩
private def QS125 : PLift (qsR 1 8 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS126 : PLift (qsR 1 8 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 1 8 1 = true) := ⟨box_of XB124.down (qs_split 25 1000 467 QS125.down QS126.down)⟩

private def XB127 : PLift (baseB 1 8 2 = true) := ⟨by decide +kernel⟩
private def QS128 : PLift (qsR 1 8 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS129 : PLift (qsR 1 8 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 1 8 2 = true) := ⟨box_of XB127.down (qs_split 25 1000 467 QS128.down QS129.down)⟩

private def XB130 : PLift (baseB 1 8 3 = true) := ⟨by decide +kernel⟩
private def QS131 : PLift (qsR 1 8 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS132 : PLift (qsR 1 8 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 1 8 3 = true) := ⟨box_of XB130.down (qs_split 25 1000 467 QS131.down QS132.down)⟩

private def XB133 : PLift (baseB 1 9 1 = true) := ⟨by decide +kernel⟩
private def QS134 : PLift (qsR 1 9 1 25 994 = true) := ⟨by decide +kernel⟩
private def QS135 : PLift (qsR 1 9 1 2013 473 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 1 9 1 = true) := ⟨box_of XB133.down (qs_split 25 994 473 QS134.down QS135.down)⟩

private def XB136 : PLift (baseB 1 9 2 = true) := ⟨by decide +kernel⟩
private def QS137 : PLift (qsR 1 9 2 25 997 = true) := ⟨by decide +kernel⟩
private def QS138 : PLift (qsR 1 9 2 2019 470 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 1 9 2 = true) := ⟨box_of XB136.down (qs_split 25 997 470 QS137.down QS138.down)⟩

private def XB139 : PLift (baseB 1 10 1 = true) := ⟨by decide +kernel⟩
private def QS140 : PLift (qsR 1 10 1 25 995 = true) := ⟨by decide +kernel⟩
private def QS141 : PLift (qsR 1 10 1 2015 472 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 1 10 1 = true) := ⟨box_of XB139.down (qs_split 25 995 472 QS140.down QS141.down)⟩

private def XB142 : PLift (baseB 2 1 1 = true) := ⟨by decide +kernel⟩
private def QS143 : PLift (qsR 2 1 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS144 : PLift (qsR 2 1 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 2 1 1 = true) := ⟨box_of XB142.down (qs_split 25 1000 467 QS143.down QS144.down)⟩

private def XB145 : PLift (baseB 2 1 2 = true) := ⟨by decide +kernel⟩
private def QS146 : PLift (qsR 2 1 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS147 : PLift (qsR 2 1 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB145.down (qs_split 25 1000 467 QS146.down QS147.down)⟩

private def XB148 : PLift (baseB 2 1 3 = true) := ⟨by decide +kernel⟩
private def QS149 : PLift (qsR 2 1 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS150 : PLift (qsR 2 1 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 2 1 3 = true) := ⟨box_of XB148.down (qs_split 25 1000 467 QS149.down QS150.down)⟩

private def XB151 : PLift (baseB 2 1 4 = true) := ⟨by decide +kernel⟩
private def QS152 : PLift (qsR 2 1 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS153 : PLift (qsR 2 1 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 2 1 4 = true) := ⟨box_of XB151.down (qs_split 25 1000 467 QS152.down QS153.down)⟩

private def XB154 : PLift (baseB 2 1 5 = true) := ⟨by decide +kernel⟩
private def QS155 : PLift (qsR 2 1 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS156 : PLift (qsR 2 1 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 2 1 5 = true) := ⟨box_of XB154.down (qs_split 25 1000 467 QS155.down QS156.down)⟩

private def XB157 : PLift (baseB 2 1 6 = true) := ⟨by decide +kernel⟩
private def QS158 : PLift (qsR 2 1 6 25 1000 = true) := ⟨by decide +kernel⟩
private def QS159 : PLift (qsR 2 1 6 2025 467 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 2 1 6 = true) := ⟨box_of XB157.down (qs_split 25 1000 467 QS158.down QS159.down)⟩

private def XB160 : PLift (baseB 2 1 7 = true) := ⟨by decide +kernel⟩
private def QS161 : PLift (qsR 2 1 7 25 1000 = true) := ⟨by decide +kernel⟩
private def QS162 : PLift (qsR 2 1 7 2025 467 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 2 1 7 = true) := ⟨box_of XB160.down (qs_split 25 1000 467 QS161.down QS162.down)⟩

private def XB163 : PLift (baseB 2 1 8 = true) := ⟨by decide +kernel⟩
private def QS164 : PLift (qsR 2 1 8 25 1000 = true) := ⟨by decide +kernel⟩
private def QS165 : PLift (qsR 2 1 8 2025 467 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 2 1 8 = true) := ⟨box_of XB163.down (qs_split 25 1000 467 QS164.down QS165.down)⟩

private def XB166 : PLift (baseB 2 2 1 = true) := ⟨by decide +kernel⟩
private def QS167 : PLift (qsR 2 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS168 : PLift (qsR 2 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 2 2 1 = true) := ⟨box_of XB166.down (qs_split 25 1000 467 QS167.down QS168.down)⟩

private def XB169 : PLift (baseB 2 2 2 = true) := ⟨by decide +kernel⟩
private def QS170 : PLift (qsR 2 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS171 : PLift (qsR 2 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 2 2 2 = true) := ⟨box_of XB169.down (qs_split 25 1000 467 QS170.down QS171.down)⟩

private def XB172 : PLift (baseB 2 2 3 = true) := ⟨by decide +kernel⟩
private def QS173 : PLift (qsR 2 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS174 : PLift (qsR 2 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 2 2 3 = true) := ⟨box_of XB172.down (qs_split 25 1000 467 QS173.down QS174.down)⟩

private def XB175 : PLift (baseB 2 2 4 = true) := ⟨by decide +kernel⟩
private def QS176 : PLift (qsR 2 2 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS177 : PLift (qsR 2 2 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 2 2 4 = true) := ⟨box_of XB175.down (qs_split 25 1000 467 QS176.down QS177.down)⟩

private def XB178 : PLift (baseB 2 2 5 = true) := ⟨by decide +kernel⟩
private def QS179 : PLift (qsR 2 2 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS180 : PLift (qsR 2 2 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 2 2 5 = true) := ⟨box_of XB178.down (qs_split 25 1000 467 QS179.down QS180.down)⟩

private def XB181 : PLift (baseB 2 2 6 = true) := ⟨by decide +kernel⟩
private def QS182 : PLift (qsR 2 2 6 25 1000 = true) := ⟨by decide +kernel⟩
private def QS183 : PLift (qsR 2 2 6 2025 467 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 2 2 6 = true) := ⟨box_of XB181.down (qs_split 25 1000 467 QS182.down QS183.down)⟩

private def XB184 : PLift (baseB 2 2 7 = true) := ⟨by decide +kernel⟩
private def QS185 : PLift (qsR 2 2 7 25 1000 = true) := ⟨by decide +kernel⟩
private def QS186 : PLift (qsR 2 2 7 2025 467 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 2 2 7 = true) := ⟨box_of XB184.down (qs_split 25 1000 467 QS185.down QS186.down)⟩

private def XB187 : PLift (baseB 2 3 1 = true) := ⟨by decide +kernel⟩
private def QS188 : PLift (qsR 2 3 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS189 : PLift (qsR 2 3 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 2 3 1 = true) := ⟨box_of XB187.down (qs_split 25 1000 467 QS188.down QS189.down)⟩

private def XB190 : PLift (baseB 2 3 2 = true) := ⟨by decide +kernel⟩
private def QS191 : PLift (qsR 2 3 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS192 : PLift (qsR 2 3 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 2 3 2 = true) := ⟨box_of XB190.down (qs_split 25 1000 467 QS191.down QS192.down)⟩

private def XB193 : PLift (baseB 2 3 3 = true) := ⟨by decide +kernel⟩
private def QS194 : PLift (qsR 2 3 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS195 : PLift (qsR 2 3 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 2 3 3 = true) := ⟨box_of XB193.down (qs_split 25 1000 467 QS194.down QS195.down)⟩

private def XB196 : PLift (baseB 2 3 4 = true) := ⟨by decide +kernel⟩
private def QS197 : PLift (qsR 2 3 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS198 : PLift (qsR 2 3 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 2 3 4 = true) := ⟨box_of XB196.down (qs_split 25 1000 467 QS197.down QS198.down)⟩

private def XB199 : PLift (baseB 2 3 5 = true) := ⟨by decide +kernel⟩
private def QS200 : PLift (qsR 2 3 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS201 : PLift (qsR 2 3 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 2 3 5 = true) := ⟨box_of XB199.down (qs_split 25 1000 467 QS200.down QS201.down)⟩

private def XB202 : PLift (baseB 2 3 6 = true) := ⟨by decide +kernel⟩
private def QS203 : PLift (qsR 2 3 6 25 1000 = true) := ⟨by decide +kernel⟩
private def QS204 : PLift (qsR 2 3 6 2025 467 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 2 3 6 = true) := ⟨box_of XB202.down (qs_split 25 1000 467 QS203.down QS204.down)⟩

private def XB205 : PLift (baseB 2 4 1 = true) := ⟨by decide +kernel⟩
private def QS206 : PLift (qsR 2 4 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS207 : PLift (qsR 2 4 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 2 4 1 = true) := ⟨box_of XB205.down (qs_split 25 1000 467 QS206.down QS207.down)⟩

private def XB208 : PLift (baseB 2 4 2 = true) := ⟨by decide +kernel⟩
private def QS209 : PLift (qsR 2 4 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS210 : PLift (qsR 2 4 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 2 4 2 = true) := ⟨box_of XB208.down (qs_split 25 1000 467 QS209.down QS210.down)⟩

private def XB211 : PLift (baseB 2 4 3 = true) := ⟨by decide +kernel⟩
private def QS212 : PLift (qsR 2 4 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS213 : PLift (qsR 2 4 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 2 4 3 = true) := ⟨box_of XB211.down (qs_split 25 1000 467 QS212.down QS213.down)⟩

private def XB214 : PLift (baseB 2 4 4 = true) := ⟨by decide +kernel⟩
private def QS215 : PLift (qsR 2 4 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS216 : PLift (qsR 2 4 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 2 4 4 = true) := ⟨box_of XB214.down (qs_split 25 1000 467 QS215.down QS216.down)⟩

private def XB217 : PLift (baseB 2 4 5 = true) := ⟨by decide +kernel⟩
private def QS218 : PLift (qsR 2 4 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS219 : PLift (qsR 2 4 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 2 4 5 = true) := ⟨box_of XB217.down (qs_split 25 1000 467 QS218.down QS219.down)⟩

private def XB220 : PLift (baseB 2 5 1 = true) := ⟨by decide +kernel⟩
private def QS221 : PLift (qsR 2 5 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS222 : PLift (qsR 2 5 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 2 5 1 = true) := ⟨box_of XB220.down (qs_split 25 1000 467 QS221.down QS222.down)⟩

private def XB223 : PLift (baseB 2 5 2 = true) := ⟨by decide +kernel⟩
private def QS224 : PLift (qsR 2 5 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS225 : PLift (qsR 2 5 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 2 5 2 = true) := ⟨box_of XB223.down (qs_split 25 1000 467 QS224.down QS225.down)⟩

private def XB226 : PLift (baseB 2 5 3 = true) := ⟨by decide +kernel⟩
private def QS227 : PLift (qsR 2 5 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS228 : PLift (qsR 2 5 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 2 5 3 = true) := ⟨box_of XB226.down (qs_split 25 1000 467 QS227.down QS228.down)⟩

private def XB229 : PLift (baseB 2 5 4 = true) := ⟨by decide +kernel⟩
private def QS230 : PLift (qsR 2 5 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS231 : PLift (qsR 2 5 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 2 5 4 = true) := ⟨box_of XB229.down (qs_split 25 1000 467 QS230.down QS231.down)⟩

private def XB232 : PLift (baseB 2 6 1 = true) := ⟨by decide +kernel⟩
private def QS233 : PLift (qsR 2 6 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS234 : PLift (qsR 2 6 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 2 6 1 = true) := ⟨box_of XB232.down (qs_split 25 1000 467 QS233.down QS234.down)⟩

private def XB235 : PLift (baseB 2 6 2 = true) := ⟨by decide +kernel⟩
private def QS236 : PLift (qsR 2 6 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS237 : PLift (qsR 2 6 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 2 6 2 = true) := ⟨box_of XB235.down (qs_split 25 1000 467 QS236.down QS237.down)⟩

private def XB238 : PLift (baseB 2 6 3 = true) := ⟨by decide +kernel⟩
private def QS239 : PLift (qsR 2 6 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS240 : PLift (qsR 2 6 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 2 6 3 = true) := ⟨box_of XB238.down (qs_split 25 1000 467 QS239.down QS240.down)⟩

private def XB241 : PLift (baseB 2 6 4 = true) := ⟨by decide +kernel⟩
private def QS242 : PLift (qsR 2 6 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS243 : PLift (qsR 2 6 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 2 6 4 = true) := ⟨box_of XB241.down (qs_split 25 1000 467 QS242.down QS243.down)⟩

private def XB244 : PLift (baseB 2 7 1 = true) := ⟨by decide +kernel⟩
private def QS245 : PLift (qsR 2 7 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS246 : PLift (qsR 2 7 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 2 7 1 = true) := ⟨box_of XB244.down (qs_split 25 1000 467 QS245.down QS246.down)⟩

private def XB247 : PLift (baseB 2 7 2 = true) := ⟨by decide +kernel⟩
private def QS248 : PLift (qsR 2 7 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS249 : PLift (qsR 2 7 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 2 7 2 = true) := ⟨box_of XB247.down (qs_split 25 1000 467 QS248.down QS249.down)⟩

private def XB250 : PLift (baseB 2 7 3 = true) := ⟨by decide +kernel⟩
private def QS251 : PLift (qsR 2 7 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS252 : PLift (qsR 2 7 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 2 7 3 = true) := ⟨box_of XB250.down (qs_split 25 1000 467 QS251.down QS252.down)⟩

private def XB253 : PLift (baseB 2 8 1 = true) := ⟨by decide +kernel⟩
private def QS254 : PLift (qsR 2 8 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS255 : PLift (qsR 2 8 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 2 8 1 = true) := ⟨box_of XB253.down (qs_split 25 1000 467 QS254.down QS255.down)⟩

private def XB256 : PLift (baseB 2 8 2 = true) := ⟨by decide +kernel⟩
private def QS257 : PLift (qsR 2 8 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS258 : PLift (qsR 2 8 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 2 8 2 = true) := ⟨box_of XB256.down (qs_split 25 1000 467 QS257.down QS258.down)⟩

private def XB259 : PLift (baseB 2 9 1 = true) := ⟨by decide +kernel⟩
private def QS260 : PLift (qsR 2 9 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS261 : PLift (qsR 2 9 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 2 9 1 = true) := ⟨box_of XB259.down (qs_split 25 1000 467 QS260.down QS261.down)⟩

private def XB262 : PLift (baseB 3 1 1 = true) := ⟨by decide +kernel⟩
private def QS263 : PLift (qsR 3 1 1 25 256 = true) := ⟨by decide +kernel⟩
private def QS264 : PLift (qsR 3 1 1 537 1000 = true) := ⟨by decide +kernel⟩
private def QS265 : PLift (qsR 3 1 1 2537 211 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 3 1 1 = true) := ⟨box_of XB262.down (qs_split 25 256 1211 QS263.down (qs_split 537 1000 211 QS264.down QS265.down))⟩

private def XB266 : PLift (baseB 3 1 2 = true) := ⟨by decide +kernel⟩
private def QS267 : PLift (qsR 3 1 2 25 324 = true) := ⟨by decide +kernel⟩
private def QS268 : PLift (qsR 3 1 2 673 1000 = true) := ⟨by decide +kernel⟩
private def QS269 : PLift (qsR 3 1 2 2673 143 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB266.down (qs_split 25 324 1143 QS267.down (qs_split 673 1000 143 QS268.down QS269.down))⟩

private def XB270 : PLift (baseB 3 1 3 = true) := ⟨by decide +kernel⟩
private def QS271 : PLift (qsR 3 1 3 25 544 = true) := ⟨by decide +kernel⟩
private def QS272 : PLift (qsR 3 1 3 1113 923 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 3 1 3 = true) := ⟨box_of XB270.down (qs_split 25 544 923 QS271.down QS272.down)⟩

private def XB273 : PLift (baseB 3 1 4 = true) := ⟨by decide +kernel⟩
private def QS274 : PLift (qsR 3 1 4 25 739 = true) := ⟨by decide +kernel⟩
private def QS275 : PLift (qsR 3 1 4 1503 728 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 3 1 4 = true) := ⟨box_of XB273.down (qs_split 25 739 728 QS274.down QS275.down)⟩

private def XB276 : PLift (baseB 3 1 5 = true) := ⟨by decide +kernel⟩
private def QS277 : PLift (qsR 3 1 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS278 : PLift (qsR 3 1 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 3 1 5 = true) := ⟨box_of XB276.down (qs_split 25 1000 467 QS277.down QS278.down)⟩

private def XB279 : PLift (baseB 3 1 6 = true) := ⟨by decide +kernel⟩
private def QS280 : PLift (qsR 3 1 6 25 976 = true) := ⟨by decide +kernel⟩
private def QS281 : PLift (qsR 3 1 6 1977 491 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 3 1 6 = true) := ⟨box_of XB279.down (qs_split 25 976 491 QS280.down QS281.down)⟩

private def XB282 : PLift (baseB 3 1 7 = true) := ⟨by decide +kernel⟩
private def QS283 : PLift (qsR 3 1 7 25 994 = true) := ⟨by decide +kernel⟩
private def QS284 : PLift (qsR 3 1 7 2013 473 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 3 1 7 = true) := ⟨box_of XB282.down (qs_split 25 994 473 QS283.down QS284.down)⟩

private def XB285 : PLift (baseB 3 2 1 = true) := ⟨by decide +kernel⟩
private def QS286 : PLift (qsR 3 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS287 : PLift (qsR 3 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 3 2 1 = true) := ⟨box_of XB285.down (qs_split 25 1000 467 QS286.down QS287.down)⟩

private def XB288 : PLift (baseB 3 2 2 = true) := ⟨by decide +kernel⟩
private def QS289 : PLift (qsR 3 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS290 : PLift (qsR 3 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB288.down (qs_split 25 1000 467 QS289.down QS290.down)⟩

private def XB291 : PLift (baseB 3 2 3 = true) := ⟨by decide +kernel⟩
private def QS292 : PLift (qsR 3 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS293 : PLift (qsR 3 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 3 2 3 = true) := ⟨box_of XB291.down (qs_split 25 1000 467 QS292.down QS293.down)⟩

private def XB294 : PLift (baseB 3 2 4 = true) := ⟨by decide +kernel⟩
private def QS295 : PLift (qsR 3 2 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS296 : PLift (qsR 3 2 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 3 2 4 = true) := ⟨box_of XB294.down (qs_split 25 1000 467 QS295.down QS296.down)⟩

private def XB297 : PLift (baseB 3 2 5 = true) := ⟨by decide +kernel⟩
private def QS298 : PLift (qsR 3 2 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS299 : PLift (qsR 3 2 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 3 2 5 = true) := ⟨box_of XB297.down (qs_split 25 1000 467 QS298.down QS299.down)⟩

private def XB300 : PLift (baseB 3 2 6 = true) := ⟨by decide +kernel⟩
private def QS301 : PLift (qsR 3 2 6 25 1000 = true) := ⟨by decide +kernel⟩
private def QS302 : PLift (qsR 3 2 6 2025 467 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 3 2 6 = true) := ⟨box_of XB300.down (qs_split 25 1000 467 QS301.down QS302.down)⟩

private def XB303 : PLift (baseB 3 3 1 = true) := ⟨by decide +kernel⟩
private def QS304 : PLift (qsR 3 3 1 25 3 = true) := ⟨by decide +kernel⟩
private def QS305 : PLift (qsR 3 3 1 31 855 = true) := ⟨by decide +kernel⟩
private def QS306 : PLift (qsR 3 3 1 1741 609 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 3 3 1 = true) := ⟨box_of XB303.down (qs_split 25 3 1464 QS304.down (qs_split 31 855 609 QS305.down QS306.down))⟩

private def XB307 : PLift (baseB 3 3 2 = true) := ⟨by decide +kernel⟩
private def QS308 : PLift (qsR 3 3 2 25 286 = true) := ⟨by decide +kernel⟩
private def QS309 : PLift (qsR 3 3 2 597 1000 = true) := ⟨by decide +kernel⟩
private def QS310 : PLift (qsR 3 3 2 2597 181 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB307.down (qs_split 25 286 1181 QS308.down (qs_split 597 1000 181 QS309.down QS310.down))⟩

private def XB311 : PLift (baseB 3 3 3 = true) := ⟨by decide +kernel⟩
private def QS312 : PLift (qsR 3 3 3 25 720 = true) := ⟨by decide +kernel⟩
private def QS313 : PLift (qsR 3 3 3 1465 747 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 3 3 3 = true) := ⟨box_of XB311.down (qs_split 25 720 747 QS312.down QS313.down)⟩

private def XB314 : PLift (baseB 3 3 4 = true) := ⟨by decide +kernel⟩
private def QS315 : PLift (qsR 3 3 4 25 921 = true) := ⟨by decide +kernel⟩
private def QS316 : PLift (qsR 3 3 4 1867 546 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 3 3 4 = true) := ⟨box_of XB314.down (qs_split 25 921 546 QS315.down QS316.down)⟩

private def XB317 : PLift (baseB 3 3 5 = true) := ⟨by decide +kernel⟩
private def QS318 : PLift (qsR 3 3 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS319 : PLift (qsR 3 3 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 3 3 5 = true) := ⟨box_of XB317.down (qs_split 25 1000 467 QS318.down QS319.down)⟩

private def XB320 : PLift (baseB 3 4 1 = true) := ⟨by decide +kernel⟩
private def QS321 : PLift (qsR 3 4 1 25 430 = true) := ⟨by decide +kernel⟩
private def QS322 : PLift (qsR 3 4 1 885 1000 = true) := ⟨by decide +kernel⟩
private def QS323 : PLift (qsR 3 4 1 2885 37 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 3 4 1 = true) := ⟨box_of XB320.down (qs_split 25 430 1037 QS321.down (qs_split 885 1000 37 QS322.down QS323.down))⟩

private def XB324 : PLift (baseB 3 4 2 = true) := ⟨by decide +kernel⟩
private def QS325 : PLift (qsR 3 4 2 25 679 = true) := ⟨by decide +kernel⟩
private def QS326 : PLift (qsR 3 4 2 1383 788 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 3 4 2 = true) := ⟨box_of XB324.down (qs_split 25 679 788 QS325.down QS326.down)⟩

private def XB327 : PLift (baseB 3 4 3 = true) := ⟨by decide +kernel⟩
private def QS328 : PLift (qsR 3 4 3 25 866 = true) := ⟨by decide +kernel⟩
private def QS329 : PLift (qsR 3 4 3 1757 601 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 3 4 3 = true) := ⟨box_of XB327.down (qs_split 25 866 601 QS328.down QS329.down)⟩

private def XB330 : PLift (baseB 3 4 4 = true) := ⟨by decide +kernel⟩
private def QS331 : PLift (qsR 3 4 4 25 951 = true) := ⟨by decide +kernel⟩
private def QS332 : PLift (qsR 3 4 4 1927 516 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 3 4 4 = true) := ⟨box_of XB330.down (qs_split 25 951 516 QS331.down QS332.down)⟩

private def XB333 : PLift (baseB 3 4 5 = true) := ⟨by decide +kernel⟩
private def QS334 : PLift (qsR 3 4 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS335 : PLift (qsR 3 4 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 3 4 5 = true) := ⟨box_of XB333.down (qs_split 25 1000 467 QS334.down QS335.down)⟩

private def XB336 : PLift (baseB 3 5 1 = true) := ⟨by decide +kernel⟩
private def QS337 : PLift (qsR 3 5 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS338 : PLift (qsR 3 5 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 3 5 1 = true) := ⟨box_of XB336.down (qs_split 25 1000 467 QS337.down QS338.down)⟩

private def XB339 : PLift (baseB 3 5 2 = true) := ⟨by decide +kernel⟩
private def QS340 : PLift (qsR 3 5 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS341 : PLift (qsR 3 5 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 3 5 2 = true) := ⟨box_of XB339.down (qs_split 25 1000 467 QS340.down QS341.down)⟩

private def XB342 : PLift (baseB 3 5 3 = true) := ⟨by decide +kernel⟩
private def QS343 : PLift (qsR 3 5 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS344 : PLift (qsR 3 5 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X112 : PLift (boxOK 3 5 3 = true) := ⟨box_of XB342.down (qs_split 25 1000 467 QS343.down QS344.down)⟩

private def XB345 : PLift (baseB 3 5 4 = true) := ⟨by decide +kernel⟩
private def QS346 : PLift (qsR 3 5 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS347 : PLift (qsR 3 5 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 3 5 4 = true) := ⟨box_of XB345.down (qs_split 25 1000 467 QS346.down QS347.down)⟩

private def XB348 : PLift (baseB 3 6 1 = true) := ⟨by decide +kernel⟩
private def QS349 : PLift (qsR 3 6 1 25 834 = true) := ⟨by decide +kernel⟩
private def QS350 : PLift (qsR 3 6 1 1693 633 = true) := ⟨by decide +kernel⟩
private def X114 : PLift (boxOK 3 6 1 = true) := ⟨box_of XB348.down (qs_split 25 834 633 QS349.down QS350.down)⟩

private def XB351 : PLift (baseB 3 6 2 = true) := ⟨by decide +kernel⟩
private def QS352 : PLift (qsR 3 6 2 25 947 = true) := ⟨by decide +kernel⟩
private def QS353 : PLift (qsR 3 6 2 1919 520 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 3 6 2 = true) := ⟨box_of XB351.down (qs_split 25 947 520 QS352.down QS353.down)⟩

private def XB354 : PLift (baseB 3 6 3 = true) := ⟨by decide +kernel⟩
private def QS355 : PLift (qsR 3 6 3 25 996 = true) := ⟨by decide +kernel⟩
private def QS356 : PLift (qsR 3 6 3 2017 471 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 3 6 3 = true) := ⟨box_of XB354.down (qs_split 25 996 471 QS355.down QS356.down)⟩

private def XB357 : PLift (baseB 3 7 1 = true) := ⟨by decide +kernel⟩
private def QS358 : PLift (qsR 3 7 1 25 957 = true) := ⟨by decide +kernel⟩
private def QS359 : PLift (qsR 3 7 1 1939 510 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 3 7 1 = true) := ⟨box_of XB357.down (qs_split 25 957 510 QS358.down QS359.down)⟩

private def XB360 : PLift (baseB 3 7 2 = true) := ⟨by decide +kernel⟩
private def QS361 : PLift (qsR 3 7 2 25 992 = true) := ⟨by decide +kernel⟩
private def QS362 : PLift (qsR 3 7 2 2009 475 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 3 7 2 = true) := ⟨box_of XB360.down (qs_split 25 992 475 QS361.down QS362.down)⟩

private def XB363 : PLift (baseB 3 8 1 = true) := ⟨by decide +kernel⟩
private def QS364 : PLift (qsR 3 8 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS365 : PLift (qsR 3 8 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 3 8 1 = true) := ⟨box_of XB363.down (qs_split 25 1000 467 QS364.down QS365.down)⟩

private def XB366 : PLift (baseB 3 9 1 = true) := ⟨by decide +kernel⟩
private def QS367 : PLift (qsR 3 9 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS368 : PLift (qsR 3 9 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 3 9 1 = true) := ⟨box_of XB366.down (qs_split 25 1000 467 QS367.down QS368.down)⟩

private def XB369 : PLift (baseB 4 1 1 = true) := ⟨by decide +kernel⟩
private def QS370 : PLift (qsR 4 1 1 25 327 = true) := ⟨by decide +kernel⟩
private def QS371 : PLift (qsR 4 1 1 679 1000 = true) := ⟨by decide +kernel⟩
private def QS372 : PLift (qsR 4 1 1 2679 140 = true) := ⟨by decide +kernel⟩
private def X121 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB369.down (qs_split 25 327 1140 QS370.down (qs_split 679 1000 140 QS371.down QS372.down))⟩

private def XB373 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def QS374 : PLift (qsR 4 1 2 25 433 = true) := ⟨by decide +kernel⟩
private def QS375 : PLift (qsR 4 1 2 891 1000 = true) := ⟨by decide +kernel⟩
private def QS376 : PLift (qsR 4 1 2 2891 34 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB373.down (qs_split 25 433 1034 QS374.down (qs_split 891 1000 34 QS375.down QS376.down))⟩

private def XB377 : PLift (baseB 4 1 3 = true) := ⟨by decide +kernel⟩
private def QS378 : PLift (qsR 4 1 3 25 713 = true) := ⟨by decide +kernel⟩
private def QS379 : PLift (qsR 4 1 3 1451 754 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB377.down (qs_split 25 713 754 QS378.down QS379.down)⟩

private def XB380 : PLift (baseB 4 1 4 = true) := ⟨by decide +kernel⟩
private def QS381 : PLift (qsR 4 1 4 25 884 = true) := ⟨by decide +kernel⟩
private def QS382 : PLift (qsR 4 1 4 1793 583 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 4 1 4 = true) := ⟨box_of XB380.down (qs_split 25 884 583 QS381.down QS382.down)⟩

private def XB383 : PLift (baseB 4 1 5 = true) := ⟨by decide +kernel⟩
private def QS384 : PLift (qsR 4 1 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS385 : PLift (qsR 4 1 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 4 1 5 = true) := ⟨box_of XB383.down (qs_split 25 1000 467 QS384.down QS385.down)⟩

private def XB386 : PLift (baseB 4 1 6 = true) := ⟨by decide +kernel⟩
private def QS387 : PLift (qsR 4 1 6 25 980 = true) := ⟨by decide +kernel⟩
private def QS388 : PLift (qsR 4 1 6 1985 487 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 4 1 6 = true) := ⟨box_of XB386.down (qs_split 25 980 487 QS387.down QS388.down)⟩

private def XB389 : PLift (baseB 4 2 1 = true) := ⟨by decide +kernel⟩
private def QS390 : PLift (qsR 4 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS391 : PLift (qsR 4 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 4 2 1 = true) := ⟨box_of XB389.down (qs_split 25 1000 467 QS390.down QS391.down)⟩

private def XB392 : PLift (baseB 4 2 2 = true) := ⟨by decide +kernel⟩
private def QS393 : PLift (qsR 4 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS394 : PLift (qsR 4 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB392.down (qs_split 25 1000 467 QS393.down QS394.down)⟩

private def XB395 : PLift (baseB 4 2 3 = true) := ⟨by decide +kernel⟩
private def QS396 : PLift (qsR 4 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS397 : PLift (qsR 4 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 4 2 3 = true) := ⟨box_of XB395.down (qs_split 25 1000 467 QS396.down QS397.down)⟩

private def XB398 : PLift (baseB 4 2 4 = true) := ⟨by decide +kernel⟩
private def QS399 : PLift (qsR 4 2 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS400 : PLift (qsR 4 2 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 4 2 4 = true) := ⟨box_of XB398.down (qs_split 25 1000 467 QS399.down QS400.down)⟩

private def XB401 : PLift (baseB 4 2 5 = true) := ⟨by decide +kernel⟩
private def QS402 : PLift (qsR 4 2 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS403 : PLift (qsR 4 2 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 4 2 5 = true) := ⟨box_of XB401.down (qs_split 25 1000 467 QS402.down QS403.down)⟩

private def XB404 : PLift (baseB 4 2 6 = true) := ⟨by decide +kernel⟩
private def QS405 : PLift (qsR 4 2 6 25 1000 = true) := ⟨by decide +kernel⟩
private def QS406 : PLift (qsR 4 2 6 2025 467 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 4 2 6 = true) := ⟨box_of XB404.down (qs_split 25 1000 467 QS405.down QS406.down)⟩

private def XB407 : PLift (baseB 4 3 1 = true) := ⟨by decide +kernel⟩
private def QS408 : PLift (qsR 4 3 1 25 402 = true) := ⟨by decide +kernel⟩
private def QS409 : PLift (qsR 4 3 1 829 1000 = true) := ⟨by decide +kernel⟩
private def QS410 : PLift (qsR 4 3 1 2829 65 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB407.down (qs_split 25 402 1065 QS408.down (qs_split 829 1000 65 QS409.down QS410.down))⟩

private def XB411 : PLift (baseB 4 3 2 = true) := ⟨by decide +kernel⟩
private def QS412 : PLift (qsR 4 3 2 25 612 = true) := ⟨by decide +kernel⟩
private def QS413 : PLift (qsR 4 3 2 1249 855 = true) := ⟨by decide +kernel⟩
private def X134 : PLift (boxOK 4 3 2 = true) := ⟨box_of XB411.down (qs_split 25 612 855 QS412.down QS413.down)⟩

private def XB414 : PLift (baseB 4 3 3 = true) := ⟨by decide +kernel⟩
private def QS415 : PLift (qsR 4 3 3 25 787 = true) := ⟨by decide +kernel⟩
private def QS416 : PLift (qsR 4 3 3 1599 680 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 4 3 3 = true) := ⟨box_of XB414.down (qs_split 25 787 680 QS415.down QS416.down)⟩

private def XB417 : PLift (baseB 4 3 4 = true) := ⟨by decide +kernel⟩
private def QS418 : PLift (qsR 4 3 4 25 947 = true) := ⟨by decide +kernel⟩
private def QS419 : PLift (qsR 4 3 4 1919 520 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 4 3 4 = true) := ⟨box_of XB417.down (qs_split 25 947 520 QS418.down QS419.down)⟩

private def XB420 : PLift (baseB 4 3 5 = true) := ⟨by decide +kernel⟩
private def QS421 : PLift (qsR 4 3 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS422 : PLift (qsR 4 3 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 4 3 5 = true) := ⟨box_of XB420.down (qs_split 25 1000 467 QS421.down QS422.down)⟩

private def XB423 : PLift (baseB 4 4 1 = true) := ⟨by decide +kernel⟩
private def QS424 : PLift (qsR 4 4 1 25 550 = true) := ⟨by decide +kernel⟩
private def QS425 : PLift (qsR 4 4 1 1125 917 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 4 4 1 = true) := ⟨box_of XB423.down (qs_split 25 550 917 QS424.down QS425.down)⟩

private def XB426 : PLift (baseB 4 4 2 = true) := ⟨by decide +kernel⟩
private def QS427 : PLift (qsR 4 4 2 25 735 = true) := ⟨by decide +kernel⟩
private def QS428 : PLift (qsR 4 4 2 1495 732 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 4 4 2 = true) := ⟨box_of XB426.down (qs_split 25 735 732 QS427.down QS428.down)⟩

private def XB429 : PLift (baseB 4 4 3 = true) := ⟨by decide +kernel⟩
private def QS430 : PLift (qsR 4 4 3 25 944 = true) := ⟨by decide +kernel⟩
private def QS431 : PLift (qsR 4 4 3 1913 523 = true) := ⟨by decide +kernel⟩
private def X140 : PLift (boxOK 4 4 3 = true) := ⟨box_of XB429.down (qs_split 25 944 523 QS430.down QS431.down)⟩

private def XB432 : PLift (baseB 4 4 4 = true) := ⟨by decide +kernel⟩
private def QS433 : PLift (qsR 4 4 4 25 996 = true) := ⟨by decide +kernel⟩
private def QS434 : PLift (qsR 4 4 4 2017 471 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 4 4 4 = true) := ⟨box_of XB432.down (qs_split 25 996 471 QS433.down QS434.down)⟩

private def XB435 : PLift (baseB 4 5 1 = true) := ⟨by decide +kernel⟩
private def QS436 : PLift (qsR 4 5 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS437 : PLift (qsR 4 5 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 4 5 1 = true) := ⟨box_of XB435.down (qs_split 25 1000 467 QS436.down QS437.down)⟩

private def XB438 : PLift (baseB 4 5 2 = true) := ⟨by decide +kernel⟩
private def QS439 : PLift (qsR 4 5 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS440 : PLift (qsR 4 5 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 4 5 2 = true) := ⟨box_of XB438.down (qs_split 25 1000 467 QS439.down QS440.down)⟩

private def XB441 : PLift (baseB 4 5 3 = true) := ⟨by decide +kernel⟩
private def QS442 : PLift (qsR 4 5 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS443 : PLift (qsR 4 5 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 4 5 3 = true) := ⟨box_of XB441.down (qs_split 25 1000 467 QS442.down QS443.down)⟩

private def XB444 : PLift (baseB 4 6 1 = true) := ⟨by decide +kernel⟩
private def QS445 : PLift (qsR 4 6 1 25 947 = true) := ⟨by decide +kernel⟩
private def QS446 : PLift (qsR 4 6 1 1919 520 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 4 6 1 = true) := ⟨box_of XB444.down (qs_split 25 947 520 QS445.down QS446.down)⟩

private def XB447 : PLift (baseB 4 6 2 = true) := ⟨by decide +kernel⟩
private def QS448 : PLift (qsR 4 6 2 25 983 = true) := ⟨by decide +kernel⟩
private def QS449 : PLift (qsR 4 6 2 1991 484 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 4 6 2 = true) := ⟨box_of XB447.down (qs_split 25 983 484 QS448.down QS449.down)⟩

private def XB450 : PLift (baseB 4 7 1 = true) := ⟨by decide +kernel⟩
private def QS451 : PLift (qsR 4 7 1 25 968 = true) := ⟨by decide +kernel⟩
private def QS452 : PLift (qsR 4 7 1 1961 499 = true) := ⟨by decide +kernel⟩
private def X147 : PLift (boxOK 4 7 1 = true) := ⟨box_of XB450.down (qs_split 25 968 499 QS451.down QS452.down)⟩

private def XB453 : PLift (baseB 4 8 1 = true) := ⟨by decide +kernel⟩
private def QS454 : PLift (qsR 4 8 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS455 : PLift (qsR 4 8 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X148 : PLift (boxOK 4 8 1 = true) := ⟨box_of XB453.down (qs_split 25 1000 467 QS454.down QS455.down)⟩

private def XB456 : PLift (baseB 5 1 1 = true) := ⟨by decide +kernel⟩
private def QS457 : PLift (qsR 5 1 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS458 : PLift (qsR 5 1 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 5 1 1 = true) := ⟨box_of XB456.down (qs_split 25 1000 467 QS457.down QS458.down)⟩

private def XB459 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS460 : PLift (qsR 5 1 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS461 : PLift (qsR 5 1 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X150 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB459.down (qs_split 25 1000 467 QS460.down QS461.down)⟩

private def XB462 : PLift (baseB 5 1 3 = true) := ⟨by decide +kernel⟩
private def QS463 : PLift (qsR 5 1 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS464 : PLift (qsR 5 1 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 5 1 3 = true) := ⟨box_of XB462.down (qs_split 25 1000 467 QS463.down QS464.down)⟩

private def XB465 : PLift (baseB 5 1 4 = true) := ⟨by decide +kernel⟩
private def QS466 : PLift (qsR 5 1 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS467 : PLift (qsR 5 1 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X152 : PLift (boxOK 5 1 4 = true) := ⟨box_of XB465.down (qs_split 25 1000 467 QS466.down QS467.down)⟩

private def XB468 : PLift (baseB 5 1 5 = true) := ⟨by decide +kernel⟩
private def QS469 : PLift (qsR 5 1 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS470 : PLift (qsR 5 1 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X153 : PLift (boxOK 5 1 5 = true) := ⟨box_of XB468.down (qs_split 25 1000 467 QS469.down QS470.down)⟩

private def XB471 : PLift (baseB 5 1 6 = true) := ⟨by decide +kernel⟩
private def QS472 : PLift (qsR 5 1 6 25 1000 = true) := ⟨by decide +kernel⟩
private def QS473 : PLift (qsR 5 1 6 2025 467 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 5 1 6 = true) := ⟨box_of XB471.down (qs_split 25 1000 467 QS472.down QS473.down)⟩

private def XB474 : PLift (baseB 5 2 1 = true) := ⟨by decide +kernel⟩
private def QS475 : PLift (qsR 5 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS476 : PLift (qsR 5 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 5 2 1 = true) := ⟨box_of XB474.down (qs_split 25 1000 467 QS475.down QS476.down)⟩

private def XB477 : PLift (baseB 5 2 2 = true) := ⟨by decide +kernel⟩
private def QS478 : PLift (qsR 5 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS479 : PLift (qsR 5 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 5 2 2 = true) := ⟨box_of XB477.down (qs_split 25 1000 467 QS478.down QS479.down)⟩

private def XB480 : PLift (baseB 5 2 3 = true) := ⟨by decide +kernel⟩
private def QS481 : PLift (qsR 5 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS482 : PLift (qsR 5 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X157 : PLift (boxOK 5 2 3 = true) := ⟨box_of XB480.down (qs_split 25 1000 467 QS481.down QS482.down)⟩

private def XB483 : PLift (baseB 5 2 4 = true) := ⟨by decide +kernel⟩
private def QS484 : PLift (qsR 5 2 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS485 : PLift (qsR 5 2 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X158 : PLift (boxOK 5 2 4 = true) := ⟨box_of XB483.down (qs_split 25 1000 467 QS484.down QS485.down)⟩

private def XB486 : PLift (baseB 5 2 5 = true) := ⟨by decide +kernel⟩
private def QS487 : PLift (qsR 5 2 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS488 : PLift (qsR 5 2 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 5 2 5 = true) := ⟨box_of XB486.down (qs_split 25 1000 467 QS487.down QS488.down)⟩

private def XB489 : PLift (baseB 5 3 1 = true) := ⟨by decide +kernel⟩
private def QS490 : PLift (qsR 5 3 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS491 : PLift (qsR 5 3 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 5 3 1 = true) := ⟨box_of XB489.down (qs_split 25 1000 467 QS490.down QS491.down)⟩

private def XB492 : PLift (baseB 5 3 2 = true) := ⟨by decide +kernel⟩
private def QS493 : PLift (qsR 5 3 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS494 : PLift (qsR 5 3 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X161 : PLift (boxOK 5 3 2 = true) := ⟨box_of XB492.down (qs_split 25 1000 467 QS493.down QS494.down)⟩

private def XB495 : PLift (baseB 5 3 3 = true) := ⟨by decide +kernel⟩
private def QS496 : PLift (qsR 5 3 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS497 : PLift (qsR 5 3 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 5 3 3 = true) := ⟨box_of XB495.down (qs_split 25 1000 467 QS496.down QS497.down)⟩

private def XB498 : PLift (baseB 5 3 4 = true) := ⟨by decide +kernel⟩
private def QS499 : PLift (qsR 5 3 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS500 : PLift (qsR 5 3 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 5 3 4 = true) := ⟨box_of XB498.down (qs_split 25 1000 467 QS499.down QS500.down)⟩

private def XB501 : PLift (baseB 5 4 1 = true) := ⟨by decide +kernel⟩
private def QS502 : PLift (qsR 5 4 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS503 : PLift (qsR 5 4 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 5 4 1 = true) := ⟨box_of XB501.down (qs_split 25 1000 467 QS502.down QS503.down)⟩

private def XB504 : PLift (baseB 5 4 2 = true) := ⟨by decide +kernel⟩
private def QS505 : PLift (qsR 5 4 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS506 : PLift (qsR 5 4 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 5 4 2 = true) := ⟨box_of XB504.down (qs_split 25 1000 467 QS505.down QS506.down)⟩

private def XB507 : PLift (baseB 5 4 3 = true) := ⟨by decide +kernel⟩
private def QS508 : PLift (qsR 5 4 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS509 : PLift (qsR 5 4 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 5 4 3 = true) := ⟨box_of XB507.down (qs_split 25 1000 467 QS508.down QS509.down)⟩

private def XB510 : PLift (baseB 5 5 1 = true) := ⟨by decide +kernel⟩
private def QS511 : PLift (qsR 5 5 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS512 : PLift (qsR 5 5 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 5 5 1 = true) := ⟨box_of XB510.down (qs_split 25 1000 467 QS511.down QS512.down)⟩

private def XB513 : PLift (baseB 5 5 2 = true) := ⟨by decide +kernel⟩
private def QS514 : PLift (qsR 5 5 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS515 : PLift (qsR 5 5 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 5 5 2 = true) := ⟨box_of XB513.down (qs_split 25 1000 467 QS514.down QS515.down)⟩

private def XB516 : PLift (baseB 5 6 1 = true) := ⟨by decide +kernel⟩
private def QS517 : PLift (qsR 5 6 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS518 : PLift (qsR 5 6 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 5 6 1 = true) := ⟨box_of XB516.down (qs_split 25 1000 467 QS517.down QS518.down)⟩

private def XB519 : PLift (baseB 5 6 2 = true) := ⟨by decide +kernel⟩
private def QS520 : PLift (qsR 5 6 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS521 : PLift (qsR 5 6 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 5 6 2 = true) := ⟨box_of XB519.down (qs_split 25 1000 467 QS520.down QS521.down)⟩

private def XB522 : PLift (baseB 5 7 1 = true) := ⟨by decide +kernel⟩
private def QS523 : PLift (qsR 5 7 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS524 : PLift (qsR 5 7 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 5 7 1 = true) := ⟨box_of XB522.down (qs_split 25 1000 467 QS523.down QS524.down)⟩

private def XB525 : PLift (baseB 6 1 1 = true) := ⟨by decide +kernel⟩
private def QS526 : PLift (qsR 6 1 1 25 963 = true) := ⟨by decide +kernel⟩
private def QS527 : PLift (qsR 6 1 1 1951 504 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 6 1 1 = true) := ⟨box_of XB525.down (qs_split 25 963 504 QS526.down QS527.down)⟩

private def XB528 : PLift (baseB 6 1 2 = true) := ⟨by decide +kernel⟩
private def QS529 : PLift (qsR 6 1 2 25 968 = true) := ⟨by decide +kernel⟩
private def QS530 : PLift (qsR 6 1 2 1961 499 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB528.down (qs_split 25 968 499 QS529.down QS530.down)⟩

private def XB531 : PLift (baseB 6 1 3 = true) := ⟨by decide +kernel⟩
private def QS532 : PLift (qsR 6 1 3 25 987 = true) := ⟨by decide +kernel⟩
private def QS533 : PLift (qsR 6 1 3 1999 480 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 6 1 3 = true) := ⟨box_of XB531.down (qs_split 25 987 480 QS532.down QS533.down)⟩

private def XB534 : PLift (baseB 6 1 4 = true) := ⟨by decide +kernel⟩
private def QS535 : PLift (qsR 6 1 4 25 996 = true) := ⟨by decide +kernel⟩
private def QS536 : PLift (qsR 6 1 4 2017 471 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 6 1 4 = true) := ⟨box_of XB534.down (qs_split 25 996 471 QS535.down QS536.down)⟩

private def XB537 : PLift (baseB 6 1 5 = true) := ⟨by decide +kernel⟩
private def QS538 : PLift (qsR 6 1 5 25 1000 = true) := ⟨by decide +kernel⟩
private def QS539 : PLift (qsR 6 1 5 2025 467 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 6 1 5 = true) := ⟨box_of XB537.down (qs_split 25 1000 467 QS538.down QS539.down)⟩

private def XB540 : PLift (baseB 6 2 1 = true) := ⟨by decide +kernel⟩
private def QS541 : PLift (qsR 6 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS542 : PLift (qsR 6 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB540.down (qs_split 25 1000 467 QS541.down QS542.down)⟩

private def XB543 : PLift (baseB 6 2 2 = true) := ⟨by decide +kernel⟩
private def QS544 : PLift (qsR 6 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS545 : PLift (qsR 6 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X178 : PLift (boxOK 6 2 2 = true) := ⟨box_of XB543.down (qs_split 25 1000 467 QS544.down QS545.down)⟩

private def XB546 : PLift (baseB 6 2 3 = true) := ⟨by decide +kernel⟩
private def QS547 : PLift (qsR 6 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS548 : PLift (qsR 6 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X179 : PLift (boxOK 6 2 3 = true) := ⟨box_of XB546.down (qs_split 25 1000 467 QS547.down QS548.down)⟩

private def XB549 : PLift (baseB 6 2 4 = true) := ⟨by decide +kernel⟩
private def QS550 : PLift (qsR 6 2 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS551 : PLift (qsR 6 2 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X180 : PLift (boxOK 6 2 4 = true) := ⟨box_of XB549.down (qs_split 25 1000 467 QS550.down QS551.down)⟩

private def XB552 : PLift (baseB 6 3 1 = true) := ⟨by decide +kernel⟩
private def QS553 : PLift (qsR 6 3 1 25 970 = true) := ⟨by decide +kernel⟩
private def QS554 : PLift (qsR 6 3 1 1965 497 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 6 3 1 = true) := ⟨box_of XB552.down (qs_split 25 970 497 QS553.down QS554.down)⟩

private def XB555 : PLift (baseB 6 3 2 = true) := ⟨by decide +kernel⟩
private def QS556 : PLift (qsR 6 3 2 25 989 = true) := ⟨by decide +kernel⟩
private def QS557 : PLift (qsR 6 3 2 2003 478 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 6 3 2 = true) := ⟨box_of XB555.down (qs_split 25 989 478 QS556.down QS557.down)⟩

private def XB558 : PLift (baseB 6 3 3 = true) := ⟨by decide +kernel⟩
private def QS559 : PLift (qsR 6 3 3 25 994 = true) := ⟨by decide +kernel⟩
private def QS560 : PLift (qsR 6 3 3 2013 473 = true) := ⟨by decide +kernel⟩
private def X183 : PLift (boxOK 6 3 3 = true) := ⟨box_of XB558.down (qs_split 25 994 473 QS559.down QS560.down)⟩

private def XB561 : PLift (baseB 6 4 1 = true) := ⟨by decide +kernel⟩
private def QS562 : PLift (qsR 6 4 1 25 979 = true) := ⟨by decide +kernel⟩
private def QS563 : PLift (qsR 6 4 1 1983 488 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 6 4 1 = true) := ⟨box_of XB561.down (qs_split 25 979 488 QS562.down QS563.down)⟩

private def XB564 : PLift (baseB 6 4 2 = true) := ⟨by decide +kernel⟩
private def QS565 : PLift (qsR 6 4 2 25 993 = true) := ⟨by decide +kernel⟩
private def QS566 : PLift (qsR 6 4 2 2011 474 = true) := ⟨by decide +kernel⟩
private def X185 : PLift (boxOK 6 4 2 = true) := ⟨box_of XB564.down (qs_split 25 993 474 QS565.down QS566.down)⟩

private def XB567 : PLift (baseB 6 4 3 = true) := ⟨by decide +kernel⟩
private def QS568 : PLift (qsR 6 4 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS569 : PLift (qsR 6 4 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X186 : PLift (boxOK 6 4 3 = true) := ⟨box_of XB567.down (qs_split 25 1000 467 QS568.down QS569.down)⟩

private def XB570 : PLift (baseB 6 5 1 = true) := ⟨by decide +kernel⟩
private def QS571 : PLift (qsR 6 5 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS572 : PLift (qsR 6 5 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 6 5 1 = true) := ⟨box_of XB570.down (qs_split 25 1000 467 QS571.down QS572.down)⟩

private def XB573 : PLift (baseB 6 5 2 = true) := ⟨by decide +kernel⟩
private def QS574 : PLift (qsR 6 5 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS575 : PLift (qsR 6 5 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 6 5 2 = true) := ⟨box_of XB573.down (qs_split 25 1000 467 QS574.down QS575.down)⟩

private def XB576 : PLift (baseB 6 6 1 = true) := ⟨by decide +kernel⟩
private def QS577 : PLift (qsR 6 6 1 25 999 = true) := ⟨by decide +kernel⟩
private def QS578 : PLift (qsR 6 6 1 2023 468 = true) := ⟨by decide +kernel⟩
private def X189 : PLift (boxOK 6 6 1 = true) := ⟨box_of XB576.down (qs_split 25 999 468 QS577.down QS578.down)⟩

private def XB579 : PLift (baseB 7 1 1 = true) := ⟨by decide +kernel⟩
private def QS580 : PLift (qsR 7 1 1 25 790 = true) := ⟨by decide +kernel⟩
private def QS581 : PLift (qsR 7 1 1 1605 677 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 7 1 1 = true) := ⟨box_of XB579.down (qs_split 25 790 677 QS580.down QS581.down)⟩

private def XB582 : PLift (baseB 7 1 2 = true) := ⟨by decide +kernel⟩
private def QS583 : PLift (qsR 7 1 2 25 882 = true) := ⟨by decide +kernel⟩
private def QS584 : PLift (qsR 7 1 2 1789 585 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 7 1 2 = true) := ⟨box_of XB582.down (qs_split 25 882 585 QS583.down QS584.down)⟩

private def XB585 : PLift (baseB 7 1 3 = true) := ⟨by decide +kernel⟩
private def QS586 : PLift (qsR 7 1 3 25 953 = true) := ⟨by decide +kernel⟩
private def QS587 : PLift (qsR 7 1 3 1931 514 = true) := ⟨by decide +kernel⟩
private def X192 : PLift (boxOK 7 1 3 = true) := ⟨box_of XB585.down (qs_split 25 953 514 QS586.down QS587.down)⟩

private def XB588 : PLift (baseB 7 1 4 = true) := ⟨by decide +kernel⟩
private def QS589 : PLift (qsR 7 1 4 25 980 = true) := ⟨by decide +kernel⟩
private def QS590 : PLift (qsR 7 1 4 1985 487 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 7 1 4 = true) := ⟨box_of XB588.down (qs_split 25 980 487 QS589.down QS590.down)⟩

private def XB591 : PLift (baseB 7 2 1 = true) := ⟨by decide +kernel⟩
private def QS592 : PLift (qsR 7 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS593 : PLift (qsR 7 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X194 : PLift (boxOK 7 2 1 = true) := ⟨box_of XB591.down (qs_split 25 1000 467 QS592.down QS593.down)⟩

private def XB594 : PLift (baseB 7 2 2 = true) := ⟨by decide +kernel⟩
private def QS595 : PLift (qsR 7 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS596 : PLift (qsR 7 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X195 : PLift (boxOK 7 2 2 = true) := ⟨box_of XB594.down (qs_split 25 1000 467 QS595.down QS596.down)⟩

private def XB597 : PLift (baseB 7 2 3 = true) := ⟨by decide +kernel⟩
private def QS598 : PLift (qsR 7 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS599 : PLift (qsR 7 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X196 : PLift (boxOK 7 2 3 = true) := ⟨box_of XB597.down (qs_split 25 1000 467 QS598.down QS599.down)⟩

private def XB600 : PLift (baseB 7 2 4 = true) := ⟨by decide +kernel⟩
private def QS601 : PLift (qsR 7 2 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS602 : PLift (qsR 7 2 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X197 : PLift (boxOK 7 2 4 = true) := ⟨box_of XB600.down (qs_split 25 1000 467 QS601.down QS602.down)⟩

private def XB603 : PLift (baseB 7 3 1 = true) := ⟨by decide +kernel⟩
private def QS604 : PLift (qsR 7 3 1 25 824 = true) := ⟨by decide +kernel⟩
private def QS605 : PLift (qsR 7 3 1 1673 643 = true) := ⟨by decide +kernel⟩
private def X198 : PLift (boxOK 7 3 1 = true) := ⟨box_of XB603.down (qs_split 25 824 643 QS604.down QS605.down)⟩

private def XB606 : PLift (baseB 7 3 2 = true) := ⟨by decide +kernel⟩
private def QS607 : PLift (qsR 7 3 2 25 947 = true) := ⟨by decide +kernel⟩
private def QS608 : PLift (qsR 7 3 2 1919 520 = true) := ⟨by decide +kernel⟩
private def X199 : PLift (boxOK 7 3 2 = true) := ⟨box_of XB606.down (qs_split 25 947 520 QS607.down QS608.down)⟩

private def XB609 : PLift (baseB 7 3 3 = true) := ⟨by decide +kernel⟩
private def QS610 : PLift (qsR 7 3 3 25 998 = true) := ⟨by decide +kernel⟩
private def QS611 : PLift (qsR 7 3 3 2021 469 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 7 3 3 = true) := ⟨box_of XB609.down (qs_split 25 998 469 QS610.down QS611.down)⟩

private def XB612 : PLift (baseB 7 4 1 = true) := ⟨by decide +kernel⟩
private def QS613 : PLift (qsR 7 4 1 25 959 = true) := ⟨by decide +kernel⟩
private def QS614 : PLift (qsR 7 4 1 1943 508 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 7 4 1 = true) := ⟨box_of XB612.down (qs_split 25 959 508 QS613.down QS614.down)⟩

private def XB615 : PLift (baseB 7 4 2 = true) := ⟨by decide +kernel⟩
private def QS616 : PLift (qsR 7 4 2 25 996 = true) := ⟨by decide +kernel⟩
private def QS617 : PLift (qsR 7 4 2 2017 471 = true) := ⟨by decide +kernel⟩
private def X202 : PLift (boxOK 7 4 2 = true) := ⟨box_of XB615.down (qs_split 25 996 471 QS616.down QS617.down)⟩

private def XB618 : PLift (baseB 7 5 1 = true) := ⟨by decide +kernel⟩
private def QS619 : PLift (qsR 7 5 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS620 : PLift (qsR 7 5 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X203 : PLift (boxOK 7 5 1 = true) := ⟨box_of XB618.down (qs_split 25 1000 467 QS619.down QS620.down)⟩

private def XB621 : PLift (baseB 8 1 1 = true) := ⟨by decide +kernel⟩
private def QS622 : PLift (qsR 8 1 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS623 : PLift (qsR 8 1 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X204 : PLift (boxOK 8 1 1 = true) := ⟨box_of XB621.down (qs_split 25 1000 467 QS622.down QS623.down)⟩

private def XB624 : PLift (baseB 8 1 2 = true) := ⟨by decide +kernel⟩
private def QS625 : PLift (qsR 8 1 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS626 : PLift (qsR 8 1 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X205 : PLift (boxOK 8 1 2 = true) := ⟨box_of XB624.down (qs_split 25 1000 467 QS625.down QS626.down)⟩

private def XB627 : PLift (baseB 8 1 3 = true) := ⟨by decide +kernel⟩
private def QS628 : PLift (qsR 8 1 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS629 : PLift (qsR 8 1 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X206 : PLift (boxOK 8 1 3 = true) := ⟨box_of XB627.down (qs_split 25 1000 467 QS628.down QS629.down)⟩

private def XB630 : PLift (baseB 8 1 4 = true) := ⟨by decide +kernel⟩
private def QS631 : PLift (qsR 8 1 4 25 1000 = true) := ⟨by decide +kernel⟩
private def QS632 : PLift (qsR 8 1 4 2025 467 = true) := ⟨by decide +kernel⟩
private def X207 : PLift (boxOK 8 1 4 = true) := ⟨box_of XB630.down (qs_split 25 1000 467 QS631.down QS632.down)⟩

private def XB633 : PLift (baseB 8 2 1 = true) := ⟨by decide +kernel⟩
private def QS634 : PLift (qsR 8 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS635 : PLift (qsR 8 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X208 : PLift (boxOK 8 2 1 = true) := ⟨box_of XB633.down (qs_split 25 1000 467 QS634.down QS635.down)⟩

private def XB636 : PLift (baseB 8 2 2 = true) := ⟨by decide +kernel⟩
private def QS637 : PLift (qsR 8 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS638 : PLift (qsR 8 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X209 : PLift (boxOK 8 2 2 = true) := ⟨box_of XB636.down (qs_split 25 1000 467 QS637.down QS638.down)⟩

private def XB639 : PLift (baseB 8 2 3 = true) := ⟨by decide +kernel⟩
private def QS640 : PLift (qsR 8 2 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS641 : PLift (qsR 8 2 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X210 : PLift (boxOK 8 2 3 = true) := ⟨box_of XB639.down (qs_split 25 1000 467 QS640.down QS641.down)⟩

private def XB642 : PLift (baseB 8 3 1 = true) := ⟨by decide +kernel⟩
private def QS643 : PLift (qsR 8 3 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS644 : PLift (qsR 8 3 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X211 : PLift (boxOK 8 3 1 = true) := ⟨box_of XB642.down (qs_split 25 1000 467 QS643.down QS644.down)⟩

private def XB645 : PLift (baseB 8 3 2 = true) := ⟨by decide +kernel⟩
private def QS646 : PLift (qsR 8 3 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS647 : PLift (qsR 8 3 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X212 : PLift (boxOK 8 3 2 = true) := ⟨box_of XB645.down (qs_split 25 1000 467 QS646.down QS647.down)⟩

private def XB648 : PLift (baseB 8 4 1 = true) := ⟨by decide +kernel⟩
private def QS649 : PLift (qsR 8 4 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS650 : PLift (qsR 8 4 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X213 : PLift (boxOK 8 4 1 = true) := ⟨box_of XB648.down (qs_split 25 1000 467 QS649.down QS650.down)⟩

private def XB651 : PLift (baseB 9 1 1 = true) := ⟨by decide +kernel⟩
private def QS652 : PLift (qsR 9 1 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS653 : PLift (qsR 9 1 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X214 : PLift (boxOK 9 1 1 = true) := ⟨box_of XB651.down (qs_split 25 1000 467 QS652.down QS653.down)⟩

private def XB654 : PLift (baseB 9 1 2 = true) := ⟨by decide +kernel⟩
private def QS655 : PLift (qsR 9 1 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS656 : PLift (qsR 9 1 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X215 : PLift (boxOK 9 1 2 = true) := ⟨box_of XB654.down (qs_split 25 1000 467 QS655.down QS656.down)⟩

private def XB657 : PLift (baseB 9 1 3 = true) := ⟨by decide +kernel⟩
private def QS658 : PLift (qsR 9 1 3 25 1000 = true) := ⟨by decide +kernel⟩
private def QS659 : PLift (qsR 9 1 3 2025 467 = true) := ⟨by decide +kernel⟩
private def X216 : PLift (boxOK 9 1 3 = true) := ⟨box_of XB657.down (qs_split 25 1000 467 QS658.down QS659.down)⟩

private def XB660 : PLift (baseB 9 2 1 = true) := ⟨by decide +kernel⟩
private def QS661 : PLift (qsR 9 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS662 : PLift (qsR 9 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X217 : PLift (boxOK 9 2 1 = true) := ⟨box_of XB660.down (qs_split 25 1000 467 QS661.down QS662.down)⟩

private def XB663 : PLift (baseB 9 2 2 = true) := ⟨by decide +kernel⟩
private def QS664 : PLift (qsR 9 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS665 : PLift (qsR 9 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X218 : PLift (boxOK 9 2 2 = true) := ⟨box_of XB663.down (qs_split 25 1000 467 QS664.down QS665.down)⟩

private def XB666 : PLift (baseB 9 3 1 = true) := ⟨by decide +kernel⟩
private def QS667 : PLift (qsR 9 3 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS668 : PLift (qsR 9 3 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X219 : PLift (boxOK 9 3 1 = true) := ⟨box_of XB666.down (qs_split 25 1000 467 QS667.down QS668.down)⟩

private def XB669 : PLift (baseB 9 4 1 = true) := ⟨by decide +kernel⟩
private def QS670 : PLift (qsR 9 4 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS671 : PLift (qsR 9 4 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X220 : PLift (boxOK 9 4 1 = true) := ⟨box_of XB669.down (qs_split 25 1000 467 QS670.down QS671.down)⟩

private def XB672 : PLift (baseB 10 1 1 = true) := ⟨by decide +kernel⟩
private def QS673 : PLift (qsR 10 1 1 25 955 = true) := ⟨by decide +kernel⟩
private def QS674 : PLift (qsR 10 1 1 1935 512 = true) := ⟨by decide +kernel⟩
private def X221 : PLift (boxOK 10 1 1 = true) := ⟨box_of XB672.down (qs_split 25 955 512 QS673.down QS674.down)⟩

private def XB675 : PLift (baseB 10 1 2 = true) := ⟨by decide +kernel⟩
private def QS676 : PLift (qsR 10 1 2 25 980 = true) := ⟨by decide +kernel⟩
private def QS677 : PLift (qsR 10 1 2 1985 487 = true) := ⟨by decide +kernel⟩
private def X222 : PLift (boxOK 10 1 2 = true) := ⟨box_of XB675.down (qs_split 25 980 487 QS676.down QS677.down)⟩

private def XB678 : PLift (baseB 10 2 1 = true) := ⟨by decide +kernel⟩
private def QS679 : PLift (qsR 10 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS680 : PLift (qsR 10 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 10 2 1 = true) := ⟨box_of XB678.down (qs_split 25 1000 467 QS679.down QS680.down)⟩

private def XB681 : PLift (baseB 10 2 2 = true) := ⟨by decide +kernel⟩
private def QS682 : PLift (qsR 10 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS683 : PLift (qsR 10 2 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X224 : PLift (boxOK 10 2 2 = true) := ⟨box_of XB681.down (qs_split 25 1000 467 QS682.down QS683.down)⟩

private def XB684 : PLift (baseB 10 3 1 = true) := ⟨by decide +kernel⟩
private def QS685 : PLift (qsR 10 3 1 25 998 = true) := ⟨by decide +kernel⟩
private def QS686 : PLift (qsR 10 3 1 2021 469 = true) := ⟨by decide +kernel⟩
private def X225 : PLift (boxOK 10 3 1 = true) := ⟨box_of XB684.down (qs_split 25 998 469 QS685.down QS686.down)⟩

private def XB687 : PLift (baseB 11 1 1 = true) := ⟨by decide +kernel⟩
private def QS688 : PLift (qsR 11 1 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS689 : PLift (qsR 11 1 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X226 : PLift (boxOK 11 1 1 = true) := ⟨box_of XB687.down (qs_split 25 1000 467 QS688.down QS689.down)⟩

private def XB690 : PLift (baseB 11 1 2 = true) := ⟨by decide +kernel⟩
private def QS691 : PLift (qsR 11 1 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS692 : PLift (qsR 11 1 2 2025 467 = true) := ⟨by decide +kernel⟩
private def X227 : PLift (boxOK 11 1 2 = true) := ⟨box_of XB690.down (qs_split 25 1000 467 QS691.down QS692.down)⟩

private def XB693 : PLift (baseB 11 2 1 = true) := ⟨by decide +kernel⟩
private def QS694 : PLift (qsR 11 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS695 : PLift (qsR 11 2 1 2025 467 = true) := ⟨by decide +kernel⟩
private def X228 : PLift (boxOK 11 2 1 = true) := ⟨box_of XB693.down (qs_split 25 1000 467 QS694.down QS695.down)⟩

private def XB696 : PLift (baseB 12 1 1 = true) := ⟨by decide +kernel⟩
private def QS697 : PLift (qsR 12 1 1 25 993 = true) := ⟨by decide +kernel⟩
private def QS698 : PLift (qsR 12 1 1 2011 474 = true) := ⟨by decide +kernel⟩
private def X229 : PLift (boxOK 12 1 1 = true) := ⟨box_of XB696.down (qs_split 25 993 474 QS697.down QS698.down)⟩


private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 20025225 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 3, 1], [1, 3, 2], [1, 3, 3], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 4, 1], [1, 4, 2], [1, 4, 3], [1, 4, 4], [1, 4, 5], [1, 4, 6], [1, 5, 1], [1, 5, 2], [1, 5, 3], [1, 5, 4], [1, 5, 5], [1, 6, 1], [1, 6, 2], [1, 6, 3], [1, 6, 4], [1, 7, 1], [1, 7, 2]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 7, 3], [1, 8, 1], [1, 8, 2], [1, 8, 3], [1, 9, 1], [1, 9, 2], [1, 10, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [1, b2, b3]))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 1 b2 b3 < 2 * PF 1 b2 b3) (hs : PF 1 b2 b3 * 20025225 < 10 ^ 21) : boxOK 1 b2 b3 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 11 1 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 11 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 1 1 9 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 9 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [1, b2, b3] ∈ allB1 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [1, b2, b3] ∈ liveL0 ++ (liveL1) := by
    rw [← cover1.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [1, b2, b3] h
  exact LC1 [1, b2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1], [2, 7, 2], [2, 7, 3], [2, 8, 1], [2, 8, 2], [2, 9, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 20025225 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 10 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 9 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL2 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [2, b2, b3] hlv

private def liveL3 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 7, 1], [3, 7, 2], [3, 8, 1], [3, 9, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 20025225 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL3 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [3, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 6, 1], [4, 6, 2], [4, 7, 1], [4, 8, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 20025225 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 7 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 7 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL4 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [4, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 5, 1], [5, 5, 2], [5, 6, 1], [5, 6, 2], [5, 7, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 20025225 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL5 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [5, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 5, 1], [6, 5, 2], [6, 6, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 20025225 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 7 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL6 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [6, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 4, 1], [7, 4, 2], [7, 5, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 20025225 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 6 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 5 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 5 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL7 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [7, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 3, 1], [8, 3, 2], [8, 4, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 20025225 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL8 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [8, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 2, 1], [9, 2, 2], [9, 3, 1], [9, 4, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 20025225 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 4 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 4 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL9 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [9, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 2, 1], [10, 2, 2], [10, 3, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 20025225 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 1 3 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 3 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL10 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [10, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 2, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, fun _ h => nomatch h⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 20025225 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 3 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 3 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 1 3 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 3 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL11 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [11, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[12, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X229.down, fun _ h => nomatch h⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 20025225 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 1 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 1 2 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 2 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [12, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [12, b2, b3] ∈ liveL12 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [12, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 20025225 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 12 := by
    by_contra hc
    have k1 : PF 13 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2 b3) (2 * PF b1 b2 b3) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hb3 hna hs
    · exact boxv2 hb2 hb3 hna hs
    · exact boxv3 hb2 hb3 hna hs
    · exact boxv4 hb2 hb3 hna hs
    · exact boxv5 hb2 hb3 hna hs
    · exact boxv6 hb2 hb3 hna hs
    · exact boxv7 hb2 hb3 hna hs
    · exact boxv8 hb2 hb3 hna hs
    · exact boxv9 hb2 hb3 hna hs
    · exact boxv10 hb2 hb3 hna hs
    · exact boxv11 hb2 hb3 hna hs
    · exact boxv12 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 25 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 4389 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 2957 := by
    by_contra hc
    have k1 : 2958 * RQ 2958 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 4389 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 4389 * (q * RQ q) = 4389 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 4389 * (2958 * RQ 2958) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 4389 k1
    omega
  have heq : e ≤ 8 := by
    by_contra hc
    have k1 : 25 ^ 9 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 4389 * 25 ^ 9 * RQ 25 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 4389 * 25 ^ 9 * RQ 25 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 25 1467 2 := List.mem_range'.mpr ⟨(q - 25) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3 ∨ (5 * q + 133 ≤ PF b1 b2 b3 ∧ (
    (22 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 20025225 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (19, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 25 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 27 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 29 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 31 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 33 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 20025225 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 20025225 = PF b1 b2 b3 * (25 * 27 * 29 * 31 * 33) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 25 ≤ q1 ^ f1 by omega)) (show 27 ≤ q2 ^ f2 by omega)) (show 29 ≤ q3 ^ f3 by omega)) (show 31 ≤ q4 ^ f4 by omega)) (show 33 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ 5 = PF b1 b2 b3 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ 4 = PF b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 4389 * 25 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 25 ≤ q1 ^ f1 by omega)
  have M2 : 4389 * 25 * 27 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 27 ≤ q2 ^ f2 by omega)
  have M3 : 4389 * 25 * 27 * 29 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 29 ≤ q3 ^ f3 by omega)
  have M4 : 4389 * 25 * 27 * 29 * 31 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 31 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 9771) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 69627) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 3411665) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 9771) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 69627) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 3411665) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A92

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H3_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  have prem0 := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A92.covB b1 b2 b3 q1 = true
  · simp [Erdos470S210A92.covB] at hcv
  · have hcv' : Erdos470S210A92.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A92.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A92.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A92.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
