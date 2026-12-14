import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 7 more primes, the first at least 25. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 60, small sums other than 2, 5, 6, 26, 59 come from divisors of 693) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A200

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

/- ### Subset sums grow along a coprime prime power (threshold 60) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 60 ≤ t → t + 60 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 26, 59]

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
  | 27 => [7, 9, 11]
  | 28 => [7, 21]
  | 29 => [1, 7, 21]
  | 30 => [9, 21]
  | 31 => [1, 9, 21]
  | 32 => [11, 21]
  | 33 => [33]
  | 34 => [1, 33]
  | 35 => [3, 11, 21]
  | 36 => [3, 33]
  | 37 => [1, 3, 33]
  | 38 => [1, 7, 9, 21]
  | 39 => [7, 11, 21]
  | 40 => [7, 33]
  | 41 => [1, 7, 33]
  | 42 => [9, 33]
  | 43 => [1, 9, 33]
  | 44 => [11, 33]
  | 45 => [1, 11, 33]
  | 46 => [1, 3, 9, 33]
  | 47 => [3, 11, 33]
  | 48 => [1, 3, 11, 33]
  | 49 => [7, 9, 33]
  | 50 => [1, 7, 9, 33]
  | 51 => [7, 11, 33]
  | 52 => [1, 7, 11, 33]
  | 53 => [9, 11, 33]
  | 54 => [21, 33]
  | 55 => [1, 21, 33]
  | 56 => [3, 9, 11, 33]
  | 57 => [3, 21, 33]
  | 58 => [1, 3, 21, 33]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | 59 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 60 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 693 % x = 0 ∧ x < 693 := by decide

private lemma shift_ok : ∀ b, b < 60 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 693 ∣ B) (hB : 693 ≤ B) (hb : b < 60) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 693 ≤ A) (hP0 : 693 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 119 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 120 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 60 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 60) q
  have hml := Nat.mod_lt (t - 60) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 60 ≤ a ∧ a ≤ 3 * q + 59 ∧
      (b < 60 → bad b = false) ∧ q * b + 60 ≤ t := by
    by_cases hbad : (t - 60) / q < 60 ∧ bad ((t - 60) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 60) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 60) / q) ≤ q * ((t - 60) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 60) / q - shf ((t - 60) / q)) =
          q * ((t - 60) / q) - q * shf ((t - 60) / q) := Nat.mul_sub _ _ _
      exact ⟨60 + (t - 60) % q + q * shf ((t - 60) / q), (t - 60) / q - shf ((t - 60) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨60 + (t - 60) % q, (t - 60) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 60) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 60 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 60 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 693 ≤ A) (hP0 : 693 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 119 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 120 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

private lemma grow' {A q : ℕ} (hA : 693 ≤ A) (hP0 : 693 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q)
    (h1 : 3 * q + 119 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 120 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1800 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 25 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 693 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1800 * A) = 1800 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1800 * (A * q ^ e) = (1800 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 693 ≤ A) (hP0 : 693 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q) (hs : 4 * q + 149 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 149 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 149 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 693 ≤ A) (hP0 : 693 ∣ A) (hP : PP A)
    (hr0 : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 37 ≤ r) (he : 0 < e)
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
  have h1 : 3 * r + 119 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 693 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 693 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 60 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 120) ||
    containedB [(60, S - P - 60)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  (decide (3 * min cap ((2 * A - 1) / d) + 119 + A ≤ S) &&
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
      PP A ∧ 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 693 ≤ A → 693 ∣ A → 37 ≤ lo + 2 * k →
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
    3 * r + 119 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 693 ≤ A) (hP0 : 693 ∣ A) (hP : PP A)
    (hr0 : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 693 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 693 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 60 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 693 ≤ A → 693 ∣ A → 25 ≤ lo → 37 ≤ lo + 2 * k →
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
    have hAq : 693 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^e * 11^e times 7 further primes, the first at least 25. -/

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

private lemma P0_le {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 693 ≤ PF b0 b1 b2 := by
  unfold PF
  calc (693 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 11 ^ b2 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 693 ∣ PF b0 b1 b2 := by
  unfold PF
  rw [show (693 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) * (q + 12)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b0 _b1 _b2 q : ℕ) : Bool :=
  (decide (3 ≤ b0) && decide (29 ≤ q)) ||
  ((b0 == 2 && q == 29) ||
  ((b0 == 2 && decide (33 ≤ q))))

private def caseOK (b0 b1 b2 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 q ||
  decide (SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 5 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 5) ||
  (decide (4 * q + 149 ≤ PF b0 b1 b2) && (
  (decide (14 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)))) ||
  gBB 5 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e)))

private def qsR (b0 b1 b2 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 6).all (fun e => caseOK b0 b1 b2 q e))

private def qsOK (b0 b1 b2 : ℕ) : Bool := qsR b0 b1 b2 25 181

private def boxOK (b0 b1 b2 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * 25932666375 < 10 ^ 21) || decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2) ||
    (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (11, b2)] && qsOK b0 b1 b2)

private def baseB (b0 b1 b2 : ℕ) : Bool := baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (11, b2)]

private lemma box_of {b0 b1 b2 : ℕ} (hb : baseB b0 b1 b2 = true) (hq : qsOK b0 b1 b2 = true) : boxOK b0 b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b0 b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 lo a = true) (h2 : qsR b0 b1 b2 (lo + 2 * a) c = true) : qsR b0 b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 q e : ℕ} (hk : 4 * q + 149 ≤ PF b0 b1 b2) (h : gBB 5 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true) : caseOK b0 b1 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 2 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 2 1 1 25 3 = true) := ⟨by decide +kernel⟩
private def H3 : PLift ((gtest 63737856 32589711 || gBB 3 43 30684531077922 63737856 32589711) = true) := ⟨by decide +kernel⟩
private def T4 : PLift (qloop (gBB 1) 2 99820 429 11170196970 177804337152 89523936117 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 11170196970 177804337152 89523936117 118 193 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 1) 2 11170196970 177804337152 89523936117 62 69 = true) := ⟨by decide +kernel⟩
private lemma O7 : gBB 2 69 11170196970 177804337152 89523936117 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 11170196970 177804337152 89523936117 62 99938 69 S6.down (qloop_seg (gBB 1) 2 11170196970 177804337152 89523936117 118 99820 193 S5.down T4.down))

private def H8 : PLift ((gtest 11915505358848 5998103719839 || gBB 2 69 166719357 11915505358848 5998103719839) = true) := ⟨by decide +kernel⟩
private def H9 : PLift ((gtest 798341473812480 401872949229213 || gBB 2 69 2488348 798341473812480 401872949229213) = true) := ⟨by decide +kernel⟩
private def E10 : PLift (eloop (gBB 2) 3 67 748403197022 2614769664 1336178151 97 20151121 20456441 = true) := ⟨by decide +kernel⟩
private def T11 : PLift (qloop (gBB 2) 3 99930 183 748403197022 2614769664 1336178151 = true) := ⟨by decide +kernel⟩
private def S12 : PLift (segQ (gBB 2) 3 748403197022 2614769664 1336178151 40 103 = true) := ⟨by decide +kernel⟩
private def S13 : PLift (segQ (gBB 2) 3 748403197022 2614769664 1336178151 10 83 = true) := ⟨by decide +kernel⟩
private def S14 : PLift (segQ (gBB 2) 3 748403197022 2614769664 1336178151 2 79 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segQ (gBB 2) 3 748403197022 2614769664 1336178151 5 69 = true) := ⟨by decide +kernel⟩
private def S16 : PLift (segQ (gBB 2) 3 748403197022 2614769664 1336178151 12 43 = true) := ⟨by decide +kernel⟩
private lemma O17 : gBB 3 43 748403197022 2614769664 1336178151 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 748403197022 2614769664 1336178151 12 99988 43 S16.down (qloop_seg (gBB 2) 3 748403197022 2614769664 1336178151 1 99987 67 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 748403197022) (num := 2614769664) (den := 1336178151) (q := 67) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 748403197022) (num := 2614769664) (den := 1336178151) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 177804337152 89523936117) O7) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 748403197022) (num := 2614769664) (den := 1336178151) (n := 98) (pw := 4489) (s := 4557) H8.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 748403197022) (num := 2614769664) (den := 1336178151) (n := 97) (pw := 300763) (s := 305320) H9.down E10.down)))) (qloop_seg (gBB 2) 3 748403197022 2614769664 1336178151 5 99982 69 S15.down (qloop_seg (gBB 2) 3 748403197022 2614769664 1336178151 2 99980 79 S14.down (qloop_seg (gBB 2) 3 748403197022 2614769664 1336178151 10 99970 83 S13.down (qloop_seg (gBB 2) 3 748403197022 2614769664 1336178151 40 99930 103 S12.down T11.down))))))

private def H18 : PLift ((gtest 107207073792 54783304191 || gBB 3 43 18253736512 107207073792 54783304191) = true) := ⟨by decide +kernel⟩
private def H19 : PLift ((gtest 4395491543040 2246115471831 || gBB 3 43 445213085 4395491543040 2246115471831) = true) := ⟨by decide +kernel⟩
private def H20 : PLift ((gtest 180215154782208 92090734345071 || gBB 3 43 10858855 180215154782208 92090734345071) = true) := ⟨by decide +kernel⟩
private def E21 : PLift (eloop (gBB 3) 4 41 1258065774194806 1517568 794871 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def H22 : PLift ((gtest 91054080 46897389 || gBB 3 61 21323148715166 91054080 46897389) = true) := ⟨by decide +kernel⟩
private def T23 : PLift (qloop (gBB 2) 3 99963 135 361409300257 5373708288 2766945951 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 2) 3 361409300257 5373708288 2766945951 23 89 = true) := ⟨by decide +kernel⟩
private def S25 : PLift (segQ (gBB 2) 3 361409300257 5373708288 2766945951 14 61 = true) := ⟨by decide +kernel⟩
private lemma O26 : gBB 3 61 361409300257 5373708288 2766945951 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 361409300257 5373708288 2766945951 14 99986 61 S25.down (qloop_seg (gBB 2) 3 361409300257 5373708288 2766945951 23 99963 89 S24.down T23.down))

private def H27 : PLift ((gtest 317050306560 163249811109 || gBB 3 61 6125581360 317050306560 163249811109) = true) := ⟨by decide +kernel⟩
private def H28 : PLift ((gtest 18705969604608 9631738855431 || gBB 3 61 103823412 18705969604608 9631738855431) = true) := ⟨by decide +kernel⟩
private def E29 : PLift (eloop (gBB 3) 4 59 1258065774194806 1517568 794871 96 714924299 727250580 = true) := ⟨by decide +kernel⟩
private def T30 : PLift (qloop (gBB 3) 4 99967 105 1258065774194806 1517568 794871 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 3) 4 1258065774194806 1517568 794871 22 61 = true) := ⟨by decide +kernel⟩
private def S32 : PLift (segQ (gBB 3) 4 1258065774194806 1517568 794871 8 43 = true) := ⟨by decide +kernel⟩
private def S33 : PLift (segQ (gBB 3) 4 1258065774194806 1517568 794871 1 39 = true) := ⟨by decide +kernel⟩
private lemma O34 : gBB 4 39 1258065774194806 1517568 794871 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 1258065774194806 1517568 794871 1 99999 39 S33.down (qloop_seg (gBB 3) 4 1258065774194806 1517568 794871 1 99998 41 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 1258065774194806) (num := 1517568) (den := 794871) (q := 41) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 99) (pw := 41) (s := 42) H3.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 2614769664 1336178151) O17) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 97) (pw := 68921) (s := 70644) H18.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 96) (pw := 2825761) (s := 2896405) H19.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 95) (pw := 115856201) (s := 118752606) H20.down E21.down)))))) (qloop_seg (gBB 3) 4 1258065774194806 1517568 794871 8 99990 43 S32.down (qloop_seg (gBB 3) 4 1258065774194806 1517568 794871 1 99989 59 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 1258065774194806) (num := 1517568) (den := 794871) (q := 59) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 99) (pw := 59) (s := 60) H22.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 98) (pw := 3481) (s := 3541) (rec_ok (a := gtest 5373708288 2766945951) O26) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 97) (pw := 205379) (s := 208920) H27.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 1258065774194806) (num := 1517568) (den := 794871) (n := 96) (pw := 12117361) (s := 12326281) H28.down E29.down))))) (qloop_seg (gBB 3) 4 1258065774194806 1517568 794871 22 99967 61 S31.down T30.down)))))

private def H35 : PLift ((gtest 56189952 29410227 || gBB 4 39 34001777680940 56189952 29410227) = true) := ⟨by decide +kernel⟩
private def H36 : PLift ((gtest 2079068160 1088178399 || gBB 4 39 918966964349 2079068160 1088178399) = true) := ⟨by decide +kernel⟩
private def H37 : PLift ((gtest 76925561856 40262600763 || gBB 4 39 24836944982 76925561856 40262600763) = true) := ⟨by decide +kernel⟩
private def H38 : PLift ((gtest 2846245828608 1489716228231 || gBB 4 39 671268783 2846245828608 1489716228231) = true) := ⟨by decide +kernel⟩
private def E39 : PLift (eloop (gBB 4) 5 37 46548433645207838 39936 21483 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def H40 : PLift ((gtest 1677312 880803 || gBB 4 43 1135327649883118 1677312 880803) = true) := ⟨by decide +kernel⟩
private def T41 : PLift (qloop (gBB 3) 4 99971 101 27690918289832 68809728 36112923 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 3) 4 27690918289832 68809728 36112923 21 59 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 3) 4 27690918289832 68809728 36112923 8 43 = true) := ⟨by decide +kernel⟩
private lemma O44 : gBB 4 43 27690918289832 68809728 36112923 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 27690918289832 68809728 36112923 8 99992 43 S43.down (qloop_seg (gBB 3) 4 27690918289832 68809728 36112923 21 99971 59 S42.down T41.down))

private def H45 : PLift ((gtest 2821238784 1480629843 || gBB 4 43 675388250971 2821238784 1480629843) = true) := ⟨by decide +kernel⟩
private def H46 : PLift ((gtest 115670830080 60705823563 || gBB 4 43 16472884170 115670830080 60705823563) = true) := ⟨by decide +kernel⟩
private def H47 : PLift ((gtest 4742504073216 2488938766083 || gBB 4 43 401777662 4742504073216 2488938766083) = true) := ⟨by decide +kernel⟩
private def E48 : PLift (eloop (gBB 4) 5 41 46548433645207838 39936 21483 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T49 : PLift (qloop (gBB 4) 5 99977 79 46548433645207838 39936 21483 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 4) 5 46548433645207838 39936 21483 18 43 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 4) 5 46548433645207838 39936 21483 1 39 = true) := ⟨by decide +kernel⟩
private def S52 : PLift (segQ (gBB 4) 5 46548433645207838 39936 21483 2 33 = true) := ⟨by decide +kernel⟩
private lemma O53 : gBB 5 33 46548433645207838 39936 21483 = true :=
  gBB_succ (k := 4) (qloop_seg (gBB 4) 5 46548433645207838 39936 21483 2 99998 33 S52.down (qloop_seg (gBB 4) 5 46548433645207838 39936 21483 1 99997 37 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 46548433645207838) (num := 39936) (den := 21483) (q := 37) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 1517568 794871) O34) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 98) (pw := 1369) (s := 1407) H35.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 97) (pw := 50653) (s := 52060) H36.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 96) (pw := 1874161) (s := 1926221) H37.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 95) (pw := 69343957) (s := 71270178) H38.down E39.down)))))) (qloop_seg (gBB 4) 5 46548433645207838 39936 21483 1 99996 39 S51.down (qloop_seg (gBB 4) 5 46548433645207838 39936 21483 1 99995 41 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 46548433645207838) (num := 39936) (den := 21483) (q := 41) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 99) (pw := 41) (s := 42) H40.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 68809728 36112923) O44) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 97) (pw := 68921) (s := 70644) H45.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 96) (pw := 2825761) (s := 2896405) H46.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 46548433645207838) (num := 39936) (den := 21483) (n := 95) (pw := 115856201) (s := 118752606) H47.down E48.down)))))) (qloop_seg (gBB 4) 5 46548433645207838 39936 21483 18 99977 43 S50.down T49.down)))))

private def C54 : PLift (caseOK 2 1 1 31 2 = true) := ⟨by decide +kernel⟩
private def C55 : PLift (caseOK 2 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C56 : PLift (caseOK 2 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C57 : PLift (caseOK 2 1 1 31 5 = true) := ⟨by decide +kernel⟩
private def C58 : PLift (caseOK 2 1 1 31 6 = true) := ⟨by decide +kernel⟩
private lemma QH59 : qsR 2 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O53)
    · exact C54.down
    · exact C55.down
    · exact C56.down
    · exact C57.down
    · exact C58.down
  show (smallDiv 31 || (List.range' 1 6).all (fun e => caseOK 2 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS60 : PLift (qsR 2 1 1 33 177 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 2 1 1 = true) := ⟨box_of XB1.down (qs_split 25 3 178 QS2.down (qs_split 31 1 177 QH59 QS60.down))⟩

private def X1 : PLift (boxOK 2 1 2 = true) := ⟨by decide +kernel⟩
private def XB61 : PLift (baseB 2 1 3 = true) := ⟨by decide +kernel⟩
private def QS62 : PLift (qsR 2 1 3 25 3 = true) := ⟨by decide +kernel⟩
private def T63 : PLift (qloop (gBB 2) 3 99950 169 155182653780 12589744128 6444019197 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 2) 3 155182653780 12589744128 6444019197 40 89 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segQ (gBB 2) 3 155182653780 12589744128 6444019197 10 69 = true) := ⟨by decide +kernel⟩
private lemma O66 : gBB 3 69 155182653780 12589744128 6444019197 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 155182653780 12589744128 6444019197 10 99990 69 S65.down (qloop_seg (gBB 2) 3 155182653780 12589744128 6444019197 40 99950 89 S64.down T63.down))

private def H67 : PLift ((gtest 843697999872 431749286199 || gBB 3 69 2316159011 843697999872 431749286199) = true) := ⟨by decide +kernel⟩
private def H68 : PLift ((gtest 56527951134720 28927202175333 || gBB 3 69 34569537 56527951134720 28927202175333) = true) := ⟨by decide +kernel⟩
private def E69 : PLift (eloop (gBB 3) 4 67 10397237803262 185143296 96179391 97 20151121 20456441 = true) := ⟨by decide +kernel⟩
private def T70 : PLift (qloop (gBB 3) 4 99955 129 10397237803262 185143296 96179391 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 3) 4 10397237803262 185143296 96179391 30 69 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 3) 4 10397237803262 185143296 96179391 4 59 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segQ (gBB 3) 4 10397237803262 185143296 96179391 10 39 = true) := ⟨by decide +kernel⟩
private lemma O74 : gBB 4 39 10397237803262 185143296 96179391 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 10397237803262 185143296 96179391 10 99990 39 S73.down (qloop_seg (gBB 3) 4 10397237803262 185143296 96179391 4 99986 59 S72.down (qloop_seg (gBB 3) 4 10397237803262 185143296 96179391 1 99985 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 10397237803262) (num := 185143296) (den := 96179391) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 10397237803262) (num := 185143296) (den := 96179391) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 12589744128 6444019197) O66) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 10397237803262) (num := 185143296) (den := 96179391) (n := 98) (pw := 4489) (s := 4557) H67.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 10397237803262) (num := 185143296) (den := 96179391) (n := 97) (pw := 300763) (s := 305320) H68.down E69.down)))) (qloop_seg (gBB 3) 4 10397237803262 185143296 96179391 30 99955 69 S71.down T70.down))))

private def H75 : PLift ((gtest 6855174144 3558637467 || gBB 4 39 281006427115 6855174144 3558637467) = true) := ⟨by decide +kernel⟩
private def H76 : PLift ((gtest 253646315520 131669586279 || gBB 4 39 7594768300 253646315520 131669586279) = true) := ⟨by decide +kernel⟩
private def H77 : PLift ((gtest 9384918546432 4871774692323 || gBB 4 39 205264008 9384918546432 4871774692323) = true) := ⟨by decide +kernel⟩
private def E78 : PLift (eloop (gBB 4) 5 37 384697798720725 4872192 2599443 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T79 : PLift (qloop (gBB 4) 5 99972 89 384697798720725 4872192 2599443 = true) := ⟨by decide +kernel⟩
private def S80 : PLift (segQ (gBB 4) 5 384697798720725 4872192 2599443 15 59 = true) := ⟨by decide +kernel⟩
private def S81 : PLift (segQ (gBB 4) 5 384697798720725 4872192 2599443 10 39 = true) := ⟨by decide +kernel⟩
private def S82 : PLift (segQ (gBB 4) 5 384697798720725 4872192 2599443 2 33 = true) := ⟨by decide +kernel⟩
private lemma O83 : gBB 5 33 384697798720725 4872192 2599443 = true :=
  gBB_succ (k := 4) (qloop_seg (gBB 4) 5 384697798720725 4872192 2599443 2 99998 33 S82.down (qloop_seg (gBB 4) 5 384697798720725 4872192 2599443 1 99997 37 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 384697798720725) (num := 4872192) (den := 2599443) (q := 37) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 384697798720725) (num := 4872192) (den := 2599443) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 185143296 96179391) O74) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 384697798720725) (num := 4872192) (den := 2599443) (n := 98) (pw := 1369) (s := 1407) H75.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 384697798720725) (num := 4872192) (den := 2599443) (n := 97) (pw := 50653) (s := 52060) H76.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 384697798720725) (num := 4872192) (den := 2599443) (n := 96) (pw := 1874161) (s := 1926221) H77.down E78.down))))) (qloop_seg (gBB 4) 5 384697798720725 4872192 2599443 10 99987 39 S81.down (qloop_seg (gBB 4) 5 384697798720725 4872192 2599443 15 99972 59 S80.down T79.down))))

private def C84 : PLift (caseOK 2 1 3 31 2 = true) := ⟨by decide +kernel⟩
private def C85 : PLift (caseOK 2 1 3 31 3 = true) := ⟨by decide +kernel⟩
private def C86 : PLift (caseOK 2 1 3 31 4 = true) := ⟨by decide +kernel⟩
private def C87 : PLift (caseOK 2 1 3 31 5 = true) := ⟨by decide +kernel⟩
private def C88 : PLift (caseOK 2 1 3 31 6 = true) := ⟨by decide +kernel⟩
private lemma QH89 : qsR 2 1 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O83)
    · exact C84.down
    · exact C85.down
    · exact C86.down
    · exact C87.down
    · exact C88.down
  show (smallDiv 31 || (List.range' 1 6).all (fun e => caseOK 2 1 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS90 : PLift (qsR 2 1 3 33 177 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 2 1 3 = true) := ⟨box_of XB61.down (qs_split 25 3 178 QS62.down (qs_split 31 1 177 QH89 QS90.down))⟩

private def XB91 : PLift (baseB 2 1 4 = true) := ⟨by decide +kernel⟩
private def QS92 : PLift (qsR 2 1 4 25 3 = true) := ⟨by decide +kernel⟩
private def T93 : PLift (qloop (gBB 2) 3 99908 233 20110711418 97761730560 49724745147 = true) := ⟨by decide +kernel⟩
private def S94 : PLift (segQ (gBB 2) 3 20110711418 97761730560 49724745147 53 127 = true) := ⟨by decide +kernel⟩
private def S95 : PLift (segQ (gBB 2) 3 20110711418 97761730560 49724745147 12 103 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 2) 3 20110711418 97761730560 49724745147 12 79 = true) := ⟨by decide +kernel⟩
private def S97 : PLift (segQ (gBB 2) 3 20110711418 97761730560 49724745147 15 49 = true) := ⟨by decide +kernel⟩
private lemma O98 : gBB 3 49 20110711418 97761730560 49724745147 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 20110711418 97761730560 49724745147 15 99985 49 S97.down (qloop_seg (gBB 2) 3 20110711418 97761730560 49724745147 12 99973 79 S96.down (qloop_seg (gBB 2) 3 20110711418 97761730560 49724745147 12 99961 103 S95.down (qloop_seg (gBB 2) 3 20110711418 97761730560 49724745147 53 99908 127 S94.down T93.down))))

private def H99 : PLift ((gtest 4596838039040 2337063021909 || gBB 3 49 427887476 4596838039040 2337063021909) = true) := ⟨by decide +kernel⟩
private def H100 : PLift ((gtest 216053424537600 109841962029723 || gBB 3 49 9103988 216053424537600 109841962029723) = true) := ⟨by decide +kernel⟩
private def E101 : PLift (eloop (gBB 3) 4 47 945203436660 2036702720 1057973301 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T102 : PLift (qloop (gBB 2) 3 99938 185 16020397231 122202163200 62420424759 = true) := ⟨by decide +kernel⟩
private def S103 : PLift (segQ (gBB 2) 3 16020397231 122202163200 62420424759 53 79 = true) := ⟨by decide +kernel⟩
private def S104 : PLift (segQ (gBB 2) 3 16020397231 122202163200 62420424759 9 61 = true) := ⟨by decide +kernel⟩
private lemma O105 : gBB 3 61 16020397231 122202163200 62420424759 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 16020397231 122202163200 62420424759 9 99991 61 S104.down (qloop_seg (gBB 2) 3 16020397231 122202163200 62420424759 53 99938 79 S103.down T102.down))

private def H106 : PLift ((gtest 7211964331520 3682805060781 || gBB 3 61 271532156 7211964331520 3682805060781) = true) := ⟨by decide +kernel⟩
private def E107 : PLift (eloop (gBB 3) 4 59 945203436660 2036702720 1057973301 98 205379 208920 = true) := ⟨by decide +kernel⟩
private def T108 : PLift (qloop (gBB 2) 3 99950 169 14107513980 138495784960 70884211167 = true) := ⟨by decide +kernel⟩
private def S109 : PLift (segQ (gBB 2) 3 14107513980 138495784960 70884211167 33 103 = true) := ⟨by decide +kernel⟩
private def S110 : PLift (segQ (gBB 2) 3 14107513980 138495784960 70884211167 17 69 = true) := ⟨by decide +kernel⟩
private lemma O111 : gBB 3 69 14107513980 138495784960 70884211167 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 14107513980 138495784960 70884211167 17 99983 69 S110.down (qloop_seg (gBB 2) 3 14107513980 138495784960 70884211167 33 99950 103 S109.down T108.down))

private def H112 : PLift ((gtest 9281254295040 4749242148189 || gBB 3 69 210559910 9281254295040 4749242148189) = true) := ⟨by decide +kernel⟩
private def E113 : PLift (eloop (gBB 3) 4 67 945203436660 2036702720 1057973301 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T114 : PLift (qloop (gBB 3) 4 99955 129 945203436660 2036702720 1057973301 = true) := ⟨by decide +kernel⟩
private def S115 : PLift (segQ (gBB 3) 4 945203436660 2036702720 1057973301 30 69 = true) := ⟨by decide +kernel⟩
private def S116 : PLift (segQ (gBB 3) 4 945203436660 2036702720 1057973301 3 61 = true) := ⟨by decide +kernel⟩
private def S117 : PLift (segQ (gBB 3) 4 945203436660 2036702720 1057973301 5 49 = true) := ⟨by decide +kernel⟩
private def S118 : PLift (segQ (gBB 3) 4 945203436660 2036702720 1057973301 4 39 = true) := ⟨by decide +kernel⟩
private lemma O119 : gBB 4 39 945203436660 2036702720 1057973301 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 945203436660 2036702720 1057973301 4 99996 39 S118.down (qloop_seg (gBB 3) 4 945203436660 2036702720 1057973301 1 99995 47 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (q := 47) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 97761730560 49724745147) O98) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (n := 98) (pw := 2209) (s := 2257) H99.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (n := 97) (pw := 103823) (s := 106080) H100.down E101.down)))) (qloop_seg (gBB 3) 4 945203436660 2036702720 1057973301 5 99990 49 S117.down (qloop_seg (gBB 3) 4 945203436660 2036702720 1057973301 1 99989 59 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (q := 59) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 122202163200 62420424759) O105) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (n := 98) (pw := 3481) (s := 3541) H106.down E107.down))) (qloop_seg (gBB 3) 4 945203436660 2036702720 1057973301 3 99986 61 S116.down (qloop_seg (gBB 3) 4 945203436660 2036702720 1057973301 1 99985 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 138495784960 70884211167) O111) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 945203436660) (num := 2036702720) (den := 1057973301) (n := 98) (pw := 4489) (s := 4557) H112.down E113.down))) (qloop_seg (gBB 3) 4 945203436660 2036702720 1057973301 30 99955 69 S115.down T114.down)))))))

private def H120 : PLift ((gtest 75411598080 39145012137 || gBB 4 39 25546038828 75411598080 39145012137) = true) := ⟨by decide +kernel⟩
private def H121 : PLift ((gtest 2790282726400 1448365449069 || gBB 4 39 690433481 2790282726400 1448365449069) = true) := ⟨by decide +kernel⟩
private def E122 : PLift (eloop (gBB 4) 5 37 34972527156429 53597440 28593873 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def T123 : PLift (qloop (gBB 4) 5 99972 89 34972527156429 53597440 28593873 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 4) 5 34972527156429 53597440 28593873 15 59 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 4) 5 34972527156429 53597440 28593873 6 47 = true) := ⟨by decide +kernel⟩
private def S126 : PLift (segQ (gBB 4) 5 34972527156429 53597440 28593873 4 39 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 4) 5 34972527156429 53597440 28593873 2 33 = true) := ⟨by decide +kernel⟩
private lemma O128 : gBB 5 33 34972527156429 53597440 28593873 = true :=
  gBB_succ (k := 4) (qloop_seg (gBB 4) 5 34972527156429 53597440 28593873 2 99998 33 S127.down (qloop_seg (gBB 4) 5 34972527156429 53597440 28593873 1 99997 37 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 34972527156429) (num := 53597440) (den := 28593873) (q := 37) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 34972527156429) (num := 53597440) (den := 28593873) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 2036702720 1057973301) O119) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 34972527156429) (num := 53597440) (den := 28593873) (n := 98) (pw := 1369) (s := 1407) H120.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 34972527156429) (num := 53597440) (den := 28593873) (n := 97) (pw := 50653) (s := 52060) H121.down E122.down)))) (qloop_seg (gBB 4) 5 34972527156429 53597440 28593873 4 99993 39 S126.down (qloop_seg (gBB 4) 5 34972527156429 53597440 28593873 6 99987 47 S125.down (qloop_seg (gBB 4) 5 34972527156429 53597440 28593873 15 99972 59 S124.down T123.down)))))

private def C129 : PLift (caseOK 2 1 4 31 2 = true) := ⟨by decide +kernel⟩
private def C130 : PLift (caseOK 2 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C131 : PLift (caseOK 2 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C132 : PLift (caseOK 2 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C133 : PLift (caseOK 2 1 4 31 6 = true) := ⟨by decide +kernel⟩
private lemma QH134 : qsR 2 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O128)
    · exact C129.down
    · exact C130.down
    · exact C131.down
    · exact C132.down
    · exact C133.down
  show (smallDiv 31 || (List.range' 1 6).all (fun e => caseOK 2 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS135 : PLift (qsR 2 1 4 33 177 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 2 1 4 = true) := ⟨box_of XB91.down (qs_split 25 3 178 QS92.down (qs_split 31 1 177 QH134 QS135.down))⟩

private def X4 : PLift (boxOK 2 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 2 1 6 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 2 1 7 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 2 1 8 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 2 2 1 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 2 2 2 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 2 2 3 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 2 2 4 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 2 2 5 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 2 2 6 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 2 2 7 = true) := ⟨by decide +kernel⟩
private def XB136 : PLift (baseB 2 3 1 = true) := ⟨by decide +kernel⟩
private def QS137 : PLift (qsR 2 3 1 25 3 = true) := ⟨by decide +kernel⟩
private def T138 : PLift (qloop (gBB 1) 2 99277 1551 3720448010 536612044800 268784833779 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 1) 2 3720448010 536612044800 268784833779 157 1237 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 1) 2 3720448010 536612044800 268784833779 114 1009 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 1) 2 3720448010 536612044800 268784833779 111 787 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 1) 2 3720448010 536612044800 268784833779 57 673 = true) := ⟨by decide +kernel⟩
private def S143 : PLift (segQ (gBB 1) 2 3720448010 536612044800 268784833779 284 105 = true) := ⟨by decide +kernel⟩
private lemma O144 : gBB 2 105 3720448010 536612044800 268784833779 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3720448010 536612044800 268784833779 284 99716 105 S143.down (qloop_seg (gBB 1) 2 3720448010 536612044800 268784833779 57 99659 673 S142.down (qloop_seg (gBB 1) 2 3720448010 536612044800 268784833779 111 99548 787 S141.down (qloop_seg (gBB 1) 2 3720448010 536612044800 268784833779 114 99434 1009 S140.down (qloop_seg (gBB 1) 2 3720448010 536612044800 268784833779 157 99277 1237 S139.down T138.down)))))

private def H145 : PLift ((gtest 55276200345600 27684837879237 || gBB 2 105 36120854 55276200345600 27684837879237) = true) := ⟨by decide +kernel⟩
private def E146 : PLift (eloop (gBB 2) 3 103 383206145048 5159731200 2609561493 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T147 : PLift (qloop (gBB 1) 2 99648 833 3017371220 660445593600 331414309611 = true) := ⟨by decide +kernel⟩
private def S148 : PLift (segQ (gBB 1) 2 3017371220 660445593600 331414309611 41 751 = true) := ⟨by decide +kernel⟩
private def S149 : PLift (segQ (gBB 1) 2 3017371220 660445593600 331414309611 165 421 = true) := ⟨by decide +kernel⟩
private def S150 : PLift (segQ (gBB 1) 2 3017371220 660445593600 331414309611 42 337 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 1) 2 3017371220 660445593600 331414309611 104 129 = true) := ⟨by decide +kernel⟩
private lemma O152 : gBB 2 129 3017371220 660445593600 331414309611 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3017371220 660445593600 331414309611 104 99896 129 S151.down (qloop_seg (gBB 1) 2 3017371220 660445593600 331414309611 42 99854 337 S150.down (qloop_seg (gBB 1) 2 3017371220 660445593600 331414309611 165 99689 421 S149.down (qloop_seg (gBB 1) 2 3017371220 660445593600 331414309611 41 99648 751 S148.down T147.down))))

private def H153 : PLift ((gtest 83881750118400 42089617320597 || gBB 2 129 23758828 83881750118400 42089617320597) = true) := ⟨by decide +kernel⟩
private def E154 : PLift (eloop (gBB 2) 3 127 383206145048 5159731200 2609561493 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T155 : PLift (qloop (gBB 1) 2 99767 619 2537789040 784279142400 394043785443 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 1) 2 2537789040 784279142400 394043785443 168 283 = true) := ⟨by decide +kernel⟩
private def S157 : PLift (segQ (gBB 1) 2 2537789040 784279142400 394043785443 65 153 = true) := ⟨by decide +kernel⟩
private lemma O158 : gBB 2 153 2537789040 784279142400 394043785443 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2537789040 784279142400 394043785443 65 99935 153 S157.down (qloop_seg (gBB 1) 2 2537789040 784279142400 394043785443 168 99767 283 S156.down T155.down))

private def H159 : PLift ((gtest 118431310233600 59500611601893 || gBB 2 153 16806549 118431310233600 59500611601893) = true) := ⟨by decide +kernel⟩
private def E160 : PLift (eloop (gBB 2) 3 151 383206145048 5159731200 2609561493 98 3442951 3465904 = true) := ⟨by decide +kernel⟩
private def T161 : PLift (qloop (gBB 1) 2 99785 589 2440803471 815237529600 409701154401 = true) := ⟨by decide +kernel⟩
private def S162 : PLift (segQ (gBB 1) 2 2440803471 815237529600 409701154401 159 271 = true) := ⟨by decide +kernel⟩
private def S163 : PLift (segQ (gBB 1) 2 2440803471 815237529600 409701154401 56 159 = true) := ⟨by decide +kernel⟩
private lemma O164 : gBB 2 159 2440803471 815237529600 409701154401 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2440803471 815237529600 409701154401 56 99944 159 S163.down (qloop_seg (gBB 1) 2 2440803471 815237529600 409701154401 159 99785 271 S162.down T161.down))

private def H165 : PLift ((gtest 127997451878400 64323081240957 || gBB 2 159 15546518 127997451878400 64323081240957) = true) := ⟨by decide +kernel⟩
private def E166 : PLift (eloop (gBB 2) 3 157 383206145048 5159731200 2609561493 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T167 : PLift (qloop (gBB 1) 2 99801 563 2350957945 846195916800 425358523359 = true) := ⟨by decide +kernel⟩
private def S168 : PLift (segQ (gBB 1) 2 2350957945 846195916800 425358523359 167 229 = true) := ⟨by decide +kernel⟩
private def S169 : PLift (segQ (gBB 1) 2 2350957945 846195916800 425358523359 32 165 = true) := ⟨by decide +kernel⟩
private lemma O170 : gBB 2 165 2350957945 846195916800 425358523359 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2350957945 846195916800 425358523359 32 99968 165 S169.down (qloop_seg (gBB 1) 2 2350957945 846195916800 425358523359 167 99801 229 S168.down T167.down))

private def H171 : PLift ((gtest 137935094169600 69333439307517 || gBB 2 165 14423054 137935094169600 69333439307517) = true) := ⟨by decide +kernel⟩
private def E172 : PLift (eloop (gBB 2) 3 163 383206145048 5159731200 2609561493 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T173 : PLift (qloop (gBB 2) 3 99860 349 383206145048 5159731200 2609561493 = true) := ⟨by decide +kernel⟩
private def S174 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 59 231 = true) := ⟨by decide +kernel⟩
private def S175 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 16 199 = true) := ⟨by decide +kernel⟩
private def S176 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 17 165 = true) := ⟨by decide +kernel⟩
private def S177 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 2 159 = true) := ⟨by decide +kernel⟩
private def S178 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 2 153 = true) := ⟨by decide +kernel⟩
private def S179 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 11 129 = true) := ⟨by decide +kernel⟩
private def S180 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 11 105 = true) := ⟨by decide +kernel⟩
private def S181 : PLift (segQ (gBB 2) 3 383206145048 5159731200 2609561493 17 69 = true) := ⟨by decide +kernel⟩
private lemma O182 : gBB 3 69 383206145048 5159731200 2609561493 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 17 99983 69 S181.down (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 1 99982 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 536612044800 268784833779) O144) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 98) (pw := 10609) (s := 10713) H145.down E146.down))) (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 11 99971 105 S180.down (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 1 99970 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 660445593600 331414309611) O152) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 98) (pw := 16129) (s := 16257) H153.down E154.down))) (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 11 99959 129 S179.down (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 1 99958 151 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (q := 151) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 151) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 99) (pw := 151) (s := 152) (rec_ok (a := gtest 784279142400 394043785443) O158) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 151) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 98) (pw := 22801) (s := 22953) H159.down E160.down))) (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 2 99956 153 S178.down (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 1 99955 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 815237529600 409701154401) O164) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 98) (pw := 24649) (s := 24807) H165.down E166.down))) (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 2 99953 159 S177.down (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 1 99952 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 846195916800 425358523359) O170) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 383206145048) (num := 5159731200) (den := 2609561493) (n := 98) (pw := 26569) (s := 26733) H171.down E172.down))) (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 17 99935 165 S176.down (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 16 99919 199 S175.down (qloop_seg (gBB 2) 3 383206145048 5159731200 2609561493 59 99860 231 S174.down T173.down)))))))))))))

private def H183 : PLift ((gtest 345777868800 174840620031 || gBB 3 69 5719494702 345777868800 174840620031) = true) := ⟨by decide +kernel⟩
private def H184 : PLift ((gtest 23167193088000 11714321542077 || gBB 3 69 85365592 23167193088000 11714321542077) = true) := ⟨by decide +kernel⟩
private def E185 : PLift (eloop (gBB 3) 4 67 25674811718261 75878400 38948679 97 20151121 20456441 = true) := ⟨by decide +kernel⟩
private def T186 : PLift (qloop (gBB 1) 2 99680 745 3155316666 631308288000 316925401023 = true) := ⟨by decide +kernel⟩
private def S187 : PLift (segQ (gBB 1) 2 3155316666 631308288000 316925401023 162 421 = true) := ⟨by decide +kernel⟩
private def S188 : PLift (segQ (gBB 1) 2 3155316666 631308288000 316925401023 54 313 = true) := ⟨by decide +kernel⟩
private def S189 : PLift (segQ (gBB 1) 2 3155316666 631308288000 316925401023 104 105 = true) := ⟨by decide +kernel⟩
private lemma O190 : gBB 2 105 3155316666 631308288000 316925401023 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3155316666 631308288000 316925401023 104 99896 105 S189.down (qloop_seg (gBB 1) 2 3155316666 631308288000 316925401023 54 99842 313 S188.down (qloop_seg (gBB 1) 2 3155316666 631308288000 316925401023 162 99680 421 S187.down T186.down)))

private def H191 : PLift ((gtest 65030823936000 32643316305369 || gBB 2 105 30634142 65030823936000 32643316305369) = true) := ⟨by decide +kernel⟩
private def E192 : PLift (eloop (gBB 2) 3 103 324997616686 6070272000 3076945641 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T193 : PLift (qloop (gBB 1) 2 99808 513 2559036351 776994816000 390772096407 = true) := ⟨by decide +kernel⟩
private def S194 : PLift (segQ (gBB 1) 2 2559036351 776994816000 390772096407 115 283 = true) := ⟨by decide +kernel⟩
private def S195 : PLift (segQ (gBB 1) 2 2559036351 776994816000 390772096407 77 129 = true) := ⟨by decide +kernel⟩
private lemma O196 : gBB 2 129 2559036351 776994816000 390772096407 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2559036351 776994816000 390772096407 77 99923 129 S195.down (qloop_seg (gBB 1) 2 2559036351 776994816000 390772096407 115 99808 283 S194.down T193.down))

private def H197 : PLift ((gtest 98684411904000 49628056243689 || gBB 2 129 20149892 98684411904000 49628056243689) = true) := ⟨by decide +kernel⟩
private def E198 : PLift (eloop (gBB 2) 3 127 324997616686 6070272000 3076945641 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T199 : PLift (qloop (gBB 2) 3 99895 291 324997616686 6070272000 3076945641 = true) := ⟨by decide +kernel⟩
private def S200 : PLift (segQ (gBB 2) 3 324997616686 6070272000 3076945641 64 163 = true) := ⟨by decide +kernel⟩
private def S201 : PLift (segQ (gBB 2) 3 324997616686 6070272000 3076945641 17 129 = true) := ⟨by decide +kernel⟩
private def S202 : PLift (segQ (gBB 2) 3 324997616686 6070272000 3076945641 11 105 = true) := ⟨by decide +kernel⟩
private def S203 : PLift (segQ (gBB 2) 3 324997616686 6070272000 3076945641 11 81 = true) := ⟨by decide +kernel⟩
private lemma O204 : gBB 3 81 324997616686 6070272000 3076945641 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 324997616686 6070272000 3076945641 11 99989 81 S203.down (qloop_seg (gBB 2) 3 324997616686 6070272000 3076945641 1 99988 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 324997616686) (num := 6070272000) (den := 3076945641) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 324997616686) (num := 6070272000) (den := 3076945641) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 631308288000 316925401023) O190) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 324997616686) (num := 6070272000) (den := 3076945641) (n := 98) (pw := 10609) (s := 10713) H191.down E192.down))) (qloop_seg (gBB 2) 3 324997616686 6070272000 3076945641 11 99977 105 S202.down (qloop_seg (gBB 2) 3 324997616686 6070272000 3076945641 1 99976 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 324997616686) (num := 6070272000) (den := 3076945641) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 324997616686) (num := 6070272000) (den := 3076945641) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 776994816000 390772096407) O196) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 324997616686) (num := 6070272000) (den := 3076945641) (n := 98) (pw := 16129) (s := 16257) H197.down E198.down))) (qloop_seg (gBB 2) 3 324997616686 6070272000 3076945641 17 99959 129 S201.down (qloop_seg (gBB 2) 3 324997616686 6070272000 3076945641 64 99895 163 S200.down T199.down))))))

private def H205 : PLift ((gtest 479627366400 243078705639 || gBB 3 81 4113893882 479627366400 243078705639) = true) := ⟨by decide +kernel⟩
private def H206 : PLift ((gtest 37890637824000 19203217745481 || gBB 3 81 52074606 37890637824000 19203217745481) = true) := ⟨by decide +kernel⟩
private def E207 : PLift (eloop (gBB 3) 4 79 25674811718261 75878400 38948679 97 38950081 39449441 = true) := ⟨by decide +kernel⟩
private def T208 : PLift (qloop (gBB 2) 3 99933 239 249270016682 7891353600 4011713937 = true) := ⟨by decide +kernel⟩
private def S209 : PLift (segQ (gBB 2) 3 249270016682 7891353600 4011713937 41 157 = true) := ⟨by decide +kernel⟩
private def S210 : PLift (segQ (gBB 2) 3 249270016682 7891353600 4011713937 26 105 = true) := ⟨by decide +kernel⟩
private lemma O211 : gBB 3 105 249270016682 7891353600 4011713937 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 249270016682 7891353600 4011713937 26 99974 105 S210.down (qloop_seg (gBB 2) 3 249270016682 7891353600 4011713937 41 99933 157 S209.down T208.down))

private def H212 : PLift ((gtest 812885299200 413206535511 || gBB 3 105 2420097249 812885299200 413206535511) = true) := ⟨by decide +kernel⟩
private def E213 : PLift (eloop (gBB 3) 4 103 25674811718261 75878400 38948679 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T214 : PLift (qloop (gBB 3) 4 99926 187 25674811718261 75878400 38948679 = true) := ⟨by decide +kernel⟩
private def S215 : PLift (segQ (gBB 3) 4 25674811718261 75878400 38948679 41 105 = true) := ⟨by decide +kernel⟩
private def S216 : PLift (segQ (gBB 3) 4 25674811718261 75878400 38948679 1 101 = true) := ⟨by decide +kernel⟩
private def S217 : PLift (segQ (gBB 3) 4 25674811718261 75878400 38948679 6 89 = true) := ⟨by decide +kernel⟩
private def S218 : PLift (segQ (gBB 3) 4 25674811718261 75878400 38948679 4 81 = true) := ⟨by decide +kernel⟩
private def S219 : PLift (segQ (gBB 3) 4 25674811718261 75878400 38948679 5 69 = true) := ⟨by decide +kernel⟩
private def S220 : PLift (segQ (gBB 3) 4 25674811718261 75878400 38948679 14 39 = true) := ⟨by decide +kernel⟩
private lemma O221 : gBB 4 39 25674811718261 75878400 38948679 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 14 99986 39 S220.down (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 1 99985 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 25674811718261) (num := 75878400) (den := 38948679) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 5159731200 2609561493) O182) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 98) (pw := 4489) (s := 4557) H183.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 97) (pw := 300763) (s := 305320) H184.down E185.down)))) (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 5 99980 69 S219.down (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 1 99979 79 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 25674811718261) (num := 75878400) (den := 38948679) (q := 79) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 6070272000 3076945641) O204) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 98) (pw := 6241) (s := 6321) H205.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 97) (pw := 493039) (s := 499360) H206.down E207.down)))) (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 4 99975 81 S218.down (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 6 99969 89 S217.down (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 1 99968 101 S216.down (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 1 99967 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 25674811718261) (num := 75878400) (den := 38948679) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 7891353600 4011713937) O211) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 25674811718261) (num := 75878400) (den := 38948679) (n := 98) (pw := 10609) (s := 10713) H212.down E213.down))) (qloop_seg (gBB 3) 4 25674811718261 75878400 38948679 41 99926 105 S215.down T214.down)))))))))

private def H222 : PLift ((gtest 2809497600 1441101123 || gBB 4 39 693913830223 2809497600 1441101123) = true) := ⟨by decide +kernel⟩
private def H223 : PLift ((gtest 103953408000 53320741551 || gBB 4 39 18754427843 103953408000 53320741551) = true) := ⟨by decide +kernel⟩
private def H224 : PLift ((gtest 3846278092800 1972867437387 || gBB 4 39 506876428 3846278092800 1972867437387) = true) := ⟨by decide +kernel⟩
private def E225 : PLift (eloop (gBB 4) 5 37 949968033575670 1996800 1052667 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def H226 : PLift ((gtest 83865600 43159347 || gBB 4 43 23169952038430 83865600 43159347) = true) := ⟨by decide +kernel⟩
private def T227 : PLift (qloop (gBB 2) 3 99886 297 8434638528 233953075200 118558726209 = true) := ⟨by decide +kernel⟩
private def S228 : PLift (segQ (gBB 2) 3 8434638528 233953075200 118558726209 70 157 = true) := ⟨by decide +kernel⟩
private def S229 : PLift (segQ (gBB 2) 3 8434638528 233953075200 118558726209 44 69 = true) := ⟨by decide +kernel⟩
private lemma O230 : gBB 3 69 8434638528 233953075200 118558726209 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 8434638528 233953075200 118558726209 44 99956 69 S229.down (qloop_seg (gBB 2) 3 8434638528 233953075200 118558726209 70 99886 157 S228.down T227.down))

private def H231 : PLift ((gtest 15678296524800 7943434656003 || gBB 3 69 125890127 15678296524800 7943434656003) = true) := ⟨by decide +kernel⟩
private def E232 : PLift (eloop (gBB 3) 4 67 565120781425 3440486400 1769533227 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T233 : PLift (qloop (gBB 2) 3 99902 271 7741380567 254595993600 129175925571 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 2) 3 7741380567 254595993600 129175925571 57 157 = true) := ⟨by decide +kernel⟩
private def S235 : PLift (segQ (gBB 2) 3 7741380567 254595993600 129175925571 41 75 = true) := ⟨by decide +kernel⟩
private lemma O236 : gBB 3 75 7741380567 254595993600 129175925571 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 7741380567 254595993600 129175925571 41 99959 75 S235.down (qloop_seg (gBB 2) 3 7741380567 254595993600 129175925571 57 99902 157 S234.down T233.down))

private def H237 : PLift ((gtest 18588948019200 9429842566683 || gBB 3 75 106046309 18588948019200 9429842566683) = true) := ⟨by decide +kernel⟩
private def E238 : PLift (eloop (gBB 3) 4 73 565120781425 3440486400 1769533227 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T239 : PLift (qloop (gBB 3) 4 99934 175 565120781425 3440486400 1769533227 = true) := ⟨by decide +kernel⟩
private def S240 : PLift (segQ (gBB 3) 4 565120781425 3440486400 1769533227 36 103 = true) := ⟨by decide +kernel⟩
private def S241 : PLift (segQ (gBB 3) 4 565120781425 3440486400 1769533227 14 75 = true) := ⟨by decide +kernel⟩
private def S242 : PLift (segQ (gBB 3) 4 565120781425 3440486400 1769533227 2 69 = true) := ⟨by decide +kernel⟩
private def S243 : PLift (segQ (gBB 3) 4 565120781425 3440486400 1769533227 12 43 = true) := ⟨by decide +kernel⟩
private lemma O244 : gBB 4 43 565120781425 3440486400 1769533227 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 565120781425 3440486400 1769533227 12 99988 43 S243.down (qloop_seg (gBB 3) 4 565120781425 3440486400 1769533227 1 99987 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 565120781425) (num := 3440486400) (den := 1769533227) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 565120781425) (num := 3440486400) (den := 1769533227) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 233953075200 118558726209) O230) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 565120781425) (num := 3440486400) (den := 1769533227) (n := 98) (pw := 4489) (s := 4557) H231.down E232.down))) (qloop_seg (gBB 3) 4 565120781425 3440486400 1769533227 2 99985 69 S242.down (qloop_seg (gBB 3) 4 565120781425 3440486400 1769533227 1 99984 73 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 565120781425) (num := 3440486400) (den := 1769533227) (q := 73) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 565120781425) (num := 3440486400) (den := 1769533227) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 254595993600 129175925571) O236) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 565120781425) (num := 3440486400) (den := 1769533227) (n := 98) (pw := 5329) (s := 5403) H237.down E238.down))) (qloop_seg (gBB 3) 4 565120781425 3440486400 1769533227 14 99970 75 S241.down (qloop_seg (gBB 3) 4 565120781425 3440486400 1769533227 36 99934 103 S240.down T239.down))))))

private def H245 : PLift ((gtest 141061939200 72550862307 || gBB 4 43 13783433693 141061939200 72550862307) = true) := ⟨by decide +kernel⟩
private def H246 : PLift ((gtest 5783541504000 2974585354587 || gBB 4 43 336181309 5783541504000 2974585354587) = true) := ⟨by decide +kernel⟩
private def E247 : PLift (eloop (gBB 4) 5 41 949968033575670 1996800 1052667 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def H248 : PLift ((gtest 95846400 49475349 || gBB 4 49 20212085820758 95846400 49475349) = true) := ⟨by decide +kernel⟩
private def T249 : PLift (qloop (gBB 2) 3 99915 239 6418572823 306460876800 155797874001 = true) := ⟨by decide +kernel⟩
private def S250 : PLift (segQ (gBB 2) 3 6418572823 306460876800 155797874001 56 127 = true) := ⟨by decide +kernel⟩
private def S251 : PLift (segQ (gBB 2) 3 6418572823 306460876800 155797874001 29 69 = true) := ⟨by decide +kernel⟩
private lemma O252 : gBB 3 69 6418572823 306460876800 155797874001 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6418572823 306460876800 155797874001 29 99971 69 S251.down (qloop_seg (gBB 2) 3 6418572823 306460876800 155797874001 56 99915 127 S250.down T249.down))

private def H253 : PLift ((gtest 20537385523200 10438457558067 || gBB 3 69 95799594 20537385523200 10438457558067) = true) := ⟨by decide +kernel⟩
private def E254 : PLift (eloop (gBB 3) 4 67 430044379165 4506777600 2325341403 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T255 : PLift (qloop (gBB 2) 3 99926 223 5891018892 333501542400 169749922419 = true) := ⟨by decide +kernel⟩
private def S256 : PLift (segQ (gBB 2) 3 5891018892 333501542400 169749922419 48 127 = true) := ⟨by decide +kernel⟩
private def S257 : PLift (segQ (gBB 2) 3 5891018892 333501542400 169749922419 26 75 = true) := ⟨by decide +kernel⟩
private lemma O258 : gBB 3 75 5891018892 333501542400 169749922419 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5891018892 333501542400 169749922419 26 99974 75 S257.down (qloop_seg (gBB 2) 3 5891018892 333501542400 169749922419 48 99926 127 S256.down T255.down))

private def H259 : PLift ((gtest 24350119372800 12391744336587 || gBB 3 75 80698888 24350119372800 12391744336587) = true) := ⟨by decide +kernel⟩
private def E260 : PLift (eloop (gBB 3) 4 73 430044379165 4506777600 2325341403 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T261 : PLift (qloop (gBB 3) 4 99946 157 430044379165 4506777600 2325341403 = true) := ⟨by decide +kernel⟩
private def S262 : PLift (segQ (gBB 3) 4 430044379165 4506777600 2325341403 41 75 = true) := ⟨by decide +kernel⟩
private def S263 : PLift (segQ (gBB 3) 4 430044379165 4506777600 2325341403 2 69 = true) := ⟨by decide +kernel⟩
private def S264 : PLift (segQ (gBB 3) 4 430044379165 4506777600 2325341403 9 49 = true) := ⟨by decide +kernel⟩
private lemma O265 : gBB 4 49 430044379165 4506777600 2325341403 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 430044379165 4506777600 2325341403 9 99991 49 S264.down (qloop_seg (gBB 3) 4 430044379165 4506777600 2325341403 1 99990 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 430044379165) (num := 4506777600) (den := 2325341403) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 430044379165) (num := 4506777600) (den := 2325341403) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 306460876800 155797874001) O252) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 430044379165) (num := 4506777600) (den := 2325341403) (n := 98) (pw := 4489) (s := 4557) H253.down E254.down))) (qloop_seg (gBB 3) 4 430044379165 4506777600 2325341403 2 99988 69 S263.down (qloop_seg (gBB 3) 4 430044379165 4506777600 2325341403 1 99987 73 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 430044379165) (num := 4506777600) (den := 2325341403) (q := 73) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 430044379165) (num := 4506777600) (den := 2325341403) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 333501542400 169749922419) O258) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 430044379165) (num := 4506777600) (den := 2325341403) (n := 98) (pw := 5329) (s := 5403) H259.down E260.down))) (qloop_seg (gBB 3) 4 430044379165 4506777600 2325341403 41 99946 75 S262.down T261.down)))))

private def H266 : PLift ((gtest 211820544000 109291045941 || gBB 4 49 9149880407 211820544000 109291045941) = true) := ⟨by decide +kernel⟩
private def E267 : PLift (eloop (gBB 4) 5 47 949968033575670 1996800 1052667 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def H268 : PLift ((gtest 119808000 62107353 || gBB 4 61 16101153111452 119808000 62107353) = true) := ⟨by decide +kernel⟩
private def T269 : PLift (qloop (gBB 2) 3 99940 189 4073147764 480805478400 245510366409 = true) := ⟨by decide +kernel⟩
private def S270 : PLift (segQ (gBB 2) 3 4073147764 480805478400 245510366409 31 127 = true) := ⟨by decide +kernel⟩
private def S271 : PLift (segQ (gBB 2) 3 4073147764 480805478400 245510366409 29 69 = true) := ⟨by decide +kernel⟩
private lemma O272 : gBB 3 69 4073147764 480805478400 245510366409 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 4073147764 480805478400 245510366409 29 99971 69 S271.down (qloop_seg (gBB 2) 3 4073147764 480805478400 245510366409 31 99940 127 S270.down T269.down))

private def H273 : PLift ((gtest 32221037721600 16449194549403 || gBB 3 69 60793250 32221037721600 16449194549403) = true) := ⟨by decide +kernel⟩
private def E274 : PLift (eloop (gBB 3) 4 67 272900900194 7070668800 3664333827 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T275 : PLift (qloop (gBB 3) 4 99962 137 272900900194 7070668800 3664333827 = true) := ⟨by decide +kernel⟩
private def S276 : PLift (segQ (gBB 3) 4 272900900194 7070668800 3664333827 34 69 = true) := ⟨by decide +kernel⟩
private def S277 : PLift (segQ (gBB 3) 4 272900900194 7070668800 3664333827 3 61 = true) := ⟨by decide +kernel⟩
private lemma O278 : gBB 4 61 272900900194 7070668800 3664333827 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 272900900194 7070668800 3664333827 3 99997 61 S277.down (qloop_seg (gBB 3) 4 272900900194 7070668800 3664333827 1 99996 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 272900900194) (num := 7070668800) (den := 3664333827) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 272900900194) (num := 7070668800) (den := 3664333827) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 480805478400 245510366409) O272) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 272900900194) (num := 7070668800) (den := 3664333827) (n := 98) (pw := 4489) (s := 4557) H273.down E274.down))) (qloop_seg (gBB 3) 4 272900900194 7070668800 3664333827 34 99962 69 S276.down T275.down)))

private def H279 : PLift ((gtest 417171456000 216195695793 || gBB 4 61 4625438986 417171456000 216195695793) = true) := ⟨by decide +kernel⟩
private def E280 : PLift (eloop (gBB 4) 5 59 949968033575670 1996800 1052667 97 12117361 12326281 = true) := ⟨by decide +kernel⟩
private def T281 : PLift (qloop (gBB 2) 3 99957 161 194227772147 10047897600 5148594297 = true) := ⟨by decide +kernel⟩
private def S282 : PLift (segQ (gBB 2) 3 194227772147 10047897600 5148594297 24 113 = true) := ⟨by decide +kernel⟩
private def S283 : PLift (segQ (gBB 2) 3 194227772147 10047897600 5148594297 19 75 = true) := ⟨by decide +kernel⟩
private lemma O284 : gBB 3 75 194227772147 10047897600 5148594297 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 194227772147 10047897600 5148594297 19 99981 75 S283.down (qloop_seg (gBB 2) 3 194227772147 10047897600 5148594297 24 99957 113 S282.down T281.down))

private def H285 : PLift ((gtest 733632307200 375847383681 || gBB 3 75 2660654412 733632307200 375847383681) = true) := ⟨by decide +kernel⟩
private def H286 : PLift ((gtest 53555294208000 27436859008713 || gBB 3 75 36447320 53555294208000 27436859008713) = true) := ⟨by decide +kernel⟩
private def E287 : PLift (eloop (gBB 3) 4 73 14178627366801 135782400 70528689 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T288 : PLift (qloop (gBB 3) 4 99970 129 14178627366801 135782400 70528689 = true) := ⟨by decide +kernel⟩
private def S289 : PLift (segQ (gBB 3) 4 14178627366801 135782400 70528689 27 75 = true) := ⟨by decide +kernel⟩
private def S290 : PLift (segQ (gBB 3) 4 14178627366801 135782400 70528689 2 69 = true) := ⟨by decide +kernel⟩
private lemma O291 : gBB 4 69 14178627366801 135782400 70528689 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 14178627366801 135782400 70528689 2 99998 69 S290.down (qloop_seg (gBB 3) 4 14178627366801 135782400 70528689 1 99997 73 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 14178627366801) (num := 135782400) (den := 70528689) (q := 73) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 14178627366801) (num := 135782400) (den := 70528689) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 10047897600 5148594297) O284) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 14178627366801) (num := 135782400) (den := 70528689) (n := 98) (pw := 5329) (s := 5403) H285.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 14178627366801) (num := 135782400) (den := 70528689) (n := 97) (pw := 389017) (s := 394420) H286.down E287.down)))) (qloop_seg (gBB 3) 4 14178627366801 135782400 70528689 27 99970 75 S289.down T288.down)))

private def H292 : PLift ((gtest 9099417600 4725422163 || gBB 4 69 211621303982 9099417600 4725422163) = true) := ⟨by decide +kernel⟩
private def H293 : PLift ((gtest 609662976000 316603284921 || gBB 4 69 3158526925 609662976000 316603284921) = true) := ⟨by decide +kernel⟩
private def E294 : PLift (eloop (gBB 4) 5 67 949968033575670 1996800 1052667 97 20151121 20456441 = true) := ⟨by decide +kernel⟩
private def T295 : PLift (qloop (gBB 4) 5 99962 109 949968033575670 1996800 1052667 = true) := ⟨by decide +kernel⟩
private def S296 : PLift (segQ (gBB 4) 5 949968033575670 1996800 1052667 20 69 = true) := ⟨by decide +kernel⟩
private def S297 : PLift (segQ (gBB 4) 5 949968033575670 1996800 1052667 3 61 = true) := ⟨by decide +kernel⟩
private def S298 : PLift (segQ (gBB 4) 5 949968033575670 1996800 1052667 5 49 = true) := ⟨by decide +kernel⟩
private def S299 : PLift (segQ (gBB 4) 5 949968033575670 1996800 1052667 2 43 = true) := ⟨by decide +kernel⟩
private def S300 : PLift (segQ (gBB 4) 5 949968033575670 1996800 1052667 1 39 = true) := ⟨by decide +kernel⟩
private def S301 : PLift (segQ (gBB 4) 5 949968033575670 1996800 1052667 2 33 = true) := ⟨by decide +kernel⟩
private lemma O302 : gBB 5 33 949968033575670 1996800 1052667 = true :=
  gBB_succ (k := 4) (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 2 99998 33 S301.down (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 1 99997 37 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 949968033575670) (num := 1996800) (den := 1052667) (q := 37) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 75878400 38948679) O221) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 98) (pw := 1369) (s := 1407) H222.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 97) (pw := 50653) (s := 52060) H223.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 96) (pw := 1874161) (s := 1926221) H224.down E225.down))))) (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 1 99996 39 S300.down (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 1 99995 41 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 949968033575670) (num := 1996800) (den := 1052667) (q := 41) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 99) (pw := 41) (s := 42) H226.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 3440486400 1769533227) O244) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 97) (pw := 68921) (s := 70644) H245.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 41) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 96) (pw := 2825761) (s := 2896405) H246.down E247.down))))) (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 2 99993 43 S299.down (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 1 99992 47 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 949968033575670) (num := 1996800) (den := 1052667) (q := 47) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 47) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 99) (pw := 47) (s := 48) H248.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 47) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 98) (pw := 2209) (s := 2257) (rec_ok (a := gtest 4506777600 2325341403) O265) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 47) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 97) (pw := 103823) (s := 106080) H266.down E267.down)))) (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 5 99987 49 S298.down (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 1 99986 59 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 949968033575670) (num := 1996800) (den := 1052667) (q := 59) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 59) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 99) (pw := 59) (s := 60) H268.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 59) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 98) (pw := 3481) (s := 3541) (rec_ok (a := gtest 7070668800 3664333827) O278) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 59) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 97) (pw := 205379) (s := 208920) H279.down E280.down)))) (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 3 99983 61 S297.down (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 1 99982 67 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 949968033575670) (num := 1996800) (den := 1052667) (q := 67) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 67) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 135782400 70528689) O291) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 67) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 98) (pw := 4489) (s := 4557) H292.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 67) (cap := 949968033575670) (num := 1996800) (den := 1052667) (n := 97) (pw := 300763) (s := 305320) H293.down E294.down)))) (qloop_seg (gBB 4) 5 949968033575670 1996800 1052667 20 99962 69 S296.down T295.down)))))))))))

private def C303 : PLift (caseOK 2 3 1 31 2 = true) := ⟨by decide +kernel⟩
private def C304 : PLift (caseOK 2 3 1 31 3 = true) := ⟨by decide +kernel⟩
private def C305 : PLift (caseOK 2 3 1 31 4 = true) := ⟨by decide +kernel⟩
private def C306 : PLift (caseOK 2 3 1 31 5 = true) := ⟨by decide +kernel⟩
private def C307 : PLift (caseOK 2 3 1 31 6 = true) := ⟨by decide +kernel⟩
private lemma QH308 : qsR 2 3 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 3 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O302)
    · exact C303.down
    · exact C304.down
    · exact C305.down
    · exact C306.down
    · exact C307.down
  show (smallDiv 31 || (List.range' 1 6).all (fun e => caseOK 2 3 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS309 : PLift (qsR 2 3 1 33 177 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 2 3 1 = true) := ⟨box_of XB136.down (qs_split 25 3 178 QS137.down (qs_split 31 1 177 QH308 QS309.down))⟩

private def X16 : PLift (boxOK 2 3 2 = true) := ⟨by decide +kernel⟩
private def XB310 : PLift (baseB 2 3 3 = true) := ⟨by decide +kernel⟩
private def QS311 : PLift (qsR 2 3 3 25 3 = true) := ⟨by decide +kernel⟩
private def T312 : PLift (qloop (gBB 4) 5 99951 131 7850975484096 243609600 127372707 = true) := ⟨by decide +kernel⟩
private def S313 : PLift (segQ (gBB 4) 5 7850975484096 243609600 127372707 29 73 = true) := ⟨by decide +kernel⟩
private def S314 : PLift (segQ (gBB 4) 5 7850975484096 243609600 127372707 20 33 = true) := ⟨by decide +kernel⟩
private lemma O315 : gBB 5 33 7850975484096 243609600 127372707 = true :=
  gBB_succ (k := 4) (qloop_seg (gBB 4) 5 7850975484096 243609600 127372707 20 99980 33 S314.down (qloop_seg (gBB 4) 5 7850975484096 243609600 127372707 29 99951 73 S313.down T312.down))

private def C316 : PLift (caseOK 2 3 3 31 2 = true) := ⟨by decide +kernel⟩
private def C317 : PLift (caseOK 2 3 3 31 3 = true) := ⟨by decide +kernel⟩
private def C318 : PLift (caseOK 2 3 3 31 4 = true) := ⟨by decide +kernel⟩
private def C319 : PLift (caseOK 2 3 3 31 5 = true) := ⟨by decide +kernel⟩
private def C320 : PLift (caseOK 2 3 3 31 6 = true) := ⟨by decide +kernel⟩
private lemma QH321 : qsR 2 3 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 3 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O315)
    · exact C316.down
    · exact C317.down
    · exact C318.down
    · exact C319.down
    · exact C320.down
  show (smallDiv 31 || (List.range' 1 6).all (fun e => caseOK 2 3 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS322 : PLift (qsR 2 3 3 33 177 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 2 3 3 = true) := ⟨box_of XB310.down (qs_split 25 3 178 QS311.down (qs_split 31 1 177 QH321 QS322.down))⟩

private def X18 : PLift (boxOK 2 3 4 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 2 3 5 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 2 3 6 = true) := ⟨by decide +kernel⟩
private def XB323 : PLift (baseB 2 4 1 = true) := ⟨by decide +kernel⟩
private def QS324 : PLift (qsR 2 4 1 25 3 = true) := ⟨by decide +kernel⟩
private def T325 : PLift (qloop (gBB 1) 2 99686 757 431053031 4624770269184 2319900167277 = true) := ⟨by decide +kernel⟩
private def S326 : PLift (segQ (gBB 1) 2 431053031 4624770269184 2319900167277 63 631 = true) := ⟨by decide +kernel⟩
private def S327 : PLift (segQ (gBB 1) 2 431053031 4624770269184 2319900167277 251 129 = true) := ⟨by decide +kernel⟩
private lemma O328 : gBB 2 129 431053031 4624770269184 2319900167277 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 431053031 4624770269184 2319900167277 251 99749 129 S327.down (qloop_seg (gBB 1) 2 431053031 4624770269184 2319900167277 63 99686 631 S326.down T325.down))

private def H329 : PLift ((gtest 587381955204096 294627321244179 || gBB 2 129 3394118 587381955204096 294627321244179) = true) := ⟨by decide +kernel⟩
private def E330 : PLift (eloop (gBB 2) 3 127 54743735006 36131017728 18266930451 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T331 : PLift (qloop (gBB 1) 2 99742 669 362541291 5491914694656 2758306498101 = true) := ⟨by decide +kernel⟩
private def S332 : PLift (segQ (gBB 1) 2 362541291 5491914694656 2758306498101 91 487 = true) := ⟨by decide +kernel⟩
private def S333 : PLift (segQ (gBB 1) 2 362541291 5491914694656 2758306498101 167 153 = true) := ⟨by decide +kernel⟩
private lemma O334 : gBB 2 153 362541291 5491914694656 2758306498101 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 362541291 5491914694656 2758306498101 167 99833 153 S333.down (qloop_seg (gBB 1) 2 362541291 5491914694656 2758306498101 91 99742 487 S332.down T331.down))

private def E335 : PLift (eloop (gBB 2) 3 151 54743735006 36131017728 18266930451 99 22801 22953 = true) := ⟨by decide +kernel⟩
private def T336 : PLift (qloop (gBB 1) 2 99763 633 348686210 5708700801024 2867908080807 = true) := ⟨by decide +kernel⟩
private def S337 : PLift (segQ (gBB 1) 2 348686210 5708700801024 2867908080807 73 487 = true) := ⟨by decide +kernel⟩
private def S338 : PLift (segQ (gBB 1) 2 348686210 5708700801024 2867908080807 164 159 = true) := ⟨by decide +kernel⟩
private lemma O339 : gBB 2 159 348686210 5708700801024 2867908080807 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 348686210 5708700801024 2867908080807 164 99836 159 S338.down (qloop_seg (gBB 1) 2 348686210 5708700801024 2867908080807 73 99763 487 S337.down T336.down))

private def E340 : PLift (eloop (gBB 2) 3 157 54743735006 36131017728 18266930451 99 24649 24807 = true) := ⟨by decide +kernel⟩
private def T341 : PLift (qloop (gBB 1) 2 99781 603 335851135 5925486907392 2977509663513 = true) := ⟨by decide +kernel⟩
private def S342 : PLift (segQ (gBB 1) 2 335851135 5925486907392 2977509663513 58 487 = true) := ⟨by decide +kernel⟩
private def S343 : PLift (segQ (gBB 1) 2 335851135 5925486907392 2977509663513 161 165 = true) := ⟨by decide +kernel⟩
private lemma O344 : gBB 2 165 335851135 5925486907392 2977509663513 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 335851135 5925486907392 2977509663513 161 99839 165 S343.down (qloop_seg (gBB 1) 2 335851135 5925486907392 2977509663513 58 99781 487 S342.down T341.down))

private def E345 : PLift (eloop (gBB 2) 3 163 54743735006 36131017728 18266930451 99 26569 26733 = true) := ⟨by decide +kernel⟩
private def T346 : PLift (qloop (gBB 2) 3 99855 359 54743735006 36131017728 18266930451 = true) := ⟨by decide +kernel⟩
private def S347 : PLift (segQ (gBB 2) 3 54743735006 36131017728 18266930451 65 229 = true) := ⟨by decide +kernel⟩
private def S348 : PLift (segQ (gBB 2) 3 54743735006 36131017728 18266930451 15 199 = true) := ⟨by decide +kernel⟩
private def S349 : PLift (segQ (gBB 2) 3 54743735006 36131017728 18266930451 17 165 = true) := ⟨by decide +kernel⟩
private def S350 : PLift (segQ (gBB 2) 3 54743735006 36131017728 18266930451 2 159 = true) := ⟨by decide +kernel⟩
private def S351 : PLift (segQ (gBB 2) 3 54743735006 36131017728 18266930451 2 153 = true) := ⟨by decide +kernel⟩
private def S352 : PLift (segQ (gBB 2) 3 54743735006 36131017728 18266930451 11 129 = true) := ⟨by decide +kernel⟩
private def S353 : PLift (segQ (gBB 2) 3 54743735006 36131017728 18266930451 29 69 = true) := ⟨by decide +kernel⟩
private lemma O354 : gBB 3 69 54743735006 36131017728 18266930451 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 29 99971 69 S353.down (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 1 99970 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 4624770269184 2319900167277) O328) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (n := 98) (pw := 16129) (s := 16257) H329.down E330.down))) (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 11 99959 129 S352.down (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 1 99958 151 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (q := 151) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 151) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (n := 99) (pw := 151) (s := 152) (rec_ok (a := gtest 5491914694656 2758306498101) O334) E335.down)) (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 2 99956 153 S351.down (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 1 99955 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 5708700801024 2867908080807) O339) E340.down)) (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 2 99953 159 S350.down (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 1 99952 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 54743735006) (num := 36131017728) (den := 18266930451) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 5925486907392 2977509663513) O344) E345.down)) (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 17 99935 165 S349.down (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 15 99920 199 S348.down (qloop_seg (gBB 2) 3 54743735006 36131017728 18266930451 65 99855 229 S347.down T346.down)))))))))))

private def H355 : PLift ((gtest 2421309526272 1223884340217 || gBB 3 69 817070671 2421309526272 1223884340217) = true) := ⟨by decide +kernel⟩
private def E356 : PLift (eloop (gBB 3) 4 67 3667830245465 531338496 272640753 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T357 : PLift (qloop (gBB 1) 2 99669 767 450759523 4420736286720 2218477807161 = true) := ⟨by decide +kernel⟩
private def S358 : PLift (segQ (gBB 1) 2 450759523 4420736286720 2218477807161 134 499 = true) := ⟨by decide +kernel⟩
private def S359 : PLift (segQ (gBB 1) 2 450759523 4420736286720 2218477807161 197 105 = true) := ⟨by decide +kernel⟩
private lemma O360 : gBB 2 105 450759523 4420736286720 2218477807161 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 450759523 4420736286720 2218477807161 197 99803 105 S359.down (qloop_seg (gBB 1) 2 450759523 4420736286720 2218477807161 134 99669 499 S358.down T357.down))

private def H361 : PLift ((gtest 455378344611840 228503214137583 || gBB 2 105 4376306 455378344611840 228503214137583) = true) := ⟨by decide +kernel⟩
private def E362 : PLift (eloop (gBB 2) 3 103 46428230955 42507079680 21538619487 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T363 : PLift (qloop (gBB 1) 2 99791 547 365576621 5440906199040 2735404674849 = true) := ⟨by decide +kernel⟩
private def S364 : PLift (segQ (gBB 1) 2 365576621 5440906199040 2735404674849 69 409 = true) := ⟨by decide +kernel⟩
private def S365 : PLift (segQ (gBB 1) 2 365576621 5440906199040 2735404674849 140 129 = true) := ⟨by decide +kernel⟩
private lemma O366 : gBB 2 129 365576621 5440906199040 2735404674849 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 365576621 5440906199040 2735404674849 140 99860 129 S365.down (qloop_seg (gBB 1) 2 365576621 5440906199040 2735404674849 69 99791 409 S364.down T363.down))

private def H367 : PLift ((gtest 691037594357760 347396393705823 || gBB 2 129 2878556 691037594357760 347396393705823) = true) := ⟨by decide +kernel⟩
private def E368 : PLift (eloop (gBB 2) 3 127 46428230955 42507079680 21538619487 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T369 : PLift (qloop (gBB 2) 3 99891 299 46428230955 42507079680 21538619487 = true) := ⟨by decide +kernel⟩
private def S370 : PLift (segQ (gBB 2) 3 46428230955 42507079680 21538619487 68 163 = true) := ⟨by decide +kernel⟩
private def S371 : PLift (segQ (gBB 2) 3 46428230955 42507079680 21538619487 17 129 = true) := ⟨by decide +kernel⟩
private def S372 : PLift (segQ (gBB 2) 3 46428230955 42507079680 21538619487 11 105 = true) := ⟨by decide +kernel⟩
private def S373 : PLift (segQ (gBB 2) 3 46428230955 42507079680 21538619487 11 81 = true) := ⟨by decide +kernel⟩
private lemma O374 : gBB 3 81 46428230955 42507079680 21538619487 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 46428230955 42507079680 21538619487 11 99989 81 S373.down (qloop_seg (gBB 2) 3 46428230955 42507079680 21538619487 1 99988 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 46428230955) (num := 42507079680) (den := 21538619487) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 46428230955) (num := 42507079680) (den := 21538619487) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 4420736286720 2218477807161) O360) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 46428230955) (num := 42507079680) (den := 21538619487) (n := 98) (pw := 10609) (s := 10713) H361.down E362.down))) (qloop_seg (gBB 2) 3 46428230955 42507079680 21538619487 11 99977 105 S372.down (qloop_seg (gBB 2) 3 46428230955 42507079680 21538619487 1 99976 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 46428230955) (num := 42507079680) (den := 21538619487) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 46428230955) (num := 42507079680) (den := 21538619487) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 5440906199040 2735404674849) O366) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 46428230955) (num := 42507079680) (den := 21538619487) (n := 98) (pw := 16129) (s := 16257) H367.down E368.down))) (qloop_seg (gBB 2) 3 46428230955 42507079680 21538619487 17 99959 129 S371.down (qloop_seg (gBB 2) 3 46428230955 42507079680 21538619487 68 99891 163 S370.down T369.down))))))

private def H375 : PLift ((gtest 3358590633216 1701550939473 || gBB 3 81 587699126 3358590633216 1701550939473) = true) := ⟨by decide +kernel⟩
private def E376 : PLift (eloop (gBB 3) 4 79 3667830245465 531338496 272640753 98 493039 499360 = true) := ⟨by decide +kernel⟩
private def T377 : PLift (qloop (gBB 2) 3 99930 245 35610002383 55259203584 28081997559 = true) := ⟨by decide +kernel⟩
private def S378 : PLift (segQ (gBB 2) 3 35610002383 55259203584 28081997559 26 193 = true) := ⟨by decide +kernel⟩
private def S379 : PLift (segQ (gBB 2) 3 35610002383 55259203584 28081997559 44 105 = true) := ⟨by decide +kernel⟩
private lemma O380 : gBB 3 105 35610002383 55259203584 28081997559 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 35610002383 55259203584 28081997559 44 99956 105 S379.down (qloop_seg (gBB 2) 3 35610002383 55259203584 28081997559 26 99930 193 S378.down T377.down))

private def H381 : PLift ((gtest 5692229307648 2892445748577 || gBB 3 105 345728178 5692229307648 2892445748577) = true) := ⟨by decide +kernel⟩
private def E382 : PLift (eloop (gBB 3) 4 103 3667830245465 531338496 272640753 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T383 : PLift (qloop (gBB 3) 4 99924 191 3667830245465 531338496 272640753 = true) := ⟨by decide +kernel⟩
private def S384 : PLift (segQ (gBB 3) 4 3667830245465 531338496 272640753 43 105 = true) := ⟨by decide +kernel⟩
private def S385 : PLift (segQ (gBB 3) 4 3667830245465 531338496 272640753 11 81 = true) := ⟨by decide +kernel⟩
private def S386 : PLift (segQ (gBB 3) 4 3667830245465 531338496 272640753 5 69 = true) := ⟨by decide +kernel⟩
private def S387 : PLift (segQ (gBB 3) 4 3667830245465 531338496 272640753 14 39 = true) := ⟨by decide +kernel⟩
private lemma O388 : gBB 4 39 3667830245465 531338496 272640753 = true :=
  gBB_succ (k := 3) (qloop_seg (gBB 3) 4 3667830245465 531338496 272640753 14 99986 39 S387.down (qloop_seg (gBB 3) 4 3667830245465 531338496 272640753 1 99985 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3667830245465) (num := 531338496) (den := 272640753) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 3667830245465) (num := 531338496) (den := 272640753) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 36131017728 18266930451) O354) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 3667830245465) (num := 531338496) (den := 272640753) (n := 98) (pw := 4489) (s := 4557) H355.down E356.down))) (qloop_seg (gBB 3) 4 3667830245465 531338496 272640753 5 99980 69 S386.down (qloop_seg (gBB 3) 4 3667830245465 531338496 272640753 1 99979 79 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3667830245465) (num := 531338496) (den := 272640753) (q := 79) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 3667830245465) (num := 531338496) (den := 272640753) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 42507079680 21538619487) O374) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 3667830245465) (num := 531338496) (den := 272640753) (n := 98) (pw := 6241) (s := 6321) H375.down E376.down))) (qloop_seg (gBB 3) 4 3667830245465 531338496 272640753 11 99968 81 S385.down (qloop_seg (gBB 3) 4 3667830245465 531338496 272640753 1 99967 103 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 3667830245465) (num := 531338496) (den := 272640753) (q := 103) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 3667830245465) (num := 531338496) (den := 272640753) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 55259203584 28081997559) O380) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 103) (cap := 3667830245465) (num := 531338496) (den := 272640753) (n := 98) (pw := 10609) (s := 10713) H381.down E382.down))) (qloop_seg (gBB 3) 4 3667830245465 531338496 272640753 43 99924 105 S384.down T383.down)))))))

private def H389 : PLift ((gtest 19673506944 10087707861 || gBB 4 39 99130547174 19673506944 10087707861) = true) := ⟨by decide +kernel⟩
private def H390 : PLift ((gtest 727933739520 373245190857 || gBB 4 39 2679203977 727933739520 373245190857) = true) := ⟨by decide +kernel⟩
private def H391 : PLift ((gtest 26933562344832 13810072061709 || gBB 4 39 72410918 26933562344832 13810072061709) = true) := ⟨by decide +kernel⟩
private def E392 : PLift (eloop (gBB 4) 5 37 135709719082238 13982592 7368669 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T393 : PLift (qloop (gBB 4) 5 99961 111 135709719082238 13982592 7368669 = true) := ⟨by decide +kernel⟩
private def S394 : PLift (segQ (gBB 4) 5 135709719082238 13982592 7368669 22 67 = true) := ⟨by decide +kernel⟩
private def S395 : PLift (segQ (gBB 4) 5 135709719082238 13982592 7368669 14 39 = true) := ⟨by decide +kernel⟩
private def S396 : PLift (segQ (gBB 4) 5 135709719082238 13982592 7368669 2 33 = true) := ⟨by decide +kernel⟩
private lemma O397 : gBB 5 33 135709719082238 13982592 7368669 = true :=
  gBB_succ (k := 4) (qloop_seg (gBB 4) 5 135709719082238 13982592 7368669 2 99998 33 S396.down (qloop_seg (gBB 4) 5 135709719082238 13982592 7368669 1 99997 37 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 135709719082238) (num := 13982592) (den := 7368669) (q := 37) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 135709719082238) (num := 13982592) (den := 7368669) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 531338496 272640753) O388) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 135709719082238) (num := 13982592) (den := 7368669) (n := 98) (pw := 1369) (s := 1407) H389.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 135709719082238) (num := 13982592) (den := 7368669) (n := 97) (pw := 50653) (s := 52060) H390.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 37) (cap := 135709719082238) (num := 13982592) (den := 7368669) (n := 96) (pw := 1874161) (s := 1926221) H391.down E392.down))))) (qloop_seg (gBB 4) 5 135709719082238 13982592 7368669 14 99983 39 S395.down (qloop_seg (gBB 4) 5 135709719082238 13982592 7368669 22 99961 67 S394.down T393.down))))

private def C398 : PLift (caseOK 2 4 1 31 2 = true) := ⟨by decide +kernel⟩
private def C399 : PLift (caseOK 2 4 1 31 3 = true) := ⟨by decide +kernel⟩
private def C400 : PLift (caseOK 2 4 1 31 4 = true) := ⟨by decide +kernel⟩
private def C401 : PLift (caseOK 2 4 1 31 5 = true) := ⟨by decide +kernel⟩
private def C402 : PLift (caseOK 2 4 1 31 6 = true) := ⟨by decide +kernel⟩
private lemma QH403 : qsR 2 4 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 2 4 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O397)
    · exact C398.down
    · exact C399.down
    · exact C400.down
    · exact C401.down
    · exact C402.down
  show (smallDiv 31 || (List.range' 1 6).all (fun e => caseOK 2 4 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS404 : PLift (qsR 2 4 1 33 177 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 2 4 1 = true) := ⟨box_of XB323.down (qs_split 25 3 178 QS324.down (qs_split 31 1 177 QH403 QS404.down))⟩

private def X22 : PLift (boxOK 2 4 2 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 2 4 3 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 2 4 4 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 2 4 5 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 2 4 6 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 2 5 1 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 2 5 2 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 2 5 3 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 2 5 4 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 2 5 5 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 2 6 1 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 2 6 2 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 2 6 3 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 2 6 4 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 2 7 1 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 2 7 2 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 2 7 3 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 2 8 1 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 2 8 2 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 2 9 1 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 2 10 1 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 3 1 1 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 3 1 2 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 3 1 3 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 3 1 4 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 3 1 5 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 3 1 6 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 3 1 7 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 3 2 1 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 3 2 2 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 3 2 3 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 3 2 4 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 3 2 5 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 3 2 6 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 3 2 7 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 3 3 1 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 3 3 2 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 3 3 3 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 3 3 4 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 3 3 5 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 3 3 6 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 3 4 1 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 3 4 2 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 3 4 3 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 3 4 4 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 3 4 5 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 3 5 1 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 3 5 2 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 3 5 3 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 3 5 4 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 3 6 1 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 3 6 2 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 3 6 3 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 3 7 1 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 3 7 2 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 3 7 3 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 3 8 1 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 3 8 2 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 3 9 1 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 4 1 1 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 4 1 2 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 4 1 3 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 4 1 4 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 4 1 5 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 4 1 6 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 4 1 7 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 4 2 1 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 4 2 2 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 4 2 3 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 4 2 4 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 4 2 5 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 4 2 6 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 4 3 1 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 4 3 2 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 4 3 3 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 4 3 4 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 4 3 5 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 4 4 1 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 4 4 2 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 4 4 3 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 4 4 4 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 4 4 5 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 4 5 1 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 4 5 2 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 4 5 3 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 4 5 4 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 4 6 1 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 4 6 2 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 4 6 3 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 4 7 1 = true) := ⟨by decide +kernel⟩
private def X112 : PLift (boxOK 4 7 2 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 4 8 1 = true) := ⟨by decide +kernel⟩
private def X114 : PLift (boxOK 4 9 1 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 5 1 1 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 5 1 2 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 5 1 3 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 5 1 4 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 5 1 5 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 5 1 6 = true) := ⟨by decide +kernel⟩
private def X121 : PLift (boxOK 5 1 7 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 5 2 1 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 5 2 2 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 5 2 3 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 5 2 4 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 5 2 5 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 5 2 6 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 5 3 1 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 5 3 2 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 5 3 3 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 5 3 4 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 5 3 5 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 5 4 1 = true) := ⟨by decide +kernel⟩
private def X134 : PLift (boxOK 5 4 2 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 5 4 3 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 5 4 4 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 5 5 1 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 5 5 2 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 5 5 3 = true) := ⟨by decide +kernel⟩
private def X140 : PLift (boxOK 5 6 1 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 5 6 2 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 5 6 3 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 5 7 1 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 5 7 2 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 5 8 1 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 6 1 1 = true) := ⟨by decide +kernel⟩
private def X147 : PLift (boxOK 6 1 2 = true) := ⟨by decide +kernel⟩
private def X148 : PLift (boxOK 6 1 3 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 6 1 4 = true) := ⟨by decide +kernel⟩
private def X150 : PLift (boxOK 6 1 5 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 6 1 6 = true) := ⟨by decide +kernel⟩
private def X152 : PLift (boxOK 6 2 1 = true) := ⟨by decide +kernel⟩
private def X153 : PLift (boxOK 6 2 2 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 6 2 3 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 6 2 4 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 6 2 5 = true) := ⟨by decide +kernel⟩
private def X157 : PLift (boxOK 6 3 1 = true) := ⟨by decide +kernel⟩
private def X158 : PLift (boxOK 6 3 2 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 6 3 3 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 6 3 4 = true) := ⟨by decide +kernel⟩
private def X161 : PLift (boxOK 6 4 1 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 6 4 2 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 6 4 3 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 6 4 4 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 6 5 1 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 6 5 2 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 6 5 3 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 6 6 1 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 6 6 2 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 6 7 1 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 7 1 1 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 7 1 2 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 7 1 3 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 7 1 4 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 7 1 5 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 7 1 6 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 7 2 1 = true) := ⟨by decide +kernel⟩
private def X178 : PLift (boxOK 7 2 2 = true) := ⟨by decide +kernel⟩
private def X179 : PLift (boxOK 7 2 3 = true) := ⟨by decide +kernel⟩
private def X180 : PLift (boxOK 7 2 4 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 7 2 5 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 7 3 1 = true) := ⟨by decide +kernel⟩
private def X183 : PLift (boxOK 7 3 2 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 7 3 3 = true) := ⟨by decide +kernel⟩
private def X185 : PLift (boxOK 7 3 4 = true) := ⟨by decide +kernel⟩
private def X186 : PLift (boxOK 7 4 1 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 7 4 2 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 7 4 3 = true) := ⟨by decide +kernel⟩
private def X189 : PLift (boxOK 7 5 1 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 7 5 2 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 7 6 1 = true) := ⟨by decide +kernel⟩
private def X192 : PLift (boxOK 7 6 2 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 7 7 1 = true) := ⟨by decide +kernel⟩
private def X194 : PLift (boxOK 8 1 1 = true) := ⟨by decide +kernel⟩
private def X195 : PLift (boxOK 8 1 2 = true) := ⟨by decide +kernel⟩
private def X196 : PLift (boxOK 8 1 3 = true) := ⟨by decide +kernel⟩
private def X197 : PLift (boxOK 8 1 4 = true) := ⟨by decide +kernel⟩
private def X198 : PLift (boxOK 8 1 5 = true) := ⟨by decide +kernel⟩
private def X199 : PLift (boxOK 8 2 1 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 8 2 2 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 8 2 3 = true) := ⟨by decide +kernel⟩
private def X202 : PLift (boxOK 8 2 4 = true) := ⟨by decide +kernel⟩
private def X203 : PLift (boxOK 8 3 1 = true) := ⟨by decide +kernel⟩
private def X204 : PLift (boxOK 8 3 2 = true) := ⟨by decide +kernel⟩
private def X205 : PLift (boxOK 8 3 3 = true) := ⟨by decide +kernel⟩
private def X206 : PLift (boxOK 8 3 4 = true) := ⟨by decide +kernel⟩
private def X207 : PLift (boxOK 8 4 1 = true) := ⟨by decide +kernel⟩
private def X208 : PLift (boxOK 8 4 2 = true) := ⟨by decide +kernel⟩
private def X209 : PLift (boxOK 8 4 3 = true) := ⟨by decide +kernel⟩
private def X210 : PLift (boxOK 8 5 1 = true) := ⟨by decide +kernel⟩
private def X211 : PLift (boxOK 8 5 2 = true) := ⟨by decide +kernel⟩
private def X212 : PLift (boxOK 8 6 1 = true) := ⟨by decide +kernel⟩
private def X213 : PLift (boxOK 9 1 1 = true) := ⟨by decide +kernel⟩
private def X214 : PLift (boxOK 9 1 2 = true) := ⟨by decide +kernel⟩
private def X215 : PLift (boxOK 9 1 3 = true) := ⟨by decide +kernel⟩
private def X216 : PLift (boxOK 9 1 4 = true) := ⟨by decide +kernel⟩
private def X217 : PLift (boxOK 9 1 5 = true) := ⟨by decide +kernel⟩
private def X218 : PLift (boxOK 9 2 1 = true) := ⟨by decide +kernel⟩
private def X219 : PLift (boxOK 9 2 2 = true) := ⟨by decide +kernel⟩
private def X220 : PLift (boxOK 9 2 3 = true) := ⟨by decide +kernel⟩
private def X221 : PLift (boxOK 9 2 4 = true) := ⟨by decide +kernel⟩
private def X222 : PLift (boxOK 9 3 1 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 9 3 2 = true) := ⟨by decide +kernel⟩
private def X224 : PLift (boxOK 9 3 3 = true) := ⟨by decide +kernel⟩
private def X225 : PLift (boxOK 9 4 1 = true) := ⟨by decide +kernel⟩
private def X226 : PLift (boxOK 9 4 2 = true) := ⟨by decide +kernel⟩
private def X227 : PLift (boxOK 9 5 1 = true) := ⟨by decide +kernel⟩
private def X228 : PLift (boxOK 9 6 1 = true) := ⟨by decide +kernel⟩
private def X229 : PLift (boxOK 10 1 1 = true) := ⟨by decide +kernel⟩
private def X230 : PLift (boxOK 10 1 2 = true) := ⟨by decide +kernel⟩
private def X231 : PLift (boxOK 10 1 3 = true) := ⟨by decide +kernel⟩
private def X232 : PLift (boxOK 10 1 4 = true) := ⟨by decide +kernel⟩
private def X233 : PLift (boxOK 10 2 1 = true) := ⟨by decide +kernel⟩
private def X234 : PLift (boxOK 10 2 2 = true) := ⟨by decide +kernel⟩
private def X235 : PLift (boxOK 10 2 3 = true) := ⟨by decide +kernel⟩
private def X236 : PLift (boxOK 10 3 1 = true) := ⟨by decide +kernel⟩
private def X237 : PLift (boxOK 10 3 2 = true) := ⟨by decide +kernel⟩
private def X238 : PLift (boxOK 10 3 3 = true) := ⟨by decide +kernel⟩
private def X239 : PLift (boxOK 10 4 1 = true) := ⟨by decide +kernel⟩
private def X240 : PLift (boxOK 10 4 2 = true) := ⟨by decide +kernel⟩
private def X241 : PLift (boxOK 10 5 1 = true) := ⟨by decide +kernel⟩
private def X242 : PLift (boxOK 11 1 1 = true) := ⟨by decide +kernel⟩
private def X243 : PLift (boxOK 11 1 2 = true) := ⟨by decide +kernel⟩
private def X244 : PLift (boxOK 11 1 3 = true) := ⟨by decide +kernel⟩
private def X245 : PLift (boxOK 11 1 4 = true) := ⟨by decide +kernel⟩
private def X246 : PLift (boxOK 11 2 1 = true) := ⟨by decide +kernel⟩
private def X247 : PLift (boxOK 11 2 2 = true) := ⟨by decide +kernel⟩
private def X248 : PLift (boxOK 11 2 3 = true) := ⟨by decide +kernel⟩
private def X249 : PLift (boxOK 11 3 1 = true) := ⟨by decide +kernel⟩
private def X250 : PLift (boxOK 11 3 2 = true) := ⟨by decide +kernel⟩
private def X251 : PLift (boxOK 11 4 1 = true) := ⟨by decide +kernel⟩
private def X252 : PLift (boxOK 11 5 1 = true) := ⟨by decide +kernel⟩
private def X253 : PLift (boxOK 12 1 1 = true) := ⟨by decide +kernel⟩
private def X254 : PLift (boxOK 12 1 2 = true) := ⟨by decide +kernel⟩
private def X255 : PLift (boxOK 12 1 3 = true) := ⟨by decide +kernel⟩
private def X256 : PLift (boxOK 12 2 1 = true) := ⟨by decide +kernel⟩
private def X257 : PLift (boxOK 12 2 2 = true) := ⟨by decide +kernel⟩
private def X258 : PLift (boxOK 12 2 3 = true) := ⟨by decide +kernel⟩
private def X259 : PLift (boxOK 12 3 1 = true) := ⟨by decide +kernel⟩
private def X260 : PLift (boxOK 12 3 2 = true) := ⟨by decide +kernel⟩
private def X261 : PLift (boxOK 12 4 1 = true) := ⟨by decide +kernel⟩
private def X262 : PLift (boxOK 13 1 1 = true) := ⟨by decide +kernel⟩
private def X263 : PLift (boxOK 13 1 2 = true) := ⟨by decide +kernel⟩
private def X264 : PLift (boxOK 13 1 3 = true) := ⟨by decide +kernel⟩
private def X265 : PLift (boxOK 13 2 1 = true) := ⟨by decide +kernel⟩
private def X266 : PLift (boxOK 13 2 2 = true) := ⟨by decide +kernel⟩
private def X267 : PLift (boxOK 13 3 1 = true) := ⟨by decide +kernel⟩
private def X268 : PLift (boxOK 14 1 1 = true) := ⟨by decide +kernel⟩
private def X269 : PLift (boxOK 14 1 2 = true) := ⟨by decide +kernel⟩
private def X270 : PLift (boxOK 14 2 1 = true) := ⟨by decide +kernel⟩
private def X271 : PLift (boxOK 14 2 2 = true) := ⟨by decide +kernel⟩
private def X272 : PLift (boxOK 14 3 1 = true) := ⟨by decide +kernel⟩
private def X273 : PLift (boxOK 15 1 1 = true) := ⟨by decide +kernel⟩
private def X274 : PLift (boxOK 15 1 2 = true) := ⟨by decide +kernel⟩
private def X275 : PLift (boxOK 15 2 1 = true) := ⟨by decide +kernel⟩
private def X276 : PLift (boxOK 16 1 1 = true) := ⟨by decide +kernel⟩
private def X277 : PLift (boxOK 16 1 2 = true) := ⟨by decide +kernel⟩
private def X278 : PLift (boxOK 16 2 1 = true) := ⟨by decide +kernel⟩
private def X279 : PLift (boxOK 17 1 1 = true) := ⟨by decide +kernel⟩
private def X280 : PLift (boxOK 18 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2] => boxOK b0 b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2] => decide (PF b0 b1 b2 * 25932666375 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 4, 6], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 5, 5], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1], [2, 7, 2], [2, 7, 3], [2, 8, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[2, 8, 2], [2, 9, 1], [2, 10, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, fun _ h => nomatch h⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 8).map (fun b2 => [2, b1, b2]))

private def cover2 : PLift ((allB2).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv2 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 2 b1 b2 < 2 * PF 2 b1 b2) (hs : PF 2 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 2 b1 b2 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 2 11 1 ≤ PF 2 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 11 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 ≤ PF 2 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 9 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [2, b1, b2] ∈ allB2 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [2, b1, b2] ∈ liveL0 ++ (liveL1) := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [2, b1, b2] h
  exact LC1 [2, b1, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 7, 1], [3, 7, 2], [3, 7, 3], [3, 8, 1], [3, 8, 2], [3, 9, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).map (fun b2 => [3, b1, b2]))

private def cover3 : PLift ((allB3).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 3 b1 b2 < 2 * PF 3 b1 b2) (hs : PF 3 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 3 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [3, b1, b2] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [3, b1, b2] ∈ liveL2 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [3, b1, b2] hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 6, 1], [4, 6, 2], [4, 6, 3], [4, 7, 1], [4, 7, 2], [4, 8, 1], [4, 9, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).map (fun b2 => [4, b1, b2]))

private def cover4 : PLift ((allB4).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 4 b1 b2 < 2 * PF 4 b1 b2) (hs : PF 4 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 4 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 10 1 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 10 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [4, b1, b2] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [4, b1, b2] ∈ liveL3 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [4, b1, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 1, 7], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 2, 6], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 6, 1], [5, 6, 2], [5, 6, 3], [5, 7, 1], [5, 7, 2], [5, 8, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 7).map (fun b2 => [5, b1, b2]))

private def cover5 : PLift ((allB5).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 5 b1 b2 < 2 * PF 5 b1 b2) (hs : PF 5 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 5 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 1 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 9 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 1 8 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 8 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [5, b1, b2] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [5, b1, b2] ∈ liveL4 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [5, b1, b2] hlv

private def liveL5 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 1, 6], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 4, 4], [6, 5, 1], [6, 5, 2], [6, 5, 3], [6, 6, 1], [6, 6, 2], [6, 7, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [6, b1, b2]))

private def cover6 : PLift ((allB6).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 6 b1 b2 < 2 * PF 6 b1 b2) (hs : PF 6 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 6 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 7 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 7 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [6, b1, b2] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [6, b1, b2] ∈ liveL5 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [6, b1, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 1, 6], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 2, 5], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 3, 4], [7, 4, 1], [7, 4, 2], [7, 4, 3], [7, 5, 1], [7, 5, 2], [7, 6, 1], [7, 6, 2], [7, 7, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [7, b1, b2]))

private def cover7 : PLift ((allB7).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 7 b1 b2 < 2 * PF 7 b1 b2) (hs : PF 7 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 7 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 8 1 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 8 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 1 7 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 7 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [7, b1, b2] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [7, b1, b2] ∈ liveL6 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [7, b1, b2] hlv

private def liveL7 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 1, 5], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 2, 4], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 3, 4], [8, 4, 1], [8, 4, 2], [8, 4, 3], [8, 5, 1], [8, 5, 2], [8, 6, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [8, b1, b2]))

private def cover8 : PLift ((allB8).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 8 b1 b2 < 2 * PF 8 b1 b2) (hs : PF 8 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 8 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 1 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 7 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 1 6 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 6 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [8, b1, b2] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [8, b1, b2] ∈ liveL7 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [8, b1, b2] hlv

private def liveL8 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 1, 5], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 2, 4], [9, 3, 1], [9, 3, 2], [9, 3, 3], [9, 4, 1], [9, 4, 2], [9, 5, 1], [9, 6, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [9, b1, b2]))

private def cover9 : PLift ((allB9).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 9 b1 b2 < 2 * PF 9 b1 b2) (hs : PF 9 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 9 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 7 1 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 7 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 1 6 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 6 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [9, b1, b2] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [9, b1, b2] ∈ liveL8 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [9, b1, b2] hlv

private def liveL9 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 1, 4], [10, 2, 1], [10, 2, 2], [10, 2, 3], [10, 3, 1], [10, 3, 2], [10, 3, 3], [10, 4, 1], [10, 4, 2], [10, 5, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [10, b1, b2]))

private def cover10 : PLift ((allB10).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 10 b1 b2 < 2 * PF 10 b1 b2) (hs : PF 10 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 10 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 1 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 6 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 1 5 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 5 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [10, b1, b2] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [10, b1, b2] ∈ liveL9 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [10, b1, b2] hlv

private def liveL10 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 1, 3], [11, 1, 4], [11, 2, 1], [11, 2, 2], [11, 2, 3], [11, 3, 1], [11, 3, 2], [11, 4, 1], [11, 5, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [11, b1, b2]))

private def cover11 : PLift ((allB11).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 11 b1 b2 < 2 * PF 11 b1 b2) (hs : PF 11 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 11 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 6 1 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 6 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 1 5 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 5 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [11, b1, b2] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [11, b1, b2] ∈ liveL10 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [11, b1, b2] hlv

private def liveL11 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 1, 3], [12, 2, 1], [12, 2, 2], [12, 2, 3], [12, 3, 1], [12, 3, 2], [12, 4, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [12, b1, b2]))

private def cover12 : PLift ((allB12).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 12 b1 b2 < 2 * PF 12 b1 b2) (hs : PF 12 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 12 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 4 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 4 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [12, b1, b2] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [12, b1, b2] ∈ liveL11 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [12, b1, b2] hlv

private def liveL12 : List (List ℕ) :=
  [[13, 1, 1], [13, 1, 2], [13, 1, 3], [13, 2, 1], [13, 2, 2], [13, 3, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [13, b1, b2]))

private def cover13 : PLift ((allB13).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 13 b1 b2 < 2 * PF 13 b1 b2) (hs : PF 13 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 13 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 4 1 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 4 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 1 4 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 4 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [13, b1, b2] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [13, b1, b2] ∈ liveL12 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [13, b1, b2] hlv

private def liveL13 : List (List ℕ) :=
  [[14, 1, 1], [14, 1, 2], [14, 2, 1], [14, 2, 2], [14, 3, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [14, b1, b2]))

private def cover14 : PLift ((allB14).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 14 b1 b2 < 2 * PF 14 b1 b2) (hs : PF 14 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 14 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 4 1 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 4 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 3 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 3 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [14, b1, b2] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [14, b1, b2] ∈ liveL13 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [14, b1, b2] hlv

private def liveL14 : List (List ℕ) :=
  [[15, 1, 1], [15, 1, 2], [15, 2, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, fun _ h => nomatch h⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [15, b1, b2]))

private def cover15 : PLift ((allB15).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 15 b1 b2 < 2 * PF 15 b1 b2) (hs : PF 15 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 15 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 3 1 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 3 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 3 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 3 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [15, b1, b2] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [15, b1, b2] ∈ liveL14 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [15, b1, b2] hlv

private def liveL15 : List (List ℕ) :=
  [[16, 1, 1], [16, 1, 2], [16, 2, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, fun _ h => nomatch h⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [16, b1, b2]))

private def cover16 : PLift ((allB16).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 16 b1 b2 < 2 * PF 16 b1 b2) (hs : PF 16 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 16 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 3 1 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 3 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 1 3 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 3 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [16, b1, b2] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [16, b1, b2] ∈ liveL15 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [16, b1, b2] hlv

private def liveL16 : List (List ℕ) :=
  [[17, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X279.down, fun _ h => nomatch h⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [17, b1, b2]))

private def cover17 : PLift ((allB17).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 17 b1 b2 < 2 * PF 17 b1 b2) (hs : PF 17 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 17 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 2 1 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 2 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 2 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 2 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [17, b1, b2] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [17, b1, b2] ∈ liveL16 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [17, b1, b2] hlv

private def liveL17 : List (List ℕ) :=
  [[18, 1, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X280.down, fun _ h => nomatch h⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [18, b1, b2]))

private def cover18 : PLift ((allB18).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv18 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 18 b1 b2 < 2 * PF 18 b1 b2) (hs : PF 18 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 18 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 18 2 1 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 2 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 18 1 2 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 2 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [18, b1, b2] ∈ allB18 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [18, b1, b2] ∈ liveL17 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [18, b1, b2] hlv

private lemma box_all {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b0 b1 b2 * 25932666375 < 10 ^ 21) : boxOK b0 b1 b2 = true := by
  have u0 : b0 ≤ 18 := by
    by_contra hc
    have k1 : PF 19 1 1 ≤ PF b0 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2) (2 * PF b0 b1 b2) with hna | hab
  · interval_cases b0
    · exact boxv2 hb1 hb2 hna hs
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
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 q e : ℕ} (h : qsOK b0 b1 b2 = true) (hq : q.Prime) (hlo : 25 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 693 ≤ PF b0 b1 b2) : caseOK b0 b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 386 := by
    by_contra hc
    have k1 : 387 * RQ 387 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 693 * (q * RQ q) ≤ PF b0 b1 b2 * q ^ e * RQ q := by
      calc 693 * (q * RQ q) = 693 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 693 * (387 * RQ 387) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 693 k1
    omega
  have heq : e ≤ 6 := by
    by_contra hc
    have k1 : 25 ^ 7 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 693 * 25 ^ 7 * RQ 25 ≤ PF b0 b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 693 * 25 ^ 7 * RQ 25 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 25 181 2 := List.mem_range'.mpr ⟨(q - 25) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 q e : ℕ} (h : caseOK b0 b1 b2 q e = true) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 q = false) :
    SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 5 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 5 ∨ (4 * q + 149 ≤ PF b0 b1 b2 ∧ (
    (14 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) = true) ∨
    gBB 5 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 : ℕ} (h : boxOK b0 b1 b2 = true) (hs : PF b0 b1 b2 * 25932666375 < 10 ^ 21) :
    2 * PF b0 b1 b2 ≤ SF b0 b1 b2 ∨ (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (11, b2)] = true ∧ qsOK b0 b1 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 q1 q2 q3 q4 q5 q6 q7 f1 f2 f3 f4 f5 f6 f7 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime) (hp7 : q7.Prime)
    (l1 : 25 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6) (hc7 : q6 + 2 ≤ q7)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6) (hf7 : 0 < f7)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 q1 = false)
    (hlt : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 < 10 ^ 21) (hw : (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7).properDivisors, d.Deficient) : False := by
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
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 35 ≤ q6 := by omega
  have k7 := Nat.le_self_pow hf7.ne' q7
  have z7 := hp7.pos
  have l7 : 37 ≤ q7 := by omega
  have hP := P0_le hb0 hb1 hb2
  have hPd := P0_dvd hb0 hb1 hb2
  have hPpos : 0 < PF b0 b1 b2 := by omega
  have s0 : PF b0 b1 b2 * 25932666375 < 10 ^ 21 := by
    calc PF b0 b1 b2 * 25932666375 = PF b0 b1 b2 * (25 * 27 * 29 * 31 * 33 * 35 * 37) := by norm_num
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 25 ≤ q1 ^ f1 by omega)) (show 27 ≤ q2 ^ f2 by omega)) (show 29 ≤ q3 ^ f3 by omega)) (show 31 ≤ q4 ^ f4 by omega)) (show 33 ≤ q5 ^ f5 by omega)) (show 35 ≤ q6 ^ f6 by omega)) (show 37 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10) * (q1 + 12)) := by rfl
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega)) (show q1 + 12 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 * q1 ^ 7 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ 7 = PF b0 b1 b2 * (q1 * q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega)) (show q1 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ 6 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ 6 = PF b0 b1 b2 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega)) (show q2 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 5 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 5 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega)) (show q3 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 4 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega)) (show q4 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 3 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5 * q5) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega)) (show q5 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have sz5 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ 2 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * (q6 * q6) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * (q6 ^ f6 * q7 ^ f7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q6 ≤ q6 ^ f6 by omega)) (show q6 ≤ q7 ^ f7 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 693 * 25 ≤ PF b0 b1 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 25 ≤ q1 ^ f1 by omega)
  have M2 : 693 * 25 * 27 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 27 ≤ q2 ^ f2 by omega)
  have M3 : 693 * 25 * 27 * 29 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 29 ≤ q3 ^ f3 by omega)
  have M4 : 693 * 25 * 27 * 29 * 31 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 31 ≤ q4 ^ f4 by omega)
  have M5 : 693 * 25 * 27 * 29 * 31 * 33 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 33 ≤ q5 ^ f5 by omega)
  have M6 : 693 * 25 * 27 * 29 * 31 * 33 * 35 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul M5 (show 35 ≤ q6 ^ f6 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have nd7 : ¬ q7 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvd_mul2 hp7 (ndvdPF hp7 (by omega)) (ndvd_pow hp7 hp1 (by omega))) (ndvd_pow hp7 hp2 (by omega))) (ndvd_pow hp7 hp3 (by omega))) (ndvd_pow hp7 hp4 (by omega))) (ndvd_pow hp7 hp5 (by omega))) (ndvd_pow hp7 hp6 (by omega))
  have hApos : 0 < PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)) (pow_pos z6 _)
  have hlt2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * 2 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d = SF b0 b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 5 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 622) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 1165) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 2931) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 13348) sz4 M4 (by norm_num) (by norm_num)) f5
    have c5 := carry (e := f6) hp6 nd6 c4.1 c4.2
    have G6 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega)
      (size_ok (QB := 268439) sz5 M5 (by norm_num) (by norm_num)) f6
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) _) G6.1 G6.2 hp7 nd7 (by omega) hf7 c5.1 c5.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 622) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 1165) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 2931) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 13348) sz4 M4 (by norm_num) (by norm_num)) f5
    have G6 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega)
      (size_ok (QB := 268439) sz5 M5 (by norm_num) (by norm_num)) f6
    rw [← hσ1] at hbb
    have ht : tailC 5 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7, G6.1, G6.2⟩
    have hNle : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 5 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A200

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A200.covB b0 b1 b2 q1 = true
  · simp only [Erdos470S210A200.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · exact prem0 [(3, b0), (7, b1), (11, b2)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx1
      exact prem1 [(3, b0), (7, b1), (11, b2), (29, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 2 ≤ b0 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · exact prem2 [(3, b0), (7, b1), (11, b2)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 2 ≤ b0 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S210A200.covB b0 b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨⟨q7, f7⟩, _ | ⟨y8, ys⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, hc7, -, hp7, -, hf7, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A200.PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A200.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A200.mainC hb0 hb1 hb2 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hf1 hf2 hf3 hf4 hf5 hf6 hf7 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
