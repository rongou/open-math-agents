import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 19. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 68, small sums other than 2, 5, 6, 9, 13, 16, 23, 26, 30, 67 come from divisors of 3927) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 42 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A78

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

/- ### Subset sums grow along a coprime prime power (threshold 68) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 68 ≤ t → t + 68 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 9, 13, 16, 23, 26, 30, 67]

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
  | 17 => [17]
  | 18 => [1, 17]
  | 19 => [1, 7, 11]
  | 20 => [3, 17]
  | 21 => [21]
  | 22 => [1, 21]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | 27 => [3, 7, 17]
  | 28 => [7, 21]
  | 29 => [1, 7, 21]
  | 31 => [3, 7, 21]
  | 32 => [11, 21]
  | 33 => [33]
  | 34 => [1, 33]
  | 35 => [3, 11, 21]
  | 36 => [3, 33]
  | 37 => [1, 3, 33]
  | 38 => [17, 21]
  | 39 => [1, 17, 21]
  | 40 => [7, 33]
  | 41 => [1, 7, 33]
  | 42 => [1, 3, 17, 21]
  | 43 => [3, 7, 33]
  | 44 => [11, 33]
  | 45 => [1, 11, 33]
  | 46 => [1, 7, 17, 21]
  | 47 => [3, 11, 33]
  | 48 => [1, 3, 11, 33]
  | 49 => [11, 17, 21]
  | 50 => [17, 33]
  | 51 => [51]
  | 52 => [1, 51]
  | 53 => [3, 17, 33]
  | 54 => [3, 51]
  | 55 => [1, 3, 51]
  | 56 => [7, 11, 17, 21]
  | 57 => [3, 21, 33]
  | 58 => [7, 51]
  | 59 => [1, 7, 51]
  | 60 => [3, 7, 17, 33]
  | 61 => [3, 7, 51]
  | 62 => [11, 51]
  | 63 => [1, 11, 51]
  | 64 => [3, 7, 21, 33]
  | 65 => [3, 11, 51]
  | 66 => [1, 3, 11, 51]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 9 => 1
  | 13 => 1
  | 16 => 1
  | 23 => 1
  | 26 => 1
  | 30 => 1
  | 67 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 68 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 3927 % x = 0 ∧ x < 3927 := by decide

private lemma shift_ok : ∀ b, b < 68 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 3927 ∣ B) (hB : 3927 ≤ B) (hb : b < 68) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 3927 ≤ A) (hP0 : 3927 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 135 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 136 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 68 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 68) q
  have hml := Nat.mod_lt (t - 68) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 68 ≤ a ∧ a ≤ 3 * q + 67 ∧
      (b < 68 → bad b = false) ∧ q * b + 68 ≤ t := by
    by_cases hbad : (t - 68) / q < 68 ∧ bad ((t - 68) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 68) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 68) / q) ≤ q * ((t - 68) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 68) / q - shf ((t - 68) / q)) =
          q * ((t - 68) / q) - q * shf ((t - 68) / q) := Nat.mul_sub _ _ _
      exact ⟨68 + (t - 68) % q + q * shf ((t - 68) / q), (t - 68) / q - shf ((t - 68) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨68 + (t - 68) % q, (t - 68) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 68) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 68 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 68 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 3927 ≤ A) (hP0 : 3927 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 135 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 136 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1760/1000 -/

private lemma grow' {A q : ℕ} (hA : 3927 ≤ A) (hP0 : 3927 ∣ A) (hP : PP A)
    (hr : 1760 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 3 * q + 135 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1760 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 136 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1760 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 19 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 3927 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1760 * A) = 1760 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1760 * (A * q ^ e) = (1760 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 3927 ≤ A) (hP0 : 3927 ∣ A) (hP : PP A)
    (hr : 1760 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 4 * q + 178 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1760 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 178 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 178 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 3927 ≤ A) (hP0 : 3927 ∣ A) (hP : PP A)
    (hr0 : 1760 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 27 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 42 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 42 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 135 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 3927 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 3927 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 68 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 136) ||
    containedB [(68, S - P - 68)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1760 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1760 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  decide (2 * den ≤ num) || (decide (42 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 135 + A ≤ S) &&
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
      PP A ∧ 1760 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 3927 ≤ A → 3927 ∣ A → 27 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 42 ≤ g → holesOK g = true →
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
    3 * r + 135 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 3927 ≤ A) (hP0 : 3927 ∣ A) (hP : PP A)
    (hr0 : 1760 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 19 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 3927 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 3927 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 68 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 3927 ≤ A → 3927 ∣ A → 19 ≤ lo → 27 ≤ lo + 2 * k →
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
    have hAq : 3927 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 7^e * 11^e * 17^e times 5 further primes, the first at least 19. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 17 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 11 ^ b2) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 17 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 3927 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (3927 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 17 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 3927 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (3927 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 17 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 17 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 q : ℕ) : Bool :=
  (q == 19) ||
  ((q == 23) ||
  ((decide (31 ≤ q))))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  decide (SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3) ||
  (decide (4 * q + 178 ≤ PF b1 b2 b3) && (
  (decide (42 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)))

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 9).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 19 1503

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 6194475 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (17, b3)] && qsOK b1 b2 b3)

private lemma qs_cut {b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 19 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 b3 * (19 + 2 * c) * RQ (19 + 2 * c)) : qsOK b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 19 + 2 * c ≤ 19 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 19 + 2 * i ≤ (19 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b2 b3 * (19 + 2 * c) * RQ (19 + 2 * c) ≤ PF b1 b2 b3 * (19 + 2 * i) ^ e * RQ (19 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 b3 * (19 + 2 * i) ^ e * RQ (19 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (17, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (hk : 4 * q + 178 ≤ PF b1 b2 b3) (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 1 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 1 1 1 19 156 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 1 1 1 331 500 = true) := ⟨by decide +kernel⟩
private def QS4 : PLift (qsR 1 1 1 1331 500 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 1 1 1 2331 347 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 1 = true) := ⟨box_of XB1.down (qs_split 19 156 1347 QS2.down (qs_split 331 500 847 QS3.down (qs_split 1331 500 347 QS4.down QS5.down)))⟩

private def XB6 : PLift (baseB 1 1 2 = true) := ⟨by decide +kernel⟩
private def QS7 : PLift (qsR 1 1 2 19 128 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 1 1 2 275 500 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 1 1 2 1275 220 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 2 = true) := ⟨box_of XB6.down (qs_cut 848 (qs_split 19 128 720 QS7.down (qs_split 275 500 220 QS8.down QS9.down)) (by decide +kernel))⟩

private def X2 : PLift (boxOK 1 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 477 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 1 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 266 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 1 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 146 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 1 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 1 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 1 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 1 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB10 : PLift (baseB 1 2 1 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 1 2 1 19 500 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 1 2 1 1019 426 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 1 2 1 = true) := ⟨box_of XB10.down (qs_cut 926 (qs_split 19 500 426 QS11.down QS12.down) (by decide +kernel))⟩

private def XB13 : PLift (baseB 1 2 2 = true) := ⟨by decide +kernel⟩
private def QS14 : PLift (qsR 1 2 2 19 381 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 1 2 2 781 140 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 1 2 2 = true) := ⟨box_of XB13.down (qs_cut 521 (qs_split 19 381 140 QS14.down QS15.down) (by decide +kernel))⟩

private def X11 : PLift (boxOK 1 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 291 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 1 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 160 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 1 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 86 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 1 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 1 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 1 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB16 : PLift (baseB 1 3 1 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 1 3 1 19 47 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 1 3 1 113 500 = true) := ⟨by decide +kernel⟩
private def QS19 : PLift (qsR 1 3 1 1113 22 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 1 3 1 = true) := ⟨box_of XB16.down (qs_cut 569 (qs_split 19 47 522 QS17.down (qs_split 113 500 22 QS18.down QS19.down)) (by decide +kernel))⟩

private def XB20 : PLift (baseB 1 3 2 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 1 3 2 19 56 = true) := ⟨by decide +kernel⟩
private def QS22 : PLift (qsR 1 3 2 131 262 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 1 3 2 = true) := ⟨box_of XB20.down (qs_cut 318 (qs_split 19 56 262 QS21.down QS22.down) (by decide +kernel))⟩

private def X19 : PLift (boxOK 1 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 176 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 1 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 95 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 1 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 1 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 1 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def XB23 : PLift (baseB 1 4 1 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 1 4 1 19 129 = true) := ⟨by decide +kernel⟩
private def QS25 : PLift (qsR 1 4 1 277 219 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 1 4 1 = true) := ⟨box_of XB23.down (qs_cut 348 (qs_split 19 129 219 QS24.down QS25.down) (by decide +kernel))⟩

private def XB26 : PLift (baseB 1 4 2 = true) := ⟨by decide +kernel⟩
private def QS27 : PLift (qsR 1 4 2 19 108 = true) := ⟨by decide +kernel⟩
private def QS28 : PLift (qsR 1 4 2 235 85 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 1 4 2 = true) := ⟨box_of XB26.down (qs_cut 193 (qs_split 19 108 85 QS27.down QS28.down) (by decide +kernel))⟩

private def X26 : PLift (boxOK 1 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 105 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 1 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 1 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 1 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 1 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 1 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 211 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 1 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 115 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 1 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 1 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 1 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 1 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 1 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 127 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 1 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 1 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 1 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 1 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 1 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 1 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 1 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 1 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 1 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 1 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 1 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 1 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 1 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 1 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 1 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 1 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB29 : PLift (baseB 2 1 1 = true) := ⟨by decide +kernel⟩
private def QS30 : PLift (qsR 2 1 1 19 5 = true) := ⟨by decide +kernel⟩
private def T31 : PLift (qloop (gBB 2) 3 99990 51 1254420263403166 1477440 797181 = true) := ⟨by decide +kernel⟩
private def S32 : PLift (segQ (gBB 2) 3 1254420263403166 1477440 797181 7 37 = true) := ⟨by decide +kernel⟩
private def S33 : PLift (segQ (gBB 2) 3 1254420263403166 1477440 797181 3 31 = true) := ⟨by decide +kernel⟩
private lemma O34 : gBB 3 31 1254420263403166 1477440 797181 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1254420263403166 1477440 797181 3 99997 31 S33.down (qloop_seg (gBB 2) 3 1254420263403166 1477440 797181 7 99990 37 S32.down T31.down))

private def C35 : PLift (caseOK 2 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def C36 : PLift (caseOK 2 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C37 : PLift (caseOK 2 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C38 : PLift (caseOK 2 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C39 : PLift (caseOK 2 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 2 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C41 : PLift (caseOK 2 1 1 29 8 = true) := ⟨by decide +kernel⟩
private def C42 : PLift (caseOK 2 1 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH43 : qsR 2 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O34)
    · exact C35.down
    · exact C36.down
    · exact C37.down
    · exact C38.down
    · exact C39.down
    · exact C40.down
    · exact C41.down
    · exact C42.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS44 : PLift (qsR 2 1 1 31 500 = true) := ⟨by decide +kernel⟩
private def QS45 : PLift (qsR 2 1 1 1031 500 = true) := ⟨by decide +kernel⟩
private def QS46 : PLift (qsR 2 1 1 2031 9 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 2 1 1 = true) := ⟨box_of XB29.down (qs_cut 1015 (qs_split 19 5 1010 QS30.down (qs_split 29 1 1009 QH43 (qs_split 31 500 509 QS44.down (qs_split 1031 500 9 QS45.down QS46.down)))) (by decide +kernel))⟩

private def XB47 : PLift (baseB 2 1 2 = true) := ⟨by decide +kernel⟩
private def QS48 : PLift (qsR 2 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def T49 : PLift (qloop (gBB 2) 3 99989 53 73789427259009 25198560 13552077 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 2) 3 73789427259009 25198560 13552077 8 37 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 2) 3 73789427259009 25198560 13552077 3 31 = true) := ⟨by decide +kernel⟩
private lemma O52 : gBB 3 31 73789427259009 25198560 13552077 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 73789427259009 25198560 13552077 3 99997 31 S51.down (qloop_seg (gBB 2) 3 73789427259009 25198560 13552077 8 99989 37 S50.down T49.down))

private def T53 : PLift (qloop (gBB 2) 3 99988 55 2544463008931 731598192 393010233 = true) := ⟨by decide +kernel⟩
private def S54 : PLift (segQ (gBB 2) 3 2544463008931 731598192 393010233 7 41 = true) := ⟨by decide +kernel⟩
private def S55 : PLift (segQ (gBB 2) 3 2544463008931 731598192 393010233 5 31 = true) := ⟨by decide +kernel⟩
private lemma O56 : gBB 3 31 2544463008931 731598192 393010233 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2544463008931 731598192 393010233 5 99995 31 S55.down (qloop_seg (gBB 2) 3 2544463008931 731598192 393010233 7 99988 41 S54.down T53.down))

private def C57 : PLift (caseOK 2 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C58 : PLift (caseOK 2 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C59 : PLift (caseOK 2 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C60 : PLift (caseOK 2 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C61 : PLift (caseOK 2 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C62 : PLift (caseOK 2 1 2 29 8 = true) := ⟨by decide +kernel⟩
private def C63 : PLift (caseOK 2 1 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH64 : qsR 2 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O52)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O56)
    · exact C57.down
    · exact C58.down
    · exact C59.down
    · exact C60.down
    · exact C61.down
    · exact C62.down
    · exact C63.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS65 : PLift (qsR 2 1 2 31 500 = true) := ⟨by decide +kernel⟩
private def QS66 : PLift (qsR 2 1 2 1031 65 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB47.down (qs_cut 571 (qs_split 19 5 566 QS48.down (qs_split 29 1 565 QH64 (qs_split 31 500 65 QS65.down QS66.down))) (by decide +kernel))⟩

private def X56 : PLift (boxOK 2 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 319 (by decide +kernel) (by decide +kernel))⟩
private def XB67 : PLift (baseB 2 1 4 = true) := ⟨by decide +kernel⟩
private def QS68 : PLift (qsR 2 1 4 19 5 = true) := ⟨by decide +kernel⟩
private def C69 : PLift (caseOK 2 1 4 29 1 = true) := ⟨by decide +kernel⟩
private def C70 : PLift (caseOK 2 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def C71 : PLift (caseOK 2 1 4 29 3 = true) := ⟨by decide +kernel⟩
private def C72 : PLift (caseOK 2 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C73 : PLift (caseOK 2 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C74 : PLift (caseOK 2 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C75 : PLift (caseOK 2 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C76 : PLift (caseOK 2 1 4 29 8 = true) := ⟨by decide +kernel⟩
private def C77 : PLift (caseOK 2 1 4 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH78 : qsR 2 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C69.down
    · exact C70.down
    · exact C71.down
    · exact C72.down
    · exact C73.down
    · exact C74.down
    · exact C75.down
    · exact C76.down
    · exact C77.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS79 : PLift (qsR 2 1 4 31 170 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 2 1 4 = true) := ⟨box_of XB67.down (qs_cut 176 (qs_split 19 5 171 QS68.down (qs_split 29 1 170 QH78 QS79.down)) (by decide +kernel))⟩

private def X58 : PLift (boxOK 2 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 95 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 2 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 2 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 2 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def XB80 : PLift (baseB 2 2 1 = true) := ⟨by decide +kernel⟩
private def QS81 : PLift (qsR 2 2 1 19 500 = true) := ⟨by decide +kernel⟩
private def QS82 : PLift (qsR 2 2 1 1019 124 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 2 2 1 = true) := ⟨box_of XB80.down (qs_cut 624 (qs_split 19 500 124 QS81.down QS82.down) (by decide +kernel))⟩

private def X63 : PLift (boxOK 2 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 349 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 2 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 193 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 2 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 105 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 2 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 2 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 2 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 2 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB83 : PLift (baseB 2 3 1 = true) := ⟨by decide +kernel⟩
private def QS84 : PLift (qsR 2 3 1 19 5 = true) := ⟨by decide +kernel⟩
private def H85 : PLift ((gtest 5767925760 2990225931 || gBB 2 33 334422890803 5767925760 2990225931) = true) := ⟨by decide +kernel⟩
private def H86 : PLift ((gtest 178985946240 92697003861 || gBB 2 33 10787835187 178985946240 92697003861) = true) := ⟨by decide +kernel⟩
private def H87 : PLift ((gtest 5548744581120 2873607119691 || gBB 2 33 347994683 5548744581120 2873607119691) = true) := ⟨by decide +kernel⟩
private def H88 : PLift ((gtest 172011262262400 89081820710421 || gBB 2 33 11225634 172011262262400 89081820710421) = true) := ⟨by decide +kernel⟩
private def H89 : PLift ((gtest 5332349310382080 2761536442023051 || gBB 2 33 362117 5332349310382080 2761536442023051) = true) := ⟨by decide +kernel⟩
private def E90 : PLift (eloop (gBB 2) 3 31 10367109614902 180247680 96458901 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T91 : PLift (qloop (gBB 2) 3 99987 57 10367109614902 180247680 96458901 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 2) 3 10367109614902 180247680 96458901 12 33 = true) := ⟨by decide +kernel⟩
private lemma O93 : gBB 3 31 10367109614902 180247680 96458901 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 10367109614902 180247680 96458901 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 10367109614902) (num := 180247680) (den := 96458901) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 10367109614902) (num := 180247680) (den := 96458901) (n := 99) (pw := 31) (s := 32) H85.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 10367109614902) (num := 180247680) (den := 96458901) (n := 98) (pw := 961) (s := 993) H86.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 10367109614902) (num := 180247680) (den := 96458901) (n := 97) (pw := 29791) (s := 30784) H87.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 10367109614902) (num := 180247680) (den := 96458901) (n := 96) (pw := 923521) (s := 954305) H88.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 10367109614902) (num := 180247680) (den := 96458901) (n := 95) (pw := 28629151) (s := 29583456) H89.down E90.down)))))) (qloop_seg (gBB 2) 3 10367109614902 180247680 96458901 12 99987 33 S92.down T91.down))

private def T94 : PLift (qloop (gBB 2) 3 99986 59 357486538444 5233190976 2797308129 = true) := ⟨by decide +kernel⟩
private def S95 : PLift (segQ (gBB 2) 3 357486538444 5233190976 2797308129 11 37 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 2) 3 357486538444 5233190976 2797308129 3 31 = true) := ⟨by decide +kernel⟩
private lemma O97 : gBB 3 31 357486538444 5233190976 2797308129 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 357486538444 5233190976 2797308129 3 99997 31 S96.down (qloop_seg (gBB 2) 3 357486538444 5233190976 2797308129 11 99986 37 S95.down T94.down))

private def C98 : PLift (caseOK 2 3 1 29 3 = true) := ⟨by decide +kernel⟩
private def C99 : PLift (caseOK 2 3 1 29 4 = true) := ⟨by decide +kernel⟩
private def C100 : PLift (caseOK 2 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C101 : PLift (caseOK 2 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C102 : PLift (caseOK 2 3 1 29 7 = true) := ⟨by decide +kernel⟩
private def C103 : PLift (caseOK 2 3 1 29 8 = true) := ⟨by decide +kernel⟩
private def C104 : PLift (caseOK 2 3 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH105 : qsR 2 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O93)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O97)
    · exact C98.down
    · exact C99.down
    · exact C100.down
    · exact C101.down
    · exact C102.down
    · exact C103.down
    · exact C104.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS106 : PLift (qsR 2 3 1 31 376 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 2 3 1 = true) := ⟨box_of XB83.down (qs_cut 382 (qs_split 19 5 377 QS84.down (qs_split 29 1 376 QH105 QS106.down)) (by decide +kernel))⟩

private def XB107 : PLift (baseB 2 3 2 = true) := ⟨by decide +kernel⟩
private def QS108 : PLift (qsR 2 3 2 19 5 = true) := ⟨by decide +kernel⟩
private def H109 : PLift ((gtest 98375178240 50833840827 || gBB 2 33 19671934753 98375178240 50833840827) = true) := ⟨by decide +kernel⟩
private def H110 : PLift ((gtest 3052704749760 1575849065637 || gBB 2 33 634578540 3052704749760 1575849065637) = true) := ⟨by decide +kernel⟩
private def H111 : PLift ((gtest 94636921466880 48851321034747 || gBB 2 33 20470275 94636921466880 48851321034747) = true) := ⟨by decide +kernel⟩
private def H112 : PLift ((gtest 2933747639697600 1514390952077157 || gBB 2 33 660331 2933747639697600 1514390952077157) = true) := ⟨by decide +kernel⟩
private def E113 : PLift (eloop (gBB 2) 3 31 609829977347 3074224320 1639801317 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T114 : PLift (qloop (gBB 2) 3 99985 61 609829977347 3074224320 1639801317 = true) := ⟨by decide +kernel⟩
private def S115 : PLift (segQ (gBB 2) 3 609829977347 3074224320 1639801317 14 33 = true) := ⟨by decide +kernel⟩
private lemma O116 : gBB 3 31 609829977347 3074224320 1639801317 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 609829977347 3074224320 1639801317 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 609829977347) (num := 3074224320) (den := 1639801317) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 609829977347) (num := 3074224320) (den := 1639801317) (n := 99) (pw := 31) (s := 32) H109.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 609829977347) (num := 3074224320) (den := 1639801317) (n := 98) (pw := 961) (s := 993) H110.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 609829977347) (num := 3074224320) (den := 1639801317) (n := 97) (pw := 29791) (s := 30784) H111.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 609829977347) (num := 3074224320) (den := 1639801317) (n := 96) (pw := 923521) (s := 954305) H112.down E113.down))))) (qloop_seg (gBB 2) 3 609829977347 3074224320 1639801317 14 99985 33 S115.down T114.down))

private def T117 : PLift (qloop (gBB 2) 3 99985 61 21028619908 89254979424 47554238193 = true) := ⟨by decide +kernel⟩
private def S118 : PLift (segQ (gBB 2) 3 21028619908 89254979424 47554238193 12 37 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 2) 3 21028619908 89254979424 47554238193 3 31 = true) := ⟨by decide +kernel⟩
private lemma O120 : gBB 3 31 21028619908 89254979424 47554238193 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 21028619908 89254979424 47554238193 3 99997 31 S119.down (qloop_seg (gBB 2) 3 21028619908 89254979424 47554238193 12 99985 37 S118.down T117.down))

private def C121 : PLift (caseOK 2 3 2 29 3 = true) := ⟨by decide +kernel⟩
private def C122 : PLift (caseOK 2 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C123 : PLift (caseOK 2 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C124 : PLift (caseOK 2 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C125 : PLift (caseOK 2 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C126 : PLift (caseOK 2 3 2 29 8 = true) := ⟨by decide +kernel⟩
private def C127 : PLift (caseOK 2 3 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH128 : qsR 2 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O116)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O120)
    · exact C121.down
    · exact C122.down
    · exact C123.down
    · exact C124.down
    · exact C125.down
    · exact C126.down
    · exact C127.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS129 : PLift (qsR 2 3 2 31 206 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 2 3 2 = true) := ⟨box_of XB107.down (qs_cut 212 (qs_split 19 5 207 QS108.down (qs_split 29 1 206 QH128 QS129.down)) (by decide +kernel))⟩

private def X72 : PLift (boxOK 2 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 116 (by decide +kernel) (by decide +kernel))⟩
private def XB130 : PLift (baseB 2 3 4 = true) := ⟨by decide +kernel⟩
private def QS131 : PLift (qsR 2 3 4 19 5 = true) := ⟨by decide +kernel⟩
private def C132 : PLift (caseOK 2 3 4 29 1 = true) := ⟨by decide +kernel⟩
private def C133 : PLift (caseOK 2 3 4 29 2 = true) := ⟨by decide +kernel⟩
private def C134 : PLift (caseOK 2 3 4 29 3 = true) := ⟨by decide +kernel⟩
private def C135 : PLift (caseOK 2 3 4 29 4 = true) := ⟨by decide +kernel⟩
private def C136 : PLift (caseOK 2 3 4 29 5 = true) := ⟨by decide +kernel⟩
private def C137 : PLift (caseOK 2 3 4 29 6 = true) := ⟨by decide +kernel⟩
private def C138 : PLift (caseOK 2 3 4 29 7 = true) := ⟨by decide +kernel⟩
private def C139 : PLift (caseOK 2 3 4 29 8 = true) := ⟨by decide +kernel⟩
private def C140 : PLift (caseOK 2 3 4 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH141 : qsR 2 3 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 3 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C132.down
    · exact C133.down
    · exact C134.down
    · exact C135.down
    · exact C136.down
    · exact C137.down
    · exact C138.down
    · exact C139.down
    · exact C140.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 3 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS142 : PLift (qsR 2 3 4 31 55 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 2 3 4 = true) := ⟨box_of XB130.down (qs_cut 61 (qs_split 19 5 56 QS131.down (qs_split 29 1 55 QH141 QS142.down)) (by decide +kernel))⟩

private def X74 : PLift (boxOK 2 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 2 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 2 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB143 : PLift (baseB 2 4 1 = true) := ⟨by decide +kernel⟩
private def QS144 : PLift (qsR 2 4 1 19 5 = true) := ⟨by decide +kernel⟩
private def T145 : PLift (qloop (gBB 2) 3 99987 57 942464510445 1982847600 1061047911 = true) := ⟨by decide +kernel⟩
private def S146 : PLift (segQ (gBB 2) 3 942464510445 1982847600 1061047911 10 37 = true) := ⟨by decide +kernel⟩
private def S147 : PLift (segQ (gBB 2) 3 942464510445 1982847600 1061047911 3 31 = true) := ⟨by decide +kernel⟩
private lemma O148 : gBB 3 31 942464510445 1982847600 1061047911 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 942464510445 1982847600 1061047911 3 99997 31 S147.down (qloop_seg (gBB 2) 3 942464510445 1982847600 1061047911 10 99987 37 S146.down T145.down))

private def T149 : PLift (qloop (gBB 2) 3 99986 59 32498776222 57568675320 30770389419 = true) := ⟨by decide +kernel⟩
private def S150 : PLift (segQ (gBB 2) 3 32498776222 57568675320 30770389419 8 43 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 2) 3 32498776222 57568675320 30770389419 6 31 = true) := ⟨by decide +kernel⟩
private lemma O152 : gBB 3 31 32498776222 57568675320 30770389419 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 32498776222 57568675320 30770389419 6 99994 31 S151.down (qloop_seg (gBB 2) 3 32498776222 57568675320 30770389419 8 99986 43 S150.down T149.down))

private def C153 : PLift (caseOK 2 4 1 29 3 = true) := ⟨by decide +kernel⟩
private def C154 : PLift (caseOK 2 4 1 29 4 = true) := ⟨by decide +kernel⟩
private def C155 : PLift (caseOK 2 4 1 29 5 = true) := ⟨by decide +kernel⟩
private def C156 : PLift (caseOK 2 4 1 29 6 = true) := ⟨by decide +kernel⟩
private def C157 : PLift (caseOK 2 4 1 29 7 = true) := ⟨by decide +kernel⟩
private def C158 : PLift (caseOK 2 4 1 29 8 = true) := ⟨by decide +kernel⟩
private def C159 : PLift (caseOK 2 4 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH160 : qsR 2 4 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 4 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O148)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O152)
    · exact C153.down
    · exact C154.down
    · exact C155.down
    · exact C156.down
    · exact C157.down
    · exact C158.down
    · exact C159.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 4 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS161 : PLift (qsR 2 4 1 31 226 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 2 4 1 = true) := ⟨box_of XB143.down (qs_cut 232 (qs_split 19 5 227 QS144.down (qs_split 29 1 226 QH160 QS161.down)) (by decide +kernel))⟩

private def XB162 : PLift (baseB 2 4 2 = true) := ⟨by decide +kernel⟩
private def QS163 : PLift (qsR 2 4 2 19 5 = true) := ⟨by decide +kernel⟩
private def T164 : PLift (qloop (gBB 2) 3 99985 61 55439088849 33818567400 18037814487 = true) := ⟨by decide +kernel⟩
private def S165 : PLift (segQ (gBB 2) 3 55439088849 33818567400 18037814487 12 37 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 2) 3 55439088849 33818567400 18037814487 3 31 = true) := ⟨by decide +kernel⟩
private lemma O167 : gBB 3 31 55439088849 33818567400 18037814487 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 55439088849 33818567400 18037814487 3 99997 31 S166.down (qloop_seg (gBB 2) 3 55439088849 33818567400 18037814487 12 99985 37 S165.down T164.down))

private def C168 : PLift (caseOK 2 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C169 : PLift (caseOK 2 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C170 : PLift (caseOK 2 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C171 : PLift (caseOK 2 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C172 : PLift (caseOK 2 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C173 : PLift (caseOK 2 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C174 : PLift (caseOK 2 4 2 29 8 = true) := ⟨by decide +kernel⟩
private def C175 : PLift (caseOK 2 4 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH176 : qsR 2 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 2 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O167)
    · exact C168.down
    · exact C169.down
    · exact C170.down
    · exact C171.down
    · exact C172.down
    · exact C173.down
    · exact C174.down
    · exact C175.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 2 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS177 : PLift (qsR 2 4 2 31 121 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 2 4 2 = true) := ⟨box_of XB162.down (qs_cut 127 (qs_split 19 5 122 QS163.down (qs_split 29 1 121 QH176 QS177.down)) (by decide +kernel))⟩

private def X79 : PLift (boxOK 2 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 2 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 2 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 2 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 2 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 140 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 2 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 2 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 2 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 2 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB178 : PLift (baseB 2 6 1 = true) := ⟨by decide +kernel⟩
private def QS179 : PLift (qsR 2 6 1 19 45 = true) := ⟨by decide +kernel⟩
private def QS180 : PLift (qsR 2 6 1 109 37 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 2 6 1 = true) := ⟨box_of XB178.down (qs_cut 82 (qs_split 19 45 37 QS179.down QS180.down) (by decide +kernel))⟩

private def X89 : PLift (boxOK 2 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 2 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 2 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 2 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 2 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 2 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 2 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 2 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 2 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 2 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 2 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 2 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB181 : PLift (baseB 3 1 1 = true) := ⟨by decide +kernel⟩
private def QS182 : PLift (qsR 3 1 1 19 5 = true) := ⟨by decide +kernel⟩
private def T183 : PLift (qloop (gBB 2) 3 99989 53 179202894771880 10368000 5580267 = true) := ⟨by decide +kernel⟩
private def S184 : PLift (segQ (gBB 2) 3 179202894771880 10368000 5580267 8 37 = true) := ⟨by decide +kernel⟩
private def S185 : PLift (segQ (gBB 2) 3 179202894771880 10368000 5580267 3 31 = true) := ⟨by decide +kernel⟩
private lemma O186 : gBB 3 31 179202894771880 10368000 5580267 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 179202894771880 10368000 5580267 3 99997 31 S185.down (qloop_seg (gBB 2) 3 179202894771880 10368000 5580267 8 99989 37 S184.down T183.down))

private def T187 : PLift (qloop (gBB 2) 3 99989 53 6179410164547 301017600 161827743 = true) := ⟨by decide +kernel⟩
private def S188 : PLift (segQ (gBB 2) 3 6179410164547 301017600 161827743 6 41 = true) := ⟨by decide +kernel⟩
private def S189 : PLift (segQ (gBB 2) 3 6179410164547 301017600 161827743 5 31 = true) := ⟨by decide +kernel⟩
private lemma O190 : gBB 3 31 6179410164547 301017600 161827743 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6179410164547 301017600 161827743 5 99995 31 S189.down (qloop_seg (gBB 2) 3 6179410164547 301017600 161827743 6 99989 41 S188.down T187.down))

private def C191 : PLift (caseOK 3 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C192 : PLift (caseOK 3 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C193 : PLift (caseOK 3 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C194 : PLift (caseOK 3 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C195 : PLift (caseOK 3 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C196 : PLift (caseOK 3 1 1 29 8 = true) := ⟨by decide +kernel⟩
private def C197 : PLift (caseOK 3 1 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH198 : qsR 3 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 3 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O186)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O190)
    · exact C191.down
    · exact C192.down
    · exact C193.down
    · exact C194.down
    · exact C195.down
    · exact C196.down
    · exact C197.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 3 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS199 : PLift (qsR 3 1 1 31 500 = true) := ⟨by decide +kernel⟩
private def QS200 : PLift (qsR 3 1 1 1031 178 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 3 1 1 = true) := ⟨box_of XB181.down (qs_cut 684 (qs_split 19 5 679 QS182.down (qs_split 29 1 678 QH198 (qs_split 31 500 178 QS199.down QS200.down))) (by decide +kernel))⟩

private def XB201 : PLift (baseB 3 1 2 = true) := ⟨by decide +kernel⟩
private def QS202 : PLift (qsR 3 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def T203 : PLift (qloop (gBB 2) 3 99988 55 10541346751287 176832000 94864539 = true) := ⟨by decide +kernel⟩
private def S204 : PLift (segQ (gBB 2) 3 10541346751287 176832000 94864539 9 37 = true) := ⟨by decide +kernel⟩
private def S205 : PLift (segQ (gBB 2) 3 10541346751287 176832000 94864539 3 31 = true) := ⟨by decide +kernel⟩
private lemma O206 : gBB 3 31 10541346751287 176832000 94864539 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 10541346751287 176832000 94864539 3 99997 31 S205.down (qloop_seg (gBB 2) 3 10541346751287 176832000 94864539 9 99988 37 S204.down T203.down))

private def T207 : PLift (qloop (gBB 2) 3 99987 57 363494715561 5134022400 2751071631 = true) := ⟨by decide +kernel⟩
private def S208 : PLift (segQ (gBB 2) 3 363494715561 5134022400 2751071631 7 43 = true) := ⟨by decide +kernel⟩
private def S209 : PLift (segQ (gBB 2) 3 363494715561 5134022400 2751071631 6 31 = true) := ⟨by decide +kernel⟩
private lemma O210 : gBB 3 31 363494715561 5134022400 2751071631 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 363494715561 5134022400 2751071631 6 99994 31 S209.down (qloop_seg (gBB 2) 3 363494715561 5134022400 2751071631 7 99987 43 S208.down T207.down))

private def C211 : PLift (caseOK 3 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C212 : PLift (caseOK 3 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C213 : PLift (caseOK 3 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C214 : PLift (caseOK 3 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C215 : PLift (caseOK 3 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C216 : PLift (caseOK 3 1 2 29 8 = true) := ⟨by decide +kernel⟩
private def C217 : PLift (caseOK 3 1 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH218 : qsR 3 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 3 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O206)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O210)
    · exact C211.down
    · exact C212.down
    · exact C213.down
    · exact C214.down
    · exact C215.down
    · exact C216.down
    · exact C217.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 3 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS219 : PLift (qsR 3 1 2 31 377 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB201.down (qs_cut 383 (qs_split 19 5 378 QS202.down (qs_split 29 1 377 QH218 QS219.down)) (by decide +kernel))⟩

private def X103 : PLift (boxOK 3 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 213 (by decide +kernel) (by decide +kernel))⟩
private def XB220 : PLift (baseB 3 1 4 = true) := ⟨by decide +kernel⟩
private def QS221 : PLift (qsR 3 1 4 19 5 = true) := ⟨by decide +kernel⟩
private def C222 : PLift (caseOK 3 1 4 29 1 = true) := ⟨by decide +kernel⟩
private def C223 : PLift (caseOK 3 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def C224 : PLift (caseOK 3 1 4 29 3 = true) := ⟨by decide +kernel⟩
private def C225 : PLift (caseOK 3 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C226 : PLift (caseOK 3 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C227 : PLift (caseOK 3 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C228 : PLift (caseOK 3 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C229 : PLift (caseOK 3 1 4 29 8 = true) := ⟨by decide +kernel⟩
private def C230 : PLift (caseOK 3 1 4 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH231 : qsR 3 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 3 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C222.down
    · exact C223.down
    · exact C224.down
    · exact C225.down
    · exact C226.down
    · exact C227.down
    · exact C228.down
    · exact C229.down
    · exact C230.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 3 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS232 : PLift (qsR 3 1 4 31 110 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 3 1 4 = true) := ⟨box_of XB220.down (qs_cut 116 (qs_split 19 5 111 QS221.down (qs_split 29 1 110 QH231 QS232.down)) (by decide +kernel))⟩

private def X105 : PLift (boxOK 3 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 3 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 3 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 3 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 3 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 419 (by decide +kernel) (by decide +kernel))⟩
private def XB233 : PLift (baseB 3 2 2 = true) := ⟨by decide +kernel⟩
private def QS234 : PLift (qsR 3 2 2 19 151 = true) := ⟨by decide +kernel⟩
private def QS235 : PLift (qsR 3 2 2 321 82 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB233.down (qs_cut 233 (qs_split 19 151 82 QS234.down QS235.down) (by decide +kernel))⟩

private def X111 : PLift (boxOK 3 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 128 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 3 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 3 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 3 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 3 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB236 : PLift (baseB 3 3 1 = true) := ⟨by decide +kernel⟩
private def QS237 : PLift (qsR 3 3 1 19 5 = true) := ⟨by decide +kernel⟩
private def H238 : PLift ((gtest 40476672000 20931581517 || gBB 2 33 47774698686 40476672000 20931581517) = true) := ⟨by decide +kernel⟩
private def H239 : PLift ((gtest 1256041728000 648879027027 || gBB 2 33 1541119312 1256041728000 648879027027) = true) := ⟨by decide +kernel⟩
private def H240 : PLift ((gtest 38938558464000 20115249837837 || gBB 2 33 49713526 38938558464000 20115249837837) = true) := ⟨by decide +kernel⟩
private def H241 : PLift ((gtest 1207096577280000 623572744972947 || gBB 2 33 1603662 1207096577280000 623572744972947) = true) := ⟨by decide +kernel⟩
private def H242 : PLift ((gtest 37419995160576000 19330755094161357 || gBB 2 33 51731 37419995160576000 19330755094161357) = true) := ⟨by decide +kernel⟩
private def E243 : PLift (eloop (gBB 2) 3 31 1481015659271 1264896000 675212307 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T244 : PLift (qloop (gBB 2) 3 99986 59 1481015659271 1264896000 675212307 = true) := ⟨by decide +kernel⟩
private def S245 : PLift (segQ (gBB 2) 3 1481015659271 1264896000 675212307 13 33 = true) := ⟨by decide +kernel⟩
private lemma O246 : gBB 3 31 1481015659271 1264896000 675212307 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1481015659271 1264896000 675212307 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1481015659271) (num := 1264896000) (den := 675212307) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1481015659271) (num := 1264896000) (den := 675212307) (n := 99) (pw := 31) (s := 32) H238.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1481015659271) (num := 1264896000) (den := 675212307) (n := 98) (pw := 961) (s := 993) H239.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1481015659271) (num := 1264896000) (den := 675212307) (n := 97) (pw := 29791) (s := 30784) H240.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1481015659271) (num := 1264896000) (den := 675212307) (n := 96) (pw := 923521) (s := 954305) H241.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1481015659271) (num := 1264896000) (den := 675212307) (n := 95) (pw := 28629151) (s := 29583456) H242.down E243.down)))))) (qloop_seg (gBB 2) 3 1481015659271 1264896000 675212307 13 99986 33 S245.down T244.down))

private def T247 : PLift (qloop (gBB 2) 3 99985 61 51069505492 36724147200 19581156903 = true) := ⟨by decide +kernel⟩
private def S248 : PLift (segQ (gBB 2) 3 51069505492 36724147200 19581156903 12 37 = true) := ⟨by decide +kernel⟩
private def S249 : PLift (segQ (gBB 2) 3 51069505492 36724147200 19581156903 3 31 = true) := ⟨by decide +kernel⟩
private lemma O250 : gBB 3 31 51069505492 36724147200 19581156903 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 51069505492 36724147200 19581156903 3 99997 31 S249.down (qloop_seg (gBB 2) 3 51069505492 36724147200 19581156903 12 99985 37 S248.down T247.down))

private def C251 : PLift (caseOK 3 3 1 29 3 = true) := ⟨by decide +kernel⟩
private def C252 : PLift (caseOK 3 3 1 29 4 = true) := ⟨by decide +kernel⟩
private def C253 : PLift (caseOK 3 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C254 : PLift (caseOK 3 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C255 : PLift (caseOK 3 3 1 29 7 = true) := ⟨by decide +kernel⟩
private def C256 : PLift (caseOK 3 3 1 29 8 = true) := ⟨by decide +kernel⟩
private def C257 : PLift (caseOK 3 3 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH258 : qsR 3 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 3 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O246)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O250)
    · exact C251.down
    · exact C252.down
    · exact C253.down
    · exact C254.down
    · exact C255.down
    · exact C256.down
    · exact C257.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 3 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS259 : PLift (qsR 3 3 1 31 249 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 3 3 1 = true) := ⟨box_of XB236.down (qs_cut 255 (qs_split 19 5 250 QS237.down (qs_split 29 1 249 QH258 QS259.down)) (by decide +kernel))⟩

private def XB260 : PLift (baseB 3 3 2 = true) := ⟨by decide +kernel⟩
private def QS261 : PLift (qsR 3 3 2 19 5 = true) := ⟨by decide +kernel⟩
private def H262 : PLift ((gtest 690352128000 355836885789 || gBB 2 33 2810276393 690352128000 355836885789) = true) := ⟨by decide +kernel⟩
private def H263 : PLift ((gtest 21422489472000 11030943459459 || gBB 2 33 90654077 21422489472000 11030943459459) = true) := ⟨by decide +kernel⟩
private def H264 : PLift ((gtest 664118747136000 341959247243229 || gBB 2 33 2924325 664118747136000 341959247243229) = true) := ⟨by decide +kernel⟩
private def H265 : PLift ((gtest 20587702734720000 10600736664540099 || gBB 2 33 94333 20587702734720000 10600736664540099) = true) := ⟨by decide +kernel⟩
private def E266 : PLift (eloop (gBB 2) 3 31 87118568192 21573504000 11478609219 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T267 : PLift (qloop (gBB 2) 3 99984 63 87118568192 21573504000 11478609219 = true) := ⟨by decide +kernel⟩
private def S268 : PLift (segQ (gBB 2) 3 87118568192 21573504000 11478609219 15 33 = true) := ⟨by decide +kernel⟩
private lemma O269 : gBB 3 31 87118568192 21573504000 11478609219 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 87118568192 21573504000 11478609219 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 87118568192) (num := 21573504000) (den := 11478609219) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 87118568192) (num := 21573504000) (den := 11478609219) (n := 99) (pw := 31) (s := 32) H262.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 87118568192) (num := 21573504000) (den := 11478609219) (n := 98) (pw := 961) (s := 993) H263.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 87118568192) (num := 21573504000) (den := 11478609219) (n := 97) (pw := 29791) (s := 30784) H264.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 87118568192) (num := 21573504000) (den := 11478609219) (n := 96) (pw := 923521) (s := 954305) H265.down E266.down))))) (qloop_seg (gBB 2) 3 87118568192 21573504000 11478609219 15 99984 33 S268.down T267.down))

private def T270 : PLift (qloop (gBB 2) 3 99983 65 3004088558 626350732800 332879667351 = true) := ⟨by decide +kernel⟩
private def S271 : PLift (segQ (gBB 2) 3 3004088558 626350732800 332879667351 14 37 = true) := ⟨by decide +kernel⟩
private def S272 : PLift (segQ (gBB 2) 3 3004088558 626350732800 332879667351 3 31 = true) := ⟨by decide +kernel⟩
private lemma O273 : gBB 3 31 3004088558 626350732800 332879667351 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3004088558 626350732800 332879667351 3 99997 31 S272.down (qloop_seg (gBB 2) 3 3004088558 626350732800 332879667351 14 99983 37 S271.down T270.down))

private def C274 : PLift (caseOK 3 3 2 29 3 = true) := ⟨by decide +kernel⟩
private def C275 : PLift (caseOK 3 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C276 : PLift (caseOK 3 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C277 : PLift (caseOK 3 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C278 : PLift (caseOK 3 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C279 : PLift (caseOK 3 3 2 29 8 = true) := ⟨by decide +kernel⟩
private def C280 : PLift (caseOK 3 3 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH281 : qsR 3 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 3 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O269)
    · exact (caseOK_of (q := 29) (e := 2) (by norm_num [PF]) O273)
    · exact C274.down
    · exact C275.down
    · exact C276.down
    · exact C277.down
    · exact C278.down
    · exact C279.down
    · exact C280.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 3 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS282 : PLift (qsR 3 3 2 31 134 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB260.down (qs_cut 140 (qs_split 19 5 135 QS261.down (qs_split 29 1 134 QH281 QS282.down)) (by decide +kernel))⟩

private def X118 : PLift (boxOK 3 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 3 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 3 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 3 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB283 : PLift (baseB 3 4 1 = true) := ⟨by decide +kernel⟩
private def QS284 : PLift (qsR 3 4 1 19 5 = true) := ⟨by decide +kernel⟩
private def H285 : PLift ((gtest 445271040000 230247396687 || gBB 2 33 4343154426 445271040000 230247396687) = true) := ⟨by decide +kernel⟩
private def H286 : PLift ((gtest 13817316960000 7137669297297 || gBB 2 33 140101755 13817316960000 7137669297297) = true) := ⟨by decide +kernel⟩
private def H287 : PLift ((gtest 428350740480000 221267748216207 || gBB 2 33 4519411 428350740480000 221267748216207) = true) := ⟨by decide +kernel⟩
private def H288 : PLift ((gtest 13278886869600000 6859300194702417 || gBB 2 33 145787 13278886869600000 6859300194702417) = true) := ⟨by decide +kernel⟩
private def E289 : PLift (eloop (gBB 2) 3 31 134637787206 13914720000 7427335377 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T290 : PLift (qloop (gBB 2) 3 99986 59 134637787206 13914720000 7427335377 = true) := ⟨by decide +kernel⟩
private def S291 : PLift (segQ (gBB 2) 3 134637787206 13914720000 7427335377 13 33 = true) := ⟨by decide +kernel⟩
private lemma O292 : gBB 3 31 134637787206 13914720000 7427335377 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 134637787206 13914720000 7427335377 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 134637787206) (num := 13914720000) (den := 7427335377) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 134637787206) (num := 13914720000) (den := 7427335377) (n := 99) (pw := 31) (s := 32) H285.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 134637787206) (num := 13914720000) (den := 7427335377) (n := 98) (pw := 961) (s := 993) H286.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 134637787206) (num := 13914720000) (den := 7427335377) (n := 97) (pw := 29791) (s := 30784) H287.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 134637787206) (num := 13914720000) (den := 7427335377) (n := 96) (pw := 923521) (s := 954305) H288.down E289.down))))) (qloop_seg (gBB 2) 3 134637787206 13914720000 7427335377 13 99986 33 S291.down T290.down))

private def C293 : PLift (caseOK 3 4 1 29 2 = true) := ⟨by decide +kernel⟩
private def C294 : PLift (caseOK 3 4 1 29 3 = true) := ⟨by decide +kernel⟩
private def C295 : PLift (caseOK 3 4 1 29 4 = true) := ⟨by decide +kernel⟩
private def C296 : PLift (caseOK 3 4 1 29 5 = true) := ⟨by decide +kernel⟩
private def C297 : PLift (caseOK 3 4 1 29 6 = true) := ⟨by decide +kernel⟩
private def C298 : PLift (caseOK 3 4 1 29 7 = true) := ⟨by decide +kernel⟩
private def C299 : PLift (caseOK 3 4 1 29 8 = true) := ⟨by decide +kernel⟩
private def C300 : PLift (caseOK 3 4 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH301 : qsR 3 4 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 3 4 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O292)
    · exact C293.down
    · exact C294.down
    · exact C295.down
    · exact C296.down
    · exact C297.down
    · exact C298.down
    · exact C299.down
    · exact C300.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 3 4 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS302 : PLift (qsR 3 4 1 31 148 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 3 4 1 = true) := ⟨box_of XB283.down (qs_cut 154 (qs_split 19 5 149 QS284.down (qs_split 29 1 148 QH301 QS302.down)) (by decide +kernel))⟩

private def XB303 : PLift (baseB 3 4 2 = true) := ⟨by decide +kernel⟩
private def QS304 : PLift (qsR 3 4 2 19 5 = true) := ⟨by decide +kernel⟩
private def T305 : PLift (qloop (gBB 2) 3 99984 63 7919869835 237323280000 126264701409 = true) := ⟨by decide +kernel⟩
private def S306 : PLift (segQ (gBB 2) 3 7919869835 237323280000 126264701409 13 37 = true) := ⟨by decide +kernel⟩
private def S307 : PLift (segQ (gBB 2) 3 7919869835 237323280000 126264701409 3 31 = true) := ⟨by decide +kernel⟩
private lemma O308 : gBB 3 31 7919869835 237323280000 126264701409 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 7919869835 237323280000 126264701409 3 99997 31 S307.down (qloop_seg (gBB 2) 3 7919869835 237323280000 126264701409 13 99984 37 S306.down T305.down))

private def C309 : PLift (caseOK 3 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C310 : PLift (caseOK 3 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C311 : PLift (caseOK 3 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C312 : PLift (caseOK 3 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C313 : PLift (caseOK 3 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C314 : PLift (caseOK 3 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C315 : PLift (caseOK 3 4 2 29 8 = true) := ⟨by decide +kernel⟩
private def C316 : PLift (caseOK 3 4 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH317 : qsR 3 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 3 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O308)
    · exact C309.down
    · exact C310.down
    · exact C311.down
    · exact C312.down
    · exact C313.down
    · exact C314.down
    · exact C315.down
    · exact C316.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 3 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS318 : PLift (qsR 3 4 2 31 77 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 3 4 2 = true) := ⟨box_of XB303.down (qs_cut 83 (qs_split 19 5 78 QS304.down (qs_split 29 1 77 QH317 QS318.down)) (by decide +kernel))⟩

private def X124 : PLift (boxOK 3 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 3 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 3 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 3 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 91 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 3 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 3 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 3 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 3 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 3 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 3 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 3 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 3 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 3 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 3 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 3 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 3 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 3 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB319 : PLift (baseB 4 1 1 = true) := ⟨by decide +kernel⟩
private def QS320 : PLift (qsR 4 1 1 19 5 = true) := ⟨by decide +kernel⟩
private def T321 : PLift (qloop (gBB 2) 3 99989 53 25600413538840 72601920 39061869 = true) := ⟨by decide +kernel⟩
private def S322 : PLift (segQ (gBB 2) 3 25600413538840 72601920 39061869 6 41 = true) := ⟨by decide +kernel⟩
private def S323 : PLift (segQ (gBB 2) 3 25600413538840 72601920 39061869 5 31 = true) := ⟨by decide +kernel⟩
private lemma O324 : gBB 3 31 25600413538840 72601920 39061869 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 25600413538840 72601920 39061869 5 99995 31 S323.down (qloop_seg (gBB 2) 3 25600413538840 72601920 39061869 6 99989 41 S322.down T321.down))

private def C325 : PLift (caseOK 4 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def C326 : PLift (caseOK 4 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C327 : PLift (caseOK 4 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C328 : PLift (caseOK 4 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C329 : PLift (caseOK 4 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C330 : PLift (caseOK 4 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C331 : PLift (caseOK 4 1 1 29 8 = true) := ⟨by decide +kernel⟩
private def C332 : PLift (caseOK 4 1 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH333 : qsR 4 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 4 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O324)
    · exact C325.down
    · exact C326.down
    · exact C327.down
    · exact C328.down
    · exact C329.down
    · exact C330.down
    · exact C331.down
    · exact C332.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 4 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS334 : PLift (qsR 4 1 1 31 454 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB319.down (qs_cut 460 (qs_split 19 5 455 QS320.down (qs_split 29 1 454 QH333 QS334.down)) (by decide +kernel))⟩

private def XB335 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def QS336 : PLift (qsR 4 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def T337 : PLift (qloop (gBB 2) 3 99988 55 1505906678755 1238266080 664051773 = true) := ⟨by decide +kernel⟩
private def S338 : PLift (segQ (gBB 2) 3 1505906678755 1238266080 664051773 9 37 = true) := ⟨by decide +kernel⟩
private def S339 : PLift (segQ (gBB 2) 3 1505906678755 1238266080 664051773 3 31 = true) := ⟨by decide +kernel⟩
private lemma O340 : gBB 3 31 1505906678755 1238266080 664051773 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1505906678755 1238266080 664051773 3 99997 31 S339.down (qloop_seg (gBB 2) 3 1505906678755 1238266080 664051773 9 99988 37 S338.down T337.down))

private def C341 : PLift (caseOK 4 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def C342 : PLift (caseOK 4 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C343 : PLift (caseOK 4 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C344 : PLift (caseOK 4 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C345 : PLift (caseOK 4 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C346 : PLift (caseOK 4 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C347 : PLift (caseOK 4 1 2 29 8 = true) := ⟨by decide +kernel⟩
private def C348 : PLift (caseOK 4 1 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH349 : qsR 4 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 4 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O340)
    · exact C341.down
    · exact C342.down
    · exact C343.down
    · exact C344.down
    · exact C345.down
    · exact C346.down
    · exact C347.down
    · exact C348.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 4 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS350 : PLift (qsR 4 1 2 31 250 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB335.down (qs_cut 256 (qs_split 19 5 251 QS336.down (qs_split 29 1 250 QH349 QS350.down)) (by decide +kernel))⟩

private def X143 : PLift (boxOK 4 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 141 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 4 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 4 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 4 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 4 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 4 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 281 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 4 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 154 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 4 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 4 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 4 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 4 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB351 : PLift (baseB 4 3 1 = true) := ⟨by decide +kernel⟩
private def QS352 : PLift (qsR 4 3 1 19 5 = true) := ⟨by decide +kernel⟩
private def H353 : PLift ((gtest 283437895680 146521070619 || gBB 2 33 6824956955 283437895680 146521070619) = true) := ⟨by decide +kernel⟩
private def H354 : PLift ((gtest 8795432200320 4542153189189 || gBB 2 33 220159901 8795432200320 4542153189189) = true) := ⟨by decide +kernel⟩
private def H355 : PLift ((gtest 272667255644160 140806748864859 || gBB 2 33 7101932 272667255644160 140806748864859) = true) := ⟨by decide +kernel⟩
private def H356 : PLift ((gtest 8452693782403200 4365009214810629 || gBB 2 33 229094 8452693782403200 4365009214810629) = true) := ⟨by decide +kernel⟩
private def E357 : PLift (eloop (gBB 2) 3 31 211573665610 8857434240 4726486149 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T358 : PLift (qloop (gBB 2) 3 99985 61 211573665610 8857434240 4726486149 = true) := ⟨by decide +kernel⟩
private def S359 : PLift (segQ (gBB 2) 3 211573665610 8857434240 4726486149 14 33 = true) := ⟨by decide +kernel⟩
private lemma O360 : gBB 3 31 211573665610 8857434240 4726486149 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 211573665610 8857434240 4726486149 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 211573665610) (num := 8857434240) (den := 4726486149) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 211573665610) (num := 8857434240) (den := 4726486149) (n := 99) (pw := 31) (s := 32) H353.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 211573665610) (num := 8857434240) (den := 4726486149) (n := 98) (pw := 961) (s := 993) H354.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 211573665610) (num := 8857434240) (den := 4726486149) (n := 97) (pw := 29791) (s := 30784) H355.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 211573665610) (num := 8857434240) (den := 4726486149) (n := 96) (pw := 923521) (s := 954305) H356.down E357.down))))) (qloop_seg (gBB 2) 3 211573665610 8857434240 4726486149 14 99985 33 S359.down T358.down))

private def C361 : PLift (caseOK 4 3 1 29 2 = true) := ⟨by decide +kernel⟩
private def C362 : PLift (caseOK 4 3 1 29 3 = true) := ⟨by decide +kernel⟩
private def C363 : PLift (caseOK 4 3 1 29 4 = true) := ⟨by decide +kernel⟩
private def C364 : PLift (caseOK 4 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C365 : PLift (caseOK 4 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C366 : PLift (caseOK 4 3 1 29 7 = true) := ⟨by decide +kernel⟩
private def C367 : PLift (caseOK 4 3 1 29 8 = true) := ⟨by decide +kernel⟩
private def C368 : PLift (caseOK 4 3 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH369 : qsR 4 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 4 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O360)
    · exact C361.down
    · exact C362.down
    · exact C363.down
    · exact C364.down
    · exact C365.down
    · exact C366.down
    · exact C367.down
    · exact C368.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 4 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS370 : PLift (qsR 4 3 1 31 164 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB351.down (qs_cut 170 (qs_split 19 5 165 QS352.down (qs_split 29 1 164 QH369 QS370.down)) (by decide +kernel))⟩

private def XB371 : PLift (baseB 4 3 2 = true) := ⟨by decide +kernel⟩
private def QS372 : PLift (qsR 4 3 2 19 5 = true) := ⟨by decide +kernel⟩
private def T373 : PLift (qloop (gBB 2) 3 99984 63 12445509741 151068461760 80350264533 = true) := ⟨by decide +kernel⟩
private def S374 : PLift (segQ (gBB 2) 3 12445509741 151068461760 80350264533 13 37 = true) := ⟨by decide +kernel⟩
private def S375 : PLift (segQ (gBB 2) 3 12445509741 151068461760 80350264533 3 31 = true) := ⟨by decide +kernel⟩
private lemma O376 : gBB 3 31 12445509741 151068461760 80350264533 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 12445509741 151068461760 80350264533 3 99997 31 S375.down (qloop_seg (gBB 2) 3 12445509741 151068461760 80350264533 13 99984 37 S374.down T373.down))

private def C377 : PLift (caseOK 4 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def C378 : PLift (caseOK 4 3 2 29 3 = true) := ⟨by decide +kernel⟩
private def C379 : PLift (caseOK 4 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C380 : PLift (caseOK 4 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C381 : PLift (caseOK 4 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C382 : PLift (caseOK 4 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C383 : PLift (caseOK 4 3 2 29 8 = true) := ⟨by decide +kernel⟩
private def C384 : PLift (caseOK 4 3 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH385 : qsR 4 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 4 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O376)
    · exact C377.down
    · exact C378.down
    · exact C379.down
    · exact C380.down
    · exact C381.down
    · exact C382.down
    · exact C383.down
    · exact C384.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 4 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS386 : PLift (qsR 4 3 2 31 85 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 4 3 2 = true) := ⟨box_of XB371.down (qs_cut 91 (qs_split 19 5 86 QS372.down (qs_split 29 1 85 QH385 QS386.down)) (by decide +kernel))⟩

private def X156 : PLift (boxOK 4 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 4 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 4 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def XB387 : PLift (baseB 4 4 1 = true) := ⟨by decide +kernel⟩
private def QS388 : PLift (qsR 4 4 1 19 5 = true) := ⟨by decide +kernel⟩
private def T389 : PLift (qloop (gBB 2) 3 99985 61 19233969600 97437826800 51991347639 = true) := ⟨by decide +kernel⟩
private def S390 : PLift (segQ (gBB 2) 3 19233969600 97437826800 51991347639 9 43 = true) := ⟨by decide +kernel⟩
private def S391 : PLift (segQ (gBB 2) 3 19233969600 97437826800 51991347639 6 31 = true) := ⟨by decide +kernel⟩
private lemma O392 : gBB 3 31 19233969600 97437826800 51991347639 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 19233969600 97437826800 51991347639 6 99994 31 S391.down (qloop_seg (gBB 2) 3 19233969600 97437826800 51991347639 9 99985 43 S390.down T389.down))

private def C393 : PLift (caseOK 4 4 1 29 2 = true) := ⟨by decide +kernel⟩
private def C394 : PLift (caseOK 4 4 1 29 3 = true) := ⟨by decide +kernel⟩
private def C395 : PLift (caseOK 4 4 1 29 4 = true) := ⟨by decide +kernel⟩
private def C396 : PLift (caseOK 4 4 1 29 5 = true) := ⟨by decide +kernel⟩
private def C397 : PLift (caseOK 4 4 1 29 6 = true) := ⟨by decide +kernel⟩
private def C398 : PLift (caseOK 4 4 1 29 7 = true) := ⟨by decide +kernel⟩
private def C399 : PLift (caseOK 4 4 1 29 8 = true) := ⟨by decide +kernel⟩
private def C400 : PLift (caseOK 4 4 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH401 : qsR 4 4 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 4 4 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O392)
    · exact C393.down
    · exact C394.down
    · exact C395.down
    · exact C396.down
    · exact C397.down
    · exact C398.down
    · exact C399.down
    · exact C400.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 4 4 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS402 : PLift (qsR 4 4 1 31 95 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 4 4 1 = true) := ⟨box_of XB387.down (qs_cut 101 (qs_split 19 5 96 QS388.down (qs_split 29 1 95 QH401 QS402.down)) (by decide +kernel))⟩

private def XB403 : PLift (baseB 4 4 2 = true) := ⟨by decide +kernel⟩
private def QS404 : PLift (qsR 4 4 2 19 5 = true) := ⟨by decide +kernel⟩
private def C405 : PLift (caseOK 4 4 2 29 1 = true) := ⟨by decide +kernel⟩
private def C406 : PLift (caseOK 4 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C407 : PLift (caseOK 4 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C408 : PLift (caseOK 4 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C409 : PLift (caseOK 4 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C410 : PLift (caseOK 4 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C411 : PLift (caseOK 4 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C412 : PLift (caseOK 4 4 2 29 8 = true) := ⟨by decide +kernel⟩
private def C413 : PLift (caseOK 4 4 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH414 : qsR 4 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 4 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C405.down
    · exact C406.down
    · exact C407.down
    · exact C408.down
    · exact C409.down
    · exact C410.down
    · exact C411.down
    · exact C412.down
    · exact C413.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 4 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS415 : PLift (qsR 4 4 2 31 46 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 4 4 2 = true) := ⟨box_of XB403.down (qs_cut 52 (qs_split 19 5 47 QS404.down (qs_split 29 1 46 QH414 QS415.down)) (by decide +kernel))⟩

private def X161 : PLift (boxOK 4 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 4 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 4 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 4 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 4 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 4 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 4 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 4 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 4 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 4 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 4 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 4 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 4 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB416 : PLift (baseB 5 1 1 = true) := ⟨by decide +kernel⟩
private def QS417 : PLift (qsR 5 1 1 19 5 = true) := ⟨by decide +kernel⟩
private def C418 : PLift (caseOK 5 1 1 29 1 = true) := ⟨by decide +kernel⟩
private def C419 : PLift (caseOK 5 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def C420 : PLift (caseOK 5 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C421 : PLift (caseOK 5 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C422 : PLift (caseOK 5 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C423 : PLift (caseOK 5 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C424 : PLift (caseOK 5 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C425 : PLift (caseOK 5 1 1 29 8 = true) := ⟨by decide +kernel⟩
private def C426 : PLift (caseOK 5 1 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH427 : qsR 5 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 5 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C418.down
    · exact C419.down
    · exact C420.down
    · exact C421.down
    · exact C422.down
    · exact C423.down
    · exact C424.down
    · exact C425.down
    · exact C426.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 5 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS428 : PLift (qsR 5 1 1 31 302 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 5 1 1 = true) := ⟨box_of XB416.down (qs_cut 308 (qs_split 19 5 303 QS417.down (qs_split 29 1 302 QH427 QS428.down)) (by decide +kernel))⟩

private def XB429 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS430 : PLift (qsR 5 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def C431 : PLift (caseOK 5 1 2 29 1 = true) := ⟨by decide +kernel⟩
private def C432 : PLift (caseOK 5 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def C433 : PLift (caseOK 5 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C434 : PLift (caseOK 5 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C435 : PLift (caseOK 5 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C436 : PLift (caseOK 5 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C437 : PLift (caseOK 5 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C438 : PLift (caseOK 5 1 2 29 8 = true) := ⟨by decide +kernel⟩
private def C439 : PLift (caseOK 5 1 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH440 : qsR 5 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 5 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C431.down
    · exact C432.down
    · exact C433.down
    · exact C434.down
    · exact C435.down
    · exact C436.down
    · exact C437.down
    · exact C438.down
    · exact C439.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 5 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS441 : PLift (qsR 5 1 2 31 164 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB429.down (qs_cut 170 (qs_split 19 5 165 QS430.down (qs_split 29 1 164 QH440 QS441.down)) (by decide +kernel))⟩

private def X176 : PLift (boxOK 5 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 5 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 5 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 5 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 5 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 187 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 5 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 5 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 5 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 5 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 5 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB442 : PLift (baseB 5 3 1 = true) := ⟨by decide +kernel⟩
private def QS443 : PLift (qsR 5 3 1 19 5 = true) := ⟨by decide +kernel⟩
private def T444 : PLift (qloop (gBB 2) 3 99985 61 30224809372 62005201920 33085403043 = true) := ⟨by decide +kernel⟩
private def S445 : PLift (segQ (gBB 2) 3 30224809372 62005201920 33085403043 1 59 = true) := ⟨by decide +kernel⟩
private def S446 : PLift (segQ (gBB 2) 3 30224809372 62005201920 33085403043 14 31 = true) := ⟨by decide +kernel⟩
private lemma O447 : gBB 3 31 30224809372 62005201920 33085403043 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 30224809372 62005201920 33085403043 14 99986 31 S446.down (qloop_seg (gBB 2) 3 30224809372 62005201920 33085403043 1 99985 59 S445.down T444.down))

private def C448 : PLift (caseOK 5 3 1 29 2 = true) := ⟨by decide +kernel⟩
private def C449 : PLift (caseOK 5 3 1 29 3 = true) := ⟨by decide +kernel⟩
private def C450 : PLift (caseOK 5 3 1 29 4 = true) := ⟨by decide +kernel⟩
private def C451 : PLift (caseOK 5 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C452 : PLift (caseOK 5 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C453 : PLift (caseOK 5 3 1 29 7 = true) := ⟨by decide +kernel⟩
private def C454 : PLift (caseOK 5 3 1 29 8 = true) := ⟨by decide +kernel⟩
private def C455 : PLift (caseOK 5 3 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH456 : qsR 5 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 5 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O447)
    · exact C448.down
    · exact C449.down
    · exact C450.down
    · exact C451.down
    · exact C452.down
    · exact C453.down
    · exact C454.down
    · exact C455.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 5 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS457 : PLift (qsR 5 3 1 31 105 = true) := ⟨by decide +kernel⟩
private def X186 : PLift (boxOK 5 3 1 = true) := ⟨box_of XB442.down (qs_cut 111 (qs_split 19 5 106 QS443.down (qs_split 29 1 105 QH456 QS457.down)) (by decide +kernel))⟩

private def XB458 : PLift (baseB 5 3 2 = true) := ⟨by decide +kernel⟩
private def QS459 : PLift (qsR 5 3 2 19 5 = true) := ⟨by decide +kernel⟩
private def C460 : PLift (caseOK 5 3 2 29 1 = true) := ⟨by decide +kernel⟩
private def C461 : PLift (caseOK 5 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def C462 : PLift (caseOK 5 3 2 29 3 = true) := ⟨by decide +kernel⟩
private def C463 : PLift (caseOK 5 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C464 : PLift (caseOK 5 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C465 : PLift (caseOK 5 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C466 : PLift (caseOK 5 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C467 : PLift (caseOK 5 3 2 29 8 = true) := ⟨by decide +kernel⟩
private def C468 : PLift (caseOK 5 3 2 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH469 : qsR 5 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 5 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C460.down
    · exact C461.down
    · exact C462.down
    · exact C463.down
    · exact C464.down
    · exact C465.down
    · exact C466.down
    · exact C467.down
    · exact C468.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 5 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS470 : PLift (qsR 5 3 2 31 52 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 5 3 2 = true) := ⟨box_of XB458.down (qs_cut 58 (qs_split 19 5 53 QS459.down (qs_split 29 1 52 QH469 QS470.down)) (by decide +kernel))⟩

private def X188 : PLift (boxOK 5 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 5 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 5 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB471 : PLift (baseB 5 4 1 = true) := ⟨by decide +kernel⟩
private def QS472 : PLift (qsR 5 4 1 19 5 = true) := ⟨by decide +kernel⟩
private def C473 : PLift (caseOK 5 4 1 29 1 = true) := ⟨by decide +kernel⟩
private def C474 : PLift (caseOK 5 4 1 29 2 = true) := ⟨by decide +kernel⟩
private def C475 : PLift (caseOK 5 4 1 29 3 = true) := ⟨by decide +kernel⟩
private def C476 : PLift (caseOK 5 4 1 29 4 = true) := ⟨by decide +kernel⟩
private def C477 : PLift (caseOK 5 4 1 29 5 = true) := ⟨by decide +kernel⟩
private def C478 : PLift (caseOK 5 4 1 29 6 = true) := ⟨by decide +kernel⟩
private def C479 : PLift (caseOK 5 4 1 29 7 = true) := ⟨by decide +kernel⟩
private def C480 : PLift (caseOK 5 4 1 29 8 = true) := ⟨by decide +kernel⟩
private def C481 : PLift (caseOK 5 4 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH482 : qsR 5 4 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 5 4 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C473.down
    · exact C474.down
    · exact C475.down
    · exact C476.down
    · exact C477.down
    · exact C478.down
    · exact C479.down
    · exact C480.down
    · exact C481.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 5 4 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS483 : PLift (qsR 5 4 1 31 59 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 5 4 1 = true) := ⟨box_of XB471.down (qs_cut 65 (qs_split 19 5 60 QS472.down (qs_split 29 1 59 QH482 QS483.down)) (by decide +kernel))⟩

private def X192 : PLift (boxOK 5 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 5 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 5 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 5 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 5 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 5 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 5 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 5 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 5 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 6 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 205 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 6 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 112 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 6 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 6 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 6 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 6 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 6 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 123 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 6 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 6 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 6 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 6 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 6 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 6 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 6 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 6 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 6 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 6 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 6 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 6 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 6 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 6 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 6 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB484 : PLift (baseB 7 1 1 = true) := ⟨by decide +kernel⟩
private def QS485 : PLift (qsR 7 1 1 19 5 = true) := ⟨by decide +kernel⟩
private def C486 : PLift (caseOK 7 1 1 29 1 = true) := ⟨by decide +kernel⟩
private def C487 : PLift (caseOK 7 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def C488 : PLift (caseOK 7 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C489 : PLift (caseOK 7 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C490 : PLift (caseOK 7 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C491 : PLift (caseOK 7 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C492 : PLift (caseOK 7 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C493 : PLift (caseOK 7 1 1 29 8 = true) := ⟨by decide +kernel⟩
private def C494 : PLift (caseOK 7 1 1 29 9 = true) := ⟨by decide +kernel⟩
private lemma QH495 : qsR 7 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 9, caseOK 7 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C486.down
    · exact C487.down
    · exact C488.down
    · exact C489.down
    · exact C490.down
    · exact C491.down
    · exact C492.down
    · exact C493.down
    · exact C494.down
  show (smallDiv 29 || (List.range' 1 9).all (fun e => caseOK 7 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS496 : PLift (qsR 7 1 1 31 130 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 7 1 1 = true) := ⟨box_of XB484.down (qs_cut 136 (qs_split 19 5 131 QS485.down (qs_split 29 1 130 QH495 QS496.down)) (by decide +kernel))⟩

private def X224 : PLift (boxOK 7 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 7 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 7 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 7 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 7 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 7 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 7 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 7 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 7 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 7 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 7 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 7 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 7 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 7 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 7 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 7 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 8 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 8 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 8 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 8 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 8 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 8 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 8 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 8 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 8 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 8 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 8 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 8 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 8 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 9 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 9 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 9 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 9 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 9 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 9 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 9 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 9 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 9 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 9 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 10 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 10 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 10 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 10 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 10 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 10 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 11 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 11 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 11 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 11 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 12 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 12 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 12 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 13 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 6194475 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8], [1, 1, 9], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 3, 1], [1, 3, 2], [1, 3, 3], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 4, 1], [1, 4, 2], [1, 4, 3], [1, 4, 4], [1, 4, 5], [1, 4, 6], [1, 4, 7], [1, 5, 1], [1, 5, 2], [1, 5, 3], [1, 5, 4], [1, 5, 5], [1, 5, 6], [1, 6, 1], [1, 6, 2], [1, 6, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 6, 4], [1, 6, 5], [1, 7, 1], [1, 7, 2], [1, 7, 3], [1, 7, 4], [1, 8, 1], [1, 8, 2], [1, 8, 3], [1, 9, 1], [1, 9, 2], [1, 10, 1], [1, 10, 2], [1, 11, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 11).flatMap (fun b2 => (List.range' 1 9).map (fun b3 => [1, b2, b3]))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 1 b2 b3 < 2 * PF 1 b2 b3) (hs : PF 1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 1 b2 b3 = true := by
  have u2 : b2 ≤ 11 := by
    by_contra hc
    have k1 : PF 1 12 1 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 12 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 9 := by
    by_contra hc
    have k1 : PF 1 1 10 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 10 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 2, 8], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 4, 6], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 5, 5], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1], [2, 7, 2]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[2, 7, 3], [2, 8, 1], [2, 8, 2], [2, 8, 3], [2, 9, 1], [2, 9, 2], [2, 10, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 6194475 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 2 11 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 11 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 9 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL2 ++ (liveL3) := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [2, b2, b3] h
  exact LC3 [2, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 1, 8], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 6, 4], [3, 7, 1], [3, 7, 2], [3, 7, 3], [3, 8, 1], [3, 8, 2], [3, 9, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 6194475 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 9 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 9 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL4 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [3, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 6, 1], [4, 6, 2], [4, 6, 3], [4, 7, 1], [4, 7, 2], [4, 8, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 6194475 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL5 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [4, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 2, 6], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 6, 1], [5, 6, 2], [5, 7, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 6194475 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL6 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [5, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 1, 6], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 5, 1], [6, 5, 2], [6, 6, 1], [6, 7, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 6194475 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 7 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 7 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL7 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [6, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 4, 1], [7, 4, 2], [7, 5, 1], [7, 5, 2], [7, 6, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 6194475 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 7 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 7 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 6 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL8 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [7, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 4, 1], [8, 4, 2], [8, 5, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 6194475 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 6 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 6 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL9 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [8, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 3, 1], [9, 3, 2], [9, 4, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 6194475 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 5 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 5 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL10 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [9, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 2, 1], [10, 2, 2], [10, 3, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 6194475 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL11 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [10, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 2, 1], [11, 3, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 6194475 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 4 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 4 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 1 3 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 3 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL12 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [11, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 2, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, fun _ h => nomatch h⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 6194475 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 3 1 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 3 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 1 3 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 3 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [12, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [12, b2, b3] ∈ liveL13 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [12, b2, b3] hlv

private def liveL14 : List (List ℕ) :=
  [[13, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X276.down, fun _ h => nomatch h⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [13, b2, b3]))

private def cover13 : PLift ((allB13).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 6194475 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 1 2 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 2 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL14 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [13, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 13 := by
    by_contra hc
    have k1 : PF 14 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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
    · exact boxv13 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 19 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 3927 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 3024 := by
    by_contra hc
    have k1 : 3025 * RQ 3025 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 3927 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 3927 * (q * RQ q) = 3927 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 3927 * (3025 * RQ 3025) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 3927 k1
    omega
  have heq : e ≤ 9 := by
    by_contra hc
    have k1 : 19 ^ 10 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 3927 * 19 ^ 10 * RQ 19 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 3927 * 19 ^ 10 * RQ 19 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 19 1503 2 := List.mem_range'.mpr ⟨(q - 19) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3 ∨ (4 * q + 178 ≤ PF b1 b2 b3 ∧ (
    (42 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 6194475 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (17, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 19 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 21 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 23 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 25 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 27 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 6194475 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 6194475 = PF b1 b2 b3 * (19 * 21 * 23 * 25 * 27) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 19 ≤ q1 ^ f1 by omega)) (show 21 ≤ q2 ^ f2 by omega)) (show 23 ≤ q3 ^ f3 by omega)) (show 25 ≤ q4 ^ f4 by omega)) (show 27 ≤ q5 ^ f5 by omega))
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
  have M1 : 3927 * 19 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 19 ≤ q1 ^ f1 by omega)
  have M2 : 3927 * 19 * 21 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 21 ≤ q2 ^ f2 by omega)
  have M3 : 3927 * 19 * 21 * 23 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 23 ≤ q3 ^ f3 by omega)
  have M4 : 3927 * 19 * 21 * 23 * 25 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 25 ≤ q4 ^ f4 by omega)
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
      (size_ok (QB := 10760) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 86098) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 5267678) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 10760) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 86098) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 5267678) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A78

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A78.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S210A78.covB, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | hx0
    · subst hx0
      exact prem0 [(3, 1), (7, b1), (11, b2), (17, b3), (19, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem1 [(3, 1), (7, b1), (11, b2), (17, b3), (23, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem2 [(3, 1), (7, b1), (11, b2), (17, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S210A78.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A78.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A78.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A78.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
