import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 25. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 31, small sums other than 2, 5, 6, 9, 26, 30 come from divisors of 3003) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A72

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

/- ### Subset sums grow along a coprime prime power (threshold 31) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t + 31 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 9, 26, 30]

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
  | 13 => [13]
  | 14 => [1, 13]
  | 15 => [1, 3, 11]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [7, 13]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 7, 13]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | 27 => [3, 11, 13]
  | 28 => [7, 21]
  | 29 => [1, 7, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 9 => 1
  | 26 => 1
  | 30 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 31 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 3003 % x = 0 ∧ x < 3003 := by decide

private lemma shift_ok : ∀ b, b < 31 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 3003 ∣ B) (hB : 3003 ≤ B) (hb : b < 31) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 3003 ≤ A) (hP0 : 3003 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 61 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 62 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 31 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 31) q
  have hml := Nat.mod_lt (t - 31) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 31 ≤ a ∧ a ≤ 3 * q + 30 ∧
      (b < 31 → bad b = false) ∧ q * b + 31 ≤ t := by
    by_cases hbad : (t - 31) / q < 31 ∧ bad ((t - 31) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 31) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 31) / q) ≤ q * ((t - 31) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 31) / q - shf ((t - 31) / q)) =
          q * ((t - 31) / q) - q * shf ((t - 31) / q) := Nat.mul_sub _ _ _
      exact ⟨31 + (t - 31) % q + q * shf ((t - 31) / q), (t - 31) / q - shf ((t - 31) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨31 + (t - 31) % q, (t - 31) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 31) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 31 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 31 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 3003 ≤ A) (hP0 : 3003 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 61 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 62 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1790/1000 -/

private lemma grow' {A q : ℕ} (hA : 3003 ≤ A) (hP0 : 3003 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q)
    (h1 : 3 * q + 61 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 62 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1790 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 25 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 3003 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1790 * A) = 1790 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1790 * (A * q ^ e) = (1790 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 3003 ≤ A) (hP0 : 3003 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q) (hs : 4 * q + 78 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 78 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 78 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 3003 ≤ A) (hP0 : 3003 ∣ A) (hP : PP A)
    (hr0 : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 33 ≤ r) (he : 0 < e)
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
  have h1 : 3 * r + 61 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 3003 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 3003 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 31 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 62) ||
    containedB [(31, S - P - 31)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1790 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1790 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (decide (3 * min cap ((2 * A - 1) / d) + 61 + A ≤ S) &&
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
      PP A ∧ 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 3003 ≤ A → 3003 ∣ A → 33 ≤ lo + 2 * k →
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
    3 * r + 61 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 3003 ≤ A) (hP0 : 3003 ∣ A) (hP : PP A)
    (hr0 : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 3003 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 3003 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 31 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 3003 ≤ A → 3003 ∣ A → 25 ≤ lo → 33 ≤ lo + 2 * k →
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
    have hAq : 3003 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 7^e * 11^e * 13^e times 5 further primes, the first at least 25. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 13 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 13 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 11 ^ b2) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 13 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 3003 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (3003 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 13 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 3003 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (3003 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 13 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 b3 q : ℕ) : Bool :=
  (decide (33 ≤ q)) ||
  ((decide (4 ≤ b3) && q == 31))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  decide (SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3) ||
  (decide (4 * q + 78 ≤ PF b1 b2 b3) && (
  (decide (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)))

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 8).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 25 1584

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 20025225 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (13, b3)] && qsOK b1 b2 b3)

private lemma qs_cut {b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 25 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 b3 * (25 + 2 * c) * RQ (25 + 2 * c)) : qsOK b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 25 + 2 * c ≤ 25 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 25 + 2 * i ≤ (25 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b2 b3 * (25 + 2 * c) * RQ (25 + 2 * c) ≤ PF b1 b2 b3 * (25 + 2 * i) ^ e * RQ (25 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 b3 * (25 + 2 * i) ^ e * RQ (25 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (13, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (hk : 4 * q + 78 ≤ PF b1 b2 b3) (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 1 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 1 1 1 25 500 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 1 1 1 1025 500 = true) := ⟨by decide +kernel⟩
private def QS4 : PLift (qsR 1 1 1 2025 500 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 1 1 1 3025 84 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 1 = true) := ⟨box_of XB1.down (qs_split 25 500 1084 QS2.down (qs_split 1025 500 584 QS3.down (qs_split 2025 500 84 QS4.down QS5.down)))⟩

private def XB6 : PLift (baseB 1 1 2 = true) := ⟨by decide +kernel⟩
private def QS7 : PLift (qsR 1 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def T8 : PLift (qloop (gBB 2) 3 99988 55 883290007958442 2108160 1132131 = true) := ⟨by decide +kernel⟩
private def S9 : PLift (segQ (gBB 2) 3 883290007958442 2108160 1132131 9 37 = true) := ⟨by decide +kernel⟩
private def S10 : PLift (segQ (gBB 2) 3 883290007958442 2108160 1132131 3 31 = true) := ⟨by decide +kernel⟩
private lemma O11 : gBB 3 31 883290007958442 2108160 1132131 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 883290007958442 2108160 1132131 3 99997 31 S10.down (qloop_seg (gBB 2) 3 883290007958442 2108160 1132131 9 99988 37 S9.down T8.down))

private def C12 : PLift (caseOK 1 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def T13 : PLift (qloop (gBB 2) 3 99988 55 1050285384017 1775070720 952122171 = true) := ⟨by decide +kernel⟩
private def S14 : PLift (segQ (gBB 2) 3 1050285384017 1775070720 952122171 4 47 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segQ (gBB 2) 3 1050285384017 1775070720 952122171 8 31 = true) := ⟨by decide +kernel⟩
private lemma O16 : gBB 3 31 1050285384017 1775070720 952122171 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1050285384017 1775070720 952122171 8 99992 31 S15.down (qloop_seg (gBB 2) 3 1050285384017 1775070720 952122171 4 99988 47 S14.down T13.down))

private def C17 : PLift (caseOK 1 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C18 : PLift (caseOK 1 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C19 : PLift (caseOK 1 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C20 : PLift (caseOK 1 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C21 : PLift (caseOK 1 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH22 : qsR 1 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O11)
    · exact C12.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O16)
    · exact C17.down
    · exact C18.down
    · exact C19.down
    · exact C20.down
    · exact C21.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS23 : PLift (qsR 1 1 2 31 71 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 1 1 2 173 500 = true) := ⟨by decide +kernel⟩
private def QS25 : PLift (qsR 1 1 2 1173 368 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 2 = true) := ⟨box_of XB6.down (qs_cut 942 (qs_split 25 2 940 QS7.down (qs_split 29 1 939 QH22 (qs_split 31 71 868 QS23.down (qs_split 173 500 368 QS24.down QS25.down)))) (by decide +kernel))⟩

private def XB26 : PLift (baseB 1 1 3 = true) := ⟨by decide +kernel⟩
private def QS27 : PLift (qsR 1 1 3 25 500 = true) := ⟨by decide +kernel⟩
private def QS28 : PLift (qsR 1 1 3 1025 59 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 1 3 = true) := ⟨box_of XB26.down (qs_cut 559 (qs_split 25 500 59 QS27.down QS28.down) (by decide +kernel))⟩

private def XB29 : PLift (baseB 1 1 4 = true) := ⟨by decide +kernel⟩
private def QS30 : PLift (qsR 1 1 4 25 2 = true) := ⟨by decide +kernel⟩
private def T31 : PLift (qloop (gBB 2) 3 99988 55 5226568094428 356440320 191330139 = true) := ⟨by decide +kernel⟩
private def S32 : PLift (segQ (gBB 2) 3 5226568094428 356440320 191330139 7 41 = true) := ⟨by decide +kernel⟩
private def S33 : PLift (segQ (gBB 2) 3 5226568094428 356440320 191330139 5 31 = true) := ⟨by decide +kernel⟩
private lemma O34 : gBB 3 31 5226568094428 356440320 191330139 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5226568094428 356440320 191330139 5 99995 31 S33.down (qloop_seg (gBB 2) 3 5226568094428 356440320 191330139 7 99988 41 S32.down T31.down))

private def C35 : PLift (caseOK 1 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def C36 : PLift (caseOK 1 1 4 29 3 = true) := ⟨by decide +kernel⟩
private def C37 : PLift (caseOK 1 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C38 : PLift (caseOK 1 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C39 : PLift (caseOK 1 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 1 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C41 : PLift (caseOK 1 1 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH42 : qsR 1 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 4 29 e = true := by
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
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS43 : PLift (qsR 1 1 4 31 326 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 1 4 = true) := ⟨box_of XB29.down (qs_cut 329 (qs_split 25 2 327 QS30.down (qs_split 29 1 326 QH42 QS43.down)) (by decide +kernel))⟩

private def X4 : PLift (boxOK 1 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 191 (by decide +kernel) (by decide +kernel))⟩
private def XB44 : PLift (baseB 1 1 6 = true) := ⟨by decide +kernel⟩
private def QS45 : PLift (qsR 1 1 6 25 99 = true) := ⟨by decide +kernel⟩
private def QS46 : PLift (qsR 1 1 6 223 10 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 1 1 6 = true) := ⟨box_of XB44.down (qs_cut 109 (qs_split 25 99 10 QS45.down QS46.down) (by decide +kernel))⟩

private def X6 : PLift (boxOK 1 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 1 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 1 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 1 1 10 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB47 : PLift (baseB 1 2 1 = true) := ⟨by decide +kernel⟩
private def QS48 : PLift (qsR 1 2 1 25 500 = true) := ⟨by decide +kernel⟩
private def QS49 : PLift (qsR 1 2 1 1025 475 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 1 2 1 = true) := ⟨box_of XB47.down (qs_cut 975 (qs_split 25 500 475 QS48.down QS49.down) (by decide +kernel))⟩

private def XB50 : PLift (baseB 1 2 2 = true) := ⟨by decide +kernel⟩
private def QS51 : PLift (qsR 1 2 2 25 500 = true) := ⟨by decide +kernel⟩
private def QS52 : PLift (qsR 1 2 2 1025 78 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 1 2 2 = true) := ⟨box_of XB50.down (qs_cut 578 (qs_split 25 500 78 QS51.down QS52.down) (by decide +kernel))⟩

private def X12 : PLift (boxOK 1 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 340 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 1 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 198 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 1 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 1 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 1 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 1 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 1 2 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB53 : PLift (baseB 1 3 1 = true) := ⟨by decide +kernel⟩
private def QS54 : PLift (qsR 1 3 1 25 500 = true) := ⟨by decide +kernel⟩
private def QS55 : PLift (qsR 1 3 1 1025 98 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 1 3 1 = true) := ⟨box_of XB53.down (qs_cut 598 (qs_split 25 500 98 QS54.down QS55.down) (by decide +kernel))⟩

private def XB56 : PLift (baseB 1 3 2 = true) := ⟨by decide +kernel⟩
private def QS57 : PLift (qsR 1 3 2 25 2 = true) := ⟨by decide +kernel⟩
private def H58 : PLift ((gtest 8230256640 4246623381 || gBB 2 33 235481207133 8230256640 4246623381) = true) := ⟨by decide +kernel⟩
private def H59 : PLift ((gtest 255395151360 131645324811 || gBB 2 33 7596167972 255395151360 131645324811) = true) := ⟨by decide +kernel⟩
private def H60 : PLift ((gtest 7917506887680 4081005069141 || gBB 2 33 245037676 7917506887680 4081005069141) = true) := ⟨by decide +kernel⟩
private def H61 : PLift ((gtest 245442970713600 126511157143371 || gBB 2 33 7904441 245442970713600 126511157143371) = true) := ⟨by decide +kernel⟩
private def H62 : PLift ((gtest 7608732349317120 3921845871444501 || gBB 2 33 254981 7608732349317120 3921845871444501) = true) := ⟨by decide +kernel⟩
private def E63 : PLift (eloop (gBB 2) 3 31 7299917421144 257195520 136987851 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T64 : PLift (qloop (gBB 2) 3 99985 61 7299917421144 257195520 136987851 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segQ (gBB 2) 3 7299917421144 257195520 136987851 7 47 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 2) 3 7299917421144 257195520 136987851 7 33 = true) := ⟨by decide +kernel⟩
private lemma O67 : gBB 3 31 7299917421144 257195520 136987851 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 7299917421144 257195520 136987851 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 7299917421144) (num := 257195520) (den := 136987851) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7299917421144) (num := 257195520) (den := 136987851) (n := 99) (pw := 31) (s := 32) H58.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7299917421144) (num := 257195520) (den := 136987851) (n := 98) (pw := 961) (s := 993) H59.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7299917421144) (num := 257195520) (den := 136987851) (n := 97) (pw := 29791) (s := 30784) H60.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7299917421144) (num := 257195520) (den := 136987851) (n := 96) (pw := 923521) (s := 954305) H61.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7299917421144) (num := 257195520) (den := 136987851) (n := 95) (pw := 28629151) (s := 29583456) H62.down E63.down)))))) (qloop_seg (gBB 2) 3 7299917421144 257195520 136987851 7 99992 33 S66.down (qloop_seg (gBB 2) 3 7299917421144 257195520 136987851 7 99985 47 S65.down T64.down)))

private def C68 : PLift (caseOK 1 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def T69 : PLift (qloop (gBB 2) 3 99984 63 8680044496 216558627840 115206782691 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 2) 3 8680044496 216558627840 115206782691 13 37 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 2) 3 8680044496 216558627840 115206782691 3 31 = true) := ⟨by decide +kernel⟩
private lemma O72 : gBB 3 31 8680044496 216558627840 115206782691 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 8680044496 216558627840 115206782691 3 99997 31 S71.down (qloop_seg (gBB 2) 3 8680044496 216558627840 115206782691 13 99984 37 S70.down T69.down))

private def C73 : PLift (caseOK 1 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C74 : PLift (caseOK 1 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C75 : PLift (caseOK 1 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C76 : PLift (caseOK 1 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C77 : PLift (caseOK 1 3 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH78 : qsR 1 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O67)
    · exact C68.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O72)
    · exact C73.down
    · exact C74.down
    · exact C75.down
    · exact C76.down
    · exact C77.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C79 : PLift (caseOK 1 3 2 31 1 = true) := ⟨by decide +kernel⟩
private def C80 : PLift (caseOK 1 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C81 : PLift (caseOK 1 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C82 : PLift (caseOK 1 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C83 : PLift (caseOK 1 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C84 : PLift (caseOK 1 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C85 : PLift (caseOK 1 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C86 : PLift (caseOK 1 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH87 : qsR 1 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C79.down
    · exact C80.down
    · exact C81.down
    · exact C82.down
    · exact C83.down
    · exact C84.down
    · exact C85.down
    · exact C86.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS88 : PLift (qsR 1 3 2 33 349 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 1 3 2 = true) := ⟨box_of XB56.down (qs_cut 353 (qs_split 25 2 351 QS57.down (qs_split 29 1 350 QH78 (qs_split 31 1 349 QH87 QS88.down))) (by decide +kernel))⟩

private def X21 : PLift (boxOK 1 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 205 (by decide +kernel) (by decide +kernel))⟩
private def XB89 : PLift (baseB 1 3 4 = true) := ⟨by decide +kernel⟩
private def QS90 : PLift (qsR 1 3 4 25 2 = true) := ⟨by decide +kernel⟩
private def T91 : PLift (qloop (gBB 2) 3 99984 63 43194777639 43485719040 23150946819 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 2) 3 43194777639 43485719040 23150946819 13 37 = true) := ⟨by decide +kernel⟩
private def S93 : PLift (segQ (gBB 2) 3 43194777639 43485719040 23150946819 3 31 = true) := ⟨by decide +kernel⟩
private lemma O94 : gBB 3 31 43194777639 43485719040 23150946819 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 43194777639 43485719040 23150946819 3 99997 31 S93.down (qloop_seg (gBB 2) 3 43194777639 43485719040 23150946819 13 99984 37 S92.down T91.down))

private def C95 : PLift (caseOK 1 3 4 29 2 = true) := ⟨by decide +kernel⟩
private def C96 : PLift (caseOK 1 3 4 29 3 = true) := ⟨by decide +kernel⟩
private def C97 : PLift (caseOK 1 3 4 29 4 = true) := ⟨by decide +kernel⟩
private def C98 : PLift (caseOK 1 3 4 29 5 = true) := ⟨by decide +kernel⟩
private def C99 : PLift (caseOK 1 3 4 29 6 = true) := ⟨by decide +kernel⟩
private def C100 : PLift (caseOK 1 3 4 29 7 = true) := ⟨by decide +kernel⟩
private def C101 : PLift (caseOK 1 3 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH102 : qsR 1 3 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O94)
    · exact C95.down
    · exact C96.down
    · exact C97.down
    · exact C98.down
    · exact C99.down
    · exact C100.down
    · exact C101.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 3 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS103 : PLift (qsR 1 3 4 31 114 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 1 3 4 = true) := ⟨box_of XB89.down (qs_cut 117 (qs_split 25 2 115 QS90.down (qs_split 29 1 114 QH102 QS103.down)) (by decide +kernel))⟩

private def X23 : PLift (boxOK 1 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 1 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 1 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 1 3 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 1 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 365 (by decide +kernel) (by decide +kernel))⟩
private def XB104 : PLift (baseB 1 4 2 = true) := ⟨by decide +kernel⟩
private def QS105 : PLift (qsR 1 4 2 25 2 = true) := ⟨by decide +kernel⟩
private def H106 : PLift ((gtest 90538444800 46712857191 || gBB 2 33 21407382466 90538444800 46712857191) = true) := ⟨by decide +kernel⟩
private def H107 : PLift ((gtest 2809521115200 1448098572921 || gBB 2 33 690560724 2809521115200 1448098572921) = true) := ⟨by decide +kernel⟩
private def H108 : PLift ((gtest 87097983897600 44891055760551 || gBB 2 33 22276152 87097983897600 44891055760551) = true) := ⟨by decide +kernel⟩
private def H109 : PLift ((gtest 2700040330152000 1391622728577081 || gBB 2 33 718585 2700040330152000 1391622728577081) = true) := ⟨by decide +kernel⟩
private def E110 : PLift (eloop (gBB 2) 3 31 663628856467 2829326400 1506866361 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T111 : PLift (qloop (gBB 2) 3 99985 61 663628856467 2829326400 1506866361 = true) := ⟨by decide +kernel⟩
private def S112 : PLift (segQ (gBB 2) 3 663628856467 2829326400 1506866361 14 33 = true) := ⟨by decide +kernel⟩
private lemma O113 : gBB 3 31 663628856467 2829326400 1506866361 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 663628856467 2829326400 1506866361 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 663628856467) (num := 2829326400) (den := 1506866361) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 663628856467) (num := 2829326400) (den := 1506866361) (n := 99) (pw := 31) (s := 32) H106.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 663628856467) (num := 2829326400) (den := 1506866361) (n := 98) (pw := 961) (s := 993) H107.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 663628856467) (num := 2829326400) (den := 1506866361) (n := 97) (pw := 29791) (s := 30784) H108.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 663628856467) (num := 2829326400) (den := 1506866361) (n := 96) (pw := 923521) (s := 954305) H109.down E110.down))))) (qloop_seg (gBB 2) 3 663628856467 2829326400 1506866361 14 99985 33 S112.down T111.down))

private def C114 : PLift (caseOK 1 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C115 : PLift (caseOK 1 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C116 : PLift (caseOK 1 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C117 : PLift (caseOK 1 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C118 : PLift (caseOK 1 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C119 : PLift (caseOK 1 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C120 : PLift (caseOK 1 4 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH121 : qsR 1 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O113)
    · exact C114.down
    · exact C115.down
    · exact C116.down
    · exact C117.down
    · exact C118.down
    · exact C119.down
    · exact C120.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS122 : PLift (qsR 1 4 2 31 23 = true) := ⟨by decide +kernel⟩
private def QS123 : PLift (qsR 1 4 2 77 187 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 1 4 2 = true) := ⟨box_of XB104.down (qs_cut 213 (qs_split 25 2 211 QS105.down (qs_split 29 1 210 QH121 (qs_split 31 23 187 QS122.down QS123.down))) (by decide +kernel))⟩

private def X29 : PLift (boxOK 1 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 122 (by decide +kernel) (by decide +kernel))⟩
private def XB124 : PLift (baseB 1 4 4 = true) := ⟨by decide +kernel⟩
private def QS125 : PLift (qsR 1 4 4 25 2 = true) := ⟨by decide +kernel⟩
private def T126 : PLift (qloop (gBB 2) 3 99984 63 3926797967 478372612800 254660415009 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 2) 3 3926797967 478372612800 254660415009 10 43 = true) := ⟨by decide +kernel⟩
private def S128 : PLift (segQ (gBB 2) 3 3926797967 478372612800 254660415009 6 31 = true) := ⟨by decide +kernel⟩
private lemma O129 : gBB 3 31 3926797967 478372612800 254660415009 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3926797967 478372612800 254660415009 6 99994 31 S128.down (qloop_seg (gBB 2) 3 3926797967 478372612800 254660415009 10 99984 43 S127.down T126.down))

private def C130 : PLift (caseOK 1 4 4 29 2 = true) := ⟨by decide +kernel⟩
private def C131 : PLift (caseOK 1 4 4 29 3 = true) := ⟨by decide +kernel⟩
private def C132 : PLift (caseOK 1 4 4 29 4 = true) := ⟨by decide +kernel⟩
private def C133 : PLift (caseOK 1 4 4 29 5 = true) := ⟨by decide +kernel⟩
private def C134 : PLift (caseOK 1 4 4 29 6 = true) := ⟨by decide +kernel⟩
private def C135 : PLift (caseOK 1 4 4 29 7 = true) := ⟨by decide +kernel⟩
private def C136 : PLift (caseOK 1 4 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH137 : qsR 1 4 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 4 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O129)
    · exact C130.down
    · exact C131.down
    · exact C132.down
    · exact C133.down
    · exact C134.down
    · exact C135.down
    · exact C136.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 4 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS138 : PLift (qsR 1 4 4 31 64 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 1 4 4 = true) := ⟨box_of XB124.down (qs_cut 67 (qs_split 25 2 65 QS125.down (qs_split 29 1 64 QH137 QS138.down)) (by decide +kernel))⟩

private def X31 : PLift (boxOK 1 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 1 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 1 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 1 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 221 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 1 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 126 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 1 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 1 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 1 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 1 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 1 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 131 (by decide +kernel) (by decide +kernel))⟩
private def XB139 : PLift (baseB 1 6 2 = true) := ⟨by decide +kernel⟩
private def QS140 : PLift (qsR 1 6 2 25 2 = true) := ⟨by decide +kernel⟩
private def QS141 : PLift (qsR 1 6 2 29 1 = true) := ⟨by decide +kernel⟩
private def QS142 : PLift (qsR 1 6 2 31 70 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 1 6 2 = true) := ⟨box_of XB139.down (qs_cut 73 (qs_split 25 2 71 QS140.down (qs_split 29 1 70 QS141.down QS142.down)) (by decide +kernel))⟩

private def X42 : PLift (boxOK 1 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 1 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 1 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 1 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 1 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 1 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 1 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 1 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 1 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 1 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 1 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 1 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 1 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB143 : PLift (baseB 2 1 1 = true) := ⟨by decide +kernel⟩
private def QS144 : PLift (qsR 2 1 1 25 500 = true) := ⟨by decide +kernel⟩
private def QS145 : PLift (qsR 2 1 1 1025 500 = true) := ⟨by decide +kernel⟩
private def QS146 : PLift (qsR 2 1 1 2025 69 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 2 1 1 = true) := ⟨box_of XB143.down (qs_cut 1069 (qs_split 25 500 569 QS144.down (qs_split 1025 500 69 QS145.down QS146.down)) (by decide +kernel))⟩

private def XB147 : PLift (baseB 2 1 2 = true) := ⟨by decide +kernel⟩
private def QS148 : PLift (qsR 2 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def H149 : PLift ((gtest 23071703040 11546604069 || gBB 1 49 86605550343 23071703040 11546604069) = true) := ⟨by decide +kernel⟩
private def H150 : PLift ((gtest 1084850703360 542690391243 || gBB 1 49 1842671283 1084850703360 542690391243) = true) := ⟨by decide +kernel⟩
private def H151 : PLift ((gtest 50988463718400 25506448388421 || gBB 1 49 39205771 50988463718400 25506448388421) = true) := ⟨by decide +kernel⟩
private def H152 : PLift ((gtest 2396458275425280 1198803074255787 || gBB 1 49 834165 2396458275425280 1198803074255787) = true) := ⟨by decide +kernel⟩
private def H153 : PLift ((gtest 112633539425648640 56343744490021989 || gBB 1 49 17748 112633539425648640 56343744490021989) = true) := ⟨by decide +kernel⟩
private def E154 : PLift (eloop (gBB 1) 2 47 4070460866167 480660480 245672427 95 10779215329 11013546097 = true) := ⟨by decide +kernel⟩
private def T155 : PLift (qloop (gBB 1) 2 99949 135 4070460866167 480660480 245672427 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 1) 2 4070460866167 480660480 245672427 32 71 = true) := ⟨by decide +kernel⟩
private def S157 : PLift (segQ (gBB 1) 2 4070460866167 480660480 245672427 11 49 = true) := ⟨by decide +kernel⟩
private def S158 : PLift (segQ (gBB 1) 2 4070460866167 480660480 245672427 7 33 = true) := ⟨by decide +kernel⟩
private lemma O159 : gBB 2 33 4070460866167 480660480 245672427 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 4070460866167 480660480 245672427 7 99993 33 S158.down (qloop_seg (gBB 1) 2 4070460866167 480660480 245672427 1 99992 47 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 4070460866167) (num := 480660480) (den := 245672427) (q := 47) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 4070460866167) (num := 480660480) (den := 245672427) (n := 99) (pw := 47) (s := 48) H149.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 4070460866167) (num := 480660480) (den := 245672427) (n := 98) (pw := 2209) (s := 2257) H150.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 4070460866167) (num := 480660480) (den := 245672427) (n := 97) (pw := 103823) (s := 106080) H151.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 4070460866167) (num := 480660480) (den := 245672427) (n := 96) (pw := 4879681) (s := 4985761) H152.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 4070460866167) (num := 480660480) (den := 245672427) (n := 95) (pw := 229345007) (s := 234330768) H153.down E154.down)))))) (qloop_seg (gBB 1) 2 4070460866167 480660480 245672427 11 99981 49 S157.down (qloop_seg (gBB 1) 2 4070460866167 480660480 245672427 32 99949 71 S156.down T155.down))))

private def T160 : PLift (qloop (gBB 1) 2 99945 143 131305189231 14915495520 7615845237 = true) := ⟨by decide +kernel⟩
private def S161 : PLift (segQ (gBB 1) 2 131305189231 14915495520 7615845237 36 71 = true) := ⟨by decide +kernel⟩
private def S162 : PLift (segQ (gBB 1) 2 131305189231 14915495520 7615845237 19 33 = true) := ⟨by decide +kernel⟩
private lemma O163 : gBB 2 33 131305189231 14915495520 7615845237 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 131305189231 14915495520 7615845237 19 99981 33 S162.down (qloop_seg (gBB 1) 2 131305189231 14915495520 7615845237 36 99945 71 S161.down T160.down))

private def H164 : PLift ((gtest 462395381760 236091202347 || gBB 2 33 4235651265 462395381760 236091202347) = true) := ⟨by decide +kernel⟩
private def H165 : PLift ((gtest 14334271855200 7318827272757 || gBB 2 33 136633911 14334271855200 7318827272757) = true) := ⟨by decide +kernel⟩
private def H166 : PLift ((gtest 444362442531840 226883645455467 || gBB 2 33 4407545 444362442531840 226883645455467) = true) := ⟨by decide +kernel⟩
private def H167 : PLift ((gtest 13775235733507680 7033393009119477 || gBB 2 33 142178 13775235733507680 7033393009119477) = true) := ⟨by decide +kernel⟩
private def E168 : PLift (eloop (gBB 2) 3 31 126184286851206 15020640 7924917 94 27512614111 28429701248 = true) := ⟨by decide +kernel⟩
private def T169 : PLift (qloop (gBB 1) 2 99964 111 3410386131113 570784320 293221929 = true) := ⟨by decide +kernel⟩
private def S170 : PLift (segQ (gBB 1) 2 3410386131113 570784320 293221929 26 59 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 1) 2 3410386131113 570784320 293221929 10 39 = true) := ⟨by decide +kernel⟩
private lemma O172 : gBB 2 39 3410386131113 570784320 293221929 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3410386131113 570784320 293221929 10 99990 39 S171.down (qloop_seg (gBB 1) 2 3410386131113 570784320 293221929 26 99964 59 S170.down T169.down))

private def H173 : PLift ((gtest 21134040480 10849211373 || gBB 2 39 92172598138 21134040480 10849211373) = true) := ⟨by decide +kernel⟩
private def H174 : PLift ((gtest 781974518400 401420820801 || gBB 2 39 2491151301 781974518400 401420820801) = true) := ⟨by decide +kernel⟩
private def H175 : PLift ((gtest 28933072201440 14852570369637 || gBB 2 39 67328413 28933072201440 14852570369637) = true) := ⟨by decide +kernel⟩
private def H176 : PLift ((gtest 1070523686473920 549545103676569 || gBB 2 39 1819686 1070523686473920 549545103676569) = true) := ⟨by decide +kernel⟩
private def E177 : PLift (eloop (gBB 2) 3 37 126184286851206 15020640 7924917 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def T178 : PLift (qloop (gBB 2) 3 99979 73 126184286851206 15020640 7924917 = true) := ⟨by decide +kernel⟩
private def S179 : PLift (segQ (gBB 2) 3 126184286851206 15020640 7924917 7 59 = true) := ⟨by decide +kernel⟩
private def S180 : PLift (segQ (gBB 2) 3 126184286851206 15020640 7924917 6 47 = true) := ⟨by decide +kernel⟩
private def S181 : PLift (segQ (gBB 2) 3 126184286851206 15020640 7924917 2 43 = true) := ⟨by decide +kernel⟩
private def S182 : PLift (segQ (gBB 2) 3 126184286851206 15020640 7924917 2 39 = true) := ⟨by decide +kernel⟩
private def S183 : PLift (segQ (gBB 2) 3 126184286851206 15020640 7924917 2 33 = true) := ⟨by decide +kernel⟩
private lemma O184 : gBB 3 31 126184286851206 15020640 7924917 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 126184286851206 15020640 7924917 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 126184286851206) (num := 15020640) (den := 7924917) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 480660480 245672427) O159) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 14915495520 7615845237) O163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 97) (pw := 29791) (s := 30784) H164.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 96) (pw := 923521) (s := 954305) H165.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 95) (pw := 28629151) (s := 29583456) H166.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 94) (pw := 887503681) (s := 917087137) H167.down E168.down))))))) (qloop_seg (gBB 2) 3 126184286851206 15020640 7924917 2 99997 33 S183.down (qloop_seg (gBB 2) 3 126184286851206 15020640 7924917 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 126184286851206) (num := 15020640) (den := 7924917) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 570784320 293221929) O172) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 98) (pw := 1369) (s := 1407) H173.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 97) (pw := 50653) (s := 52060) H174.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 96) (pw := 1874161) (s := 1926221) H175.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 126184286851206) (num := 15020640) (den := 7924917) (n := 95) (pw := 69343957) (s := 71270178) H176.down E177.down)))))) (qloop_seg (gBB 2) 3 126184286851206 15020640 7924917 2 99994 39 S182.down (qloop_seg (gBB 2) 3 126184286851206 15020640 7924917 2 99992 43 S181.down (qloop_seg (gBB 2) 3 126184286851206 15020640 7924917 6 99986 47 S180.down (qloop_seg (gBB 2) 3 126184286851206 15020640 7924917 7 99979 59 S179.down T178.down)))))))

private def C185 : PLift (caseOK 2 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def T186 : PLift (qloop (gBB 1) 2 99945 143 4840024811 404716124160 206610511107 = true) := ⟨by decide +kernel⟩
private def S187 : PLift (segQ (gBB 1) 2 4840024811 404716124160 206610511107 27 89 = true) := ⟨by decide +kernel⟩
private def S188 : PLift (segQ (gBB 1) 2 4840024811 404716124160 206610511107 28 33 = true) := ⟨by decide +kernel⟩
private lemma O189 : gBB 2 33 4840024811 404716124160 206610511107 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 4840024811 404716124160 206610511107 28 99972 33 S188.down (qloop_seg (gBB 1) 2 4840024811 404716124160 206610511107 27 99945 89 S187.down T186.down))

private def T190 : PLift (qloop (gBB 1) 2 99941 151 156129832 12558847227840 6404925844317 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 1) 2 156129832 12558847227840 6404925844317 10 131 = true) := ⟨by decide +kernel⟩
private def S192 : PLift (segQ (gBB 1) 2 156129832 12558847227840 6404925844317 49 33 = true) := ⟨by decide +kernel⟩
private lemma O193 : gBB 2 33 156129832 12558847227840 6404925844317 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 156129832 12558847227840 6404925844317 49 99951 33 S192.down (qloop_seg (gBB 1) 2 156129832 12558847227840 6404925844317 10 99941 131 S191.down T190.down))

private def H194 : PLift ((gtest 389336911441920 198552701173827 || gBB 2 33 5036446 389336911441920 198552701173827) = true) := ⟨by decide +kernel⟩
private def H195 : PLift ((gtest 12069456902078400 6155133736388637 || gBB 2 33 162466 12069456902078400 6155133736388637) = true) := ⟨by decide +kernel⟩
private def E196 : PLift (eloop (gBB 2) 3 31 150040769145 12647378880 6664855197 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T197 : PLift (qloop (gBB 1) 2 99962 115 4055155922 480600397440 246599642289 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 1) 2 4055155922 480600397440 246599642289 16 83 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 1) 2 4055155922 480600397440 246599642289 22 39 = true) := ⟨by decide +kernel⟩
private lemma O200 : gBB 2 39 4055155922 480600397440 246599642289 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 4055155922 480600397440 246599642289 22 99978 39 S199.down (qloop_seg (gBB 1) 2 4055155922 480600397440 246599642289 16 99962 83 S198.down T197.down))

private def H201 : PLift ((gtest 17794862084160 9124186764693 || gBB 2 39 109598808 17794862084160 9124186764693) = true) := ⟨by decide +kernel⟩
private def H202 : PLift ((gtest 658422544492800 337594910293641 || gBB 2 39 2962129 658422544492800 337594910293641) = true) := ⟨by decide +kernel⟩
private def H203 : PLift ((gtest 24361646793612480 12491011680864717 || gBB 2 39 80057 24361646793612480 12491011680864717) = true) := ⟨by decide +kernel⟩
private def E204 : PLift (eloop (gBB 2) 3 37 150040769145 12647378880 6664855197 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T205 : PLift (qloop (gBB 2) 3 99978 75 150040769145 12647378880 6664855197 = true) := ⟨by decide +kernel⟩
private def S206 : PLift (segQ (gBB 2) 3 150040769145 12647378880 6664855197 14 47 = true) := ⟨by decide +kernel⟩
private def S207 : PLift (segQ (gBB 2) 3 150040769145 12647378880 6664855197 4 39 = true) := ⟨by decide +kernel⟩
private def S208 : PLift (segQ (gBB 2) 3 150040769145 12647378880 6664855197 2 33 = true) := ⟨by decide +kernel⟩
private lemma O209 : gBB 3 31 150040769145 12647378880 6664855197 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 150040769145 12647378880 6664855197 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 404716124160 206610511107) O189) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 12558847227840 6404925844317) O193) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 97) (pw := 29791) (s := 30784) H194.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 96) (pw := 923521) (s := 954305) H195.down E196.down))))) (qloop_seg (gBB 2) 3 150040769145 12647378880 6664855197 2 99997 33 S208.down (qloop_seg (gBB 2) 3 150040769145 12647378880 6664855197 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 480600397440 246599642289) O200) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 98) (pw := 1369) (s := 1407) H201.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 97) (pw := 50653) (s := 52060) H202.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 150040769145) (num := 12647378880) (den := 6664855197) (n := 96) (pw := 1874161) (s := 1926221) H203.down E204.down))))) (qloop_seg (gBB 2) 3 150040769145 12647378880 6664855197 4 99992 39 S207.down (qloop_seg (gBB 2) 3 150040769145 12647378880 6664855197 14 99978 47 S206.down T205.down)))))

private def H210 : PLift ((gtest 11736783622656 5991704822103 || gBB 2 33 166897407 11736783622656 5991704822103) = true) := ⟨by decide +kernel⟩
private def H211 : PLift ((gtest 364207066790544 185742849485193 || gBB 2 33 5383787 364207066790544 185742849485193) = true) := ⟨by decide +kernel⟩
private def H212 : PLift ((gtest 11290785844995072 5758028334040983 || gBB 2 33 173670 11290785844995072 5758028334040983) = true) := ⟨by decide +kernel⟩
private def E213 : PLift (eloop (gBB 2) 3 31 5173819625 366774488208 193280800713 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T214 : PLift (qloop (gBB 2) 3 99978 75 5173819625 366774488208 193280800713 = true) := ⟨by decide +kernel⟩
private def S215 : PLift (segQ (gBB 2) 3 5173819625 366774488208 193280800713 14 47 = true) := ⟨by decide +kernel⟩
private def S216 : PLift (segQ (gBB 2) 3 5173819625 366774488208 193280800713 7 33 = true) := ⟨by decide +kernel⟩
private lemma O217 : gBB 3 31 5173819625 366774488208 193280800713 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5173819625 366774488208 193280800713 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5173819625) (num := 366774488208) (den := 193280800713) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5173819625) (num := 366774488208) (den := 193280800713) (n := 99) (pw := 31) (s := 32) H210.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5173819625) (num := 366774488208) (den := 193280800713) (n := 98) (pw := 961) (s := 993) H211.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5173819625) (num := 366774488208) (den := 193280800713) (n := 97) (pw := 29791) (s := 30784) H212.down E213.down)))) (qloop_seg (gBB 2) 3 5173819625 366774488208 193280800713 7 99992 33 S216.down (qloop_seg (gBB 2) 3 5173819625 366774488208 193280800713 14 99978 47 S215.down T214.down)))

private def C218 : PLift (caseOK 2 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C219 : PLift (caseOK 2 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C220 : PLift (caseOK 2 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C221 : PLift (caseOK 2 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH222 : qsR 2 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O184)
    · exact C185.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O209)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O217)
    · exact C218.down
    · exact C219.down
    · exact C220.down
    · exact C221.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T223 : PLift (qloop (gBB 1) 2 99968 103 3190361219428 608836608 313444131 = true) := ⟨by decide +kernel⟩
private def S224 : PLift (segQ (gBB 1) 2 3190361219428 608836608 313444131 1 101 = true) := ⟨by decide +kernel⟩
private def S225 : PLift (segQ (gBB 1) 2 3190361219428 608836608 313444131 31 39 = true) := ⟨by decide +kernel⟩
private lemma O226 : gBB 2 39 3190361219428 608836608 313444131 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3190361219428 608836608 313444131 31 99969 39 S225.down (qloop_seg (gBB 1) 2 3190361219428 608836608 313444131 1 99968 101 S224.down T223.down))

private def H227 : PLift ((gtest 22542976512 11597432847 || gBB 2 39 86225978903 22542976512 11597432847) = true) := ⟨by decide +kernel⟩
private def H228 : PLift ((gtest 834106152960 429105015339 || gBB 2 39 2330431862 834106152960 429105015339) = true) := ⟨by decide +kernel⟩
private def H229 : PLift ((gtest 30861943681536 15876885567543 || gBB 2 39 62984644 30861943681536 15876885567543) = true) := ⟨by decide +kernel⟩
private def H230 : PLift ((gtest 1141891932238848 587444765999091 || gBB 2 39 1702287 1141891932238848 587444765999091) = true) := ⟨by decide +kernel⟩
private def E231 : PLift (eloop (gBB 2) 3 37 118043365118870 16022016 8471463 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def T232 : PLift (qloop (gBB 2) 3 99981 71 118043365118870 16022016 8471463 = true) := ⟨by decide +kernel⟩
private def S233 : PLift (segQ (gBB 2) 3 118043365118870 16022016 8471463 9 53 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 2) 3 118043365118870 16022016 8471463 5 43 = true) := ⟨by decide +kernel⟩
private def S235 : PLift (segQ (gBB 2) 3 118043365118870 16022016 8471463 2 39 = true) := ⟨by decide +kernel⟩
private def S236 : PLift (segQ (gBB 2) 3 118043365118870 16022016 8471463 2 33 = true) := ⟨by decide +kernel⟩
private lemma O237 : gBB 3 33 118043365118870 16022016 8471463 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 118043365118870 16022016 8471463 2 99998 33 S236.down (qloop_seg (gBB 2) 3 118043365118870 16022016 8471463 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 118043365118870) (num := 16022016) (den := 8471463) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 118043365118870) (num := 16022016) (den := 8471463) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 608836608 313444131) O226) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 118043365118870) (num := 16022016) (den := 8471463) (n := 98) (pw := 1369) (s := 1407) H227.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 118043365118870) (num := 16022016) (den := 8471463) (n := 97) (pw := 50653) (s := 52060) H228.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 118043365118870) (num := 16022016) (den := 8471463) (n := 96) (pw := 1874161) (s := 1926221) H229.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 118043365118870) (num := 16022016) (den := 8471463) (n := 95) (pw := 69343957) (s := 71270178) H230.down E231.down)))))) (qloop_seg (gBB 2) 3 118043365118870 16022016 8471463 2 99995 39 S235.down (qloop_seg (gBB 2) 3 118043365118870 16022016 8471463 5 99990 43 S234.down (qloop_seg (gBB 2) 3 118043365118870 16022016 8471463 9 99981 53 S233.down T232.down)))))

private def H238 : PLift ((gtest 18892960992 9716768061 || gBB 2 39 102914878046 18892960992 9716768061) = true) := ⟨by decide +kernel⟩
private def H239 : PLift ((gtest 699536739888 359520418257 || gBB 2 39 2781483190 699536739888 359520418257) = true) := ⟨by decide +kernel⟩
private def H240 : PLift ((gtest 25883356559040 13302255475509 || gBB 2 39 75175221 25883356559040 13302255475509) = true) := ⟨by decide +kernel⟩
private def H241 : PLift ((gtest 957684689867664 492183452593833 || gBB 2 39 2031762 957684689867664 492183452593833) = true) := ⟨by decide +kernel⟩
private def H242 : PLift ((gtest 35434334022286752 18210787745971821 || gBB 2 39 54912 35434334022286752 18210787745971821) = true) := ⟨by decide +kernel⟩
private def E243 : PLift (eloop (gBB 2) 3 37 3807850487705 497183184 262615353 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def T244 : PLift (qloop (gBB 2) 3 99981 71 3807850487705 497183184 262615353 = true) := ⟨by decide +kernel⟩
private def S245 : PLift (segQ (gBB 2) 3 3807850487705 497183184 262615353 6 59 = true) := ⟨by decide +kernel⟩
private def S246 : PLift (segQ (gBB 2) 3 3807850487705 497183184 262615353 8 43 = true) := ⟨by decide +kernel⟩
private def S247 : PLift (segQ (gBB 2) 3 3807850487705 497183184 262615353 2 39 = true) := ⟨by decide +kernel⟩
private def S248 : PLift (segQ (gBB 2) 3 3807850487705 497183184 262615353 2 33 = true) := ⟨by decide +kernel⟩
private lemma O249 : gBB 3 33 3807850487705 497183184 262615353 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3807850487705 497183184 262615353 2 99998 33 S248.down (qloop_seg (gBB 2) 3 3807850487705 497183184 262615353 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3807850487705) (num := 497183184) (den := 262615353) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3807850487705) (num := 497183184) (den := 262615353) (n := 99) (pw := 37) (s := 38) H238.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3807850487705) (num := 497183184) (den := 262615353) (n := 98) (pw := 1369) (s := 1407) H239.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3807850487705) (num := 497183184) (den := 262615353) (n := 97) (pw := 50653) (s := 52060) H240.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3807850487705) (num := 497183184) (den := 262615353) (n := 96) (pw := 1874161) (s := 1926221) H241.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3807850487705) (num := 497183184) (den := 262615353) (n := 95) (pw := 69343957) (s := 71270178) H242.down E243.down)))))) (qloop_seg (gBB 2) 3 3807850487705 497183184 262615353 2 99995 39 S247.down (qloop_seg (gBB 2) 3 3807850487705 497183184 262615353 8 99987 43 S246.down (qloop_seg (gBB 2) 3 3807850487705 497183184 262615353 6 99981 59 S245.down T244.down)))))

private def C250 : PLift (caseOK 2 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C251 : PLift (caseOK 2 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C252 : PLift (caseOK 2 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C253 : PLift (caseOK 2 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C254 : PLift (caseOK 2 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C255 : PLift (caseOK 2 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH256 : qsR 2 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O237)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O249)
    · exact C250.down
    · exact C251.down
    · exact C252.down
    · exact C253.down
    · exact C254.down
    · exact C255.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 2 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS257 : PLift (qsR 2 1 2 33 500 = true) := ⟨by decide +kernel⟩
private def QS258 : PLift (qsR 2 1 2 1033 130 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB147.down (qs_cut 634 (qs_split 25 2 632 QS148.down (qs_split 29 1 631 QH222 (qs_split 31 1 630 QH256 (qs_split 33 500 130 QS257.down QS258.down)))) (by decide +kernel))⟩

private def X57 : PLift (boxOK 2 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 374 (by decide +kernel) (by decide +kernel))⟩
private def XB259 : PLift (baseB 2 1 4 = true) := ⟨by decide +kernel⟩
private def QS260 : PLift (qsR 2 1 4 25 2 = true) := ⟨by decide +kernel⟩
private def H261 : PLift ((gtest 3900882862080 1951376087661 || gBB 1 49 512458877 3900882862080 1951376087661) = true) := ⟨by decide +kernel⟩
private def H262 : PLift ((gtest 183422762910720 91714676120067 || gBB 1 49 10903380 183422762910720 91714676120067) = true) := ⟨by decide +kernel⟩
private def H263 : PLift ((gtest 8620951125196800 4310589777643149 || gBB 1 49 231986 8620951125196800 4310589777643149) = true) := ⟨by decide +kernel⟩
private def H264 : PLift ((gtest 405184784152642560 202597719549228003 || gBB 1 49 4935 405184784152642560 202597719549228003) = true) := ⟨by decide +kernel⟩
private def E265 : PLift (eloop (gBB 1) 2 47 24085567255 81268392960 41518640163 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T266 : PLift (qloop (gBB 1) 2 99947 139 24085567255 81268392960 41518640163 = true) := ⟨by decide +kernel⟩
private def S267 : PLift (segQ (gBB 1) 2 24085567255 81268392960 41518640163 30 79 = true) := ⟨by decide +kernel⟩
private def S268 : PLift (segQ (gBB 1) 2 24085567255 81268392960 41518640163 15 49 = true) := ⟨by decide +kernel⟩
private def S269 : PLift (segQ (gBB 1) 2 24085567255 81268392960 41518640163 7 33 = true) := ⟨by decide +kernel⟩
private lemma O270 : gBB 2 33 24085567255 81268392960 41518640163 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 24085567255 81268392960 41518640163 7 99993 33 S269.down (qloop_seg (gBB 1) 2 24085567255 81268392960 41518640163 1 99992 47 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24085567255) (num := 81268392960) (den := 41518640163) (q := 47) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 24085567255) (num := 81268392960) (den := 41518640163) (n := 99) (pw := 47) (s := 48) H261.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 24085567255) (num := 81268392960) (den := 41518640163) (n := 98) (pw := 2209) (s := 2257) H262.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 24085567255) (num := 81268392960) (den := 41518640163) (n := 97) (pw := 103823) (s := 106080) H263.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 24085567255) (num := 81268392960) (den := 41518640163) (n := 96) (pw := 4879681) (s := 4985761) H264.down E265.down))))) (qloop_seg (gBB 1) 2 24085567255 81268392960 41518640163 15 99977 49 S268.down (qloop_seg (gBB 1) 2 24085567255 81268392960 41518640163 30 99947 79 S267.down T266.down))))

private def T271 : PLift (qloop (gBB 1) 2 99944 145 776953782 2521859819040 1287077845053 = true) := ⟨by decide +kernel⟩
private def S272 : PLift (segQ (gBB 1) 2 776953782 2521859819040 1287077845053 21 103 = true) := ⟨by decide +kernel⟩
private def S273 : PLift (segQ (gBB 1) 2 776953782 2521859819040 1287077845053 35 33 = true) := ⟨by decide +kernel⟩
private lemma O274 : gBB 2 33 776953782 2521859819040 1287077845053 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 776953782 2521859819040 1287077845053 35 99965 33 S273.down (qloop_seg (gBB 1) 2 776953782 2521859819040 1287077845053 21 99944 103 S272.down T271.down))

private def H275 : PLift ((gtest 78180194027520 39899413196643 || gBB 2 33 25063025 78180194027520 39899413196643) = true) := ⟨by decide +kernel⟩
private def H276 : PLift ((gtest 2423588554490400 1236881809095933 || gBB 2 33 808484 2423588554490400 1236881809095933) = true) := ⟨by decide +kernel⟩
private def E277 : PLift (eloop (gBB 2) 3 31 746652584918 2539637280 1339310973 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T278 : PLift (qloop (gBB 1) 2 99963 113 20179799592 96506216640 49554506001 = true) := ⟨by decide +kernel⟩
private def S279 : PLift (segQ (gBB 1) 2 20179799592 96506216640 49554506001 17 79 = true) := ⟨by decide +kernel⟩
private def S280 : PLift (segQ (gBB 1) 2 20179799592 96506216640 49554506001 20 39 = true) := ⟨by decide +kernel⟩
private lemma O281 : gBB 2 39 20179799592 96506216640 49554506001 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 20179799592 96506216640 49554506001 20 99980 39 S280.down (qloop_seg (gBB 1) 2 20179799592 96506216640 49554506001 17 99963 79 S279.down T278.down))

private def H282 : PLift ((gtest 3573269652960 1833516722037 || gBB 2 39 545399988 3573269652960 1833516722037) = true) := ⟨by decide +kernel⟩
private def H283 : PLift ((gtest 132213516796800 67840118715369 || gBB 2 39 14740540 132213516796800 67840118715369) = true) := ⟨by decide +kernel⟩
private def H284 : PLift ((gtest 4891902661118880 2510084392468653 || gBB 2 39 398392 4891902661118880 2510084392468653) = true) := ⟨by decide +kernel⟩
private def E285 : PLift (eloop (gBB 2) 3 37 746652584918 2539637280 1339310973 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T286 : PLift (qloop (gBB 2) 3 99979 73 746652584918 2539637280 1339310973 = true) := ⟨by decide +kernel⟩
private def S287 : PLift (segQ (gBB 2) 3 746652584918 2539637280 1339310973 13 47 = true) := ⟨by decide +kernel⟩
private def S288 : PLift (segQ (gBB 2) 3 746652584918 2539637280 1339310973 4 39 = true) := ⟨by decide +kernel⟩
private def S289 : PLift (segQ (gBB 2) 3 746652584918 2539637280 1339310973 2 33 = true) := ⟨by decide +kernel⟩
private lemma O290 : gBB 3 31 746652584918 2539637280 1339310973 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 746652584918 2539637280 1339310973 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 81268392960 41518640163) O270) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 2521859819040 1287077845053) O274) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 97) (pw := 29791) (s := 30784) H275.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 96) (pw := 923521) (s := 954305) H276.down E277.down))))) (qloop_seg (gBB 2) 3 746652584918 2539637280 1339310973 2 99997 33 S289.down (qloop_seg (gBB 2) 3 746652584918 2539637280 1339310973 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 96506216640 49554506001) O281) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 98) (pw := 1369) (s := 1407) H282.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 97) (pw := 50653) (s := 52060) H283.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 746652584918) (num := 2539637280) (den := 1339310973) (n := 96) (pw := 1874161) (s := 1926221) H284.down E285.down))))) (qloop_seg (gBB 2) 3 746652584918 2539637280 1339310973 4 99992 39 S288.down (qloop_seg (gBB 2) 3 746652584918 2539637280 1339310973 13 99979 47 S287.down T286.down)))))

private def C291 : PLift (caseOK 2 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def T292 : PLift (qloop (gBB 2) 3 99978 75 887815202 2138374589760 1126360528293 = true) := ⟨by decide +kernel⟩
private def S293 : PLift (segQ (gBB 2) 3 887815202 2138374589760 1126360528293 19 37 = true) := ⟨by decide +kernel⟩
private def S294 : PLift (segQ (gBB 2) 3 887815202 2138374589760 1126360528293 3 31 = true) := ⟨by decide +kernel⟩
private lemma O295 : gBB 3 31 887815202 2138374589760 1126360528293 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 887815202 2138374589760 1126360528293 3 99997 31 S294.down (qloop_seg (gBB 2) 3 887815202 2138374589760 1126360528293 19 99978 37 S293.down T292.down))

private def C296 : PLift (caseOK 2 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C297 : PLift (caseOK 2 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C298 : PLift (caseOK 2 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C299 : PLift (caseOK 2 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C300 : PLift (caseOK 2 1 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH301 : qsR 2 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O290)
    · exact C291.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O295)
    · exact C296.down
    · exact C297.down
    · exact C298.down
    · exact C299.down
    · exact C300.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS302 : PLift (qsR 2 1 4 31 215 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 2 1 4 = true) := ⟨box_of XB259.down (qs_cut 218 (qs_split 25 2 216 QS260.down (qs_split 29 1 215 QH301 QS302.down)) (by decide +kernel))⟩

private def X59 : PLift (boxOK 2 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 125 (by decide +kernel) (by decide +kernel))⟩
private def XB303 : PLift (baseB 2 1 6 = true) := ⟨by decide +kernel⟩
private def QS304 : PLift (qsR 2 1 6 25 2 = true) := ⟨by decide +kernel⟩
private def T305 : PLift (qloop (gBB 1) 2 99947 139 142518149 13734395182080 7016650187547 = true) := ⟨by decide +kernel⟩
private def S306 : PLift (segQ (gBB 1) 2 142518149 13734395182080 7016650187547 16 107 = true) := ⟨by decide +kernel⟩
private def S307 : PLift (segQ (gBB 1) 2 142518149 13734395182080 7016650187547 37 33 = true) := ⟨by decide +kernel⟩
private lemma O308 : gBB 2 33 142518149 13734395182080 7016650187547 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 142518149 13734395182080 7016650187547 37 99963 33 S307.down (qloop_seg (gBB 1) 2 142518149 13734395182080 7016650187547 16 99947 107 S306.down T305.down))

private def H309 : PLift ((gtest 426195450493920 217516155813957 || gBB 2 33 4597359 426195450493920 217516155813957) = true) := ⟨by decide +kernel⟩
private def H310 : PLift ((gtest 13212488165160960 6743000830232667 || gBB 2 33 148301 13212488165160960 6743000830232667) = true) := ⟨by decide +kernel⟩
private def E311 : PLift (eloop (gBB 2) 3 31 4418062632 429199849440 226343554437 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T312 : PLift (qloop (gBB 2) 3 99979 73 4418062632 429199849440 226343554437 = true) := ⟨by decide +kernel⟩
private def S313 : PLift (segQ (gBB 2) 3 4418062632 429199849440 226343554437 13 47 = true) := ⟨by decide +kernel⟩
private def S314 : PLift (segQ (gBB 2) 3 4418062632 429199849440 226343554437 7 33 = true) := ⟨by decide +kernel⟩
private lemma O315 : gBB 3 31 4418062632 429199849440 226343554437 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 4418062632 429199849440 226343554437 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 4418062632) (num := 429199849440) (den := 226343554437) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4418062632) (num := 429199849440) (den := 226343554437) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 13734395182080 7016650187547) O308) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4418062632) (num := 429199849440) (den := 226343554437) (n := 98) (pw := 961) (s := 993) H309.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4418062632) (num := 429199849440) (den := 226343554437) (n := 97) (pw := 29791) (s := 30784) H310.down E311.down)))) (qloop_seg (gBB 2) 3 4418062632 429199849440 226343554437 7 99992 33 S314.down (qloop_seg (gBB 2) 3 4418062632 429199849440 226343554437 13 99979 47 S313.down T312.down)))

private def C316 : PLift (caseOK 2 1 6 29 2 = true) := ⟨by decide +kernel⟩
private def C317 : PLift (caseOK 2 1 6 29 3 = true) := ⟨by decide +kernel⟩
private def C318 : PLift (caseOK 2 1 6 29 4 = true) := ⟨by decide +kernel⟩
private def C319 : PLift (caseOK 2 1 6 29 5 = true) := ⟨by decide +kernel⟩
private def C320 : PLift (caseOK 2 1 6 29 6 = true) := ⟨by decide +kernel⟩
private def C321 : PLift (caseOK 2 1 6 29 7 = true) := ⟨by decide +kernel⟩
private def C322 : PLift (caseOK 2 1 6 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH323 : qsR 2 1 6 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 1 6 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O315)
    · exact C316.down
    · exact C317.down
    · exact C318.down
    · exact C319.down
    · exact C320.down
    · exact C321.down
    · exact C322.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 1 6 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS324 : PLift (qsR 2 1 6 31 66 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 2 1 6 = true) := ⟨box_of XB303.down (qs_cut 69 (qs_split 25 2 67 QS304.down (qs_split 29 1 66 QH323 QS324.down)) (by decide +kernel))⟩

private def X61 : PLift (boxOK 2 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 2 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 2 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB325 : PLift (baseB 2 2 1 = true) := ⟨by decide +kernel⟩
private def QS326 : PLift (qsR 2 2 1 25 500 = true) := ⟨by decide +kernel⟩
private def QS327 : PLift (qsR 2 2 1 1025 156 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 2 2 1 = true) := ⟨box_of XB325.down (qs_cut 656 (qs_split 25 500 156 QS326.down QS327.down) (by decide +kernel))⟩

private def X65 : PLift (boxOK 2 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 387 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 2 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 226 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 2 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 130 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 2 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 2 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 2 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 2 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 2 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 401 (by decide +kernel) (by decide +kernel))⟩
private def XB328 : PLift (baseB 2 3 2 = true) := ⟨by decide +kernel⟩
private def QS329 : PLift (qsR 2 3 2 25 2 = true) := ⟨by decide +kernel⟩
private def T330 : PLift (qloop (gBB 0) 1 93322 13431 460824280 4339402813440 2170024547691 = true) := ⟨by decide +kernel⟩
private def S331 : PLift (segQ (gBB 0) 1 460824280 4339402813440 2170024547691 491 12449 = true) := ⟨by decide +kernel⟩
private def S332 : PLift (segQ (gBB 0) 1 460824280 4339402813440 2170024547691 3144 6161 = true) := ⟨by decide +kernel⟩
private def S333 : PLift (segQ (gBB 0) 1 460824280 4339402813440 2170024547691 3043 75 = true) := ⟨by decide +kernel⟩
private lemma O334 : gBB 1 75 460824280 4339402813440 2170024547691 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 460824280 4339402813440 2170024547691 3043 96957 75 S333.down (qloop_seg (gBB 0) 1 460824280 4339402813440 2170024547691 3144 93813 6161 S332.down (qloop_seg (gBB 0) 1 460824280 4339402813440 2170024547691 491 93322 12449 S331.down T330.down)))

private def H335 : PLift ((gtest 316835045959680 158411791981443 || gBB 1 75 6312661 316835045959680 158411791981443) = true) := ⟨by decide +kernel⟩
private def H336 : PLift ((gtest 23129016995635200 11564060814645339 || gBB 1 75 86474 23129016995635200 11564060814645339) = true) := ⟨by decide +kernel⟩
private def E337 : PLift (eloop (gBB 1) 2 73 33640172447 58640578560 29726363667 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T338 : PLift (qloop (gBB 1) 2 99908 217 33640172447 58640578560 29726363667 = true) := ⟨by decide +kernel⟩
private def S339 : PLift (segQ (gBB 1) 2 33640172447 58640578560 29726363667 52 113 = true) := ⟨by decide +kernel⟩
private def S340 : PLift (segQ (gBB 1) 2 33640172447 58640578560 29726363667 12 89 = true) := ⟨by decide +kernel⟩
private def S341 : PLift (segQ (gBB 1) 2 33640172447 58640578560 29726363667 7 75 = true) := ⟨by decide +kernel⟩
private def S342 : PLift (segQ (gBB 1) 2 33640172447 58640578560 29726363667 20 33 = true) := ⟨by decide +kernel⟩
private lemma O343 : gBB 2 33 33640172447 58640578560 29726363667 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 33640172447 58640578560 29726363667 20 99980 33 S342.down (qloop_seg (gBB 1) 2 33640172447 58640578560 29726363667 1 99979 73 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 33640172447) (num := 58640578560) (den := 29726363667) (q := 73) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 33640172447) (num := 58640578560) (den := 29726363667) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 4339402813440 2170024547691) O334) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 33640172447) (num := 58640578560) (den := 29726363667) (n := 98) (pw := 5329) (s := 5403) H335.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 33640172447) (num := 58640578560) (den := 29726363667) (n := 97) (pw := 389017) (s := 394420) H336.down E337.down)))) (qloop_seg (gBB 1) 2 33640172447 58640578560 29726363667 7 99972 75 S341.down (qloop_seg (gBB 1) 2 33640172447 58640578560 29726363667 12 99960 89 S340.down (qloop_seg (gBB 1) 2 33640172447 58640578560 29726363667 52 99908 113 S339.down T338.down)))))

private def T344 : PLift (qloop (gBB 1) 2 99899 235 1085166853 1819690453440 921517273677 = true) := ⟨by decide +kernel⟩
private def S345 : PLift (segQ (gBB 1) 2 1085166853 1819690453440 921517273677 43 149 = true) := ⟨by decide +kernel⟩
private def S346 : PLift (segQ (gBB 1) 2 1085166853 1819690453440 921517273677 30 89 = true) := ⟨by decide +kernel⟩
private def S347 : PLift (segQ (gBB 1) 2 1085166853 1819690453440 921517273677 28 33 = true) := ⟨by decide +kernel⟩
private lemma O348 : gBB 2 33 1085166853 1819690453440 921517273677 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1085166853 1819690453440 921517273677 28 99972 33 S347.down (qloop_seg (gBB 1) 2 1085166853 1819690453440 921517273677 30 99942 89 S346.down (qloop_seg (gBB 1) 2 1085166853 1819690453440 921517273677 43 99899 149 S345.down T344.down)))

private def H349 : PLift ((gtest 56412236574720 28567035483987 || gBB 2 33 35005382 56412236574720 28567035483987) = true) := ⟨by decide +kernel⟩
private def H350 : PLift ((gtest 1748781166334400 885578100003597 || gBB 2 33 1129205 1748781166334400 885578100003597) = true) := ⟨by decide +kernel⟩
private def H351 : PLift ((gtest 54212217988884480 27452921100111507 || gBB 2 33 36425 54212217988884480 27452921100111507) = true) := ⟨by decide +kernel⟩
private def E352 : PLift (eloop (gBB 2) 3 31 1042845345877 1832518080 958914957 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T353 : PLift (qloop (gBB 0) 1 93029 13997 531792629 3760327100160 1880432230677 = true) := ⟨by decide +kernel⟩
private def S354 : PLift (segQ (gBB 0) 1 531792629 3760327100160 1880432230677 798 12401 = true) := ⟨by decide +kernel⟩
private def S355 : PLift (segQ (gBB 0) 1 531792629 3760327100160 1880432230677 3144 6113 = true) := ⟨by decide +kernel⟩
private def S356 : PLift (segQ (gBB 0) 1 531792629 3760327100160 1880432230677 3029 55 = true) := ⟨by decide +kernel⟩
private lemma O357 : gBB 1 55 531792629 3760327100160 1880432230677 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 531792629 3760327100160 1880432230677 3029 96971 55 S356.down (qloop_seg (gBB 0) 1 531792629 3760327100160 1880432230677 3144 93827 6113 S355.down (qloop_seg (gBB 0) 1 531792629 3760327100160 1880432230677 798 93029 12401 S354.down T353.down)))

private def H358 : PLift ((gtest 199366971995520 99662908225881 || gBB 1 55 10033823 199366971995520 99662908225881) = true) := ⟨by decide +kernel⟩
private def H359 : PLift ((gtest 10566519151449600 5282134135971693 || gBB 1 55 189317 10566519151449600 5282134135971693) = true) := ⟨by decide +kernel⟩
private def H360 : PLift ((gtest 560025584662515840 279953109206499729 || gBB 1 55 3572 560025584662515840 279953109206499729) = true) := ⟨by decide +kernel⟩
private def E361 : PLift (eloop (gBB 1) 2 53 28185009348 69635687040 35479853409 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T362 : PLift (qloop (gBB 1) 2 99940 159 28185009348 69635687040 35479853409 = true) := ⟨by decide +kernel⟩
private def S363 : PLift (segQ (gBB 1) 2 28185009348 69635687040 35479853409 43 73 = true) := ⟨by decide +kernel⟩
private def S364 : PLift (segQ (gBB 1) 2 28185009348 69635687040 35479853409 9 55 = true) := ⟨by decide +kernel⟩
private def S365 : PLift (segQ (gBB 1) 2 28185009348 69635687040 35479853409 7 39 = true) := ⟨by decide +kernel⟩
private lemma O366 : gBB 2 39 28185009348 69635687040 35479853409 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 28185009348 69635687040 35479853409 7 99993 39 S365.down (qloop_seg (gBB 1) 2 28185009348 69635687040 35479853409 1 99992 53 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 28185009348) (num := 69635687040) (den := 35479853409) (q := 53) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 28185009348) (num := 69635687040) (den := 35479853409) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 3760327100160 1880432230677) O357) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 28185009348) (num := 69635687040) (den := 35479853409) (n := 98) (pw := 2809) (s := 2863) H358.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 28185009348) (num := 69635687040) (den := 35479853409) (n := 97) (pw := 148877) (s := 151740) H359.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 28185009348) (num := 69635687040) (den := 35479853409) (n := 96) (pw := 7890481) (s := 8042221) H360.down E361.down))))) (qloop_seg (gBB 1) 2 28185009348 69635687040 35479853409 9 99983 55 S364.down (qloop_seg (gBB 1) 2 28185009348 69635687040 35479853409 43 99940 73 S363.down T362.down))))

private def H367 : PLift ((gtest 2578352938560 1312754576133 || gBB 2 39 761757009 2578352938560 1312754576133) = true) := ⟨by decide +kernel⟩
private def H368 : PLift ((gtest 95400891244800 48571919316921 || gBB 2 39 20588027 95400891244800 48571919316921) = true) := ⟨by decide +kernel⟩
private def H369 : PLift ((gtest 3529834808575680 1797161014726077 || gBB 2 39 556433 3529834808575680 1797161014726077) = true) := ⟨by decide +kernel⟩
private def E370 : PLift (eloop (gBB 2) 3 37 1042845345877 1832518080 958914957 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def H371 : PLift ((gtest 76965759360 39315513237 || gBB 2 43 25435252338 76965759360 39315513237) = true) := ⟨by decide +kernel⟩
private def T372 : PLift (qloop (gBB 1) 2 99950 143 620372008 3157428651840 1611936042717 = true) := ⟨by decide +kernel⟩
private def S373 : PLift (segQ (gBB 1) 2 620372008 3157428651840 1611936042717 50 43 = true) := ⟨by decide +kernel⟩
private lemma O374 : gBB 2 43 620372008 3157428651840 1611936042717 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 620372008 3157428651840 1611936042717 50 99950 43 S373.down T372.down)

private def H375 : PLift ((gtest 129456407243520 66089377751397 || gBB 2 43 15131024 129456407243520 66089377751397) = true) := ⟨by decide +kernel⟩
private def H376 : PLift ((gtest 5307714529502400 2709664487807277 || gBB 2 43 369049 5307714529502400 2709664487807277) = true) := ⟨by decide +kernel⟩
private def E377 : PLift (eloop (gBB 2) 3 41 1042845345877 1832518080 958914957 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def H378 : PLift ((gtest 80630795520 41233343151 || gBB 2 45 24252217345 80630795520 41233343151) = true) := ⟨by decide +kernel⟩
private def T379 : PLift (qloop (gBB 1) 2 99955 135 564005054 3468956725440 1773033755493 = true) := ⟨by decide +kernel⟩
private def S380 : PLift (segQ (gBB 1) 2 564005054 3468956725440 1773033755493 31 73 = true) := ⟨by decide +kernel⟩
private def S381 : PLift (segQ (gBB 1) 2 564005054 3468956725440 1773033755493 14 45 = true) := ⟨by decide +kernel⟩
private lemma O382 : gBB 2 45 564005054 3468956725440 1773033755493 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 564005054 3468956725440 1773033755493 14 99986 45 S381.down (qloop_seg (gBB 1) 2 564005054 3468956725440 1773033755493 31 99955 73 S380.down T379.down))

private def H383 : PLift ((gtest 149166971712000 76240451486199 || gBB 2 45 13116396 149166971712000 76240451486199) = true) := ⟨by decide +kernel⟩
private def H384 : PLift ((gtest 6414181616134080 3278339413906557 || gBB 2 45 305032 6414181616134080 3278339413906557) = true) := ⟨by decide +kernel⟩
private def E385 : PLift (eloop (gBB 2) 3 43 1042845345877 1832518080 958914957 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def H386 : PLift ((gtest 87960867840 45069002979 || gBB 2 49 22188198848 87960867840 45069002979) = true) := ⟨by decide +kernel⟩
private def H387 : PLift ((gtest 4135993306560 2118243140013 || gBB 2 49 472089337 4135993306560 2118243140013) = true) := ⟨by decide +kernel⟩
private def H388 : PLift ((gtest 194393517926400 99557427580611 || gBB 2 49 10044453 194393517926400 99557427580611) = true) := ⟨by decide +kernel⟩
private def H389 : PLift ((gtest 9136497175058880 4679199096288717 || gBB 2 49 213711 9136497175058880 4679199096288717) = true) := ⟨by decide +kernel⟩
private def E390 : PLift (eloop (gBB 2) 3 47 1042845345877 1832518080 958914957 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T391 : PLift (qloop (gBB 2) 3 99972 87 1042845345877 1832518080 958914957 = true) := ⟨by decide +kernel⟩
private def S392 : PLift (segQ (gBB 2) 3 1042845345877 1832518080 958914957 14 59 = true) := ⟨by decide +kernel⟩
private def S393 : PLift (segQ (gBB 2) 3 1042845345877 1832518080 958914957 5 49 = true) := ⟨by decide +kernel⟩
private def S394 : PLift (segQ (gBB 2) 3 1042845345877 1832518080 958914957 1 45 = true) := ⟨by decide +kernel⟩
private def S395 : PLift (segQ (gBB 2) 3 1042845345877 1832518080 958914957 1 39 = true) := ⟨by decide +kernel⟩
private def S396 : PLift (segQ (gBB 2) 3 1042845345877 1832518080 958914957 2 33 = true) := ⟨by decide +kernel⟩
private lemma O397 : gBB 3 31 1042845345877 1832518080 958914957 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 58640578560 29726363667) O343) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 1819690453440 921517273677) O348) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 97) (pw := 29791) (s := 30784) H349.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 96) (pw := 923521) (s := 954305) H350.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 95) (pw := 28629151) (s := 29583456) H351.down E352.down)))))) (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 2 99997 33 S396.down (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 69635687040 35479853409) O366) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 98) (pw := 1369) (s := 1407) H367.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 97) (pw := 50653) (s := 52060) H368.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 96) (pw := 1874161) (s := 1926221) H369.down E370.down))))) (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 1 99995 39 S395.down (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 99) (pw := 41) (s := 42) H371.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 3157428651840 1611936042717) O374) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 97) (pw := 68921) (s := 70644) H375.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 96) (pw := 2825761) (s := 2896405) H376.down E377.down))))) (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 99) (pw := 43) (s := 44) H378.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 98) (pw := 1849) (s := 1893) (rec_ok (a := gtest 3468956725440 1773033755493) O382) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 97) (pw := 79507) (s := 81400) H383.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 96) (pw := 3418801) (s := 3500201) H384.down E385.down))))) (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 1 99992 45 S394.down (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 1 99991 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 99) (pw := 47) (s := 48) H386.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 98) (pw := 2209) (s := 2257) H387.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 97) (pw := 103823) (s := 106080) H388.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1042845345877) (num := 1832518080) (den := 958914957) (n := 96) (pw := 4879681) (s := 4985761) H389.down E390.down))))) (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 5 99986 49 S393.down (qloop_seg (gBB 2) 3 1042845345877 1832518080 958914957 14 99972 59 S392.down T391.down))))))))))

private def C398 : PLift (caseOK 2 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def T399 : PLift (qloop (gBB 2) 3 99971 89 1240006356 1542980223360 806447478837 = true) := ⟨by decide +kernel⟩
private def S400 : PLift (segQ (gBB 2) 3 1240006356 1542980223360 806447478837 21 47 = true) := ⟨by decide +kernel⟩
private def S401 : PLift (segQ (gBB 2) 3 1240006356 1542980223360 806447478837 5 37 = true) := ⟨by decide +kernel⟩
private def S402 : PLift (segQ (gBB 2) 3 1240006356 1542980223360 806447478837 3 31 = true) := ⟨by decide +kernel⟩
private lemma O403 : gBB 3 31 1240006356 1542980223360 806447478837 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1240006356 1542980223360 806447478837 3 99997 31 S402.down (qloop_seg (gBB 2) 3 1240006356 1542980223360 806447478837 5 99992 37 S401.down (qloop_seg (gBB 2) 3 1240006356 1542980223360 806447478837 21 99971 47 S400.down T399.down)))

private def C404 : PLift (caseOK 2 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C405 : PLift (caseOK 2 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C406 : PLift (caseOK 2 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C407 : PLift (caseOK 2 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C408 : PLift (caseOK 2 3 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH409 : qsR 2 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O397)
    · exact C398.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O403)
    · exact C404.down
    · exact C405.down
    · exact C406.down
    · exact C407.down
    · exact C408.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T410 : PLift (qloop (gBB 1) 2 99948 143 26366621648 74278066176 37926739851 = true) := ⟨by decide +kernel⟩
private def S411 : PLift (segQ (gBB 1) 2 26366621648 74278066176 37926739851 32 79 = true) := ⟨by decide +kernel⟩
private def S412 : PLift (segQ (gBB 1) 2 26366621648 74278066176 37926739851 20 39 = true) := ⟨by decide +kernel⟩
private lemma O413 : gBB 2 39 26366621648 74278066176 37926739851 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 26366621648 74278066176 37926739851 20 99980 39 S412.down (qloop_seg (gBB 1) 2 26366621648 74278066176 37926739851 32 99948 79 S411.down T410.down))

private def H414 : PLift ((gtest 2750243134464 1403289374487 || gBB 2 39 712611395 2750243134464 1403289374487) = true) := ⟨by decide +kernel⟩
private def H415 : PLift ((gtest 101760950661120 51921706856019 || gBB 2 39 19259767 101760950661120 51921706856019) = true) := ⟨by decide +kernel⟩
private def H416 : PLift ((gtest 3765157129147392 1921103153672703 || gBB 2 39 520534 3765157129147392 1921103153672703) = true) := ⟨by decide +kernel⟩
private def E417 : PLift (eloop (gBB 2) 3 37 975565000982 1954685952 1025047023 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def H418 : PLift ((gtest 82096809984 42026927943 || gBB 2 43 23794268316 82096809984 42026927943) = true) := ⟨by decide +kernel⟩
private def H419 : PLift ((gtest 3367923895296 1723104045663 || gBB 2 43 580348007 3367923895296 1723104045663) = true) := ⟨by decide +kernel⟩
private def H420 : PLift ((gtest 138086834393088 70647265872183 || gBB 2 43 14154829 138086834393088 70647265872183) = true) := ⟨by decide +kernel⟩
private def H421 : PLift ((gtest 5661562164802560 2896537900759503 || gBB 2 43 345239 5661562164802560 2896537900759503) = true) := ⟨by decide +kernel⟩
private def E422 : PLift (eloop (gBB 2) 3 41 975565000982 1954685952 1025047023 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T423 : PLift (qloop (gBB 2) 3 99975 83 975565000982 1954685952 1025047023 = true) := ⟨by decide +kernel⟩
private def S424 : PLift (segQ (gBB 2) 3 975565000982 1954685952 1025047023 2 79 = true) := ⟨by decide +kernel⟩
private def S425 : PLift (segQ (gBB 2) 3 975565000982 1954685952 1025047023 13 53 = true) := ⟨by decide +kernel⟩
private def S426 : PLift (segQ (gBB 2) 3 975565000982 1954685952 1025047023 3 47 = true) := ⟨by decide +kernel⟩
private def S427 : PLift (segQ (gBB 2) 3 975565000982 1954685952 1025047023 2 43 = true) := ⟨by decide +kernel⟩
private def S428 : PLift (segQ (gBB 2) 3 975565000982 1954685952 1025047023 1 39 = true) := ⟨by decide +kernel⟩
private def S429 : PLift (segQ (gBB 2) 3 975565000982 1954685952 1025047023 2 33 = true) := ⟨by decide +kernel⟩
private lemma O430 : gBB 3 33 975565000982 1954685952 1025047023 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 2 99998 33 S429.down (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 74278066176 37926739851) O413) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 98) (pw := 1369) (s := 1407) H414.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 97) (pw := 50653) (s := 52060) H415.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 96) (pw := 1874161) (s := 1926221) H416.down E417.down))))) (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 1 99996 39 S428.down (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 99) (pw := 41) (s := 42) H418.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 98) (pw := 1681) (s := 1723) H419.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 97) (pw := 68921) (s := 70644) H420.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 975565000982) (num := 1954685952) (den := 1025047023) (n := 96) (pw := 2825761) (s := 2896405) H421.down E422.down))))) (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 2 99993 43 S427.down (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 3 99990 47 S426.down (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 13 99977 53 S425.down (qloop_seg (gBB 2) 3 975565000982 1954685952 1025047023 2 99975 79 S424.down T423.down))))))))

private def T431 : PLift (qloop (gBB 1) 2 99945 149 850536182 2304941241024 1175728935381 = true) := ⟨by decide +kernel⟩
private def S432 : PLift (segQ (gBB 1) 2 850536182 2304941241024 1175728935381 30 89 = true) := ⟨by decide +kernel⟩
private def S433 : PLift (segQ (gBB 1) 2 850536182 2304941241024 1175728935381 25 39 = true) := ⟨by decide +kernel⟩
private lemma O434 : gBB 2 39 850536182 2304941241024 1175728935381 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 850536182 2304941241024 1175728935381 25 99975 39 S433.down (qloop_seg (gBB 1) 2 850536182 2304941241024 1175728935381 30 99945 89 S432.down T431.down))

private def H435 : PLift ((gtest 85343482266336 43501970609097 || gBB 2 39 22987464 85343482266336 43501970609097) = true) := ⟨by decide +kernel⟩
private def H436 : PLift ((gtest 3157769500202880 1609572912536589 || gBB 2 39 621282 3157769500202880 1609572912536589) = true) := ⟨by decide +kernel⟩
private def E437 : PLift (eloop (gBB 2) 3 37 31469838741 60656348448 31776457713 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def T438 : PLift (qloop (gBB 2) 3 99974 85 31469838741 60656348448 31776457713 = true) := ⟨by decide +kernel⟩
private def S439 : PLift (segQ (gBB 2) 3 31469838741 60656348448 31776457713 13 59 = true) := ⟨by decide +kernel⟩
private def S440 : PLift (segQ (gBB 2) 3 31469838741 60656348448 31776457713 6 47 = true) := ⟨by decide +kernel⟩
private def S441 : PLift (segQ (gBB 2) 3 31469838741 60656348448 31776457713 2 43 = true) := ⟨by decide +kernel⟩
private def S442 : PLift (segQ (gBB 2) 3 31469838741 60656348448 31776457713 2 39 = true) := ⟨by decide +kernel⟩
private def S443 : PLift (segQ (gBB 2) 3 31469838741 60656348448 31776457713 2 33 = true) := ⟨by decide +kernel⟩
private lemma O444 : gBB 3 33 31469838741 60656348448 31776457713 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 31469838741 60656348448 31776457713 2 99998 33 S443.down (qloop_seg (gBB 2) 3 31469838741 60656348448 31776457713 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 31469838741) (num := 60656348448) (den := 31776457713) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 31469838741) (num := 60656348448) (den := 31776457713) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 2304941241024 1175728935381) O434) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 31469838741) (num := 60656348448) (den := 31776457713) (n := 98) (pw := 1369) (s := 1407) H435.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 31469838741) (num := 60656348448) (den := 31776457713) (n := 97) (pw := 50653) (s := 52060) H436.down E437.down)))) (qloop_seg (gBB 2) 3 31469838741 60656348448 31776457713 2 99995 39 S442.down (qloop_seg (gBB 2) 3 31469838741 60656348448 31776457713 2 99993 43 S441.down (qloop_seg (gBB 2) 3 31469838741 60656348448 31776457713 6 99987 47 S440.down (qloop_seg (gBB 2) 3 31469838741 60656348448 31776457713 13 99974 59 S439.down T438.down))))))

private def C445 : PLift (caseOK 2 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C446 : PLift (caseOK 2 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C447 : PLift (caseOK 2 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C448 : PLift (caseOK 2 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C449 : PLift (caseOK 2 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C450 : PLift (caseOK 2 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH451 : qsR 2 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O430)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O444)
    · exact C445.down
    · exact C446.down
    · exact C447.down
    · exact C448.down
    · exact C449.down
    · exact C450.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 2 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS452 : PLift (qsR 2 3 2 33 230 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 2 3 2 = true) := ⟨box_of XB328.down (qs_cut 234 (qs_split 25 2 232 QS329.down (qs_split 29 1 231 QH409 (qs_split 31 1 230 QH451 QS452.down))) (by decide +kernel))⟩

private def X74 : PLift (boxOK 2 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 135 (by decide +kernel) (by decide +kernel))⟩
private def XB453 : PLift (baseB 2 3 4 = true) := ⟨by decide +kernel⟩
private def QS454 : PLift (qsR 2 3 4 25 2 = true) := ⟨by decide +kernel⟩
private def T455 : PLift (qloop (gBB 1) 2 99904 225 199054274 9914743941120 5023755459723 = true) := ⟨by decide +kernel⟩
private def S456 : PLift (segQ (gBB 1) 2 199054274 9914743941120 5023755459723 37 151 = true) := ⟨by decide +kernel⟩
private def S457 : PLift (segQ (gBB 1) 2 199054274 9914743941120 5023755459723 59 33 = true) := ⟨by decide +kernel⟩
private lemma O458 : gBB 2 33 199054274 9914743941120 5023755459723 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 199054274 9914743941120 5023755459723 59 99941 33 S457.down (qloop_seg (gBB 1) 2 199054274 9914743941120 5023755459723 37 99904 151 S456.down T455.down))

private def H459 : PLift ((gtest 307666897922880 155736419251413 || gBB 2 33 6421105 307666897922880 155736419251413) = true) := ⟨by decide +kernel⟩
private def H460 : PLift ((gtest 9537983671357440 4827828996793803 || gBB 2 33 207132 9537983671357440 4827828996793803) = true) := ⟨by decide +kernel⟩
private def E461 : PLift (eloop (gBB 2) 3 31 6170682519 309835748160 162056627733 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T462 : PLift (qloop (gBB 2) 3 99972 87 6170682519 309835748160 162056627733 = true) := ⟨by decide +kernel⟩
private def S463 : PLift (segQ (gBB 2) 3 6170682519 309835748160 162056627733 14 59 = true) := ⟨by decide +kernel⟩
private def S464 : PLift (segQ (gBB 2) 3 6170682519 309835748160 162056627733 6 47 = true) := ⟨by decide +kernel⟩
private def S465 : PLift (segQ (gBB 2) 3 6170682519 309835748160 162056627733 3 41 = true) := ⟨by decide +kernel⟩
private def S466 : PLift (segQ (gBB 2) 3 6170682519 309835748160 162056627733 4 33 = true) := ⟨by decide +kernel⟩
private lemma O467 : gBB 3 31 6170682519 309835748160 162056627733 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6170682519 309835748160 162056627733 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 6170682519) (num := 309835748160) (den := 162056627733) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 6170682519) (num := 309835748160) (den := 162056627733) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 9914743941120 5023755459723) O458) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 6170682519) (num := 309835748160) (den := 162056627733) (n := 98) (pw := 961) (s := 993) H459.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 6170682519) (num := 309835748160) (den := 162056627733) (n := 97) (pw := 29791) (s := 30784) H460.down E461.down)))) (qloop_seg (gBB 2) 3 6170682519 309835748160 162056627733 4 99995 33 S466.down (qloop_seg (gBB 2) 3 6170682519 309835748160 162056627733 3 99992 41 S465.down (qloop_seg (gBB 2) 3 6170682519 309835748160 162056627733 6 99986 47 S464.down (qloop_seg (gBB 2) 3 6170682519 309835748160 162056627733 14 99972 59 S463.down T462.down)))))

private def C468 : PLift (caseOK 2 3 4 29 2 = true) := ⟨by decide +kernel⟩
private def C469 : PLift (caseOK 2 3 4 29 3 = true) := ⟨by decide +kernel⟩
private def C470 : PLift (caseOK 2 3 4 29 4 = true) := ⟨by decide +kernel⟩
private def C471 : PLift (caseOK 2 3 4 29 5 = true) := ⟨by decide +kernel⟩
private def C472 : PLift (caseOK 2 3 4 29 6 = true) := ⟨by decide +kernel⟩
private def C473 : PLift (caseOK 2 3 4 29 7 = true) := ⟨by decide +kernel⟩
private def C474 : PLift (caseOK 2 3 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH475 : qsR 2 3 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 3 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O467)
    · exact C468.down
    · exact C469.down
    · exact C470.down
    · exact C471.down
    · exact C472.down
    · exact C473.down
    · exact C474.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 3 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS476 : PLift (qsR 2 3 4 31 72 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 2 3 4 = true) := ⟨box_of XB453.down (qs_cut 75 (qs_split 25 2 73 QS454.down (qs_split 29 1 72 QH475 QS476.down)) (by decide +kernel))⟩

private def X76 : PLift (boxOK 2 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 2 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 2 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 2 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 243 (by decide +kernel) (by decide +kernel))⟩
private def XB477 : PLift (baseB 2 4 2 = true) := ⟨by decide +kernel⟩
private def QS478 : PLift (qsR 2 4 2 25 2 = true) := ⟨by decide +kernel⟩
private def T479 : PLift (qloop (gBB 0) 1 96801 6473 41893116 47736395020800 23870270024601 = true) := ⟨by decide +kernel⟩
private def S480 : PLift (segQ (gBB 0) 1 41893116 47736395020800 23870270024601 94 6285 = true) := ⟨by decide +kernel⟩
private def S481 : PLift (segQ (gBB 0) 1 41893116 47736395020800 23870270024601 3105 75 = true) := ⟨by decide +kernel⟩
private lemma O482 : gBB 1 75 41893116 47736395020800 23870270024601 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 41893116 47736395020800 23870270024601 3105 96895 75 S481.down (qloop_seg (gBB 0) 1 41893116 47736395020800 23870270024601 94 96801 6285 S480.down T479.down))

private def H483 : PLift ((gtest 3485401922937600 1742529711795873 || gBB 1 75 573878 3485401922937600 1742529711795873) = true) := ⟨by decide +kernel⟩
private def H484 : PLift ((gtest 254434985460864000 127204668961098729 || gBB 1 75 7861 254434985460864000 127204668961098729) = true) := ⟨by decide +kernel⟩
private def E485 : PLift (eloop (gBB 1) 2 73 3058197495 645086419200 326990000337 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T486 : PLift (qloop (gBB 1) 2 99907 219 3058197495 645086419200 326990000337 = true) := ⟨by decide +kernel⟩
private def S487 : PLift (segQ (gBB 1) 2 3058197495 645086419200 326990000337 4 211 = true) := ⟨by decide +kernel⟩
private def S488 : PLift (segQ (gBB 1) 2 3058197495 645086419200 326990000337 55 101 = true) := ⟨by decide +kernel⟩
private def S489 : PLift (segQ (gBB 1) 2 3058197495 645086419200 326990000337 13 75 = true) := ⟨by decide +kernel⟩
private def S490 : PLift (segQ (gBB 1) 2 3058197495 645086419200 326990000337 20 33 = true) := ⟨by decide +kernel⟩
private lemma O491 : gBB 2 33 3058197495 645086419200 326990000337 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3058197495 645086419200 326990000337 20 99980 33 S490.down (qloop_seg (gBB 1) 2 3058197495 645086419200 326990000337 1 99979 73 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 3058197495) (num := 645086419200) (den := 326990000337) (q := 73) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 3058197495) (num := 645086419200) (den := 326990000337) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 47736395020800 23870270024601) O482) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 3058197495) (num := 645086419200) (den := 326990000337) (n := 98) (pw := 5329) (s := 5403) H483.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 3058197495) (num := 645086419200) (den := 326990000337) (n := 97) (pw := 389017) (s := 394420) H484.down E485.down)))) (qloop_seg (gBB 1) 2 3058197495 645086419200 326990000337 13 99966 75 S489.down (qloop_seg (gBB 1) 2 3058197495 645086419200 326990000337 55 99911 101 S488.down (qloop_seg (gBB 1) 2 3058197495 645086419200 326990000337 4 99907 211 S487.down T486.down)))))

private def T492 : PLift (qloop (gBB 1) 2 99898 237 98651532 20017837945800 10136690010447 = true) := ⟨by decide +kernel⟩
private def S493 : PLift (segQ (gBB 1) 2 98651532 20017837945800 10136690010447 40 157 = true) := ⟨by decide +kernel⟩
private def S494 : PLift (segQ (gBB 1) 2 98651532 20017837945800 10136690010447 62 33 = true) := ⟨by decide +kernel⟩
private lemma O495 : gBB 2 33 98651532 20017837945800 10136690010447 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 98651532 20017837945800 10136690010447 62 99938 33 S494.down (qloop_seg (gBB 1) 2 98651532 20017837945800 10136690010447 40 99898 157 S493.down T492.down))

private def H496 : PLift ((gtest 620573135270400 314237390323857 || gBB 2 33 3182307 620573135270400 314237390323857) = true) := ⟨by decide +kernel⟩
private def H497 : PLift ((gtest 19237787352333000 9741359100039567 || gBB 2 33 102655 19237787352333000 9741359100039567) = true) := ⟨by decide +kernel⟩
private def E498 : PLift (eloop (gBB 2) 3 31 94804122352 20158950600 10548064527 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T499 : PLift (qloop (gBB 0) 1 96550 6955 48344784 41366166631200 20684754537447 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 0) 1 48344784 41366166631200 20684754537447 357 6241 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 0) 1 48344784 41366166631200 20684754537447 3093 55 = true) := ⟨by decide +kernel⟩
private lemma O502 : gBB 1 55 48344784 41366166631200 20684754537447 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 48344784 41366166631200 20684754537447 3093 96907 55 S501.down (qloop_seg (gBB 0) 1 48344784 41366166631200 20684754537447 357 96550 6241 S500.down T499.down))

private def H503 : PLift ((gtest 2193172871576400 1096291990484691 || gBB 1 55 912165 2193172871576400 1096291990484691) = true) := ⟨by decide +kernel⟩
private def H504 : PLift ((gtest 116238928233672000 58103475495688623 || gBB 1 55 17210 116238928233672000 58103475495688623) = true) := ⟨by decide +kernel⟩
private def E505 : PLift (eloop (gBB 1) 2 53 2562273577 766040122800 390278387499 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def T506 : PLift (qloop (gBB 1) 2 99940 159 2562273577 766040122800 390278387499 = true) := ⟨by decide +kernel⟩
private def S507 : PLift (segQ (gBB 1) 2 2562273577 766040122800 390278387499 35 89 = true) := ⟨by decide +kernel⟩
private def S508 : PLift (segQ (gBB 1) 2 2562273577 766040122800 390278387499 17 55 = true) := ⟨by decide +kernel⟩
private def S509 : PLift (segQ (gBB 1) 2 2562273577 766040122800 390278387499 7 39 = true) := ⟨by decide +kernel⟩
private lemma O510 : gBB 2 39 2562273577 766040122800 390278387499 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2562273577 766040122800 390278387499 7 99993 39 S509.down (qloop_seg (gBB 1) 2 2562273577 766040122800 390278387499 1 99992 53 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2562273577) (num := 766040122800) (den := 390278387499) (q := 53) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 2562273577) (num := 766040122800) (den := 390278387499) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 41366166631200 20684754537447) O502) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 2562273577) (num := 766040122800) (den := 390278387499) (n := 98) (pw := 2809) (s := 2863) H503.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 2562273577) (num := 766040122800) (den := 390278387499) (n := 97) (pw := 148877) (s := 151740) H504.down E505.down)))) (qloop_seg (gBB 1) 2 2562273577 766040122800 390278387499 17 99975 55 S508.down (qloop_seg (gBB 1) 2 2562273577 766040122800 390278387499 35 99940 89 S507.down T506.down))))

private def H511 : PLift ((gtest 28363643494200 14440300337463 || gBB 2 39 69250637 28363643494200 14440300337463) = true) := ⟨by decide +kernel⟩
private def H512 : PLift ((gtest 1049474968236000 534291112486131 || gBB 2 39 1871638 1049474968236000 534291112486131) = true) := ⟨by decide +kernel⟩
private def E513 : PLift (eloop (gBB 2) 3 37 94804122352 20158950600 10548064527 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def T514 : PLift (qloop (gBB 2) 3 99972 87 94804122352 20158950600 10548064527 = true) := ⟨by decide +kernel⟩
private def S515 : PLift (segQ (gBB 2) 3 94804122352 20158950600 10548064527 17 53 = true) := ⟨by decide +kernel⟩
private def S516 : PLift (segQ (gBB 2) 3 94804122352 20158950600 10548064527 3 47 = true) := ⟨by decide +kernel⟩
private def S517 : PLift (segQ (gBB 2) 3 94804122352 20158950600 10548064527 2 43 = true) := ⟨by decide +kernel⟩
private def S518 : PLift (segQ (gBB 2) 3 94804122352 20158950600 10548064527 2 39 = true) := ⟨by decide +kernel⟩
private def S519 : PLift (segQ (gBB 2) 3 94804122352 20158950600 10548064527 2 33 = true) := ⟨by decide +kernel⟩
private lemma O520 : gBB 3 31 94804122352 20158950600 10548064527 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 94804122352 20158950600 10548064527 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 645086419200 326990000337) O491) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 20017837945800 10136690010447) O495) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (n := 97) (pw := 29791) (s := 30784) H496.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (n := 96) (pw := 923521) (s := 954305) H497.down E498.down))))) (qloop_seg (gBB 2) 3 94804122352 20158950600 10548064527 2 99997 33 S519.down (qloop_seg (gBB 2) 3 94804122352 20158950600 10548064527 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 766040122800 390278387499) O510) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (n := 98) (pw := 1369) (s := 1407) H511.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 94804122352) (num := 20158950600) (den := 10548064527) (n := 97) (pw := 50653) (s := 52060) H512.down E513.down)))) (qloop_seg (gBB 2) 3 94804122352 20158950600 10548064527 2 99994 39 S518.down (qloop_seg (gBB 2) 3 94804122352 20158950600 10548064527 2 99992 43 S517.down (qloop_seg (gBB 2) 3 94804122352 20158950600 10548064527 3 99989 47 S516.down (qloop_seg (gBB 2) 3 94804122352 20158950600 10548064527 17 99972 53 S515.down T514.down)))))))

private def C521 : PLift (caseOK 2 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C522 : PLift (caseOK 2 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C523 : PLift (caseOK 2 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C524 : PLift (caseOK 2 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C525 : PLift (caseOK 2 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C526 : PLift (caseOK 2 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C527 : PLift (caseOK 2 4 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH528 : qsR 2 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O520)
    · exact C521.down
    · exact C522.down
    · exact C523.down
    · exact C524.down
    · exact C525.down
    · exact C526.down
    · exact C527.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T529 : PLift (qloop (gBB 1) 2 99948 143 2396965604 817109464320 417194138361 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 1) 2 2396965604 817109464320 417194138361 8 127 = true) := ⟨by decide +kernel⟩
private def S531 : PLift (segQ (gBB 1) 2 2396965604 817109464320 417194138361 44 39 = true) := ⟨by decide +kernel⟩
private lemma O532 : gBB 2 39 2396965604 817109464320 417194138361 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2396965604 817109464320 417194138361 44 99956 39 S531.down (qloop_seg (gBB 1) 2 2396965604 817109464320 417194138361 8 99948 127 S530.down T529.down))

private def H533 : PLift ((gtest 30254553060480 15436183119357 || gBB 2 39 64782854 30254553060480 15436183119357) = true) := ⟨by decide +kernel⟩
private def H534 : PLift ((gtest 1119439966118400 571138775416209 || gBB 2 39 1750887 1119439966118400 571138775416209) = true) := ⟨by decide +kernel⟩
private def E535 : PLift (eloop (gBB 2) 3 37 88687727362 21502880640 11275517253 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def T536 : PLift (qloop (gBB 2) 3 99975 83 88687727362 21502880640 11275517253 = true) := ⟨by decide +kernel⟩
private def S537 : PLift (segQ (gBB 2) 3 88687727362 21502880640 11275517253 12 59 = true) := ⟨by decide +kernel⟩
private def S538 : PLift (segQ (gBB 2) 3 88687727362 21502880640 11275517253 6 47 = true) := ⟨by decide +kernel⟩
private def S539 : PLift (segQ (gBB 2) 3 88687727362 21502880640 11275517253 2 43 = true) := ⟨by decide +kernel⟩
private def S540 : PLift (segQ (gBB 2) 3 88687727362 21502880640 11275517253 2 39 = true) := ⟨by decide +kernel⟩
private def S541 : PLift (segQ (gBB 2) 3 88687727362 21502880640 11275517253 2 33 = true) := ⟨by decide +kernel⟩
private lemma O542 : gBB 3 33 88687727362 21502880640 11275517253 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 88687727362 21502880640 11275517253 2 99998 33 S541.down (qloop_seg (gBB 2) 3 88687727362 21502880640 11275517253 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 88687727362) (num := 21502880640) (den := 11275517253) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 88687727362) (num := 21502880640) (den := 11275517253) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 817109464320 417194138361) O532) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 88687727362) (num := 21502880640) (den := 11275517253) (n := 98) (pw := 1369) (s := 1407) H533.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 88687727362) (num := 21502880640) (den := 11275517253) (n := 97) (pw := 50653) (s := 52060) H534.down E535.down)))) (qloop_seg (gBB 2) 3 88687727362 21502880640 11275517253 2 99995 39 S540.down (qloop_seg (gBB 2) 3 88687727362 21502880640 11275517253 2 99993 43 S539.down (qloop_seg (gBB 2) 3 88687727362 21502880640 11275517253 6 99987 47 S538.down (qloop_seg (gBB 2) 3 88687727362 21502880640 11275517253 12 99975 59 S537.down T536.down))))))

private def T543 : PLift (qloop (gBB 2) 3 99974 85 2860894431 667261264860 349541034843 = true) := ⟨by decide +kernel⟩
private def S544 : PLift (segQ (gBB 2) 3 2860894431 667261264860 349541034843 21 43 = true) := ⟨by decide +kernel⟩
private def S545 : PLift (segQ (gBB 2) 3 2860894431 667261264860 349541034843 5 33 = true) := ⟨by decide +kernel⟩
private lemma O546 : gBB 3 33 2860894431 667261264860 349541034843 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2860894431 667261264860 349541034843 5 99995 33 S545.down (qloop_seg (gBB 2) 3 2860894431 667261264860 349541034843 21 99974 43 S544.down T543.down))

private def C547 : PLift (caseOK 2 4 2 31 3 = true) := ⟨by decide +kernel⟩
private def C548 : PLift (caseOK 2 4 2 31 4 = true) := ⟨by decide +kernel⟩
private def C549 : PLift (caseOK 2 4 2 31 5 = true) := ⟨by decide +kernel⟩
private def C550 : PLift (caseOK 2 4 2 31 6 = true) := ⟨by decide +kernel⟩
private def C551 : PLift (caseOK 2 4 2 31 7 = true) := ⟨by decide +kernel⟩
private def C552 : PLift (caseOK 2 4 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH553 : qsR 2 4 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 4 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O542)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O546)
    · exact C547.down
    · exact C548.down
    · exact C549.down
    · exact C550.down
    · exact C551.down
    · exact C552.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 2 4 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS554 : PLift (qsR 2 4 2 33 136 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 2 4 2 = true) := ⟨box_of XB477.down (qs_cut 140 (qs_split 25 2 138 QS478.down (qs_split 29 1 137 QH528 (qs_split 31 1 136 QH553 QS554.down))) (by decide +kernel))⟩

private def X81 : PLift (boxOK 2 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def XB555 : PLift (baseB 2 4 4 = true) := ⟨by decide +kernel⟩
private def QS556 : PLift (qsR 2 4 4 25 2 = true) := ⟨by decide +kernel⟩
private def T557 : PLift (qloop (gBB 2) 3 99972 87 560971138 3408404866200 1782622905063 = true) := ⟨by decide +kernel⟩
private def S558 : PLift (segQ (gBB 2) 3 560971138 3408404866200 1782622905063 20 47 = true) := ⟨by decide +kernel⟩
private def S559 : PLift (segQ (gBB 2) 3 560971138 3408404866200 1782622905063 5 37 = true) := ⟨by decide +kernel⟩
private def S560 : PLift (segQ (gBB 2) 3 560971138 3408404866200 1782622905063 3 31 = true) := ⟨by decide +kernel⟩
private lemma O561 : gBB 3 31 560971138 3408404866200 1782622905063 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 560971138 3408404866200 1782622905063 3 99997 31 S560.down (qloop_seg (gBB 2) 3 560971138 3408404866200 1782622905063 5 99992 37 S559.down (qloop_seg (gBB 2) 3 560971138 3408404866200 1782622905063 20 99972 47 S558.down T557.down)))

private def C562 : PLift (caseOK 2 4 4 29 2 = true) := ⟨by decide +kernel⟩
private def C563 : PLift (caseOK 2 4 4 29 3 = true) := ⟨by decide +kernel⟩
private def C564 : PLift (caseOK 2 4 4 29 4 = true) := ⟨by decide +kernel⟩
private def C565 : PLift (caseOK 2 4 4 29 5 = true) := ⟨by decide +kernel⟩
private def C566 : PLift (caseOK 2 4 4 29 6 = true) := ⟨by decide +kernel⟩
private def C567 : PLift (caseOK 2 4 4 29 7 = true) := ⟨by decide +kernel⟩
private def C568 : PLift (caseOK 2 4 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH569 : qsR 2 4 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 4 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O561)
    · exact C562.down
    · exact C563.down
    · exact C564.down
    · exact C565.down
    · exact C566.down
    · exact C567.down
    · exact C568.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 4 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS570 : PLift (qsR 2 4 4 31 38 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 2 4 4 = true) := ⟨box_of XB555.down (qs_cut 41 (qs_split 25 2 39 QS556.down (qs_split 29 1 38 QH569 QS570.down)) (by decide +kernel))⟩

private def X83 : PLift (boxOK 2 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 2 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 2 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 145 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 2 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 2 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 2 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 2 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 2 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 84 (by decide +kernel) (by decide +kernel))⟩
private def XB571 : PLift (baseB 2 6 2 = true) := ⟨by decide +kernel⟩
private def QS572 : PLift (qsR 2 6 2 25 2 = true) := ⟨by decide +kernel⟩
private def T573 : PLift (qloop (gBB 2) 3 99972 87 783505143 2439248043240 1276315807767 = true) := ⟨by decide +kernel⟩
private def S574 : PLift (segQ (gBB 2) 3 783505143 2439248043240 1276315807767 17 53 = true) := ⟨by decide +kernel⟩
private def S575 : PLift (segQ (gBB 2) 3 783505143 2439248043240 1276315807767 8 37 = true) := ⟨by decide +kernel⟩
private def S576 : PLift (segQ (gBB 2) 3 783505143 2439248043240 1276315807767 3 31 = true) := ⟨by decide +kernel⟩
private lemma O577 : gBB 3 31 783505143 2439248043240 1276315807767 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 783505143 2439248043240 1276315807767 3 99997 31 S576.down (qloop_seg (gBB 2) 3 783505143 2439248043240 1276315807767 8 99989 37 S575.down (qloop_seg (gBB 2) 3 783505143 2439248043240 1276315807767 17 99972 53 S574.down T573.down)))

private def C578 : PLift (caseOK 2 6 2 29 2 = true) := ⟨by decide +kernel⟩
private def C579 : PLift (caseOK 2 6 2 29 3 = true) := ⟨by decide +kernel⟩
private def C580 : PLift (caseOK 2 6 2 29 4 = true) := ⟨by decide +kernel⟩
private def C581 : PLift (caseOK 2 6 2 29 5 = true) := ⟨by decide +kernel⟩
private def C582 : PLift (caseOK 2 6 2 29 6 = true) := ⟨by decide +kernel⟩
private def C583 : PLift (caseOK 2 6 2 29 7 = true) := ⟨by decide +kernel⟩
private def C584 : PLift (caseOK 2 6 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH585 : qsR 2 6 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 6 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O577)
    · exact C578.down
    · exact C579.down
    · exact C580.down
    · exact C581.down
    · exact C582.down
    · exact C583.down
    · exact C584.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 2 6 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C586 : PLift (caseOK 2 6 2 31 1 = true) := ⟨by decide +kernel⟩
private def C587 : PLift (caseOK 2 6 2 31 2 = true) := ⟨by decide +kernel⟩
private def C588 : PLift (caseOK 2 6 2 31 3 = true) := ⟨by decide +kernel⟩
private def C589 : PLift (caseOK 2 6 2 31 4 = true) := ⟨by decide +kernel⟩
private def C590 : PLift (caseOK 2 6 2 31 5 = true) := ⟨by decide +kernel⟩
private def C591 : PLift (caseOK 2 6 2 31 6 = true) := ⟨by decide +kernel⟩
private def C592 : PLift (caseOK 2 6 2 31 7 = true) := ⟨by decide +kernel⟩
private def C593 : PLift (caseOK 2 6 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH594 : qsR 2 6 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 6 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C586.down
    · exact C587.down
    · exact C588.down
    · exact C589.down
    · exact C590.down
    · exact C591.down
    · exact C592.down
    · exact C593.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 2 6 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS595 : PLift (qsR 2 6 2 33 41 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 2 6 2 = true) := ⟨box_of XB571.down (qs_cut 45 (qs_split 25 2 43 QS572.down (qs_split 29 1 42 QH585 (qs_split 31 1 41 QH594 QS595.down))) (by decide +kernel))⟩

private def X92 : PLift (boxOK 2 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 2 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 2 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def XB596 : PLift (baseB 2 7 2 = true) := ⟨by decide +kernel⟩
private def QS597 : PLift (qsR 2 7 2 25 3 = true) := ⟨by decide +kernel⟩
private def QS598 : PLift (qsR 2 7 2 31 20 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 2 7 2 = true) := ⟨box_of XB596.down (qs_cut 23 (qs_split 25 3 20 QS597.down QS598.down) (by decide +kernel))⟩

private def X96 : PLift (boxOK 2 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 2 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 2 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 2 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 2 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB599 : PLift (baseB 3 1 1 = true) := ⟨by decide +kernel⟩
private def QS600 : PLift (qsR 3 1 1 25 500 = true) := ⟨by decide +kernel⟩
private def QS601 : PLift (qsR 3 1 1 1025 220 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 3 1 1 = true) := ⟨box_of XB599.down (qs_cut 720 (qs_split 25 500 220 QS600.down QS601.down) (by decide +kernel))⟩

private def XB602 : PLift (baseB 3 1 2 = true) := ⟨by decide +kernel⟩
private def QS603 : PLift (qsR 3 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def H604 : PLift ((gtest 182145024000 91144470417 || gBB 1 55 10971592631 182145024000 91144470417) = true) := ⟨by decide +kernel⟩
private def H605 : PLift ((gtest 9657059328000 4830656932101 || gBB 1 55 207011181 9657059328000 4830656932101) = true) := ⟨by decide +kernel⟩
private def H606 : PLift ((gtest 511827517440000 256024817401353 || gBB 1 55 3905871 511827517440000 256024817401353) = true) := ⟨by decide +kernel⟩
private def H607 : PLift ((gtest 27126861797376000 13569315322271709 || gBB 1 55 73695 27126861797376000 13569315322271709) = true) := ⟨by decide +kernel⟩
private def E608 : PLift (eloop (gBB 1) 2 53 581494409452 3373056000 1719706989 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T609 : PLift (qloop (gBB 1) 2 99940 153 581494409452 3373056000 1719706989 = true) := ⟨by decide +kernel⟩
private def S610 : PLift (segQ (gBB 1) 2 581494409452 3373056000 1719706989 23 107 = true) := ⟨by decide +kernel⟩
private def S611 : PLift (segQ (gBB 1) 2 581494409452 3373056000 1719706989 18 71 = true) := ⟨by decide +kernel⟩
private def S612 : PLift (segQ (gBB 1) 2 581494409452 3373056000 1719706989 8 55 = true) := ⟨by decide +kernel⟩
private def S613 : PLift (segQ (gBB 1) 2 581494409452 3373056000 1719706989 10 33 = true) := ⟨by decide +kernel⟩
private lemma O614 : gBB 2 33 581494409452 3373056000 1719706989 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 581494409452 3373056000 1719706989 10 99990 33 S613.down (qloop_seg (gBB 1) 2 581494409452 3373056000 1719706989 1 99989 53 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 581494409452) (num := 3373056000) (den := 1719706989) (q := 53) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 581494409452) (num := 3373056000) (den := 1719706989) (n := 99) (pw := 53) (s := 54) H604.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 581494409452) (num := 3373056000) (den := 1719706989) (n := 98) (pw := 2809) (s := 2863) H605.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 581494409452) (num := 3373056000) (den := 1719706989) (n := 97) (pw := 148877) (s := 151740) H606.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 581494409452) (num := 3373056000) (den := 1719706989) (n := 96) (pw := 7890481) (s := 8042221) H607.down E608.down))))) (qloop_seg (gBB 1) 2 581494409452 3373056000 1719706989 8 99981 55 S612.down (qloop_seg (gBB 1) 2 581494409452 3373056000 1719706989 18 99963 71 S611.down (qloop_seg (gBB 1) 2 581494409452 3373056000 1719706989 23 99940 107 S610.down T609.down)))))

private def T615 : PLift (qloop (gBB 1) 2 99936 161 18757884175 104670144000 53310916659 = true) := ⟨by decide +kernel⟩
private def S616 : PLift (segQ (gBB 1) 2 18757884175 104670144000 53310916659 5 151 = true) := ⟨by decide +kernel⟩
private def S617 : PLift (segQ (gBB 1) 2 18757884175 104670144000 53310916659 40 71 = true) := ⟨by decide +kernel⟩
private def S618 : PLift (segQ (gBB 1) 2 18757884175 104670144000 53310916659 19 33 = true) := ⟨by decide +kernel⟩
private lemma O619 : gBB 2 33 18757884175 104670144000 53310916659 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 18757884175 104670144000 53310916659 19 99981 33 S618.down (qloop_seg (gBB 1) 2 18757884175 104670144000 53310916659 40 99941 71 S617.down (qloop_seg (gBB 1) 2 18757884175 104670144000 53310916659 5 99936 151 S616.down T615.down)))

private def H620 : PLift ((gtest 3244879872000 1652638416429 || gBB 2 33 605093037 3244879872000 1652638416429) = true) := ⟨by decide +kernel⟩
private def H621 : PLift ((gtest 100591381440000 51231790909299 || gBB 2 33 19519130 100591381440000 51231790909299) = true) := ⟨by decide +kernel⟩
private def H622 : PLift ((gtest 3118332930048000 1588185518188269 || gBB 2 33 629649 3118332930048000 1588185518188269) = true) := ⟨by decide +kernel⟩
private def E623 : PLift (eloop (gBB 2) 3 31 18026326693029 105408000 55474419 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T624 : PLift (qloop (gBB 1) 2 99959 121 487198018730 4005504000 2052553503 = true) := ⟨by decide +kernel⟩
private def S625 : PLift (segQ (gBB 1) 2 487198018730 4005504000 2052553503 31 59 = true) := ⟨by decide +kernel⟩
private def S626 : PLift (segQ (gBB 1) 2 487198018730 4005504000 2052553503 10 39 = true) := ⟨by decide +kernel⟩
private lemma O627 : gBB 2 39 487198018730 4005504000 2052553503 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 487198018730 4005504000 2052553503 10 99990 39 S626.down (qloop_seg (gBB 1) 2 487198018730 4005504000 2052553503 31 99959 59 S625.down T624.down))

private def H628 : PLift ((gtest 148309056000 75944479611 || gBB 2 39 13167514019 148309056000 75944479611) = true) := ⟨by decide +kernel⟩
private def H629 : PLift ((gtest 5487540480000 2809945745607 || gBB 2 39 355878757 5487540480000 2809945745607) = true) := ⟨by decide +kernel⟩
private def H630 : PLift ((gtest 203039103168000 103967992587459 || gBB 2 39 9618344 203039103168000 103967992587459) = true) := ⟨by decide +kernel⟩
private def H631 : PLift ((gtest 7512446922624000 3846815725735983 || gBB 2 39 259955 7512446922624000 3846815725735983) = true) := ⟨by decide +kernel⟩
private def E632 : PLift (eloop (gBB 2) 3 37 18026326693029 105408000 55474419 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def H633 : PLift ((gtest 4427136000 2274451179 || gBB 2 43 439666504708 4427136000 2274451179) = true) := ⟨by decide +kernel⟩
private def H634 : PLift ((gtest 181617984000 93252498339 || gBB 2 43 10723573285 181617984000 93252498339) = true) := ⟨by decide +kernel⟩
private def H635 : PLift ((gtest 7446442752000 3823352431899 || gBB 2 43 261550567 7446442752000 3823352431899) = true) := ⟨by decide +kernel⟩
private def H636 : PLift ((gtest 305304258240000 156757449707859 || gBB 2 43 6379282 305304258240000 156757449707859) = true) := ⟨by decide +kernel⟩
private def H637 : PLift ((gtest 12517474693248000 6427055438022219 || gBB 2 43 155592 12517474693248000 6427055438022219) = true) := ⟨by decide +kernel⟩
private def E638 : PLift (eloop (gBB 2) 3 41 18026326693029 105408000 55474419 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T639 : PLift (qloop (gBB 2) 3 99977 77 18026326693029 105408000 55474419 = true) := ⟨by decide +kernel⟩
private def S640 : PLift (segQ (gBB 2) 3 18026326693029 105408000 55474419 12 53 = true) := ⟨by decide +kernel⟩
private def S641 : PLift (segQ (gBB 2) 3 18026326693029 105408000 55474419 3 47 = true) := ⟨by decide +kernel⟩
private def S642 : PLift (segQ (gBB 2) 3 18026326693029 105408000 55474419 2 43 = true) := ⟨by decide +kernel⟩
private def S643 : PLift (segQ (gBB 2) 3 18026326693029 105408000 55474419 1 39 = true) := ⟨by decide +kernel⟩
private def S644 : PLift (segQ (gBB 2) 3 18026326693029 105408000 55474419 2 33 = true) := ⟨by decide +kernel⟩
private lemma O645 : gBB 3 31 18026326693029 105408000 55474419 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 18026326693029) (num := 105408000) (den := 55474419) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 3373056000 1719706989) O614) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 104670144000 53310916659) O619) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 97) (pw := 29791) (s := 30784) H620.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 96) (pw := 923521) (s := 954305) H621.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 95) (pw := 28629151) (s := 29583456) H622.down E623.down)))))) (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 2 99997 33 S644.down (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 18026326693029) (num := 105408000) (den := 55474419) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 4005504000 2052553503) O627) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 98) (pw := 1369) (s := 1407) H628.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 97) (pw := 50653) (s := 52060) H629.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 96) (pw := 1874161) (s := 1926221) H630.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 95) (pw := 69343957) (s := 71270178) H631.down E632.down)))))) (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 1 99995 39 S643.down (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 18026326693029) (num := 105408000) (den := 55474419) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 99) (pw := 41) (s := 42) H633.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 98) (pw := 1681) (s := 1723) H634.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 97) (pw := 68921) (s := 70644) H635.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 96) (pw := 2825761) (s := 2896405) H636.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 18026326693029) (num := 105408000) (den := 55474419) (n := 95) (pw := 115856201) (s := 118752606) H637.down E638.down)))))) (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 2 99992 43 S642.down (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 3 99989 47 S641.down (qloop_seg (gBB 2) 3 18026326693029 105408000 55474419 12 99977 53 S640.down T639.down))))))))

private def C646 : PLift (caseOK 3 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def T647 : PLift (qloop (gBB 1) 2 99935 163 691432115 2840113152000 1446273577749 = true) := ⟨by decide +kernel⟩
private def S648 : PLift (segQ (gBB 1) 2 691432115 2840113152000 1446273577749 37 89 = true) := ⟨by decide +kernel⟩
private def S649 : PLift (segQ (gBB 1) 2 691432115 2840113152000 1446273577749 28 33 = true) := ⟨by decide +kernel⟩
private lemma O650 : gBB 2 33 691432115 2840113152000 1446273577749 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 691432115 2840113152000 1446273577749 28 99972 33 S649.down (qloop_seg (gBB 1) 2 691432115 2840113152000 1446273577749 37 99935 89 S648.down T647.down))

private def H651 : PLift ((gtest 88132261248000 44834480910219 || gBB 2 33 22304261 88132261248000 44834480910219) = true) := ⟨by decide +kernel⟩
private def H652 : PLift ((gtest 2732188852224000 1389868908216789 || gBB 2 33 719492 2732188852224000 1389868908216789) = true) := ⟨by decide +kernel⟩
private def E653 : PLift (eloop (gBB 2) 3 31 21434395592 88753536000 46653986379 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T654 : PLift (qloop (gBB 2) 3 99976 79 21434395592 88753536000 46653986379 = true) := ⟨by decide +kernel⟩
private def S655 : PLift (segQ (gBB 2) 3 21434395592 88753536000 46653986379 16 47 = true) := ⟨by decide +kernel⟩
private def S656 : PLift (segQ (gBB 2) 3 21434395592 88753536000 46653986379 3 41 = true) := ⟨by decide +kernel⟩
private def S657 : PLift (segQ (gBB 2) 3 21434395592 88753536000 46653986379 4 33 = true) := ⟨by decide +kernel⟩
private lemma O658 : gBB 3 31 21434395592 88753536000 46653986379 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 21434395592 88753536000 46653986379 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 21434395592) (num := 88753536000) (den := 46653986379) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21434395592) (num := 88753536000) (den := 46653986379) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 2840113152000 1446273577749) O650) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21434395592) (num := 88753536000) (den := 46653986379) (n := 98) (pw := 961) (s := 993) H651.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21434395592) (num := 88753536000) (den := 46653986379) (n := 97) (pw := 29791) (s := 30784) H652.down E653.down)))) (qloop_seg (gBB 2) 3 21434395592 88753536000 46653986379 4 99995 33 S657.down (qloop_seg (gBB 2) 3 21434395592 88753536000 46653986379 3 99992 41 S656.down (qloop_seg (gBB 2) 3 21434395592 88753536000 46653986379 16 99976 47 S655.down T654.down))))

private def T659 : PLift (qloop (gBB 2) 3 99976 79 739117089 2573856057600 1352965604991 = true) := ⟨by decide +kernel⟩
private def S660 : PLift (segQ (gBB 2) 3 739117089 2573856057600 1352965604991 21 37 = true) := ⟨by decide +kernel⟩
private def S661 : PLift (segQ (gBB 2) 3 739117089 2573856057600 1352965604991 3 31 = true) := ⟨by decide +kernel⟩
private lemma O662 : gBB 3 31 739117089 2573856057600 1352965604991 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 739117089 2573856057600 1352965604991 3 99997 31 S661.down (qloop_seg (gBB 2) 3 739117089 2573856057600 1352965604991 21 99976 37 S660.down T659.down))

private def C663 : PLift (caseOK 3 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C664 : PLift (caseOK 3 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C665 : PLift (caseOK 3 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C666 : PLift (caseOK 3 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH667 : qsR 3 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O645)
    · exact C646.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O658)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O662)
    · exact C663.down
    · exact C664.down
    · exact C665.down
    · exact C666.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 3 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T668 : PLift (qloop (gBB 1) 2 99964 111 455765888489 4272537600 2194108917 = true) := ⟨by decide +kernel⟩
private def S669 : PLift (segQ (gBB 1) 2 455765888489 4272537600 2194108917 22 67 = true) := ⟨by decide +kernel⟩
private def S670 : PLift (segQ (gBB 1) 2 455765888489 4272537600 2194108917 14 39 = true) := ⟨by decide +kernel⟩
private lemma O671 : gBB 2 39 455765888489 4272537600 2194108917 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 455765888489 4272537600 2194108917 14 99986 39 S670.down (qloop_seg (gBB 1) 2 455765888489 4272537600 2194108917 22 99964 67 S669.down T668.down))

private def H672 : PLift ((gtest 158196326400 81182029929 || gBB 2 39 12317996986 158196326400 81182029929) = true) := ⟨by decide +kernel⟩
private def H673 : PLift ((gtest 5853376512000 3003735107373 || gBB 2 39 332918837 5853376512000 3003735107373) = true) := ⟨by decide +kernel⟩
private def H674 : PLift ((gtest 216575043379200 111138198972801 || gBB 2 39 8997806 216575043379200 111138198972801) = true) := ⟨by decide +kernel⟩
private def H675 : PLift ((gtest 8013276717465600 4112113361993637 || gBB 2 39 243183 8013276717465600 4112113361993637) = true) := ⟨by decide +kernel⟩
private def E676 : PLift (eloop (gBB 2) 3 37 16863337874124 112435200 59300241 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def T677 : PLift (qloop (gBB 2) 3 99980 73 16863337874124 112435200 59300241 = true) := ⟨by decide +kernel⟩
private def S678 : PLift (segQ (gBB 2) 3 16863337874124 112435200 59300241 7 59 = true) := ⟨by decide +kernel⟩
private def S679 : PLift (segQ (gBB 2) 3 16863337874124 112435200 59300241 6 47 = true) := ⟨by decide +kernel⟩
private def S680 : PLift (segQ (gBB 2) 3 16863337874124 112435200 59300241 2 43 = true) := ⟨by decide +kernel⟩
private def S681 : PLift (segQ (gBB 2) 3 16863337874124 112435200 59300241 2 39 = true) := ⟨by decide +kernel⟩
private def S682 : PLift (segQ (gBB 2) 3 16863337874124 112435200 59300241 2 33 = true) := ⟨by decide +kernel⟩
private lemma O683 : gBB 3 33 16863337874124 112435200 59300241 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 16863337874124 112435200 59300241 2 99998 33 S682.down (qloop_seg (gBB 2) 3 16863337874124 112435200 59300241 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 16863337874124) (num := 112435200) (den := 59300241) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 16863337874124) (num := 112435200) (den := 59300241) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 4272537600 2194108917) O671) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 16863337874124) (num := 112435200) (den := 59300241) (n := 98) (pw := 1369) (s := 1407) H672.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 16863337874124) (num := 112435200) (den := 59300241) (n := 97) (pw := 50653) (s := 52060) H673.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 16863337874124) (num := 112435200) (den := 59300241) (n := 96) (pw := 1874161) (s := 1926221) H674.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 16863337874124) (num := 112435200) (den := 59300241) (n := 95) (pw := 69343957) (s := 71270178) H675.down E676.down)))))) (qloop_seg (gBB 2) 3 16863337874124 112435200 59300241 2 99995 39 S681.down (qloop_seg (gBB 2) 3 16863337874124 112435200 59300241 2 99993 43 S680.down (qloop_seg (gBB 2) 3 16863337874124 112435200 59300241 6 99987 47 S679.down (qloop_seg (gBB 2) 3 16863337874124 112435200 59300241 7 99980 59 S678.down T677.down))))))

private def T684 : PLift (qloop (gBB 1) 2 99961 117 14702125435 132582182400 68017376427 = true) := ⟨by decide +kernel⟩
private def S685 : PLift (segQ (gBB 1) 2 14702125435 132582182400 68017376427 29 59 = true) := ⟨by decide +kernel⟩
private def S686 : PLift (segQ (gBB 1) 2 14702125435 132582182400 68017376427 10 39 = true) := ⟨by decide +kernel⟩
private lemma O687 : gBB 2 39 14702125435 132582182400 68017376427 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 14702125435 132582182400 68017376427 10 99990 39 S686.down (qloop_seg (gBB 1) 2 14702125435 132582182400 68017376427 29 99961 59 S685.down T684.down))

private def H688 : PLift ((gtest 4909029753600 2516642927799 || gBB 2 39 397354741 4909029753600 2516642927799) = true) := ⟨by decide +kernel⟩
private def H689 : PLift ((gtest 181637589888000 93115788328563 || gBB 2 39 10739317 181637589888000 93115788328563) = true) := ⟨by decide +kernel⟩
private def H690 : PLift ((gtest 6720594314860800 3445284168156831 || gBB 2 39 290251 6720594314860800 3445284168156831) = true) := ⟨by decide +kernel⟩
private def E691 : PLift (eloop (gBB 2) 3 37 543978641100 3489004800 1838307471 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T692 : PLift (qloop (gBB 2) 3 99979 75 543978641100 3489004800 1838307471 = true) := ⟨by decide +kernel⟩
private def S693 : PLift (segQ (gBB 2) 3 543978641100 3489004800 1838307471 14 47 = true) := ⟨by decide +kernel⟩
private def S694 : PLift (segQ (gBB 2) 3 543978641100 3489004800 1838307471 4 39 = true) := ⟨by decide +kernel⟩
private def S695 : PLift (segQ (gBB 2) 3 543978641100 3489004800 1838307471 2 33 = true) := ⟨by decide +kernel⟩
private lemma O696 : gBB 3 33 543978641100 3489004800 1838307471 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 543978641100 3489004800 1838307471 2 99998 33 S695.down (qloop_seg (gBB 2) 3 543978641100 3489004800 1838307471 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 543978641100) (num := 3489004800) (den := 1838307471) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 543978641100) (num := 3489004800) (den := 1838307471) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 132582182400 68017376427) O687) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 543978641100) (num := 3489004800) (den := 1838307471) (n := 98) (pw := 1369) (s := 1407) H688.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 543978641100) (num := 3489004800) (den := 1838307471) (n := 97) (pw := 50653) (s := 52060) H689.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 543978641100) (num := 3489004800) (den := 1838307471) (n := 96) (pw := 1874161) (s := 1926221) H690.down E691.down))))) (qloop_seg (gBB 2) 3 543978641100 3489004800 1838307471 4 99993 39 S694.down (qloop_seg (gBB 2) 3 543978641100 3489004800 1838307471 14 99979 47 S693.down T692.down))))

private def C697 : PLift (caseOK 3 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C698 : PLift (caseOK 3 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C699 : PLift (caseOK 3 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C700 : PLift (caseOK 3 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C701 : PLift (caseOK 3 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C702 : PLift (caseOK 3 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH703 : qsR 3 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O683)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O696)
    · exact C697.down
    · exact C698.down
    · exact C699.down
    · exact C700.down
    · exact C701.down
    · exact C702.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS704 : PLift (qsR 3 1 2 33 421 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB602.down (qs_cut 425 (qs_split 25 2 423 QS603.down (qs_split 29 1 422 QH667 (qs_split 31 1 421 QH703 QS704.down))) (by decide +kernel))⟩

private def X103 : PLift (boxOK 3 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 249 (by decide +kernel) (by decide +kernel))⟩
private def XB705 : PLift (baseB 3 1 4 = true) := ⟨by decide +kernel⟩
private def QS706 : PLift (qsR 3 1 4 25 2 = true) := ⟨by decide +kernel⟩
private def T707 : PLift (qloop (gBB 0) 1 97062 5931 64920666 30796443648000 15403415500473 = true) := ⟨by decide +kernel⟩
private def S708 : PLift (segQ (gBB 0) 1 64920666 30796443648000 15403415500473 2938 55 = true) := ⟨by decide +kernel⟩
private lemma O709 : gBB 1 55 64920666 30796443648000 15403415500473 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 64920666 30796443648000 15403415500473 2938 97062 55 S708.down T707.down)

private def H710 : PLift ((gtest 1632781817856000 816381021525069 || gBB 1 55 1224918 1632781817856000 816381021525069) = true) := ⟨by decide +kernel⟩
private def H711 : PLift ((gtest 86538006650880000 43268194140828657 || gBB 1 55 23111 86538006650880000 43268194140828657) = true) := ⟨by decide +kernel⟩
private def E712 : PLift (eloop (gBB 1) 2 53 3440795322 570304512000 290630481141 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def T713 : PLift (qloop (gBB 1) 2 99938 157 3440795322 570304512000 290630481141 = true) := ⟨by decide +kernel⟩
private def S714 : PLift (segQ (gBB 1) 2 3440795322 570304512000 290630481141 34 89 = true) := ⟨by decide +kernel⟩
private def S715 : PLift (segQ (gBB 1) 2 3440795322 570304512000 290630481141 17 55 = true) := ⟨by decide +kernel⟩
private def S716 : PLift (segQ (gBB 1) 2 3440795322 570304512000 290630481141 10 33 = true) := ⟨by decide +kernel⟩
private lemma O717 : gBB 2 33 3440795322 570304512000 290630481141 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3440795322 570304512000 290630481141 10 99990 33 S716.down (qloop_seg (gBB 1) 2 3440795322 570304512000 290630481141 1 99989 53 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 3440795322) (num := 570304512000) (den := 290630481141) (q := 53) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 3440795322) (num := 570304512000) (den := 290630481141) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 30796443648000 15403415500473) O709) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 3440795322) (num := 570304512000) (den := 290630481141) (n := 98) (pw := 2809) (s := 2863) H710.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 3440795322) (num := 570304512000) (den := 290630481141) (n := 97) (pw := 148877) (s := 151740) H711.down E712.down)))) (qloop_seg (gBB 1) 2 3440795322 570304512000 290630481141 17 99972 55 S715.down (qloop_seg (gBB 1) 2 3440795322 570304512000 290630481141 34 99938 89 S714.down T713.down))))

private def H718 : PLift ((gtest 17697261888000 9009544915371 || gBB 2 33 110993397 17697261888000 9009544915371) = true) := ⟨by decide +kernel⟩
private def H719 : PLift ((gtest 548632940544000 279295892376501 || gBB 2 33 3580432 548632940544000 279295892376501) = true) := ⟨by decide +kernel⟩
private def H720 : PLift ((gtest 17007638978880000 8658172663671531 || gBB 2 33 115497 17007638978880000 8658172663671531) = true) := ⟨by decide +kernel⟩
private def E721 : PLift (eloop (gBB 2) 3 31 106664654988 17822016000 9375176811 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T722 : PLift (qloop (gBB 1) 2 99958 123 2882828513 677236608000 346881542007 = true) := ⟨by decide +kernel⟩
private def S723 : PLift (segQ (gBB 1) 2 2882828513 677236608000 346881542007 11 101 = true) := ⟨by decide +kernel⟩
private def S724 : PLift (segQ (gBB 1) 2 2882828513 677236608000 346881542007 31 39 = true) := ⟨by decide +kernel⟩
private lemma O725 : gBB 2 39 2882828513 677236608000 346881542007 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2882828513 677236608000 346881542007 31 99969 39 S724.down (qloop_seg (gBB 1) 2 2882828513 677236608000 346881542007 11 99958 101 S723.down T722.down))

private def H726 : PLift ((gtest 25075576512000 12834617054259 || gBB 2 39 77914284 25075576512000 12834617054259) = true) := ⟨by decide +kernel⟩
private def H727 : PLift ((gtest 927814152960000 474880831007583 || gBB 2 39 2105791 927814152960000 474880831007583) = true) := ⟨by decide +kernel⟩
private def H728 : PLift ((gtest 34329141481536000 17570590747280571 || gBB 2 39 56913 34329141481536000 17570590747280571) = true) := ⟨by decide +kernel⟩
private def E729 : PLift (eloop (gBB 2) 3 37 106664654988 17822016000 9375176811 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T730 : PLift (qloop (gBB 2) 3 99977 77 106664654988 17822016000 9375176811 = true) := ⟨by decide +kernel⟩
private def S731 : PLift (segQ (gBB 2) 3 106664654988 17822016000 9375176811 3 71 = true) := ⟨by decide +kernel⟩
private def S732 : PLift (segQ (gBB 2) 3 106664654988 17822016000 9375176811 12 47 = true) := ⟨by decide +kernel⟩
private def S733 : PLift (segQ (gBB 2) 3 106664654988 17822016000 9375176811 4 39 = true) := ⟨by decide +kernel⟩
private def S734 : PLift (segQ (gBB 2) 3 106664654988 17822016000 9375176811 2 33 = true) := ⟨by decide +kernel⟩
private lemma O735 : gBB 3 31 106664654988 17822016000 9375176811 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 106664654988 17822016000 9375176811 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 570304512000 290630481141) O717) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 98) (pw := 961) (s := 993) H718.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 97) (pw := 29791) (s := 30784) H719.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 96) (pw := 923521) (s := 954305) H720.down E721.down))))) (qloop_seg (gBB 2) 3 106664654988 17822016000 9375176811 2 99997 33 S734.down (qloop_seg (gBB 2) 3 106664654988 17822016000 9375176811 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 677236608000 346881542007) O725) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 98) (pw := 1369) (s := 1407) H726.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 97) (pw := 50653) (s := 52060) H727.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 106664654988) (num := 17822016000) (den := 9375176811) (n := 96) (pw := 1874161) (s := 1926221) H728.down E729.down))))) (qloop_seg (gBB 2) 3 106664654988 17822016000 9375176811 4 99992 39 S733.down (qloop_seg (gBB 2) 3 106664654988 17822016000 9375176811 12 99980 47 S732.down (qloop_seg (gBB 2) 3 106664654988 17822016000 9375176811 3 99977 71 S731.down T730.down))))))

private def C736 : PLift (caseOK 3 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def T737 : PLift (qloop (gBB 2) 3 99976 79 126830743 15006137472000 7884523698051 = true) := ⟨by decide +kernel⟩
private def S738 : PLift (segQ (gBB 2) 3 126830743 15006137472000 7884523698051 10 59 = true) := ⟨by decide +kernel⟩
private def S739 : PLift (segQ (gBB 2) 3 126830743 15006137472000 7884523698051 14 31 = true) := ⟨by decide +kernel⟩
private lemma O740 : gBB 3 31 126830743 15006137472000 7884523698051 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 126830743 15006137472000 7884523698051 14 99986 31 S739.down (qloop_seg (gBB 2) 3 126830743 15006137472000 7884523698051 10 99976 59 S738.down T737.down))

private def C741 : PLift (caseOK 3 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C742 : PLift (caseOK 3 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C743 : PLift (caseOK 3 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C744 : PLift (caseOK 3 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C745 : PLift (caseOK 3 1 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH746 : qsR 3 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O735)
    · exact C736.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O740)
    · exact C741.down
    · exact C742.down
    · exact C743.down
    · exact C744.down
    · exact C745.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 3 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS747 : PLift (qsR 3 1 4 31 140 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 3 1 4 = true) := ⟨box_of XB705.down (qs_cut 143 (qs_split 25 2 141 QS706.down (qs_split 29 1 140 QH746 QS747.down)) (by decide +kernel))⟩

private def X105 : PLift (boxOK 3 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def XB748 : PLift (baseB 3 1 6 = true) := ⟨by decide +kernel⟩
private def QS749 : PLift (qsR 3 1 6 25 2 = true) := ⟨by decide +kernel⟩
private def T750 : PLift (qloop (gBB 2) 3 99977 77 631151804 3011928768000 1584404881059 = true) := ⟨by decide +kernel⟩
private def S751 : PLift (segQ (gBB 2) 3 631151804 3011928768000 1584404881059 20 37 = true) := ⟨by decide +kernel⟩
private def S752 : PLift (segQ (gBB 2) 3 631151804 3011928768000 1584404881059 3 31 = true) := ⟨by decide +kernel⟩
private lemma O753 : gBB 3 31 631151804 3011928768000 1584404881059 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 631151804 3011928768000 1584404881059 3 99997 31 S752.down (qloop_seg (gBB 2) 3 631151804 3011928768000 1584404881059 20 99977 37 S751.down T750.down))

private def C754 : PLift (caseOK 3 1 6 29 2 = true) := ⟨by decide +kernel⟩
private def C755 : PLift (caseOK 3 1 6 29 3 = true) := ⟨by decide +kernel⟩
private def C756 : PLift (caseOK 3 1 6 29 4 = true) := ⟨by decide +kernel⟩
private def C757 : PLift (caseOK 3 1 6 29 5 = true) := ⟨by decide +kernel⟩
private def C758 : PLift (caseOK 3 1 6 29 6 = true) := ⟨by decide +kernel⟩
private def C759 : PLift (caseOK 3 1 6 29 7 = true) := ⟨by decide +kernel⟩
private def C760 : PLift (caseOK 3 1 6 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH761 : qsR 3 1 6 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 6 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O753)
    · exact C754.down
    · exact C755.down
    · exact C756.down
    · exact C757.down
    · exact C758.down
    · exact C759.down
    · exact C760.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 3 1 6 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS762 : PLift (qsR 3 1 6 31 39 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 3 1 6 = true) := ⟨box_of XB748.down (qs_cut 42 (qs_split 25 2 40 QS749.down (qs_split 29 1 39 QH761 QS762.down)) (by decide +kernel))⟩

private def X107 : PLift (boxOK 3 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 3 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 3 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 440 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 3 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 258 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 3 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 149 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 3 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 3 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 3 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 3 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 3 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 267 (by decide +kernel) (by decide +kernel))⟩
private def XB763 : PLift (baseB 3 3 2 = true) := ⟨by decide +kernel⟩
private def QS764 : PLift (qsR 3 3 2 25 2 = true) := ⟨by decide +kernel⟩
private def T765 : PLift (qloop (gBB 0) 1 96371 7349 53997066 37036154880000 18519524564541 = true) := ⟨by decide +kernel⟩
private def S766 : PLift (segQ (gBB 0) 1 53997066 37036154880000 18519524564541 524 6301 = true) := ⟨by decide +kernel⟩
private def S767 : PLift (segQ (gBB 0) 1 53997066 37036154880000 18519524564541 3105 91 = true) := ⟨by decide +kernel⟩
private lemma O768 : gBB 1 91 53997066 37036154880000 18519524564541 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 53997066 37036154880000 18519524564541 3105 96895 91 S767.down (qloop_seg (gBB 0) 1 53997066 37036154880000 18519524564541 524 96371 6301 S766.down T765.down))

private def H769 : PLift ((gtest 3296629297152000 1648237686244149 || gBB 1 91 606708 3296629297152000 1648237686244149) = true) := ⟨by decide +kernel⟩
private def E770 : PLift (eloop (gBB 1) 2 89 4805738921 411512832000 208084545669 98 704969 712980 = true) := ⟨by decide +kernel⟩
private def T771 : PLift (qloop (gBB 1) 2 99883 267 4805738921 411512832000 208084545669 = true) := ⟨by decide +kernel⟩
private def S772 : PLift (segQ (gBB 1) 2 4805738921 411512832000 208084545669 44 179 = true) := ⟨by decide +kernel⟩
private def S773 : PLift (segQ (gBB 1) 2 4805738921 411512832000 208084545669 33 113 = true) := ⟨by decide +kernel⟩
private def S774 : PLift (segQ (gBB 1) 2 4805738921 411512832000 208084545669 11 91 = true) := ⟨by decide +kernel⟩
private def S775 : PLift (segQ (gBB 1) 2 4805738921 411512832000 208084545669 28 33 = true) := ⟨by decide +kernel⟩
private lemma O776 : gBB 2 33 4805738921 411512832000 208084545669 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 4805738921 411512832000 208084545669 28 99972 33 S775.down (qloop_seg (gBB 1) 2 4805738921 411512832000 208084545669 1 99971 89 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 4805738921) (num := 411512832000) (den := 208084545669) (q := 89) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 89) (cap := 4805738921) (num := 411512832000) (den := 208084545669) (n := 99) (pw := 89) (s := 90) (rec_ok (a := gtest 37036154880000 18519524564541) O768) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 89) (cap := 4805738921) (num := 411512832000) (den := 208084545669) (n := 98) (pw := 7921) (s := 8011) H769.down E770.down))) (qloop_seg (gBB 1) 2 4805738921 411512832000 208084545669 11 99960 91 S774.down (qloop_seg (gBB 1) 2 4805738921 411512832000 208084545669 33 99927 113 S773.down (qloop_seg (gBB 1) 2 4805738921 411512832000 208084545669 44 99883 179 S772.down T771.down)))))

private def T777 : PLift (qloop (gBB 1) 2 99870 293 155023836 12769757568000 6450620915739 = true) := ⟨by decide +kernel⟩
private def S778 : PLift (segQ (gBB 1) 2 155023836 12769757568000 6450620915739 72 149 = true) := ⟨by decide +kernel⟩
private def S779 : PLift (segQ (gBB 1) 2 155023836 12769757568000 6450620915739 58 33 = true) := ⟨by decide +kernel⟩
private lemma O780 : gBB 2 33 155023836 12769757568000 6450620915739 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 155023836 12769757568000 6450620915739 58 99942 33 S779.down (qloop_seg (gBB 1) 2 155023836 12769757568000 6450620915739 72 99870 149 S778.down T777.down))

private def H781 : PLift ((gtest 395875344384000 199969248387909 || gBB 2 33 5000768 395875344384000 199969248387909) = true) := ⟨by decide +kernel⟩
private def H782 : PLift ((gtest 12272148535680000 6199046700025179 || gBB 2 33 161315 12272148535680000 6199046700025179) = true) := ⟨by decide +kernel⟩
private def E783 : PLift (eloop (gBB 2) 3 31 148977906553 12859776000 6712404699 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T784 : PLift (qloop (gBB 1) 2 99928 183 4026429906 488671488000 248358973863 = true) := ⟨by decide +kernel⟩
private def S785 : PLift (segQ (gBB 1) 2 4026429906 488671488000 248358973863 50 83 = true) := ⟨by decide +kernel⟩
private def S786 : PLift (segQ (gBB 1) 2 4026429906 488671488000 248358973863 22 39 = true) := ⟨by decide +kernel⟩
private lemma O787 : gBB 2 39 4026429906 488671488000 248358973863 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 4026429906 488671488000 248358973863 22 99978 39 S786.down (qloop_seg (gBB 1) 2 4026429906 488671488000 248358973863 50 99928 83 S785.down T784.down))

private def H788 : PLift ((gtest 18093704832000 9189282032931 || gBB 2 39 108822429 18093704832000 9189282032931) = true) := ⟨by decide +kernel⟩
private def H789 : PLift ((gtest 669479938560000 340003435218447 || gBB 2 39 2941146 669479938560000 340003435218447) = true) := ⟨by decide +kernel⟩
private def H790 : PLift ((gtest 24770770586496000 12580127103082539 || gBB 2 39 79490 24770770586496000 12580127103082539) = true) := ⟨by decide +kernel⟩
private def E791 : PLift (eloop (gBB 2) 3 37 148977906553 12859776000 6712404699 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def H792 : PLift ((gtest 617269248000 315483020853 || gBB 2 49 3169742692 617269248000 315483020853) = true) := ⟨by decide +kernel⟩
private def H793 : PLift ((gtest 29024514432000 14827701980091 || gBB 2 49 67441333 29024514432000 14827701980091) = true) := ⟨by decide +kernel⟩
private def H794 : PLift ((gtest 1364165038080000 696901993064277 || gBB 2 49 1434921 1364165038080000 696901993064277) = true) := ⟨by decide +kernel⟩
private def E795 : PLift (eloop (gBB 2) 3 47 148977906553 12859776000 6712404699 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T796 : PLift (qloop (gBB 2) 3 99970 91 148977906553 12859776000 6712404699 = true) := ⟨by decide +kernel⟩
private def S797 : PLift (segQ (gBB 2) 3 148977906553 12859776000 6712404699 12 67 = true) := ⟨by decide +kernel⟩
private def S798 : PLift (segQ (gBB 2) 3 148977906553 12859776000 6712404699 9 49 = true) := ⟨by decide +kernel⟩
private def S799 : PLift (segQ (gBB 2) 3 148977906553 12859776000 6712404699 2 43 = true) := ⟨by decide +kernel⟩
private def S800 : PLift (segQ (gBB 2) 3 148977906553 12859776000 6712404699 2 39 = true) := ⟨by decide +kernel⟩
private def S801 : PLift (segQ (gBB 2) 3 148977906553 12859776000 6712404699 2 33 = true) := ⟨by decide +kernel⟩
private lemma O802 : gBB 3 31 148977906553 12859776000 6712404699 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 411512832000 208084545669) O776) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 12769757568000 6450620915739) O780) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 97) (pw := 29791) (s := 30784) H781.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 96) (pw := 923521) (s := 954305) H782.down E783.down))))) (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 2 99997 33 S801.down (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 488671488000 248358973863) O787) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 98) (pw := 1369) (s := 1407) H788.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 97) (pw := 50653) (s := 52060) H789.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 96) (pw := 1874161) (s := 1926221) H790.down E791.down))))) (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 2 99994 39 S800.down (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 2 99992 43 S799.down (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 1 99991 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 99) (pw := 47) (s := 48) H792.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 98) (pw := 2209) (s := 2257) H793.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 148977906553) (num := 12859776000) (den := 6712404699) (n := 97) (pw := 103823) (s := 106080) H794.down E795.down)))) (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 9 99982 49 S798.down (qloop_seg (gBB 2) 3 148977906553 12859776000 6712404699 12 99970 67 S797.down T796.down))))))))

private def C803 : PLift (caseOK 3 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def T804 : PLift (qloop (gBB 2) 3 99968 95 177143765 10827931392000 5645132351859 = true) := ⟨by decide +kernel⟩
private def S805 : PLift (segQ (gBB 2) 3 177143765 10827931392000 5645132351859 21 53 = true) := ⟨by decide +kernel⟩
private def S806 : PLift (segQ (gBB 2) 3 177143765 10827931392000 5645132351859 11 31 = true) := ⟨by decide +kernel⟩
private lemma O807 : gBB 3 31 177143765 10827931392000 5645132351859 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 177143765 10827931392000 5645132351859 11 99989 31 S806.down (qloop_seg (gBB 2) 3 177143765 10827931392000 5645132351859 21 99968 53 S805.down T804.down))

private def C808 : PLift (caseOK 3 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C809 : PLift (caseOK 3 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C810 : PLift (caseOK 3 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C811 : PLift (caseOK 3 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C812 : PLift (caseOK 3 3 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH813 : qsR 3 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O802)
    · exact C803.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O807)
    · exact C808.down
    · exact C809.down
    · exact C810.down
    · exact C811.down
    · exact C812.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 3 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T814 : PLift (qloop (gBB 1) 2 99939 161 3766660235 521249587200 265487178957 = true) := ⟨by decide +kernel⟩
private def S815 : PLift (segQ (gBB 1) 2 3766660235 521249587200 265487178957 39 83 = true) := ⟨by decide +kernel⟩
private def S816 : PLift (segQ (gBB 1) 2 3766660235 521249587200 265487178957 22 39 = true) := ⟨by decide +kernel⟩
private lemma O817 : gBB 2 39 3766660235 521249587200 265487178957 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3766660235 521249587200 265487178957 22 99978 39 S816.down (qloop_seg (gBB 1) 2 3766660235 521249587200 265487178957 39 99939 83 S815.down T814.down))

private def H818 : PLift ((gtest 19299951820800 9823025621409 || gBB 2 39 101801627 19299951820800 9823025621409) = true) := ⟨by decide +kernel⟩
private def H819 : PLift ((gtest 714111934464000 363451947992133 || gBB 2 39 2751395 714111934464000 363451947992133) = true) := ⟨by decide +kernel⟩
private def H820 : PLift ((gtest 26422155292262400 13447722075708921 || gBB 2 39 74362 26422155292262400 13447722075708921) = true) := ⟨by decide +kernel⟩
private def E821 : PLift (eloop (gBB 2) 3 37 139366428711 13717094400 7175329161 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T822 : PLift (qloop (gBB 2) 3 99973 87 139366428711 13717094400 7175329161 = true) := ⟨by decide +kernel⟩
private def S823 : PLift (segQ (gBB 2) 3 139366428711 13717094400 7175329161 17 53 = true) := ⟨by decide +kernel⟩
private def S824 : PLift (segQ (gBB 2) 3 139366428711 13717094400 7175329161 3 47 = true) := ⟨by decide +kernel⟩
private def S825 : PLift (segQ (gBB 2) 3 139366428711 13717094400 7175329161 2 43 = true) := ⟨by decide +kernel⟩
private def S826 : PLift (segQ (gBB 2) 3 139366428711 13717094400 7175329161 2 39 = true) := ⟨by decide +kernel⟩
private def S827 : PLift (segQ (gBB 2) 3 139366428711 13717094400 7175329161 2 33 = true) := ⟨by decide +kernel⟩
private lemma O828 : gBB 3 33 139366428711 13717094400 7175329161 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 139366428711 13717094400 7175329161 2 99998 33 S827.down (qloop_seg (gBB 2) 3 139366428711 13717094400 7175329161 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 139366428711) (num := 13717094400) (den := 7175329161) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 139366428711) (num := 13717094400) (den := 7175329161) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 521249587200 265487178957) O817) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 139366428711) (num := 13717094400) (den := 7175329161) (n := 98) (pw := 1369) (s := 1407) H818.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 139366428711) (num := 13717094400) (den := 7175329161) (n := 97) (pw := 50653) (s := 52060) H819.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 139366428711) (num := 13717094400) (den := 7175329161) (n := 96) (pw := 1874161) (s := 1926221) H820.down E821.down))))) (qloop_seg (gBB 2) 3 139366428711 13717094400 7175329161 2 99995 39 S826.down (qloop_seg (gBB 2) 3 139366428711 13717094400 7175329161 2 99993 43 S825.down (qloop_seg (gBB 2) 3 139366428711 13717094400 7175329161 3 99990 47 S824.down (qloop_seg (gBB 2) 3 139366428711 13717094400 7175329161 17 99973 53 S823.down T822.down))))))

private def T829 : PLift (qloop (gBB 2) 3 99972 89 4495691248 425658585600 222435203991 = true) := ⟨by decide +kernel⟩
private def S830 : PLift (segQ (gBB 2) 3 4495691248 425658585600 222435203991 15 59 = true) := ⟨by decide +kernel⟩
private def S831 : PLift (segQ (gBB 2) 3 4495691248 425658585600 222435203991 6 47 = true) := ⟨by decide +kernel⟩
private def S832 : PLift (segQ (gBB 2) 3 4495691248 425658585600 222435203991 3 41 = true) := ⟨by decide +kernel⟩
private def S833 : PLift (segQ (gBB 2) 3 4495691248 425658585600 222435203991 4 33 = true) := ⟨by decide +kernel⟩
private lemma O834 : gBB 3 33 4495691248 425658585600 222435203991 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 4495691248 425658585600 222435203991 4 99996 33 S833.down (qloop_seg (gBB 2) 3 4495691248 425658585600 222435203991 3 99993 41 S832.down (qloop_seg (gBB 2) 3 4495691248 425658585600 222435203991 6 99987 47 S831.down (qloop_seg (gBB 2) 3 4495691248 425658585600 222435203991 15 99972 59 S830.down T829.down))))

private def C835 : PLift (caseOK 3 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C836 : PLift (caseOK 3 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C837 : PLift (caseOK 3 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C838 : PLift (caseOK 3 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C839 : PLift (caseOK 3 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C840 : PLift (caseOK 3 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH841 : qsR 3 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O828)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O834)
    · exact C835.down
    · exact C836.down
    · exact C837.down
    · exact C838.down
    · exact C839.down
    · exact C840.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS842 : PLift (qsR 3 3 2 33 150 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB763.down (qs_cut 154 (qs_split 25 2 152 QS764.down (qs_split 29 1 151 QH813 (qs_split 31 1 150 QH841 QS842.down))) (by decide +kernel))⟩

private def X118 : PLift (boxOK 3 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 87 (by decide +kernel) (by decide +kernel))⟩
private def XB843 : PLift (baseB 3 3 4 = true) := ⟨by decide +kernel⟩
private def QS844 : PLift (qsR 3 3 4 25 2 = true) := ⟨by decide +kernel⟩
private def T845 : PLift (qloop (gBB 2) 3 99969 93 881526074 2174285952000 1134396394131 = true) := ⟨by decide +kernel⟩
private def S846 : PLift (segQ (gBB 2) 3 881526074 2174285952000 1134396394131 10 73 = true) := ⟨by decide +kernel⟩
private def S847 : PLift (segQ (gBB 2) 3 881526074 2174285952000 1134396394131 13 47 = true) := ⟨by decide +kernel⟩
private def S848 : PLift (segQ (gBB 2) 3 881526074 2174285952000 1134396394131 5 37 = true) := ⟨by decide +kernel⟩
private def S849 : PLift (segQ (gBB 2) 3 881526074 2174285952000 1134396394131 3 31 = true) := ⟨by decide +kernel⟩
private lemma O850 : gBB 3 31 881526074 2174285952000 1134396394131 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 881526074 2174285952000 1134396394131 3 99997 31 S849.down (qloop_seg (gBB 2) 3 881526074 2174285952000 1134396394131 5 99992 37 S848.down (qloop_seg (gBB 2) 3 881526074 2174285952000 1134396394131 13 99979 47 S847.down (qloop_seg (gBB 2) 3 881526074 2174285952000 1134396394131 10 99969 73 S846.down T845.down))))

private def C851 : PLift (caseOK 3 3 4 29 2 = true) := ⟨by decide +kernel⟩
private def C852 : PLift (caseOK 3 3 4 29 3 = true) := ⟨by decide +kernel⟩
private def C853 : PLift (caseOK 3 3 4 29 4 = true) := ⟨by decide +kernel⟩
private def C854 : PLift (caseOK 3 3 4 29 5 = true) := ⟨by decide +kernel⟩
private def C855 : PLift (caseOK 3 3 4 29 6 = true) := ⟨by decide +kernel⟩
private def C856 : PLift (caseOK 3 3 4 29 7 = true) := ⟨by decide +kernel⟩
private def C857 : PLift (caseOK 3 3 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH858 : qsR 3 3 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 3 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O850)
    · exact C851.down
    · exact C852.down
    · exact C853.down
    · exact C854.down
    · exact C855.down
    · exact C856.down
    · exact C857.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 3 3 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS859 : PLift (qsR 3 3 4 31 43 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 3 3 4 = true) := ⟨box_of XB843.down (qs_cut 46 (qs_split 25 2 44 QS844.down (qs_split 29 1 43 QH858 QS859.down)) (by decide +kernel))⟩

private def X120 : PLift (boxOK 3 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 3 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 3 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 160 (by decide +kernel) (by decide +kernel))⟩
private def XB860 : PLift (baseB 3 4 2 = true) := ⟨by decide +kernel⟩
private def QS861 : PLift (qsR 3 4 2 25 2 = true) := ⟨by decide +kernel⟩
private def T862 : PLift (qloop (gBB 1) 2 99883 267 436885356 4526922240000 2288930002359 = true) := ⟨by decide +kernel⟩
private def S863 : PLift (segQ (gBB 1) 2 436885356 4526922240000 2288930002359 20 227 = true) := ⟨by decide +kernel⟩
private def S864 : PLift (segQ (gBB 1) 2 436885356 4526922240000 2288930002359 60 107 = true) := ⟨by decide +kernel⟩
private def S865 : PLift (segQ (gBB 1) 2 436885356 4526922240000 2288930002359 37 33 = true) := ⟨by decide +kernel⟩
private lemma O866 : gBB 2 33 436885356 4526922240000 2288930002359 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 436885356 4526922240000 2288930002359 37 99963 33 S865.down (qloop_seg (gBB 1) 2 436885356 4526922240000 2288930002359 60 99903 107 S864.down (qloop_seg (gBB 1) 2 436885356 4526922240000 2288930002359 20 99883 227 S863.down T862.down)))

private def H867 : PLift ((gtest 140476055760000 70956830073129 || gBB 2 33 14093076 140476055760000 70956830073129) = true) := ⟨by decide +kernel⟩
private def H868 : PLift ((gtest 4354899194880000 2199661732266999 || gBB 2 33 454615 4354899194880000 2199661732266999) = true) := ⟨by decide +kernel⟩
private def E869 : PLift (eloop (gBB 2) 3 31 13543446050 141466320000 73836451689 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T870 : PLift (qloop (gBB 1) 2 99928 183 366039082 5375720160000 2731948712493 = true) := ⟨by decide +kernel⟩
private def S871 : PLift (segQ (gBB 1) 2 366039082 5375720160000 2731948712493 35 113 = true) := ⟨by decide +kernel⟩
private def S872 : PLift (segQ (gBB 1) 2 366039082 5375720160000 2731948712493 37 39 = true) := ⟨by decide +kernel⟩
private lemma O873 : gBB 2 39 366039082 5375720160000 2731948712493 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 366039082 5375720160000 2731948712493 37 99963 39 S872.down (qloop_seg (gBB 1) 2 366039082 5375720160000 2731948712493 35 99928 113 S871.down T870.down))

private def H874 : PLift ((gtest 199043112240000 101082102362241 || gBB 2 39 9892948 199043112240000 101082102362241) = true) := ⟨by decide +kernel⟩
private def H875 : PLift ((gtest 7364736619200000 3740037787402917 || gBB 2 39 267376 7364736619200000 3740037787402917) = true) := ⟨by decide +kernel⟩
private def E876 : PLift (eloop (gBB 2) 3 37 13543446050 141466320000 73836451689 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def H877 : PLift ((gtest 6790383360000 3470313229383 || gBB 2 49 288158426 6790383360000 3470313229383) = true) := ⟨by decide +kernel⟩
private def H878 : PLift ((gtest 319289484240000 163104721781001 || gBB 2 49 6131030 319289484240000 163104721781001) = true) := ⟨by decide +kernel⟩
private def H879 : PLift ((gtest 15006747225600000 7665921923707047 || gBB 2 49 130447 15006747225600000 7665921923707047) = true) := ⟨by decide +kernel⟩
private def E880 : PLift (eloop (gBB 2) 3 47 13543446050 141466320000 73836451689 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T881 : PLift (qloop (gBB 2) 3 99970 91 13543446050 141466320000 73836451689 = true) := ⟨by decide +kernel⟩
private def S882 : PLift (segQ (gBB 2) 3 13543446050 141466320000 73836451689 10 71 = true) := ⟨by decide +kernel⟩
private def S883 : PLift (segQ (gBB 2) 3 13543446050 141466320000 73836451689 11 49 = true) := ⟨by decide +kernel⟩
private def S884 : PLift (segQ (gBB 2) 3 13543446050 141466320000 73836451689 2 43 = true) := ⟨by decide +kernel⟩
private def S885 : PLift (segQ (gBB 2) 3 13543446050 141466320000 73836451689 2 39 = true) := ⟨by decide +kernel⟩
private def S886 : PLift (segQ (gBB 2) 3 13543446050 141466320000 73836451689 2 33 = true) := ⟨by decide +kernel⟩
private lemma O887 : gBB 3 31 13543446050 141466320000 73836451689 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 4526922240000 2288930002359) O866) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 98) (pw := 961) (s := 993) H867.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 97) (pw := 29791) (s := 30784) H868.down E869.down)))) (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 2 99997 33 S886.down (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 5375720160000 2731948712493) O873) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 98) (pw := 1369) (s := 1407) H874.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 97) (pw := 50653) (s := 52060) H875.down E876.down)))) (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 2 99994 39 S885.down (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 2 99992 43 S884.down (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 1 99991 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 99) (pw := 47) (s := 48) H877.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 98) (pw := 2209) (s := 2257) H878.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 13543446050) (num := 141466320000) (den := 73836451689) (n := 97) (pw := 103823) (s := 106080) H879.down E880.down)))) (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 11 99980 49 S883.down (qloop_seg (gBB 2) 3 13543446050 141466320000 73836451689 10 99970 71 S882.down T881.down))))))))

private def C888 : PLift (caseOK 3 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C889 : PLift (caseOK 3 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C890 : PLift (caseOK 3 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C891 : PLift (caseOK 3 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C892 : PLift (caseOK 3 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C893 : PLift (caseOK 3 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C894 : PLift (caseOK 3 4 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH895 : qsR 3 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O887)
    · exact C888.down
    · exact C889.down
    · exact C890.down
    · exact C891.down
    · exact C892.down
    · exact C893.down
    · exact C894.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 3 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T896 : PLift (qloop (gBB 1) 2 99938 163 342423657 5734101504000 2920358968527 = true) := ⟨by decide +kernel⟩
private def S897 : PLift (segQ (gBB 1) 2 342423657 5734101504000 2920358968527 62 39 = true) := ⟨by decide +kernel⟩
private lemma O898 : gBB 2 39 342423657 5734101504000 2920358968527 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 342423657 5734101504000 2920358968527 62 99938 39 S897.down T896.down)

private def H899 : PLift ((gtest 212312653056000 108053281835499 || gBB 2 39 9254693 212312653056000 108053281835499) = true) := ⟨by decide +kernel⟩
private def H900 : PLift ((gtest 7855719060480000 3997971427913463 || gBB 2 39 250126 7855719060480000 3997971427913463) = true) := ⟨by decide +kernel⟩
private def E901 : PLift (eloop (gBB 2) 3 37 12669675337 150897408000 78928620771 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def T902 : PLift (qloop (gBB 2) 3 99973 87 12669675337 150897408000 78928620771 = true) := ⟨by decide +kernel⟩
private def S903 : PLift (segQ (gBB 2) 3 12669675337 150897408000 78928620771 17 53 = true) := ⟨by decide +kernel⟩
private def S904 : PLift (segQ (gBB 2) 3 12669675337 150897408000 78928620771 3 47 = true) := ⟨by decide +kernel⟩
private def S905 : PLift (segQ (gBB 2) 3 12669675337 150897408000 78928620771 4 39 = true) := ⟨by decide +kernel⟩
private def S906 : PLift (segQ (gBB 2) 3 12669675337 150897408000 78928620771 2 33 = true) := ⟨by decide +kernel⟩
private lemma O907 : gBB 3 33 12669675337 150897408000 78928620771 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 12669675337 150897408000 78928620771 2 99998 33 S906.down (qloop_seg (gBB 2) 3 12669675337 150897408000 78928620771 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 12669675337) (num := 150897408000) (den := 78928620771) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 12669675337) (num := 150897408000) (den := 78928620771) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 5734101504000 2920358968527) O898) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 12669675337) (num := 150897408000) (den := 78928620771) (n := 98) (pw := 1369) (s := 1407) H899.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 12669675337) (num := 150897408000) (den := 78928620771) (n := 97) (pw := 50653) (s := 52060) H900.down E901.down)))) (qloop_seg (gBB 2) 3 12669675337 150897408000 78928620771 4 99993 39 S905.down (qloop_seg (gBB 2) 3 12669675337 150897408000 78928620771 3 99990 47 S904.down (qloop_seg (gBB 2) 3 12669675337 150897408000 78928620771 17 99973 53 S903.down T902.down)))))

private def T908 : PLift (qloop (gBB 2) 3 99972 89 408699204 4682535192000 2446787243901 = true) := ⟨by decide +kernel⟩
private def S909 : PLift (segQ (gBB 2) 3 408699204 4682535192000 2446787243901 18 53 = true) := ⟨by decide +kernel⟩
private def S910 : PLift (segQ (gBB 2) 3 408699204 4682535192000 2446787243901 10 33 = true) := ⟨by decide +kernel⟩
private lemma O911 : gBB 3 33 408699204 4682535192000 2446787243901 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 408699204 4682535192000 2446787243901 10 99990 33 S910.down (qloop_seg (gBB 2) 3 408699204 4682535192000 2446787243901 18 99972 53 S909.down T908.down))

private def C912 : PLift (caseOK 3 4 2 31 3 = true) := ⟨by decide +kernel⟩
private def C913 : PLift (caseOK 3 4 2 31 4 = true) := ⟨by decide +kernel⟩
private def C914 : PLift (caseOK 3 4 2 31 5 = true) := ⟨by decide +kernel⟩
private def C915 : PLift (caseOK 3 4 2 31 6 = true) := ⟨by decide +kernel⟩
private def C916 : PLift (caseOK 3 4 2 31 7 = true) := ⟨by decide +kernel⟩
private def C917 : PLift (caseOK 3 4 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH918 : qsR 3 4 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O907)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O911)
    · exact C912.down
    · exact C913.down
    · exact C914.down
    · exact C915.down
    · exact C916.down
    · exact C917.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 4 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS919 : PLift (qsR 3 4 2 33 86 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 3 4 2 = true) := ⟨box_of XB860.down (qs_cut 90 (qs_split 25 2 88 QS861.down (qs_split 29 1 87 QH895 (qs_split 31 1 86 QH918 QS919.down))) (by decide +kernel))⟩

private def X124 : PLift (boxOK 3 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 3 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 3 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 3 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 94 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 3 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 3 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 3 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 3 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def XB920 : PLift (baseB 3 6 2 = true) := ⟨by decide +kernel⟩
private def QS921 : PLift (qsR 3 6 2 25 3 = true) := ⟨by decide +kernel⟩
private def QS922 : PLift (qsR 3 6 2 31 23 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 3 6 2 = true) := ⟨box_of XB920.down (qs_cut 26 (qs_split 25 3 23 QS921.down QS922.down) (by decide +kernel))⟩

private def X133 : PLift (boxOK 3 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 3 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 3 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 3 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 3 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 3 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 3 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 4 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 483 (by decide +kernel) (by decide +kernel))⟩
private def XB923 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def QS924 : PLift (qsR 4 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def H925 : PLift ((gtest 1275470530560 638011292919 || gBB 1 55 1567370375 1275470530560 638011292919) = true) := ⟨by decide +kernel⟩
private def H926 : PLift ((gtest 67623557944320 33814598524707 || gBB 1 55 29573025 67623557944320 33814598524707) = true) := ⟨by decide +kernel⟩
private def H927 : PLift ((gtest 3584072190873600 1792173721809471 || gBB 1 55 557981 3584072190873600 1792173721809471) = true) := ⟨by decide +kernel⟩
private def H928 : PLift ((gtest 189955849736125440 94985207255901963 || gBB 1 55 10527 189955849736125440 94985207255901963) = true) := ⟨by decide +kernel⟩
private def E929 : PLift (eloop (gBB 1) 2 53 83070629921 23619824640 12037948923 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T930 : PLift (qloop (gBB 1) 2 99938 157 83070629921 23619824640 12037948923 = true) := ⟨by decide +kernel⟩
private def S931 : PLift (segQ (gBB 1) 2 83070629921 23619824640 12037948923 22 113 = true) := ⟨by decide +kernel⟩
private def S932 : PLift (segQ (gBB 1) 2 83070629921 23619824640 12037948923 21 71 = true) := ⟨by decide +kernel⟩
private def S933 : PLift (segQ (gBB 1) 2 83070629921 23619824640 12037948923 8 55 = true) := ⟨by decide +kernel⟩
private def S934 : PLift (segQ (gBB 1) 2 83070629921 23619824640 12037948923 10 33 = true) := ⟨by decide +kernel⟩
private lemma O935 : gBB 2 33 83070629921 23619824640 12037948923 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 83070629921 23619824640 12037948923 10 99990 33 S934.down (qloop_seg (gBB 1) 2 83070629921 23619824640 12037948923 1 99989 53 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 83070629921) (num := 23619824640) (den := 12037948923) (q := 53) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 83070629921) (num := 23619824640) (den := 12037948923) (n := 99) (pw := 53) (s := 54) H925.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 83070629921) (num := 23619824640) (den := 12037948923) (n := 98) (pw := 2809) (s := 2863) H926.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 83070629921) (num := 23619824640) (den := 12037948923) (n := 97) (pw := 148877) (s := 151740) H927.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 83070629921) (num := 23619824640) (den := 12037948923) (n := 96) (pw := 7890481) (s := 8042221) H928.down E929.down))))) (qloop_seg (gBB 1) 2 83070629921 23619824640 12037948923 8 99981 55 S933.down (qloop_seg (gBB 1) 2 83070629921 23619824640 12037948923 21 99960 71 S932.down (qloop_seg (gBB 1) 2 83070629921 23619824640 12037948923 22 99938 113 S931.down T930.down)))))

private def T936 : PLift (qloop (gBB 1) 2 99934 165 2679697739 732952683360 373176416613 = true) := ⟨by decide +kernel⟩
private def S937 : PLift (segQ (gBB 1) 2 2679697739 732952683360 373176416613 46 73 = true) := ⟨by decide +kernel⟩
private def S938 : PLift (segQ (gBB 1) 2 2679697739 732952683360 373176416613 20 33 = true) := ⟨by decide +kernel⟩
private lemma O939 : gBB 2 33 2679697739 732952683360 373176416613 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2679697739 732952683360 373176416613 20 99980 33 S938.down (qloop_seg (gBB 1) 2 2679697739 732952683360 373176416613 46 99934 73 S937.down T936.down))

private def H940 : PLift ((gtest 22722271303680 11568468915003 || gBB 2 33 86441862 22722271303680 11568468915003) = true) := ⟨by decide +kernel⟩
private def H941 : PLift ((gtest 704391148533600 358622536365093 || gBB 2 33 2788447 704391148533600 358622536365093) = true) := ⟨by decide +kernel⟩
private def H942 : PLift ((gtest 21836126342661120 11117298627317883 || gBB 2 33 89949 21836126342661120 11117298627317883) = true) := ⟨by decide +kernel⟩
private def E943 : PLift (eloop (gBB 2) 3 31 2575189527575 738119520 388320933 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T944 : PLift (qloop (gBB 1) 2 99958 123 69599716961 28048541760 14367874521 = true) := ⟨by decide +kernel⟩
private def S945 : PLift (segQ (gBB 1) 2 69599716961 28048541760 14367874521 32 59 = true) := ⟨by decide +kernel⟩
private def S946 : PLift (segQ (gBB 1) 2 69599716961 28048541760 14367874521 10 39 = true) := ⟨by decide +kernel⟩
private lemma O947 : gBB 2 39 69599716961 28048541760 14367874521 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 69599716961 28048541760 14367874521 10 99990 39 S946.down (qloop_seg (gBB 1) 2 69599716961 28048541760 14367874521 32 99958 59 S945.down T944.down))

private def H948 : PLift ((gtest 1038534164640 531611357277 || gBB 2 39 1881073431 1038534164640 531611357277) = true) := ⟨by decide +kernel⟩
private def H949 : PLift ((gtest 38426502211200 19669620219249 || gBB 2 39 50839822 38426502211200 19669620219249) = true) := ⟨by decide +kernel⟩
private def H950 : PLift ((gtest 1421781319933920 727775948112213 || gBB 2 39 1374049 1421781319933920 727775948112213) = true) := ⟨by decide +kernel⟩
private def E951 : PLift (eloop (gBB 2) 3 37 2575189527575 738119520 388320933 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T952 : PLift (qloop (gBB 2) 3 99977 77 2575189527575 738119520 388320933 = true) := ⟨by decide +kernel⟩
private def S953 : PLift (segQ (gBB 2) 3 2575189527575 738119520 388320933 9 59 = true) := ⟨by decide +kernel⟩
private def S954 : PLift (segQ (gBB 2) 3 2575189527575 738119520 388320933 6 47 = true) := ⟨by decide +kernel⟩
private def S955 : PLift (segQ (gBB 2) 3 2575189527575 738119520 388320933 2 43 = true) := ⟨by decide +kernel⟩
private def S956 : PLift (segQ (gBB 2) 3 2575189527575 738119520 388320933 2 39 = true) := ⟨by decide +kernel⟩
private def S957 : PLift (segQ (gBB 2) 3 2575189527575 738119520 388320933 2 33 = true) := ⟨by decide +kernel⟩
private lemma O958 : gBB 3 31 2575189527575 738119520 388320933 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2575189527575 738119520 388320933 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2575189527575) (num := 738119520) (den := 388320933) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 23619824640 12037948923) O935) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 732952683360 373176416613) O939) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 97) (pw := 29791) (s := 30784) H940.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 96) (pw := 923521) (s := 954305) H941.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 95) (pw := 28629151) (s := 29583456) H942.down E943.down)))))) (qloop_seg (gBB 2) 3 2575189527575 738119520 388320933 2 99997 33 S957.down (qloop_seg (gBB 2) 3 2575189527575 738119520 388320933 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2575189527575) (num := 738119520) (den := 388320933) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 28048541760 14367874521) O947) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 98) (pw := 1369) (s := 1407) H948.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 97) (pw := 50653) (s := 52060) H949.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2575189527575) (num := 738119520) (den := 388320933) (n := 96) (pw := 1874161) (s := 1926221) H950.down E951.down))))) (qloop_seg (gBB 2) 3 2575189527575 738119520 388320933 2 99994 39 S956.down (qloop_seg (gBB 2) 3 2575189527575 738119520 388320933 2 99992 43 S955.down (qloop_seg (gBB 2) 3 2575189527575 738119520 388320933 6 99986 47 S954.down (qloop_seg (gBB 2) 3 2575189527575 738119520 388320933 9 99977 59 S953.down T952.down)))))))

private def C959 : PLift (caseOK 4 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def H960 : PLift ((gtest 19887892346880 10123915044243 || gBB 2 33 98776016 19887892346880 10123915044243) = true) := ⟨by decide +kernel⟩
private def H961 : PLift ((gtest 617146159389120 313841366371533 || gBB 2 33 3186323 617146159389120 313841366371533) = true) := ⟨by decide +kernel⟩
private def H962 : PLift ((gtest 19132152437698560 9729082357517523 || gBB 2 33 102784 19132152437698560 9729082357517523) = true) := ⟨by decide +kernel⟩
private def E963 : PLift (eloop (gBB 2) 3 31 3062056513 621496635840 326577904653 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T964 : PLift (qloop (gBB 2) 3 99976 79 3062056513 621496635840 326577904653 = true) := ⟨by decide +kernel⟩
private def S965 : PLift (segQ (gBB 2) 3 3062056513 621496635840 326577904653 18 43 = true) := ⟨by decide +kernel⟩
private def S966 : PLift (segQ (gBB 2) 3 3062056513 621496635840 326577904653 5 33 = true) := ⟨by decide +kernel⟩
private lemma O967 : gBB 3 31 3062056513 621496635840 326577904653 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3062056513 621496635840 326577904653 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3062056513) (num := 621496635840) (den := 326577904653) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3062056513) (num := 621496635840) (den := 326577904653) (n := 99) (pw := 31) (s := 32) H960.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3062056513) (num := 621496635840) (den := 326577904653) (n := 98) (pw := 961) (s := 993) H961.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3062056513) (num := 621496635840) (den := 326577904653) (n := 97) (pw := 29791) (s := 30784) H962.down E963.down)))) (qloop_seg (gBB 2) 3 3062056513 621496635840 326577904653 5 99994 33 S966.down (qloop_seg (gBB 2) 3 3062056513 621496635840 326577904653 18 99976 43 S965.down T964.down)))

private def C968 : PLift (caseOK 4 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C969 : PLift (caseOK 4 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C970 : PLift (caseOK 4 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C971 : PLift (caseOK 4 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C972 : PLift (caseOK 4 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH973 : qsR 4 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O958)
    · exact C959.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O967)
    · exact C968.down
    · exact C969.down
    · exact C970.down
    · exact C971.down
    · exact C972.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 4 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T974 : PLift (qloop (gBB 1) 2 99963 113 65109412641 29918444544 15358762419 = true) := ⟨by decide +kernel⟩
private def S975 : PLift (segQ (gBB 1) 2 65109412641 29918444544 15358762419 21 71 = true) := ⟨by decide +kernel⟩
private def S976 : PLift (segQ (gBB 1) 2 65109412641 29918444544 15358762419 16 39 = true) := ⟨by decide +kernel⟩
private lemma O977 : gBB 2 39 65109412641 29918444544 15358762419 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 65109412641 29918444544 15358762419 16 99984 39 S976.down (qloop_seg (gBB 1) 2 65109412641 29918444544 15358762419 21 99963 71 S975.down T974.down))

private def H978 : PLift ((gtest 1107769775616 568274209503 || gBB 2 39 1759713855 1107769775616 568274209503) = true) := ⟨by decide +kernel⟩
private def H979 : PLift ((gtest 40988269025280 21026145751611 || gBB 2 39 47559833 40988269025280 21026145751611) = true) := ⟨by decide +kernel⟩
private def H980 : PLift ((gtest 1516566741262848 777967392809607 || gBB 2 39 1285400 1516566741262848 777967392809607) = true) := ⟨by decide +kernel⟩
private def E981 : PLift (eloop (gBB 2) 3 37 2409048267732 787327488 415101687 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T982 : PLift (qloop (gBB 2) 3 99979 75 2409048267732 787327488 415101687 = true) := ⟨by decide +kernel⟩
private def S983 : PLift (segQ (gBB 2) 3 2409048267732 787327488 415101687 11 53 = true) := ⟨by decide +kernel⟩
private def S984 : PLift (segQ (gBB 2) 3 2409048267732 787327488 415101687 5 43 = true) := ⟨by decide +kernel⟩
private def S985 : PLift (segQ (gBB 2) 3 2409048267732 787327488 415101687 2 39 = true) := ⟨by decide +kernel⟩
private def S986 : PLift (segQ (gBB 2) 3 2409048267732 787327488 415101687 2 33 = true) := ⟨by decide +kernel⟩
private lemma O987 : gBB 3 33 2409048267732 787327488 415101687 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2409048267732 787327488 415101687 2 99998 33 S986.down (qloop_seg (gBB 2) 3 2409048267732 787327488 415101687 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2409048267732) (num := 787327488) (den := 415101687) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2409048267732) (num := 787327488) (den := 415101687) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 29918444544 15358762419) O977) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2409048267732) (num := 787327488) (den := 415101687) (n := 98) (pw := 1369) (s := 1407) H978.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2409048267732) (num := 787327488) (den := 415101687) (n := 97) (pw := 50653) (s := 52060) H979.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2409048267732) (num := 787327488) (den := 415101687) (n := 96) (pw := 1874161) (s := 1926221) H980.down E981.down))))) (qloop_seg (gBB 2) 3 2409048267732 787327488 415101687 2 99995 39 S985.down (qloop_seg (gBB 2) 3 2409048267732 787327488 415101687 5 99990 43 S984.down (qloop_seg (gBB 2) 3 2409048267732 787327488 415101687 11 99979 53 S983.down T982.down)))))

private def T988 : PLift (qloop (gBB 1) 2 99961 117 2100303633 928406732256 476121634989 = true) := ⟨by decide +kernel⟩
private def S989 : PLift (segQ (gBB 1) 2 2100303633 928406732256 476121634989 8 101 = true) := ⟨by decide +kernel⟩
private def S990 : PLift (segQ (gBB 1) 2 2100303633 928406732256 476121634989 31 39 = true) := ⟨by decide +kernel⟩
private lemma O991 : gBB 2 39 2100303633 928406732256 476121634989 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2100303633 928406732256 476121634989 31 99969 39 S990.down (qloop_seg (gBB 1) 2 2100303633 928406732256 476121634989 8 99961 101 S989.down T988.down))

private def H992 : PLift ((gtest 34375480849584 17616500494593 || gBB 2 39 56764963 34375480849584 17616500494593) = true) := ⟨by decide +kernel⟩
private def H993 : PLift ((gtest 1271917223190720 651810518299941 || gBB 2 39 1534188 1271917223190720 651810518299941) = true) := ⟨by decide +kernel⟩
private def E994 : PLift (eloop (gBB 2) 3 37 77711234442 24431756112 12868152297 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def T995 : PLift (qloop (gBB 2) 3 99979 75 77711234442 24431756112 12868152297 = true) := ⟨by decide +kernel⟩
private def S996 : PLift (segQ (gBB 2) 3 77711234442 24431756112 12868152297 11 53 = true) := ⟨by decide +kernel⟩
private def S997 : PLift (segQ (gBB 2) 3 77711234442 24431756112 12868152297 7 39 = true) := ⟨by decide +kernel⟩
private def S998 : PLift (segQ (gBB 2) 3 77711234442 24431756112 12868152297 2 33 = true) := ⟨by decide +kernel⟩
private lemma O999 : gBB 3 33 77711234442 24431756112 12868152297 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 77711234442 24431756112 12868152297 2 99998 33 S998.down (qloop_seg (gBB 2) 3 77711234442 24431756112 12868152297 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 77711234442) (num := 24431756112) (den := 12868152297) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 77711234442) (num := 24431756112) (den := 12868152297) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 928406732256 476121634989) O991) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 77711234442) (num := 24431756112) (den := 12868152297) (n := 98) (pw := 1369) (s := 1407) H992.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 77711234442) (num := 24431756112) (den := 12868152297) (n := 97) (pw := 50653) (s := 52060) H993.down E994.down)))) (qloop_seg (gBB 2) 3 77711234442 24431756112 12868152297 7 99990 39 S997.down (qloop_seg (gBB 2) 3 77711234442 24431756112 12868152297 11 99979 53 S996.down T995.down))))

private def C1000 : PLift (caseOK 4 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1001 : PLift (caseOK 4 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1002 : PLift (caseOK 4 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1003 : PLift (caseOK 4 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1004 : PLift (caseOK 4 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1005 : PLift (caseOK 4 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1006 : qsR 4 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O987)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O999)
    · exact C1000.down
    · exact C1001.down
    · exact C1002.down
    · exact C1003.down
    · exact C1004.down
    · exact C1005.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 4 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1007 : PLift (qsR 4 1 2 33 280 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB923.down (qs_cut 284 (qs_split 25 2 282 QS924.down (qs_split 29 1 281 QH973 (qs_split 31 1 280 QH1006 QS1007.down))) (by decide +kernel))⟩

private def X142 : PLift (boxOK 4 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 164 (by decide +kernel) (by decide +kernel))⟩
private def XB1008 : PLift (baseB 4 1 4 = true) := ⟨by decide +kernel⟩
private def QS1009 : PLift (qsR 4 1 4 25 2 = true) := ⟨by decide +kernel⟩
private def T1010 : PLift (qloop (gBB 1) 2 99936 161 491542188 3993557345280 2034413367987 = true) := ⟨by decide +kernel⟩
private def S1011 : PLift (segQ (gBB 1) 2 491542188 3993557345280 2034413367987 28 105 = true) := ⟨by decide +kernel⟩
private def S1012 : PLift (segQ (gBB 1) 2 491542188 3993557345280 2034413367987 36 33 = true) := ⟨by decide +kernel⟩
private lemma O1013 : gBB 2 33 491542188 3993557345280 2034413367987 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 491542188 3993557345280 2034413367987 36 99964 33 S1012.down (qloop_seg (gBB 1) 2 491542188 3993557345280 2034413367987 28 99936 105 S1011.down T1010.down))

private def H1014 : PLift ((gtest 123925076370720 63066814407597 || gBB 2 33 15856199 123925076370720 63066814407597) = true) := ⟨by decide +kernel⟩
private def H1015 : PLift ((gtest 3841802166159360 1955071246635507 || gBB 2 33 511490 3841802166159360 1955071246635507) = true) := ⟨by decide +kernel⟩
private def E1016 : PLift (eloop (gBB 2) 3 31 15237807855 124798667040 65626237677 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1017 : PLift (qloop (gBB 2) 3 99977 77 15237807855 124798667040 65626237677 = true) := ⟨by decide +kernel⟩
private def S1018 : PLift (segQ (gBB 2) 3 15237807855 124798667040 65626237677 15 47 = true) := ⟨by decide +kernel⟩
private def S1019 : PLift (segQ (gBB 2) 3 15237807855 124798667040 65626237677 3 41 = true) := ⟨by decide +kernel⟩
private def S1020 : PLift (segQ (gBB 2) 3 15237807855 124798667040 65626237677 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1021 : gBB 3 31 15237807855 124798667040 65626237677 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 15237807855 124798667040 65626237677 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 15237807855) (num := 124798667040) (den := 65626237677) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 15237807855) (num := 124798667040) (den := 65626237677) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 3993557345280 2034413367987) O1013) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 15237807855) (num := 124798667040) (den := 65626237677) (n := 98) (pw := 961) (s := 993) H1014.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 15237807855) (num := 124798667040) (den := 65626237677) (n := 97) (pw := 29791) (s := 30784) H1015.down E1016.down)))) (qloop_seg (gBB 2) 3 15237807855 124798667040 65626237677 4 99995 33 S1020.down (qloop_seg (gBB 2) 3 15237807855 124798667040 65626237677 3 99992 41 S1019.down (qloop_seg (gBB 2) 3 15237807855 124798667040 65626237677 15 99977 47 S1018.down T1017.down))))

private def C1022 : PLift (caseOK 4 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def C1023 : PLift (caseOK 4 1 4 29 3 = true) := ⟨by decide +kernel⟩
private def C1024 : PLift (caseOK 4 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C1025 : PLift (caseOK 4 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C1026 : PLift (caseOK 4 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C1027 : PLift (caseOK 4 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C1028 : PLift (caseOK 4 1 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1029 : qsR 4 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1021)
    · exact C1022.down
    · exact C1023.down
    · exact C1024.down
    · exact C1025.down
    · exact C1026.down
    · exact C1027.down
    · exact C1028.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 4 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1030 : PLift (qsR 4 1 4 31 90 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 4 1 4 = true) := ⟨box_of XB1008.down (qs_cut 93 (qs_split 25 2 91 QS1009.down (qs_split 29 1 90 QH1029 QS1030.down)) (by decide +kernel))⟩

private def X144 : PLift (boxOK 4 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 4 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 4 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 4 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 294 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 4 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 170 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 4 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 96 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 4 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 4 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 4 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 4 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 176 (by decide +kernel) (by decide +kernel))⟩
private def XB1031 : PLift (baseB 4 3 2 = true) := ⟨by decide +kernel⟩
private def QS1032 : PLift (qsR 4 3 2 25 2 = true) := ⟨by decide +kernel⟩
private def T1033 : PLift (qloop (gBB 1) 2 99879 275 686534131 2881618606080 1456591819683 = true) := ⟨by decide +kernel⟩
private def S1034 : PLift (segQ (gBB 1) 2 686534131 2881618606080 1456591819683 74 127 = true) := ⟨by decide +kernel⟩
private def S1035 : PLift (segQ (gBB 1) 2 686534131 2881618606080 1456591819683 47 33 = true) := ⟨by decide +kernel⟩
private lemma O1036 : gBB 2 33 686534131 2881618606080 1456591819683 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 686534131 2881618606080 1456591819683 47 99953 33 S1035.down (qloop_seg (gBB 1) 2 686534131 2881618606080 1456591819683 74 99879 127 S1034.down T1033.down))

private def H1037 : PLift ((gtest 89420227369920 45154346410173 || gBB 2 33 22146262 89420227369920 45154346410173) = true) := ⟨by decide +kernel⟩
private def H1038 : PLift ((gtest 2772117099048960 1399784738715363 || gBB 2 33 714395 2772117099048960 1399784738715363) = true) := ⟨by decide +kernel⟩
private def E1039 : PLift (eloop (gBB 2) 3 31 21282558079 90050581440 46986832893 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1040 : PLift (qloop (gBB 1) 2 99926 187 575204272 3421922094720 1738512817041 = true) := ⟨by decide +kernel⟩
private def S1041 : PLift (segQ (gBB 1) 2 575204272 3421922094720 1738512817041 45 97 = true) := ⟨by decide +kernel⟩
private def S1042 : PLift (segQ (gBB 1) 2 575204272 3421922094720 1738512817041 29 39 = true) := ⟨by decide +kernel⟩
private lemma O1043 : gBB 2 39 575204272 3421922094720 1738512817041 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 575204272 3421922094720 1738512817041 29 99971 39 S1042.down (qloop_seg (gBB 1) 2 575204272 3421922094720 1738512817041 45 99926 97 S1041.down T1040.down))

private def H1044 : PLift ((gtest 126701168086080 64324974230517 || gBB 2 39 15546061 126701168086080 64324974230517) = true) := ⟨by decide +kernel⟩
private def H1045 : PLift ((gtest 4688033269766400 2380024046529129 || gBB 2 39 420163 4688033269766400 2380024046529129) = true) := ⟨by decide +kernel⟩
private def E1046 : PLift (eloop (gBB 2) 3 37 21282558079 90050581440 46986832893 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def H1047 : PLift ((gtest 4322427909120 2208381145971 || gBB 2 49 452820384 4322427909120 2208381145971) = true) := ⟨by decide +kernel⟩
private def H1048 : PLift ((gtest 203244162310080 103793913860637 || gBB 2 49 9634476 203244162310080 103793913860637) = true) := ⟨by decide +kernel⟩
private def H1049 : PLift ((gtest 9552565679155200 4878313951449939 || gBB 2 49 204988 9552565679155200 4878313951449939) = true) := ⟨by decide +kernel⟩
private def E1050 : PLift (eloop (gBB 2) 3 47 21282558079 90050581440 46986832893 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T1051 : PLift (qloop (gBB 2) 3 99969 93 21282558079 90050581440 46986832893 = true) := ⟨by decide +kernel⟩
private def S1052 : PLift (segQ (gBB 2) 3 21282558079 90050581440 46986832893 11 71 = true) := ⟨by decide +kernel⟩
private def S1053 : PLift (segQ (gBB 2) 3 21282558079 90050581440 46986832893 11 49 = true) := ⟨by decide +kernel⟩
private def S1054 : PLift (segQ (gBB 2) 3 21282558079 90050581440 46986832893 2 43 = true) := ⟨by decide +kernel⟩
private def S1055 : PLift (segQ (gBB 2) 3 21282558079 90050581440 46986832893 2 39 = true) := ⟨by decide +kernel⟩
private def S1056 : PLift (segQ (gBB 2) 3 21282558079 90050581440 46986832893 2 33 = true) := ⟨by decide +kernel⟩
private lemma O1057 : gBB 3 31 21282558079 90050581440 46986832893 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 2881618606080 1456591819683) O1036) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 98) (pw := 961) (s := 993) H1037.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 97) (pw := 29791) (s := 30784) H1038.down E1039.down)))) (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 2 99997 33 S1056.down (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 3421922094720 1738512817041) O1043) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 98) (pw := 1369) (s := 1407) H1044.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 97) (pw := 50653) (s := 52060) H1045.down E1046.down)))) (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 2 99994 39 S1055.down (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 2 99992 43 S1054.down (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 1 99991 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 99) (pw := 47) (s := 48) H1047.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 98) (pw := 2209) (s := 2257) H1048.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 21282558079) (num := 90050581440) (den := 46986832893) (n := 97) (pw := 103823) (s := 106080) H1049.down E1050.down)))) (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 11 99980 49 S1053.down (qloop_seg (gBB 2) 3 21282558079 90050581440 46986832893 11 99969 71 S1052.down T1051.down))))))))

private def C1058 : PLift (caseOK 4 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1059 : PLift (caseOK 4 3 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1060 : PLift (caseOK 4 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1061 : PLift (caseOK 4 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1062 : PLift (caseOK 4 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1063 : PLift (caseOK 4 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C1064 : PLift (caseOK 4 3 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1065 : qsR 4 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1057)
    · exact C1058.down
    · exact C1059.down
    · exact C1060.down
    · exact C1061.down
    · exact C1062.down
    · exact C1063.down
    · exact C1064.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 4 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1066 : PLift (qloop (gBB 1) 2 99937 165 538094319 3650050234368 1858410252699 = true) := ⟨by decide +kernel⟩
private def S1067 : PLift (segQ (gBB 1) 2 538094319 3650050234368 1858410252699 32 101 = true) := ⟨by decide +kernel⟩
private def S1068 : PLift (segQ (gBB 1) 2 538094319 3650050234368 1858410252699 31 39 = true) := ⟨by decide +kernel⟩
private lemma O1069 : gBB 2 39 538094319 3650050234368 1858410252699 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 538094319 3650050234368 1858410252699 31 99969 39 S1068.down (qloop_seg (gBB 1) 2 538094319 3650050234368 1858410252699 32 99937 101 S1067.down T1066.down))

private def H1070 : PLift ((gtest 135147912625152 68761179349863 || gBB 2 39 14543089 135147912625152 68761179349863) = true) := ⟨by decide +kernel⟩
private def H1071 : PLift ((gtest 5000568821084160 2544163635944931 || gBB 2 39 393056 5000568821084160 2544163635944931) = true) := ⟨by decide +kernel⟩
private def E1072 : PLift (eloop (gBB 2) 3 37 19909489815 96053953536 50227304127 97 1874161 1926221 = true) := ⟨by decide +kernel⟩
private def T1073 : PLift (qloop (gBB 2) 3 99973 87 19909489815 96053953536 50227304127 = true) := ⟨by decide +kernel⟩
private def S1074 : PLift (segQ (gBB 2) 3 19909489815 96053953536 50227304127 17 53 = true) := ⟨by decide +kernel⟩
private def S1075 : PLift (segQ (gBB 2) 3 19909489815 96053953536 50227304127 3 47 = true) := ⟨by decide +kernel⟩
private def S1076 : PLift (segQ (gBB 2) 3 19909489815 96053953536 50227304127 2 43 = true) := ⟨by decide +kernel⟩
private def S1077 : PLift (segQ (gBB 2) 3 19909489815 96053953536 50227304127 2 39 = true) := ⟨by decide +kernel⟩
private def S1078 : PLift (segQ (gBB 2) 3 19909489815 96053953536 50227304127 2 33 = true) := ⟨by decide +kernel⟩
private lemma O1079 : gBB 3 33 19909489815 96053953536 50227304127 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 19909489815 96053953536 50227304127 2 99998 33 S1078.down (qloop_seg (gBB 2) 3 19909489815 96053953536 50227304127 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 19909489815) (num := 96053953536) (den := 50227304127) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 19909489815) (num := 96053953536) (den := 50227304127) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 3650050234368 1858410252699) O1069) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 19909489815) (num := 96053953536) (den := 50227304127) (n := 98) (pw := 1369) (s := 1407) H1070.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 19909489815) (num := 96053953536) (den := 50227304127) (n := 97) (pw := 50653) (s := 52060) H1071.down E1072.down)))) (qloop_seg (gBB 2) 3 19909489815 96053953536 50227304127 2 99995 39 S1077.down (qloop_seg (gBB 2) 3 19909489815 96053953536 50227304127 2 99993 43 S1076.down (qloop_seg (gBB 2) 3 19909489815 96053953536 50227304127 3 99990 47 S1075.down (qloop_seg (gBB 2) 3 19909489815 96053953536 50227304127 17 99973 53 S1074.down T1073.down))))))

private def T1080 : PLift (qloop (gBB 2) 3 99972 89 642241606 2980674245664 1557046427937 = true) := ⟨by decide +kernel⟩
private def S1081 : PLift (segQ (gBB 2) 3 642241606 2980674245664 1557046427937 21 47 = true) := ⟨by decide +kernel⟩
private def S1082 : PLift (segQ (gBB 2) 3 642241606 2980674245664 1557046427937 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1083 : gBB 3 33 642241606 2980674245664 1557046427937 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 642241606 2980674245664 1557046427937 7 99993 33 S1082.down (qloop_seg (gBB 2) 3 642241606 2980674245664 1557046427937 21 99972 47 S1081.down T1080.down))

private def C1084 : PLift (caseOK 4 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1085 : PLift (caseOK 4 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1086 : PLift (caseOK 4 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1087 : PLift (caseOK 4 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1088 : PLift (caseOK 4 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1089 : PLift (caseOK 4 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1090 : qsR 4 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1079)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O1083)
    · exact C1084.down
    · exact C1085.down
    · exact C1086.down
    · exact C1087.down
    · exact C1088.down
    · exact C1089.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 4 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1091 : PLift (qsR 4 3 2 33 96 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 4 3 2 = true) := ⟨box_of XB1031.down (qs_cut 100 (qs_split 25 2 98 QS1032.down (qs_split 29 1 97 QH1065 (qs_split 31 1 96 QH1090 QS1091.down))) (by decide +kernel))⟩

private def X155 : PLift (boxOK 4 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def XB1092 : PLift (baseB 4 3 4 = true) := ⟨by decide +kernel⟩
private def QS1093 : PLift (qsR 4 3 4 25 2 = true) := ⟨by decide +kernel⟩
private def T1094 : PLift (qloop (gBB 2) 3 99969 93 125932296 15225437378880 7940774758917 = true) := ⟨by decide +kernel⟩
private def S1095 : PLift (segQ (gBB 2) 3 125932296 15225437378880 7940774758917 13 67 = true) := ⟨by decide +kernel⟩
private def S1096 : PLift (segQ (gBB 2) 3 125932296 15225437378880 7940774758917 18 31 = true) := ⟨by decide +kernel⟩
private lemma O1097 : gBB 3 31 125932296 15225437378880 7940774758917 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 125932296 15225437378880 7940774758917 18 99982 31 S1096.down (qloop_seg (gBB 2) 3 125932296 15225437378880 7940774758917 13 99969 67 S1095.down T1094.down))

private def C1098 : PLift (caseOK 4 3 4 29 2 = true) := ⟨by decide +kernel⟩
private def C1099 : PLift (caseOK 4 3 4 29 3 = true) := ⟨by decide +kernel⟩
private def C1100 : PLift (caseOK 4 3 4 29 4 = true) := ⟨by decide +kernel⟩
private def C1101 : PLift (caseOK 4 3 4 29 5 = true) := ⟨by decide +kernel⟩
private def C1102 : PLift (caseOK 4 3 4 29 6 = true) := ⟨by decide +kernel⟩
private def C1103 : PLift (caseOK 4 3 4 29 7 = true) := ⟨by decide +kernel⟩
private def C1104 : PLift (caseOK 4 3 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1105 : qsR 4 3 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 3 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1097)
    · exact C1098.down
    · exact C1099.down
    · exact C1100.down
    · exact C1101.down
    · exact C1102.down
    · exact C1103.down
    · exact C1104.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 4 3 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1106 : PLift (qsR 4 3 4 31 24 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 4 3 4 = true) := ⟨box_of XB1092.down (qs_cut 27 (qs_split 25 2 25 QS1093.down (qs_split 29 1 24 QH1105 QS1106.down)) (by decide +kernel))⟩

private def X157 : PLift (boxOK 4 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 4 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 4 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 104 (by decide +kernel) (by decide +kernel))⟩
private def XB1107 : PLift (baseB 4 4 2 = true) := ⟨by decide +kernel⟩
private def QS1108 : PLift (qsR 4 4 2 25 2 = true) := ⟨by decide +kernel⟩
private def T1109 : PLift (qloop (gBB 1) 2 99878 277 62412193 31699772985600 16022510016513 = true) := ⟨by decide +kernel⟩
private def S1110 : PLift (segQ (gBB 1) 2 62412193 31699772985600 16022510016513 43 191 = true) := ⟨by decide +kernel⟩
private def S1111 : PLift (segQ (gBB 1) 2 62412193 31699772985600 16022510016513 79 33 = true) := ⟨by decide +kernel⟩
private lemma O1112 : gBB 2 33 62412193 31699772985600 16022510016513 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 62412193 31699772985600 16022510016513 79 99921 33 S1111.down (qloop_seg (gBB 1) 2 62412193 31699772985600 16022510016513 43 99878 191 S1110.down T1109.down))

private def H1113 : PLift ((gtest 983683580459400 496697810511903 || gBB 2 33 2013296 983683580459400 496697810511903) = true) := ⟨by decide +kernel⟩
private def H1114 : PLift ((gtest 30495181612147200 15397632125868993 || gBB 2 33 64945 30495181612147200 15397632125868993) = true) := ⟨by decide +kernel⟩
private def E1115 : PLift (eloop (gBB 2) 3 31 1934778007 990617905800 516855161823 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1116 : PLift (qloop (gBB 2) 3 99969 93 1934778007 990617905800 516855161823 = true) := ⟨by decide +kernel⟩
private def S1117 : PLift (segQ (gBB 2) 3 1934778007 990617905800 516855161823 17 59 = true) := ⟨by decide +kernel⟩
private def S1118 : PLift (segQ (gBB 2) 3 1934778007 990617905800 516855161823 8 43 = true) := ⟨by decide +kernel⟩
private def S1119 : PLift (segQ (gBB 2) 3 1934778007 990617905800 516855161823 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1120 : gBB 3 31 1934778007 990617905800 516855161823 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1934778007 990617905800 516855161823 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1934778007) (num := 990617905800) (den := 516855161823) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1934778007) (num := 990617905800) (den := 516855161823) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 31699772985600 16022510016513) O1112) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1934778007) (num := 990617905800) (den := 516855161823) (n := 98) (pw := 961) (s := 993) H1113.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1934778007) (num := 990617905800) (den := 516855161823) (n := 97) (pw := 29791) (s := 30784) H1114.down E1115.down)))) (qloop_seg (gBB 2) 3 1934778007 990617905800 516855161823 5 99994 33 S1119.down (qloop_seg (gBB 2) 3 1934778007 990617905800 516855161823 8 99986 43 S1118.down (qloop_seg (gBB 2) 3 1934778007 990617905800 516855161823 17 99969 59 S1117.down T1116.down))))

private def C1121 : PLift (caseOK 4 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1122 : PLift (caseOK 4 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1123 : PLift (caseOK 4 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1124 : PLift (caseOK 4 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1125 : PLift (caseOK 4 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1126 : PLift (caseOK 4 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C1127 : PLift (caseOK 4 4 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1128 : qsR 4 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1120)
    · exact C1121.down
    · exact C1122.down
    · exact C1123.down
    · exact C1124.down
    · exact C1125.down
    · exact C1126.down
    · exact C1127.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 4 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1129 : PLift (qloop (gBB 2) 3 99973 87 1809953619 1056659099520 552500345397 = true) := ⟨by decide +kernel⟩
private def S1130 : PLift (segQ (gBB 2) 3 1809953619 1056659099520 552500345397 20 47 = true) := ⟨by decide +kernel⟩
private def S1131 : PLift (segQ (gBB 2) 3 1809953619 1056659099520 552500345397 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1132 : gBB 3 33 1809953619 1056659099520 552500345397 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1809953619 1056659099520 552500345397 7 99993 33 S1131.down (qloop_seg (gBB 2) 3 1809953619 1056659099520 552500345397 20 99973 47 S1130.down T1129.down))

private def C1133 : PLift (caseOK 4 4 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1134 : PLift (caseOK 4 4 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1135 : PLift (caseOK 4 4 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1136 : PLift (caseOK 4 4 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1137 : PLift (caseOK 4 4 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1138 : PLift (caseOK 4 4 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1139 : PLift (caseOK 4 4 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1140 : qsR 4 4 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 4 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1132)
    · exact C1133.down
    · exact C1134.down
    · exact C1135.down
    · exact C1136.down
    · exact C1137.down
    · exact C1138.down
    · exact C1139.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 4 4 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1141 : PLift (qsR 4 4 2 33 53 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 4 4 2 = true) := ⟨box_of XB1107.down (qs_cut 57 (qs_split 25 2 55 QS1108.down (qs_split 29 1 54 QH1128 (qs_split 31 1 53 QH1140 QS1141.down))) (by decide +kernel))⟩

private def X161 : PLift (boxOK 4 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 4 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 4 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 4 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 4 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 4 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 4 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 4 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 4 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 4 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 4 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 4 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 4 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 5 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 323 (by decide +kernel) (by decide +kernel))⟩
private def XB1142 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS1143 : PLift (qsR 5 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def T1144 : PLift (qloop (gBB 0) 1 97408 5239 223910053 8928749076480 4466079050433 = true) := ⟨by decide +kernel⟩
private def S1145 : PLift (segQ (gBB 0) 1 223910053 8928749076480 4466079050433 2592 55 = true) := ⟨by decide +kernel⟩
private lemma O1146 : gBB 1 55 223910053 8928749076480 4466079050433 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 223910053 8928749076480 4466079050433 2592 97408 55 S1145.down T1144.down)

private def H1147 : PLift ((gtest 473389048258560 236702189672949 || gBB 1 55 4224717 473389048258560 236702189672949) = true) := ⟨by decide +kernel⟩
private def H1148 : PLift ((gtest 25089784904908800 12545216052666297 || gBB 1 55 79711 25089784904908800 12545216052666297) = true) := ⟨by decide +kernel⟩
private def E1149 : PLift (eloop (gBB 1) 2 53 11867232845 165347205120 84265642461 97 7890481 8042221 = true) := ⟨by decide +kernel⟩
private def T1150 : PLift (qloop (gBB 1) 2 99938 157 11867232845 165347205120 84265642461 = true) := ⟨by decide +kernel⟩
private def S1151 : PLift (segQ (gBB 1) 2 11867232845 165347205120 84265642461 39 79 = true) := ⟨by decide +kernel⟩
private def S1152 : PLift (segQ (gBB 1) 2 11867232845 165347205120 84265642461 12 55 = true) := ⟨by decide +kernel⟩
private def S1153 : PLift (segQ (gBB 1) 2 11867232845 165347205120 84265642461 10 33 = true) := ⟨by decide +kernel⟩
private lemma O1154 : gBB 2 33 11867232845 165347205120 84265642461 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 11867232845 165347205120 84265642461 10 99990 33 S1153.down (qloop_seg (gBB 1) 2 11867232845 165347205120 84265642461 1 99989 53 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 11867232845) (num := 165347205120) (den := 84265642461) (q := 53) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 11867232845) (num := 165347205120) (den := 84265642461) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 8928749076480 4466079050433) O1146) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 11867232845) (num := 165347205120) (den := 84265642461) (n := 98) (pw := 2809) (s := 2863) H1147.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 53) (cap := 11867232845) (num := 165347205120) (den := 84265642461) (n := 97) (pw := 148877) (s := 151740) H1148.down E1149.down)))) (qloop_seg (gBB 1) 2 11867232845 165347205120 84265642461 12 99977 55 S1152.down (qloop_seg (gBB 1) 2 11867232845 165347205120 84265642461 39 99938 79 S1151.down T1150.down))))

private def T1155 : PLift (qloop (gBB 1) 2 99934 165 382813962 5130930458880 2612234916291 = true) := ⟨by decide +kernel⟩
private def S1156 : PLift (segQ (gBB 1) 2 382813962 5130930458880 2612234916291 34 97 = true) := ⟨by decide +kernel⟩
private def S1157 : PLift (segQ (gBB 1) 2 382813962 5130930458880 2612234916291 32 33 = true) := ⟨by decide +kernel⟩
private lemma O1158 : gBB 2 33 382813962 5130930458880 2612234916291 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 382813962 5130930458880 2612234916291 32 99968 33 S1157.down (qloop_seg (gBB 1) 2 382813962 5130930458880 2612234916291 34 99934 97 S1156.down T1155.down))

private def H1159 : PLift ((gtest 159064011325440 80979282405021 || gBB 2 33 12348837 159064011325440 80979282405021) = true) := ⟨by decide +kernel⟩
private def H1160 : PLift ((gtest 4930989518188800 2510357754555651 || gBB 2 33 398349 4930989518188800 2510357754555651) = true) := ⟨by decide +kernel⟩
private def E1161 : PLift (eloop (gBB 2) 3 31 367884218225 5167100160 2718246531 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def H1162 : PLift ((gtest 196349806080 100575121647 || gBB 2 39 9942816708 196349806080 100575121647) = true) := ⟨by decide +kernel⟩
private def H1163 : PLift ((gtest 7270109925120 3721279500939 || gBB 2 39 268724775 7270109925120 3721279500939) = true) := ⟨by decide +kernel⟩
private def H1164 : PLift ((gtest 268999234329600 137687341534743 || gBB 2 39 7262831 268999234329600 137687341534743) = true) := ⟨by decide +kernel⟩
private def H1165 : PLift ((gtest 9952976837295360 5094431636785491 || gBB 2 39 196292 9952976837295360 5094431636785491) = true) := ⟨by decide +kernel⟩
private def E1166 : PLift (eloop (gBB 2) 3 37 367884218225 5167100160 2718246531 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T1167 : PLift (qloop (gBB 2) 3 99977 77 367884218225 5167100160 2718246531 = true) := ⟨by decide +kernel⟩
private def S1168 : PLift (segQ (gBB 2) 3 367884218225 5167100160 2718246531 9 59 = true) := ⟨by decide +kernel⟩
private def S1169 : PLift (segQ (gBB 2) 3 367884218225 5167100160 2718246531 6 47 = true) := ⟨by decide +kernel⟩
private def S1170 : PLift (segQ (gBB 2) 3 367884218225 5167100160 2718246531 4 39 = true) := ⟨by decide +kernel⟩
private def S1171 : PLift (segQ (gBB 2) 3 367884218225 5167100160 2718246531 2 33 = true) := ⟨by decide +kernel⟩
private lemma O1172 : gBB 3 31 367884218225 5167100160 2718246531 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 367884218225 5167100160 2718246531 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 165347205120 84265642461) O1154) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 5130930458880 2612234916291) O1158) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 97) (pw := 29791) (s := 30784) H1159.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 96) (pw := 923521) (s := 954305) H1160.down E1161.down))))) (qloop_seg (gBB 2) 3 367884218225 5167100160 2718246531 2 99997 33 S1171.down (qloop_seg (gBB 2) 3 367884218225 5167100160 2718246531 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 99) (pw := 37) (s := 38) H1162.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 98) (pw := 1369) (s := 1407) H1163.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 97) (pw := 50653) (s := 52060) H1164.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 367884218225) (num := 5167100160) (den := 2718246531) (n := 96) (pw := 1874161) (s := 1926221) H1165.down E1166.down))))) (qloop_seg (gBB 2) 3 367884218225 5167100160 2718246531 4 99992 39 S1170.down (qloop_seg (gBB 2) 3 367884218225 5167100160 2718246531 6 99986 47 S1169.down (qloop_seg (gBB 2) 3 367884218225 5167100160 2718246531 9 99977 59 S1168.down T1167.down))))))

private def C1173 : PLift (caseOK 5 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def T1174 : PLift (qloop (gBB 2) 3 99976 79 437436644 4350698334720 2286045332571 = true) := ⟨by decide +kernel⟩
private def S1175 : PLift (segQ (gBB 2) 3 437436644 4350698334720 2286045332571 21 37 = true) := ⟨by decide +kernel⟩
private def S1176 : PLift (segQ (gBB 2) 3 437436644 4350698334720 2286045332571 3 31 = true) := ⟨by decide +kernel⟩
private lemma O1177 : gBB 3 31 437436644 4350698334720 2286045332571 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 437436644 4350698334720 2286045332571 3 99997 31 S1176.down (qloop_seg (gBB 2) 3 437436644 4350698334720 2286045332571 21 99976 37 S1175.down T1174.down))

private def C1178 : PLift (caseOK 5 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1179 : PLift (caseOK 5 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1180 : PLift (caseOK 5 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1181 : PLift (caseOK 5 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C1182 : PLift (caseOK 5 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1183 : qsR 5 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1172)
    · exact C1173.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O1177)
    · exact C1178.down
    · exact C1179.down
    · exact C1180.down
    · exact C1181.down
    · exact C1182.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 5 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H1184 : PLift ((gtest 209439793152 107511336933 || gBB 2 39 9301344663 209439793152 107511336933) = true) := ⟨by decide +kernel⟩
private def H1185 : PLift ((gtest 7754783920128 3977919466521 || gBB 2 39 251387693 7754783920128 3977919466521) = true) := ⟨by decide +kernel⟩
private def H1186 : PLift ((gtest 286932516618240 147183020261277 || gBB 2 39 6794261 286932516618240 147183020261277) = true) := ⟨by decide +kernel⟩
private def H1187 : PLift ((gtest 10616508626448384 5445771749667249 || gBB 2 39 183628 10616508626448384 5445771749667249) = true) := ⟨by decide +kernel⟩
private def E1188 : PLift (eloop (gBB 2) 3 37 344149752533 5511573504 2905711809 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T1189 : PLift (qloop (gBB 2) 3 99979 75 344149752533 5511573504 2905711809 = true) := ⟨by decide +kernel⟩
private def S1190 : PLift (segQ (gBB 2) 3 344149752533 5511573504 2905711809 11 53 = true) := ⟨by decide +kernel⟩
private def S1191 : PLift (segQ (gBB 2) 3 344149752533 5511573504 2905711809 7 39 = true) := ⟨by decide +kernel⟩
private def S1192 : PLift (segQ (gBB 2) 3 344149752533 5511573504 2905711809 2 33 = true) := ⟨by decide +kernel⟩
private lemma O1193 : gBB 3 33 344149752533 5511573504 2905711809 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 344149752533 5511573504 2905711809 2 99998 33 S1192.down (qloop_seg (gBB 2) 3 344149752533 5511573504 2905711809 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 344149752533) (num := 5511573504) (den := 2905711809) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 344149752533) (num := 5511573504) (den := 2905711809) (n := 99) (pw := 37) (s := 38) H1184.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 344149752533) (num := 5511573504) (den := 2905711809) (n := 98) (pw := 1369) (s := 1407) H1185.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 344149752533) (num := 5511573504) (den := 2905711809) (n := 97) (pw := 50653) (s := 52060) H1186.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 344149752533) (num := 5511573504) (den := 2905711809) (n := 96) (pw := 1874161) (s := 1926221) H1187.down E1188.down))))) (qloop_seg (gBB 2) 3 344149752533 5511573504 2905711809 7 99990 39 S1191.down (qloop_seg (gBB 2) 3 344149752533 5511573504 2905711809 11 99979 53 S1190.down T1189.down))))

private def T1194 : PLift (qloop (gBB 2) 3 99979 75 11101604920 171031015296 90077066079 = true) := ⟨by decide +kernel⟩
private def S1195 : PLift (segQ (gBB 2) 3 11101604920 171031015296 90077066079 14 47 = true) := ⟨by decide +kernel⟩
private def S1196 : PLift (segQ (gBB 2) 3 11101604920 171031015296 90077066079 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1197 : gBB 3 33 11101604920 171031015296 90077066079 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 11101604920 171031015296 90077066079 7 99993 33 S1196.down (qloop_seg (gBB 2) 3 11101604920 171031015296 90077066079 14 99979 47 S1195.down T1194.down))

private def C1198 : PLift (caseOK 5 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1199 : PLift (caseOK 5 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1200 : PLift (caseOK 5 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1201 : PLift (caseOK 5 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1202 : PLift (caseOK 5 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1203 : PLift (caseOK 5 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1204 : qsR 5 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1193)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O1197)
    · exact C1198.down
    · exact C1199.down
    · exact C1200.down
    · exact C1201.down
    · exact C1202.down
    · exact C1203.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 5 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1205 : PLift (qsR 5 1 2 33 184 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB1142.down (qs_cut 188 (qs_split 25 2 186 QS1143.down (qs_split 29 1 185 QH1183 (qs_split 31 1 184 QH1204 QS1205.down))) (by decide +kernel))⟩

private def X176 : PLift (boxOK 5 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 107 (by decide +kernel) (by decide +kernel))⟩
private def XB1206 : PLift (baseB 5 1 4 = true) := ⟨by decide +kernel⟩
private def QS1207 : PLift (qsR 5 1 4 25 2 = true) := ⟨by decide +kernel⟩
private def T1208 : PLift (qloop (gBB 2) 3 99977 77 2176829693 873635224320 459383663739 = true) := ⟨by decide +kernel⟩
private def S1209 : PLift (segQ (gBB 2) 3 2176829693 873635224320 459383663739 15 47 = true) := ⟨by decide +kernel⟩
private def S1210 : PLift (segQ (gBB 2) 3 2176829693 873635224320 459383663739 5 37 = true) := ⟨by decide +kernel⟩
private def S1211 : PLift (segQ (gBB 2) 3 2176829693 873635224320 459383663739 3 31 = true) := ⟨by decide +kernel⟩
private lemma O1212 : gBB 3 31 2176829693 873635224320 459383663739 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2176829693 873635224320 459383663739 3 99997 31 S1211.down (qloop_seg (gBB 2) 3 2176829693 873635224320 459383663739 5 99992 37 S1210.down (qloop_seg (gBB 2) 3 2176829693 873635224320 459383663739 15 99977 47 S1209.down T1208.down)))

private def C1213 : PLift (caseOK 5 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def C1214 : PLift (caseOK 5 1 4 29 3 = true) := ⟨by decide +kernel⟩
private def C1215 : PLift (caseOK 5 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C1216 : PLift (caseOK 5 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C1217 : PLift (caseOK 5 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C1218 : PLift (caseOK 5 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C1219 : PLift (caseOK 5 1 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1220 : qsR 5 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1212)
    · exact C1213.down
    · exact C1214.down
    · exact C1215.down
    · exact C1216.down
    · exact C1217.down
    · exact C1218.down
    · exact C1219.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 5 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1221 : PLift (qsR 5 1 4 31 55 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 5 1 4 = true) := ⟨box_of XB1206.down (qs_cut 58 (qs_split 25 2 56 QS1207.down (qs_split 29 1 55 QH1220 QS1221.down)) (by decide +kernel))⟩

private def X178 : PLift (boxOK 5 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 5 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 5 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 5 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 195 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 5 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 111 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 5 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 5 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 5 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 5 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 5 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 115 (by decide +kernel) (by decide +kernel))⟩
private def XB1222 : PLift (baseB 5 3 2 = true) := ⟨by decide +kernel⟩
private def QS1223 : PLift (qsR 5 3 2 25 2 = true) := ⟨by decide +kernel⟩
private def T1224 : PLift (qloop (gBB 1) 2 99878 277 98076304 20172359024640 10196142737781 = true) := ⟨by decide +kernel⟩
private def S1225 : PLift (segQ (gBB 1) 2 98076304 20172359024640 10196142737781 57 163 = true) := ⟨by decide +kernel⟩
private def S1226 : PLift (segQ (gBB 1) 2 98076304 20172359024640 10196142737781 65 33 = true) := ⟨by decide +kernel⟩
private lemma O1227 : gBB 2 33 98076304 20172359024640 10196142737781 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 98076304 20172359024640 10196142737781 65 99935 33 S1226.down (qloop_seg (gBB 1) 2 98076304 20172359024640 10196142737781 57 99878 163 S1225.down T1224.down))

private def H1228 : PLift ((gtest 625973515983360 316080424871211 || gBB 2 33 3163751 625973515983360 316080424871211) = true) := ⟨by decide +kernel⟩
private def H1229 : PLift ((gtest 19405809381703680 9798493171007541 || gBB 2 33 102056 19405809381703680 9798493171007541) = true) := ⟨by decide +kernel⟩
private def E1230 : PLift (eloop (gBB 2) 3 31 3040365439 630386219520 328907830251 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1231 : PLift (qloop (gBB 2) 3 99969 93 3040365439 630386219520 328907830251 = true) := ⟨by decide +kernel⟩
private def S1232 : PLift (segQ (gBB 2) 3 3040365439 630386219520 328907830251 20 53 = true) := ⟨by decide +kernel⟩
private def S1233 : PLift (segQ (gBB 2) 3 3040365439 630386219520 328907830251 6 41 = true) := ⟨by decide +kernel⟩
private def S1234 : PLift (segQ (gBB 2) 3 3040365439 630386219520 328907830251 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1235 : gBB 3 31 3040365439 630386219520 328907830251 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3040365439 630386219520 328907830251 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3040365439) (num := 630386219520) (den := 328907830251) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3040365439) (num := 630386219520) (den := 328907830251) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 20172359024640 10196142737781) O1227) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3040365439) (num := 630386219520) (den := 328907830251) (n := 98) (pw := 961) (s := 993) H1228.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3040365439) (num := 630386219520) (den := 328907830251) (n := 97) (pw := 29791) (s := 30784) H1229.down E1230.down)))) (qloop_seg (gBB 2) 3 3040365439 630386219520 328907830251 4 99995 33 S1234.down (qloop_seg (gBB 2) 3 3040365439 630386219520 328907830251 6 99989 41 S1233.down (qloop_seg (gBB 2) 3 3040365439 630386219520 328907830251 20 99969 53 S1232.down T1231.down))))

private def C1236 : PLift (caseOK 5 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1237 : PLift (caseOK 5 3 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1238 : PLift (caseOK 5 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1239 : PLift (caseOK 5 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1240 : PLift (caseOK 5 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1241 : PLift (caseOK 5 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C1242 : PLift (caseOK 5 3 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1243 : qsR 5 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1235)
    · exact C1236.down
    · exact C1237.down
    · exact C1238.down
    · exact C1239.down
    · exact C1240.down
    · exact C1241.down
    · exact C1242.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 5 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1244 : PLift (qloop (gBB 2) 3 99973 87 2844212830 672411967488 351591128889 = true) := ⟨by decide +kernel⟩
private def S1245 : PLift (segQ (gBB 2) 3 2844212830 672411967488 351591128889 20 47 = true) := ⟨by decide +kernel⟩
private def S1246 : PLift (segQ (gBB 2) 3 2844212830 672411967488 351591128889 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1247 : gBB 3 33 2844212830 672411967488 351591128889 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2844212830 672411967488 351591128889 7 99993 33 S1246.down (qloop_seg (gBB 2) 3 2844212830 672411967488 351591128889 20 99973 47 S1245.down T1244.down))

private def C1248 : PLift (caseOK 5 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1249 : PLift (caseOK 5 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1250 : PLift (caseOK 5 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1251 : PLift (caseOK 5 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1252 : PLift (caseOK 5 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1253 : PLift (caseOK 5 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1254 : PLift (caseOK 5 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1255 : qsR 5 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1247)
    · exact C1248.down
    · exact C1249.down
    · exact C1250.down
    · exact C1251.down
    · exact C1252.down
    · exact C1253.down
    · exact C1254.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 5 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1256 : PLift (qsR 5 3 2 33 59 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 5 3 2 = true) := ⟨box_of XB1222.down (qs_cut 63 (qs_split 25 2 61 QS1223.down (qs_split 29 1 60 QH1243 (qs_split 31 1 59 QH1255 QS1256.down))) (by decide +kernel))⟩

private def X189 : PLift (boxOK 5 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 5 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 5 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 5 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def XB1257 : PLift (baseB 5 4 2 = true) := ⟨by decide +kernel⟩
private def QS1258 : PLift (qsR 5 4 2 25 2 = true) := ⟨by decide +kernel⟩
private def T1259 : PLift (qloop (gBB 2) 3 99969 93 276396858 6934679006400 3617986132761 = true) := ⟨by decide +kernel⟩
private def S1260 : PLift (segQ (gBB 2) 3 276396858 6934679006400 3617986132761 23 47 = true) := ⟨by decide +kernel⟩
private def S1261 : PLift (segQ (gBB 2) 3 276396858 6934679006400 3617986132761 8 31 = true) := ⟨by decide +kernel⟩
private lemma O1262 : gBB 3 31 276396858 6934679006400 3617986132761 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 276396858 6934679006400 3617986132761 8 99992 31 S1261.down (qloop_seg (gBB 2) 3 276396858 6934679006400 3617986132761 23 99969 47 S1260.down T1259.down))

private def C1263 : PLift (caseOK 5 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1264 : PLift (caseOK 5 4 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1265 : PLift (caseOK 5 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1266 : PLift (caseOK 5 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1267 : PLift (caseOK 5 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1268 : PLift (caseOK 5 4 2 29 7 = true) := ⟨by decide +kernel⟩
private def C1269 : PLift (caseOK 5 4 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1270 : qsR 5 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1262)
    · exact C1263.down
    · exact C1264.down
    · exact C1265.down
    · exact C1266.down
    · exact C1267.down
    · exact C1268.down
    · exact C1269.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 5 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1271 : PLift (qloop (gBB 2) 3 99972 89 258564802 7396990940160 3867502417779 = true) := ⟨by decide +kernel⟩
private def S1272 : PLift (segQ (gBB 2) 3 258564802 7396990940160 3867502417779 11 67 = true) := ⟨by decide +kernel⟩
private def S1273 : PLift (segQ (gBB 2) 3 258564802 7396990940160 3867502417779 17 33 = true) := ⟨by decide +kernel⟩
private lemma O1274 : gBB 3 33 258564802 7396990940160 3867502417779 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 258564802 7396990940160 3867502417779 17 99983 33 S1273.down (qloop_seg (gBB 2) 3 258564802 7396990940160 3867502417779 11 99972 67 S1272.down T1271.down))

private def C1275 : PLift (caseOK 5 4 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1276 : PLift (caseOK 5 4 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1277 : PLift (caseOK 5 4 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1278 : PLift (caseOK 5 4 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1279 : PLift (caseOK 5 4 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1280 : PLift (caseOK 5 4 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1281 : PLift (caseOK 5 4 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1282 : qsR 5 4 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 4 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1274)
    · exact C1275.down
    · exact C1276.down
    · exact C1277.down
    · exact C1278.down
    · exact C1279.down
    · exact C1280.down
    · exact C1281.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 5 4 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1283 : PLift (qsR 5 4 2 33 30 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 5 4 2 = true) := ⟨box_of XB1257.down (qs_cut 34 (qs_split 25 2 32 QS1258.down (qs_split 29 1 31 QH1270 (qs_split 31 1 30 QH1282 QS1283.down))) (by decide +kernel))⟩

private def X194 : PLift (boxOK 5 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 5 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 5 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 5 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 5 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 5 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 5 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 5 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 6 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 214 (by decide +kernel) (by decide +kernel))⟩
private def XB1284 : PLift (baseB 6 1 2 = true) := ⟨by decide +kernel⟩
private def QS1285 : PLift (qsR 6 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T1286 : PLift (qloop (gBB 2) 3 99979 75 49164250361 38581295616 20339982663 = true) := ⟨by decide +kernel⟩
private def S1287 : PLift (segQ (gBB 2) 3 49164250361 38581295616 20339982663 17 41 = true) := ⟨by decide +kernel⟩
private def S1288 : PLift (segQ (gBB 2) 3 49164250361 38581295616 20339982663 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1289 : gBB 3 33 49164250361 38581295616 20339982663 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 49164250361 38581295616 20339982663 4 99996 33 S1288.down (qloop_seg (gBB 2) 3 49164250361 38581295616 20339982663 17 99979 41 S1287.down T1286.down))

private def C1290 : PLift (caseOK 6 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1291 : PLift (caseOK 6 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1292 : PLift (caseOK 6 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1293 : PLift (caseOK 6 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1294 : PLift (caseOK 6 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1295 : PLift (caseOK 6 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1296 : PLift (caseOK 6 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1297 : qsR 6 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1289)
    · exact C1290.down
    · exact C1291.down
    · exact C1292.down
    · exact C1293.down
    · exact C1294.down
    · exact C1295.down
    · exact C1296.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 6 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1298 : PLift (qsR 6 1 2 33 119 = true) := ⟨by decide +kernel⟩
private def X203 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB1284.down (qs_cut 123 (qs_split 25 3 120 QS1285.down (qs_split 31 1 119 QH1297 QS1298.down)) (by decide +kernel))⟩

private def X204 : PLift (boxOK 6 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 6 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 6 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 6 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 6 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 127 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 6 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 6 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 6 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 6 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 6 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def XB1299 : PLift (baseB 6 3 2 = true) := ⟨by decide +kernel⟩
private def QS1300 : PLift (qsR 6 3 2 25 3 = true) := ⟨by decide +kernel⟩
private def T1301 : PLift (qloop (gBB 2) 3 99973 87 406316118 4706918065152 2461137902223 = true) := ⟨by decide +kernel⟩
private def S1302 : PLift (segQ (gBB 2) 3 406316118 4706918065152 2461137902223 17 53 = true) := ⟨by decide +kernel⟩
private def S1303 : PLift (segQ (gBB 2) 3 406316118 4706918065152 2461137902223 10 33 = true) := ⟨by decide +kernel⟩
private lemma O1304 : gBB 3 33 406316118 4706918065152 2461137902223 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 406316118 4706918065152 2461137902223 10 99990 33 S1303.down (qloop_seg (gBB 2) 3 406316118 4706918065152 2461137902223 17 99973 53 S1302.down T1301.down))

private def C1305 : PLift (caseOK 6 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1306 : PLift (caseOK 6 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1307 : PLift (caseOK 6 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1308 : PLift (caseOK 6 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1309 : PLift (caseOK 6 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1310 : PLift (caseOK 6 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1311 : PLift (caseOK 6 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1312 : qsR 6 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1304)
    · exact C1305.down
    · exact C1306.down
    · exact C1307.down
    · exact C1308.down
    · exact C1309.down
    · exact C1310.down
    · exact C1311.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 6 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1313 : PLift (qsR 6 3 2 33 34 = true) := ⟨by decide +kernel⟩
private def X214 : PLift (boxOK 6 3 2 = true) := ⟨box_of XB1299.down (qs_cut 38 (qs_split 25 3 35 QS1300.down (qs_split 31 1 34 QH1312 QS1313.down)) (by decide +kernel))⟩

private def X215 : PLift (boxOK 6 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 6 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 6 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 6 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 6 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 6 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 6 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 6 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 7 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 141 (by decide +kernel) (by decide +kernel))⟩
private def XB1314 : PLift (baseB 7 1 2 = true) := ⟨by decide +kernel⟩
private def QS1315 : PLift (qsR 7 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def T1316 : PLift (qloop (gBB 1) 2 99938 157 242188425 8102080512000 4129016480589 = true) := ⟨by decide +kernel⟩
private def S1317 : PLift (segQ (gBB 1) 2 242188425 8102080512000 4129016480589 39 79 = true) := ⟨by decide +kernel⟩
private def S1318 : PLift (segQ (gBB 1) 2 242188425 8102080512000 4129016480589 23 33 = true) := ⟨by decide +kernel⟩
private lemma O1319 : gBB 2 33 242188425 8102080512000 4129016480589 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 242188425 8102080512000 4129016480589 23 99977 33 S1318.down (qloop_seg (gBB 1) 2 242188425 8102080512000 4129016480589 39 99938 79 S1317.down T1316.down))

private def H1320 : PLift ((gtest 251417685888000 127999510898259 || gBB 2 33 7812529 251417685888000 127999510898259) = true) := ⟨by decide +kernel⟩
private def H1321 : PLift ((gtest 7794201452544000 3967984837846029 || gBB 2 33 252017 7794201452544000 3967984837846029) = true) := ⟨by decide +kernel⟩
private def E1322 : PLift (eloop (gBB 2) 3 31 7507841188 253190016000 133194080019 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1323 : PLift (qloop (gBB 2) 3 99977 77 7507841188 253190016000 133194080019 = true) := ⟨by decide +kernel⟩
private def S1324 : PLift (segQ (gBB 2) 3 7507841188 253190016000 133194080019 17 43 = true) := ⟨by decide +kernel⟩
private def S1325 : PLift (segQ (gBB 2) 3 7507841188 253190016000 133194080019 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1326 : gBB 3 31 7507841188 253190016000 133194080019 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 7507841188 253190016000 133194080019 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 7507841188) (num := 253190016000) (den := 133194080019) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7507841188) (num := 253190016000) (den := 133194080019) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 8102080512000 4129016480589) O1319) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7507841188) (num := 253190016000) (den := 133194080019) (n := 98) (pw := 961) (s := 993) H1320.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7507841188) (num := 253190016000) (den := 133194080019) (n := 97) (pw := 29791) (s := 30784) H1321.down E1322.down)))) (qloop_seg (gBB 2) 3 7507841188 253190016000 133194080019 5 99994 33 S1325.down (qloop_seg (gBB 2) 3 7507841188 253190016000 133194080019 17 99977 43 S1324.down T1323.down)))

private def C1327 : PLift (caseOK 7 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1328 : PLift (caseOK 7 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1329 : PLift (caseOK 7 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1330 : PLift (caseOK 7 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1331 : PLift (caseOK 7 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1332 : PLift (caseOK 7 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C1333 : PLift (caseOK 7 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1334 : qsR 7 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1326)
    · exact C1327.down
    · exact C1328.down
    · exact C1329.down
    · exact C1330.down
    · exact C1331.down
    · exact C1332.down
    · exact C1333.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 7 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1335 : PLift (qloop (gBB 2) 3 99979 75 7023464337 270069350400 142379878641 = true) := ⟨by decide +kernel⟩
private def S1336 : PLift (segQ (gBB 2) 3 7023464337 270069350400 142379878641 14 47 = true) := ⟨by decide +kernel⟩
private def S1337 : PLift (segQ (gBB 2) 3 7023464337 270069350400 142379878641 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1338 : gBB 3 33 7023464337 270069350400 142379878641 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 7023464337 270069350400 142379878641 7 99993 33 S1337.down (qloop_seg (gBB 2) 3 7023464337 270069350400 142379878641 14 99979 47 S1336.down T1335.down))

private def C1339 : PLift (caseOK 7 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1340 : PLift (caseOK 7 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1341 : PLift (caseOK 7 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1342 : PLift (caseOK 7 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1343 : PLift (caseOK 7 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1344 : PLift (caseOK 7 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C1345 : PLift (caseOK 7 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH1346 : qsR 7 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1338)
    · exact C1339.down
    · exact C1340.down
    · exact C1341.down
    · exact C1342.down
    · exact C1343.down
    · exact C1344.down
    · exact C1345.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 7 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1347 : PLift (qsR 7 1 2 33 75 = true) := ⟨by decide +kernel⟩
private def X224 : PLift (boxOK 7 1 2 = true) := ⟨box_of XB1314.down (qs_cut 79 (qs_split 25 2 77 QS1315.down (qs_split 29 1 76 QH1334 (qs_split 31 1 75 QH1346 QS1347.down))) (by decide +kernel))⟩

private def X225 : PLift (boxOK 7 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 7 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 7 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 7 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 7 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 7 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 7 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 7 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def XB1348 : PLift (baseB 7 3 2 = true) := ⟨by decide +kernel⟩
private def QS1349 : PLift (qsR 7 3 2 25 15 = true) := ⟨by decide +kernel⟩
private def QS1350 : PLift (qsR 7 3 2 55 7 = true) := ⟨by decide +kernel⟩
private def X233 : PLift (boxOK 7 3 2 = true) := ⟨box_of XB1348.down (qs_cut 22 (qs_split 25 15 7 QS1349.down QS1350.down) (by decide +kernel))⟩

private def X234 : PLift (boxOK 7 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 7 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 7 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 7 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 8 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 91 (by decide +kernel) (by decide +kernel))⟩
private def XB1351 : PLift (baseB 8 1 2 = true) := ⟨by decide +kernel⟩
private def QS1352 : PLift (qsR 8 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def T1353 : PLift (qloop (gBB 2) 3 99977 77 1072548741 1772330375520 932358560133 = true) := ⟨by decide +kernel⟩
private def S1354 : PLift (segQ (gBB 2) 3 1072548741 1772330375520 932358560133 17 43 = true) := ⟨by decide +kernel⟩
private def S1355 : PLift (segQ (gBB 2) 3 1072548741 1772330375520 932358560133 6 31 = true) := ⟨by decide +kernel⟩
private lemma O1356 : gBB 3 31 1072548741 1772330375520 932358560133 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1072548741 1772330375520 932358560133 6 99994 31 S1355.down (qloop_seg (gBB 2) 3 1072548741 1772330375520 932358560133 17 99977 43 S1354.down T1353.down))

private def C1357 : PLift (caseOK 8 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1358 : PLift (caseOK 8 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1359 : PLift (caseOK 8 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1360 : PLift (caseOK 8 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1361 : PLift (caseOK 8 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1362 : PLift (caseOK 8 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C1363 : PLift (caseOK 8 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH1364 : qsR 8 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 8 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1356)
    · exact C1357.down
    · exact C1358.down
    · exact C1359.down
    · exact C1360.down
    · exact C1361.down
    · exact C1362.down
    · exact C1363.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 8 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1365 : PLift (qsR 8 1 2 31 46 = true) := ⟨by decide +kernel⟩
private def X239 : PLift (boxOK 8 1 2 = true) := ⟨box_of XB1351.down (qs_cut 49 (qs_split 25 2 47 QS1352.down (qs_split 29 1 46 QH1364 QS1365.down)) (by decide +kernel))⟩

private def X240 : PLift (boxOK 8 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 8 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 8 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 8 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 8 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 8 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 8 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 8 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 8 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 8 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 9 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 9 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 9 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 9 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 9 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 9 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 9 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 9 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 9 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 9 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 10 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 10 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 10 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 10 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 10 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 10 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 11 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 11 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 11 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 12 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 13 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 20025225 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8], [1, 1, 9], [1, 1, 10], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 2, 9], [1, 3, 1], [1, 3, 2], [1, 3, 3], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 3, 8], [1, 4, 1], [1, 4, 2], [1, 4, 3], [1, 4, 4], [1, 4, 5], [1, 4, 6], [1, 4, 7], [1, 5, 1], [1, 5, 2], [1, 5, 3], [1, 5, 4], [1, 5, 5], [1, 5, 6]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 6, 1], [1, 6, 2], [1, 6, 3], [1, 6, 4], [1, 6, 5], [1, 7, 1], [1, 7, 2], [1, 7, 3], [1, 7, 4], [1, 8, 1], [1, 8, 2], [1, 8, 3], [1, 9, 1], [1, 9, 2], [1, 10, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b2 => (List.range' 1 10).map (fun b3 => [1, b2, b3]))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 1 b2 b3 < 2 * PF 1 b2 b3) (hs : PF 1 b2 b3 * 20025225 < 10 ^ 21) : boxOK 1 b2 b3 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 11 1 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 11 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 1 11 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 11 * 20025225 := by norm_num [PF]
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
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 1, 9], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 2, 8], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 4, 6], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 5, 5], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[2, 7, 2], [2, 7, 3], [2, 8, 1], [2, 8, 2], [2, 9, 1], [2, 10, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b2 => (List.range' 1 9).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 20025225 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 2 11 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 11 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 1 10 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 10 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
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
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 1, 8], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 7, 1], [3, 7, 2], [3, 7, 3], [3, 8, 1], [3, 8, 2], [3, 9, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 20025225 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 9 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 9 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL4 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [3, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 3, 6], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 6, 1], [4, 6, 2], [4, 6, 3], [4, 7, 1], [4, 7, 2], [4, 8, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 20025225 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL5 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [4, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 1, 7], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 2, 6], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 6, 1], [5, 6, 2], [5, 7, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 20025225 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 1 8 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 8 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL6 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [5, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 1, 6], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 5, 1], [6, 5, 2], [6, 6, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 20025225 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 7 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 7 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 7 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL7 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [6, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 4, 1], [7, 4, 2], [7, 5, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 20025225 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 6 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 6 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL8 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [7, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 3, 1], [8, 3, 2], [8, 4, 1], [8, 4, 2], [8, 5, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 20025225 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 6 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 6 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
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
  List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 20025225 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 5 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 5 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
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
  List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 20025225 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL11 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [10, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 2, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, fun _ h => nomatch h⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL12) := ⟨by decide +kernel⟩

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
  have hlv : [11, b2, b3] ∈ liveL12 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [11, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[12, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X269.down, fun _ h => nomatch h⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL13) := ⟨by decide +kernel⟩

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
  have hlv : [12, b2, b3] ∈ liveL13 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [12, b2, b3] hlv

private def liveL14 : List (List ℕ) :=
  [[13, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X270.down, fun _ h => nomatch h⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [13, b2, b3]))

private def cover13 : PLift ((allB13).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 20025225 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 1 2 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 2 * 20025225 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 20025225 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL14 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [13, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 20025225 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 13 := by
    by_contra hc
    have k1 : PF 14 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 * 20025225 := by norm_num [PF]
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
    · exact boxv13 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 25 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 3003 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 3191 := by
    by_contra hc
    have k1 : 3192 * RQ 3192 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 3003 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 3003 * (q * RQ q) = 3003 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 3003 * (3192 * RQ 3192) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 3003 k1
    omega
  have heq : e ≤ 8 := by
    by_contra hc
    have k1 : 25 ^ 9 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 3003 * 25 ^ 9 * RQ 25 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 3003 * 25 ^ 9 * RQ 25 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 25 1584 2 := List.mem_range'.mpr ⟨(q - 25) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3 ∨ (4 * q + 78 ≤ PF b1 b2 b3 ∧ (
    (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 20025225 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (11, b2), (13, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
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
  have M1 : 3003 * 25 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 25 ≤ q1 ^ f1 by omega)
  have M2 : 3003 * 25 * 27 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 27 ≤ q2 ^ f2 by omega)
  have M3 : 3003 * 25 * 27 * 29 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 29 ≤ q3 ^ f3 by omega)
  have M4 : 3003 * 25 * 27 * 29 * 31 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 31 ≤ q4 ^ f4 by omega)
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
      (size_ok (QB := 10744) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 79016) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 4124502) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 10744) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 79016) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 4124502) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A72

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, -, -, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A72.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S210A72.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | ⟨hx0, hx1⟩
    · exact prem0 [(3, 1), (7, b1), (11, b2), (13, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx1
      exact prem1 [(3, 1), (7, b1), (11, b2), (13, b3), (31, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
  · have hcv' : Erdos470S210A72.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A72.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A72.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A72.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
