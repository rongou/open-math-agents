import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 7 more primes, the first at least 25. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 14, 15, 18 come from divisors of 1449) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 21 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). Each case also checks every later growth step against its own prefix: either the prefix is large enough, or the primes after that step cannot make n abundant, or the prefix with its first prime is already non-deficient (s239).  -/
namespace Erdos470S239S0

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

/- ### Subset sums grow along a coprime prime power (threshold 19) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 18]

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
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 18 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 1449 % x = 0 ∧ x < 1449 := by decide

private lemma shift_ok : ∀ b, b < 19 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 1449 ∣ B) (hB : 1449 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 1449 ≤ A) (hP0 : 1449 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 19 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 19) q
  have hml := Nat.mod_lt (t - 19) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 19 ≤ a ∧ a ≤ 3 * q + 18 ∧
      (b < 19 → bad b = false) ∧ q * b + 19 ≤ t := by
    by_cases hbad : (t - 19) / q < 19 ∧ bad ((t - 19) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 19) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 19) / q) ≤ q * ((t - 19) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 19) / q - shf ((t - 19) / q)) =
          q * ((t - 19) / q) - q * shf ((t - 19) / q) := Nat.mul_sub _ _ _
      exact ⟨19 + (t - 19) % q + q * shf ((t - 19) / q), (t - 19) / q - shf ((t - 19) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨19 + (t - 19) % q, (t - 19) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 19) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 19 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 19 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 1449 ≤ A) (hP0 : 1449 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1722/1000 -/

private lemma grow' {A q : ℕ} (hA : 1449 ≤ A) (hP0 : 1449 ∣ A) (hP : PP A)
    (hr : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1722 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1722 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 25 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 1449 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1722 * A) = 1722 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1722 * (A * q ^ e) = (1722 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 1449 ≤ A) (hP0 : 1449 ∣ A) (hP : PP A)
    (hr : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q) (hs : 5 * q + 52 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1722 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 52 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 52 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma size_ok2 {A q k M : ℕ} (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hbig : 10 ^ 21 ≤ M * ((M - 52) / 5 + 1) ^ k) : 5 * q + 52 ≤ A := by
  by_contra hc'
  rcases Nat.lt_or_ge q 1 with h0 | h0
  · rw [show (M - 52) / 5 = 0 by omega, zero_add, one_pow, mul_one] at hbig
    omega
  have hq : (M - 52) / 5 + 1 ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 1449 ≤ A) (hP0 : 1449 ∣ A) (hP : PP A)
    (hr0 : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 37 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 21 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 21 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 1449 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 1449 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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

private def gapRun : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 19 ≤ U + 1) && gapRun (U + x) V xs

private lemma validIvs_gapRun : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ), ValidIvs S0 [(19, U)] →
    l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun U V l = true → ValidIvs (S0 ∪ l.toFinset) [(19, V)]
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun, decide_eq_true_eq] at hg
    intro iv hiv t h1 h2
    rw [List.mem_singleton] at hiv
    subst hiv
    obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 (by simp only at h2 ⊢; omega)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : ValidIvs (insert x S0) [(19, U + x)] := by
      intro iv hiv t h1 h2
      rw [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) (t - x) (by simp only; omega) (by simp only; omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [Finset.sum_insert hxQ, hs]
        omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    refine validIvs_sub ?_ (validIvs_gapRun xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def dsP (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (divsS fs).filter (fun d => decide (d < P))

private def dsLo (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => decide (d < 128))

private def dsHi (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => !decide (d < 128))

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  (dsP P fs).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    (containedB [(19, (dsLo P fs).sum - 19)] (subsetSumIvs (dsLo P fs)) &&
      gapRun ((dsLo P fs).sum - 19) (S - P - 19) (dsHi P fs).reverse)) &&
  decide (1722 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1722 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hndP : (dsP P fs).Nodup := (nodup_of_descB hnd).filter _
  have hsub : ∀ d ∈ dsP P fs, d ∈ P.properDivisors := by
    intro d hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | ⟨hc1, hc2⟩
  · have := of_decide_eq_true hc
    omega
  · have hndLo : (dsLo P fs).Nodup := hndP.filter _
    have hv0 : ValidIvs (dsLo P fs).toFinset [(19, (dsLo P fs).sum - 19)] :=
      validIvs_contained (validIvs_subsetSumIvs _ hndLo) hc1
    have hndHi : (dsHi P fs).reverse.Nodup := List.nodup_reverse.mpr (hndP.filter _)
    have hdis : ∀ x ∈ (dsHi P fs).reverse, x ∉ (dsLo P fs).toFinset := by
      intro x hx hx'
      have a1 := (List.mem_filter.mp (List.mem_reverse.mp hx)).2
      have a2 := (List.mem_filter.mp (List.mem_toFinset.mp hx')).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at a1 a2
      exact a1 a2
    have hv := validIvs_gapRun _ _ _ _ hv0 hndHi hdis hc2
    have hv' : ValidIvs P.properDivisors [(19, S - P - 19)] := by
      refine validIvs_sub ?_ hv
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hsub d (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      · exact hsub d (List.mem_filter.mp (List.mem_reverse.mp (List.mem_toFinset.mp hd))).1
    exact hv' _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  decide (2 * den ≤ num) || (decide (21 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 37 + A ≤ S) &&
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

private lemma qsg {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den : ℕ} (n m q : ℕ)
    (hs : segQ rec j cap num den n q = true) (h : qloop rec j m (q + 2 * n) cap num den = true) :
    qloop rec j (m + n) q cap num den = true :=
  qloop_seg rec j cap num den n m q hs h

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
      PP A ∧ 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 1449 ≤ A → 1449 ∣ A → 37 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 21 ≤ g → holesOK g = true →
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
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 1449 ≤ A) (hP0 : 1449 ∣ A) (hP : PP A)
    (hr0 : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 1449 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 1449 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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

private lemma ab_stage {k A1 Ai N M q a b : ℕ} (hM : M ≤ Ai) (hcon : ¬ 5 * q + 52 ≤ Ai)
    (hm : 52 + 5 ≤ M) (ht : ∀ lo, lo ≤ q → tailA k lo Ai N) (hAi : 0 < Ai) (hA1 : 0 < A1) (hb : 0 < b)
    (hmid : (∑ d ∈ Ai.divisors, d) * (A1 * b) ≤ (∑ d ∈ A1.divisors, d) * (Ai * a))
    (hc : (∑ d ∈ A1.divisors, d) * a * tN ((M - 52) / 5 + 1) k ≤ 2 * A1 * b * tD ((M - 52) / 5 + 1) k)
    (hab : N.Abundant) : False := by
  have hQ : (M - 52) / 5 + 1 ≤ q := by omega
  have h2 : 2 ≤ (M - 52) / 5 + 1 := by omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2N : 2 * N < ∑ x ∈ N.divisors, x := by omega
  have hr := tail_sigA k _ Ai N (ht _ hQ) hAi _ h2 le_rfl
  have hD := tD_pos k _ h2
  have hp : 0 < Ai * tD ((M - 52) / 5 + 1) k * A1 * b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hAi hD) hA1) hb
  have key : 2 * N * (Ai * tD ((M - 52) / 5 + 1) k * A1 * b) < 2 * N * (Ai * tD ((M - 52) / 5 + 1) k * A1 * b) :=
    calc 2 * N * (Ai * tD ((M - 52) / 5 + 1) k * A1 * b)
        < (∑ x ∈ N.divisors, x) * (Ai * tD ((M - 52) / 5 + 1) k * A1 * b) := Nat.mul_lt_mul_of_pos_right h2N hp
      _ = (∑ x ∈ N.divisors, x) * (Ai * tD ((M - 52) / 5 + 1) k) * (A1 * b) := by ring
      _ ≤ (∑ d ∈ Ai.divisors, d) * (N * tN ((M - 52) / 5 + 1) k) * (A1 * b) := Nat.mul_le_mul_right _ hr
      _ = (∑ d ∈ Ai.divisors, d) * (A1 * b) * (N * tN ((M - 52) / 5 + 1) k) := by ring
      _ ≤ (∑ d ∈ A1.divisors, d) * (Ai * a) * (N * tN ((M - 52) / 5 + 1) k) := Nat.mul_le_mul_right _ hmid
      _ = (∑ d ∈ A1.divisors, d) * a * tN ((M - 52) / 5 + 1) k * (Ai * N) := by ring
      _ ≤ 2 * A1 * b * tD ((M - 52) / 5 + 1) k * (Ai * N) := Nat.mul_le_mul_right _ hc
      _ = 2 * N * (Ai * tD ((M - 52) / 5 + 1) k * A1 * b) := by ring
  exact lt_irrefl _ key

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 1449 ≤ A → 1449 ∣ A → 25 ≤ lo → 37 ≤ lo + 2 * k →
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
    have hAq : 1449 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^e * 23^e times 7 further primes, the first at least 25. -/

private def PF (b0 b1 b2 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 23 ^ b2

private def SF (b0 b1 b2 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 23 b2

private lemma sigPF (b0 b1 b2 : ℕ) : ∑ d ∈ (PF b0 b1 b2).divisors, d = SF b0 b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b0 b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 1449 ≤ PF b0 b1 b2 := by
  unfold PF
  calc (1449 : ℕ) = 3 ^ 2 * 7 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 23 ^ b2 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 1449 ∣ PF b0 b1 b2 := by
  unfold PF
  rw [show (1449 : ℕ) = 3 ^ 2 * 7 ^ 1 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 23 hb2))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) * (q + 12)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b0 _b1 _b2 q : ℕ) : Bool :=
  (b0 == 2 && decide (29 ≤ q)) ||
  ((decide (3 ≤ b0) && q == 29) ||
  ((decide (3 ≤ b0) && q == 31) ||
  ((decide (3 ≤ b0) && q == 37) ||
  ((decide (3 ≤ b0) && decide (43 ≤ q))))))

private def stg (A S q : ℕ) : Bool :=
  (decide (10 ^ 21 ≤ A * ((A - 52) / 5 + 1) ^ 6) || (decide (52 + 5 ≤ A) && decide (S * 1 * tN ((A - 52) / 5 + 1) 5 ≤ 2 * A * 1 * tD ((A - 52) / 5 + 1) 5))) &&
  ((decide (10 ^ 21 ≤ A * (q + 2) * ((A * (q + 2) - 52) / 5 + 1) ^ 5) || (decide (52 + 5 ≤ A * (q + 2)) && decide (S * tN (q + 2) 0 * tN ((A * (q + 2) - 52) / 5 + 1) 4 ≤ 2 * A * tD (q + 2) 0 * tD ((A * (q + 2) - 52) / 5 + 1) 4))) &&
  ((decide (10 ^ 21 ≤ A * (q + 2) * (q + 4) * ((A * (q + 2) * (q + 4) - 52) / 5 + 1) ^ 4) || (decide (52 + 5 ≤ A * (q + 2) * (q + 4)) && decide (S * tN (q + 2) 1 * tN ((A * (q + 2) * (q + 4) - 52) / 5 + 1) 3 ≤ 2 * A * tD (q + 2) 1 * tD ((A * (q + 2) * (q + 4) - 52) / 5 + 1) 3))) &&
  ((decide (10 ^ 21 ≤ A * (q + 2) * (q + 4) * (q + 6) * ((A * (q + 2) * (q + 4) * (q + 6) - 52) / 5 + 1) ^ 3) || (decide (52 + 5 ≤ A * (q + 2) * (q + 4) * (q + 6)) && decide (S * tN (q + 2) 2 * tN ((A * (q + 2) * (q + 4) * (q + 6) - 52) / 5 + 1) 2 ≤ 2 * A * tD (q + 2) 2 * tD ((A * (q + 2) * (q + 4) * (q + 6) - 52) / 5 + 1) 2))) &&
  ((decide (10 ^ 21 ≤ A * (q + 2) * (q + 4) * (q + 6) * (q + 8) * ((A * (q + 2) * (q + 4) * (q + 6) * (q + 8) - 52) / 5 + 1) ^ 2) || (decide (52 + 5 ≤ A * (q + 2) * (q + 4) * (q + 6) * (q + 8)) && decide (S * tN (q + 2) 3 * tN ((A * (q + 2) * (q + 4) * (q + 6) * (q + 8) - 52) / 5 + 1) 1 ≤ 2 * A * tD (q + 2) 3 * tD ((A * (q + 2) * (q + 4) * (q + 6) * (q + 8) - 52) / 5 + 1) 1)))))))

private lemma stg_dec {A S q : ℕ} (h : stg A S q = true) :
    (10 ^ 21 ≤ A * ((A - 52) / 5 + 1) ^ 6 ∨ (52 + 5 ≤ A ∧ S * 1 * tN ((A - 52) / 5 + 1) 5 ≤ 2 * A * 1 * tD ((A - 52) / 5 + 1) 5)) ∧ (10 ^ 21 ≤ A * (q + 2) * ((A * (q + 2) - 52) / 5 + 1) ^ 5 ∨ (52 + 5 ≤ A * (q + 2) ∧ S * tN (q + 2) 0 * tN ((A * (q + 2) - 52) / 5 + 1) 4 ≤ 2 * A * tD (q + 2) 0 * tD ((A * (q + 2) - 52) / 5 + 1) 4)) ∧ (10 ^ 21 ≤ A * (q + 2) * (q + 4) * ((A * (q + 2) * (q + 4) - 52) / 5 + 1) ^ 4 ∨ (52 + 5 ≤ A * (q + 2) * (q + 4) ∧ S * tN (q + 2) 1 * tN ((A * (q + 2) * (q + 4) - 52) / 5 + 1) 3 ≤ 2 * A * tD (q + 2) 1 * tD ((A * (q + 2) * (q + 4) - 52) / 5 + 1) 3)) ∧ (10 ^ 21 ≤ A * (q + 2) * (q + 4) * (q + 6) * ((A * (q + 2) * (q + 4) * (q + 6) - 52) / 5 + 1) ^ 3 ∨ (52 + 5 ≤ A * (q + 2) * (q + 4) * (q + 6) ∧ S * tN (q + 2) 2 * tN ((A * (q + 2) * (q + 4) * (q + 6) - 52) / 5 + 1) 2 ≤ 2 * A * tD (q + 2) 2 * tD ((A * (q + 2) * (q + 4) * (q + 6) - 52) / 5 + 1) 2)) ∧ (10 ^ 21 ≤ A * (q + 2) * (q + 4) * (q + 6) * (q + 8) * ((A * (q + 2) * (q + 4) * (q + 6) * (q + 8) - 52) / 5 + 1) ^ 2 ∨ (52 + 5 ≤ A * (q + 2) * (q + 4) * (q + 6) * (q + 8) ∧ S * tN (q + 2) 3 * tN ((A * (q + 2) * (q + 4) * (q + 6) * (q + 8) - 52) / 5 + 1) 1 ≤ 2 * A * tD (q + 2) 3 * tD ((A * (q + 2) * (q + 4) * (q + 6) * (q + 8) - 52) / 5 + 1) 1)) := by
  unfold stg at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h

private def caseOK (b0 b1 b2 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 q ||
  decide (SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 5 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 5) ||
  decide (2 * (PF b0 b1 b2 * q ^ e) ≤ SF b0 b1 b2 * sigmaPE q e) ||
  (decide (5 * q + 52 ≤ PF b0 b1 b2) && (stg (PF b0 b1 b2 * q ^ e) (SF b0 b1 b2 * sigmaPE q e) q && (
  (decide (21 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)))) ||
  gBB 5 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e))))

private def qsR (b0 b1 b2 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 6).all (fun e => caseOK b0 b1 b2 q e))

private def qsOK (b0 b1 b2 : ℕ) : Bool := qsR b0 b1 b2 25 162

private def caseA (b0 b1 b2 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 q ||
  decide (SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 5 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 5) ||
  decide (2 * (PF b0 b1 b2 * q ^ e) ≤ SF b0 b1 b2 * sigmaPE q e)

private def qsA (b0 b1 b2 : ℕ) : Bool :=
  (List.range' 25 162 2).all (fun q => smallDiv q || (List.range' 1 6).all (fun e => caseA b0 b1 b2 q e))

private def boxOK (b0 b1 b2 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * 25932666375 < 10 ^ 21) || decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2) ||
    (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (23, b2)] && qsOK b0 b1 b2) || qsA b0 b1 b2

private lemma qs_cut {b0 b1 b2 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 25 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b1 b2 * (25 + 2 * c) * RQ (25 + 2 * c)) : qsOK b0 b1 b2 = true := by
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
    have k1 : PF b0 b1 b2 * (25 + 2 * c) * RQ (25 + 2 * c) ≤ PF b0 b1 b2 * (25 + 2 * i) ^ e * RQ (25 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b1 b2 * (25 + 2 * i) ^ e * RQ (25 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma tNtD_base {a b : ℕ} (h : a ≤ b) (h1 : 1 ≤ a) : b * (a - 1) ≤ a * (b - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = x + 1 + y := ⟨b - (x + 1), by omega⟩
  rw [show x + 1 + y - 1 = x + y by omega, Nat.add_sub_cancel]
  nlinarith

private lemma tNtD_mono : ∀ (k a b : ℕ), a ≤ b → 1 ≤ a → tN b k * tD a k ≤ tN a k * tD b k
  | 0, a, b, h, h1 => by
    simp only [tN, tD]
    exact tNtD_base h h1
  | k + 1, a, b, h, h1 => by
    simp only [tN, tD]
    have ih := tNtD_mono k (a + 2) (b + 2) (by omega) (by omega)
    have h0 := tNtD_base h h1
    calc b * tN (b + 2) k * ((a - 1) * tD (a + 2) k)
        = (b * (a - 1)) * (tN (b + 2) k * tD (a + 2) k) := by ring
      _ ≤ (a * (b - 1)) * (tN (a + 2) k * tD (b + 2) k) := Nat.mul_le_mul h0 ih
      _ = a * tN (a + 2) k * ((b - 1) * tD (b + 2) k) := by ring

private lemma abq {P S q k e : ℕ} (hq : 2 ≤ q) (h : S * tN q (k + 1) ≤ 2 * P * tD q (k + 1)) :
    S * sigmaPE q e * tN (q + 2) k ≤ 2 * (P * q ^ e) * tD (q + 2) k := by
  simp only [tN, tD] at h
  have hr := sig_ratio (q := q) e hq le_rfl
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q - 1 by omega)
  calc (q - 1) * (S * sigmaPE q e * tN (q + 2) k)
      = S * tN (q + 2) k * (sigmaPE q e * (q - 1)) := by ring
    _ ≤ S * tN (q + 2) k * (q ^ e * q) := Nat.mul_le_mul_left _ hr
    _ = S * (q * tN (q + 2) k) * q ^ e := by ring
    _ ≤ 2 * P * ((q - 1) * tD (q + 2) k) * q ^ e := Nat.mul_le_mul_right _ h
    _ = (q - 1) * (2 * (P * q ^ e) * tD (q + 2) k) := by ring

private lemma qs_cutA {b0 b1 b2 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 25 c = true)
    (hcut : SF b0 b1 b2 * tN (25 + 2 * c) 6 ≤ 2 * PF b0 b1 b2 * tD (25 + 2 * c) 6) : qsOK b0 b1 b2 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 25 + 2 * c ≤ 25 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e _ => ?_))
    have hm := tNtD_mono 6 _ _ hqq (by omega)
    have hD := tD_pos 6 (25 + 2 * c) (by omega)
    have k1 : SF b0 b1 b2 * tN (25 + 2 * i) 6 ≤ 2 * PF b0 b1 b2 * tD (25 + 2 * i) 6 := by
      have k2 := Nat.mul_le_mul_right (tD (25 + 2 * i) 6) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b0 b1 b2 * tN (25 + 2 * i) 6 * tD (25 + 2 * c) 6
          = SF b0 b1 b2 * (tN (25 + 2 * i) 6 * tD (25 + 2 * c) 6) := by ring
        _ ≤ SF b0 b1 b2 * (tN (25 + 2 * c) 6 * tD (25 + 2 * i) 6) := Nat.mul_le_mul_left _ hm
        _ = SF b0 b1 b2 * tN (25 + 2 * c) 6 * tD (25 + 2 * i) 6 := by ring
        _ ≤ 2 * PF b0 b1 b2 * tD (25 + 2 * c) 6 * tD (25 + 2 * i) 6 := k2
        _ = 2 * PF b0 b1 b2 * tD (25 + 2 * i) 6 * tD (25 + 2 * c) 6 := by ring
    have k3 := abq (P := PF b0 b1 b2) (S := SF b0 b1 b2) (k := 5) (e := e) (show 2 ≤ 25 + 2 * i by omega) k1
    unfold caseOK
    simp only [decide_eq_true k3, Bool.or_true, Bool.true_or]

private def baseB (b0 b1 b2 : ℕ) : Bool := baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (23, b2)]

private lemma box_of {b0 b1 b2 : ℕ} (hb : baseB b0 b1 b2 = true) (hq : qsOK b0 b1 b2 = true) : boxOK b0 b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true, Bool.true_or]

private lemma box_ofA {b0 b1 b2 : ℕ} (hq : qsA b0 b1 b2 = true) : boxOK b0 b1 b2 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_split {b0 b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 lo a = true) (h2 : qsR b0 b1 b2 (lo + 2 * a) c = true) : qsR b0 b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 q e : ℕ} (hk : 5 * q + 52 ≤ PF b0 b1 b2) (hg : stg (PF b0 b1 b2 * q ^ e) (SF b0 b1 b2 * sigmaPE q e) q = true) (h : gBB 5 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true) : caseOK b0 b1 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, hg, Bool.or_true, Bool.and_true]

private def X0 : PLift (boxOK 2 1 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X1 : PLift (boxOK 2 1 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X2 : PLift (boxOK 2 1 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X3 : PLift (boxOK 2 1 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X4 : PLift (boxOK 2 1 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X5 : PLift (boxOK 2 1 6 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X6 : PLift (boxOK 2 2 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X7 : PLift (boxOK 2 2 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X8 : PLift (boxOK 2 2 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X9 : PLift (boxOK 2 2 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X10 : PLift (boxOK 2 2 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X11 : PLift (boxOK 2 3 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X12 : PLift (boxOK 2 3 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X13 : PLift (boxOK 2 3 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X14 : PLift (boxOK 2 3 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X15 : PLift (boxOK 2 3 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X16 : PLift (boxOK 2 4 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X17 : PLift (boxOK 2 4 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X18 : PLift (boxOK 2 4 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X19 : PLift (boxOK 2 4 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X20 : PLift (boxOK 2 5 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X21 : PLift (boxOK 2 5 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X22 : PLift (boxOK 2 5 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X23 : PLift (boxOK 2 6 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X24 : PLift (boxOK 2 6 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X25 : PLift (boxOK 2 6 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X26 : PLift (boxOK 2 7 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X27 : PLift (boxOK 2 7 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X28 : PLift (boxOK 2 8 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X29 : PLift (boxOK 2 8 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X30 : PLift (boxOK 2 9 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X31 : PLift (boxOK 3 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 3 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 3 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 3 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 3 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 3 1 6 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB1 : PLift (baseB 3 2 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 3 2 1 25 8 = true) := ⟨by decide +kernel⟩
private def C3 : PLift (caseOK 3 2 1 41 1 = true) := ⟨by decide +kernel⟩
private def T4 : PLift (qloop (gBB 3) 4 99981 83 454648906390 4148432640 2199499407 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 3) 4 454648906390 4148432640 2199499407 11 61 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 3) 4 454648906390 4148432640 2199499407 8 45 = true) := ⟨by decide +kernel⟩
private lemma O7 : gBB 4 45 454648906390 4148432640 2199499407 = true :=
  gBB_succ (k := 3) (qsg 8 99992 45 S6.down (qsg 11 99981 61 S5.down T4.down))

private def H8 : PLift ((gtest 178476886080 94578474501 || gBB 4 45 10573230381 178476886080 94578474501) = true) := ⟨by decide +kernel⟩
private def H9 : PLift ((gtest 7674600384000 4066874403543 || gBB 4 45 245889078 7674600384000 4066874403543) = true) := ⟨by decide +kernel⟩
private def E10 : PLift (eloop (gBB 4) 5 43 19549902974809 94282560 51151149 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T11 : PLift (qloop (gBB 4) 5 99986 71 19549902974809 94282560 51151149 = true) := ⟨by decide +kernel⟩
private def S12 : PLift (segQ (gBB 4) 5 19549902974809 94282560 51151149 13 45 = true) := ⟨by decide +kernel⟩
private lemma O13 : gBB 5 43 19549902974809 94282560 51151149 = true :=
  gBB_succ (k := 4) (qsg 1 99999 43 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 19549902974809) (num := 94282560) (den := 51151149) (q := 43) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 19549902974809) (num := 94282560) (den := 51151149) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 4148432640 2199499407) O7) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 19549902974809) (num := 94282560) (den := 51151149) (n := 98) (pw := 1849) (s := 1893) H8.down (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 19549902974809) (num := 94282560) (den := 51151149) (n := 97) (pw := 79507) (s := 81400) H9.down E10.down)))) (qsg 13 99986 45 S12.down T11.down))

private def C14 : PLift (caseOK 3 2 1 41 3 = true) := ⟨by decide +kernel⟩
private def C15 : PLift (caseOK 3 2 1 41 4 = true) := ⟨by decide +kernel⟩
private def C16 : PLift (caseOK 3 2 1 41 5 = true) := ⟨by decide +kernel⟩
private def C17 : PLift (caseOK 3 2 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH18 : qsR 3 2 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C3.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O13)
    · exact C14.down
    · exact C15.down
    · exact C16.down
    · exact C17.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 3 2 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS19 : PLift (qsR 3 2 1 43 9 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 3 2 1 = true) := ⟨box_of XB1.down (qs_cutA 18 (qs_split 25 9 9 (qs_split 25 8 1 QS2.down QH18) QS19.down) (by decide +kernel))⟩

private def X38 : PLift (boxOK 3 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 3 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 3 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 3 2 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB20 : PLift (baseB 3 3 1 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 3 3 1 25 8 = true) := ⟨by decide +kernel⟩
private def C22 : PLift (caseOK 3 3 1 41 1 = true) := ⟨by decide +kernel⟩
private def T23 : PLift (qloop (gBB 2) 3 99968 113 1381911569 1397366784000 723635304903 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 2) 3 1381911569 1397366784000 723635304903 20 73 = true) := ⟨by decide +kernel⟩
private def S25 : PLift (segQ (gBB 2) 3 1381911569 1397366784000 723635304903 12 49 = true) := ⟨by decide +kernel⟩
private lemma O26 : gBB 3 49 1381911569 1397366784000 723635304903 = true :=
  gBB_succ (k := 2) (qsg 12 99988 49 S25.down (qsg 20 99968 73 S24.down T23.down))

private def H27 : PLift ((gtest 65705350656000 34010859330441 || gBB 3 49 29402373 65705350656000 34010859330441) = true) := ⟨by decide +kernel⟩
private def E28 : PLift (eloop (gBB 3) 4 47 64949843770 29111808000 15396495849 98 103823 106080 = true) := ⟨by decide +kernel⟩
private def T29 : PLift (qloop (gBB 3) 4 99979 87 64949843770 29111808000 15396495849 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 3) 4 64949843770 29111808000 15396495849 19 49 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 3) 4 64949843770 29111808000 15396495849 1 45 = true) := ⟨by decide +kernel⟩
private lemma O32 : gBB 4 45 64949843770 29111808000 15396495849 = true :=
  gBB_succ (k := 3) (qsg 1 99999 45 S31.down (qsg 1 99998 47 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 64949843770) (num := 29111808000) (den := 15396495849) (q := 47) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 64949843770) (num := 29111808000) (den := 15396495849) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 1397366784000 723635304903) O26) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 64949843770) (num := 29111808000) (den := 15396495849) (n := 98) (pw := 2209) (s := 2257) H27.down E28.down))) (qsg 19 99979 49 S30.down T29.down)))

private def H33 : PLift ((gtest 1252469376000 662049321507 || gBB 4 45 1510461483 1252469376000 662049321507) = true) := ⟨by decide +kernel⟩
private def E34 : PLift (eloop (gBB 4) 5 43 2792843282115 661632000 358058043 98 79507 81400 = true) := ⟨by decide +kernel⟩
private def T35 : PLift (qloop (gBB 4) 5 99985 73 2792843282115 661632000 358058043 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 4) 5 2792843282115 661632000 358058043 14 45 = true) := ⟨by decide +kernel⟩
private lemma O37 : gBB 5 43 2792843282115 661632000 358058043 = true :=
  gBB_succ (k := 4) (qsg 1 99999 43 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 2792843282115) (num := 661632000) (den := 358058043) (q := 43) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 2792843282115) (num := 661632000) (den := 358058043) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 29111808000 15396495849) O32) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 2792843282115) (num := 661632000) (den := 358058043) (n := 98) (pw := 1849) (s := 1893) H33.down E34.down))) (qsg 14 99985 45 S36.down T35.down))

private def C38 : PLift (caseOK 3 3 1 41 3 = true) := ⟨by decide +kernel⟩
private def C39 : PLift (caseOK 3 3 1 41 4 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 3 3 1 41 5 = true) := ⟨by decide +kernel⟩
private def C41 : PLift (caseOK 3 3 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH42 : qsR 3 3 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 3 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C22.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O37)
    · exact C38.down
    · exact C39.down
    · exact C40.down
    · exact C41.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 3 3 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS43 : PLift (qsR 3 3 1 43 10 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 3 3 1 = true) := ⟨box_of XB20.down (qs_cutA 19 (qs_split 25 9 10 (qs_split 25 8 1 QS21.down QH42) QS43.down) (by decide +kernel))⟩

private def X43 : PLift (boxOK 3 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 3 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 3 3 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB44 : PLift (baseB 3 4 1 = true) := ⟨by decide +kernel⟩
private def QS45 : PLift (qsR 3 4 1 25 8 = true) := ⟨by decide +kernel⟩
private def C46 : PLift (caseOK 3 4 1 41 1 = true) := ⟨by decide +kernel⟩
private def T47 : PLift (qloop (gBB 3) 4 99979 87 9278549110 203855435520 107775470943 = true) := ⟨by decide +kernel⟩
private def S48 : PLift (segQ (gBB 3) 4 9278549110 203855435520 107775470943 14 59 = true) := ⟨by decide +kernel⟩
private def S49 : PLift (segQ (gBB 3) 4 9278549110 203855435520 107775470943 7 45 = true) := ⟨by decide +kernel⟩
private lemma O50 : gBB 4 45 9278549110 203855435520 107775470943 = true :=
  gBB_succ (k := 3) (qsg 7 99993 45 S49.down (qsg 14 99979 59 S48.down T47.down))

private def H51 : PLift ((gtest 8770416805440 4634345250549 || gBB 4 45 215780211 8770416805440 4634345250549) = true) := ⟨by decide +kernel⟩
private def E52 : PLift (eloop (gBB 4) 5 43 398977611730 4633078080 2506406301 98 79507 81400 = true) := ⟨by decide +kernel⟩
private def T53 : PLift (qloop (gBB 4) 5 99985 73 398977611730 4633078080 2506406301 = true) := ⟨by decide +kernel⟩
private def S54 : PLift (segQ (gBB 4) 5 398977611730 4633078080 2506406301 14 45 = true) := ⟨by decide +kernel⟩
private lemma O55 : gBB 5 43 398977611730 4633078080 2506406301 = true :=
  gBB_succ (k := 4) (qsg 1 99999 43 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 398977611730) (num := 4633078080) (den := 2506406301) (q := 43) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 398977611730) (num := 4633078080) (den := 2506406301) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 203855435520 107775470943) O50) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 398977611730) (num := 4633078080) (den := 2506406301) (n := 98) (pw := 1849) (s := 1893) H51.down E52.down))) (qsg 14 99985 45 S54.down T53.down))

private def C56 : PLift (caseOK 3 4 1 41 3 = true) := ⟨by decide +kernel⟩
private def C57 : PLift (caseOK 3 4 1 41 4 = true) := ⟨by decide +kernel⟩
private def C58 : PLift (caseOK 3 4 1 41 5 = true) := ⟨by decide +kernel⟩
private def C59 : PLift (caseOK 3 4 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH60 : qsR 3 4 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 4 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C46.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O55)
    · exact C56.down
    · exact C57.down
    · exact C58.down
    · exact C59.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 3 4 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS61 : PLift (qsR 3 4 1 43 10 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 3 4 1 = true) := ⟨box_of XB44.down (qs_cutA 19 (qs_split 25 9 10 (qs_split 25 8 1 QS45.down QH60) QS61.down) (by decide +kernel))⟩

private def X47 : PLift (boxOK 3 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 3 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 3 4 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X50 : PLift (boxOK 3 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 3 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 3 5 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X53 : PLift (boxOK 3 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 3 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 3 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 3 7 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X57 : PLift (boxOK 3 8 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X58 : PLift (boxOK 3 9 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB62 : PLift (baseB 4 1 1 = true) := ⟨by decide +kernel⟩
private def QS63 : PLift (qsR 4 1 1 25 8 = true) := ⟨by decide +kernel⟩
private def C64 : PLift (caseOK 4 1 1 41 1 = true) := ⟨by decide +kernel⟩
private def T65 : PLift (qloop (gBB 4) 5 99990 63 45616440274554 40028736 21921921 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 4) 5 45616440274554 40028736 21921921 8 47 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segQ (gBB 4) 5 45616440274554 40028736 21921921 2 43 = true) := ⟨by decide +kernel⟩
private lemma O68 : gBB 5 43 45616440274554 40028736 21921921 = true :=
  gBB_succ (k := 4) (qsg 2 99998 43 S67.down (qsg 8 99990 47 S66.down T65.down))

private def C69 : PLift (caseOK 4 1 1 41 3 = true) := ⟨by decide +kernel⟩
private def C70 : PLift (caseOK 4 1 1 41 4 = true) := ⟨by decide +kernel⟩
private def C71 : PLift (caseOK 4 1 1 41 5 = true) := ⟨by decide +kernel⟩
private def C72 : PLift (caseOK 4 1 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH73 : qsR 4 1 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 1 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C64.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O68)
    · exact C69.down
    · exact C70.down
    · exact C71.down
    · exact C72.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 4 1 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS74 : PLift (qsR 4 1 1 43 7 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB62.down (qs_cutA 16 (qs_split 25 9 7 (qs_split 25 8 1 QS63.down QH73) QS74.down) (by decide +kernel))⟩

private def X60 : PLift (boxOK 4 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 4 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 4 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 4 1 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB75 : PLift (baseB 4 2 1 = true) := ⟨by decide +kernel⟩
private def QS76 : PLift (qsR 4 2 1 25 8 = true) := ⟨by decide +kernel⟩
private def C77 : PLift (caseOK 4 2 1 41 1 = true) := ⟨by decide +kernel⟩
private def T78 : PLift (qloop (gBB 3) 4 99974 97 151549635463 12549008736 6598498221 = true) := ⟨by decide +kernel⟩
private def S79 : PLift (segQ (gBB 3) 4 151549635463 12549008736 6598498221 15 67 = true) := ⟨by decide +kernel⟩
private def S80 : PLift (segQ (gBB 3) 4 151549635463 12549008736 6598498221 11 45 = true) := ⟨by decide +kernel⟩
private lemma O81 : gBB 4 45 151549635463 12549008736 6598498221 = true :=
  gBB_succ (k := 3) (qsg 11 99989 45 S80.down (qsg 15 99974 67 S79.down T78.down))

private def H82 : PLift ((gtest 539892580392 283735423503 || gBB 4 45 3524410127 539892580392 283735423503) = true) := ⟨by decide +kernel⟩
private def E83 : PLift (eloop (gBB 4) 5 43 6516634324936 285204744 153453447 98 79507 81400 = true) := ⟨by decide +kernel⟩
private def T84 : PLift (qloop (gBB 4) 5 99982 79 6516634324936 285204744 153453447 = true) := ⟨by decide +kernel⟩
private def S85 : PLift (segQ (gBB 4) 5 6516634324936 285204744 153453447 17 45 = true) := ⟨by decide +kernel⟩
private lemma O86 : gBB 5 43 6516634324936 285204744 153453447 = true :=
  gBB_succ (k := 4) (qsg 1 99999 43 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 6516634324936) (num := 285204744) (den := 153453447) (q := 43) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 6516634324936) (num := 285204744) (den := 153453447) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 12549008736 6598498221) O81) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 6516634324936) (num := 285204744) (den := 153453447) (n := 98) (pw := 1849) (s := 1893) H82.down E83.down))) (qsg 17 99982 45 S85.down T84.down))

private def C87 : PLift (caseOK 4 2 1 41 3 = true) := ⟨by decide +kernel⟩
private def C88 : PLift (caseOK 4 2 1 41 4 = true) := ⟨by decide +kernel⟩
private def C89 : PLift (caseOK 4 2 1 41 5 = true) := ⟨by decide +kernel⟩
private def C90 : PLift (caseOK 4 2 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH91 : qsR 4 2 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C77.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O86)
    · exact C87.down
    · exact C88.down
    · exact C89.down
    · exact C90.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 4 2 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS92 : PLift (qsR 4 2 1 43 12 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 4 2 1 = true) := ⟨box_of XB75.down (qs_cutA 21 (qs_split 25 9 12 (qs_split 25 8 1 QS76.down QH91) QS92.down) (by decide +kernel))⟩

private def X65 : PLift (boxOK 4 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 4 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 4 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 4 2 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB93 : PLift (baseB 4 3 1 = true) := ⟨by decide +kernel⟩
private def QS94 : PLift (qsR 4 3 1 25 8 = true) := ⟨by decide +kernel⟩
private def C95 : PLift (caseOK 4 3 1 41 1 = true) := ⟨by decide +kernel⟩
private def T96 : PLift (qloop (gBB 2) 3 99951 147 460637189 4227034521600 2170905914709 = true) := ⟨by decide +kernel⟩
private def S97 : PLift (segQ (gBB 2) 3 460637189 4227034521600 2170905914709 34 79 = true) := ⟨by decide +kernel⟩
private def S98 : PLift (segQ (gBB 2) 3 460637189 4227034521600 2170905914709 15 49 = true) := ⟨by decide +kernel⟩
private lemma O99 : gBB 3 49 460637189 4227034521600 2170905914709 = true :=
  gBB_succ (k := 2) (qsg 15 99985 49 S98.down (qsg 34 99951 79 S97.down T96.down))

private def H100 : PLift ((gtest 198758685734400 102032577991323 || gBB 3 49 9800791 198758685734400 102032577991323) = true) := ⟨by decide +kernel⟩
private def E101 : PLift (eloop (gBB 3) 4 47 21649947923 88063219200 46189487547 98 103823 106080 = true) := ⟨by decide +kernel⟩
private def T102 : PLift (qloop (gBB 2) 3 99967 127 366948269 5283793152000 2725179765273 = true) := ⟨by decide +kernel⟩
private def S103 : PLift (segQ (gBB 2) 3 366948269 5283793152000 2725179765273 27 73 = true) := ⟨by decide +kernel⟩
private def S104 : PLift (segQ (gBB 2) 3 366948269 5283793152000 2725179765273 6 61 = true) := ⟨by decide +kernel⟩
private lemma O105 : gBB 3 61 366948269 5283793152000 2725179765273 = true :=
  gBB_succ (k := 2) (qsg 6 99994 61 S104.down (qsg 27 99967 73 S103.down T102.down))

private def E106 : PLift (eloop (gBB 3) 4 59 21649947923 88063219200 46189487547 99 3481 3541 = true) := ⟨by decide +kernel⟩
private def T107 : PLift (qloop (gBB 2) 3 99969 125 354917179 5459919590400 2817558740367 = true) := ⟨by decide +kernel⟩
private def S108 : PLift (segQ (gBB 2) 3 354917179 5459919590400 2817558740367 23 79 = true) := ⟨by decide +kernel⟩
private def S109 : PLift (segQ (gBB 2) 3 354917179 5459919590400 2817558740367 8 63 = true) := ⟨by decide +kernel⟩
private lemma O110 : gBB 3 63 354917179 5459919590400 2817558740367 = true :=
  gBB_succ (k := 2) (qsg 8 99992 63 S109.down (qsg 23 99969 79 S108.down T107.down))

private def E111 : PLift (eloop (gBB 3) 4 61 21649947923 88063219200 46189487547 99 3721 3783 = true) := ⟨by decide +kernel⟩
private def T112 : PLift (qloop (gBB 3) 4 99971 103 21649947923 88063219200 46189487547 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 3) 4 21649947923 88063219200 46189487547 20 63 = true) := ⟨by decide +kernel⟩
private def S114 : PLift (segQ (gBB 3) 4 21649947923 88063219200 46189487547 5 49 = true) := ⟨by decide +kernel⟩
private def S115 : PLift (segQ (gBB 3) 4 21649947923 88063219200 46189487547 1 45 = true) := ⟨by decide +kernel⟩
private lemma O116 : gBB 4 45 21649947923 88063219200 46189487547 = true :=
  gBB_succ (k := 3) (qsg 1 99999 45 S115.down (qsg 1 99998 47 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 21649947923) (num := 88063219200) (den := 46189487547) (q := 47) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 21649947923) (num := 88063219200) (den := 46189487547) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 4227034521600 2170905914709) O99) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 21649947923) (num := 88063219200) (den := 46189487547) (n := 98) (pw := 2209) (s := 2257) H100.down E101.down))) (qsg 5 99993 49 S114.down (qsg 1 99992 59 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 21649947923) (num := 88063219200) (den := 46189487547) (q := 59) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 21649947923) (num := 88063219200) (den := 46189487547) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 5283793152000 2725179765273) O105) E106.down)) (qsg 1 99991 61 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 21649947923) (num := 88063219200) (den := 46189487547) (q := 61) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 61) (cap := 21649947923) (num := 88063219200) (den := 46189487547) (n := 99) (pw := 61) (s := 62) (rec_ok (a := gtest 5459919590400 2817558740367) O110) E111.down)) (qsg 20 99971 63 S113.down T112.down))))))

private def H117 : PLift ((gtest 3788719862400 1986147964521 || gBB 4 45 503487161 3788719862400 1986147964521) = true) := ⟨by decide +kernel⟩
private def E118 : PLift (eloop (gBB 4) 5 43 930947760705 2001436800 1074174129 98 79507 81400 = true) := ⟨by decide +kernel⟩
private def T119 : PLift (qloop (gBB 3) 4 99975 99 19807399163 96068966400 50486184063 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 3) 4 19807399163 96068966400 50486184063 13 73 = true) := ⟨by decide +kernel⟩
private def S121 : PLift (segQ (gBB 3) 4 19807399163 96068966400 50486184063 12 49 = true) := ⟨by decide +kernel⟩
private lemma O122 : gBB 4 49 19807399163 96068966400 50486184063 = true :=
  gBB_succ (k := 3) (qsg 12 99988 49 S121.down (qsg 13 99975 73 S120.down T119.down))

private def H123 : PLift ((gtest 4517242857600 2372850650961 || gBB 4 49 421434024 4517242857600 2372850650961) = true) := ⟨by decide +kernel⟩
private def E124 : PLift (eloop (gBB 4) 5 47 930947760705 2001436800 1074174129 98 103823 106080 = true) := ⟨by decide +kernel⟩
private def T125 : PLift (qloop (gBB 4) 5 99981 81 930947760705 2001436800 1074174129 = true) := ⟨by decide +kernel⟩
private def S126 : PLift (segQ (gBB 4) 5 930947760705 2001436800 1074174129 16 49 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 4) 5 930947760705 2001436800 1074174129 1 45 = true) := ⟨by decide +kernel⟩
private lemma O128 : gBB 5 43 930947760705 2001436800 1074174129 = true :=
  gBB_succ (k := 4) (qsg 1 99999 43 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 930947760705) (num := 2001436800) (den := 1074174129) (q := 43) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 930947760705) (num := 2001436800) (den := 1074174129) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 88063219200 46189487547) O116) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 930947760705) (num := 2001436800) (den := 1074174129) (n := 98) (pw := 1849) (s := 1893) H117.down E118.down))) (qsg 1 99998 45 S127.down (qsg 1 99997 47 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 930947760705) (num := 2001436800) (den := 1074174129) (q := 47) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 47) (cap := 930947760705) (num := 2001436800) (den := 1074174129) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 96068966400 50486184063) O122) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 47) (cap := 930947760705) (num := 2001436800) (den := 1074174129) (n := 98) (pw := 2209) (s := 2257) H123.down E124.down))) (qsg 16 99981 49 S126.down T125.down))))

private def C129 : PLift (caseOK 4 3 1 41 3 = true) := ⟨by decide +kernel⟩
private def C130 : PLift (caseOK 4 3 1 41 4 = true) := ⟨by decide +kernel⟩
private def C131 : PLift (caseOK 4 3 1 41 5 = true) := ⟨by decide +kernel⟩
private def C132 : PLift (caseOK 4 3 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH133 : qsR 4 3 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 3 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C95.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O128)
    · exact C129.down
    · exact C130.down
    · exact C131.down
    · exact C132.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 4 3 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS134 : PLift (qsR 4 3 1 43 13 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB93.down (qs_cutA 22 (qs_split 25 9 13 (qs_split 25 8 1 QS94.down QH133) QS134.down) (by decide +kernel))⟩

private def X70 : PLift (boxOK 4 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 4 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 4 3 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X73 : PLift (boxOK 4 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 4 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 4 4 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X76 : PLift (boxOK 4 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 4 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 4 5 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X79 : PLift (boxOK 4 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 4 6 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X81 : PLift (boxOK 4 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 4 7 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X83 : PLift (boxOK 4 8 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X84 : PLift (boxOK 5 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 5 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 5 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 5 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 5 1 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X89 : PLift (boxOK 5 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 5 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 5 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 5 2 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X93 : PLift (boxOK 5 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 5 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 5 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 5 3 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X97 : PLift (boxOK 5 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 5 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 5 4 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X100 : PLift (boxOK 5 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 5 5 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X102 : PLift (boxOK 5 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 5 6 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X104 : PLift (boxOK 5 7 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X105 : PLift (boxOK 5 8 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB135 : PLift (baseB 6 1 1 = true) := ⟨by decide +kernel⟩
private def QS136 : PLift (qsR 6 1 1 25 8 = true) := ⟨by decide +kernel⟩
private def C137 : PLift (caseOK 6 1 1 41 1 = true) := ⟨by decide +kernel⟩
private def T138 : PLift (qloop (gBB 4) 5 99989 65 5068493363839 361581888 197297289 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 4) 5 5068493363839 361581888 197297289 9 47 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 4) 5 5068493363839 361581888 197297289 2 43 = true) := ⟨by decide +kernel⟩
private lemma O141 : gBB 5 43 5068493363839 361581888 197297289 = true :=
  gBB_succ (k := 4) (qsg 2 99998 43 S140.down (qsg 9 99989 47 S139.down T138.down))

private def C142 : PLift (caseOK 6 1 1 41 3 = true) := ⟨by decide +kernel⟩
private def C143 : PLift (caseOK 6 1 1 41 4 = true) := ⟨by decide +kernel⟩
private def C144 : PLift (caseOK 6 1 1 41 5 = true) := ⟨by decide +kernel⟩
private def C145 : PLift (caseOK 6 1 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH146 : qsR 6 1 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 1 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C137.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O141)
    · exact C142.down
    · exact C143.down
    · exact C144.down
    · exact C145.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 6 1 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS147 : PLift (qsR 6 1 1 43 8 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 6 1 1 = true) := ⟨box_of XB135.down (qs_cutA 17 (qs_split 25 9 8 (qs_split 25 8 1 QS136.down QH146) QS147.down) (by decide +kernel))⟩

private def X107 : PLift (boxOK 6 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 6 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 6 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 6 1 5 = true) := ⟨box_ofA (by decide +kernel)⟩
private def XB148 : PLift (baseB 6 2 1 = true) := ⟨by decide +kernel⟩
private def QS149 : PLift (qsR 6 2 1 25 8 = true) := ⟨by decide +kernel⟩
private def C150 : PLift (caseOK 6 2 1 41 1 = true) := ⟨by decide +kernel⟩
private def T151 : PLift (qloop (gBB 3) 4 99970 105 16838848384 113355921888 59386483989 = true) := ⟨by decide +kernel⟩
private def S152 : PLift (segQ (gBB 3) 4 16838848384 113355921888 59386483989 19 67 = true) := ⟨by decide +kernel⟩
private def S153 : PLift (segQ (gBB 3) 4 16838848384 113355921888 59386483989 11 45 = true) := ⟨by decide +kernel⟩
private lemma O154 : gBB 4 45 16838848384 113355921888 59386483989 = true :=
  gBB_succ (k := 3) (qsg 11 99989 45 S153.down (qsg 19 99970 67 S152.down T151.down))

private def H155 : PLift ((gtest 4876880912136 2553618811527 || gBB 4 45 391601125 4876880912136 2553618811527) = true) := ⟨by decide +kernel⟩
private def E156 : PLift (eloop (gBB 4) 5 43 724070480548 2576270952 1381081023 98 79507 81400 = true) := ⟨by decide +kernel⟩
private def T157 : PLift (qloop (gBB 4) 5 99980 83 724070480548 2576270952 1381081023 = true) := ⟨by decide +kernel⟩
private def S158 : PLift (segQ (gBB 4) 5 724070480548 2576270952 1381081023 19 45 = true) := ⟨by decide +kernel⟩
private lemma O159 : gBB 5 43 724070480548 2576270952 1381081023 = true :=
  gBB_succ (k := 4) (qsg 1 99999 43 (seg_one1 (rec := (gBB 4)) (j := 5) (cap := 724070480548) (num := 2576270952) (den := 1381081023) (q := 43) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 724070480548) (num := 2576270952) (den := 1381081023) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 113355921888 59386483989) O154) (eloop_cons (rec := (gBB 4)) (j := 5) (q := 43) (cap := 724070480548) (num := 2576270952) (den := 1381081023) (n := 98) (pw := 1849) (s := 1893) H155.down E156.down))) (qsg 19 99980 45 S158.down T157.down))

private def C160 : PLift (caseOK 6 2 1 41 3 = true) := ⟨by decide +kernel⟩
private def C161 : PLift (caseOK 6 2 1 41 4 = true) := ⟨by decide +kernel⟩
private def C162 : PLift (caseOK 6 2 1 41 5 = true) := ⟨by decide +kernel⟩
private def C163 : PLift (caseOK 6 2 1 41 6 = true) := ⟨by decide +kernel⟩
private lemma QH164 : qsR 6 2 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C150.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O159)
    · exact C160.down
    · exact C161.down
    · exact C162.down
    · exact C163.down
  show (smallDiv 41 || (List.range' 1 6).all (fun e => caseOK 6 2 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS165 : PLift (qsR 6 2 1 43 13 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB148.down (qs_cutA 22 (qs_split 25 9 13 (qs_split 25 8 1 QS149.down QH164) QS165.down) (by decide +kernel))⟩

private def X112 : PLift (boxOK 6 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 6 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 6 2 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X115 : PLift (boxOK 6 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 6 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 6 3 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X118 : PLift (boxOK 6 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 6 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 6 4 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X121 : PLift (boxOK 6 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 6 5 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X123 : PLift (boxOK 6 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 6 7 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X125 : PLift (boxOK 7 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 7 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 7 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 7 1 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X129 : PLift (boxOK 7 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 7 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 7 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 7 2 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X133 : PLift (boxOK 7 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 7 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 7 3 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X136 : PLift (boxOK 7 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 7 4 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X138 : PLift (boxOK 7 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 7 5 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X140 : PLift (boxOK 7 6 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X141 : PLift (boxOK 8 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 8 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 8 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 8 1 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X145 : PLift (boxOK 8 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 8 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 8 2 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X148 : PLift (boxOK 8 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 8 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 8 3 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X151 : PLift (boxOK 8 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 8 4 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X153 : PLift (boxOK 8 5 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X154 : PLift (boxOK 8 6 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X155 : PLift (boxOK 9 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 9 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 9 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 9 1 4 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X159 : PLift (boxOK 9 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 9 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 9 2 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X162 : PLift (boxOK 9 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 9 3 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X164 : PLift (boxOK 9 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 9 4 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X166 : PLift (boxOK 9 5 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X167 : PLift (boxOK 10 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 10 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 10 1 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X170 : PLift (boxOK 10 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 10 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 10 2 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X173 : PLift (boxOK 10 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 10 3 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X175 : PLift (boxOK 10 4 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X176 : PLift (boxOK 10 5 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X177 : PLift (boxOK 11 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 11 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 11 1 3 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X180 : PLift (boxOK 11 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 11 2 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X182 : PLift (boxOK 11 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 11 3 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X184 : PLift (boxOK 11 4 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X185 : PLift (boxOK 12 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 12 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 12 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 12 2 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X189 : PLift (boxOK 12 3 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X190 : PLift (boxOK 12 4 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X191 : PLift (boxOK 13 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 13 1 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X193 : PLift (boxOK 13 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 13 3 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X195 : PLift (boxOK 14 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 14 1 2 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X197 : PLift (boxOK 14 2 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X198 : PLift (boxOK 14 3 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X199 : PLift (boxOK 15 1 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X200 : PLift (boxOK 15 2 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X201 : PLift (boxOK 16 1 1 = true) := ⟨box_ofA (by decide +kernel)⟩
private def X202 : PLift (boxOK 17 1 1 = true) := ⟨box_ofA (by decide +kernel)⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2] => boxOK b0 b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2] => decide (PF b0 b1 b2 * 25932666375 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 7, 1], [2, 7, 2], [2, 8, 1], [2, 8, 2], [2, 9, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [2, b1, b2]))

private def cover2 : PLift ((allB2).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv2 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 2 b1 b2 < 2 * PF 2 b1 b2) (hs : PF 2 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 2 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 1 ≤ PF 2 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 10 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 2 1 7 ≤ PF 2 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 7 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [2, b1, b2] ∈ allB2 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [2, b1, b2] ∈ liveL0 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 [2, b1, b2] hlv

private def liveL1 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 6, 1], [3, 6, 2], [3, 7, 1], [3, 7, 2], [3, 8, 1], [3, 9, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [3, b1, b2]))

private def cover3 : PLift ((allB3).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 3 b1 b2 < 2 * PF 3 b1 b2) (hs : PF 3 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 3 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 7 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 7 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [3, b1, b2] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [3, b1, b2] ∈ liveL1 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [3, b1, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 6, 1], [4, 6, 2], [4, 7, 1], [4, 7, 2], [4, 8, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [4, b1, b2]))

private def cover4 : PLift ((allB4).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 4 b1 b2 < 2 * PF 4 b1 b2) (hs : PF 4 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 4 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 1 6 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 6 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [4, b1, b2] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [4, b1, b2] ∈ liveL2 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [4, b1, b2] hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 5, 1], [5, 5, 2], [5, 6, 1], [5, 6, 2], [5, 7, 1], [5, 8, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [5, b1, b2]))

private def cover5 : PLift ((allB5).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 5 b1 b2 < 2 * PF 5 b1 b2) (hs : PF 5 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 5 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 1 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 9 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 6 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 6 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [5, b1, b2] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [5, b1, b2] ∈ liveL3 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [5, b1, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 5, 1], [6, 5, 2], [6, 6, 1], [6, 7, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [6, b1, b2]))

private def cover6 : PLift ((allB6).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 6 b1 b2 < 2 * PF 6 b1 b2) (hs : PF 6 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 6 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [6, b1, b2] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [6, b1, b2] ∈ liveL4 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [6, b1, b2] hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 4, 1], [7, 4, 2], [7, 5, 1], [7, 5, 2], [7, 6, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [7, b1, b2]))

private def cover7 : PLift ((allB7).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 7 b1 b2 < 2 * PF 7 b1 b2) (hs : PF 7 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 7 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 7 1 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 7 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 5 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 5 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [7, b1, b2] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [7, b1, b2] ∈ liveL5 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [7, b1, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 4, 1], [8, 4, 2], [8, 5, 1], [8, 6, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [8, b1, b2]))

private def cover8 : PLift ((allB8).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 8 b1 b2 < 2 * PF 8 b1 b2) (hs : PF 8 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 8 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 1 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 7 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [8, b1, b2] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [8, b1, b2] ∈ liveL6 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [8, b1, b2] hlv

private def liveL7 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 3, 1], [9, 3, 2], [9, 4, 1], [9, 4, 2], [9, 5, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [9, b1, b2]))

private def cover9 : PLift ((allB9).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 9 b1 b2 < 2 * PF 9 b1 b2) (hs : PF 9 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 9 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 6 1 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 6 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 5 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 5 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [9, b1, b2] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [9, b1, b2] ∈ liveL7 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [9, b1, b2] hlv

private def liveL8 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 2, 1], [10, 2, 2], [10, 2, 3], [10, 3, 1], [10, 3, 2], [10, 4, 1], [10, 5, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [10, b1, b2]))

private def cover10 : PLift ((allB10).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 10 b1 b2 < 2 * PF 10 b1 b2) (hs : PF 10 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 10 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 1 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 6 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [10, b1, b2] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [10, b1, b2] ∈ liveL8 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [10, b1, b2] hlv

private def liveL9 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 1, 3], [11, 2, 1], [11, 2, 2], [11, 3, 1], [11, 3, 2], [11, 4, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [11, b1, b2]))

private def cover11 : PLift ((allB11).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 11 b1 b2 < 2 * PF 11 b1 b2) (hs : PF 11 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 11 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 5 1 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 5 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 4 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 4 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [11, b1, b2] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [11, b1, b2] ∈ liveL9 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [11, b1, b2] hlv

private def liveL10 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 2, 1], [12, 2, 2], [12, 3, 1], [12, 4, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [12, b1, b2]))

private def cover12 : PLift ((allB12).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 12 b1 b2 < 2 * PF 12 b1 b2) (hs : PF 12 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 12 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 1 3 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 3 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [12, b1, b2] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [12, b1, b2] ∈ liveL10 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [12, b1, b2] hlv

private def liveL11 : List (List ℕ) :=
  [[13, 1, 1], [13, 1, 2], [13, 2, 1], [13, 3, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [13, b1, b2]))

private def cover13 : PLift ((allB13).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 13 b1 b2 < 2 * PF 13 b1 b2) (hs : PF 13 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 13 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 4 1 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 4 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 3 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 3 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [13, b1, b2] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [13, b1, b2] ∈ liveL11 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [13, b1, b2] hlv

private def liveL12 : List (List ℕ) :=
  [[14, 1, 1], [14, 1, 2], [14, 2, 1], [14, 3, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [14, b1, b2]))

private def cover14 : PLift ((allB14).filter liveP = liveL12) := ⟨by decide +kernel⟩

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
  have hlv : [14, b1, b2] ∈ liveL12 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [14, b1, b2] hlv

private def liveL13 : List (List ℕ) :=
  [[15, 1, 1], [15, 2, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, fun _ h => nomatch h⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [15, b1, b2]))

private def cover15 : PLift ((allB15).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 15 b1 b2 < 2 * PF 15 b1 b2) (hs : PF 15 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 15 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 3 1 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 3 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 1 2 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 2 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [15, b1, b2] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [15, b1, b2] ∈ liveL13 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [15, b1, b2] hlv

private def liveL14 : List (List ℕ) :=
  [[16, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X201.down, fun _ h => nomatch h⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [16, b1, b2]))

private def cover16 : PLift ((allB16).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 16 b1 b2 < 2 * PF 16 b1 b2) (hs : PF 16 b1 b2 * 25932666375 < 10 ^ 21) : boxOK 16 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 2 1 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 2 1 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 2 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 2 * 25932666375 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 25932666375 k1
    omega
  have hm : [16, b1, b2] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [16, b1, b2] ∈ liveL14 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [16, b1, b2] hlv

private def liveL15 : List (List ℕ) :=
  [[17, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X202.down, fun _ h => nomatch h⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [17, b1, b2]))

private def cover17 : PLift ((allB17).filter liveP = liveL15) := ⟨by decide +kernel⟩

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
  have hlv : [17, b1, b2] ∈ liveL15 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [17, b1, b2] hlv

private lemma box_all {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b0 b1 b2 * 25932666375 < 10 ^ 21) : boxOK b0 b1 b2 = true := by
  have u0 : b0 ≤ 17 := by
    by_contra hc
    have k1 : PF 18 1 1 ≤ PF b0 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 1 * 25932666375 := by norm_num [PF]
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
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 q e : ℕ} (h : qsOK b0 b1 b2 = true) (hq : q.Prime) (hlo : 25 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 1449 ≤ PF b0 b1 b2) : caseOK b0 b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 347 := by
    by_contra hc
    have k1 : 348 * RQ 348 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 1449 * (q * RQ q) ≤ PF b0 b1 b2 * q ^ e * RQ q := by
      calc 1449 * (q * RQ q) = 1449 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 1449 * (348 * RQ 348) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 1449 k1
    omega
  have heq : e ≤ 6 := by
    by_contra hc
    have k1 : 25 ^ 7 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 1449 * 25 ^ 7 * RQ 25 ≤ PF b0 b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 1449 * 25 ^ 7 * RQ 25 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 25 162 2 := List.mem_range'.mpr ⟨(q - 25) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 q e : ℕ} (h : caseOK b0 b1 b2 q e = true) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 q = false) :
    SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 5 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 5 ∨ 2 * (PF b0 b1 b2 * q ^ e) ≤ SF b0 b1 b2 * sigmaPE q e ∨ (5 * q + 52 ≤ PF b0 b1 b2 ∧ stg (PF b0 b1 b2 * q ^ e) (SF b0 b1 b2 * sigmaPE q e) q = true ∧ (
    (21 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) = true) ∨
    gBB 5 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] using h

private lemma box_dec {b0 b1 b2 : ℕ} (h : boxOK b0 b1 b2 = true) (hs : PF b0 b1 b2 * 25932666375 < 10 ^ 21) :
    2 * PF b0 b1 b2 ≤ SF b0 b1 b2 ∨ (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (23, b2)] = true ∧ qsOK b0 b1 b2 = true) ∨ qsA b0 b1 b2 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] using h

private lemma qsA_dec {b0 b1 b2 q e : ℕ} (h : qsA b0 b1 b2 = true) (hq : q.Prime) (hlo : 25 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 1449 ≤ PF b0 b1 b2) : caseA b0 b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 347 := by
    by_contra hc
    have k1 : 348 * RQ 348 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 1449 * (q * RQ q) ≤ PF b0 b1 b2 * q ^ e * RQ q := by
      calc 1449 * (q * RQ q) = 1449 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 1449 * (348 * RQ 348) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 1449 k1
    omega
  have heq : e ≤ 6 := by
    by_contra hc
    have k1 : 25 ^ 7 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 1449 * 25 ^ 7 * RQ 25 ≤ PF b0 b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 1449 * 25 ^ 7 * RQ 25 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 25 162 2 := List.mem_range'.mpr ⟨(q - 25) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma caseA_dec {b0 b1 b2 q e : ℕ} (h : caseA b0 b1 b2 q e = true) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 q = false) :
    SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 5 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 5 ∨ 2 * (PF b0 b1 b2 * q ^ e) ≤ SF b0 b1 b2 * sigmaPE q e := by
  unfold caseA at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] using h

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
  have M1 : 1449 * 25 ≤ PF b0 b1 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 25 ≤ q1 ^ f1 by omega)
  have M2 : 1449 * 25 * 27 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 27 ≤ q2 ^ f2 by omega)
  have M3 : 1449 * 25 * 27 * 29 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 29 ≤ q3 ^ f3 by omega)
  have M4 : 1449 * 25 * 27 * 29 * 31 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 31 ≤ q4 ^ f4 by omega)
  have M5 : 1449 * 25 * 27 * 29 * 31 * 33 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 33 ≤ q5 ^ f5 by omega)
  have M6 : 1449 * 25 * 27 * 29 * 31 * 33 * 35 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul M5 (show 35 ≤ q6 ^ f6 by omega)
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
  rcases box_dec (box_all hb0 hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩ | hqa
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  swap
  · have hcA := caseA_dec (qsA_dec hqa hp1 l1 hodd hf1 s1 hP) s1 hcov
    have hσ1 : ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d = SF b0 b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
    rcases hcA with hcut | hnd
    · have ht : tailA 5 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
      rw [← hσ1] at hcut
      exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
    · have hd1 : PF b0 b1 b2 * q1 ^ f1 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _) _
      have hd2 : PF b0 b1 b2 * q1 ^ f1 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
      have := Nat.le_of_dvd hApos hd2
      exact nd_contra hdef (d := PF b0 b1 b2 * q1 ^ f1) hd1 (by omega) (by rw [hσ1]; exact hnd)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d = SF b0 b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | hnd | ⟨hk1, hstg, hcase⟩
  · have ht : tailA 5 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  · have hd1 : PF b0 b1 b2 * q1 ^ f1 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _) _
    have hd2 : PF b0 b1 b2 * q1 ^ f1 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
    have := Nat.le_of_dvd hApos hd2
    exact nd_contra hdef (d := PF b0 b1 b2 * q1 ^ f1) hd1 (by omega) (by rw [hσ1]; exact hnd)
  obtain ⟨hst1, hst2, hst3, hst4, hst5⟩ := stg_dec hstg
  have Mp1 : PF b0 b1 b2 * q1 ^ f1 ≤ PF b0 b1 b2 * q1 ^ f1 := le_refl _
  have Mp2 : PF b0 b1 b2 * q1 ^ f1 * (q1 + 2) ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul Mp1 (show q1 + 2 ≤ q2 ^ f2 by omega)
  have Mp3 : PF b0 b1 b2 * q1 ^ f1 * (q1 + 2) * (q1 + 4) ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul Mp2 (show q1 + 4 ≤ q3 ^ f3 by omega)
  have Mp4 : PF b0 b1 b2 * q1 ^ f1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul Mp3 (show q1 + 6 ≤ q4 ^ f4 by omega)
  have Mp5 : PF b0 b1 b2 * q1 ^ f1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul Mp4 (show q1 + 8 ≤ q5 ^ f5 by omega)
  have hs1 : 5 * q2 + 52 ≤ PF b0 b1 b2 * q1 ^ f1 := by
    rcases hst1 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz1 Mp1 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q2 → tailA 5 lo (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hlo, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
      have hmid : (∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d) * (PF b0 b1 b2 * q1 ^ f1 * 1) ≤ (∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d) * (PF b0 b1 b2 * q1 ^ f1 * 1) := le_rfl
      exact ab_stage Mp1 hcon hm ht (Nat.mul_pos (hPpos) (pow_pos z1 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (Nat.one_pos) hmid (by rw [hσ1]; exact hz) hw.1
  have hs2 : 5 * q3 + 52 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := by
    rcases hst2 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz2 Mp2 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q3 → tailA 4 lo (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q3, f3, hp3, hlo, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
      have htm : tailA 0 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2) := by
        simp only [tailA]
        exact ⟨q2, f2, rfl, hp2, hc2, nd2, hf2⟩
      have hmid := tail_sigA 0 (q1 + 2) _ _ htm (Nat.mul_pos hPpos (pow_pos z1 _)) (q1 + 2) (by omega) le_rfl
      exact ab_stage Mp2 hcon hm ht (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (tD_pos _ _ (by omega)) hmid (by rw [hσ1]; exact hz) hw.1
  have hs3 : 5 * q4 + 52 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    rcases hst3 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz3 Mp3 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q4 → tailA 3 lo (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q4, f4, hp4, hlo, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
      have htm : tailA 1 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, rfl, hp3, hc3, nd3, hf3⟩
      have hmid := tail_sigA 1 (q1 + 2) _ _ htm (Nat.mul_pos hPpos (pow_pos z1 _)) (q1 + 2) (by omega) le_rfl
      exact ab_stage Mp3 hcon hm ht (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (tD_pos _ _ (by omega)) hmid (by rw [hσ1]; exact hz) hw.1
  have hs4 : 5 * q5 + 52 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
    rcases hst4 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz4 Mp4 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q5 → tailA 2 lo (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q5, f5, hp5, hlo, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
      have htm : tailA 2 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
      have hmid := tail_sigA 2 (q1 + 2) _ _ htm (Nat.mul_pos hPpos (pow_pos z1 _)) (q1 + 2) (by omega) le_rfl
      exact ab_stage Mp4 hcon hm ht (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (tD_pos _ _ (by omega)) hmid (by rw [hσ1]; exact hz) hw.1
  have hs5 : 5 * q6 + 52 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
    rcases hst5 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz5 Mp5 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q6 → tailA 1 lo (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q6, f6, hp6, hlo, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7⟩
      have htm : tailA 3 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5⟩
      have hmid := tail_sigA 3 (q1 + 2) _ _ htm (Nat.mul_pos hPpos (pow_pos z1 _)) (q1 + 2) (by omega) le_rfl
      exact ab_stage Mp5 hcon hm ht (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (tD_pos _ _ (by omega)) hmid (by rw [hσ1]; exact hz) hw.1
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      hs1 f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      hs2 f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      hs3 f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      hs4 f5
    have c5 := carry (e := f6) hp6 nd6 c4.1 c4.2
    have G6 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega)
      hs5 f6
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) _) G6.1 G6.2 hp7 nd7 (by omega) hf7 c5.1 c5.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      hs1 f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      hs2 f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      hs3 f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      hs4 f5
    have G6 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega)
      hs5 f6
    rw [← hσ1] at hbb
    have ht : tailC 5 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, hp6, hc6, nd6, hf6, q7, f7, rfl, hp7, hc7, nd7, hf7, G6.1, G6.2⟩
    have hNle : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 5 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S239S0

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, prem4, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S239S0.covB b0 b1 b2 q1 = true
  · simp only [Erdos470S239S0.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · exact prem0 [(3, b0), (7, b1), (23, b2)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 2 ≤ b0 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx1
      exact prem1 [(3, b0), (7, b1), (23, b2), (29, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem2 [(3, b0), (7, b1), (23, b2), (31, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem3 [(3, b0), (7, b1), (23, b2), (37, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · exact prem4 [(3, b0), (7, b1), (23, b2)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S239S0.covB b0 b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨⟨q7, f7⟩, _ | ⟨y8, ys⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, hc7, -, hp7, -, hf7, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S239S0.PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S239S0.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S239S0.mainC hb0 hb1 hb2 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hf1 hf2 hf3 hf4 hf5 hf6 hf7 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
