import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 39. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 18, small sums other than 2, 14, 17 come from divisors of 19425) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 6 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A13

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

/- ### Subset sums grow along a coprime prime power (threshold 18) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 18 ≤ t → t + 18 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 14, 17]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [1, 3, 5]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [5, 7]
  | 13 => [1, 5, 7]
  | 15 => [15]
  | 16 => [1, 15]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 14 => 1
  | 17 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 18 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 19425 % x = 0 ∧ x < 19425 := by decide

private lemma shift_ok : ∀ b, b < 18 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 19425 ∣ B) (hB : 19425 ≤ B) (hb : b < 18) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 19425 ≤ A) (hP0 : 19425 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 18 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 18) q
  have hml := Nat.mod_lt (t - 18) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 18 ≤ a ∧ a ≤ 2 * q + 17 ∧
      (b < 18 → bad b = false) ∧ q * b + 18 ≤ t := by
    by_cases hbad : (t - 18) / q < 18 ∧ bad ((t - 18) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 18) / q) ≤ q * 1 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 18) / q) ≤ q * ((t - 18) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 18) / q - shf ((t - 18) / q)) =
          q * ((t - 18) / q) - q * shf ((t - 18) / q) := Nat.mul_sub _ _ _
      exact ⟨18 + (t - 18) % q + q * shf ((t - 18) / q), (t - 18) / q - shf ((t - 18) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨18 + (t - 18) % q, (t - 18) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 18) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 18 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 18 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 19425 ≤ A) (hP0 : 19425 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1940/1000 -/

private lemma grow' {A q : ℕ} (hA : 19425 ≤ A) (hP0 : 19425 ∣ A) (hP : PP A)
    (hr : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1940 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1940 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 39 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 19425 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1940 * A) = 1940 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1940 * (A * q ^ e) = (1940 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 19425 ≤ A) (hP0 : 19425 ∣ A) (hP : PP A)
    (hr : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q) (hs : 3 * q + 38 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1940 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 38 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 38 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 19425 ≤ A) (hP0 : 19425 ∣ A) (hP : PP A)
    (hr0 : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 45 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 6 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 6 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 2 * r + 35 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 19425 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 19425 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 18 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 36) ||
    containedB [(18, S - P - 18)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1940 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1940 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  decide (2 * den ≤ num) || (decide (6 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (2 * min cap ((2 * A - 1) / d) + 35 + A ≤ S) &&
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
      PP A ∧ 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 19425 ≤ A → 19425 ∣ A → 45 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 6 ≤ g → holesOK g = true →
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
    2 * r + 35 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
  have hJ := Nat.mul_le_mul_left 2 hmin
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 19425 ≤ A) (hP0 : 19425 ∣ A) (hP : PP A)
    (hr0 : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 39 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 19425 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 19425 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 18 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 19425 ≤ A → 19425 ∣ A → 39 ≤ lo → 45 ≤ lo + 2 * k →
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
    have hAq : 19425 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 5^e * 7^e * 37^e times 4 further primes, the first at least 39. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 5 ^ b1 * 7 ^ b2 * 37 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 5 b1 * sigmaPE 7 b2 * sigmaPE 37 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ b1 * 7 ^ b2) (q := 37) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ b1) (q := 7) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 37 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 19425 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (19425 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 * 37 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 5 ^ b1 * 7 ^ b2 * 37 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 19425 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (19425 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 * 37 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 7 hb2)) (pow_dvd_pow 37 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b1 b2 _b3 q : ℕ) : Bool :=
  (q == 41) ||
  ((q == 43) ||
  ((b2 == 1 && decide (53 ≤ q)) ||
  ((decide (3 ≤ b1) && decide (2 ≤ b2) && decide (127 ≤ q)) ||
  ((b1 == 2 && decide (2 ≤ b2) && decide (159 ≤ q))))))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  decide (SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 2) ||
  (decide (3 * q + 38 ≤ PF b1 b2 b3) && (
  (decide (6 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)))

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 7).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 39 7511

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 3094065 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (5, b1), (7, b2), (37, b3)] && qsOK b1 b2 b3)

private lemma qs_cut {b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 39 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 b3 * (39 + 2 * c) * RQ (39 + 2 * c)) : qsOK b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 39 + 2 * c ≤ 39 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 39 + 2 * i ≤ (39 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b2 b3 * (39 + 2 * c) * RQ (39 + 2 * c) ≤ PF b1 b2 b3 * (39 + 2 * i) ^ e * RQ (39 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 b3 * (39 + 2 * i) ^ e * RQ (39 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (5, b1), (7, b2), (37, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (hk : 3 * q + 38 ≤ PF b1 b2 b3) (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 2 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 2 1 1 39 4 = true) := ⟨by decide +kernel⟩
private def C3 : PLift (caseOK 2 1 1 47 1 = true) := ⟨by decide +kernel⟩
private def C4 : PLift (caseOK 2 1 1 47 2 = true) := ⟨by decide +kernel⟩
private def C5 : PLift (caseOK 2 1 1 47 3 = true) := ⟨by decide +kernel⟩
private def T6 : PLift (qloop (gBB 1) 2 99851 347 10549880510 187943246656 94787803425 = true) := ⟨by decide +kernel⟩
private def S7 : PLift (segQ (gBB 1) 2 10549880510 187943246656 94787803425 68 211 = true) := ⟨by decide +kernel⟩
private def S8 : PLift (segQ (gBB 1) 2 10549880510 187943246656 94787803425 27 157 = true) := ⟨by decide +kernel⟩
private def S9 : PLift (segQ (gBB 1) 2 10549880510 187943246656 94787803425 54 49 = true) := ⟨by decide +kernel⟩
private lemma O10 : gBB 2 49 10549880510 187943246656 94787803425 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 10549880510 187943246656 94787803425 54 99946 49 S9.down (qloop_seg (gBB 1) 2 10549880510 187943246656 94787803425 27 99919 157 S8.down (qloop_seg (gBB 1) 2 10549880510 187943246656 94787803425 68 99851 211 S7.down T6.down)))

private def C11 : PLift (caseOK 2 1 1 47 5 = true) := ⟨by decide +kernel⟩
private def C12 : PLift (caseOK 2 1 1 47 6 = true) := ⟨by decide +kernel⟩
private def C13 : PLift (caseOK 2 1 1 47 7 = true) := ⟨by decide +kernel⟩
private lemma QH14 : qsR 2 1 1 47 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 1 1 47 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C3.down
    · exact C4.down
    · exact C5.down
    · exact (caseOK_of (q := 47) (e := 4) (by norm_num [PF]) O10)
    · exact C11.down
    · exact C12.down
    · exact C13.down
  show (smallDiv 47 || (List.range' 1 7).all (fun e => caseOK 2 1 1 47 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS15 : PLift (qsR 2 1 1 49 500 = true) := ⟨by decide +kernel⟩
private def QS16 : PLift (qsR 2 1 1 1049 500 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 2 1 1 2049 500 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 2 1 1 3049 500 = true) := ⟨by decide +kernel⟩
private def QS19 : PLift (qsR 2 1 1 4049 500 = true) := ⟨by decide +kernel⟩
private def QS20 : PLift (qsR 2 1 1 5049 500 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 2 1 1 6049 500 = true) := ⟨by decide +kernel⟩
private def QS22 : PLift (qsR 2 1 1 7049 500 = true) := ⟨by decide +kernel⟩
private def QS23 : PLift (qsR 2 1 1 8049 500 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 2 1 1 9049 500 = true) := ⟨by decide +kernel⟩
private def QS25 : PLift (qsR 2 1 1 10049 500 = true) := ⟨by decide +kernel⟩
private def QS26 : PLift (qsR 2 1 1 11049 500 = true) := ⟨by decide +kernel⟩
private def QS27 : PLift (qsR 2 1 1 12049 500 = true) := ⟨by decide +kernel⟩
private def QS28 : PLift (qsR 2 1 1 13049 500 = true) := ⟨by decide +kernel⟩
private def QS29 : PLift (qsR 2 1 1 14049 500 = true) := ⟨by decide +kernel⟩
private def QS30 : PLift (qsR 2 1 1 15049 6 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 2 1 1 = true) := ⟨box_of XB1.down (qs_split 39 4 7507 QS2.down (qs_split 47 1 7506 QH14 (qs_split 49 500 7006 QS15.down (qs_split 1049 500 6506 QS16.down (qs_split 2049 500 6006 QS17.down (qs_split 3049 500 5506 QS18.down (qs_split 4049 500 5006 QS19.down (qs_split 5049 500 4506 QS20.down (qs_split 6049 500 4006 QS21.down (qs_split 7049 500 3506 QS22.down (qs_split 8049 500 3006 QS23.down (qs_split 9049 500 2506 QS24.down (qs_split 10049 500 2006 QS25.down (qs_split 11049 500 1506 QS26.down (qs_split 12049 500 1006 QS27.down (qs_split 13049 500 506 QS28.down (qs_split 14049 500 6 QS29.down QS30.down)))))))))))))))))⟩

private def XB31 : PLift (baseB 2 1 2 = true) := ⟨by decide +kernel⟩
private def QS32 : PLift (qsR 2 1 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS33 : PLift (qsR 2 1 2 1039 500 = true) := ⟨by decide +kernel⟩
private def QS34 : PLift (qsR 2 1 2 2039 500 = true) := ⟨by decide +kernel⟩
private def QS35 : PLift (qsR 2 1 2 3039 500 = true) := ⟨by decide +kernel⟩
private def QS36 : PLift (qsR 2 1 2 4039 500 = true) := ⟨by decide +kernel⟩
private def QS37 : PLift (qsR 2 1 2 5039 500 = true) := ⟨by decide +kernel⟩
private def QS38 : PLift (qsR 2 1 2 6039 33 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB31.down (qs_cut 3033 (qs_split 39 500 2533 QS32.down (qs_split 1039 500 2033 QS33.down (qs_split 2039 500 1533 QS34.down (qs_split 3039 500 1033 QS35.down (qs_split 4039 500 533 QS36.down (qs_split 5039 500 33 QS37.down QS38.down)))))) (by decide +kernel))⟩

private def XB39 : PLift (baseB 2 1 3 = true) := ⟨by decide +kernel⟩
private def QS40 : PLift (qsR 2 1 3 39 500 = true) := ⟨by decide +kernel⟩
private def QS41 : PLift (qsR 2 1 3 1039 500 = true) := ⟨by decide +kernel⟩
private def QS42 : PLift (qsR 2 1 3 2039 218 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 2 1 3 = true) := ⟨box_of XB39.down (qs_cut 1218 (qs_split 39 500 718 QS40.down (qs_split 1039 500 218 QS41.down QS42.down)) (by decide +kernel))⟩

private def X3 : PLift (boxOK 2 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 482 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 2 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 183 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 2 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 2 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def XB43 : PLift (baseB 2 2 1 = true) := ⟨by decide +kernel⟩
private def QS44 : PLift (qsR 2 2 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS45 : PLift (qsR 2 2 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS46 : PLift (qsR 2 2 1 2039 500 = true) := ⟨by decide +kernel⟩
private def QS47 : PLift (qsR 2 2 1 3039 500 = true) := ⟨by decide +kernel⟩
private def QS48 : PLift (qsR 2 2 1 4039 500 = true) := ⟨by decide +kernel⟩
private def QS49 : PLift (qsR 2 2 1 5039 500 = true) := ⟨by decide +kernel⟩
private def QS50 : PLift (qsR 2 2 1 6039 500 = true) := ⟨by decide +kernel⟩
private def QS51 : PLift (qsR 2 2 1 7039 500 = true) := ⟨by decide +kernel⟩
private def QS52 : PLift (qsR 2 2 1 8039 500 = true) := ⟨by decide +kernel⟩
private def QS53 : PLift (qsR 2 2 1 9039 110 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 2 2 1 = true) := ⟨box_of XB43.down (qs_cut 4610 (qs_split 39 500 4110 QS44.down (qs_split 1039 500 3610 QS45.down (qs_split 2039 500 3110 QS46.down (qs_split 3039 500 2610 QS47.down (qs_split 4039 500 2110 QS48.down (qs_split 5039 500 1610 QS49.down (qs_split 6039 500 1110 QS50.down (qs_split 7039 500 610 QS51.down (qs_split 8039 500 110 QS52.down QS53.down))))))))) (by decide +kernel))⟩

private def XB54 : PLift (baseB 2 2 2 = true) := ⟨by decide +kernel⟩
private def QS55 : PLift (qsR 2 2 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS56 : PLift (qsR 2 2 2 1039 500 = true) := ⟨by decide +kernel⟩
private def QS57 : PLift (qsR 2 2 2 2039 500 = true) := ⟨by decide +kernel⟩
private def QS58 : PLift (qsR 2 2 2 3039 357 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 2 2 2 = true) := ⟨box_of XB54.down (qs_cut 1857 (qs_split 39 500 1357 QS55.down (qs_split 1039 500 857 QS56.down (qs_split 2039 500 357 QS57.down QS58.down))) (by decide +kernel))⟩

private def XB59 : PLift (baseB 2 2 3 = true) := ⟨by decide +kernel⟩
private def QS60 : PLift (qsR 2 2 3 39 500 = true) := ⟨by decide +kernel⟩
private def QS61 : PLift (qsR 2 2 3 1039 241 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 2 2 3 = true) := ⟨box_of XB59.down (qs_cut 741 (qs_split 39 500 241 QS60.down QS61.down) (by decide +kernel))⟩

private def X10 : PLift (boxOK 2 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 288 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 2 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 105 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 2 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def XB62 : PLift (baseB 2 3 1 = true) := ⟨by decide +kernel⟩
private def QS63 : PLift (qsR 2 3 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS64 : PLift (qsR 2 3 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS65 : PLift (qsR 2 3 1 2039 500 = true) := ⟨by decide +kernel⟩
private def QS66 : PLift (qsR 2 3 1 3039 500 = true) := ⟨by decide +kernel⟩
private def QS67 : PLift (qsR 2 3 1 4039 500 = true) := ⟨by decide +kernel⟩
private def QS68 : PLift (qsR 2 3 1 5039 326 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 2 3 1 = true) := ⟨box_of XB62.down (qs_cut 2826 (qs_split 39 500 2326 QS63.down (qs_split 1039 500 1826 QS64.down (qs_split 2039 500 1326 QS65.down (qs_split 3039 500 826 QS66.down (qs_split 4039 500 326 QS67.down QS68.down))))) (by decide +kernel))⟩

private def XB69 : PLift (baseB 2 3 2 = true) := ⟨by decide +kernel⟩
private def QS70 : PLift (qsR 2 3 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS71 : PLift (qsR 2 3 2 1039 500 = true) := ⟨by decide +kernel⟩
private def QS72 : PLift (qsR 2 3 2 2039 134 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 2 3 2 = true) := ⟨box_of XB69.down (qs_cut 1134 (qs_split 39 500 634 QS70.down (qs_split 1039 500 134 QS71.down QS72.down)) (by decide +kernel))⟩

private def X15 : PLift (boxOK 2 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 447 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 2 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 169 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 2 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 2 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def XB73 : PLift (baseB 2 4 1 = true) := ⟨by decide +kernel⟩
private def QS74 : PLift (qsR 2 4 1 39 10 = true) := ⟨by decide +kernel⟩
private def QS75 : PLift (qsR 2 4 1 59 1 = true) := ⟨by decide +kernel⟩
private def T76 : PLift (qloop (gBB 1) 2 93281 13501 2460452682696 818295344 406429275 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 1) 2 2460452682696 818295344 406429275 621 12259 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 1) 2 2460452682696 818295344 406429275 3147 5965 = true) := ⟨by decide +kernel⟩
private def S79 : PLift (segQ (gBB 1) 2 2460452682696 818295344 406429275 2951 63 = true) := ⟨by decide +kernel⟩
private lemma O80 : gBB 2 63 2460452682696 818295344 406429275 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2460452682696 818295344 406429275 2951 97049 63 S79.down (qloop_seg (gBB 1) 2 2460452682696 818295344 406429275 3147 93902 5965 S78.down (qloop_seg (gBB 1) 2 2460452682696 818295344 406429275 621 93281 12259 S77.down T76.down)))

private def C81 : PLift (caseOK 2 4 1 61 2 = true) := ⟨by decide +kernel⟩
private def C82 : PLift (caseOK 2 4 1 61 3 = true) := ⟨by decide +kernel⟩
private def C83 : PLift (caseOK 2 4 1 61 4 = true) := ⟨by decide +kernel⟩
private def C84 : PLift (caseOK 2 4 1 61 5 = true) := ⟨by decide +kernel⟩
private def C85 : PLift (caseOK 2 4 1 61 6 = true) := ⟨by decide +kernel⟩
private def C86 : PLift (caseOK 2 4 1 61 7 = true) := ⟨by decide +kernel⟩
private lemma QH87 : qsR 2 4 1 61 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 61 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 61) (e := 1) (by norm_num [PF]) O80)
    · exact C81.down
    · exact C82.down
    · exact C83.down
    · exact C84.down
    · exact C85.down
    · exact C86.down
  show (smallDiv 61 || (List.range' 1 7).all (fun e => caseOK 2 4 1 61 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS88 : PLift (qsR 2 4 1 63 2 = true) := ⟨by decide +kernel⟩
private def T89 : PLift (qloop (gBB 1) 2 93492 13085 2240113636484 897485216 446405925 = true) := ⟨by decide +kernel⟩
private def S90 : PLift (segQ (gBB 1) 2 2240113636484 897485216 446405925 404 12277 = true) := ⟨by decide +kernel⟩
private def S91 : PLift (segQ (gBB 1) 2 2240113636484 897485216 446405925 3146 5985 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 1) 2 2240113636484 897485216 446405925 2958 69 = true) := ⟨by decide +kernel⟩
private lemma O93 : gBB 2 69 2240113636484 897485216 446405925 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2240113636484 897485216 446405925 2958 97042 69 S92.down (qloop_seg (gBB 1) 2 2240113636484 897485216 446405925 3146 93896 5985 S91.down (qloop_seg (gBB 1) 2 2240113636484 897485216 446405925 404 93492 12277 S90.down T89.down)))

private def C94 : PLift (caseOK 2 4 1 67 2 = true) := ⟨by decide +kernel⟩
private def C95 : PLift (caseOK 2 4 1 67 3 = true) := ⟨by decide +kernel⟩
private def C96 : PLift (caseOK 2 4 1 67 4 = true) := ⟨by decide +kernel⟩
private def C97 : PLift (caseOK 2 4 1 67 5 = true) := ⟨by decide +kernel⟩
private def C98 : PLift (caseOK 2 4 1 67 6 = true) := ⟨by decide +kernel⟩
private def C99 : PLift (caseOK 2 4 1 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH100 : qsR 2 4 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O93)
    · exact C94.down
    · exact C95.down
    · exact C96.down
    · exact C97.down
    · exact C98.down
    · exact C99.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 2 4 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS101 : PLift (qsR 2 4 1 69 7 = true) := ⟨by decide +kernel⟩
private def QS102 : PLift (qsR 2 4 1 83 3 = true) := ⟨by decide +kernel⟩
private def QS103 : PLift (qsR 2 4 1 89 6 = true) := ⟨by decide +kernel⟩
private def QS104 : PLift (qsR 2 4 1 101 1 = true) := ⟨by decide +kernel⟩
private def T105 : PLift (qloop (gBB 1) 2 94383 11339 1457161297519 1372624448 686265825 = true) := ⟨by decide +kernel⟩
private def S106 : PLift (segQ (gBB 1) 2 1457161297519 1372624448 686265825 2619 6101 = true) := ⟨by decide +kernel⟩
private def S107 : PLift (segQ (gBB 1) 2 1457161297519 1372624448 686265825 2998 105 = true) := ⟨by decide +kernel⟩
private lemma O108 : gBB 2 105 1457161297519 1372624448 686265825 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1457161297519 1372624448 686265825 2998 97002 105 S107.down (qloop_seg (gBB 1) 2 1457161297519 1372624448 686265825 2619 94383 6101 S106.down T105.down))

private def C109 : PLift (caseOK 2 4 1 103 2 = true) := ⟨by decide +kernel⟩
private def C110 : PLift (caseOK 2 4 1 103 3 = true) := ⟨by decide +kernel⟩
private def C111 : PLift (caseOK 2 4 1 103 4 = true) := ⟨by decide +kernel⟩
private def C112 : PLift (caseOK 2 4 1 103 5 = true) := ⟨by decide +kernel⟩
private def C113 : PLift (caseOK 2 4 1 103 6 = true) := ⟨by decide +kernel⟩
private def C114 : PLift (caseOK 2 4 1 103 7 = true) := ⟨by decide +kernel⟩
private lemma QH115 : qsR 2 4 1 103 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 103 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 103) (e := 1) (by norm_num [PF]) O108)
    · exact C109.down
    · exact C110.down
    · exact C111.down
    · exact C112.down
    · exact C113.down
    · exact C114.down
  show (smallDiv 103 || (List.range' 1 7).all (fun e => caseOK 2 4 1 103 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS116 : PLift (qsR 2 4 1 105 4 = true) := ⟨by decide +kernel⟩
private def C117 : PLift (caseOK 2 4 1 113 1 = true) := ⟨by decide +kernel⟩
private def T118 : PLift (qloop (gBB 1) 2 98920 2275 11754061684 170033853496 85076973975 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 1) 2 11754061684 170033853496 85076973975 72 2131 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 1) 2 11754061684 170033853496 85076973975 132 1867 = true) := ⟨by decide +kernel⟩
private def S121 : PLift (segQ (gBB 1) 2 11754061684 170033853496 85076973975 60 1747 = true) := ⟨by decide +kernel⟩
private def S122 : PLift (segQ (gBB 1) 2 11754061684 170033853496 85076973975 45 1657 = true) := ⟨by decide +kernel⟩
private def S123 : PLift (segQ (gBB 1) 2 11754061684 170033853496 85076973975 63 1531 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 1) 2 11754061684 170033853496 85076973975 39 1453 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 1) 2 11754061684 170033853496 85076973975 669 115 = true) := ⟨by decide +kernel⟩
private lemma O126 : gBB 2 115 11754061684 170033853496 85076973975 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 11754061684 170033853496 85076973975 669 99331 115 S125.down (qloop_seg (gBB 1) 2 11754061684 170033853496 85076973975 39 99292 1453 S124.down (qloop_seg (gBB 1) 2 11754061684 170033853496 85076973975 63 99229 1531 S123.down (qloop_seg (gBB 1) 2 11754061684 170033853496 85076973975 45 99184 1657 S122.down (qloop_seg (gBB 1) 2 11754061684 170033853496 85076973975 60 99124 1747 S121.down (qloop_seg (gBB 1) 2 11754061684 170033853496 85076973975 132 98992 1867 S120.down (qloop_seg (gBB 1) 2 11754061684 170033853496 85076973975 72 98920 2131 S119.down T118.down)))))))

private def C127 : PLift (caseOK 2 4 1 113 3 = true) := ⟨by decide +kernel⟩
private def C128 : PLift (caseOK 2 4 1 113 4 = true) := ⟨by decide +kernel⟩
private def C129 : PLift (caseOK 2 4 1 113 5 = true) := ⟨by decide +kernel⟩
private def C130 : PLift (caseOK 2 4 1 113 6 = true) := ⟨by decide +kernel⟩
private def C131 : PLift (caseOK 2 4 1 113 7 = true) := ⟨by decide +kernel⟩
private lemma QH132 : qsR 2 4 1 113 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 113 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C117.down
    · exact (caseOK_of (q := 113) (e := 2) (by norm_num [PF]) O126)
    · exact C127.down
    · exact C128.down
    · exact C129.down
    · exact C130.down
    · exact C131.down
  show (smallDiv 113 || (List.range' 1 7).all (fun e => caseOK 2 4 1 113 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS133 : PLift (qsR 2 4 1 115 6 = true) := ⟨by decide +kernel⟩
private def T134 : PLift (qloop (gBB 0) 1 77539 45495 2069688674 966327611392 483164454675 = true) := ⟨by decide +kernel⟩
private def S135 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 596 44303 = true) := ⟨by decide +kernel⟩
private def S136 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 3125 38053 = true) := ⟨by decide +kernel⟩
private def S137 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 3123 31807 = true) := ⟨by decide +kernel⟩
private def S138 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 3130 25547 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 3128 19291 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 3139 13013 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 3141 6731 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 0) 1 2069688674 966327611392 483164454675 3079 573 = true) := ⟨by decide +kernel⟩
private lemma O143 : gBB 1 573 2069688674 966327611392 483164454675 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 3079 96921 573 S142.down (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 3141 93780 6731 S141.down (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 3139 90641 13013 S140.down (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 3128 87513 19291 S139.down (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 3130 84383 25547 S138.down (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 3123 81260 31807 S137.down (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 3125 78135 38053 S136.down (qloop_seg (gBB 0) 1 2069688674 966327611392 483164454675 596 77539 44303 S135.down T134.down))))))))

private def H144 : PLift ((gtest 551774755488768 275886903619425 || gBB 1 573 3624673 551774755488768 275886903619425) = true) := ⟨by decide +kernel⟩
private def E145 : PLift (eloop (gBB 1) 2 571 1181792233420 1689383936 846172425 98 186169411 186496024 = true) := ⟨by decide +kernel⟩
private def T146 : PLift (qloop (gBB 0) 1 77661 45257 2048166782 976463915008 488241489225 = true) := ⟨by decide +kernel⟩
private def S147 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 472 44313 = true) := ⟨by decide +kernel⟩
private def S148 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 3124 38065 = true) := ⟨by decide +kernel⟩
private def S149 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 3123 31819 = true) := ⟨by decide +kernel⟩
private def S150 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 3130 25559 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 3129 19301 = true) := ⟨by decide +kernel⟩
private def S152 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 3139 13023 = true) := ⟨by decide +kernel⟩
private def S153 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 3143 6737 = true) := ⟨by decide +kernel⟩
private def S154 : PLift (segQ (gBB 0) 1 2048166782 976463915008 488241489225 3079 579 = true) := ⟨by decide +kernel⟩
private lemma O155 : gBB 1 579 2048166782 976463915008 488241489225 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 3079 96921 579 S154.down (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 3143 93778 6737 S153.down (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 3139 90639 13023 S152.down (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 3129 87510 19301 S151.down (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 3130 84380 25559 S150.down (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 3123 81257 31819 S149.down (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 3124 78133 38065 S148.down (qloop_seg (gBB 0) 1 2048166782 976463915008 488241489225 472 77661 44313 S147.down T146.down))))))))

private def H156 : PLift ((gtest 563421368343552 281715339282825 || gBB 1 579 3549682 563421368343552 281715339282825) = true) := ⟨by decide +kernel⟩
private def E157 : PLift (eloop (gBB 1) 2 577 1181792233420 1689383936 846172425 98 192100033 192433540 = true) := ⟨by decide +kernel⟩
private def T158 : PLift (qloop (gBB 0) 1 89016 22571 1966376428 1017009129472 508549627425 = true) := ⟨by decide +kernel⟩
private def S159 : PLift (segQ (gBB 0) 1 1966376428 1017009129472 508549627425 1619 19333 = true) := ⟨by decide +kernel⟩
private def S160 : PLift (segQ (gBB 0) 1 1966376428 1017009129472 508549627425 3139 13055 = true) := ⟨by decide +kernel⟩
private def S161 : PLift (segQ (gBB 0) 1 1966376428 1017009129472 508549627425 3142 6771 = true) := ⟨by decide +kernel⟩
private def S162 : PLift (segQ (gBB 0) 1 1966376428 1017009129472 508549627425 3084 603 = true) := ⟨by decide +kernel⟩
private lemma O163 : gBB 1 603 1966376428 1017009129472 508549627425 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1966376428 1017009129472 508549627425 3084 96916 603 S162.down (qloop_seg (gBB 0) 1 1966376428 1017009129472 508549627425 3142 93774 6771 S161.down (qloop_seg (gBB 0) 1 1966376428 1017009129472 508549627425 3139 90635 13055 S160.down (qloop_seg (gBB 0) 1 1966376428 1017009129472 508549627425 1619 89016 19333 S159.down T158.down))))

private def H164 : PLift ((gtest 611224176196608 305638326082425 || gBB 1 603 3271840 611224176196608 305638326082425) = true) := ⟨by decide +kernel⟩
private def E165 : PLift (eloop (gBB 1) 2 601 1181792233420 1689383936 846172425 98 217081801 217443604 = true) := ⟨by decide +kernel⟩
private def T166 : PLift (qloop (gBB 0) 1 90784 19041 1946939429 1027145433088 513626661975 = true) := ⟨by decide +kernel⟩
private def S167 : PLift (segQ (gBB 0) 1 1946939429 1027145433088 513626661975 2988 13065 = true) := ⟨by decide +kernel⟩
private def S168 : PLift (segQ (gBB 0) 1 1946939429 1027145433088 513626661975 3142 6781 = true) := ⟨by decide +kernel⟩
private def S169 : PLift (segQ (gBB 0) 1 1946939429 1027145433088 513626661975 3086 609 = true) := ⟨by decide +kernel⟩
private lemma O170 : gBB 1 609 1946939429 1027145433088 513626661975 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1946939429 1027145433088 513626661975 3086 96914 609 S169.down (qloop_seg (gBB 0) 1 1946939429 1027145433088 513626661975 3142 93772 6781 S168.down (qloop_seg (gBB 0) 1 1946939429 1027145433088 513626661975 2988 90784 13065 S167.down T166.down)))

private def H171 : PLift ((gtest 623478967268352 311771383818825 || gBB 1 609 3207478 623478967268352 311771383818825) = true) := ⟨by decide +kernel⟩
private def E172 : PLift (eloop (gBB 1) 2 607 1181792233420 1689383936 846172425 98 223648543 224017600 = true) := ⟨by decide +kernel⟩
private def T173 : PLift (qloop (gBB 0) 1 92052 16511 1927882925 1037281736704 518703696525 = true) := ⟨by decide +kernel⟩
private def S174 : PLift (segQ (gBB 0) 1 1927882925 1037281736704 518703696525 1719 13073 = true) := ⟨by decide +kernel⟩
private def S175 : PLift (segQ (gBB 0) 1 1927882925 1037281736704 518703696525 3142 6789 = true) := ⟨by decide +kernel⟩
private def S176 : PLift (segQ (gBB 0) 1 1927882925 1037281736704 518703696525 3087 615 = true) := ⟨by decide +kernel⟩
private lemma O177 : gBB 1 615 1927882925 1037281736704 518703696525 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1927882925 1037281736704 518703696525 3087 96913 615 S176.down (qloop_seg (gBB 0) 1 1927882925 1037281736704 518703696525 3142 93771 6789 S175.down (qloop_seg (gBB 0) 1 1927882925 1037281736704 518703696525 1719 92052 13073 S174.down T173.down)))

private def H178 : PLift ((gtest 635855393983488 317965365969825 || gBB 1 615 3144996 635855393983488 317965365969825) = true) := ⟨by decide +kernel⟩
private def E179 : PLift (eloop (gBB 1) 2 613 1181792233420 1689383936 846172425 98 230346397 230722780 = true) := ⟨by decide +kernel⟩
private def T180 : PLift (qloop (gBB 0) 1 94349 11935 1872887850 1067690647552 533934800175 = true) := ⟨by decide +kernel⟩
private def S181 : PLift (segQ (gBB 0) 1 1872887850 1067690647552 533934800175 2560 6815 = true) := ⟨by decide +kernel⟩
private def S182 : PLift (segQ (gBB 0) 1 1872887850 1067690647552 533934800175 3091 633 = true) := ⟨by decide +kernel⟩
private lemma O183 : gBB 1 633 1872887850 1067690647552 533934800175 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1872887850 1067690647552 533934800175 3091 96909 633 S182.down (qloop_seg (gBB 0) 1 1872887850 1067690647552 533934800175 2560 94349 6815 S181.down T180.down))

private def H184 : PLift ((gtest 673714487989248 336912858910425 || gBB 1 633 2968126 673714487989248 336912858910425) = true) := ⟨by decide +kernel⟩
private def E185 : PLift (eloop (gBB 1) 2 631 1181792233420 1689383936 846172425 98 251239591 251638384 = true) := ⟨by decide +kernel⟩
private def T186 : PLift (qloop (gBB 0) 1 95249 10147 1837935044 1087963254784 544088869275 = true) := ⟨by decide +kernel⟩
private def S187 : PLift (segQ (gBB 0) 1 1837935044 1087963254784 544088869275 1657 6833 = true) := ⟨by decide +kernel⟩
private def S188 : PLift (segQ (gBB 0) 1 1837935044 1087963254784 544088869275 3094 645 = true) := ⟨by decide +kernel⟩
private lemma O189 : gBB 1 645 1837935044 1087963254784 544088869275 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1837935044 1087963254784 544088869275 3094 96906 645 S188.down (qloop_seg (gBB 0) 1 1837935044 1087963254784 544088869275 1657 95249 6833 S187.down T186.down))

private def H190 : PLift ((gtest 699562062210048 349849142943825 || gBB 1 645 2858374 699562062210048 349849142943825) = true) := ⟨by decide +kernel⟩
private def E191 : PLift (eloop (gBB 1) 2 643 1181792233420 1689383936 846172425 98 265847707 266261800 = true) := ⟨by decide +kernel⟩
private def T192 : PLift (qloop (gBB 0) 1 96154 8355 1787885375 1118372165632 559319972925 = true) := ⟨by decide +kernel⟩
private def S193 : PLift (segQ (gBB 0) 1 1787885375 1118372165632 559319972925 746 6863 = true) := ⟨by decide +kernel⟩
private def S194 : PLift (segQ (gBB 0) 1 1787885375 1118372165632 559319972925 3100 663 = true) := ⟨by decide +kernel⟩
private lemma O195 : gBB 1 663 1787885375 1118372165632 559319972925 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1787885375 1118372165632 559319972925 3100 96900 663 S194.down (qloop_seg (gBB 0) 1 1787885375 1118372165632 559319972925 746 96154 6863 S193.down T192.down))

private def H196 : PLift ((gtest 739245690866688 369710502103425 || gBB 1 663 2704819 739245690866688 369710502103425) = true) := ⟨by decide +kernel⟩
private def E197 : PLift (eloop (gBB 1) 2 661 1181792233420 1689383936 846172425 98 288804781 289242364 = true) := ⟨by decide +kernel⟩
private def T198 : PLift (qloop (gBB 0) 1 96583 7509 1756006290 1138644772864 569474042025 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 0) 1 1756006290 1138644772864 569474042025 316 6877 = true) := ⟨by decide +kernel⟩
private def S200 : PLift (segQ (gBB 0) 1 1756006290 1138644772864 569474042025 3101 675 = true) := ⟨by decide +kernel⟩
private lemma O201 : gBB 1 675 1756006290 1138644772864 569474042025 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1756006290 1138644772864 569474042025 3101 96899 675 S200.down (qloop_seg (gBB 0) 1 1756006290 1138644772864 569474042025 316 96583 6877 S199.down T198.down))

private def H202 : PLift ((gtest 766309621521408 383256030282825 || gBB 1 675 2609221 766309621521408 383256030282825) = true) := ⟨by decide +kernel⟩
private def E203 : PLift (eloop (gBB 1) 2 673 1181792233420 1689383936 846172425 98 304821217 305274820 = true) := ⟨by decide +kernel⟩
private def T204 : PLift (qloop (gBB 0) 1 97067 6559 1710263724 1169053683712 584705145675 = true) := ⟨by decide +kernel⟩
private def S205 : PLift (segQ (gBB 0) 1 1710263724 1169053683712 584705145675 2933 693 = true) := ⟨by decide +kernel⟩
private lemma O206 : gBB 1 693 1710263724 1169053683712 584705145675 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 1710263724 1169053683712 584705145675 2933 97067 693 S205.down T204.down)

private def H207 : PLift ((gtest 807817784828928 404031255661425 || gBB 1 693 2475056 807817784828928 404031255661425) = true) := ⟨by decide +kernel⟩
private def E208 : PLift (eloop (gBB 1) 2 691 1181792233420 1689383936 846172425 98 329939371 330417544 = true) := ⟨by decide +kernel⟩
private def T209 : PLift (qloop (gBB 1) 2 99208 1713 1181792233420 1689383936 846172425 = true) := ⟨by decide +kernel⟩
private def S210 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 121 1471 = true) := ⟨by decide +kernel⟩
private def S211 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 87 1297 = true) := ⟨by decide +kernel⟩
private def S212 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 48 1201 = true) := ⟨by decide +kernel⟩
private def S213 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 42 1117 = true) := ⟨by decide +kernel⟩
private def S214 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 27 1063 = true) := ⟨by decide +kernel⟩
private def S215 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 21 1021 = true) := ⟨by decide +kernel⟩
private def S216 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 25 971 = true) := ⟨by decide +kernel⟩
private def S217 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 30 911 = true) := ⟨by decide +kernel⟩
private def S218 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 14 883 = true) := ⟨by decide +kernel⟩
private def S219 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 3 877 = true) := ⟨by decide +kernel⟩
private def S220 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 12 853 = true) := ⟨by decide +kernel⟩
private def S221 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 15 823 = true) := ⟨by decide +kernel⟩
private def S222 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 7 809 = true) := ⟨by decide +kernel⟩
private def S223 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 18 773 = true) := ⟨by decide +kernel⟩
private def S224 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 8 757 = true) := ⟨by decide +kernel⟩
private def S225 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 7 743 = true) := ⟨by decide +kernel⟩
private def S226 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 5 733 = true) := ⟨by decide +kernel⟩
private def S227 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 3 727 = true) := ⟨by decide +kernel⟩
private def S228 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 17 693 = true) := ⟨by decide +kernel⟩
private def S229 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 8 675 = true) := ⟨by decide +kernel⟩
private def S230 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 5 663 = true) := ⟨by decide +kernel⟩
private def S231 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 8 645 = true) := ⟨by decide +kernel⟩
private def S232 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 5 633 = true) := ⟨by decide +kernel⟩
private def S233 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 8 615 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 2 609 = true) := ⟨by decide +kernel⟩
private def S235 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 2 603 = true) := ⟨by decide +kernel⟩
private def S236 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 11 579 = true) := ⟨by decide +kernel⟩
private def S237 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 2 573 = true) := ⟨by decide +kernel⟩
private def S238 : PLift (segQ (gBB 1) 2 1181792233420 1689383936 846172425 221 129 = true) := ⟨by decide +kernel⟩
private lemma O239 : gBB 2 129 1181792233420 1689383936 846172425 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 221 99779 129 S238.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99778 571 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 571) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 571) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 571) (s := 572) (rec_ok (a := gtest 966327611392 483164454675) O143) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 571) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 326041) (s := 326613) H144.down E145.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 2 99776 573 S237.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99775 577 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 577) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 577) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 577) (s := 578) (rec_ok (a := gtest 976463915008 488241489225) O155) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 577) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 332929) (s := 333507) H156.down E157.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 11 99764 579 S236.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99763 601 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 601) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 601) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 601) (s := 602) (rec_ok (a := gtest 1017009129472 508549627425) O163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 601) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 361201) (s := 361803) H164.down E165.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 2 99761 603 S235.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99760 607 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 607) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 607) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 607) (s := 608) (rec_ok (a := gtest 1027145433088 513626661975) O170) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 607) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 368449) (s := 369057) H171.down E172.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 2 99758 609 S234.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99757 613 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 613) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 613) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 613) (s := 614) (rec_ok (a := gtest 1037281736704 518703696525) O177) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 613) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 375769) (s := 376383) H178.down E179.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 8 99749 615 S233.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99748 631 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 631) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 631) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 631) (s := 632) (rec_ok (a := gtest 1067690647552 533934800175) O183) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 631) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 398161) (s := 398793) H184.down E185.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 5 99743 633 S232.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99742 643 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 643) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 643) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 643) (s := 644) (rec_ok (a := gtest 1087963254784 544088869275) O189) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 643) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 413449) (s := 414093) H190.down E191.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 8 99734 645 S231.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99733 661 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 661) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 661) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 661) (s := 662) (rec_ok (a := gtest 1118372165632 559319972925) O195) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 661) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 436921) (s := 437583) H196.down E197.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 5 99728 663 S230.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99727 673 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 673) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 673) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 673) (s := 674) (rec_ok (a := gtest 1138644772864 569474042025) O201) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 673) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 452929) (s := 453603) H202.down E203.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 8 99719 675 S229.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 1 99718 691 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (q := 691) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 691) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 99) (pw := 691) (s := 692) (rec_ok (a := gtest 1169053683712 584705145675) O206) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 691) (cap := 1181792233420) (num := 1689383936) (den := 846172425) (n := 98) (pw := 477481) (s := 478173) H207.down E208.down))) (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 17 99701 693 S228.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 3 99698 727 S227.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 5 99693 733 S226.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 7 99686 743 S225.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 8 99678 757 S224.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 18 99660 773 S223.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 7 99653 809 S222.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 15 99638 823 S221.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 12 99626 853 S220.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 3 99623 877 S219.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 14 99609 883 S218.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 30 99579 911 S217.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 25 99554 971 S216.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 21 99533 1021 S215.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 27 99506 1063 S214.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 42 99464 1117 S213.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 48 99416 1201 S212.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 87 99329 1297 S211.down (qloop_seg (gBB 1) 2 1181792233420 1689383936 846172425 121 99208 1471 S210.down T209.down)))))))))))))))))))))))))))))))))))))))

private def C240 : PLift (caseOK 2 4 1 127 2 = true) := ⟨by decide +kernel⟩
private def C241 : PLift (caseOK 2 4 1 127 3 = true) := ⟨by decide +kernel⟩
private def C242 : PLift (caseOK 2 4 1 127 4 = true) := ⟨by decide +kernel⟩
private def C243 : PLift (caseOK 2 4 1 127 5 = true) := ⟨by decide +kernel⟩
private def C244 : PLift (caseOK 2 4 1 127 6 = true) := ⟨by decide +kernel⟩
private def C245 : PLift (caseOK 2 4 1 127 7 = true) := ⟨by decide +kernel⟩
private lemma QH246 : qsR 2 4 1 127 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 127 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 127) (e := 1) (by norm_num [PF]) O239)
    · exact C240.down
    · exact C241.down
    · exact C242.down
    · exact C243.down
    · exact C244.down
    · exact C245.down
  show (smallDiv 127 || (List.range' 1 7).all (fun e => caseOK 2 4 1 127 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS247 : PLift (qsR 2 4 1 129 1 = true) := ⟨by decide +kernel⟩
private def C248 : PLift (caseOK 2 4 1 131 1 = true) := ⟨by decide +kernel⟩
private def T249 : PLift (qloop (gBB 1) 2 99290 1553 8745854766 228238409416 114339881775 = true) := ⟨by decide +kernel⟩
private def S250 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 158 1237 = true) := ⟨by decide +kernel⟩
private def S251 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 60 1117 = true) := ⟨by decide +kernel⟩
private def S252 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 42 1033 = true) := ⟨by decide +kernel⟩
private def S253 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 33 967 = true) := ⟨by decide +kernel⟩
private def S254 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 42 883 = true) := ⟨by decide +kernel⟩
private def S255 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 15 853 = true) := ⟨by decide +kernel⟩
private def S256 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 21 811 = true) := ⟨by decide +kernel⟩
private def S257 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 27 757 = true) := ⟨by decide +kernel⟩
private def S258 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 3 751 = true) := ⟨by decide +kernel⟩
private def S259 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 9 733 = true) := ⟨by decide +kernel⟩
private def S260 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 3 727 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 18 691 = true) := ⟨by decide +kernel⟩
private def S262 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 9 673 = true) := ⟨by decide +kernel⟩
private def S263 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 6 661 = true) := ⟨by decide +kernel⟩
private def S264 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 9 643 = true) := ⟨by decide +kernel⟩
private def S265 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 6 631 = true) := ⟨by decide +kernel⟩
private def S266 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 9 613 = true) := ⟨by decide +kernel⟩
private def S267 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 3 607 = true) := ⟨by decide +kernel⟩
private def S268 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 3 601 = true) := ⟨by decide +kernel⟩
private def S269 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 12 577 = true) := ⟨by decide +kernel⟩
private def S270 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 3 571 = true) := ⟨by decide +kernel⟩
private def S271 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 12 547 = true) := ⟨by decide +kernel⟩
private def S272 : PLift (segQ (gBB 1) 2 8745854766 228238409416 114339881775 207 133 = true) := ⟨by decide +kernel⟩
private lemma O273 : gBB 2 133 8745854766 228238409416 114339881775 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 207 99793 133 S272.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 12 99781 547 S271.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 3 99778 571 S270.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 12 99766 577 S269.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 3 99763 601 S268.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 3 99760 607 S267.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 9 99751 613 S266.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 6 99745 631 S265.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 9 99736 643 S264.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 6 99730 661 S263.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 9 99721 673 S262.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 18 99703 691 S261.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 3 99700 727 S260.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 9 99691 733 S259.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 3 99688 751 S258.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 27 99661 757 S257.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 21 99640 811 S256.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 15 99625 853 S255.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 42 99583 883 S254.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 33 99550 967 S253.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 42 99508 1033 S252.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 60 99448 1117 S251.down (qloop_seg (gBB 1) 2 8745854766 228238409416 114339881775 158 99290 1237 S250.down T249.down)))))))))))))))))))))))

private def C274 : PLift (caseOK 2 4 1 131 3 = true) := ⟨by decide +kernel⟩
private def C275 : PLift (caseOK 2 4 1 131 4 = true) := ⟨by decide +kernel⟩
private def C276 : PLift (caseOK 2 4 1 131 5 = true) := ⟨by decide +kernel⟩
private def C277 : PLift (caseOK 2 4 1 131 6 = true) := ⟨by decide +kernel⟩
private def C278 : PLift (caseOK 2 4 1 131 7 = true) := ⟨by decide +kernel⟩
private lemma QH279 : qsR 2 4 1 131 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 131 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C248.down
    · exact (caseOK_of (q := 131) (e := 2) (by norm_num [PF]) O273)
    · exact C274.down
    · exact C275.down
    · exact C276.down
    · exact C277.down
    · exact C278.down
  show (smallDiv 131 || (List.range' 1 7).all (fun e => caseOK 2 4 1 131 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS280 : PLift (qsR 2 4 1 133 8 = true) := ⟨by decide +kernel⟩
private def C281 : PLift (caseOK 2 4 1 149 1 = true) := ⟨by decide +kernel⟩
private def T282 : PLift (qloop (gBB 1) 2 99551 1049 6760398794 294995471512 147920267775 = true) := ⟨by decide +kernel⟩
private def S283 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 113 823 = true) := ⟨by decide +kernel⟩
private def S284 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 81 661 = true) := ⟨by decide +kernel⟩
private def S285 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 42 577 = true) := ⟨by decide +kernel⟩
private def S286 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 18 541 = true) := ⟨by decide +kernel⟩
private def S287 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 27 487 = true) := ⟨by decide +kernel⟩
private def S288 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 15 457 = true) := ⟨by decide +kernel⟩
private def S289 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 18 421 = true) := ⟨by decide +kernel⟩
private def S290 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 12 397 = true) := ⟨by decide +kernel⟩
private def S291 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 12 373 = true) := ⟨by decide +kernel⟩
private def S292 : PLift (segQ (gBB 1) 2 6760398794 294995471512 147920267775 111 151 = true) := ⟨by decide +kernel⟩
private lemma O293 : gBB 2 151 6760398794 294995471512 147920267775 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 111 99889 151 S292.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 12 99877 373 S291.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 12 99865 397 S290.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 18 99847 421 S289.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 15 99832 457 S288.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 27 99805 487 S287.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 18 99787 541 S286.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 42 99745 577 S285.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 81 99664 661 S284.down (qloop_seg (gBB 1) 2 6760398794 294995471512 147920267775 113 99551 823 S283.down T282.down))))))))))

private def C294 : PLift (caseOK 2 4 1 149 3 = true) := ⟨by decide +kernel⟩
private def C295 : PLift (caseOK 2 4 1 149 4 = true) := ⟨by decide +kernel⟩
private def C296 : PLift (caseOK 2 4 1 149 5 = true) := ⟨by decide +kernel⟩
private def C297 : PLift (caseOK 2 4 1 149 6 = true) := ⟨by decide +kernel⟩
private def C298 : PLift (caseOK 2 4 1 149 7 = true) := ⟨by decide +kernel⟩
private lemma QH299 : qsR 2 4 1 149 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 149 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C281.down
    · exact (caseOK_of (q := 149) (e := 2) (by norm_num [PF]) O293)
    · exact C294.down
    · exact C295.down
    · exact C296.down
    · exact C297.down
    · exact C298.down
  show (smallDiv 149 || (List.range' 1 7).all (fun e => caseOK 2 4 1 149 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T300 : PLift (qloop (gBB 0) 1 73015 54309 2949429395 678076477312 339048631425 = true) := ⟨by decide +kernel⟩
private def S301 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 2039 50231 = true) := ⟨by decide +kernel⟩
private def S302 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3129 43973 = true) := ⟨by decide +kernel⟩
private def S303 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3126 37721 = true) := ⟨by decide +kernel⟩
private def S304 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3125 31471 = true) := ⟨by decide +kernel⟩
private def S305 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3128 25215 = true) := ⟨by decide +kernel⟩
private def S306 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3129 18957 = true) := ⟨by decide +kernel⟩
private def S307 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3138 12681 = true) := ⟨by decide +kernel⟩
private def S308 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3146 6389 = true) := ⟨by decide +kernel⟩
private def S309 : PLift (segQ (gBB 0) 1 2949429395 678076477312 339048631425 3025 339 = true) := ⟨by decide +kernel⟩
private lemma O310 : gBB 1 339 2949429395 678076477312 339048631425 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3025 96975 339 S309.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3146 93829 6389 S308.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3138 90691 12681 S307.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3129 87562 18957 S306.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3128 84434 25215 S305.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3125 81309 31471 S304.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3126 78183 37721 S303.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 3129 75054 43973 S302.down (qloop_seg (gBB 0) 1 2949429395 678076477312 339048631425 2039 73015 50231 S301.down T300.down)))))))))

private def H311 : PLift ((gtest 228513778997568 114259388790225 || gBB 1 339 8752016 228513778997568 114259388790225) = true) := ⟨by decide +kernel⟩
private def E312 : PLift (eloop (gBB 1) 2 337 993957706254 2006143424 1006079025 98 38272753 38386660 = true) := ⟨by decide +kernel⟩
private def T313 : PLift (qloop (gBB 0) 1 96515 7339 2708331624 738260780032 369231002175 = true) := ⟨by decide +kernel⟩
private def S314 : PLift (segQ (gBB 0) 1 2708331624 738260780032 369231002175 449 6441 = true) := ⟨by decide +kernel⟩
private def S315 : PLift (segQ (gBB 0) 1 2708331624 738260780032 369231002175 3036 369 = true) := ⟨by decide +kernel⟩
private lemma O316 : gBB 1 369 2708331624 738260780032 369231002175 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 2708331624 738260780032 369231002175 3036 96964 369 S315.down (qloop_seg (gBB 0) 1 2708331624 738260780032 369231002175 449 96515 6441 S314.down T313.down))

private def H317 : PLift ((gtest 270943712415168 135507777798225 || gBB 1 369 7379650 270943712415168 135507777798225) = true) := ⟨by decide +kernel⟩
private def E318 : PLift (eloop (gBB 1) 2 367 993957706254 2006143424 1006079025 98 49430863 49565920 = true) := ⟨by decide +kernel⟩
private def T319 : PLift (qloop (gBB 0) 1 97025 6325 2664765968 750297640576 375267476325 = true) := ⟨by decide +kernel⟩
private def S320 : PLift (segQ (gBB 0) 1 2664765968 750297640576 375267476325 2975 375 = true) := ⟨by decide +kernel⟩
private lemma O321 : gBB 1 375 2664765968 750297640576 375267476325 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 2664765968 750297640576 375267476325 2975 97025 375 S320.down T319.down)

private def H322 : PLift ((gtest 279863026078272 139974768669225 || gBB 1 375 7144144 279863026078272 139974768669225) = true) := ⟨by decide +kernel⟩
private def E323 : PLift (eloop (gBB 1) 2 373 993957706254 2006143424 1006079025 98 51895117 52034620 = true) := ⟨by decide +kernel⟩
private def T324 : PLift (qloop (gBB 1) 2 99576 1001 993957706254 2006143424 1006079025 = true) := ⟨by decide +kernel⟩
private def S325 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 87 827 = true) := ⟨by decide +kernel⟩
private def S326 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 42 743 = true) := ⟨by decide +kernel⟩
private def S327 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 33 677 = true) := ⟨by decide +kernel⟩
private def S328 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 17 643 = true) := ⟨by decide +kernel⟩
private def S329 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 18 607 = true) := ⟨by decide +kernel⟩
private def S330 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 10 587 = true) := ⟨by decide +kernel⟩
private def S331 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 20 547 = true) := ⟨by decide +kernel⟩
private def S332 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 13 521 = true) := ⟨by decide +kernel⟩
private def S333 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 17 487 = true) := ⟨by decide +kernel⟩
private def S334 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 10 467 = true) := ⟨by decide +kernel⟩
private def S335 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 3 461 = true) := ⟨by decide +kernel⟩
private def S336 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 6 449 = true) := ⟨by decide +kernel⟩
private def S337 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 8 433 = true) := ⟨by decide +kernel⟩
private def S338 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 6 421 = true) := ⟨by decide +kernel⟩
private def S339 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 10 401 = true) := ⟨by decide +kernel⟩
private def S340 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 2 397 = true) := ⟨by decide +kernel⟩
private def S341 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 11 375 = true) := ⟨by decide +kernel⟩
private def S342 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 2 369 = true) := ⟨by decide +kernel⟩
private def S343 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 14 339 = true) := ⟨by decide +kernel⟩
private def S344 : PLift (segQ (gBB 1) 2 993957706254 2006143424 1006079025 92 153 = true) := ⟨by decide +kernel⟩
private lemma O345 : gBB 2 153 993957706254 2006143424 1006079025 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 92 99908 153 S344.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 1 99907 337 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (q := 337) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 678076477312 339048631425) O310) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (n := 98) (pw := 113569) (s := 113907) H311.down E312.down))) (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 14 99893 339 S343.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 1 99892 367 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (q := 367) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 367) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (n := 99) (pw := 367) (s := 368) (rec_ok (a := gtest 738260780032 369231002175) O316) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 367) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (n := 98) (pw := 134689) (s := 135057) H317.down E318.down))) (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 2 99890 369 S342.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 1 99889 373 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (q := 373) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 373) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (n := 99) (pw := 373) (s := 374) (rec_ok (a := gtest 750297640576 375267476325) O321) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 373) (cap := 993957706254) (num := 2006143424) (den := 1006079025) (n := 98) (pw := 139129) (s := 139503) H322.down E323.down))) (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 11 99878 375 S341.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 2 99876 397 S340.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 10 99866 401 S339.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 6 99860 421 S338.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 8 99852 433 S337.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 6 99846 449 S336.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 3 99843 461 S335.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 10 99833 467 S334.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 17 99816 487 S333.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 13 99803 521 S332.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 20 99783 547 S331.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 10 99773 587 S330.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 18 99755 607 S329.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 17 99738 643 S328.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 33 99705 677 S327.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 42 99663 743 S326.down (qloop_seg (gBB 1) 2 993957706254 2006143424 1006079025 87 99576 827 S325.down T324.down)))))))))))))))))))))))

private def C346 : PLift (caseOK 2 4 1 151 2 = true) := ⟨by decide +kernel⟩
private def C347 : PLift (caseOK 2 4 1 151 3 = true) := ⟨by decide +kernel⟩
private def C348 : PLift (caseOK 2 4 1 151 4 = true) := ⟨by decide +kernel⟩
private def C349 : PLift (caseOK 2 4 1 151 5 = true) := ⟨by decide +kernel⟩
private def C350 : PLift (caseOK 2 4 1 151 6 = true) := ⟨by decide +kernel⟩
private def C351 : PLift (caseOK 2 4 1 151 7 = true) := ⟨by decide +kernel⟩
private lemma QH352 : qsR 2 4 1 151 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 151 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 151) (e := 1) (by norm_num [PF]) O345)
    · exact C346.down
    · exact C347.down
    · exact C348.down
    · exact C349.down
    · exact C350.down
    · exact C351.down
  show (smallDiv 151 || (List.range' 1 7).all (fun e => caseOK 2 4 1 151 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS353 : PLift (qsR 2 4 1 153 2 = true) := ⟨by decide +kernel⟩
private def T354 : PLift (qloop (gBB 0) 1 95790 8753 2888133116 692330654272 346244428425 = true) := ⟨by decide +kernel⟩
private def S355 : PLift (segQ (gBB 0) 1 2888133116 692330654272 346244428425 1184 6385 = true) := ⟨by decide +kernel⟩
private def S356 : PLift (segQ (gBB 0) 1 2888133116 692330654272 346244428425 3026 333 = true) := ⟨by decide +kernel⟩
private lemma O357 : gBB 1 333 2888133116 692330654272 346244428425 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 2888133116 692330654272 346244428425 3026 96974 333 S356.down (qloop_seg (gBB 0) 1 2888133116 692330654272 346244428425 1184 95790 6385 S355.down T354.down))

private def H358 : PLift ((gtest 229163531897328 114606905808675 || gBB 1 333 8725477 229163531897328 114606905808675) = true) := ⟨by decide +kernel⟩
private def E359 : PLift (eloop (gBB 1) 2 331 955972061429 2085333296 1046055675 98 36264691 36374584 = true) := ⟨by decide +kernel⟩
private def T360 : PLift (qloop (gBB 0) 1 96625 7089 2836712348 704842654048 352520762475 = true) := ⟨by decide +kernel⟩
private def S361 : PLift (segQ (gBB 0) 1 2836712348 704842654048 352520762475 347 6395 = true) := ⟨by decide +kernel⟩
private def S362 : PLift (segQ (gBB 0) 1 2836712348 704842654048 352520762475 3028 339 = true) := ⟨by decide +kernel⟩
private lemma O363 : gBB 1 339 2836712348 704842654048 352520762475 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 2836712348 704842654048 352520762475 3028 96972 339 S362.down (qloop_seg (gBB 0) 1 2836712348 704842654048 352520762475 347 96625 6395 S361.down T360.down))

private def H364 : PLift ((gtest 237534059747472 118799496954075 || gBB 1 339 8417544 237534059747472 118799496954075) = true) := ⟨by decide +kernel⟩
private def E365 : PLift (eloop (gBB 1) 2 337 955972061429 2085333296 1046055675 98 38272753 38386660 = true) := ⟨by decide +kernel⟩
private def T366 : PLift (qloop (gBB 1) 2 99618 923 955972061429 2085333296 1046055675 = true) := ⟨by decide +kernel⟩
private def S367 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 50 823 = true) := ⟨by decide +kernel⟩
private def S368 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 66 691 = true) := ⟨by decide +kernel⟩
private def S369 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 24 643 = true) := ⟨by decide +kernel⟩
private def S370 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 21 601 = true) := ⟨by decide +kernel⟩
private def S371 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 19 563 = true) := ⟨by decide +kernel⟩
private def S372 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 21 521 = true) := ⟨by decide +kernel⟩
private def S373 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 21 479 = true) := ⟨by decide +kernel⟩
private def S374 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 9 461 = true) := ⟨by decide +kernel⟩
private def S375 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 9 443 = true) := ⟨by decide +kernel⟩
private def S376 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 6 431 = true) := ⟨by decide +kernel⟩
private def S377 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 6 419 = true) := ⟨by decide +kernel⟩
private def S378 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 11 397 = true) := ⟨by decide +kernel⟩
private def S379 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 7 383 = true) := ⟨by decide +kernel⟩
private def S380 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 5 373 = true) := ⟨by decide +kernel⟩
private def S381 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 3 367 = true) := ⟨by decide +kernel⟩
private def S382 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 14 339 = true) := ⟨by decide +kernel⟩
private def S383 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 2 333 = true) := ⟨by decide +kernel⟩
private def S384 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 7 317 = true) := ⟨by decide +kernel⟩
private def S385 : PLift (segQ (gBB 1) 2 955972061429 2085333296 1046055675 79 159 = true) := ⟨by decide +kernel⟩
private lemma O386 : gBB 2 159 955972061429 2085333296 1046055675 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 79 99921 159 S385.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 7 99914 317 S384.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 1 99913 331 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 955972061429) (num := 2085333296) (den := 1046055675) (q := 331) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 955972061429) (num := 2085333296) (den := 1046055675) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 692330654272 346244428425) O357) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 955972061429) (num := 2085333296) (den := 1046055675) (n := 98) (pw := 109561) (s := 109893) H358.down E359.down))) (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 2 99911 333 S383.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 1 99910 337 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 955972061429) (num := 2085333296) (den := 1046055675) (q := 337) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 955972061429) (num := 2085333296) (den := 1046055675) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 704842654048 352520762475) O363) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 955972061429) (num := 2085333296) (den := 1046055675) (n := 98) (pw := 113569) (s := 113907) H364.down E365.down))) (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 14 99896 339 S382.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 3 99893 367 S381.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 5 99888 373 S380.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 7 99881 383 S379.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 11 99870 397 S378.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 6 99864 419 S377.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 6 99858 431 S376.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 9 99849 443 S375.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 9 99840 461 S374.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 21 99819 479 S373.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 21 99798 521 S372.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 19 99779 563 S371.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 21 99758 601 S370.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 24 99734 643 S369.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 66 99668 691 S368.down (qloop_seg (gBB 1) 2 955972061429 2085333296 1046055675 50 99618 823 S367.down T366.down)))))))))))))))))))))

private def C387 : PLift (caseOK 2 4 1 157 2 = true) := ⟨by decide +kernel⟩
private def C388 : PLift (caseOK 2 4 1 157 3 = true) := ⟨by decide +kernel⟩
private def C389 : PLift (caseOK 2 4 1 157 4 = true) := ⟨by decide +kernel⟩
private def C390 : PLift (caseOK 2 4 1 157 5 = true) := ⟨by decide +kernel⟩
private def C391 : PLift (caseOK 2 4 1 157 6 = true) := ⟨by decide +kernel⟩
private def C392 : PLift (caseOK 2 4 1 157 7 = true) := ⟨by decide +kernel⟩
private lemma QH393 : qsR 2 4 1 157 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 1 157 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 157) (e := 1) (by norm_num [PF]) O386)
    · exact C387.down
    · exact C388.down
    · exact C389.down
    · exact C390.down
    · exact C391.down
    · exact C392.down
  show (smallDiv 157 || (List.range' 1 7).all (fun e => caseOK 2 4 1 157 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS394 : PLift (qsR 2 4 1 159 500 = true) := ⟨by decide +kernel⟩
private def QS395 : PLift (qsR 2 4 1 1159 500 = true) := ⟨by decide +kernel⟩
private def QS396 : PLift (qsR 2 4 1 2159 500 = true) := ⟨by decide +kernel⟩
private def QS397 : PLift (qsR 2 4 1 3159 170 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 2 4 1 = true) := ⟨box_of XB73.down (qs_cut 1730 (qs_split 39 10 1720 QS74.down (qs_split 59 1 1719 QS75.down (qs_split 61 1 1718 QH87 (qs_split 63 2 1716 QS88.down (qs_split 67 1 1715 QH100 (qs_split 69 7 1708 QS101.down (qs_split 83 3 1705 QS102.down (qs_split 89 6 1699 QS103.down (qs_split 101 1 1698 QS104.down (qs_split 103 1 1697 QH115 (qs_split 105 4 1693 QS116.down (qs_split 113 1 1692 QH132 (qs_split 115 6 1686 QS133.down (qs_split 127 1 1685 QH246 (qs_split 129 1 1684 QS247.down (qs_split 131 1 1683 QH279 (qs_split 133 8 1675 QS280.down (qs_split 149 1 1674 QH299 (qs_split 151 1 1673 QH352 (qs_split 153 2 1671 QS353.down (qs_split 157 1 1670 QH393 (qs_split 159 500 1170 QS394.down (qs_split 1159 500 670 QS395.down (qs_split 2159 500 170 QS396.down QS397.down)))))))))))))))))))))))) (by decide +kernel))⟩

private def XB398 : PLift (baseB 2 4 2 = true) := ⟨by decide +kernel⟩
private def QS399 : PLift (qsR 2 4 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS400 : PLift (qsR 2 4 2 1039 189 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 2 4 2 = true) := ⟨box_of XB398.down (qs_cut 689 (qs_split 39 500 189 QS399.down QS400.down) (by decide +kernel))⟩

private def X21 : PLift (boxOK 2 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 267 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 2 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 96 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 2 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def XB401 : PLift (baseB 2 5 1 = true) := ⟨by decide +kernel⟩
private def QS402 : PLift (qsR 2 5 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS403 : PLift (qsR 2 5 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS404 : PLift (qsR 2 5 1 2039 55 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 2 5 1 = true) := ⟨box_of XB401.down (qs_cut 1055 (qs_split 39 500 555 QS402.down (qs_split 1039 500 55 QS403.down QS404.down)) (by decide +kernel))⟩

private def X25 : PLift (boxOK 2 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 416 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 2 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 156 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 2 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 2 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB405 : PLift (baseB 2 6 1 = true) := ⟨by decide +kernel⟩
private def QS406 : PLift (qsR 2 6 1 39 11 = true) := ⟨by decide +kernel⟩
private def QS407 : PLift (qsR 2 6 1 61 3 = true) := ⟨by decide +kernel⟩
private def QS408 : PLift (qsR 2 6 1 67 8 = true) := ⟨by decide +kernel⟩
private def QS409 : PLift (qsR 2 6 1 83 10 = true) := ⟨by decide +kernel⟩
private def QS410 : PLift (qsR 2 6 1 103 12 = true) := ⟨by decide +kernel⟩
private def T411 : PLift (qloop (gBB 0) 1 97134 6335 40130131 49836352047104 24918931743825 = true) := ⟨by decide +kernel⟩
private def S412 : PLift (segQ (gBB 0) 1 40130131 49836352047104 24918931743825 2866 603 = true) := ⟨by decide +kernel⟩
private lemma O413 : gBB 1 603 40130131 49836352047104 24918931743825 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 40130131 49836352047104 24918931743825 2866 97134 603 S412.down T411.down)

private def E414 : PLift (eloop (gBB 1) 2 601 24118208845 82784637952 41462448825 99 361201 361803 = true) := ⟨by decide +kernel⟩
private def T415 : PLift (qloop (gBB 0) 1 97152 6305 39733457 50333059874816 25167706436775 = true) := ⟨by decide +kernel⟩
private def S416 : PLift (segQ (gBB 0) 1 39733457 50333059874816 25167706436775 2848 609 = true) := ⟨by decide +kernel⟩
private lemma O417 : gBB 1 609 39733457 50333059874816 25167706436775 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 39733457 50333059874816 25167706436775 2848 97152 609 S416.down T415.down)

private def E418 : PLift (eloop (gBB 1) 2 607 24118208845 82784637952 41462448825 99 368449 369057 = true) := ⟨by decide +kernel⟩
private def T419 : PLift (qloop (gBB 0) 1 97171 6273 39344549 50829767702528 25416481129725 = true) := ⟨by decide +kernel⟩
private def S420 : PLift (segQ (gBB 0) 1 39344549 50829767702528 25416481129725 2829 615 = true) := ⟨by decide +kernel⟩
private lemma O421 : gBB 1 615 39344549 50829767702528 25416481129725 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 39344549 50829767702528 25416481129725 2829 97171 615 S420.down T419.down)

private def E422 : PLift (eloop (gBB 1) 2 613 24118208845 82784637952 41462448825 99 375769 376383 = true) := ⟨by decide +kernel⟩
private def T423 : PLift (qloop (gBB 0) 1 97225 6183 38222201 52319891185664 26162805208575 = true) := ⟨by decide +kernel⟩
private def S424 : PLift (segQ (gBB 0) 1 38222201 52319891185664 26162805208575 2775 633 = true) := ⟨by decide +kernel⟩
private lemma O425 : gBB 1 633 38222201 52319891185664 26162805208575 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 38222201 52319891185664 26162805208575 2775 97225 633 S424.down T423.down)

private def E426 : PLift (eloop (gBB 1) 2 631 24118208845 82784637952 41462448825 99 398161 398793 = true) := ⟨by decide +kernel⟩
private def T427 : PLift (qloop (gBB 0) 1 97260 6125 37508878 53313306841088 26660354594475 = true) := ⟨by decide +kernel⟩
private def S428 : PLift (segQ (gBB 0) 1 37508878 53313306841088 26660354594475 2740 645 = true) := ⟨by decide +kernel⟩
private lemma O429 : gBB 1 645 37508878 53313306841088 26660354594475 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 37508878 53313306841088 26660354594475 2740 97260 645 S428.down T427.down)

private def E430 : PLift (eloop (gBB 1) 2 643 24118208845 82784637952 41462448825 99 413449 414093 = true) := ⟨by decide +kernel⟩
private def T431 : PLift (qloop (gBB 0) 1 97311 6041 36487456 54803430324224 27406678673325 = true) := ⟨by decide +kernel⟩
private def S432 : PLift (segQ (gBB 0) 1 36487456 54803430324224 27406678673325 2689 663 = true) := ⟨by decide +kernel⟩
private lemma O433 : gBB 1 663 36487456 54803430324224 27406678673325 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 36487456 54803430324224 27406678673325 2689 97311 663 S432.down T431.down)

private def E434 : PLift (eloop (gBB 1) 2 661 24118208845 82784637952 41462448825 99 436921 437583 = true) := ⟨by decide +kernel⟩
private def T435 : PLift (qloop (gBB 0) 1 97344 5987 35836863 55796845979648 27904228059225 = true) := ⟨by decide +kernel⟩
private def S436 : PLift (segQ (gBB 0) 1 35836863 55796845979648 27904228059225 2656 675 = true) := ⟨by decide +kernel⟩
private lemma O437 : gBB 1 675 35836863 55796845979648 27904228059225 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 35836863 55796845979648 27904228059225 2656 97344 675 S436.down T435.down)

private def E438 : PLift (eloop (gBB 1) 2 673 24118208845 82784637952 41462448825 99 452929 453603 = true) := ⟨by decide +kernel⟩
private def T439 : PLift (qloop (gBB 0) 1 97392 5909 34903341 57286969462784 28650552138075 = true) := ⟨by decide +kernel⟩
private def S440 : PLift (segQ (gBB 0) 1 34903341 57286969462784 28650552138075 2608 693 = true) := ⟨by decide +kernel⟩
private lemma O441 : gBB 1 693 34903341 57286969462784 28650552138075 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 34903341 57286969462784 28650552138075 2608 97392 693 S440.down T439.down)

private def E442 : PLift (eloop (gBB 1) 2 691 24118208845 82784637952 41462448825 99 477481 478173 = true) := ⟨by decide +kernel⟩
private def T443 : PLift (qloop (gBB 1) 2 99179 1771 24118208845 82784637952 41462448825 = true) := ⟨by decide +kernel⟩
private def S444 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 190 1391 = true) := ⟨by decide +kernel⟩
private def S445 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 50 1291 = true) := ⟨by decide +kernel⟩
private def S446 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 45 1201 = true) := ⟨by decide +kernel⟩
private def S447 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 39 1123 = true) := ⟨by decide +kernel⟩
private def S448 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 18 1087 = true) := ⟨by decide +kernel⟩
private def S449 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 27 1033 = true) := ⟨by decide +kernel⟩
private def S450 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 18 997 = true) := ⟨by decide +kernel⟩
private def S451 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 15 967 = true) := ⟨by decide +kernel⟩
private def S452 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 30 907 = true) := ⟨by decide +kernel⟩
private def S453 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 12 883 = true) := ⟨by decide +kernel⟩
private def S454 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 3 877 = true) := ⟨by decide +kernel⟩
private def S455 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 12 853 = true) := ⟨by decide +kernel⟩
private def S456 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 15 823 = true) := ⟨by decide +kernel⟩
private def S457 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 6 811 = true) := ⟨by decide +kernel⟩
private def S458 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 12 787 = true) := ⟨by decide +kernel⟩
private def S459 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 15 757 = true) := ⟨by decide +kernel⟩
private def S460 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 3 751 = true) := ⟨by decide +kernel⟩
private def S461 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 9 733 = true) := ⟨by decide +kernel⟩
private def S462 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 20 693 = true) := ⟨by decide +kernel⟩
private def S463 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 8 675 = true) := ⟨by decide +kernel⟩
private def S464 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 5 663 = true) := ⟨by decide +kernel⟩
private def S465 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 8 645 = true) := ⟨by decide +kernel⟩
private def S466 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 5 633 = true) := ⟨by decide +kernel⟩
private def S467 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 8 615 = true) := ⟨by decide +kernel⟩
private def S468 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 2 609 = true) := ⟨by decide +kernel⟩
private def S469 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 2 603 = true) := ⟨by decide +kernel⟩
private def S470 : PLift (segQ (gBB 1) 2 24118208845 82784637952 41462448825 236 129 = true) := ⟨by decide +kernel⟩
private lemma O471 : gBB 2 129 24118208845 82784637952 41462448825 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 236 99764 129 S470.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99763 601 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 601) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 601) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 601) (s := 602) (rec_ok (a := gtest 49836352047104 24918931743825) O413) E414.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 2 99761 603 S469.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99760 607 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 607) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 607) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 607) (s := 608) (rec_ok (a := gtest 50333059874816 25167706436775) O417) E418.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 2 99758 609 S468.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99757 613 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 613) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 613) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 613) (s := 614) (rec_ok (a := gtest 50829767702528 25416481129725) O421) E422.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 8 99749 615 S467.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99748 631 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 631) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 631) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 631) (s := 632) (rec_ok (a := gtest 52319891185664 26162805208575) O425) E426.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 5 99743 633 S466.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99742 643 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 643) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 643) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 643) (s := 644) (rec_ok (a := gtest 53313306841088 26660354594475) O429) E430.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 8 99734 645 S465.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99733 661 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 661) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 661) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 661) (s := 662) (rec_ok (a := gtest 54803430324224 27406678673325) O433) E434.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 5 99728 663 S464.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99727 673 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 673) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 673) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 673) (s := 674) (rec_ok (a := gtest 55796845979648 27904228059225) O437) E438.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 8 99719 675 S463.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 1 99718 691 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (q := 691) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 691) (cap := 24118208845) (num := 82784637952) (den := 41462448825) (n := 99) (pw := 691) (s := 692) (rec_ok (a := gtest 57286969462784 28650552138075) O441) E442.down)) (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 20 99698 693 S462.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 9 99689 733 S461.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 3 99686 751 S460.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 15 99671 757 S459.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 12 99659 787 S458.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 6 99653 811 S457.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 15 99638 823 S456.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 12 99626 853 S455.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 3 99623 877 S454.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 12 99611 883 S453.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 30 99581 907 S452.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 15 99566 967 S451.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 18 99548 997 S450.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 27 99521 1033 S449.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 18 99503 1087 S448.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 39 99464 1123 S447.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 45 99419 1201 S446.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 50 99369 1291 S445.down (qloop_seg (gBB 1) 2 24118208845 82784637952 41462448825 190 99179 1391 S444.down T443.down)))))))))))))))))))))))))))))))))))

private def C472 : PLift (caseOK 2 6 1 127 2 = true) := ⟨by decide +kernel⟩
private def C473 : PLift (caseOK 2 6 1 127 3 = true) := ⟨by decide +kernel⟩
private def C474 : PLift (caseOK 2 6 1 127 4 = true) := ⟨by decide +kernel⟩
private def C475 : PLift (caseOK 2 6 1 127 5 = true) := ⟨by decide +kernel⟩
private def C476 : PLift (caseOK 2 6 1 127 6 = true) := ⟨by decide +kernel⟩
private def C477 : PLift (caseOK 2 6 1 127 7 = true) := ⟨by decide +kernel⟩
private lemma QH478 : qsR 2 6 1 127 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 6 1 127 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 127) (e := 1) (by norm_num [PF]) O471)
    · exact C472.down
    · exact C473.down
    · exact C474.down
    · exact C475.down
    · exact C476.down
    · exact C477.down
  show (smallDiv 127 || (List.range' 1 7).all (fun e => caseOK 2 6 1 127 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS479 : PLift (qsR 2 6 1 129 11 = true) := ⟨by decide +kernel⟩
private def T480 : PLift (qloop (gBB 0) 1 96467 7435 55272073 36176886785024 18092319106575 = true) := ⟨by decide +kernel⟩
private def S481 : PLift (segQ (gBB 0) 1 55272073 36176886785024 18092319106575 381 6673 = true) := ⟨by decide +kernel⟩
private def S482 : PLift (segQ (gBB 0) 1 55272073 36176886785024 18092319106575 3152 369 = true) := ⟨by decide +kernel⟩
private lemma O483 : gBB 1 369 55272073 36176886785024 18092319106575 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 55272073 36176886785024 18092319106575 3152 96848 369 S482.down (qloop_seg (gBB 0) 1 55272073 36176886785024 18092319106575 381 96467 6673 S481.down T480.down))

private def H484 : PLift ((gtest 13277015756861376 6639881112113025 || gBB 1 369 150605 13277015756861376 6639881112113025) = true) := ⟨by decide +kernel⟩
private def E485 : PLift (eloop (gBB 1) 2 367 20284851148 98306757568 49297872225 98 49430863 49565920 = true) := ⟨by decide +kernel⟩
private def T486 : PLift (qloop (gBB 0) 1 96500 7375 54382978 36766727330432 18388106339925 = true) := ⟨by decide +kernel⟩
private def S487 : PLift (segQ (gBB 0) 1 54382978 36766727330432 18388106339925 346 6683 = true) := ⟨by decide +kernel⟩
private def S488 : PLift (segQ (gBB 0) 1 54382978 36766727330432 18388106339925 3154 375 = true) := ⟨by decide +kernel⟩
private lemma O489 : gBB 1 375 54382978 36766727330432 18388106339925 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 54382978 36766727330432 18388106339925 3154 96846 375 S488.down (qloop_seg (gBB 0) 1 54382978 36766727330432 18388106339925 346 96500 6683 S487.down T486.down))

private def H490 : PLift ((gtest 13714087601008704 6858763664792025 || gBB 1 375 145798 13714087601008704 6858763664792025) = true) := ⟨by decide +kernel⟩
private def E491 : PLift (eloop (gBB 1) 2 373 20284851148 98306757568 49297872225 98 51895117 52034620 = true) := ⟨by decide +kernel⟩
private def T492 : PLift (qloop (gBB 1) 2 99566 1021 20284851148 98306757568 49297872225 = true) := ⟨by decide +kernel⟩
private def S493 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 147 727 = true) := ⟨by decide +kernel⟩
private def S494 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 57 613 = true) := ⟨by decide +kernel⟩
private def S495 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 21 571 = true) := ⟨by decide +kernel⟩
private def S496 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 24 523 = true) := ⟨by decide +kernel⟩
private def S497 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 30 463 = true) := ⟨by decide +kernel⟩
private def S498 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 15 433 = true) := ⟨by decide +kernel⟩
private def S499 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 6 421 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 23 375 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 2 369 = true) := ⟨by decide +kernel⟩
private def S502 : PLift (segQ (gBB 1) 2 20284851148 98306757568 49297872225 107 153 = true) := ⟨by decide +kernel⟩
private lemma O503 : gBB 2 153 20284851148 98306757568 49297872225 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 107 99893 153 S502.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 1 99892 367 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 20284851148) (num := 98306757568) (den := 49297872225) (q := 367) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 367) (cap := 20284851148) (num := 98306757568) (den := 49297872225) (n := 99) (pw := 367) (s := 368) (rec_ok (a := gtest 36176886785024 18092319106575) O483) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 367) (cap := 20284851148) (num := 98306757568) (den := 49297872225) (n := 98) (pw := 134689) (s := 135057) H484.down E485.down))) (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 2 99890 369 S501.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 1 99889 373 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 20284851148) (num := 98306757568) (den := 49297872225) (q := 373) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 373) (cap := 20284851148) (num := 98306757568) (den := 49297872225) (n := 99) (pw := 373) (s := 374) (rec_ok (a := gtest 36766727330432 18388106339925) O489) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 373) (cap := 20284851148) (num := 98306757568) (den := 49297872225) (n := 98) (pw := 139129) (s := 139503) H490.down E491.down))) (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 23 99866 375 S500.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 6 99860 421 S499.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 15 99845 433 S498.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 30 99815 463 S497.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 24 99791 523 S496.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 21 99770 571 S495.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 57 99713 613 S494.down (qloop_seg (gBB 1) 2 20284851148 98306757568 49297872225 147 99566 727 S493.down T492.down))))))))))))

private def C504 : PLift (caseOK 2 6 1 151 2 = true) := ⟨by decide +kernel⟩
private def C505 : PLift (caseOK 2 6 1 151 3 = true) := ⟨by decide +kernel⟩
private def C506 : PLift (caseOK 2 6 1 151 4 = true) := ⟨by decide +kernel⟩
private def C507 : PLift (caseOK 2 6 1 151 5 = true) := ⟨by decide +kernel⟩
private def C508 : PLift (caseOK 2 6 1 151 6 = true) := ⟨by decide +kernel⟩
private def C509 : PLift (caseOK 2 6 1 151 7 = true) := ⟨by decide +kernel⟩
private lemma QH510 : qsR 2 6 1 151 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 6 1 151 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 151) (e := 1) (by norm_num [PF]) O503)
    · exact C504.down
    · exact C505.down
    · exact C506.down
    · exact C507.down
    · exact C508.down
    · exact C509.down
  show (smallDiv 151 || (List.range' 1 7).all (fun e => caseOK 2 6 1 151 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS511 : PLift (qsR 2 6 1 153 2 = true) := ⟨by decide +kernel⟩
private def T512 : PLift (qloop (gBB 0) 1 96327 7679 58941492 33926179440704 16965976992825 = true) := ⟨by decide +kernel⟩
private def S513 : PLift (segQ (gBB 0) 1 58941492 33926179440704 16965976992825 528 6623 = true) := ⟨by decide +kernel⟩
private def S514 : PLift (segQ (gBB 0) 1 58941492 33926179440704 16965976992825 3145 333 = true) := ⟨by decide +kernel⟩
private lemma O515 : gBB 1 333 58941492 33926179440704 16965976992825 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 58941492 33926179440704 16965976992825 3145 96855 333 S514.down (qloop_seg (gBB 0) 1 58941492 33926179440704 16965976992825 528 96327 6623 S513.down T512.down))

private def H516 : PLift ((gtest 11229667582160496 5615738384625075 || gBB 1 333 178070 11229667582160496 5615738384625075) = true) := ⟨by decide +kernel⟩
private def E517 : PLift (eloop (gBB 1) 2 331 19509633906 102187287472 51256728075 98 36264691 36374584 = true) := ⟨by decide +kernel⟩
private def T518 : PLift (qloop (gBB 0) 1 96365 7609 57892088 34539303165536 17273517361275 = true) := ⟨by decide +kernel⟩
private def S519 : PLift (segQ (gBB 0) 1 57892088 34539303165536 17273517361275 487 6635 = true) := ⟨by decide +kernel⟩
private def S520 : PLift (segQ (gBB 0) 1 57892088 34539303165536 17273517361275 3148 339 = true) := ⟨by decide +kernel⟩
private lemma O521 : gBB 1 339 57892088 34539303165536 17273517361275 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 57892088 34539303165536 17273517361275 3148 96852 339 S520.down (qloop_seg (gBB 0) 1 57892088 34539303165536 17273517361275 487 96365 6635 S519.down T518.down))

private def H522 : PLift ((gtest 11639847354073104 5821175350749675 || gBB 1 339 171786 11639847354073104 5821175350749675) = true) := ⟨by decide +kernel⟩
private def E523 : PLift (eloop (gBB 1) 2 337 19509633906 102187287472 51256728075 98 38272753 38386660 = true) := ⟨by decide +kernel⟩
private def T524 : PLift (qloop (gBB 1) 2 99609 941 19509633906 102187287472 51256728075 = true) := ⟨by decide +kernel⟩
private def S525 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 149 643 = true) := ⟨by decide +kernel⟩
private def S526 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 36 571 = true) := ⟨by decide +kernel⟩
private def S527 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 42 487 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 27 433 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 18 397 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 12 373 = true) := ⟨by decide +kernel⟩
private def S531 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 17 339 = true) := ⟨by decide +kernel⟩
private def S532 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 2 333 = true) := ⟨by decide +kernel⟩
private def S533 : PLift (segQ (gBB 1) 2 19509633906 102187287472 51256728075 86 159 = true) := ⟨by decide +kernel⟩
private lemma O534 : gBB 2 159 19509633906 102187287472 51256728075 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 86 99914 159 S533.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 1 99913 331 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 19509633906) (num := 102187287472) (den := 51256728075) (q := 331) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 19509633906) (num := 102187287472) (den := 51256728075) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 33926179440704 16965976992825) O515) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 19509633906) (num := 102187287472) (den := 51256728075) (n := 98) (pw := 109561) (s := 109893) H516.down E517.down))) (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 2 99911 333 S532.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 1 99910 337 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 19509633906) (num := 102187287472) (den := 51256728075) (q := 337) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 19509633906) (num := 102187287472) (den := 51256728075) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 34539303165536 17273517361275) O521) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 19509633906) (num := 102187287472) (den := 51256728075) (n := 98) (pw := 113569) (s := 113907) H522.down E523.down))) (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 17 99893 339 S531.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 12 99881 373 S530.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 18 99863 397 S529.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 27 99836 433 S528.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 42 99794 487 S527.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 36 99758 571 S526.down (qloop_seg (gBB 1) 2 19509633906 102187287472 51256728075 149 99609 643 S525.down T524.down)))))))))))

private def C535 : PLift (caseOK 2 6 1 157 2 = true) := ⟨by decide +kernel⟩
private def C536 : PLift (caseOK 2 6 1 157 3 = true) := ⟨by decide +kernel⟩
private def C537 : PLift (caseOK 2 6 1 157 4 = true) := ⟨by decide +kernel⟩
private def C538 : PLift (caseOK 2 6 1 157 5 = true) := ⟨by decide +kernel⟩
private def C539 : PLift (caseOK 2 6 1 157 6 = true) := ⟨by decide +kernel⟩
private def C540 : PLift (caseOK 2 6 1 157 7 = true) := ⟨by decide +kernel⟩
private lemma QH541 : qsR 2 6 1 157 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 6 1 157 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 157) (e := 1) (by norm_num [PF]) O534)
    · exact C535.down
    · exact C536.down
    · exact C537.down
    · exact C538.down
    · exact C539.down
    · exact C540.down
  show (smallDiv 157 || (List.range' 1 7).all (fun e => caseOK 2 6 1 157 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS542 : PLift (qsR 2 6 1 159 500 = true) := ⟨by decide +kernel⟩
private def QS543 : PLift (qsR 2 6 1 1159 81 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 2 6 1 = true) := ⟨box_of XB405.down (qs_cut 641 (qs_split 39 11 630 QS406.down (qs_split 61 3 627 QS407.down (qs_split 67 8 619 QS408.down (qs_split 83 10 609 QS409.down (qs_split 103 12 597 QS410.down (qs_split 127 1 596 QH478 (qs_split 129 11 585 QS479.down (qs_split 151 1 584 QH510 (qs_split 153 2 582 QS511.down (qs_split 157 1 581 QH541 (qs_split 159 500 81 QS542.down QS543.down))))))))))) (by decide +kernel))⟩

private def X30 : PLift (boxOK 2 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 248 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 2 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 2 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 2 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 386 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 2 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 144 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 2 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 2 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 2 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 230 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 2 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 2 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 2 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 133 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 2 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 2 9 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 2 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 2 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 2 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 2 11 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 2 12 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 2 13 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB544 : PLift (baseB 3 1 1 = true) := ⟨by decide +kernel⟩
private def QS545 : PLift (qsR 3 1 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS546 : PLift (qsR 3 1 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS547 : PLift (qsR 3 1 1 2039 500 = true) := ⟨by decide +kernel⟩
private def QS548 : PLift (qsR 3 1 1 3039 500 = true) := ⟨by decide +kernel⟩
private def QS549 : PLift (qsR 3 1 1 4039 500 = true) := ⟨by decide +kernel⟩
private def QS550 : PLift (qsR 3 1 1 5039 500 = true) := ⟨by decide +kernel⟩
private def QS551 : PLift (qsR 3 1 1 6039 500 = true) := ⟨by decide +kernel⟩
private def QS552 : PLift (qsR 3 1 1 7039 500 = true) := ⟨by decide +kernel⟩
private def QS553 : PLift (qsR 3 1 1 8039 500 = true) := ⟨by decide +kernel⟩
private def QS554 : PLift (qsR 3 1 1 9039 500 = true) := ⟨by decide +kernel⟩
private def QS555 : PLift (qsR 3 1 1 10039 16 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 3 1 1 = true) := ⟨box_of XB544.down (qs_cut 5016 (qs_split 39 500 4516 QS545.down (qs_split 1039 500 4016 QS546.down (qs_split 2039 500 3516 QS547.down (qs_split 3039 500 3016 QS548.down (qs_split 4039 500 2516 QS549.down (qs_split 5039 500 2016 QS550.down (qs_split 6039 500 1516 QS551.down (qs_split 7039 500 1016 QS552.down (qs_split 8039 500 516 QS553.down (qs_split 9039 500 16 QS554.down QS555.down)))))))))) (by decide +kernel))⟩

private def XB556 : PLift (baseB 3 1 2 = true) := ⟨by decide +kernel⟩
private def QS557 : PLift (qsR 3 1 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS558 : PLift (qsR 3 1 2 1039 500 = true) := ⟨by decide +kernel⟩
private def QS559 : PLift (qsR 3 1 2 2039 500 = true) := ⟨by decide +kernel⟩
private def QS560 : PLift (qsR 3 1 2 3039 500 = true) := ⟨by decide +kernel⟩
private def QS561 : PLift (qsR 3 1 2 4039 22 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB556.down (qs_cut 2022 (qs_split 39 500 1522 QS557.down (qs_split 1039 500 1022 QS558.down (qs_split 2039 500 522 QS559.down (qs_split 3039 500 22 QS560.down QS561.down)))) (by decide +kernel))⟩

private def XB562 : PLift (baseB 3 1 3 = true) := ⟨by decide +kernel⟩
private def QS563 : PLift (qsR 3 1 3 39 500 = true) := ⟨by decide +kernel⟩
private def QS564 : PLift (qsR 3 1 3 1039 308 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 3 1 3 = true) := ⟨box_of XB562.down (qs_cut 808 (qs_split 39 500 308 QS563.down QS564.down) (by decide +kernel))⟩

private def X52 : PLift (boxOK 3 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 315 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 3 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 116 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 3 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 3 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB565 : PLift (baseB 3 2 1 = true) := ⟨by decide +kernel⟩
private def QS566 : PLift (qsR 3 2 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS567 : PLift (qsR 3 2 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS568 : PLift (qsR 3 2 1 2039 500 = true) := ⟨by decide +kernel⟩
private def QS569 : PLift (qsR 3 2 1 3039 500 = true) := ⟨by decide +kernel⟩
private def QS570 : PLift (qsR 3 2 1 4039 500 = true) := ⟨by decide +kernel⟩
private def QS571 : PLift (qsR 3 2 1 5039 500 = true) := ⟨by decide +kernel⟩
private def QS572 : PLift (qsR 3 2 1 6039 76 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 3 2 1 = true) := ⟨box_of XB565.down (qs_cut 3076 (qs_split 39 500 2576 QS566.down (qs_split 1039 500 2076 QS567.down (qs_split 2039 500 1576 QS568.down (qs_split 3039 500 1076 QS569.down (qs_split 4039 500 576 QS570.down (qs_split 5039 500 76 QS571.down QS572.down)))))) (by decide +kernel))⟩

private def XB573 : PLift (baseB 3 2 2 = true) := ⟨by decide +kernel⟩
private def QS574 : PLift (qsR 3 2 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS575 : PLift (qsR 3 2 2 1039 500 = true) := ⟨by decide +kernel⟩
private def QS576 : PLift (qsR 3 2 2 2039 235 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB573.down (qs_cut 1235 (qs_split 39 500 735 QS574.down (qs_split 1039 500 235 QS575.down QS576.down)) (by decide +kernel))⟩

private def X58 : PLift (boxOK 3 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 489 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 3 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 186 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 3 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 3 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def XB577 : PLift (baseB 3 3 1 = true) := ⟨by decide +kernel⟩
private def QS578 : PLift (qsR 3 3 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS579 : PLift (qsR 3 3 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS580 : PLift (qsR 3 3 1 2039 500 = true) := ⟨by decide +kernel⟩
private def QS581 : PLift (qsR 3 3 1 3039 383 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 3 3 1 = true) := ⟨box_of XB577.down (qs_cut 1883 (qs_split 39 500 1383 QS578.down (qs_split 1039 500 883 QS579.down (qs_split 2039 500 383 QS580.down QS581.down))) (by decide +kernel))⟩

private def XB582 : PLift (baseB 3 3 2 = true) := ⟨by decide +kernel⟩
private def QS583 : PLift (qsR 3 3 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS584 : PLift (qsR 3 3 2 1039 251 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB582.down (qs_cut 751 (qs_split 39 500 251 QS583.down QS584.down) (by decide +kernel))⟩

private def X64 : PLift (boxOK 3 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 292 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 3 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 106 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 3 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def XB585 : PLift (baseB 3 4 1 = true) := ⟨by decide +kernel⟩
private def QS586 : PLift (qsR 3 4 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS587 : PLift (qsR 3 4 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS588 : PLift (qsR 3 4 1 2039 150 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 3 4 1 = true) := ⟨box_of XB585.down (qs_cut 1150 (qs_split 39 500 650 QS586.down (qs_split 1039 500 150 QS587.down QS588.down)) (by decide +kernel))⟩

private def X68 : PLift (boxOK 3 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 454 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 3 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 172 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 3 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 3 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def XB589 : PLift (baseB 3 5 1 = true) := ⟨by decide +kernel⟩
private def QS590 : PLift (qsR 3 5 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS591 : PLift (qsR 3 5 1 1039 199 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 3 5 1 = true) := ⟨box_of XB589.down (qs_cut 699 (qs_split 39 500 199 QS590.down QS591.down) (by decide +kernel))⟩

private def X73 : PLift (boxOK 3 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 271 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 3 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 3 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 3 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 422 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 3 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 159 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 3 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 3 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 3 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 251 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 3 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 3 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 3 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 147 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 3 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 3 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 3 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 3 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 3 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 3 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 3 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 3 12 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB592 : PLift (baseB 4 1 1 = true) := ⟨by decide +kernel⟩
private def QS593 : PLift (qsR 4 1 1 39 423 = true) := ⟨by decide +kernel⟩
private def QS594 : PLift (qsR 4 1 1 885 500 = true) := ⟨by decide +kernel⟩
private def QS595 : PLift (qsR 4 1 1 1885 500 = true) := ⟨by decide +kernel⟩
private def QS596 : PLift (qsR 4 1 1 2885 500 = true) := ⟨by decide +kernel⟩
private def QS597 : PLift (qsR 4 1 1 3885 500 = true) := ⟨by decide +kernel⟩
private def QS598 : PLift (qsR 4 1 1 4885 500 = true) := ⟨by decide +kernel⟩
private def QS599 : PLift (qsR 4 1 1 5885 425 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB592.down (qs_cut 3348 (qs_split 39 423 2925 QS593.down (qs_split 885 500 2425 QS594.down (qs_split 1885 500 1925 QS595.down (qs_split 2885 500 1425 QS596.down (qs_split 3885 500 925 QS597.down (qs_split 4885 500 425 QS598.down QS599.down)))))) (by decide +kernel))⟩

private def XB600 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def QS601 : PLift (qsR 4 1 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS602 : PLift (qsR 4 1 2 1039 500 = true) := ⟨by decide +kernel⟩
private def QS603 : PLift (qsR 4 1 2 2039 345 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB600.down (qs_cut 1345 (qs_split 39 500 845 QS601.down (qs_split 1039 500 345 QS602.down QS603.down)) (by decide +kernel))⟩

private def XB604 : PLift (baseB 4 1 3 = true) := ⟨by decide +kernel⟩
private def QS605 : PLift (qsR 4 1 3 39 500 = true) := ⟨by decide +kernel⟩
private def QS606 : PLift (qsR 4 1 3 1039 33 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB604.down (qs_cut 533 (qs_split 39 500 33 QS605.down QS606.down) (by decide +kernel))⟩

private def X95 : PLift (boxOK 4 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 204 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 4 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 4 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def XB607 : PLift (baseB 4 2 1 = true) := ⟨by decide +kernel⟩
private def QS608 : PLift (qsR 4 2 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS609 : PLift (qsR 4 2 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS610 : PLift (qsR 4 2 1 2039 500 = true) := ⟨by decide +kernel⟩
private def QS611 : PLift (qsR 4 2 1 3039 500 = true) := ⟨by decide +kernel⟩
private def QS612 : PLift (qsR 4 2 1 4039 50 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 4 2 1 = true) := ⟨box_of XB607.down (qs_cut 2050 (qs_split 39 500 1550 QS608.down (qs_split 1039 500 1050 QS609.down (qs_split 2039 500 550 QS610.down (qs_split 3039 500 50 QS611.down QS612.down)))) (by decide +kernel))⟩

private def XB613 : PLift (baseB 4 2 2 = true) := ⟨by decide +kernel⟩
private def QS614 : PLift (qsR 4 2 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS615 : PLift (qsR 4 2 2 1039 319 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB613.down (qs_cut 819 (qs_split 39 500 319 QS614.down QS615.down) (by decide +kernel))⟩

private def X100 : PLift (boxOK 4 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 320 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 4 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 118 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 4 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 4 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB616 : PLift (baseB 4 3 1 = true) := ⟨by decide +kernel⟩
private def QS617 : PLift (qsR 4 3 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS618 : PLift (qsR 4 3 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS619 : PLift (qsR 4 3 1 2039 253 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB616.down (qs_cut 1253 (qs_split 39 500 753 QS617.down (qs_split 1039 500 253 QS618.down QS619.down)) (by decide +kernel))⟩

private def X105 : PLift (boxOK 4 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 496 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 4 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 189 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 4 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 4 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def XB620 : PLift (baseB 4 4 1 = true) := ⟨by decide +kernel⟩
private def QS621 : PLift (qsR 4 4 1 39 11 = true) := ⟨by decide +kernel⟩
private def QS622 : PLift (qsR 4 4 1 61 3 = true) := ⟨by decide +kernel⟩
private def QS623 : PLift (qsR 4 4 1 67 8 = true) := ⟨by decide +kernel⟩
private def QS624 : PLift (qsR 4 4 1 83 10 = true) := ⟨by decide +kernel⟩
private def QS625 : PLift (qsR 4 4 1 103 5 = true) := ⟨by decide +kernel⟩
private def QS626 : PLift (qsR 4 4 1 113 431 = true) := ⟨by decide +kernel⟩
private def QS627 : PLift (qsR 4 4 1 975 294 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 4 4 1 = true) := ⟨box_of XB620.down (qs_cut 762 (qs_split 39 11 751 QS621.down (qs_split 61 3 748 QS622.down (qs_split 67 8 740 QS623.down (qs_split 83 10 730 QS624.down (qs_split 103 5 725 QS625.down (qs_split 113 431 294 QS626.down QS627.down)))))) (by decide +kernel))⟩

private def X110 : PLift (boxOK 4 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 297 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 4 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 108 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 4 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 4 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 4 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 461 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 4 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 175 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 4 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 4 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB628 : PLift (baseB 4 6 1 = true) := ⟨by decide +kernel⟩
private def QS629 : PLift (qsR 4 6 1 39 34 = true) := ⟨by decide +kernel⟩
private def QS630 : PLift (qsR 4 6 1 107 241 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 4 6 1 = true) := ⟨box_of XB628.down (qs_cut 275 (qs_split 39 34 241 QS629.down QS630.down) (by decide +kernel))⟩

private def X119 : PLift (boxOK 4 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 99 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 4 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 4 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 161 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 4 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 4 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 4 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 91 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 4 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 4 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 4 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 4 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 4 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB631 : PLift (baseB 5 1 1 = true) := ⟨by decide +kernel⟩
private def QS632 : PLift (qsR 5 1 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS633 : PLift (qsR 5 1 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS634 : PLift (qsR 5 1 1 2039 500 = true) := ⟨by decide +kernel⟩
private def QS635 : PLift (qsR 5 1 1 3039 500 = true) := ⟨by decide +kernel⟩
private def QS636 : PLift (qsR 5 1 1 4039 232 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 5 1 1 = true) := ⟨box_of XB631.down (qs_cut 2232 (qs_split 39 500 1732 QS632.down (qs_split 1039 500 1232 QS633.down (qs_split 2039 500 732 QS634.down (qs_split 3039 500 232 QS635.down QS636.down)))) (by decide +kernel))⟩

private def XB637 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS638 : PLift (qsR 5 1 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS639 : PLift (qsR 5 1 2 1039 393 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB637.down (qs_cut 893 (qs_split 39 500 393 QS638.down QS639.down) (by decide +kernel))⟩

private def X132 : PLift (boxOK 5 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 350 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 5 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 130 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 5 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 5 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB640 : PLift (baseB 5 2 1 = true) := ⟨by decide +kernel⟩
private def QS641 : PLift (qsR 5 2 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS642 : PLift (qsR 5 2 1 1039 500 = true) := ⟨by decide +kernel⟩
private def QS643 : PLift (qsR 5 2 1 2039 364 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 5 2 1 = true) := ⟨box_of XB640.down (qs_cut 1364 (qs_split 39 500 864 QS641.down (qs_split 1039 500 364 QS642.down QS643.down)) (by decide +kernel))⟩

private def XB644 : PLift (baseB 5 2 2 = true) := ⟨by decide +kernel⟩
private def QS645 : PLift (qsR 5 2 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS646 : PLift (qsR 5 2 2 1039 41 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 5 2 2 = true) := ⟨box_of XB644.down (qs_cut 541 (qs_split 39 500 41 QS645.down QS646.down) (by decide +kernel))⟩

private def X138 : PLift (boxOK 5 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 207 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 5 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 5 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def XB647 : PLift (baseB 5 3 1 = true) := ⟨by decide +kernel⟩
private def QS648 : PLift (qsR 5 3 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS649 : PLift (qsR 5 3 1 1039 331 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 5 3 1 = true) := ⟨box_of XB647.down (qs_cut 831 (qs_split 39 500 331 QS648.down QS649.down) (by decide +kernel))⟩

private def X142 : PLift (boxOK 5 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 325 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 5 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 119 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 5 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 5 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB650 : PLift (baseB 5 4 1 = true) := ⟨by decide +kernel⟩
private def QS651 : PLift (qsR 5 4 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS652 : PLift (qsR 5 4 1 1039 3 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 5 4 1 = true) := ⟨box_of XB650.down (qs_cut 503 (qs_split 39 500 3 QS651.down QS652.down) (by decide +kernel))⟩

private def X147 : PLift (boxOK 5 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 192 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 5 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 5 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 5 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 301 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 5 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 110 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 5 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 5 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 5 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 177 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 5 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 5 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 5 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 5 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 5 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 5 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 5 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 5 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def XB653 : PLift (baseB 6 1 1 = true) := ⟨by decide +kernel⟩
private def QS654 : PLift (qsR 6 1 1 39 476 = true) := ⟨by decide +kernel⟩
private def QS655 : PLift (qsR 6 1 1 991 500 = true) := ⟨by decide +kernel⟩
private def QS656 : PLift (qsR 6 1 1 1991 500 = true) := ⟨by decide +kernel⟩
private def QS657 : PLift (qsR 6 1 1 2991 10 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 6 1 1 = true) := ⟨box_of XB653.down (qs_cut 1486 (qs_split 39 476 1010 QS654.down (qs_split 991 500 510 QS655.down (qs_split 1991 500 10 QS656.down QS657.down))) (by decide +kernel))⟩

private def XB658 : PLift (baseB 6 1 2 = true) := ⟨by decide +kernel⟩
private def QS659 : PLift (qsR 6 1 2 39 500 = true) := ⟨by decide +kernel⟩
private def QS660 : PLift (qsR 6 1 2 1039 90 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB658.down (qs_cut 590 (qs_split 39 500 90 QS659.down QS660.down) (by decide +kernel))⟩

private def X165 : PLift (boxOK 6 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 227 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 6 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 6 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def XB661 : PLift (baseB 6 2 1 = true) := ⟨by decide +kernel⟩
private def QS662 : PLift (qsR 6 2 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS663 : PLift (qsR 6 2 1 1039 406 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB661.down (qs_cut 906 (qs_split 39 500 406 QS662.down QS663.down) (by decide +kernel))⟩

private def X169 : PLift (boxOK 6 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 355 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 6 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 132 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 6 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 6 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB664 : PLift (baseB 6 3 1 = true) := ⟨by decide +kernel⟩
private def QS665 : PLift (qsR 6 3 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS666 : PLift (qsR 6 3 1 1039 49 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 6 3 1 = true) := ⟨box_of XB664.down (qs_cut 549 (qs_split 39 500 49 QS665.down QS666.down) (by decide +kernel))⟩

private def X174 : PLift (boxOK 6 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 210 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 6 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 6 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def XB667 : PLift (baseB 6 4 1 = true) := ⟨by decide +kernel⟩
private def QS668 : PLift (qsR 6 4 1 39 25 = true) := ⟨by decide +kernel⟩
private def QS669 : PLift (qsR 6 4 1 89 295 = true) := ⟨by decide +kernel⟩
private def QS670 : PLift (qsR 6 4 1 679 10 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 6 4 1 = true) := ⟨box_of XB667.down (qs_cut 330 (qs_split 39 25 305 QS668.down (qs_split 89 295 10 QS669.down QS670.down)) (by decide +kernel))⟩

private def X178 : PLift (boxOK 6 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 121 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 6 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 6 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 6 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 195 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 6 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 6 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 6 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 112 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 6 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 6 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 6 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 6 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 6 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 6 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB671 : PLift (baseB 7 1 1 = true) := ⟨by decide +kernel⟩
private def QS672 : PLift (qsR 7 1 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS673 : PLift (qsR 7 1 1 1039 487 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 7 1 1 = true) := ⟨box_of XB671.down (qs_cut 987 (qs_split 39 500 487 QS672.down QS673.down) (by decide +kernel))⟩

private def X192 : PLift (boxOK 7 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 388 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 7 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 145 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 7 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 7 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB674 : PLift (baseB 7 2 1 = true) := ⟨by decide +kernel⟩
private def QS675 : PLift (qsR 7 2 1 39 500 = true) := ⟨by decide +kernel⟩
private def QS676 : PLift (qsR 7 2 1 1039 99 = true) := ⟨by decide +kernel⟩
private def X196 : PLift (boxOK 7 2 1 = true) := ⟨box_of XB674.down (qs_cut 599 (qs_split 39 500 99 QS675.down QS676.down) (by decide +kernel))⟩

private def X197 : PLift (boxOK 7 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 231 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 7 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 7 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 7 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 360 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 7 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 134 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 7 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 7 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 7 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 214 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 7 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 7 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 7 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 123 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 7 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 7 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 7 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 7 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 7 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 7 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 7 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def XB677 : PLift (baseB 8 1 1 = true) := ⟨by decide +kernel⟩
private def QS678 : PLift (qsR 8 1 1 39 495 = true) := ⟨by decide +kernel⟩
private def QS679 : PLift (qsR 8 1 1 1029 158 = true) := ⟨by decide +kernel⟩
private def X215 : PLift (boxOK 8 1 1 = true) := ⟨box_of XB677.down (qs_cut 653 (qs_split 39 495 158 QS678.down QS679.down) (by decide +kernel))⟩

private def X216 : PLift (boxOK 8 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 253 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 8 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 8 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 8 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 394 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 8 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 147 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 8 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 8 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 8 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 234 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 8 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 8 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 8 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 136 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 8 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 8 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 8 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 8 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 8 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 8 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 8 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 8 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 9 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 430 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 9 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 162 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 9 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 9 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 9 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 256 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 9 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 9 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 9 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 150 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 9 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 9 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 9 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 84 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 9 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 9 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 9 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 9 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 9 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 10 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 281 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 10 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 102 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 10 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 10 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 165 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 10 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 10 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 10 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 93 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 10 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 10 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 10 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 10 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 10 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 11 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 181 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 11 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 11 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 11 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 103 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 11 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 11 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 11 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 11 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 11 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 12 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 114 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 12 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 12 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 12 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 12 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 12 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 12 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 13 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 13 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 13 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 13 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 13 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 14 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 14 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 14 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 14 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 15 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 15 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 16 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 3094065 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 5, 5], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1], [2, 7, 2], [2, 7, 3], [2, 7, 4], [2, 8, 1], [2, 8, 2], [2, 8, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[2, 9, 1], [2, 9, 2], [2, 9, 3], [2, 10, 1], [2, 10, 2], [2, 11, 1], [2, 11, 2], [2, 12, 1], [2, 13, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 13).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 3094065 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 13 := by
    by_contra hc
    have k1 : PF 2 14 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 14 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 1 8 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 8 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL0 ++ (liveL1) := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [2, b2, b3] h
  exact LC1 [2, b2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 6, 4], [3, 7, 1], [3, 7, 2], [3, 7, 3], [3, 8, 1], [3, 8, 2], [3, 8, 3], [3, 9, 1], [3, 9, 2], [3, 10, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[3, 10, 2], [3, 11, 1], [3, 12, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, fun _ h => nomatch h⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 12).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 3094065 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 12 := by
    by_contra hc
    have k1 : PF 3 13 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 13 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL2 ++ (liveL3) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [3, b2, b3] h
  exact LC3 [3, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 6, 1], [4, 6, 2], [4, 6, 3], [4, 7, 1], [4, 7, 2], [4, 7, 3], [4, 8, 1], [4, 8, 2], [4, 9, 1], [4, 9, 2], [4, 10, 1], [4, 11, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 11).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 3094065 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 11 := by
    by_contra hc
    have k1 : PF 4 12 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 12 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 7 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 7 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL4 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [4, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 5, 4], [5, 6, 1], [5, 6, 2], [5, 6, 3], [5, 7, 1], [5, 7, 2], [5, 8, 1], [5, 8, 2], [5, 9, 1], [5, 10, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 3094065 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 5 11 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 11 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL5 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [5, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 4, 4], [6, 5, 1], [6, 5, 2], [6, 5, 3], [6, 6, 1], [6, 6, 2], [6, 6, 3], [6, 7, 1], [6, 7, 2], [6, 8, 1], [6, 9, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 3094065 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 6 10 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 10 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL6 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [6, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 3, 4], [7, 4, 1], [7, 4, 2], [7, 4, 3], [7, 5, 1], [7, 5, 2], [7, 5, 3], [7, 6, 1], [7, 6, 2], [7, 7, 1], [7, 7, 2], [7, 8, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 3094065 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 7 9 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 9 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 6 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL7 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [7, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 2, 4], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 4, 1], [8, 4, 2], [8, 4, 3], [8, 5, 1], [8, 5, 2], [8, 6, 1], [8, 6, 2], [8, 7, 1], [8, 8, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 3094065 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 8 9 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 9 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL8 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [8, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 3, 1], [9, 3, 2], [9, 3, 3], [9, 4, 1], [9, 4, 2], [9, 5, 1], [9, 5, 2], [9, 6, 1], [9, 7, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 3094065 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 9 8 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 8 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 5 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 5 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL9 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [9, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 2, 1], [10, 2, 2], [10, 2, 3], [10, 3, 1], [10, 3, 2], [10, 4, 1], [10, 4, 2], [10, 5, 1], [10, 6, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 3094065 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 10 7 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 7 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL10 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [10, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 1, 3], [11, 2, 1], [11, 2, 2], [11, 3, 1], [11, 3, 2], [11, 4, 1], [11, 5, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 3094065 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 6 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 6 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 4 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 4 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL11 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [11, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 1, 3], [12, 2, 1], [12, 2, 2], [12, 3, 1], [12, 4, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 3094065 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 4 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 4 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [12, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [12, b2, b3] ∈ liveL12 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [12, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[13, 1, 1], [13, 1, 2], [13, 2, 1], [13, 2, 2], [13, 3, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [13, b2, b3]))

private def cover13 : PLift ((allB13).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 3094065 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 4 1 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 4 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 3 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 3 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL13 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [13, b2, b3] hlv

private def liveL14 : List (List ℕ) :=
  [[14, 1, 1], [14, 1, 2], [14, 2, 1], [14, 3, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [14, b2, b3]))

private def cover14 : PLift ((allB14).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv14 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b2 b3 < 2 * PF 14 b2 b3) (hs : PF 14 b2 b3 * 3094065 < 10 ^ 21) : boxOK 14 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 4 1 ≤ PF 14 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 4 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 3 ≤ PF 14 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 3 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [14, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [14, b2, b3] ∈ liveL14 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [14, b2, b3] hlv

private def liveL15 : List (List ℕ) :=
  [[15, 1, 1], [15, 2, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, fun _ h => nomatch h⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [15, b2, b3]))

private def cover15 : PLift ((allB15).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv15 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b2 b3 < 2 * PF 15 b2 b3) (hs : PF 15 b2 b3 * 3094065 < 10 ^ 21) : boxOK 15 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 3 1 ≤ PF 15 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 3 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 1 2 ≤ PF 15 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 2 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [15, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [15, b2, b3] ∈ liveL15 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [15, b2, b3] hlv

private def liveL16 : List (List ℕ) :=
  [[16, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X290.down, fun _ h => nomatch h⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [16, b2, b3]))

private def cover16 : PLift ((allB16).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv16 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 16 b2 b3 < 2 * PF 16 b2 b3) (hs : PF 16 b2 b3 * 3094065 < 10 ^ 21) : boxOK 16 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 2 1 ≤ PF 16 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 2 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 2 ≤ PF 16 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 2 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  have hm : [16, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [16, b2, b3] ∈ liveL16 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [16, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 3094065 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 16 := by
    by_contra hc
    have k1 : PF 17 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 * 3094065 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 3094065 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2 b3) (2 * PF b1 b2 b3) with hna | hab
  · interval_cases b1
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
    · exact boxv14 hb2 hb3 hna hs
    · exact boxv15 hb2 hb3 hna hs
    · exact boxv16 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 39 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 19425 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 15059 := by
    by_contra hc
    have k1 : 15060 * RQ 15060 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 19425 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 19425 * (q * RQ q) = 19425 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 19425 * (15060 * RQ 15060) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 19425 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 39 ^ 8 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 19425 * 39 ^ 8 * RQ 39 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 19425 * 39 ^ 8 * RQ 39 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 39 7511 2 := List.mem_range'.mpr ⟨(q - 39) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 2 ∨ (3 * q + 38 ≤ PF b1 b2 b3 ∧ (
    (6 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 3094065 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (5, b1), (7, b2), (37, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 39 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 41 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 43 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 45 ≤ q4 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 3094065 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 3094065 = PF b1 b2 b3 * (39 * 41 * 43 * 45) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 39 ≤ q1 ^ f1 by omega)) (show 41 ≤ q2 ^ f2 by omega)) (show 43 ≤ q3 ^ f3 by omega)) (show 45 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ 4 = PF b1 b2 b3 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ 3 = PF b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 19425 * 39 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 39 ≤ q1 ^ f1 by omega)
  have M2 : 19425 * 39 * 41 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 41 ≤ q2 ^ f2 by omega)
  have M3 : 19425 * 39 * 41 * 43 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 43 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 2 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 109697) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 5674078) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 109697) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 5674078) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A13

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, prem4⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A13.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S210A13.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hcv
    rcases hcv with hx0 | hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩
    · subst hx0
      exact prem0 [(3, 1), (5, b1), (7, b2), (37, b3), (41, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem1 [(3, 1), (5, b1), (7, b2), (37, b3), (43, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem2 [(3, 1), (5, b1), (7, b2), (37, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · exact prem3 [(3, 1), (5, b1), (7, b2), (37, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · exact prem4 [(3, 1), (5, b1), (7, b2), (37, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S210A13.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A13.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A13.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A13.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
