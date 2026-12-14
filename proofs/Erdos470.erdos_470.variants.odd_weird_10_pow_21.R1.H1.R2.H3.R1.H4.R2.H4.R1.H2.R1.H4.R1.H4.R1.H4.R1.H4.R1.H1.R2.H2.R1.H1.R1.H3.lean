import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R2.H2.R1.H1.R1.H3 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 6 more primes, the first at least 33. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 15, 18 come from divisors of 1791153) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). Each case also checks every later growth step against its own prefix: either the prefix is large enough, or the primes after that step cannot make n abundant, or the prefix with its first prime is already non-deficient (s239).  -/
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

private def holes : List ℕ := [2, 5, 6, 15, 18]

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
  | 13 => [13]
  | 14 => [1, 13]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 15 => 1
  | 18 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 1791153 % x = 0 ∧ x < 1791153 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 1791153 ∣ B) (hB : 1791153 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 1791153 ≤ A) (hP0 : 1791153 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 1791153 ≤ A) (hP0 : 1791153 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1846/1000 -/

private lemma grow' {A q : ℕ} (hA : 1791153 ≤ A) (hP0 : 1791153 ∣ A) (hP : PP A)
    (hr : 1846 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1846 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1846 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 33 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 1791153 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1846 * A) = 1846 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1846 * (A * q ^ e) = (1846 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 1791153 ≤ A) (hP0 : 1791153 ∣ A) (hP : PP A)
    (hr : 1846 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q) (hs : 4 * q + 44 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1846 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 44 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 44 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma size_ok2 {A q k M : ℕ} (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hbig : 10 ^ 21 ≤ M * ((M - 44) / 4 + 1) ^ k) : 4 * q + 44 ≤ A := by
  by_contra hc'
  rcases Nat.lt_or_ge q 1 with h0 | h0
  · rw [show (M - 44) / 4 = 0 by omega, zero_add, one_pow, mul_one] at hbig
    omega
  have hq : (M - 44) / 4 + 1 ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 1791153 ≤ A) (hP0 : 1791153 ∣ A) (hP : PP A)
    (hr0 : 1846 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 43 ≤ r) (he : 0 < e)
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
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 1791153 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 1791153 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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

private def dsLo (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => decide (d < 32))

private def dsHi (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => !decide (d < 32))

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  (dsP P fs).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    (containedB [(19, (dsLo P fs).sum - 19)] (subsetSumIvs (dsLo P fs)) &&
      gapRun ((dsLo P fs).sum - 19) (S - P - 19) (dsHi P fs).reverse)) &&
  decide (1846 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1846 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
      PP A ∧ 1846 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 1791153 ≤ A → 1791153 ∣ A → 43 ≤ lo + 2 * k →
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 1791153 ≤ A) (hP0 : 1791153 ∣ A) (hP : PP A)
    (hr0 : 1846 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 1791153 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 1791153 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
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

private lemma ab_stage {k A1 Ai N M q a b : ℕ} (hM : M ≤ Ai) (hcon : ¬ 4 * q + 44 ≤ Ai)
    (hm : 44 + 4 ≤ M) (ht : ∀ lo, lo ≤ q → tailA k lo Ai N) (hAi : 0 < Ai) (hA1 : 0 < A1) (hb : 0 < b)
    (hmid : (∑ d ∈ Ai.divisors, d) * (A1 * b) ≤ (∑ d ∈ A1.divisors, d) * (Ai * a))
    (hc : (∑ d ∈ A1.divisors, d) * a * tN ((M - 44) / 4 + 1) k ≤ 2 * A1 * b * tD ((M - 44) / 4 + 1) k)
    (hab : N.Abundant) : False := by
  have hQ : (M - 44) / 4 + 1 ≤ q := by omega
  have h2 : 2 ≤ (M - 44) / 4 + 1 := by omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2N : 2 * N < ∑ x ∈ N.divisors, x := by omega
  have hr := tail_sigA k _ Ai N (ht _ hQ) hAi _ h2 le_rfl
  have hD := tD_pos k _ h2
  have hp : 0 < Ai * tD ((M - 44) / 4 + 1) k * A1 * b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hAi hD) hA1) hb
  have key : 2 * N * (Ai * tD ((M - 44) / 4 + 1) k * A1 * b) < 2 * N * (Ai * tD ((M - 44) / 4 + 1) k * A1 * b) :=
    calc 2 * N * (Ai * tD ((M - 44) / 4 + 1) k * A1 * b)
        < (∑ x ∈ N.divisors, x) * (Ai * tD ((M - 44) / 4 + 1) k * A1 * b) := Nat.mul_lt_mul_of_pos_right h2N hp
      _ = (∑ x ∈ N.divisors, x) * (Ai * tD ((M - 44) / 4 + 1) k) * (A1 * b) := by ring
      _ ≤ (∑ d ∈ Ai.divisors, d) * (N * tN ((M - 44) / 4 + 1) k) * (A1 * b) := Nat.mul_le_mul_right _ hr
      _ = (∑ d ∈ Ai.divisors, d) * (A1 * b) * (N * tN ((M - 44) / 4 + 1) k) := by ring
      _ ≤ (∑ d ∈ A1.divisors, d) * (Ai * a) * (N * tN ((M - 44) / 4 + 1) k) := Nat.mul_le_mul_right _ hmid
      _ = (∑ d ∈ A1.divisors, d) * a * tN ((M - 44) / 4 + 1) k * (Ai * N) := by ring
      _ ≤ 2 * A1 * b * tD ((M - 44) / 4 + 1) k * (Ai * N) := Nat.mul_le_mul_right _ hc
      _ = 2 * N * (Ai * tD ((M - 44) / 4 + 1) k * A1 * b) := by ring
  exact lt_irrefl _ key

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 1791153 ≤ A → 1791153 ∣ A → 33 ≤ lo → 43 ≤ lo + 2 * k →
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
    have hAq : 1791153 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^9 * 7^e * 13^e times 6 further primes, the first at least 33. -/

private def PF (b1 b2 : ℕ) : ℕ := 3 ^ 9 * 7 ^ b1 * 13 ^ b2

private def SF (b1 b2 : ℕ) : ℕ := sigmaPE 3 9 * sigmaPE 7 b1 * sigmaPE 13 b2

private lemma sigPF (b1 b2 : ℕ) : ∑ d ∈ (PF b1 b2).divisors, d = SF b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 9 * 7 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 9) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 q : ℕ} (hq : q.Prime) (h : 13 < q) : ¬ q ∣ PF b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 1791153 ≤ PF b1 b2 := by
  unfold PF
  calc (1791153 : ℕ) = 3 ^ 9 * 7 ^ 1 * 13 ^ 1 := by norm_num
    _ ≤ 3 ^ 9 * 7 ^ b1 * 13 ^ b2 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 1791153 ∣ PF b1 b2 := by
  unfold PF
  rw [show (1791153 : ℕ) = 3 ^ 9 * 7 ^ 1 * 13 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 13 hb2))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _q : ℕ) : Bool :=
  false

private def stg (A S q : ℕ) : Bool :=
  (decide (10 ^ 21 ≤ A * ((A - 44) / 4 + 1) ^ 5) || (decide (44 + 4 ≤ A) && decide (S * 1 * tN ((A - 44) / 4 + 1) 4 ≤ 2 * A * 1 * tD ((A - 44) / 4 + 1) 4))) &&
  ((decide (10 ^ 21 ≤ A * (q + 2) * ((A * (q + 2) - 44) / 4 + 1) ^ 4) || (decide (44 + 4 ≤ A * (q + 2)) && decide (S * tN (q + 2) 0 * tN ((A * (q + 2) - 44) / 4 + 1) 3 ≤ 2 * A * tD (q + 2) 0 * tD ((A * (q + 2) - 44) / 4 + 1) 3))) &&
  ((decide (10 ^ 21 ≤ A * (q + 2) * (q + 4) * ((A * (q + 2) * (q + 4) - 44) / 4 + 1) ^ 3) || (decide (44 + 4 ≤ A * (q + 2) * (q + 4)) && decide (S * tN (q + 2) 1 * tN ((A * (q + 2) * (q + 4) - 44) / 4 + 1) 2 ≤ 2 * A * tD (q + 2) 1 * tD ((A * (q + 2) * (q + 4) - 44) / 4 + 1) 2))) &&
  ((decide (10 ^ 21 ≤ A * (q + 2) * (q + 4) * (q + 6) * ((A * (q + 2) * (q + 4) * (q + 6) - 44) / 4 + 1) ^ 2) || (decide (44 + 4 ≤ A * (q + 2) * (q + 4) * (q + 6)) && decide (S * tN (q + 2) 2 * tN ((A * (q + 2) * (q + 4) * (q + 6) - 44) / 4 + 1) 1 ≤ 2 * A * tD (q + 2) 2 * tD ((A * (q + 2) * (q + 4) * (q + 6) - 44) / 4 + 1) 1))))))

private lemma stg_dec {A S q : ℕ} (h : stg A S q = true) :
    (10 ^ 21 ≤ A * ((A - 44) / 4 + 1) ^ 5 ∨ (44 + 4 ≤ A ∧ S * 1 * tN ((A - 44) / 4 + 1) 4 ≤ 2 * A * 1 * tD ((A - 44) / 4 + 1) 4)) ∧ (10 ^ 21 ≤ A * (q + 2) * ((A * (q + 2) - 44) / 4 + 1) ^ 4 ∨ (44 + 4 ≤ A * (q + 2) ∧ S * tN (q + 2) 0 * tN ((A * (q + 2) - 44) / 4 + 1) 3 ≤ 2 * A * tD (q + 2) 0 * tD ((A * (q + 2) - 44) / 4 + 1) 3)) ∧ (10 ^ 21 ≤ A * (q + 2) * (q + 4) * ((A * (q + 2) * (q + 4) - 44) / 4 + 1) ^ 3 ∨ (44 + 4 ≤ A * (q + 2) * (q + 4) ∧ S * tN (q + 2) 1 * tN ((A * (q + 2) * (q + 4) - 44) / 4 + 1) 2 ≤ 2 * A * tD (q + 2) 1 * tD ((A * (q + 2) * (q + 4) - 44) / 4 + 1) 2)) ∧ (10 ^ 21 ≤ A * (q + 2) * (q + 4) * (q + 6) * ((A * (q + 2) * (q + 4) * (q + 6) - 44) / 4 + 1) ^ 2 ∨ (44 + 4 ≤ A * (q + 2) * (q + 4) * (q + 6) ∧ S * tN (q + 2) 2 * tN ((A * (q + 2) * (q + 4) * (q + 6) - 44) / 4 + 1) 1 ≤ 2 * A * tD (q + 2) 2 * tD ((A * (q + 2) * (q + 4) * (q + 6) - 44) / 4 + 1) 1)) := by
  unfold stg at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h

private def caseOK (b1 b2 q e : ℕ) : Bool :=
  !decide (PF b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 q ||
  decide (SF b1 b2 * sigmaPE q e * tN (q + 2) 4 ≤ 2 * (PF b1 b2 * q ^ e) * tD (q + 2) 4) ||
  decide (2 * (PF b1 b2 * q ^ e) ≤ SF b1 b2 * sigmaPE q e) ||
  (decide (4 * q + 44 ≤ PF b1 b2) && (stg (PF b1 b2 * q ^ e) (SF b1 b2 * sigmaPE q e) q && (
  (decide (14 ≤ Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e)))) ||
  gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e))))

private def qsR (b1 b2 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 4).all (fun e => caseOK b1 b2 q e))

private def qsOK (b1 b2 : ℕ) : Bool := qsR b1 b2 33 125

private def boxOK (b1 b2 : ℕ) : Bool :=
  !decide (PF b1 b2 * 2938330395 < 10 ^ 21) || decide (2 * PF b1 b2 ≤ SF b1 b2) ||
    (baseOK (PF b1 b2) (SF b1 b2) [(3, 9), (7, b1), (13, b2)] && qsOK b1 b2)

private lemma qs_cut {b1 b2 : ℕ} (c : ℕ) (h1 : qsR b1 b2 33 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 * (33 + 2 * c) * RQ (33 + 2 * c)) : qsOK b1 b2 = true := by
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
    have k1 : PF b1 b2 * (33 + 2 * c) * RQ (33 + 2 * c) ≤ PF b1 b2 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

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

private lemma qs_cutA {b1 b2 : ℕ} (c : ℕ) (h1 : qsR b1 b2 33 c = true)
    (hcut : SF b1 b2 * tN (33 + 2 * c) 5 ≤ 2 * PF b1 b2 * tD (33 + 2 * c) 5) : qsOK b1 b2 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 33 + 2 * c ≤ 33 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e _ => ?_))
    have hm := tNtD_mono 5 _ _ hqq (by omega)
    have hD := tD_pos 5 (33 + 2 * c) (by omega)
    have k1 : SF b1 b2 * tN (33 + 2 * i) 5 ≤ 2 * PF b1 b2 * tD (33 + 2 * i) 5 := by
      have k2 := Nat.mul_le_mul_right (tD (33 + 2 * i) 5) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b1 b2 * tN (33 + 2 * i) 5 * tD (33 + 2 * c) 5
          = SF b1 b2 * (tN (33 + 2 * i) 5 * tD (33 + 2 * c) 5) := by ring
        _ ≤ SF b1 b2 * (tN (33 + 2 * c) 5 * tD (33 + 2 * i) 5) := Nat.mul_le_mul_left _ hm
        _ = SF b1 b2 * tN (33 + 2 * c) 5 * tD (33 + 2 * i) 5 := by ring
        _ ≤ 2 * PF b1 b2 * tD (33 + 2 * c) 5 * tD (33 + 2 * i) 5 := k2
        _ = 2 * PF b1 b2 * tD (33 + 2 * i) 5 * tD (33 + 2 * c) 5 := by ring
    have k3 := abq (P := PF b1 b2) (S := SF b1 b2) (k := 4) (e := e) (show 2 ≤ 33 + 2 * i by omega) k1
    unfold caseOK
    simp only [decide_eq_true k3, Bool.or_true, Bool.true_or]

private def baseB (b1 b2 : ℕ) : Bool := baseOK (PF b1 b2) (SF b1 b2) [(3, 9), (7, b1), (13, b2)]

private lemma box_of {b1 b2 : ℕ} (hb : baseB b1 b2 = true) (hq : qsOK b1 b2 = true) : boxOK b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 lo a = true) (h2 : qsR b1 b2 (lo + 2 * a) c = true) : qsR b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 q e : ℕ} (hk : 4 * q + 44 ≤ PF b1 b2) (hg : stg (PF b1 b2 * q ^ e) (SF b1 b2 * sigmaPE q e) q = true) (h : gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e) = true) : caseOK b1 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, hg, Bool.or_true, Bool.and_true]

private def X0 : PLift (boxOK 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def XB1 : PLift (baseB 1 2 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 1 2 33 2 = true) := ⟨by decide +kernel⟩
private def H3 : PLift ((gtest 68984125056 35323328313 || gBB 3 43 28309903051 68984125056 35323328313) = true) := ⟨by decide +kernel⟩
private def T4 : PLift (qloop (gBB 2) 3 99940 163 690485440 2829991606464 1448256460833 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 2) 3 690485440 2829991606464 1448256460833 27 109 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 2) 3 690485440 2829991606464 1448256460833 15 79 = true) := ⟨by decide +kernel⟩
private def S7 : PLift (segQ (gBB 2) 3 690485440 2829991606464 1448256460833 18 43 = true) := ⟨by decide +kernel⟩
private lemma O8 : gBB 3 43 690485440 2829991606464 1448256460833 = true :=
  gBB_succ (k := 2) (qsg 18 99982 43 S7.down (qsg 15 99967 79 S6.down (qsg 27 99940 109 S5.down T4.down)))

private def H9 : PLift ((gtest 116031298344192 59378514894153 || gBB 3 43 16841108 116031298344192 59378514894153) = true) := ⟨by decide +kernel⟩
private def E10 : PLift (eloop (gBB 3) 4 41 1160706025114 1642479168 861544593 97 2825761 2896405 = true) := ⟨by decide +kernel⟩
private def T11 : PLift (qloop (gBB 1) 2 99637 775 574322624 3468916002816 1741181622453 = true) := ⟨by decide +kernel⟩
private def S12 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 84 607 = true) := ⟨by decide +kernel⟩
private def S13 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 54 499 = true) := ⟨by decide +kernel⟩
private def S14 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 21 457 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 24 409 = true) := ⟨by decide +kernel⟩
private def S16 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 15 379 = true) := ⟨by decide +kernel⟩
private def S17 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 6 367 = true) := ⟨by decide +kernel⟩
private def S18 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 27 313 = true) := ⟨by decide +kernel⟩
private def S19 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 18 277 = true) := ⟨by decide +kernel⟩
private def S20 : PLift (segQ (gBB 1) 2 574322624 3468916002816 1741181622453 114 49 = true) := ⟨by decide +kernel⟩
private lemma O21 : gBB 2 49 574322624 3468916002816 1741181622453 = true :=
  gBB_succ (k := 1) (qsg 114 99886 49 S20.down (qsg 18 99868 277 S19.down (qsg 27 99841 313 S18.down (qsg 6 99835 367 S17.down (qsg 15 99820 379 S16.down (qsg 24 99796 409 S15.down (qsg 21 99775 457 S14.down (qsg 54 99721 499 S13.down (qsg 84 99637 607 S12.down T11.down)))))))))

private def H22 : PLift ((gtest 163111321215744 81835536255291 || gBB 2 49 12219630 163111321215744 81835536255291) = true) := ⟨by decide +kernel⟩
private def H23 : PLift ((gtest 7666304366223360 3846270203998677 || gBB 2 49 259992 7666304366223360 3846270203998677) = true) := ⟨by decide +kernel⟩
private def E24 : PLift (eloop (gBB 2) 3 47 26993163374 72269083392 37046417499 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T25 : PLift (qloop (gBB 1) 2 99846 369 457511243 4336145003520 2185738632441 = true) := ⟨by decide +kernel⟩
private def S26 : PLift (segQ (gBB 1) 2 457511243 4336145003520 2185738632441 70 229 = true) := ⟨by decide +kernel⟩
private def S27 : PLift (segQ (gBB 1) 2 457511243 4336145003520 2185738632441 33 163 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segQ (gBB 1) 2 457511243 4336145003520 2185738632441 6 151 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segQ (gBB 1) 2 457511243 4336145003520 2185738632441 45 61 = true) := ⟨by decide +kernel⟩
private lemma O30 : gBB 2 61 457511243 4336145003520 2185738632441 = true :=
  gBB_succ (k := 1) (qsg 45 99955 61 S29.down (qsg 6 99949 151 S28.down (qsg 33 99916 163 S27.down (qsg 70 99846 229 S26.down T25.down))))

private def H31 : PLift ((gtest 255904824291072 128958579314019 || gBB 2 61 7754427 255904824291072 128958579314019) = true) := ⟨by decide +kernel⟩
private def E32 : PLift (eloop (gBB 2) 3 59 26993163374 72269083392 37046417499 98 205379 208920 = true) := ⟨by decide +kernel⟩
private def T33 : PLift (qloop (gBB 1) 2 99886 297 402883035 4914297670656 2482109972433 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 1) 2 402883035 4914297670656 2482109972433 28 241 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 1) 2 402883035 4914297670656 2482109972433 42 157 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 1) 2 402883035 4914297670656 2482109972433 13 131 = true) := ⟨by decide +kernel⟩
private def S37 : PLift (segQ (gBB 1) 2 402883035 4914297670656 2482109972433 9 113 = true) := ⟨by decide +kernel⟩
private def S38 : PLift (segQ (gBB 1) 2 402883035 4914297670656 2482109972433 2 109 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segQ (gBB 1) 2 402883035 4914297670656 2482109972433 20 69 = true) := ⟨by decide +kernel⟩
private lemma O40 : gBB 2 69 402883035 4914297670656 2482109972433 = true :=
  gBB_succ (k := 1) (qsg 20 99980 69 S39.down (qsg 2 99978 109 S38.down (qsg 9 99969 113 S37.down (qsg 13 99956 131 S36.down (qsg 42 99914 157 S35.down (qsg 28 99886 241 S34.down T33.down))))))

private def H41 : PLift ((gtest 329330213017344 166301368153011 || gBB 2 69 6013179 329330213017344 166301368153011) = true) := ⟨by decide +kernel⟩
private def E42 : PLift (eloop (gBB 2) 3 67 26993163374 72269083392 37046417499 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T43 : PLift (qloop (gBB 1) 2 99919 243 341685612 5781526671360 2926666982421 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 1) 2 341685612 5781526671360 2926666982421 58 127 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 1) 2 341685612 5781526671360 2926666982421 23 81 = true) := ⟨by decide +kernel⟩
private lemma O46 : gBB 2 81 341685612 5781526671360 2926666982421 = true :=
  gBB_succ (k := 1) (qsg 23 99977 81 S45.down (qsg 58 99919 127 S44.down T43.down))

private def H47 : PLift ((gtest 456812876120832 231206691611259 || gBB 2 81 4325134 456812876120832 231206691611259) = true) := ⟨by decide +kernel⟩
private def E48 : PLift (eloop (gBB 2) 3 79 26993163374 72269083392 37046417499 98 493039 499360 = true) := ⟨by decide +kernel⟩
private def T49 : PLift (qloop (gBB 2) 3 99943 159 26993163374 72269083392 37046417499 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 2) 3 26993163374 72269083392 37046417499 25 109 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 2) 3 26993163374 72269083392 37046417499 14 81 = true) := ⟨by decide +kernel⟩
private def S52 : PLift (segQ (gBB 2) 3 26993163374 72269083392 37046417499 5 69 = true) := ⟨by decide +kernel⟩
private def S53 : PLift (segQ (gBB 2) 3 26993163374 72269083392 37046417499 3 61 = true) := ⟨by decide +kernel⟩
private def S54 : PLift (segQ (gBB 2) 3 26993163374 72269083392 37046417499 5 49 = true) := ⟨by decide +kernel⟩
private def S55 : PLift (segQ (gBB 2) 3 26993163374 72269083392 37046417499 1 45 = true) := ⟨by decide +kernel⟩
private lemma O56 : gBB 3 45 26993163374 72269083392 37046417499 = true :=
  gBB_succ (k := 2) (qsg 1 99999 45 S55.down (qsg 1 99998 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 3468916002816 1741181622453) O21) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 98) (pw := 2209) (s := 2257) H22.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 97) (pw := 103823) (s := 106080) H23.down E24.down)))) (qsg 5 99993 49 S54.down (qsg 1 99992 59 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (q := 59) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 4336145003520 2185738632441) O30) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 98) (pw := 3481) (s := 3541) H31.down E32.down))) (qsg 3 99989 61 S53.down (qsg 1 99988 67 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (q := 67) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 4914297670656 2482109972433) O40) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 98) (pw := 4489) (s := 4557) H41.down E42.down))) (qsg 5 99983 69 S52.down (qsg 1 99982 79 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (q := 79) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 5781526671360 2926666982421) O46) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 26993163374) (num := 72269083392) (den := 37046417499) (n := 98) (pw := 6241) (s := 6321) H47.down E48.down))) (qsg 14 99968 81 S51.down (qsg 25 99943 109 S50.down T49.down))))))))))

private def H57 : PLift ((gtest 3109213065024 1592995952457 || gBB 3 45 627747985 3109213065024 1592995952457) = true) := ⟨by decide +kernel⟩
private def H58 : PLift ((gtest 133697804275200 68498825955651 || gBB 3 45 14598790 133697804275200 68498825955651) = true) := ⟨by decide +kernel⟩
private def E59 : PLift (eloop (gBB 3) 4 43 1160706025114 1642479168 861544593 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T60 : PLift (qloop (gBB 2) 3 99951 147 24695872874 78839000064 40492595871 = true) := ⟨by decide +kernel⟩
private def S61 : PLift (segQ (gBB 2) 3 24695872874 78839000064 40492595871 19 109 = true) := ⟨by decide +kernel⟩
private def S62 : PLift (segQ (gBB 2) 3 24695872874 78839000064 40492595871 19 71 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segQ (gBB 2) 3 24695872874 78839000064 40492595871 2 67 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 2) 3 24695872874 78839000064 40492595871 9 49 = true) := ⟨by decide +kernel⟩
private lemma O65 : gBB 3 49 24695872874 78839000064 40492595871 = true :=
  gBB_succ (k := 2) (qsg 9 99991 49 S64.down (qsg 2 99989 67 S63.down (qsg 19 99970 71 S62.down (qsg 19 99951 109 S61.down T60.down))))

private def H66 : PLift ((gtest 3707075482176 1903152005937 || gBB 3 49 525444103 3707075482176 1903152005937) = true) := ⟨by decide +kernel⟩
private def H67 : PLift ((gtest 174234190141440 89448144279039 || gBB 3 49 11179661 174234190141440 89448144279039) = true) := ⟨by decide +kernel⟩
private def E68 : PLift (eloop (gBB 3) 4 47 1160706025114 1642479168 861544593 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T69 : PLift (qloop (gBB 2) 3 99967 127 19672983476 98548750080 50831130987 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 2) 3 19672983476 98548750080 50831130987 24 79 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 2) 3 19672983476 98548750080 50831130987 9 61 = true) := ⟨by decide +kernel⟩
private lemma O72 : gBB 3 61 19672983476 98548750080 50831130987 = true :=
  gBB_succ (k := 2) (qsg 9 99991 61 S71.down (qsg 24 99967 79 S70.down T69.down))

private def H73 : PLift ((gtest 5816018733888 2999036728233 || gBB 3 61 333440397 5816018733888 2999036728233) = true) := ⟨by decide +kernel⟩
private def E74 : PLift (eloop (gBB 3) 4 59 1160706025114 1642479168 861544593 98 205379 208920 = true) := ⟨by decide +kernel⟩
private def T75 : PLift (qloop (gBB 3) 4 99969 101 1160706025114 1642479168 861544593 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 3) 4 1160706025114 1642479168 861544593 15 71 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 3) 4 1160706025114 1642479168 861544593 5 61 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 3) 4 1160706025114 1642479168 861544593 5 49 = true) := ⟨by decide +kernel⟩
private def S79 : PLift (segQ (gBB 3) 4 1160706025114 1642479168 861544593 1 45 = true) := ⟨by decide +kernel⟩
private def S80 : PLift (segQ (gBB 3) 4 1160706025114 1642479168 861544593 1 39 = true) := ⟨by decide +kernel⟩
private lemma O81 : gBB 4 39 1160706025114 1642479168 861544593 = true :=
  gBB_succ (k := 3) (qsg 1 99999 39 S80.down (qsg 1 99998 41 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (q := 41) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 99) (pw := 41) (s := 42) H3.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 2829991606464 1448256460833) O8) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 41) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 97) (pw := 68921) (s := 70644) H9.down E10.down)))) (qsg 1 99997 43 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (q := 43) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 43) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 72269083392 37046417499) O56) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 43) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 98) (pw := 1849) (s := 1893) H57.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 43) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 97) (pw := 79507) (s := 81400) H58.down E59.down)))) (qsg 1 99996 45 S79.down (qsg 1 99995 47 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (q := 47) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 78839000064 40492595871) O65) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 98) (pw := 2209) (s := 2257) H66.down (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 97) (pw := 103823) (s := 106080) H67.down E68.down)))) (qsg 5 99990 49 S78.down (qsg 1 99989 59 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (q := 59) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 98548750080 50831130987) O72) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 1160706025114) (num := 1642479168) (den := 861544593) (n := 98) (pw := 3481) (s := 3541) H73.down E74.down))) (qsg 5 99984 61 S77.down (qsg 15 99969 71 S76.down T75.down)))))))))

private def C82 : PLift (caseOK 1 2 37 2 = true) := ⟨by decide +kernel⟩
private def C83 : PLift (caseOK 1 2 37 3 = true) := ⟨by decide +kernel⟩
private def C84 : PLift (caseOK 1 2 37 4 = true) := ⟨by decide +kernel⟩
private lemma QH85 : qsR 1 2 37 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 1 2 37 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 37) (e := 1) (by norm_num [PF]) (by decide +kernel) O81)
    · exact C82.down
    · exact C83.down
    · exact C84.down
  show (smallDiv 37 || (List.range' 1 4).all (fun e => caseOK 1 2 37 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS86 : PLift (qsR 1 2 39 1 = true) := ⟨by decide +kernel⟩
private def C87 : PLift (caseOK 1 2 41 1 = true) := ⟨by decide +kernel⟩
private def T88 : PLift (qloop (gBB 2) 3 99949 147 594138634 3276832386432 1683108859887 = true) := ⟨by decide +kernel⟩
private def S89 : PLift (segQ (gBB 2) 3 594138634 3276832386432 1683108859887 8 131 = true) := ⟨by decide +kernel⟩
private def S90 : PLift (segQ (gBB 2) 3 594138634 3276832386432 1683108859887 26 79 = true) := ⟨by decide +kernel⟩
private def S91 : PLift (segQ (gBB 2) 3 594138634 3276832386432 1683108859887 3 73 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 2) 3 594138634 3276832386432 1683108859887 3 67 = true) := ⟨by decide +kernel⟩
private def S93 : PLift (segQ (gBB 2) 3 594138634 3276832386432 1683108859887 11 45 = true) := ⟨by decide +kernel⟩
private lemma O94 : gBB 3 45 594138634 3276832386432 1683108859887 = true :=
  gBB_succ (k := 2) (qsg 11 99989 45 S93.down (qsg 3 99986 67 S92.down (qsg 3 99983 73 S91.down (qsg 26 99957 79 S90.down (qsg 8 99949 131 S89.down T88.down)))))

private def H95 : PLift ((gtest 140978266079904 72373680975141 || gBB 3 45 13817177 140978266079904 72373680975141) = true) := ⟨by decide +kernel⟩
private def E96 : PLift (eloop (gBB 3) 4 43 25547961290 74473463328 39142066509 98 79507 81400 = true) := ⟨by decide +kernel⟩
private def T97 : PLift (qloop (gBB 2) 3 99956 137 543573644 3574726239744 1839677125923 = true) := ⟨by decide +kernel⟩
private def S98 : PLift (segQ (gBB 2) 3 543573644 3574726239744 1839677125923 29 79 = true) := ⟨by decide +kernel⟩
private def S99 : PLift (segQ (gBB 2) 3 543573644 3574726239744 1839677125923 15 49 = true) := ⟨by decide +kernel⟩
private lemma O100 : gBB 3 49 543573644 3574726239744 1839677125923 = true :=
  gBB_succ (k := 2) (qsg 15 99985 49 S99.down (qsg 29 99956 79 S98.down T97.down))

private def H101 : PLift ((gtest 168086606731296 86464824918381 || gBB 3 49 11565396 168086606731296 86464824918381) = true) := ⟨by decide +kernel⟩
private def E102 : PLift (eloop (gBB 3) 4 47 25547961290 74473463328 39142066509 98 103823 106080 = true) := ⟨by decide +kernel⟩
private def T103 : PLift (qloop (gBB 3) 4 99973 97 25547961290 74473463328 39142066509 = true) := ⟨by decide +kernel⟩
private def S104 : PLift (segQ (gBB 3) 4 25547961290 74473463328 39142066509 12 73 = true) := ⟨by decide +kernel⟩
private def S105 : PLift (segQ (gBB 3) 4 25547961290 74473463328 39142066509 12 49 = true) := ⟨by decide +kernel⟩
private def S106 : PLift (segQ (gBB 3) 4 25547961290 74473463328 39142066509 1 45 = true) := ⟨by decide +kernel⟩
private lemma O107 : gBB 4 43 25547961290 74473463328 39142066509 = true :=
  gBB_succ (k := 3) (qsg 1 99999 43 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 25547961290) (num := 74473463328) (den := 39142066509) (q := 43) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 43) (cap := 25547961290) (num := 74473463328) (den := 39142066509) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 3276832386432 1683108859887) O94) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 43) (cap := 25547961290) (num := 74473463328) (den := 39142066509) (n := 98) (pw := 1849) (s := 1893) H95.down E96.down))) (qsg 1 99998 45 S106.down (qsg 1 99997 47 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 25547961290) (num := 74473463328) (den := 39142066509) (q := 47) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 25547961290) (num := 74473463328) (den := 39142066509) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 3574726239744 1839677125923) O100) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 25547961290) (num := 74473463328) (den := 39142066509) (n := 98) (pw := 2209) (s := 2257) H101.down E102.down))) (qsg 12 99985 49 S105.down (qsg 12 99973 73 S104.down T103.down)))))

private def C108 : PLift (caseOK 1 2 41 3 = true) := ⟨by decide +kernel⟩
private def C109 : PLift (caseOK 1 2 41 4 = true) := ⟨by decide +kernel⟩
private lemma QH110 : qsR 1 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 1 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C87.down
    · exact (caseOK_of (q := 41) (e := 2) (by norm_num [PF]) (by decide +kernel) O107)
    · exact C108.down
    · exact C109.down
  show (smallDiv 41 || (List.range' 1 4).all (fun e => caseOK 1 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T111 : PLift (qloop (gBB 1) 2 99939 191 317163240 6207533899776 3152950505523 = true) := ⟨by decide +kernel⟩
private def S112 : PLift (segQ (gBB 1) 2 317163240 6207533899776 3152950505523 32 127 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 1) 2 317163240 6207533899776 3152950505523 29 69 = true) := ⟨by decide +kernel⟩
private lemma O114 : gBB 2 69 317163240 6207533899776 3152950505523 = true :=
  gBB_succ (k := 1) (qsg 29 99971 69 S113.down (qsg 32 99939 127 S112.down T111.down))

private def H115 : PLift ((gtest 415996058548224 211247683870041 || gBB 2 69 4733779 415996058548224 211247683870041) = true) := ⟨by decide +kernel⟩
private def E116 : PLift (eloop (gBB 2) 3 67 21249937124 91287263232 47058962769 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T117 : PLift (qloop (gBB 2) 3 99960 129 21249937124 91287263232 47058962769 = true) := ⟨by decide +kernel⟩
private def S118 : PLift (segQ (gBB 2) 3 21249937124 91287263232 47058962769 25 79 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 2) 3 21249937124 91287263232 47058962769 5 69 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 2) 3 21249937124 91287263232 47058962769 9 49 = true) := ⟨by decide +kernel⟩
private lemma O121 : gBB 3 49 21249937124 91287263232 47058962769 = true :=
  gBB_succ (k := 2) (qsg 9 99991 49 S120.down (qsg 1 99990 67 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 21249937124) (num := 91287263232) (den := 47058962769) (q := 67) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 21249937124) (num := 91287263232) (den := 47058962769) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 6207533899776 3152950505523) O114) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 21249937124) (num := 91287263232) (den := 47058962769) (n := 98) (pw := 4489) (s := 4557) H115.down E116.down))) (qsg 5 99985 69 S119.down (qsg 25 99960 79 S118.down T117.down))))

private def T122 : PLift (qloop (gBB 2) 3 99959 131 452126321 4292403189888 2211771250143 = true) := ⟨by decide +kernel⟩
private def S123 : PLift (segQ (gBB 2) 3 452126321 4292403189888 2211771250143 11 109 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 2) 3 452126321 4292403189888 2211771250143 18 73 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 2) 3 452126321 4292403189888 2211771250143 3 67 = true) := ⟨by decide +kernel⟩
private def S126 : PLift (segQ (gBB 2) 3 452126321 4292403189888 2211771250143 9 49 = true) := ⟨by decide +kernel⟩
private lemma O127 : gBB 3 49 452126321 4292403189888 2211771250143 = true :=
  gBB_succ (k := 2) (qsg 9 99991 49 S126.down (qsg 3 99988 67 S125.down (qsg 18 99970 73 S124.down (qsg 11 99959 109 S123.down T122.down))))

private def H128 : PLift ((gtest 201744851742720 103953248756721 || gBB 3 49 9619708 201744851742720 103953248756721) = true) := ⟨by decide +kernel⟩
private def E129 : PLift (eloop (gBB 3) 4 47 998747044866 1901817984 1001254527 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T130 : PLift (qloop (gBB 2) 3 99974 113 16927916014 114109079040 59074017093 = true) := ⟨by decide +kernel⟩
private def S131 : PLift (segQ (gBB 2) 3 16927916014 114109079040 59074017093 17 79 = true) := ⟨by decide +kernel⟩
private def S132 : PLift (segQ (gBB 2) 3 16927916014 114109079040 59074017093 9 61 = true) := ⟨by decide +kernel⟩
private lemma O133 : gBB 3 61 16927916014 114109079040 59074017093 = true :=
  gBB_succ (k := 2) (qsg 9 99991 61 S132.down (qsg 17 99974 79 S131.down T130.down))

private def H134 : PLift ((gtest 6734337481344 3485367008487 || gBB 3 61 286913830 6734337481344 3485367008487) = true) := ⟨by decide +kernel⟩
private def E135 : PLift (eloop (gBB 3) 4 59 998747044866 1901817984 1001254527 98 205379 208920 = true) := ⟨by decide +kernel⟩
private def T136 : PLift (qloop (gBB 3) 4 99975 95 998747044866 1901817984 1001254527 = true) := ⟨by decide +kernel⟩
private def S137 : PLift (segQ (gBB 3) 4 998747044866 1901817984 1001254527 12 71 = true) := ⟨by decide +kernel⟩
private def S138 : PLift (segQ (gBB 3) 4 998747044866 1901817984 1001254527 5 61 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 3) 4 998747044866 1901817984 1001254527 5 49 = true) := ⟨by decide +kernel⟩
private def S140 : PLift (segQ (gBB 3) 4 998747044866 1901817984 1001254527 1 45 = true) := ⟨by decide +kernel⟩
private lemma O141 : gBB 4 45 998747044866 1901817984 1001254527 = true :=
  gBB_succ (k := 3) (qsg 1 99999 45 S140.down (qsg 1 99998 47 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 998747044866) (num := 1901817984) (den := 1001254527) (q := 47) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 998747044866) (num := 1901817984) (den := 1001254527) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 91287263232 47058962769) O121) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 998747044866) (num := 1901817984) (den := 1001254527) (n := 98) (pw := 2209) (s := 2257) (rec_ok (a := gtest 4292403189888 2211771250143) O127) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 47) (cap := 998747044866) (num := 1901817984) (den := 1001254527) (n := 97) (pw := 103823) (s := 106080) H128.down E129.down)))) (qsg 5 99993 49 S139.down (qsg 1 99992 59 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 998747044866) (num := 1901817984) (den := 1001254527) (q := 59) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 998747044866) (num := 1901817984) (den := 1001254527) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 114109079040 59074017093) O133) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 59) (cap := 998747044866) (num := 1901817984) (den := 1001254527) (n := 98) (pw := 3481) (s := 3541) H134.down E135.down))) (qsg 5 99987 61 S138.down (qsg 12 99975 71 S137.down T136.down))))))

private def C142 : PLift (caseOK 1 2 43 2 = true) := ⟨by decide +kernel⟩
private def C143 : PLift (caseOK 1 2 43 3 = true) := ⟨by decide +kernel⟩
private def C144 : PLift (caseOK 1 2 43 4 = true) := ⟨by decide +kernel⟩
private lemma QH145 : qsR 1 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 1 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) (by norm_num [PF]) (by decide +kernel) O141)
    · exact C142.down
    · exact C143.down
    · exact C144.down
  show (smallDiv 43 || (List.range' 1 4).all (fun e => caseOK 1 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS146 : PLift (qsR 1 2 45 1 = true) := ⟨by decide +kernel⟩
private def C147 : PLift (caseOK 1 2 47 1 = true) := ⟨by decide +kernel⟩
private def C148 : PLift (caseOK 1 2 47 2 = true) := ⟨by decide +kernel⟩
private def C149 : PLift (caseOK 1 2 47 3 = true) := ⟨by decide +kernel⟩
private def C150 : PLift (caseOK 1 2 47 4 = true) := ⟨by decide +kernel⟩
private lemma QH151 : qsR 1 2 47 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 1 2 47 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C147.down
    · exact C148.down
    · exact C149.down
    · exact C150.down
  show (smallDiv 47 || (List.range' 1 4).all (fun e => caseOK 1 2 47 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS152 : PLift (qsR 1 2 49 14 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 2 = true) := ⟨box_of XB1.down (qs_cutA 22 (qs_split 33 5 17 (qs_split 33 3 2 (qs_split 33 2 1 QS2.down QH85) (qs_split 39 1 1 QS86.down QH110)) (qs_split 43 2 15 (qs_split 43 1 1 QH145 QS146.down) (qs_split 47 1 14 QH151 QS152.down))) (by decide +kernel))⟩

private def X2 : PLift (boxOK 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def XB153 : PLift (baseB 1 4 = true) := ⟨by decide +kernel⟩
private def QS154 : PLift (qsR 1 4 33 5 = true) := ⟨by decide +kernel⟩
private def QS155 : PLift (qsR 1 4 43 2 = true) := ⟨by decide +kernel⟩
private def QS156 : PLift (qsR 1 4 47 14 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 4 = true) := ⟨box_of XB153.down (qs_cut 21 (qs_split 33 7 14 (qs_split 33 5 2 QS154.down QS155.down) QS156.down) (by decide +kernel))⟩

private def X4 : PLift (boxOK 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def XB157 : PLift (baseB 2 2 = true) := ⟨by decide +kernel⟩
private def QS158 : PLift (qsR 2 2 33 2 = true) := ⟨by decide +kernel⟩
private def T159 : PLift (qloop (gBB 2) 3 99922 225 2474852932 795781156896 404064414117 = true) := ⟨by decide +kernel⟩
private def S160 : PLift (segQ (gBB 2) 3 2474852932 795781156896 404064414117 34 157 = true) := ⟨by decide +kernel⟩
private def S161 : PLift (segQ (gBB 2) 3 2474852932 795781156896 404064414117 15 127 = true) := ⟨by decide +kernel⟩
private def S162 : PLift (segQ (gBB 2) 3 2474852932 795781156896 404064414117 29 69 = true) := ⟨by decide +kernel⟩
private lemma O163 : gBB 3 69 2474852932 795781156896 404064414117 = true :=
  gBB_succ (k := 2) (qsg 29 99971 69 S162.down (qsg 15 99956 127 S161.down (qsg 34 99922 157 S160.down T159.down)))

private def H164 : PLift ((gtest 53329040176104 27072315745839 || gBB 3 69 36938103 53329040176104 27072315745839) = true) := ⟨by decide +kernel⟩
private def E165 : PLift (eloop (gBB 3) 4 67 165815146444 11702664072 6030812151 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T166 : PLift (qloop (gBB 2) 3 99933 215 2098925904 936213125760 476434159929 = true) := ⟨by decide +kernel⟩
private def S167 : PLift (segQ (gBB 2) 3 2098925904 936213125760 476434159929 32 151 = true) := ⟨by decide +kernel⟩
private def S168 : PLift (segQ (gBB 2) 3 2098925904 936213125760 476434159929 35 81 = true) := ⟨by decide +kernel⟩
private lemma O169 : gBB 3 81 2098925904 936213125760 476434159929 = true :=
  gBB_succ (k := 2) (qsg 35 99965 81 S168.down (qsg 32 99933 151 S167.down T166.down))

private def E170 : PLift (eloop (gBB 3) 4 79 165815146444 11702664072 6030812151 99 6241 6321 = true) := ⟨by decide +kernel⟩
private def T171 : PLift (qloop (gBB 3) 4 99938 163 165815146444 11702664072 6030812151 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 3) 4 165815146444 11702664072 6030812151 41 81 = true) := ⟨by decide +kernel⟩
private def S173 : PLift (segQ (gBB 3) 4 165815146444 11702664072 6030812151 5 69 = true) := ⟨by decide +kernel⟩
private def S174 : PLift (segQ (gBB 3) 4 165815146444 11702664072 6030812151 14 39 = true) := ⟨by decide +kernel⟩
private lemma O175 : gBB 4 39 165815146444 11702664072 6030812151 = true :=
  gBB_succ (k := 3) (qsg 14 99986 39 S174.down (qsg 1 99985 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 165815146444) (num := 11702664072) (den := 6030812151) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 165815146444) (num := 11702664072) (den := 6030812151) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 795781156896 404064414117) O163) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 165815146444) (num := 11702664072) (den := 6030812151) (n := 98) (pw := 4489) (s := 4557) H164.down E165.down))) (qsg 5 99980 69 S173.down (qsg 1 99979 79 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 165815146444) (num := 11702664072) (den := 6030812151) (q := 79) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 79) (cap := 165815146444) (num := 11702664072) (den := 6030812151) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 936213125760 476434159929) O169) E170.down)) (qsg 41 99938 81 S172.down T171.down)))))

private def C176 : PLift (caseOK 2 2 37 2 = true) := ⟨by decide +kernel⟩
private def C177 : PLift (caseOK 2 2 37 3 = true) := ⟨by decide +kernel⟩
private def C178 : PLift (caseOK 2 2 37 4 = true) := ⟨by decide +kernel⟩
private lemma QH179 : qsR 2 2 37 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 2 2 37 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 37) (e := 1) (by norm_num [PF]) (by decide +kernel) O175)
    · exact C176.down
    · exact C177.down
    · exact C178.down
  show (smallDiv 37 || (List.range' 1 4).all (fun e => caseOK 2 2 37 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS180 : PLift (qsR 2 2 39 2 = true) := ⟨by decide +kernel⟩
private def T181 : PLift (qloop (gBB 2) 3 99930 209 2129524615 921430813248 469588373163 = true) := ⟨by decide +kernel⟩
private def S182 : PLift (segQ (gBB 2) 3 2129524615 921430813248 469588373163 4 201 = true) := ⟨by decide +kernel⟩
private def S183 : PLift (segQ (gBB 2) 3 2129524615 921430813248 469588373163 37 127 = true) := ⟨by decide +kernel⟩
private def S184 : PLift (segQ (gBB 2) 3 2129524615 921430813248 469588373163 9 109 = true) := ⟨by decide +kernel⟩
private def S185 : PLift (segQ (gBB 2) 3 2129524615 921430813248 469588373163 15 79 = true) := ⟨by decide +kernel⟩
private def S186 : PLift (segQ (gBB 2) 3 2129524615 921430813248 469588373163 5 69 = true) := ⟨by decide +kernel⟩
private lemma O187 : gBB 3 69 2129524615 921430813248 469588373163 = true :=
  gBB_succ (k := 2) (qsg 5 99995 69 S186.down (qsg 15 99980 79 S185.down (qsg 9 99971 109 S184.down (qsg 37 99934 127 S183.down (qsg 4 99930 201 S182.down T181.down)))))

private def H188 : PLift ((gtest 61749414940752 31462421001921 || gBB 3 69 31783949 61749414940752 31462421001921) = true) := ⟨by decide +kernel⟩
private def E189 : PLift (eloop (gBB 3) 4 67 142678149266 13550453136 7008781689 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T190 : PLift (qloop (gBB 2) 3 99940 195 1954495195 1002733532064 511641063297 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 2) 3 1954495195 1002733532064 511641063297 22 151 = true) := ⟨by decide +kernel⟩
private def S192 : PLift (segQ (gBB 2) 3 1954495195 1002733532064 511641063297 21 109 = true) := ⟨by decide +kernel⟩
private def S193 : PLift (segQ (gBB 2) 3 1954495195 1002733532064 511641063297 17 75 = true) := ⟨by decide +kernel⟩
private lemma O194 : gBB 3 75 1954495195 1002733532064 511641063297 = true :=
  gBB_succ (k := 2) (qsg 17 99983 75 S193.down (qsg 21 99962 109 S192.down (qsg 22 99940 151 S191.down T190.down)))

private def E195 : PLift (eloop (gBB 3) 4 73 142678149266 13550453136 7008781689 99 5329 5403 = true) := ⟨by decide +kernel⟩
private def T196 : PLift (qloop (gBB 3) 4 99950 145 142678149266 13550453136 7008781689 = true) := ⟨by decide +kernel⟩
private def S197 : PLift (segQ (gBB 3) 4 142678149266 13550453136 7008781689 35 75 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 3) 4 142678149266 13550453136 7008781689 2 69 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 3) 4 142678149266 13550453136 7008781689 11 45 = true) := ⟨by decide +kernel⟩
private lemma O200 : gBB 4 45 142678149266 13550453136 7008781689 = true :=
  gBB_succ (k := 3) (qsg 11 99989 45 S199.down (qsg 1 99988 67 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 142678149266) (num := 13550453136) (den := 7008781689) (q := 67) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 142678149266) (num := 13550453136) (den := 7008781689) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 921430813248 469588373163) O187) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 67) (cap := 142678149266) (num := 13550453136) (den := 7008781689) (n := 98) (pw := 4489) (s := 4557) H188.down E189.down))) (qsg 2 99986 69 S198.down (qsg 1 99985 73 (seg_one1 (rec := (gBB 3)) (j := 4) (cap := 142678149266) (num := 13550453136) (den := 7008781689) (q := 73) (eloop_cons (rec := (gBB 3)) (j := 4) (q := 73) (cap := 142678149266) (num := 13550453136) (den := 7008781689) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 1002733532064 511641063297) O194) E195.down)) (qsg 35 99950 75 S197.down T196.down)))))

private def C201 : PLift (caseOK 2 2 43 2 = true) := ⟨by decide +kernel⟩
private def C202 : PLift (caseOK 2 2 43 3 = true) := ⟨by decide +kernel⟩
private def C203 : PLift (caseOK 2 2 43 4 = true) := ⟨by decide +kernel⟩
private lemma QH204 : qsR 2 2 43 1 = true := by
  have hE : ∀ e ∈ List.range' 1 4, caseOK 2 2 43 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 43) (e := 1) (by norm_num [PF]) (by decide +kernel) O200)
    · exact C201.down
    · exact C202.down
    · exact C203.down
  show (smallDiv 43 || (List.range' 1 4).all (fun e => caseOK 2 2 43 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS205 : PLift (qsR 2 2 45 29 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 2 2 = true) := ⟨box_of XB157.down (qs_cutA 35 (qs_split 33 6 29 (qs_split 33 3 3 (qs_split 33 2 1 QS158.down QH179) (qs_split 39 2 1 QS180.down QH204)) QS205.down) (by decide +kernel))⟩

private def X7 : PLift (boxOK 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def XB206 : PLift (baseB 3 2 = true) := ⟨by decide +kernel⟩
private def QS207 : PLift (qsR 3 2 33 5 = true) := ⟨by decide +kernel⟩
private def QS208 : PLift (qsR 3 2 43 8 = true) := ⟨by decide +kernel⟩
private def QS209 : PLift (qsR 3 2 59 17 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 3 2 = true) := ⟨box_of XB206.down (qs_cut 30 (qs_split 33 13 17 (qs_split 33 5 8 QS207.down QS208.down) QS209.down) (by decide +kernel))⟩

private def X11 : PLift (boxOK 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2] => boxOK b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2] => decide (PF b1 b2 * 2938330395 < 10 ^ 21) && !decide (2 * PF b1 b2 ≤ SF b1 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 5).map (fun b2 => [1, b2])

private def cover1 : PLift ((allB1).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 1 b2 < 2 * PF 1 b2) (hs : PF 1 b2 * 2938330395 < 10 ^ 21) : boxOK 1 b2 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 1 6 ≤ PF 1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 6 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  have hm : [1, b2] ∈ allB1 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [1, b2] ∈ liveL0 := by
    rw [← cover1.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 [1, b2] hlv

private def liveL1 : List (List ℕ) :=
  [[2, 1], [2, 2], [2, 3], [2, 4]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 4).map (fun b2 => [2, b2])

private def cover2 : PLift ((allB2).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 2 b2 < 2 * PF 2 b2) (hs : PF 2 b2 * 2938330395 < 10 ^ 21) : boxOK 2 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 2 5 ≤ PF 2 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 5 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  have hm : [2, b2] ∈ allB2 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [2, b2] ∈ liveL1 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [2, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1], [3, 2], [3, 3], [3, 4]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 4).map (fun b2 => [3, b2])

private def cover3 : PLift ((allB3).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 3 b2 < 2 * PF 3 b2) (hs : PF 3 b2 * 2938330395 < 10 ^ 21) : boxOK 3 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 5 ≤ PF 3 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 5 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  have hm : [3, b2] ∈ allB3 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [3, b2] ∈ liveL2 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [3, b2] hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1], [4, 2], [4, 3]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, fun _ h => nomatch h⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 3).map (fun b2 => [4, b2])

private def cover4 : PLift ((allB4).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 4 b2 < 2 * PF 4 b2) (hs : PF 4 b2 * 2938330395 < 10 ^ 21) : boxOK 4 b2 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 4 ≤ PF 4 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 4 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  have hm : [4, b2] ∈ allB4 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [4, b2] ∈ liveL3 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [4, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1], [5, 2]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, fun _ h => nomatch h⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 2).map (fun b2 => [5, b2])

private def cover5 : PLift ((allB5).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 5 b2 < 2 * PF 5 b2) (hs : PF 5 b2 * 2938330395 < 10 ^ 21) : boxOK 5 b2 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 3 ≤ PF 5 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 3 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  have hm : [5, b2] ∈ allB5 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [5, b2] ∈ liveL4 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [5, b2] hlv

private def liveL5 : List (List ℕ) :=
  [[6, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X18.down, fun _ h => nomatch h⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 1).map (fun b2 => [6, b2])

private def cover6 : PLift ((allB6).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 6 b2 < 2 * PF 6 b2) (hs : PF 6 b2 * 2938330395 < 10 ^ 21) : boxOK 6 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 6 2 ≤ PF 6 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 2 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  have hm : [6, b2] ∈ allB6 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [6, b2] ∈ liveL5 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [6, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[7, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X19.down, fun _ h => nomatch h⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 1).map (fun b2 => [7, b2])

private def cover7 : PLift ((allB7).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 7 b2 < 2 * PF 7 b2) (hs : PF 7 b2 * 2938330395 < 10 ^ 21) : boxOK 7 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 2 ≤ PF 7 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  have hm : [7, b2] ∈ allB7 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [7, b2] ∈ liveL6 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [7, b2] hlv

private lemma box_all {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b1 b2 * 2938330395 < 10 ^ 21) : boxOK b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 1 ≤ PF b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 * 2938330395 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 2938330395 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2) (2 * PF b1 b2) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hna hs
    · exact boxv2 hb2 hna hs
    · exact boxv3 hb2 hna hs
    · exact boxv4 hb2 hna hs
    · exact boxv5 hb2 hna hs
    · exact boxv6 hb2 hna hs
    · exact boxv7 hb2 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 q e : ℕ} (h : qsOK b1 b2 = true) (hq : q.Prime) (hlo : 33 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 1791153 ≤ PF b1 b2) : caseOK b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 281 := by
    by_contra hc
    have k1 : 282 * RQ 282 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 1791153 * (q * RQ q) ≤ PF b1 b2 * q ^ e * RQ q := by
      calc 1791153 * (q * RQ q) = 1791153 * q * RQ q := by ring
        _ ≤ PF b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 1791153 * (282 * RQ 282) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 1791153 k1
    omega
  have heq : e ≤ 4 := by
    by_contra hc
    have k1 : 33 ^ 5 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 1791153 * 33 ^ 5 * RQ 33 ≤ PF b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 1791153 * 33 ^ 5 * RQ 33 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 33 125 2 := List.mem_range'.mpr ⟨(q - 33) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 q e : ℕ} (h : caseOK b1 b2 q e = true) (hs : PF b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 q = false) :
    SF b1 b2 * sigmaPE q e * tN (q + 2) 4 ≤ 2 * (PF b1 b2 * q ^ e) * tD (q + 2) 4 ∨ 2 * (PF b1 b2 * q ^ e) ≤ SF b1 b2 * sigmaPE q e ∨ (4 * q + 44 ≤ PF b1 b2 ∧ stg (PF b1 b2 * q ^ e) (SF b1 b2 * sigmaPE q e) q = true ∧ (
    (14 ≤ Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e))) = true) ∨
    gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] using h

private lemma box_dec {b1 b2 : ℕ} (h : boxOK b1 b2 = true) (hs : PF b1 b2 * 2938330395 < 10 ^ 21) :
    2 * PF b1 b2 ≤ SF b1 b2 ∨ (baseOK (PF b1 b2) (SF b1 b2) [(3, 9), (7, b1), (13, b2)] = true ∧ qsOK b1 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 33 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 q1 = false)
    (hlt : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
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
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 43 ≤ q6 := by omega
  have hP := P0_le hb1 hb2
  have hPd := P0_dvd hb1 hb2
  have hPpos : 0 < PF b1 b2 := by omega
  have s0 : PF b1 b2 * 2938330395 < 10 ^ 21 := by
    calc PF b1 b2 * 2938330395 = PF b1 b2 * (33 * 35 * 37 * 39 * 41 * 43) := by norm_num
      _ ≤ PF b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 33 ≤ q1 ^ f1 by omega)) (show 35 ≤ q2 ^ f2 by omega)) (show 37 ≤ q3 ^ f3 by omega)) (show 39 ≤ q4 ^ f4 by omega)) (show 41 ≤ q5 ^ f5 by omega)) (show 43 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * RQ q1 = PF b1 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10)) := by rfl
      _ ≤ PF b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 * q1 ^ 6 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ 6 = PF b1 b2 * (q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 * q1 ^ f1 * q2 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ 5 = PF b1 b2 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 1791153 * 33 ≤ PF b1 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 33 ≤ q1 ^ f1 by omega)
  have M2 : 1791153 * 33 * 35 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 35 ≤ q2 ^ f2 by omega)
  have M3 : 1791153 * 33 * 35 * 37 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 37 ≤ q3 ^ f3 by omega)
  have M4 : 1791153 * 33 * 35 * 37 * 39 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 39 ≤ q4 ^ f4 by omega)
  have M5 : 1791153 * 33 * 35 * 37 * 39 * 41 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 41 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d = SF b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | hnd | ⟨hk1, hstg, hcase⟩
  · have ht : tailA 4 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  · have hd1 : PF b1 b2 * q1 ^ f1 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
    have hd2 : PF b1 b2 * q1 ^ f1 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
    have := Nat.le_of_dvd hApos hd2
    exact nd_contra hdef (d := PF b1 b2 * q1 ^ f1) hd1 (by omega) (by rw [hσ1]; exact hnd)
  obtain ⟨hst1, hst2, hst3, hst4⟩ := stg_dec hstg
  have Mp1 : PF b1 b2 * q1 ^ f1 ≤ PF b1 b2 * q1 ^ f1 := le_refl _
  have Mp2 : PF b1 b2 * q1 ^ f1 * (q1 + 2) ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul Mp1 (show q1 + 2 ≤ q2 ^ f2 by omega)
  have Mp3 : PF b1 b2 * q1 ^ f1 * (q1 + 2) * (q1 + 4) ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul Mp2 (show q1 + 4 ≤ q3 ^ f3 by omega)
  have Mp4 : PF b1 b2 * q1 ^ f1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul Mp3 (show q1 + 6 ≤ q4 ^ f4 by omega)
  have hs1 : 4 * q2 + 44 ≤ PF b1 b2 * q1 ^ f1 := by
    rcases hst1 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz1 Mp1 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q2 → tailA 4 lo (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hlo, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6⟩
      have hmid : (∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d) * (PF b1 b2 * q1 ^ f1 * 1) ≤ (∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d) * (PF b1 b2 * q1 ^ f1 * 1) := le_rfl
      exact ab_stage Mp1 hcon hm ht (Nat.mul_pos (hPpos) (pow_pos z1 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (Nat.one_pos) hmid (by rw [hσ1]; exact hz) hw.1
  have hs2 : 4 * q3 + 44 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := by
    rcases hst2 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz2 Mp2 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q3 → tailA 3 lo (PF b1 b2 * q1 ^ f1 * q2 ^ f2) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q3, f3, hp3, hlo, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6⟩
      have htm : tailA 0 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2) := by
        simp only [tailA]
        exact ⟨q2, f2, rfl, hp2, hc2, nd2, hf2⟩
      have hmid := tail_sigA 0 (q1 + 2) _ _ htm (Nat.mul_pos hPpos (pow_pos z1 _)) (q1 + 2) (by omega) le_rfl
      exact ab_stage Mp2 hcon hm ht (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (tD_pos _ _ (by omega)) hmid (by rw [hσ1]; exact hz) hw.1
  have hs3 : 4 * q4 + 44 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    rcases hst3 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz3 Mp3 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q4 → tailA 2 lo (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q4, f4, hp4, hlo, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6⟩
      have htm : tailA 1 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, rfl, hp3, hc3, nd3, hf3⟩
      have hmid := tail_sigA 1 (q1 + 2) _ _ htm (Nat.mul_pos hPpos (pow_pos z1 _)) (q1 + 2) (by omega) le_rfl
      exact ab_stage Mp3 hcon hm ht (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (tD_pos _ _ (by omega)) hmid (by rw [hσ1]; exact hz) hw.1
  have hs4 : 4 * q5 + 44 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
    rcases hst4 with hz | ⟨hm, hz⟩
    · exact size_ok2 sz4 Mp4 hz
    · by_contra hcon
      have ht : ∀ lo, lo ≤ q5 → tailA 1 lo (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := fun lo hlo => by
        simp only [tailA]
        exact ⟨q5, f5, hp5, hlo, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6⟩
      have htm : tailA 2 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
        simp only [tailA]
        exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
      have hmid := tail_sigA 2 (q1 + 2) _ _ htm (Nat.mul_pos hPpos (pow_pos z1 _)) (q1 + 2) (by omega) le_rfl
      exact ab_stage Mp4 hcon hm ht (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (Nat.mul_pos hPpos (pow_pos z1 _)) (tD_pos _ _ (by omega)) hmid (by rw [hσ1]; exact hz) hw.1
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 * sigmaPE q1 f1) (2 * (PF b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 * sigmaPE q1 f1) (2 * (PF b1 b2 * q1 ^ f1)) ∣ 2 * (PF b1 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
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
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      hs1 f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      hs2 f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      hs3 f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      hs4 f5
    rw [← hσ1] at hbb
    have ht : tailC 4 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    have hNle : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 4 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S239S0

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H3]
  intro xs ys hm hpw
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S239S0.covB b1 b2 q1 = true
  · simp [Erdos470S239S0.covB] at hcv
  · have hcv' : Erdos470S239S0.covB b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S239S0.PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S239S0.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S239S0.mainC hb1 hb2 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
