import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 21. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 37, small sums other than 2, 5, 6, 9, 12, 15, 19, 26, 36 come from divisors of 4641) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A68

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

/- ### Subset sums grow along a coprime prime power (threshold 37) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 37 ≤ t → t + 37 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 9, 12, 15, 19, 26, 36]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 13 => [13]
  | 14 => [1, 13]
  | 16 => [3, 13]
  | 17 => [17]
  | 18 => [1, 17]
  | 20 => [3, 17]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 7, 13]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | 27 => [3, 7, 17]
  | 28 => [7, 21]
  | 29 => [1, 7, 21]
  | 30 => [13, 17]
  | 31 => [1, 13, 17]
  | 32 => [1, 3, 7, 21]
  | 33 => [3, 13, 17]
  | 34 => [13, 21]
  | 35 => [1, 13, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 9 => 1
  | 12 => 1
  | 15 => 1
  | 19 => 1
  | 26 => 1
  | 36 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 37 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 4641 % x = 0 ∧ x < 4641 := by decide

private lemma shift_ok : ∀ b, b < 37 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 4641 ∣ B) (hB : 4641 ≤ B) (hb : b < 37) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 73 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 37 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 37) q
  have hml := Nat.mod_lt (t - 37) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 37 ≤ a ∧ a ≤ 3 * q + 36 ∧
      (b < 37 → bad b = false) ∧ q * b + 37 ≤ t := by
    by_cases hbad : (t - 37) / q < 37 ∧ bad ((t - 37) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 37) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 37) / q) ≤ q * ((t - 37) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 37) / q - shf ((t - 37) / q)) =
          q * ((t - 37) / q) - q * shf ((t - 37) / q) := Nat.mul_sub _ _ _
      exact ⟨37 + (t - 37) % q + q * shf ((t - 37) / q), (t - 37) / q - shf ((t - 37) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨37 + (t - 37) % q, (t - 37) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 37) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 37 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 37 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 73 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1737/1000 -/

private lemma grow' {A q : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q)
    (h1 : 3 * q + 73 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1737 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1737 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 21 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 4641 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1737 * A) = 1737 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1737 * (A * q ^ e) = (1737 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q) (hs : 5 * q + 100 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1737 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 100 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 100 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr0 : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 29 ≤ r) (he : 0 < e)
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
  have h1 : 3 * r + 73 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 4641 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 4641 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 37 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 74) ||
    containedB [(37, S - P - 37)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1737 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1737 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (decide (3 * min cap ((2 * A - 1) / d) + 73 + A ≤ S) &&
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
      PP A ∧ 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 4641 ≤ A → 4641 ∣ A → 29 ≤ lo + 2 * k →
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
    3 * r + 73 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr0 : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 21 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 4641 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 4641 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 37 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 4641 ≤ A → 4641 ∣ A → 21 ≤ lo → 29 ≤ lo + 2 * k →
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
    have hAq : 4641 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 7^e * 13^e * 17^e times 5 further primes, the first at least 21. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 7 ^ b1 * 13 ^ b2 * 17 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 7 b1 * sigmaPE 13 b2 * sigmaPE 17 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 13 ^ b2) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 17 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 4641 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (4641 : ℕ) = 3 ^ 1 * 7 ^ 1 * 13 ^ 1 * 17 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 7 ^ b1 * 13 ^ b2 * 17 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 4641 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (4641 : ℕ) = 3 ^ 1 * 7 ^ 1 * 13 ^ 1 * 17 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 17 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 q : ℕ) : Bool :=
  (decide (25 ≤ q))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  decide (SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3) ||
  (decide (5 * q + 100 ≤ PF b1 b2 b3) && (
  (decide (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)))

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 8).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 21 1452

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 9454725 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (13, b2), (17, b3)] && qsOK b1 b2 b3)

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (13, b2), (17, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (hk : 5 * q + 100 ≤ PF b1 b2 b3) (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 1 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 1 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 1 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 1 = true) := ⟨box_of XB1.down (qs_split 21 1000 452 QS2.down QS3.down)⟩

private def XB4 : PLift (baseB 1 1 2 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 1 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS6 : PLift (qsR 1 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 2 = true) := ⟨box_of XB4.down (qs_split 21 1000 452 QS5.down QS6.down)⟩

private def XB7 : PLift (baseB 1 1 3 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 1 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 1 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 1 3 = true) := ⟨box_of XB7.down (qs_split 21 1000 452 QS8.down QS9.down)⟩

private def XB10 : PLift (baseB 1 1 4 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 1 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 1 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 1 4 = true) := ⟨box_of XB10.down (qs_split 21 1000 452 QS11.down QS12.down)⟩

private def XB13 : PLift (baseB 1 1 5 = true) := ⟨by decide +kernel⟩
private def QS14 : PLift (qsR 1 1 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 1 1 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 1 1 5 = true) := ⟨box_of XB13.down (qs_split 21 1000 452 QS14.down QS15.down)⟩

private def XB16 : PLift (baseB 1 1 6 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 1 1 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 1 1 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 1 1 6 = true) := ⟨box_of XB16.down (qs_split 21 1000 452 QS17.down QS18.down)⟩

private def XB19 : PLift (baseB 1 1 7 = true) := ⟨by decide +kernel⟩
private def QS20 : PLift (qsR 1 1 7 21 1000 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 1 1 7 2021 452 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 1 1 7 = true) := ⟨box_of XB19.down (qs_split 21 1000 452 QS20.down QS21.down)⟩

private def XB22 : PLift (baseB 1 1 8 = true) := ⟨by decide +kernel⟩
private def QS23 : PLift (qsR 1 1 8 21 1000 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 1 1 8 2021 452 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 1 1 8 = true) := ⟨box_of XB22.down (qs_split 21 1000 452 QS23.down QS24.down)⟩

private def XB25 : PLift (baseB 1 1 9 = true) := ⟨by decide +kernel⟩
private def QS26 : PLift (qsR 1 1 9 21 1000 = true) := ⟨by decide +kernel⟩
private def QS27 : PLift (qsR 1 1 9 2021 452 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 1 1 9 = true) := ⟨box_of XB25.down (qs_split 21 1000 452 QS26.down QS27.down)⟩

private def XB28 : PLift (baseB 1 2 1 = true) := ⟨by decide +kernel⟩
private def QS29 : PLift (qsR 1 2 1 21 263 = true) := ⟨by decide +kernel⟩
private def QS30 : PLift (qsR 1 2 1 547 1000 = true) := ⟨by decide +kernel⟩
private def QS31 : PLift (qsR 1 2 1 2547 189 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 1 2 1 = true) := ⟨box_of XB28.down (qs_split 21 263 1189 QS29.down (qs_split 547 1000 189 QS30.down QS31.down))⟩

private def XB32 : PLift (baseB 1 2 2 = true) := ⟨by decide +kernel⟩
private def QS33 : PLift (qsR 1 2 2 21 360 = true) := ⟨by decide +kernel⟩
private def QS34 : PLift (qsR 1 2 2 741 1000 = true) := ⟨by decide +kernel⟩
private def QS35 : PLift (qsR 1 2 2 2741 92 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 1 2 2 = true) := ⟨box_of XB32.down (qs_split 21 360 1092 QS33.down (qs_split 741 1000 92 QS34.down QS35.down))⟩

private def XB36 : PLift (baseB 1 2 3 = true) := ⟨by decide +kernel⟩
private def QS37 : PLift (qsR 1 2 3 21 801 = true) := ⟨by decide +kernel⟩
private def QS38 : PLift (qsR 1 2 3 1623 651 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 1 2 3 = true) := ⟨box_of XB36.down (qs_split 21 801 651 QS37.down QS38.down)⟩

private def XB39 : PLift (baseB 1 2 4 = true) := ⟨by decide +kernel⟩
private def QS40 : PLift (qsR 1 2 4 21 687 = true) := ⟨by decide +kernel⟩
private def QS41 : PLift (qsR 1 2 4 1395 765 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 1 2 4 = true) := ⟨box_of XB39.down (qs_split 21 687 765 QS40.down QS41.down)⟩

private def XB42 : PLift (baseB 1 2 5 = true) := ⟨by decide +kernel⟩
private def QS43 : PLift (qsR 1 2 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS44 : PLift (qsR 1 2 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 1 2 5 = true) := ⟨box_of XB42.down (qs_split 21 1000 452 QS43.down QS44.down)⟩

private def XB45 : PLift (baseB 1 2 6 = true) := ⟨by decide +kernel⟩
private def QS46 : PLift (qsR 1 2 6 21 926 = true) := ⟨by decide +kernel⟩
private def QS47 : PLift (qsR 1 2 6 1873 526 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 1 2 6 = true) := ⟨box_of XB45.down (qs_split 21 926 526 QS46.down QS47.down)⟩

private def XB48 : PLift (baseB 1 2 7 = true) := ⟨by decide +kernel⟩
private def QS49 : PLift (qsR 1 2 7 21 986 = true) := ⟨by decide +kernel⟩
private def QS50 : PLift (qsR 1 2 7 1993 466 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 1 2 7 = true) := ⟨box_of XB48.down (qs_split 21 986 466 QS49.down QS50.down)⟩

private def XB51 : PLift (baseB 1 2 8 = true) := ⟨by decide +kernel⟩
private def QS52 : PLift (qsR 1 2 8 21 994 = true) := ⟨by decide +kernel⟩
private def QS53 : PLift (qsR 1 2 8 2009 458 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 1 2 8 = true) := ⟨box_of XB51.down (qs_split 21 994 458 QS52.down QS53.down)⟩

private def XB54 : PLift (baseB 1 3 1 = true) := ⟨by decide +kernel⟩
private def QS55 : PLift (qsR 1 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS56 : PLift (qsR 1 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 1 3 1 = true) := ⟨box_of XB54.down (qs_split 21 1000 452 QS55.down QS56.down)⟩

private def XB57 : PLift (baseB 1 3 2 = true) := ⟨by decide +kernel⟩
private def QS58 : PLift (qsR 1 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS59 : PLift (qsR 1 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 1 3 2 = true) := ⟨box_of XB57.down (qs_split 21 1000 452 QS58.down QS59.down)⟩

private def XB60 : PLift (baseB 1 3 3 = true) := ⟨by decide +kernel⟩
private def QS61 : PLift (qsR 1 3 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS62 : PLift (qsR 1 3 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 1 3 3 = true) := ⟨box_of XB60.down (qs_split 21 1000 452 QS61.down QS62.down)⟩

private def XB63 : PLift (baseB 1 3 4 = true) := ⟨by decide +kernel⟩
private def QS64 : PLift (qsR 1 3 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS65 : PLift (qsR 1 3 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 1 3 4 = true) := ⟨box_of XB63.down (qs_split 21 1000 452 QS64.down QS65.down)⟩

private def XB66 : PLift (baseB 1 3 5 = true) := ⟨by decide +kernel⟩
private def QS67 : PLift (qsR 1 3 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS68 : PLift (qsR 1 3 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 1 3 5 = true) := ⟨box_of XB66.down (qs_split 21 1000 452 QS67.down QS68.down)⟩

private def XB69 : PLift (baseB 1 3 6 = true) := ⟨by decide +kernel⟩
private def QS70 : PLift (qsR 1 3 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS71 : PLift (qsR 1 3 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 1 3 6 = true) := ⟨box_of XB69.down (qs_split 21 1000 452 QS70.down QS71.down)⟩

private def XB72 : PLift (baseB 1 3 7 = true) := ⟨by decide +kernel⟩
private def QS73 : PLift (qsR 1 3 7 21 1000 = true) := ⟨by decide +kernel⟩
private def QS74 : PLift (qsR 1 3 7 2021 452 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 1 3 7 = true) := ⟨box_of XB72.down (qs_split 21 1000 452 QS73.down QS74.down)⟩

private def XB75 : PLift (baseB 1 4 1 = true) := ⟨by decide +kernel⟩
private def QS76 : PLift (qsR 1 4 1 21 598 = true) := ⟨by decide +kernel⟩
private def QS77 : PLift (qsR 1 4 1 1217 854 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 1 4 1 = true) := ⟨box_of XB75.down (qs_split 21 598 854 QS76.down QS77.down)⟩

private def XB78 : PLift (baseB 1 4 2 = true) := ⟨by decide +kernel⟩
private def QS79 : PLift (qsR 1 4 2 21 637 = true) := ⟨by decide +kernel⟩
private def QS80 : PLift (qsR 1 4 2 1295 815 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 1 4 2 = true) := ⟨box_of XB78.down (qs_split 21 637 815 QS79.down QS80.down)⟩

private def XB81 : PLift (baseB 1 4 3 = true) := ⟨by decide +kernel⟩
private def QS82 : PLift (qsR 1 4 3 21 919 = true) := ⟨by decide +kernel⟩
private def QS83 : PLift (qsR 1 4 3 1859 533 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 1 4 3 = true) := ⟨box_of XB81.down (qs_split 21 919 533 QS82.down QS83.down)⟩

private def XB84 : PLift (baseB 1 4 4 = true) := ⟨by decide +kernel⟩
private def QS85 : PLift (qsR 1 4 4 21 917 = true) := ⟨by decide +kernel⟩
private def QS86 : PLift (qsR 1 4 4 1855 535 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 1 4 4 = true) := ⟨box_of XB84.down (qs_split 21 917 535 QS85.down QS86.down)⟩

private def XB87 : PLift (baseB 1 4 5 = true) := ⟨by decide +kernel⟩
private def QS88 : PLift (qsR 1 4 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS89 : PLift (qsR 1 4 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 1 4 5 = true) := ⟨box_of XB87.down (qs_split 21 1000 452 QS88.down QS89.down)⟩

private def XB90 : PLift (baseB 1 4 6 = true) := ⟨by decide +kernel⟩
private def QS91 : PLift (qsR 1 4 6 21 983 = true) := ⟨by decide +kernel⟩
private def QS92 : PLift (qsR 1 4 6 1987 469 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 1 4 6 = true) := ⟨box_of XB90.down (qs_split 21 983 469 QS91.down QS92.down)⟩

private def XB93 : PLift (baseB 1 5 1 = true) := ⟨by decide +kernel⟩
private def QS94 : PLift (qsR 1 5 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS95 : PLift (qsR 1 5 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 1 5 1 = true) := ⟨box_of XB93.down (qs_split 21 1000 452 QS94.down QS95.down)⟩

private def XB96 : PLift (baseB 1 5 2 = true) := ⟨by decide +kernel⟩
private def QS97 : PLift (qsR 1 5 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS98 : PLift (qsR 1 5 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 1 5 2 = true) := ⟨box_of XB96.down (qs_split 21 1000 452 QS97.down QS98.down)⟩

private def XB99 : PLift (baseB 1 5 3 = true) := ⟨by decide +kernel⟩
private def QS100 : PLift (qsR 1 5 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS101 : PLift (qsR 1 5 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 1 5 3 = true) := ⟨box_of XB99.down (qs_split 21 1000 452 QS100.down QS101.down)⟩

private def XB102 : PLift (baseB 1 5 4 = true) := ⟨by decide +kernel⟩
private def QS103 : PLift (qsR 1 5 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS104 : PLift (qsR 1 5 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 1 5 4 = true) := ⟨box_of XB102.down (qs_split 21 1000 452 QS103.down QS104.down)⟩

private def XB105 : PLift (baseB 1 5 5 = true) := ⟨by decide +kernel⟩
private def QS106 : PLift (qsR 1 5 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS107 : PLift (qsR 1 5 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 1 5 5 = true) := ⟨box_of XB105.down (qs_split 21 1000 452 QS106.down QS107.down)⟩

private def XB108 : PLift (baseB 1 6 1 = true) := ⟨by decide +kernel⟩
private def QS109 : PLift (qsR 1 6 1 21 858 = true) := ⟨by decide +kernel⟩
private def QS110 : PLift (qsR 1 6 1 1737 594 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 1 6 1 = true) := ⟨box_of XB108.down (qs_split 21 858 594 QS109.down QS110.down)⟩

private def XB111 : PLift (baseB 1 6 2 = true) := ⟨by decide +kernel⟩
private def QS112 : PLift (qsR 1 6 2 21 906 = true) := ⟨by decide +kernel⟩
private def QS113 : PLift (qsR 1 6 2 1833 546 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 1 6 2 = true) := ⟨box_of XB111.down (qs_split 21 906 546 QS112.down QS113.down)⟩

private def XB114 : PLift (baseB 1 6 3 = true) := ⟨by decide +kernel⟩
private def QS115 : PLift (qsR 1 6 3 21 982 = true) := ⟨by decide +kernel⟩
private def QS116 : PLift (qsR 1 6 3 1985 470 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 1 6 3 = true) := ⟨box_of XB114.down (qs_split 21 982 470 QS115.down QS116.down)⟩

private def XB117 : PLift (baseB 1 6 4 = true) := ⟨by decide +kernel⟩
private def QS118 : PLift (qsR 1 6 4 21 969 = true) := ⟨by decide +kernel⟩
private def QS119 : PLift (qsR 1 6 4 1959 483 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 1 6 4 = true) := ⟨box_of XB117.down (qs_split 21 969 483 QS118.down QS119.down)⟩

private def XB120 : PLift (baseB 1 7 1 = true) := ⟨by decide +kernel⟩
private def QS121 : PLift (qsR 1 7 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS122 : PLift (qsR 1 7 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 1 7 1 = true) := ⟨box_of XB120.down (qs_split 21 1000 452 QS121.down QS122.down)⟩

private def XB123 : PLift (baseB 1 7 2 = true) := ⟨by decide +kernel⟩
private def QS124 : PLift (qsR 1 7 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS125 : PLift (qsR 1 7 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 1 7 2 = true) := ⟨box_of XB123.down (qs_split 21 1000 452 QS124.down QS125.down)⟩

private def XB126 : PLift (baseB 1 7 3 = true) := ⟨by decide +kernel⟩
private def QS127 : PLift (qsR 1 7 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS128 : PLift (qsR 1 7 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 1 7 3 = true) := ⟨box_of XB126.down (qs_split 21 1000 452 QS127.down QS128.down)⟩

private def XB129 : PLift (baseB 1 8 1 = true) := ⟨by decide +kernel⟩
private def QS130 : PLift (qsR 1 8 1 21 949 = true) := ⟨by decide +kernel⟩
private def QS131 : PLift (qsR 1 8 1 1919 503 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 1 8 1 = true) := ⟨box_of XB129.down (qs_split 21 949 503 QS130.down QS131.down)⟩

private def XB132 : PLift (baseB 1 8 2 = true) := ⟨by decide +kernel⟩
private def QS133 : PLift (qsR 1 8 2 21 968 = true) := ⟨by decide +kernel⟩
private def QS134 : PLift (qsR 1 8 2 1957 484 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 1 8 2 = true) := ⟨box_of XB132.down (qs_split 21 968 484 QS133.down QS134.down)⟩

private def XB135 : PLift (baseB 1 8 3 = true) := ⟨by decide +kernel⟩
private def QS136 : PLift (qsR 1 8 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS137 : PLift (qsR 1 8 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 1 8 3 = true) := ⟨box_of XB135.down (qs_split 21 1000 452 QS136.down QS137.down)⟩

private def XB138 : PLift (baseB 1 9 1 = true) := ⟨by decide +kernel⟩
private def QS139 : PLift (qsR 1 9 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS140 : PLift (qsR 1 9 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 1 9 1 = true) := ⟨box_of XB138.down (qs_split 21 1000 452 QS139.down QS140.down)⟩

private def XB141 : PLift (baseB 1 9 2 = true) := ⟨by decide +kernel⟩
private def QS142 : PLift (qsR 1 9 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS143 : PLift (qsR 1 9 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 1 9 2 = true) := ⟨box_of XB141.down (qs_split 21 1000 452 QS142.down QS143.down)⟩

private def XB144 : PLift (baseB 1 10 1 = true) := ⟨by decide +kernel⟩
private def QS145 : PLift (qsR 1 10 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS146 : PLift (qsR 1 10 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 1 10 1 = true) := ⟨box_of XB144.down (qs_split 21 1000 452 QS145.down QS146.down)⟩

private def XB147 : PLift (baseB 2 1 1 = true) := ⟨by decide +kernel⟩
private def QS148 : PLift (qsR 2 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS149 : PLift (qsR 2 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 2 1 1 = true) := ⟨box_of XB147.down (qs_split 21 1000 452 QS148.down QS149.down)⟩

private def XB150 : PLift (baseB 2 1 2 = true) := ⟨by decide +kernel⟩
private def QS151 : PLift (qsR 2 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS152 : PLift (qsR 2 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB150.down (qs_split 21 1000 452 QS151.down QS152.down)⟩

private def XB153 : PLift (baseB 2 1 3 = true) := ⟨by decide +kernel⟩
private def QS154 : PLift (qsR 2 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS155 : PLift (qsR 2 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 2 1 3 = true) := ⟨box_of XB153.down (qs_split 21 1000 452 QS154.down QS155.down)⟩

private def XB156 : PLift (baseB 2 1 4 = true) := ⟨by decide +kernel⟩
private def QS157 : PLift (qsR 2 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS158 : PLift (qsR 2 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 2 1 4 = true) := ⟨box_of XB156.down (qs_split 21 1000 452 QS157.down QS158.down)⟩

private def XB159 : PLift (baseB 2 1 5 = true) := ⟨by decide +kernel⟩
private def QS160 : PLift (qsR 2 1 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS161 : PLift (qsR 2 1 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 2 1 5 = true) := ⟨box_of XB159.down (qs_split 21 1000 452 QS160.down QS161.down)⟩

private def XB162 : PLift (baseB 2 1 6 = true) := ⟨by decide +kernel⟩
private def QS163 : PLift (qsR 2 1 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS164 : PLift (qsR 2 1 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 2 1 6 = true) := ⟨box_of XB162.down (qs_split 21 1000 452 QS163.down QS164.down)⟩

private def XB165 : PLift (baseB 2 1 7 = true) := ⟨by decide +kernel⟩
private def QS166 : PLift (qsR 2 1 7 21 1000 = true) := ⟨by decide +kernel⟩
private def QS167 : PLift (qsR 2 1 7 2021 452 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 2 1 7 = true) := ⟨box_of XB165.down (qs_split 21 1000 452 QS166.down QS167.down)⟩

private def XB168 : PLift (baseB 2 1 8 = true) := ⟨by decide +kernel⟩
private def QS169 : PLift (qsR 2 1 8 21 1000 = true) := ⟨by decide +kernel⟩
private def QS170 : PLift (qsR 2 1 8 2021 452 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 2 1 8 = true) := ⟨box_of XB168.down (qs_split 21 1000 452 QS169.down QS170.down)⟩

private def XB171 : PLift (baseB 2 2 1 = true) := ⟨by decide +kernel⟩
private def QS172 : PLift (qsR 2 2 1 21 1 = true) := ⟨by decide +kernel⟩
private def T173 : PLift (qloop (gBB 2) 3 99987 51 102948305640753 18024768 9713613 = true) := ⟨by decide +kernel⟩
private def S174 : PLift (segQ (gBB 2) 3 102948305640753 18024768 9713613 10 31 = true) := ⟨by decide +kernel⟩
private def S175 : PLift (segQ (gBB 2) 3 102948305640753 18024768 9713613 3 25 = true) := ⟨by decide +kernel⟩
private lemma O176 : gBB 3 25 102948305640753 18024768 9713613 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 102948305640753 18024768 9713613 3 99997 25 S175.down (qloop_seg (gBB 2) 3 102948305640753 18024768 9713613 10 99987 31 S174.down T173.down))

private def C177 : PLift (caseOK 2 2 1 23 2 = true) := ⟨by decide +kernel⟩
private def C178 : PLift (caseOK 2 2 1 23 3 = true) := ⟨by decide +kernel⟩
private def C179 : PLift (caseOK 2 2 1 23 4 = true) := ⟨by decide +kernel⟩
private def C180 : PLift (caseOK 2 2 1 23 5 = true) := ⟨by decide +kernel⟩
private def C181 : PLift (caseOK 2 2 1 23 6 = true) := ⟨by decide +kernel⟩
private def C182 : PLift (caseOK 2 2 1 23 7 = true) := ⟨by decide +kernel⟩
private def C183 : PLift (caseOK 2 2 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH184 : qsR 2 2 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 2 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O176)
    · exact C177.down
    · exact C178.down
    · exact C179.down
    · exact C180.down
    · exact C181.down
    · exact C182.down
    · exact C183.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 2 2 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS185 : PLift (qsR 2 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS186 : PLift (qsR 2 2 1 2025 450 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 2 2 1 = true) := ⟨box_of XB171.down (qs_split 21 1 1451 QS172.down (qs_split 23 1 1450 QH184 (qs_split 25 1000 450 QS185.down QS186.down)))⟩

private def XB187 : PLift (baseB 2 2 2 = true) := ⟨by decide +kernel⟩
private def QS188 : PLift (qsR 2 2 2 21 1 = true) := ⟨by decide +kernel⟩
private def T189 : PLift (qloop (gBB 2) 3 99985 55 6055782684750 307422432 165131421 = true) := ⟨by decide +kernel⟩
private def S190 : PLift (segQ (gBB 2) 3 6055782684750 307422432 165131421 12 31 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 2) 3 6055782684750 307422432 165131421 3 25 = true) := ⟨by decide +kernel⟩
private lemma O192 : gBB 3 25 6055782684750 307422432 165131421 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6055782684750 307422432 165131421 3 99997 25 S191.down (qloop_seg (gBB 2) 3 6055782684750 307422432 165131421 12 99985 31 S190.down T189.down))

private def C193 : PLift (caseOK 2 2 2 23 2 = true) := ⟨by decide +kernel⟩
private def C194 : PLift (caseOK 2 2 2 23 3 = true) := ⟨by decide +kernel⟩
private def C195 : PLift (caseOK 2 2 2 23 4 = true) := ⟨by decide +kernel⟩
private def C196 : PLift (caseOK 2 2 2 23 5 = true) := ⟨by decide +kernel⟩
private def C197 : PLift (caseOK 2 2 2 23 6 = true) := ⟨by decide +kernel⟩
private def C198 : PLift (caseOK 2 2 2 23 7 = true) := ⟨by decide +kernel⟩
private def C199 : PLift (caseOK 2 2 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH200 : qsR 2 2 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 2 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O192)
    · exact C193.down
    · exact C194.down
    · exact C195.down
    · exact C196.down
    · exact C197.down
    · exact C198.down
    · exact C199.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 2 2 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS201 : PLift (qsR 2 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS202 : PLift (qsR 2 2 2 2025 450 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 2 2 2 = true) := ⟨box_of XB187.down (qs_split 21 1 1451 QS188.down (qs_split 23 1 1450 QH200 (qs_split 25 1000 450 QS201.down QS202.down)))⟩

private def XB203 : PLift (baseB 2 2 3 = true) := ⟨by decide +kernel⟩
private def QS204 : PLift (qsR 2 2 3 21 193 = true) := ⟨by decide +kernel⟩
private def QS205 : PLift (qsR 2 2 3 407 1000 = true) := ⟨by decide +kernel⟩
private def QS206 : PLift (qsR 2 2 3 2407 259 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 2 2 3 = true) := ⟨box_of XB203.down (qs_split 21 193 1259 QS204.down (qs_split 407 1000 259 QS205.down QS206.down))⟩

private def XB207 : PLift (baseB 2 2 4 = true) := ⟨by decide +kernel⟩
private def QS208 : PLift (qsR 2 2 4 21 177 = true) := ⟨by decide +kernel⟩
private def QS209 : PLift (qsR 2 2 4 375 1000 = true) := ⟨by decide +kernel⟩
private def QS210 : PLift (qsR 2 2 4 2375 275 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 2 2 4 = true) := ⟨box_of XB207.down (qs_split 21 177 1275 QS208.down (qs_split 375 1000 275 QS209.down QS210.down))⟩

private def XB211 : PLift (baseB 2 2 5 = true) := ⟨by decide +kernel⟩
private def QS212 : PLift (qsR 2 2 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS213 : PLift (qsR 2 2 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 2 2 5 = true) := ⟨box_of XB211.down (qs_split 21 1000 452 QS212.down QS213.down)⟩

private def XB214 : PLift (baseB 2 2 6 = true) := ⟨by decide +kernel⟩
private def QS215 : PLift (qsR 2 2 6 21 825 = true) := ⟨by decide +kernel⟩
private def QS216 : PLift (qsR 2 2 6 1671 627 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 2 2 6 = true) := ⟨box_of XB214.down (qs_split 21 825 627 QS215.down QS216.down)⟩

private def XB217 : PLift (baseB 2 2 7 = true) := ⟨by decide +kernel⟩
private def QS218 : PLift (qsR 2 2 7 21 987 = true) := ⟨by decide +kernel⟩
private def QS219 : PLift (qsR 2 2 7 1995 465 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 2 2 7 = true) := ⟨box_of XB217.down (qs_split 21 987 465 QS218.down QS219.down)⟩

private def XB220 : PLift (baseB 2 3 1 = true) := ⟨by decide +kernel⟩
private def QS221 : PLift (qsR 2 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS222 : PLift (qsR 2 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 2 3 1 = true) := ⟨box_of XB220.down (qs_split 21 1000 452 QS221.down QS222.down)⟩

private def XB223 : PLift (baseB 2 3 2 = true) := ⟨by decide +kernel⟩
private def QS224 : PLift (qsR 2 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS225 : PLift (qsR 2 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 2 3 2 = true) := ⟨box_of XB223.down (qs_split 21 1000 452 QS224.down QS225.down)⟩

private def XB226 : PLift (baseB 2 3 3 = true) := ⟨by decide +kernel⟩
private def QS227 : PLift (qsR 2 3 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS228 : PLift (qsR 2 3 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 2 3 3 = true) := ⟨box_of XB226.down (qs_split 21 1000 452 QS227.down QS228.down)⟩

private def XB229 : PLift (baseB 2 3 4 = true) := ⟨by decide +kernel⟩
private def QS230 : PLift (qsR 2 3 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS231 : PLift (qsR 2 3 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 2 3 4 = true) := ⟨box_of XB229.down (qs_split 21 1000 452 QS230.down QS231.down)⟩

private def XB232 : PLift (baseB 2 3 5 = true) := ⟨by decide +kernel⟩
private def QS233 : PLift (qsR 2 3 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS234 : PLift (qsR 2 3 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 2 3 5 = true) := ⟨box_of XB232.down (qs_split 21 1000 452 QS233.down QS234.down)⟩

private def XB235 : PLift (baseB 2 3 6 = true) := ⟨by decide +kernel⟩
private def QS236 : PLift (qsR 2 3 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS237 : PLift (qsR 2 3 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 2 3 6 = true) := ⟨box_of XB235.down (qs_split 21 1000 452 QS236.down QS237.down)⟩

private def XB238 : PLift (baseB 2 4 1 = true) := ⟨by decide +kernel⟩
private def QS239 : PLift (qsR 2 4 1 21 1 = true) := ⟨by decide +kernel⟩
private def C240 : PLift (caseOK 2 4 1 23 1 = true) := ⟨by decide +kernel⟩
private def C241 : PLift (caseOK 2 4 1 23 2 = true) := ⟨by decide +kernel⟩
private def C242 : PLift (caseOK 2 4 1 23 3 = true) := ⟨by decide +kernel⟩
private def C243 : PLift (caseOK 2 4 1 23 4 = true) := ⟨by decide +kernel⟩
private def C244 : PLift (caseOK 2 4 1 23 5 = true) := ⟨by decide +kernel⟩
private def C245 : PLift (caseOK 2 4 1 23 6 = true) := ⟨by decide +kernel⟩
private def C246 : PLift (caseOK 2 4 1 23 7 = true) := ⟨by decide +kernel⟩
private def C247 : PLift (caseOK 2 4 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH248 : qsR 2 4 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 2 4 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C240.down
    · exact C241.down
    · exact C242.down
    · exact C243.down
    · exact C244.down
    · exact C245.down
    · exact C246.down
    · exact C247.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 2 4 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS249 : PLift (qsR 2 4 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS250 : PLift (qsR 2 4 1 2025 450 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 2 4 1 = true) := ⟨box_of XB238.down (qs_split 21 1 1451 QS239.down (qs_split 23 1 1450 QH248 (qs_split 25 1000 450 QS249.down QS250.down)))⟩

private def XB251 : PLift (baseB 2 4 2 = true) := ⟨by decide +kernel⟩
private def QS252 : PLift (qsR 2 4 2 21 14 = true) := ⟨by decide +kernel⟩
private def QS253 : PLift (qsR 2 4 2 49 1000 = true) := ⟨by decide +kernel⟩
private def QS254 : PLift (qsR 2 4 2 2049 438 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 2 4 2 = true) := ⟨box_of XB251.down (qs_split 21 14 1438 QS252.down (qs_split 49 1000 438 QS253.down QS254.down))⟩

private def XB255 : PLift (baseB 2 4 3 = true) := ⟨by decide +kernel⟩
private def QS256 : PLift (qsR 2 4 3 21 739 = true) := ⟨by decide +kernel⟩
private def QS257 : PLift (qsR 2 4 3 1499 713 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 2 4 3 = true) := ⟨box_of XB255.down (qs_split 21 739 713 QS256.down QS257.down)⟩

private def XB258 : PLift (baseB 2 4 4 = true) := ⟨by decide +kernel⟩
private def QS259 : PLift (qsR 2 4 4 21 790 = true) := ⟨by decide +kernel⟩
private def QS260 : PLift (qsR 2 4 4 1601 662 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 2 4 4 = true) := ⟨box_of XB258.down (qs_split 21 790 662 QS259.down QS260.down)⟩

private def XB261 : PLift (baseB 2 4 5 = true) := ⟨by decide +kernel⟩
private def QS262 : PLift (qsR 2 4 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS263 : PLift (qsR 2 4 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 2 4 5 = true) := ⟨box_of XB261.down (qs_split 21 1000 452 QS262.down QS263.down)⟩

private def XB264 : PLift (baseB 2 4 6 = true) := ⟨by decide +kernel⟩
private def QS265 : PLift (qsR 2 4 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS266 : PLift (qsR 2 4 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 2 4 6 = true) := ⟨box_of XB264.down (qs_split 21 1000 452 QS265.down QS266.down)⟩

private def XB267 : PLift (baseB 2 5 1 = true) := ⟨by decide +kernel⟩
private def QS268 : PLift (qsR 2 5 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS269 : PLift (qsR 2 5 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 2 5 1 = true) := ⟨box_of XB267.down (qs_split 21 1000 452 QS268.down QS269.down)⟩

private def XB270 : PLift (baseB 2 5 2 = true) := ⟨by decide +kernel⟩
private def QS271 : PLift (qsR 2 5 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS272 : PLift (qsR 2 5 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 2 5 2 = true) := ⟨box_of XB270.down (qs_split 21 1000 452 QS271.down QS272.down)⟩

private def XB273 : PLift (baseB 2 5 3 = true) := ⟨by decide +kernel⟩
private def QS274 : PLift (qsR 2 5 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS275 : PLift (qsR 2 5 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 2 5 3 = true) := ⟨box_of XB273.down (qs_split 21 1000 452 QS274.down QS275.down)⟩

private def XB276 : PLift (baseB 2 5 4 = true) := ⟨by decide +kernel⟩
private def QS277 : PLift (qsR 2 5 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS278 : PLift (qsR 2 5 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 2 5 4 = true) := ⟨box_of XB276.down (qs_split 21 1000 452 QS277.down QS278.down)⟩

private def XB279 : PLift (baseB 2 5 5 = true) := ⟨by decide +kernel⟩
private def QS280 : PLift (qsR 2 5 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS281 : PLift (qsR 2 5 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 2 5 5 = true) := ⟨box_of XB279.down (qs_split 21 1000 452 QS280.down QS281.down)⟩

private def XB282 : PLift (baseB 2 6 1 = true) := ⟨by decide +kernel⟩
private def QS283 : PLift (qsR 2 6 1 21 611 = true) := ⟨by decide +kernel⟩
private def QS284 : PLift (qsR 2 6 1 1243 841 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 2 6 1 = true) := ⟨box_of XB282.down (qs_split 21 611 841 QS283.down QS284.down)⟩

private def XB285 : PLift (baseB 2 6 2 = true) := ⟨by decide +kernel⟩
private def QS286 : PLift (qsR 2 6 2 21 766 = true) := ⟨by decide +kernel⟩
private def QS287 : PLift (qsR 2 6 2 1553 686 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 2 6 2 = true) := ⟨box_of XB285.down (qs_split 21 766 686 QS286.down QS287.down)⟩

private def XB288 : PLift (baseB 2 6 3 = true) := ⟨by decide +kernel⟩
private def QS289 : PLift (qsR 2 6 3 21 930 = true) := ⟨by decide +kernel⟩
private def QS290 : PLift (qsR 2 6 3 1881 522 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 2 6 3 = true) := ⟨box_of XB288.down (qs_split 21 930 522 QS289.down QS290.down)⟩

private def XB291 : PLift (baseB 2 6 4 = true) := ⟨by decide +kernel⟩
private def QS292 : PLift (qsR 2 6 4 21 999 = true) := ⟨by decide +kernel⟩
private def QS293 : PLift (qsR 2 6 4 2019 453 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 2 6 4 = true) := ⟨box_of XB291.down (qs_split 21 999 453 QS292.down QS293.down)⟩

private def XB294 : PLift (baseB 2 7 1 = true) := ⟨by decide +kernel⟩
private def QS295 : PLift (qsR 2 7 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS296 : PLift (qsR 2 7 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 2 7 1 = true) := ⟨box_of XB294.down (qs_split 21 1000 452 QS295.down QS296.down)⟩

private def XB297 : PLift (baseB 2 7 2 = true) := ⟨by decide +kernel⟩
private def QS298 : PLift (qsR 2 7 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS299 : PLift (qsR 2 7 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 2 7 2 = true) := ⟨box_of XB297.down (qs_split 21 1000 452 QS298.down QS299.down)⟩

private def XB300 : PLift (baseB 2 7 3 = true) := ⟨by decide +kernel⟩
private def QS301 : PLift (qsR 2 7 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS302 : PLift (qsR 2 7 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 2 7 3 = true) := ⟨box_of XB300.down (qs_split 21 1000 452 QS301.down QS302.down)⟩

private def XB303 : PLift (baseB 2 8 1 = true) := ⟨by decide +kernel⟩
private def QS304 : PLift (qsR 2 8 1 21 883 = true) := ⟨by decide +kernel⟩
private def QS305 : PLift (qsR 2 8 1 1787 569 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 2 8 1 = true) := ⟨box_of XB303.down (qs_split 21 883 569 QS304.down QS305.down)⟩

private def XB306 : PLift (baseB 2 8 2 = true) := ⟨by decide +kernel⟩
private def QS307 : PLift (qsR 2 8 2 21 997 = true) := ⟨by decide +kernel⟩
private def QS308 : PLift (qsR 2 8 2 2015 455 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 2 8 2 = true) := ⟨box_of XB306.down (qs_split 21 997 455 QS307.down QS308.down)⟩

private def XB309 : PLift (baseB 2 9 1 = true) := ⟨by decide +kernel⟩
private def QS310 : PLift (qsR 2 9 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS311 : PLift (qsR 2 9 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 2 9 1 = true) := ⟨box_of XB309.down (qs_split 21 1000 452 QS310.down QS311.down)⟩

private def XB312 : PLift (baseB 3 1 1 = true) := ⟨by decide +kernel⟩
private def QS313 : PLift (qsR 3 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS314 : PLift (qsR 3 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 3 1 1 = true) := ⟨box_of XB312.down (qs_split 21 1000 452 QS313.down QS314.down)⟩

private def XB315 : PLift (baseB 3 1 2 = true) := ⟨by decide +kernel⟩
private def QS316 : PLift (qsR 3 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS317 : PLift (qsR 3 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB315.down (qs_split 21 1000 452 QS316.down QS317.down)⟩

private def XB318 : PLift (baseB 3 1 3 = true) := ⟨by decide +kernel⟩
private def QS319 : PLift (qsR 3 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS320 : PLift (qsR 3 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 3 1 3 = true) := ⟨box_of XB318.down (qs_split 21 1000 452 QS319.down QS320.down)⟩

private def XB321 : PLift (baseB 3 1 4 = true) := ⟨by decide +kernel⟩
private def QS322 : PLift (qsR 3 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS323 : PLift (qsR 3 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 3 1 4 = true) := ⟨box_of XB321.down (qs_split 21 1000 452 QS322.down QS323.down)⟩

private def XB324 : PLift (baseB 3 1 5 = true) := ⟨by decide +kernel⟩
private def QS325 : PLift (qsR 3 1 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS326 : PLift (qsR 3 1 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 3 1 5 = true) := ⟨box_of XB324.down (qs_split 21 1000 452 QS325.down QS326.down)⟩

private def XB327 : PLift (baseB 3 1 6 = true) := ⟨by decide +kernel⟩
private def QS328 : PLift (qsR 3 1 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS329 : PLift (qsR 3 1 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 3 1 6 = true) := ⟨box_of XB327.down (qs_split 21 1000 452 QS328.down QS329.down)⟩

private def XB330 : PLift (baseB 3 1 7 = true) := ⟨by decide +kernel⟩
private def QS331 : PLift (qsR 3 1 7 21 1000 = true) := ⟨by decide +kernel⟩
private def QS332 : PLift (qsR 3 1 7 2021 452 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 3 1 7 = true) := ⟨box_of XB330.down (qs_split 21 1000 452 QS331.down QS332.down)⟩

private def XB333 : PLift (baseB 3 1 8 = true) := ⟨by decide +kernel⟩
private def QS334 : PLift (qsR 3 1 8 21 1000 = true) := ⟨by decide +kernel⟩
private def QS335 : PLift (qsR 3 1 8 2021 452 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 3 1 8 = true) := ⟨box_of XB333.down (qs_split 21 1000 452 QS334.down QS335.down)⟩

private def XB336 : PLift (baseB 3 2 1 = true) := ⟨by decide +kernel⟩
private def QS337 : PLift (qsR 3 2 1 21 1 = true) := ⟨by decide +kernel⟩
private def T338 : PLift (qloop (gBB 2) 3 99986 53 14706900805821 126489600 67995291 = true) := ⟨by decide +kernel⟩
private def S339 : PLift (segQ (gBB 2) 3 14706900805821 126489600 67995291 11 31 = true) := ⟨by decide +kernel⟩
private def S340 : PLift (segQ (gBB 2) 3 14706900805821 126489600 67995291 3 25 = true) := ⟨by decide +kernel⟩
private lemma O341 : gBB 3 25 14706900805821 126489600 67995291 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 14706900805821 126489600 67995291 3 99997 25 S340.down (qloop_seg (gBB 2) 3 14706900805821 126489600 67995291 11 99986 31 S339.down T338.down))

private def C342 : PLift (caseOK 3 2 1 23 2 = true) := ⟨by decide +kernel⟩
private def C343 : PLift (caseOK 3 2 1 23 3 = true) := ⟨by decide +kernel⟩
private def C344 : PLift (caseOK 3 2 1 23 4 = true) := ⟨by decide +kernel⟩
private def C345 : PLift (caseOK 3 2 1 23 5 = true) := ⟨by decide +kernel⟩
private def C346 : PLift (caseOK 3 2 1 23 6 = true) := ⟨by decide +kernel⟩
private def C347 : PLift (caseOK 3 2 1 23 7 = true) := ⟨by decide +kernel⟩
private def C348 : PLift (caseOK 3 2 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH349 : qsR 3 2 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 2 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O341)
    · exact C342.down
    · exact C343.down
    · exact C344.down
    · exact C345.down
    · exact C346.down
    · exact C347.down
    · exact C348.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 2 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS350 : PLift (qsR 3 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS351 : PLift (qsR 3 2 1 2025 450 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 3 2 1 = true) := ⟨box_of XB336.down (qs_split 21 1 1451 QS337.down (qs_split 23 1 1450 QH349 (qs_split 25 1000 450 QS350.down QS351.down)))⟩

private def XB352 : PLift (baseB 3 2 2 = true) := ⟨by decide +kernel⟩
private def QS353 : PLift (qsR 3 2 2 21 1 = true) := ⟨by decide +kernel⟩
private def T354 : PLift (qloop (gBB 2) 3 99984 57 865111812107 2157350400 1155919947 = true) := ⟨by decide +kernel⟩
private def S355 : PLift (segQ (gBB 2) 3 865111812107 2157350400 1155919947 13 31 = true) := ⟨by decide +kernel⟩
private def S356 : PLift (segQ (gBB 2) 3 865111812107 2157350400 1155919947 3 25 = true) := ⟨by decide +kernel⟩
private lemma O357 : gBB 3 25 865111812107 2157350400 1155919947 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 865111812107 2157350400 1155919947 3 99997 25 S356.down (qloop_seg (gBB 2) 3 865111812107 2157350400 1155919947 13 99984 31 S355.down T354.down))

private def C358 : PLift (caseOK 3 2 2 23 2 = true) := ⟨by decide +kernel⟩
private def C359 : PLift (caseOK 3 2 2 23 3 = true) := ⟨by decide +kernel⟩
private def C360 : PLift (caseOK 3 2 2 23 4 = true) := ⟨by decide +kernel⟩
private def C361 : PLift (caseOK 3 2 2 23 5 = true) := ⟨by decide +kernel⟩
private def C362 : PLift (caseOK 3 2 2 23 6 = true) := ⟨by decide +kernel⟩
private def C363 : PLift (caseOK 3 2 2 23 7 = true) := ⟨by decide +kernel⟩
private def C364 : PLift (caseOK 3 2 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH365 : qsR 3 2 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 2 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O357)
    · exact C358.down
    · exact C359.down
    · exact C360.down
    · exact C361.down
    · exact C362.down
    · exact C363.down
    · exact C364.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 2 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS366 : PLift (qsR 3 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS367 : PLift (qsR 3 2 2 2025 450 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB352.down (qs_split 21 1 1451 QS353.down (qs_split 23 1 1450 QH365 (qs_split 25 1000 450 QS366.down QS367.down)))⟩

private def XB368 : PLift (baseB 3 2 3 = true) := ⟨by decide +kernel⟩
private def QS369 : PLift (qsR 3 2 3 21 350 = true) := ⟨by decide +kernel⟩
private def QS370 : PLift (qsR 3 2 3 721 1000 = true) := ⟨by decide +kernel⟩
private def QS371 : PLift (qsR 3 2 3 2721 102 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 3 2 3 = true) := ⟨box_of XB368.down (qs_split 21 350 1102 QS369.down (qs_split 721 1000 102 QS370.down QS371.down))⟩

private def XB372 : PLift (baseB 3 2 4 = true) := ⟨by decide +kernel⟩
private def QS373 : PLift (qsR 3 2 4 21 382 = true) := ⟨by decide +kernel⟩
private def QS374 : PLift (qsR 3 2 4 785 1000 = true) := ⟨by decide +kernel⟩
private def QS375 : PLift (qsR 3 2 4 2785 70 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 3 2 4 = true) := ⟨box_of XB372.down (qs_split 21 382 1070 QS373.down (qs_split 785 1000 70 QS374.down QS375.down))⟩

private def XB376 : PLift (baseB 3 2 5 = true) := ⟨by decide +kernel⟩
private def QS377 : PLift (qsR 3 2 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS378 : PLift (qsR 3 2 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 3 2 5 = true) := ⟨box_of XB376.down (qs_split 21 1000 452 QS377.down QS378.down)⟩

private def XB379 : PLift (baseB 3 2 6 = true) := ⟨by decide +kernel⟩
private def QS380 : PLift (qsR 3 2 6 21 903 = true) := ⟨by decide +kernel⟩
private def QS381 : PLift (qsR 3 2 6 1827 549 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 3 2 6 = true) := ⟨box_of XB379.down (qs_split 21 903 549 QS380.down QS381.down)⟩

private def XB382 : PLift (baseB 3 2 7 = true) := ⟨by decide +kernel⟩
private def QS383 : PLift (qsR 3 2 7 21 999 = true) := ⟨by decide +kernel⟩
private def QS384 : PLift (qsR 3 2 7 2019 453 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 3 2 7 = true) := ⟨box_of XB382.down (qs_split 21 999 453 QS383.down QS384.down)⟩

private def XB385 : PLift (baseB 3 3 1 = true) := ⟨by decide +kernel⟩
private def QS386 : PLift (qsR 3 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS387 : PLift (qsR 3 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 3 3 1 = true) := ⟨box_of XB385.down (qs_split 21 1000 452 QS386.down QS387.down)⟩

private def XB388 : PLift (baseB 3 3 2 = true) := ⟨by decide +kernel⟩
private def QS389 : PLift (qsR 3 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS390 : PLift (qsR 3 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB388.down (qs_split 21 1000 452 QS389.down QS390.down)⟩

private def XB391 : PLift (baseB 3 3 3 = true) := ⟨by decide +kernel⟩
private def QS392 : PLift (qsR 3 3 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS393 : PLift (qsR 3 3 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 3 3 3 = true) := ⟨box_of XB391.down (qs_split 21 1000 452 QS392.down QS393.down)⟩

private def XB394 : PLift (baseB 3 3 4 = true) := ⟨by decide +kernel⟩
private def QS395 : PLift (qsR 3 3 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS396 : PLift (qsR 3 3 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 3 3 4 = true) := ⟨box_of XB394.down (qs_split 21 1000 452 QS395.down QS396.down)⟩

private def XB397 : PLift (baseB 3 3 5 = true) := ⟨by decide +kernel⟩
private def QS398 : PLift (qsR 3 3 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS399 : PLift (qsR 3 3 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 3 3 5 = true) := ⟨box_of XB397.down (qs_split 21 1000 452 QS398.down QS399.down)⟩

private def XB400 : PLift (baseB 3 3 6 = true) := ⟨by decide +kernel⟩
private def QS401 : PLift (qsR 3 3 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS402 : PLift (qsR 3 3 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 3 3 6 = true) := ⟨box_of XB400.down (qs_split 21 1000 452 QS401.down QS402.down)⟩

private def XB403 : PLift (baseB 3 4 1 = true) := ⟨by decide +kernel⟩
private def QS404 : PLift (qsR 3 4 1 21 1 = true) := ⟨by decide +kernel⟩
private def C405 : PLift (caseOK 3 4 1 23 1 = true) := ⟨by decide +kernel⟩
private def C406 : PLift (caseOK 3 4 1 23 2 = true) := ⟨by decide +kernel⟩
private def C407 : PLift (caseOK 3 4 1 23 3 = true) := ⟨by decide +kernel⟩
private def C408 : PLift (caseOK 3 4 1 23 4 = true) := ⟨by decide +kernel⟩
private def C409 : PLift (caseOK 3 4 1 23 5 = true) := ⟨by decide +kernel⟩
private def C410 : PLift (caseOK 3 4 1 23 6 = true) := ⟨by decide +kernel⟩
private def C411 : PLift (caseOK 3 4 1 23 7 = true) := ⟨by decide +kernel⟩
private def C412 : PLift (caseOK 3 4 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH413 : qsR 3 4 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 1 23 e = true := by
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
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 4 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS414 : PLift (qsR 3 4 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS415 : PLift (qsR 3 4 1 2025 450 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 3 4 1 = true) := ⟨box_of XB403.down (qs_split 21 1 1451 QS404.down (qs_split 23 1 1450 QH413 (qs_split 25 1000 450 QS414.down QS415.down)))⟩

private def XB416 : PLift (baseB 3 4 2 = true) := ⟨by decide +kernel⟩
private def QS417 : PLift (qsR 3 4 2 21 273 = true) := ⟨by decide +kernel⟩
private def QS418 : PLift (qsR 3 4 2 567 1000 = true) := ⟨by decide +kernel⟩
private def QS419 : PLift (qsR 3 4 2 2567 179 = true) := ⟨by decide +kernel⟩
private def X112 : PLift (boxOK 3 4 2 = true) := ⟨box_of XB416.down (qs_split 21 273 1179 QS417.down (qs_split 567 1000 179 QS418.down QS419.down))⟩

private def XB420 : PLift (baseB 3 4 3 = true) := ⟨by decide +kernel⟩
private def QS421 : PLift (qsR 3 4 3 21 830 = true) := ⟨by decide +kernel⟩
private def QS422 : PLift (qsR 3 4 3 1681 622 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 3 4 3 = true) := ⟨box_of XB420.down (qs_split 21 830 622 QS421.down QS422.down)⟩

private def XB423 : PLift (baseB 3 4 4 = true) := ⟨by decide +kernel⟩
private def QS424 : PLift (qsR 3 4 4 21 830 = true) := ⟨by decide +kernel⟩
private def QS425 : PLift (qsR 3 4 4 1681 622 = true) := ⟨by decide +kernel⟩
private def X114 : PLift (boxOK 3 4 4 = true) := ⟨box_of XB423.down (qs_split 21 830 622 QS424.down QS425.down)⟩

private def XB426 : PLift (baseB 3 4 5 = true) := ⟨by decide +kernel⟩
private def QS427 : PLift (qsR 3 4 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS428 : PLift (qsR 3 4 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 3 4 5 = true) := ⟨box_of XB426.down (qs_split 21 1000 452 QS427.down QS428.down)⟩

private def XB429 : PLift (baseB 3 5 1 = true) := ⟨by decide +kernel⟩
private def QS430 : PLift (qsR 3 5 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS431 : PLift (qsR 3 5 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 3 5 1 = true) := ⟨box_of XB429.down (qs_split 21 1000 452 QS430.down QS431.down)⟩

private def XB432 : PLift (baseB 3 5 2 = true) := ⟨by decide +kernel⟩
private def QS433 : PLift (qsR 3 5 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS434 : PLift (qsR 3 5 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 3 5 2 = true) := ⟨box_of XB432.down (qs_split 21 1000 452 QS433.down QS434.down)⟩

private def XB435 : PLift (baseB 3 5 3 = true) := ⟨by decide +kernel⟩
private def QS436 : PLift (qsR 3 5 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS437 : PLift (qsR 3 5 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 3 5 3 = true) := ⟨box_of XB435.down (qs_split 21 1000 452 QS436.down QS437.down)⟩

private def XB438 : PLift (baseB 3 5 4 = true) := ⟨by decide +kernel⟩
private def QS439 : PLift (qsR 3 5 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS440 : PLift (qsR 3 5 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 3 5 4 = true) := ⟨box_of XB438.down (qs_split 21 1000 452 QS439.down QS440.down)⟩

private def XB441 : PLift (baseB 3 6 1 = true) := ⟨by decide +kernel⟩
private def QS442 : PLift (qsR 3 6 1 21 673 = true) := ⟨by decide +kernel⟩
private def QS443 : PLift (qsR 3 6 1 1367 779 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 3 6 1 = true) := ⟨box_of XB441.down (qs_split 21 673 779 QS442.down QS443.down)⟩

private def XB444 : PLift (baseB 3 6 2 = true) := ⟨by decide +kernel⟩
private def QS445 : PLift (qsR 3 6 2 21 798 = true) := ⟨by decide +kernel⟩
private def QS446 : PLift (qsR 3 6 2 1617 654 = true) := ⟨by decide +kernel⟩
private def X121 : PLift (boxOK 3 6 2 = true) := ⟨box_of XB444.down (qs_split 21 798 654 QS445.down QS446.down)⟩

private def XB447 : PLift (baseB 3 6 3 = true) := ⟨by decide +kernel⟩
private def QS448 : PLift (qsR 3 6 3 21 997 = true) := ⟨by decide +kernel⟩
private def QS449 : PLift (qsR 3 6 3 2015 455 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 3 6 3 = true) := ⟨box_of XB447.down (qs_split 21 997 455 QS448.down QS449.down)⟩

private def XB450 : PLift (baseB 3 7 1 = true) := ⟨by decide +kernel⟩
private def QS451 : PLift (qsR 3 7 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS452 : PLift (qsR 3 7 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 3 7 1 = true) := ⟨box_of XB450.down (qs_split 21 1000 452 QS451.down QS452.down)⟩

private def XB453 : PLift (baseB 3 7 2 = true) := ⟨by decide +kernel⟩
private def QS454 : PLift (qsR 3 7 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS455 : PLift (qsR 3 7 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 3 7 2 = true) := ⟨box_of XB453.down (qs_split 21 1000 452 QS454.down QS455.down)⟩

private def XB456 : PLift (baseB 3 8 1 = true) := ⟨by decide +kernel⟩
private def QS457 : PLift (qsR 3 8 1 21 984 = true) := ⟨by decide +kernel⟩
private def QS458 : PLift (qsR 3 8 1 1989 468 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 3 8 1 = true) := ⟨box_of XB456.down (qs_split 21 984 468 QS457.down QS458.down)⟩

private def XB459 : PLift (baseB 4 1 1 = true) := ⟨by decide +kernel⟩
private def QS460 : PLift (qsR 4 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS461 : PLift (qsR 4 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB459.down (qs_split 21 1000 452 QS460.down QS461.down)⟩

private def XB462 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def QS463 : PLift (qsR 4 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS464 : PLift (qsR 4 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB462.down (qs_split 21 1000 452 QS463.down QS464.down)⟩

private def XB465 : PLift (baseB 4 1 3 = true) := ⟨by decide +kernel⟩
private def QS466 : PLift (qsR 4 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS467 : PLift (qsR 4 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB465.down (qs_split 21 1000 452 QS466.down QS467.down)⟩

private def XB468 : PLift (baseB 4 1 4 = true) := ⟨by decide +kernel⟩
private def QS469 : PLift (qsR 4 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS470 : PLift (qsR 4 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 4 1 4 = true) := ⟨box_of XB468.down (qs_split 21 1000 452 QS469.down QS470.down)⟩

private def XB471 : PLift (baseB 4 1 5 = true) := ⟨by decide +kernel⟩
private def QS472 : PLift (qsR 4 1 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS473 : PLift (qsR 4 1 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 4 1 5 = true) := ⟨box_of XB471.down (qs_split 21 1000 452 QS472.down QS473.down)⟩

private def XB474 : PLift (baseB 4 1 6 = true) := ⟨by decide +kernel⟩
private def QS475 : PLift (qsR 4 1 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS476 : PLift (qsR 4 1 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 4 1 6 = true) := ⟨box_of XB474.down (qs_split 21 1000 452 QS475.down QS476.down)⟩

private def XB477 : PLift (baseB 4 1 7 = true) := ⟨by decide +kernel⟩
private def QS478 : PLift (qsR 4 1 7 21 1000 = true) := ⟨by decide +kernel⟩
private def QS479 : PLift (qsR 4 1 7 2021 452 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 4 1 7 = true) := ⟨box_of XB477.down (qs_split 21 1000 452 QS478.down QS479.down)⟩

private def XB480 : PLift (baseB 4 2 1 = true) := ⟨by decide +kernel⟩
private def QS481 : PLift (qsR 4 2 1 21 1 = true) := ⟨by decide +kernel⟩
private def T482 : PLift (qloop (gBB 2) 3 99985 55 2100985829403 885743424 475967037 = true) := ⟨by decide +kernel⟩
private def S483 : PLift (segQ (gBB 2) 3 2100985829403 885743424 475967037 12 31 = true) := ⟨by decide +kernel⟩
private def S484 : PLift (segQ (gBB 2) 3 2100985829403 885743424 475967037 3 25 = true) := ⟨by decide +kernel⟩
private lemma O485 : gBB 3 25 2100985829403 885743424 475967037 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2100985829403 885743424 475967037 3 99997 25 S484.down (qloop_seg (gBB 2) 3 2100985829403 885743424 475967037 12 99985 31 S483.down T482.down))

private def C486 : PLift (caseOK 4 2 1 23 2 = true) := ⟨by decide +kernel⟩
private def C487 : PLift (caseOK 4 2 1 23 3 = true) := ⟨by decide +kernel⟩
private def C488 : PLift (caseOK 4 2 1 23 4 = true) := ⟨by decide +kernel⟩
private def C489 : PLift (caseOK 4 2 1 23 5 = true) := ⟨by decide +kernel⟩
private def C490 : PLift (caseOK 4 2 1 23 6 = true) := ⟨by decide +kernel⟩
private def C491 : PLift (caseOK 4 2 1 23 7 = true) := ⟨by decide +kernel⟩
private def C492 : PLift (caseOK 4 2 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH493 : qsR 4 2 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 2 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O485)
    · exact C486.down
    · exact C487.down
    · exact C488.down
    · exact C489.down
    · exact C490.down
    · exact C491.down
    · exact C492.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 4 2 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS494 : PLift (qsR 4 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS495 : PLift (qsR 4 2 1 2025 450 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 4 2 1 = true) := ⟨box_of XB480.down (qs_split 21 1 1451 QS481.down (qs_split 23 1 1450 QH493 (qs_split 25 1000 450 QS494.down QS495.down)))⟩

private def XB496 : PLift (baseB 4 2 2 = true) := ⟨by decide +kernel⟩
private def QS497 : PLift (qsR 4 2 2 21 1 = true) := ⟨by decide +kernel⟩
private def T498 : PLift (qloop (gBB 2) 3 99984 57 123587401729 15106846176 8091439629 = true) := ⟨by decide +kernel⟩
private def S499 : PLift (segQ (gBB 2) 3 123587401729 15106846176 8091439629 10 37 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 2) 3 123587401729 15106846176 8091439629 6 25 = true) := ⟨by decide +kernel⟩
private lemma O501 : gBB 3 25 123587401729 15106846176 8091439629 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 123587401729 15106846176 8091439629 6 99994 25 S500.down (qloop_seg (gBB 2) 3 123587401729 15106846176 8091439629 10 99984 37 S499.down T498.down))

private def C502 : PLift (caseOK 4 2 2 23 2 = true) := ⟨by decide +kernel⟩
private def C503 : PLift (caseOK 4 2 2 23 3 = true) := ⟨by decide +kernel⟩
private def C504 : PLift (caseOK 4 2 2 23 4 = true) := ⟨by decide +kernel⟩
private def C505 : PLift (caseOK 4 2 2 23 5 = true) := ⟨by decide +kernel⟩
private def C506 : PLift (caseOK 4 2 2 23 6 = true) := ⟨by decide +kernel⟩
private def C507 : PLift (caseOK 4 2 2 23 7 = true) := ⟨by decide +kernel⟩
private def C508 : PLift (caseOK 4 2 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH509 : qsR 4 2 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 4 2 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O501)
    · exact C502.down
    · exact C503.down
    · exact C504.down
    · exact C505.down
    · exact C506.down
    · exact C507.down
    · exact C508.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 4 2 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS510 : PLift (qsR 4 2 2 25 1000 = true) := ⟨by decide +kernel⟩
private def QS511 : PLift (qsR 4 2 2 2025 450 = true) := ⟨by decide +kernel⟩
private def X134 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB496.down (qs_split 21 1 1451 QS497.down (qs_split 23 1 1450 QH509 (qs_split 25 1000 450 QS510.down QS511.down)))⟩

private def XB512 : PLift (baseB 4 2 3 = true) := ⟨by decide +kernel⟩
private def QS513 : PLift (qsR 4 2 3 21 589 = true) := ⟨by decide +kernel⟩
private def QS514 : PLift (qsR 4 2 3 1199 863 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 4 2 3 = true) := ⟨box_of XB512.down (qs_split 21 589 863 QS513.down QS514.down)⟩

private def XB515 : PLift (baseB 4 2 4 = true) := ⟨by decide +kernel⟩
private def QS516 : PLift (qsR 4 2 4 21 607 = true) := ⟨by decide +kernel⟩
private def QS517 : PLift (qsR 4 2 4 1235 845 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 4 2 4 = true) := ⟨box_of XB515.down (qs_split 21 607 845 QS516.down QS517.down)⟩

private def XB518 : PLift (baseB 4 2 5 = true) := ⟨by decide +kernel⟩
private def QS519 : PLift (qsR 4 2 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS520 : PLift (qsR 4 2 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 4 2 5 = true) := ⟨box_of XB518.down (qs_split 21 1000 452 QS519.down QS520.down)⟩

private def XB521 : PLift (baseB 4 2 6 = true) := ⟨by decide +kernel⟩
private def QS522 : PLift (qsR 4 2 6 21 996 = true) := ⟨by decide +kernel⟩
private def QS523 : PLift (qsR 4 2 6 2013 456 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 4 2 6 = true) := ⟨box_of XB521.down (qs_split 21 996 456 QS522.down QS523.down)⟩

private def XB524 : PLift (baseB 4 3 1 = true) := ⟨by decide +kernel⟩
private def QS525 : PLift (qsR 4 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS526 : PLift (qsR 4 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB524.down (qs_split 21 1000 452 QS525.down QS526.down)⟩

private def XB527 : PLift (baseB 4 3 2 = true) := ⟨by decide +kernel⟩
private def QS528 : PLift (qsR 4 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS529 : PLift (qsR 4 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X140 : PLift (boxOK 4 3 2 = true) := ⟨box_of XB527.down (qs_split 21 1000 452 QS528.down QS529.down)⟩

private def XB530 : PLift (baseB 4 3 3 = true) := ⟨by decide +kernel⟩
private def QS531 : PLift (qsR 4 3 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS532 : PLift (qsR 4 3 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 4 3 3 = true) := ⟨box_of XB530.down (qs_split 21 1000 452 QS531.down QS532.down)⟩

private def XB533 : PLift (baseB 4 3 4 = true) := ⟨by decide +kernel⟩
private def QS534 : PLift (qsR 4 3 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS535 : PLift (qsR 4 3 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 4 3 4 = true) := ⟨box_of XB533.down (qs_split 21 1000 452 QS534.down QS535.down)⟩

private def XB536 : PLift (baseB 4 3 5 = true) := ⟨by decide +kernel⟩
private def QS537 : PLift (qsR 4 3 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS538 : PLift (qsR 4 3 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 4 3 5 = true) := ⟨box_of XB536.down (qs_split 21 1000 452 QS537.down QS538.down)⟩

private def XB539 : PLift (baseB 4 4 1 = true) := ⟨by decide +kernel⟩
private def QS540 : PLift (qsR 4 4 1 21 271 = true) := ⟨by decide +kernel⟩
private def QS541 : PLift (qsR 4 4 1 563 1000 = true) := ⟨by decide +kernel⟩
private def QS542 : PLift (qsR 4 4 1 2563 181 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 4 4 1 = true) := ⟨box_of XB539.down (qs_split 21 271 1181 QS540.down (qs_split 563 1000 181 QS541.down QS542.down))⟩

private def XB543 : PLift (baseB 4 4 2 = true) := ⟨by decide +kernel⟩
private def QS544 : PLift (qsR 4 4 2 21 488 = true) := ⟨by decide +kernel⟩
private def QS545 : PLift (qsR 4 4 2 997 964 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 4 4 2 = true) := ⟨box_of XB543.down (qs_split 21 488 964 QS544.down QS545.down)⟩

private def XB546 : PLift (baseB 4 4 3 = true) := ⟨by decide +kernel⟩
private def QS547 : PLift (qsR 4 4 3 21 883 = true) := ⟨by decide +kernel⟩
private def QS548 : PLift (qsR 4 4 3 1787 569 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 4 4 3 = true) := ⟨box_of XB546.down (qs_split 21 883 569 QS547.down QS548.down)⟩

private def XB549 : PLift (baseB 4 4 4 = true) := ⟨by decide +kernel⟩
private def QS550 : PLift (qsR 4 4 4 21 988 = true) := ⟨by decide +kernel⟩
private def QS551 : PLift (qsR 4 4 4 1997 464 = true) := ⟨by decide +kernel⟩
private def X147 : PLift (boxOK 4 4 4 = true) := ⟨box_of XB549.down (qs_split 21 988 464 QS550.down QS551.down)⟩

private def XB552 : PLift (baseB 4 5 1 = true) := ⟨by decide +kernel⟩
private def QS553 : PLift (qsR 4 5 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS554 : PLift (qsR 4 5 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X148 : PLift (boxOK 4 5 1 = true) := ⟨box_of XB552.down (qs_split 21 1000 452 QS553.down QS554.down)⟩

private def XB555 : PLift (baseB 4 5 2 = true) := ⟨by decide +kernel⟩
private def QS556 : PLift (qsR 4 5 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS557 : PLift (qsR 4 5 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 4 5 2 = true) := ⟨box_of XB555.down (qs_split 21 1000 452 QS556.down QS557.down)⟩

private def XB558 : PLift (baseB 4 5 3 = true) := ⟨by decide +kernel⟩
private def QS559 : PLift (qsR 4 5 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS560 : PLift (qsR 4 5 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X150 : PLift (boxOK 4 5 3 = true) := ⟨box_of XB558.down (qs_split 21 1000 452 QS559.down QS560.down)⟩

private def XB561 : PLift (baseB 4 6 1 = true) := ⟨by decide +kernel⟩
private def QS562 : PLift (qsR 4 6 1 21 820 = true) := ⟨by decide +kernel⟩
private def QS563 : PLift (qsR 4 6 1 1661 632 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 4 6 1 = true) := ⟨box_of XB561.down (qs_split 21 820 632 QS562.down QS563.down)⟩

private def XB564 : PLift (baseB 4 6 2 = true) := ⟨by decide +kernel⟩
private def QS565 : PLift (qsR 4 6 2 21 973 = true) := ⟨by decide +kernel⟩
private def QS566 : PLift (qsR 4 6 2 1967 479 = true) := ⟨by decide +kernel⟩
private def X152 : PLift (boxOK 4 6 2 = true) := ⟨box_of XB564.down (qs_split 21 973 479 QS565.down QS566.down)⟩

private def XB567 : PLift (baseB 4 7 1 = true) := ⟨by decide +kernel⟩
private def QS568 : PLift (qsR 4 7 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS569 : PLift (qsR 4 7 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X153 : PLift (boxOK 4 7 1 = true) := ⟨box_of XB567.down (qs_split 21 1000 452 QS568.down QS569.down)⟩

private def XB570 : PLift (baseB 4 8 1 = true) := ⟨by decide +kernel⟩
private def QS571 : PLift (qsR 4 8 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS572 : PLift (qsR 4 8 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 4 8 1 = true) := ⟨box_of XB570.down (qs_split 21 1000 452 QS571.down QS572.down)⟩

private def XB573 : PLift (baseB 5 1 1 = true) := ⟨by decide +kernel⟩
private def QS574 : PLift (qsR 5 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS575 : PLift (qsR 5 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 5 1 1 = true) := ⟨box_of XB573.down (qs_split 21 1000 452 QS574.down QS575.down)⟩

private def XB576 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS577 : PLift (qsR 5 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS578 : PLift (qsR 5 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB576.down (qs_split 21 1000 452 QS577.down QS578.down)⟩

private def XB579 : PLift (baseB 5 1 3 = true) := ⟨by decide +kernel⟩
private def QS580 : PLift (qsR 5 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS581 : PLift (qsR 5 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X157 : PLift (boxOK 5 1 3 = true) := ⟨box_of XB579.down (qs_split 21 1000 452 QS580.down QS581.down)⟩

private def XB582 : PLift (baseB 5 1 4 = true) := ⟨by decide +kernel⟩
private def QS583 : PLift (qsR 5 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS584 : PLift (qsR 5 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X158 : PLift (boxOK 5 1 4 = true) := ⟨box_of XB582.down (qs_split 21 1000 452 QS583.down QS584.down)⟩

private def XB585 : PLift (baseB 5 1 5 = true) := ⟨by decide +kernel⟩
private def QS586 : PLift (qsR 5 1 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS587 : PLift (qsR 5 1 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 5 1 5 = true) := ⟨box_of XB585.down (qs_split 21 1000 452 QS586.down QS587.down)⟩

private def XB588 : PLift (baseB 5 1 6 = true) := ⟨by decide +kernel⟩
private def QS589 : PLift (qsR 5 1 6 21 1000 = true) := ⟨by decide +kernel⟩
private def QS590 : PLift (qsR 5 1 6 2021 452 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 5 1 6 = true) := ⟨box_of XB588.down (qs_split 21 1000 452 QS589.down QS590.down)⟩

private def XB591 : PLift (baseB 5 2 1 = true) := ⟨by decide +kernel⟩
private def QS592 : PLift (qsR 5 2 1 21 1 = true) := ⟨by decide +kernel⟩
private def C593 : PLift (caseOK 5 2 1 23 1 = true) := ⟨by decide +kernel⟩
private def C594 : PLift (caseOK 5 2 1 23 2 = true) := ⟨by decide +kernel⟩
private def C595 : PLift (caseOK 5 2 1 23 3 = true) := ⟨by decide +kernel⟩
private def C596 : PLift (caseOK 5 2 1 23 4 = true) := ⟨by decide +kernel⟩
private def C597 : PLift (caseOK 5 2 1 23 5 = true) := ⟨by decide +kernel⟩
private def C598 : PLift (caseOK 5 2 1 23 6 = true) := ⟨by decide +kernel⟩
private def C599 : PLift (caseOK 5 2 1 23 7 = true) := ⟨by decide +kernel⟩
private def C600 : PLift (caseOK 5 2 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH601 : qsR 5 2 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 5 2 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C593.down
    · exact C594.down
    · exact C595.down
    · exact C596.down
    · exact C597.down
    · exact C598.down
    · exact C599.down
    · exact C600.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 5 2 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS602 : PLift (qsR 5 2 1 25 1000 = true) := ⟨by decide +kernel⟩
private def QS603 : PLift (qsR 5 2 1 2025 450 = true) := ⟨by decide +kernel⟩
private def X161 : PLift (boxOK 5 2 1 = true) := ⟨box_of XB591.down (qs_split 21 1 1451 QS592.down (qs_split 23 1 1450 QH601 (qs_split 25 1000 450 QS602.down QS603.down)))⟩

private def XB604 : PLift (baseB 5 2 2 = true) := ⟨by decide +kernel⟩
private def QS605 : PLift (qsR 5 2 2 21 214 = true) := ⟨by decide +kernel⟩
private def QS606 : PLift (qsR 5 2 2 449 1000 = true) := ⟨by decide +kernel⟩
private def QS607 : PLift (qsR 5 2 2 2449 238 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 5 2 2 = true) := ⟨box_of XB604.down (qs_split 21 214 1238 QS605.down (qs_split 449 1000 238 QS606.down QS607.down))⟩

private def XB608 : PLift (baseB 5 2 3 = true) := ⟨by decide +kernel⟩
private def QS609 : PLift (qsR 5 2 3 21 792 = true) := ⟨by decide +kernel⟩
private def QS610 : PLift (qsR 5 2 3 1605 660 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 5 2 3 = true) := ⟨box_of XB608.down (qs_split 21 792 660 QS609.down QS610.down)⟩

private def XB611 : PLift (baseB 5 2 4 = true) := ⟨by decide +kernel⟩
private def QS612 : PLift (qsR 5 2 4 21 827 = true) := ⟨by decide +kernel⟩
private def QS613 : PLift (qsR 5 2 4 1675 625 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 5 2 4 = true) := ⟨box_of XB611.down (qs_split 21 827 625 QS612.down QS613.down)⟩

private def XB614 : PLift (baseB 5 2 5 = true) := ⟨by decide +kernel⟩
private def QS615 : PLift (qsR 5 2 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS616 : PLift (qsR 5 2 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 5 2 5 = true) := ⟨box_of XB614.down (qs_split 21 1000 452 QS615.down QS616.down)⟩

private def XB617 : PLift (baseB 5 3 1 = true) := ⟨by decide +kernel⟩
private def QS618 : PLift (qsR 5 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS619 : PLift (qsR 5 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 5 3 1 = true) := ⟨box_of XB617.down (qs_split 21 1000 452 QS618.down QS619.down)⟩

private def XB620 : PLift (baseB 5 3 2 = true) := ⟨by decide +kernel⟩
private def QS621 : PLift (qsR 5 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS622 : PLift (qsR 5 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 5 3 2 = true) := ⟨box_of XB620.down (qs_split 21 1000 452 QS621.down QS622.down)⟩

private def XB623 : PLift (baseB 5 3 3 = true) := ⟨by decide +kernel⟩
private def QS624 : PLift (qsR 5 3 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS625 : PLift (qsR 5 3 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 5 3 3 = true) := ⟨box_of XB623.down (qs_split 21 1000 452 QS624.down QS625.down)⟩

private def XB626 : PLift (baseB 5 3 4 = true) := ⟨by decide +kernel⟩
private def QS627 : PLift (qsR 5 3 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS628 : PLift (qsR 5 3 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 5 3 4 = true) := ⟨box_of XB626.down (qs_split 21 1000 452 QS627.down QS628.down)⟩

private def XB629 : PLift (baseB 5 4 1 = true) := ⟨by decide +kernel⟩
private def QS630 : PLift (qsR 5 4 1 21 660 = true) := ⟨by decide +kernel⟩
private def QS631 : PLift (qsR 5 4 1 1341 792 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 5 4 1 = true) := ⟨box_of XB629.down (qs_split 21 660 792 QS630.down QS631.down)⟩

private def XB632 : PLift (baseB 5 4 2 = true) := ⟨by decide +kernel⟩
private def QS633 : PLift (qsR 5 4 2 21 795 = true) := ⟨by decide +kernel⟩
private def QS634 : PLift (qsR 5 4 2 1611 657 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 5 4 2 = true) := ⟨box_of XB632.down (qs_split 21 795 657 QS633.down QS634.down)⟩

private def XB635 : PLift (baseB 5 4 3 = true) := ⟨by decide +kernel⟩
private def QS636 : PLift (qsR 5 4 3 21 981 = true) := ⟨by decide +kernel⟩
private def QS637 : PLift (qsR 5 4 3 1983 471 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 5 4 3 = true) := ⟨box_of XB635.down (qs_split 21 981 471 QS636.down QS637.down)⟩

private def XB638 : PLift (baseB 5 5 1 = true) := ⟨by decide +kernel⟩
private def QS639 : PLift (qsR 5 5 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS640 : PLift (qsR 5 5 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 5 5 1 = true) := ⟨box_of XB638.down (qs_split 21 1000 452 QS639.down QS640.down)⟩

private def XB641 : PLift (baseB 5 5 2 = true) := ⟨by decide +kernel⟩
private def QS642 : PLift (qsR 5 5 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS643 : PLift (qsR 5 5 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 5 5 2 = true) := ⟨box_of XB641.down (qs_split 21 1000 452 QS642.down QS643.down)⟩

private def XB644 : PLift (baseB 5 5 3 = true) := ⟨by decide +kernel⟩
private def QS645 : PLift (qsR 5 5 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS646 : PLift (qsR 5 5 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 5 5 3 = true) := ⟨box_of XB644.down (qs_split 21 1000 452 QS645.down QS646.down)⟩

private def XB647 : PLift (baseB 5 6 1 = true) := ⟨by decide +kernel⟩
private def QS648 : PLift (qsR 5 6 1 21 923 = true) := ⟨by decide +kernel⟩
private def QS649 : PLift (qsR 5 6 1 1867 529 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 5 6 1 = true) := ⟨box_of XB647.down (qs_split 21 923 529 QS648.down QS649.down)⟩

private def XB650 : PLift (baseB 5 6 2 = true) := ⟨by decide +kernel⟩
private def QS651 : PLift (qsR 5 6 2 21 999 = true) := ⟨by decide +kernel⟩
private def QS652 : PLift (qsR 5 6 2 2019 453 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 5 6 2 = true) := ⟨box_of XB650.down (qs_split 21 999 453 QS651.down QS652.down)⟩

private def XB653 : PLift (baseB 5 7 1 = true) := ⟨by decide +kernel⟩
private def QS654 : PLift (qsR 5 7 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS655 : PLift (qsR 5 7 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X178 : PLift (boxOK 5 7 1 = true) := ⟨box_of XB653.down (qs_split 21 1000 452 QS654.down QS655.down)⟩

private def XB656 : PLift (baseB 6 1 1 = true) := ⟨by decide +kernel⟩
private def QS657 : PLift (qsR 6 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS658 : PLift (qsR 6 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X179 : PLift (boxOK 6 1 1 = true) := ⟨box_of XB656.down (qs_split 21 1000 452 QS657.down QS658.down)⟩

private def XB659 : PLift (baseB 6 1 2 = true) := ⟨by decide +kernel⟩
private def QS660 : PLift (qsR 6 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS661 : PLift (qsR 6 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X180 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB659.down (qs_split 21 1000 452 QS660.down QS661.down)⟩

private def XB662 : PLift (baseB 6 1 3 = true) := ⟨by decide +kernel⟩
private def QS663 : PLift (qsR 6 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS664 : PLift (qsR 6 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 6 1 3 = true) := ⟨box_of XB662.down (qs_split 21 1000 452 QS663.down QS664.down)⟩

private def XB665 : PLift (baseB 6 1 4 = true) := ⟨by decide +kernel⟩
private def QS666 : PLift (qsR 6 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS667 : PLift (qsR 6 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 6 1 4 = true) := ⟨box_of XB665.down (qs_split 21 1000 452 QS666.down QS667.down)⟩

private def XB668 : PLift (baseB 6 1 5 = true) := ⟨by decide +kernel⟩
private def QS669 : PLift (qsR 6 1 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS670 : PLift (qsR 6 1 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X183 : PLift (boxOK 6 1 5 = true) := ⟨box_of XB668.down (qs_split 21 1000 452 QS669.down QS670.down)⟩

private def XB671 : PLift (baseB 6 2 1 = true) := ⟨by decide +kernel⟩
private def QS672 : PLift (qsR 6 2 1 21 528 = true) := ⟨by decide +kernel⟩
private def QS673 : PLift (qsR 6 2 1 1077 924 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB671.down (qs_split 21 528 924 QS672.down QS673.down)⟩

private def XB674 : PLift (baseB 6 2 2 = true) := ⟨by decide +kernel⟩
private def QS675 : PLift (qsR 6 2 2 21 669 = true) := ⟨by decide +kernel⟩
private def QS676 : PLift (qsR 6 2 2 1359 783 = true) := ⟨by decide +kernel⟩
private def X185 : PLift (boxOK 6 2 2 = true) := ⟨box_of XB674.down (qs_split 21 669 783 QS675.down QS676.down)⟩

private def XB677 : PLift (baseB 6 2 3 = true) := ⟨by decide +kernel⟩
private def QS678 : PLift (qsR 6 2 3 21 875 = true) := ⟨by decide +kernel⟩
private def QS679 : PLift (qsR 6 2 3 1771 577 = true) := ⟨by decide +kernel⟩
private def X186 : PLift (boxOK 6 2 3 = true) := ⟨box_of XB677.down (qs_split 21 875 577 QS678.down QS679.down)⟩

private def XB680 : PLift (baseB 6 2 4 = true) := ⟨by decide +kernel⟩
private def QS681 : PLift (qsR 6 2 4 21 955 = true) := ⟨by decide +kernel⟩
private def QS682 : PLift (qsR 6 2 4 1931 497 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 6 2 4 = true) := ⟨box_of XB680.down (qs_split 21 955 497 QS681.down QS682.down)⟩

private def XB683 : PLift (baseB 6 2 5 = true) := ⟨by decide +kernel⟩
private def QS684 : PLift (qsR 6 2 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS685 : PLift (qsR 6 2 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 6 2 5 = true) := ⟨box_of XB683.down (qs_split 21 1000 452 QS684.down QS685.down)⟩

private def XB686 : PLift (baseB 6 3 1 = true) := ⟨by decide +kernel⟩
private def QS687 : PLift (qsR 6 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS688 : PLift (qsR 6 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X189 : PLift (boxOK 6 3 1 = true) := ⟨box_of XB686.down (qs_split 21 1000 452 QS687.down QS688.down)⟩

private def XB689 : PLift (baseB 6 3 2 = true) := ⟨by decide +kernel⟩
private def QS690 : PLift (qsR 6 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS691 : PLift (qsR 6 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 6 3 2 = true) := ⟨box_of XB689.down (qs_split 21 1000 452 QS690.down QS691.down)⟩

private def XB692 : PLift (baseB 6 3 3 = true) := ⟨by decide +kernel⟩
private def QS693 : PLift (qsR 6 3 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS694 : PLift (qsR 6 3 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 6 3 3 = true) := ⟨box_of XB692.down (qs_split 21 1000 452 QS693.down QS694.down)⟩

private def XB695 : PLift (baseB 6 3 4 = true) := ⟨by decide +kernel⟩
private def QS696 : PLift (qsR 6 3 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS697 : PLift (qsR 6 3 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X192 : PLift (boxOK 6 3 4 = true) := ⟨box_of XB695.down (qs_split 21 1000 452 QS696.down QS697.down)⟩

private def XB698 : PLift (baseB 6 4 1 = true) := ⟨by decide +kernel⟩
private def QS699 : PLift (qsR 6 4 1 21 875 = true) := ⟨by decide +kernel⟩
private def QS700 : PLift (qsR 6 4 1 1771 577 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 6 4 1 = true) := ⟨box_of XB698.down (qs_split 21 875 577 QS699.down QS700.down)⟩

private def XB701 : PLift (baseB 6 4 2 = true) := ⟨by decide +kernel⟩
private def QS702 : PLift (qsR 6 4 2 21 910 = true) := ⟨by decide +kernel⟩
private def QS703 : PLift (qsR 6 4 2 1841 542 = true) := ⟨by decide +kernel⟩
private def X194 : PLift (boxOK 6 4 2 = true) := ⟨box_of XB701.down (qs_split 21 910 542 QS702.down QS703.down)⟩

private def XB704 : PLift (baseB 6 4 3 = true) := ⟨by decide +kernel⟩
private def QS705 : PLift (qsR 6 4 3 21 999 = true) := ⟨by decide +kernel⟩
private def QS706 : PLift (qsR 6 4 3 2019 453 = true) := ⟨by decide +kernel⟩
private def X195 : PLift (boxOK 6 4 3 = true) := ⟨box_of XB704.down (qs_split 21 999 453 QS705.down QS706.down)⟩

private def XB707 : PLift (baseB 6 5 1 = true) := ⟨by decide +kernel⟩
private def QS708 : PLift (qsR 6 5 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS709 : PLift (qsR 6 5 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X196 : PLift (boxOK 6 5 1 = true) := ⟨box_of XB707.down (qs_split 21 1000 452 QS708.down QS709.down)⟩

private def XB710 : PLift (baseB 6 5 2 = true) := ⟨by decide +kernel⟩
private def QS711 : PLift (qsR 6 5 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS712 : PLift (qsR 6 5 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X197 : PLift (boxOK 6 5 2 = true) := ⟨box_of XB710.down (qs_split 21 1000 452 QS711.down QS712.down)⟩

private def XB713 : PLift (baseB 6 6 1 = true) := ⟨by decide +kernel⟩
private def QS714 : PLift (qsR 6 6 1 21 998 = true) := ⟨by decide +kernel⟩
private def QS715 : PLift (qsR 6 6 1 2017 454 = true) := ⟨by decide +kernel⟩
private def X198 : PLift (boxOK 6 6 1 = true) := ⟨box_of XB713.down (qs_split 21 998 454 QS714.down QS715.down)⟩

private def XB716 : PLift (baseB 7 1 1 = true) := ⟨by decide +kernel⟩
private def QS717 : PLift (qsR 7 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS718 : PLift (qsR 7 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X199 : PLift (boxOK 7 1 1 = true) := ⟨box_of XB716.down (qs_split 21 1000 452 QS717.down QS718.down)⟩

private def XB719 : PLift (baseB 7 1 2 = true) := ⟨by decide +kernel⟩
private def QS720 : PLift (qsR 7 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS721 : PLift (qsR 7 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 7 1 2 = true) := ⟨box_of XB719.down (qs_split 21 1000 452 QS720.down QS721.down)⟩

private def XB722 : PLift (baseB 7 1 3 = true) := ⟨by decide +kernel⟩
private def QS723 : PLift (qsR 7 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS724 : PLift (qsR 7 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 7 1 3 = true) := ⟨box_of XB722.down (qs_split 21 1000 452 QS723.down QS724.down)⟩

private def XB725 : PLift (baseB 7 1 4 = true) := ⟨by decide +kernel⟩
private def QS726 : PLift (qsR 7 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS727 : PLift (qsR 7 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X202 : PLift (boxOK 7 1 4 = true) := ⟨box_of XB725.down (qs_split 21 1000 452 QS726.down QS727.down)⟩

private def XB728 : PLift (baseB 7 1 5 = true) := ⟨by decide +kernel⟩
private def QS729 : PLift (qsR 7 1 5 21 1000 = true) := ⟨by decide +kernel⟩
private def QS730 : PLift (qsR 7 1 5 2021 452 = true) := ⟨by decide +kernel⟩
private def X203 : PLift (boxOK 7 1 5 = true) := ⟨box_of XB728.down (qs_split 21 1000 452 QS729.down QS730.down)⟩

private def XB731 : PLift (baseB 7 2 1 = true) := ⟨by decide +kernel⟩
private def QS732 : PLift (qsR 7 2 1 21 445 = true) := ⟨by decide +kernel⟩
private def QS733 : PLift (qsR 7 2 1 911 1000 = true) := ⟨by decide +kernel⟩
private def QS734 : PLift (qsR 7 2 1 2911 7 = true) := ⟨by decide +kernel⟩
private def X204 : PLift (boxOK 7 2 1 = true) := ⟨box_of XB731.down (qs_split 21 445 1007 QS732.down (qs_split 911 1000 7 QS733.down QS734.down))⟩

private def XB735 : PLift (baseB 7 2 2 = true) := ⟨by decide +kernel⟩
private def QS736 : PLift (qsR 7 2 2 21 642 = true) := ⟨by decide +kernel⟩
private def QS737 : PLift (qsR 7 2 2 1305 810 = true) := ⟨by decide +kernel⟩
private def X205 : PLift (boxOK 7 2 2 = true) := ⟨box_of XB735.down (qs_split 21 642 810 QS736.down QS737.down)⟩

private def XB738 : PLift (baseB 7 2 3 = true) := ⟨by decide +kernel⟩
private def QS739 : PLift (qsR 7 2 3 21 901 = true) := ⟨by decide +kernel⟩
private def QS740 : PLift (qsR 7 2 3 1823 551 = true) := ⟨by decide +kernel⟩
private def X206 : PLift (boxOK 7 2 3 = true) := ⟨box_of XB738.down (qs_split 21 901 551 QS739.down QS740.down)⟩

private def XB741 : PLift (baseB 7 2 4 = true) := ⟨by decide +kernel⟩
private def QS742 : PLift (qsR 7 2 4 21 997 = true) := ⟨by decide +kernel⟩
private def QS743 : PLift (qsR 7 2 4 2015 455 = true) := ⟨by decide +kernel⟩
private def X207 : PLift (boxOK 7 2 4 = true) := ⟨box_of XB741.down (qs_split 21 997 455 QS742.down QS743.down)⟩

private def XB744 : PLift (baseB 7 3 1 = true) := ⟨by decide +kernel⟩
private def QS745 : PLift (qsR 7 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS746 : PLift (qsR 7 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X208 : PLift (boxOK 7 3 1 = true) := ⟨box_of XB744.down (qs_split 21 1000 452 QS745.down QS746.down)⟩

private def XB747 : PLift (baseB 7 3 2 = true) := ⟨by decide +kernel⟩
private def QS748 : PLift (qsR 7 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS749 : PLift (qsR 7 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X209 : PLift (boxOK 7 3 2 = true) := ⟨box_of XB747.down (qs_split 21 1000 452 QS748.down QS749.down)⟩

private def XB750 : PLift (baseB 7 3 3 = true) := ⟨by decide +kernel⟩
private def QS751 : PLift (qsR 7 3 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS752 : PLift (qsR 7 3 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X210 : PLift (boxOK 7 3 3 = true) := ⟨box_of XB750.down (qs_split 21 1000 452 QS751.down QS752.down)⟩

private def XB753 : PLift (baseB 7 4 1 = true) := ⟨by decide +kernel⟩
private def QS754 : PLift (qsR 7 4 1 21 835 = true) := ⟨by decide +kernel⟩
private def QS755 : PLift (qsR 7 4 1 1691 617 = true) := ⟨by decide +kernel⟩
private def X211 : PLift (boxOK 7 4 1 = true) := ⟨box_of XB753.down (qs_split 21 835 617 QS754.down QS755.down)⟩

private def XB756 : PLift (baseB 7 4 2 = true) := ⟨by decide +kernel⟩
private def QS757 : PLift (qsR 7 4 2 21 991 = true) := ⟨by decide +kernel⟩
private def QS758 : PLift (qsR 7 4 2 2003 461 = true) := ⟨by decide +kernel⟩
private def X212 : PLift (boxOK 7 4 2 = true) := ⟨box_of XB756.down (qs_split 21 991 461 QS757.down QS758.down)⟩

private def XB759 : PLift (baseB 7 5 1 = true) := ⟨by decide +kernel⟩
private def QS760 : PLift (qsR 7 5 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS761 : PLift (qsR 7 5 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X213 : PLift (boxOK 7 5 1 = true) := ⟨box_of XB759.down (qs_split 21 1000 452 QS760.down QS761.down)⟩

private def XB762 : PLift (baseB 8 1 1 = true) := ⟨by decide +kernel⟩
private def QS763 : PLift (qsR 8 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS764 : PLift (qsR 8 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X214 : PLift (boxOK 8 1 1 = true) := ⟨box_of XB762.down (qs_split 21 1000 452 QS763.down QS764.down)⟩

private def XB765 : PLift (baseB 8 1 2 = true) := ⟨by decide +kernel⟩
private def QS766 : PLift (qsR 8 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS767 : PLift (qsR 8 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X215 : PLift (boxOK 8 1 2 = true) := ⟨box_of XB765.down (qs_split 21 1000 452 QS766.down QS767.down)⟩

private def XB768 : PLift (baseB 8 1 3 = true) := ⟨by decide +kernel⟩
private def QS769 : PLift (qsR 8 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS770 : PLift (qsR 8 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X216 : PLift (boxOK 8 1 3 = true) := ⟨box_of XB768.down (qs_split 21 1000 452 QS769.down QS770.down)⟩

private def XB771 : PLift (baseB 8 1 4 = true) := ⟨by decide +kernel⟩
private def QS772 : PLift (qsR 8 1 4 21 1000 = true) := ⟨by decide +kernel⟩
private def QS773 : PLift (qsR 8 1 4 2021 452 = true) := ⟨by decide +kernel⟩
private def X217 : PLift (boxOK 8 1 4 = true) := ⟨box_of XB771.down (qs_split 21 1000 452 QS772.down QS773.down)⟩

private def XB774 : PLift (baseB 8 2 1 = true) := ⟨by decide +kernel⟩
private def QS775 : PLift (qsR 8 2 1 21 711 = true) := ⟨by decide +kernel⟩
private def QS776 : PLift (qsR 8 2 1 1443 741 = true) := ⟨by decide +kernel⟩
private def X218 : PLift (boxOK 8 2 1 = true) := ⟨box_of XB774.down (qs_split 21 711 741 QS775.down QS776.down)⟩

private def XB777 : PLift (baseB 8 2 2 = true) := ⟨by decide +kernel⟩
private def QS778 : PLift (qsR 8 2 2 21 854 = true) := ⟨by decide +kernel⟩
private def QS779 : PLift (qsR 8 2 2 1729 598 = true) := ⟨by decide +kernel⟩
private def X219 : PLift (boxOK 8 2 2 = true) := ⟨box_of XB777.down (qs_split 21 854 598 QS778.down QS779.down)⟩

private def XB780 : PLift (baseB 8 2 3 = true) := ⟨by decide +kernel⟩
private def QS781 : PLift (qsR 8 2 3 21 995 = true) := ⟨by decide +kernel⟩
private def QS782 : PLift (qsR 8 2 3 2011 457 = true) := ⟨by decide +kernel⟩
private def X220 : PLift (boxOK 8 2 3 = true) := ⟨box_of XB780.down (qs_split 21 995 457 QS781.down QS782.down)⟩

private def XB783 : PLift (baseB 8 3 1 = true) := ⟨by decide +kernel⟩
private def QS784 : PLift (qsR 8 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS785 : PLift (qsR 8 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X221 : PLift (boxOK 8 3 1 = true) := ⟨box_of XB783.down (qs_split 21 1000 452 QS784.down QS785.down)⟩

private def XB786 : PLift (baseB 8 3 2 = true) := ⟨by decide +kernel⟩
private def QS787 : PLift (qsR 8 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS788 : PLift (qsR 8 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X222 : PLift (boxOK 8 3 2 = true) := ⟨box_of XB786.down (qs_split 21 1000 452 QS787.down QS788.down)⟩

private def XB789 : PLift (baseB 8 4 1 = true) := ⟨by decide +kernel⟩
private def QS790 : PLift (qsR 8 4 1 21 975 = true) := ⟨by decide +kernel⟩
private def QS791 : PLift (qsR 8 4 1 1971 477 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 8 4 1 = true) := ⟨box_of XB789.down (qs_split 21 975 477 QS790.down QS791.down)⟩

private def XB792 : PLift (baseB 9 1 1 = true) := ⟨by decide +kernel⟩
private def QS793 : PLift (qsR 9 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS794 : PLift (qsR 9 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X224 : PLift (boxOK 9 1 1 = true) := ⟨box_of XB792.down (qs_split 21 1000 452 QS793.down QS794.down)⟩

private def XB795 : PLift (baseB 9 1 2 = true) := ⟨by decide +kernel⟩
private def QS796 : PLift (qsR 9 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS797 : PLift (qsR 9 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X225 : PLift (boxOK 9 1 2 = true) := ⟨box_of XB795.down (qs_split 21 1000 452 QS796.down QS797.down)⟩

private def XB798 : PLift (baseB 9 1 3 = true) := ⟨by decide +kernel⟩
private def QS799 : PLift (qsR 9 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS800 : PLift (qsR 9 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X226 : PLift (boxOK 9 1 3 = true) := ⟨box_of XB798.down (qs_split 21 1000 452 QS799.down QS800.down)⟩

private def XB801 : PLift (baseB 9 2 1 = true) := ⟨by decide +kernel⟩
private def QS802 : PLift (qsR 9 2 1 21 817 = true) := ⟨by decide +kernel⟩
private def QS803 : PLift (qsR 9 2 1 1655 635 = true) := ⟨by decide +kernel⟩
private def X227 : PLift (boxOK 9 2 1 = true) := ⟨box_of XB801.down (qs_split 21 817 635 QS802.down QS803.down)⟩

private def XB804 : PLift (baseB 9 2 2 = true) := ⟨by decide +kernel⟩
private def QS805 : PLift (qsR 9 2 2 21 938 = true) := ⟨by decide +kernel⟩
private def QS806 : PLift (qsR 9 2 2 1897 514 = true) := ⟨by decide +kernel⟩
private def X228 : PLift (boxOK 9 2 2 = true) := ⟨box_of XB804.down (qs_split 21 938 514 QS805.down QS806.down)⟩

private def XB807 : PLift (baseB 9 2 3 = true) := ⟨by decide +kernel⟩
private def QS808 : PLift (qsR 9 2 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS809 : PLift (qsR 9 2 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X229 : PLift (boxOK 9 2 3 = true) := ⟨box_of XB807.down (qs_split 21 1000 452 QS808.down QS809.down)⟩

private def XB810 : PLift (baseB 9 3 1 = true) := ⟨by decide +kernel⟩
private def QS811 : PLift (qsR 9 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS812 : PLift (qsR 9 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X230 : PLift (boxOK 9 3 1 = true) := ⟨box_of XB810.down (qs_split 21 1000 452 QS811.down QS812.down)⟩

private def XB813 : PLift (baseB 9 3 2 = true) := ⟨by decide +kernel⟩
private def QS814 : PLift (qsR 9 3 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS815 : PLift (qsR 9 3 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X231 : PLift (boxOK 9 3 2 = true) := ⟨box_of XB813.down (qs_split 21 1000 452 QS814.down QS815.down)⟩

private def XB816 : PLift (baseB 9 4 1 = true) := ⟨by decide +kernel⟩
private def QS817 : PLift (qsR 9 4 1 21 999 = true) := ⟨by decide +kernel⟩
private def QS818 : PLift (qsR 9 4 1 2019 453 = true) := ⟨by decide +kernel⟩
private def X232 : PLift (boxOK 9 4 1 = true) := ⟨box_of XB816.down (qs_split 21 999 453 QS817.down QS818.down)⟩

private def XB819 : PLift (baseB 10 1 1 = true) := ⟨by decide +kernel⟩
private def QS820 : PLift (qsR 10 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS821 : PLift (qsR 10 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X233 : PLift (boxOK 10 1 1 = true) := ⟨box_of XB819.down (qs_split 21 1000 452 QS820.down QS821.down)⟩

private def XB822 : PLift (baseB 10 1 2 = true) := ⟨by decide +kernel⟩
private def QS823 : PLift (qsR 10 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS824 : PLift (qsR 10 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X234 : PLift (boxOK 10 1 2 = true) := ⟨box_of XB822.down (qs_split 21 1000 452 QS823.down QS824.down)⟩

private def XB825 : PLift (baseB 10 1 3 = true) := ⟨by decide +kernel⟩
private def QS826 : PLift (qsR 10 1 3 21 1000 = true) := ⟨by decide +kernel⟩
private def QS827 : PLift (qsR 10 1 3 2021 452 = true) := ⟨by decide +kernel⟩
private def X235 : PLift (boxOK 10 1 3 = true) := ⟨box_of XB825.down (qs_split 21 1000 452 QS826.down QS827.down)⟩

private def XB828 : PLift (baseB 10 2 1 = true) := ⟨by decide +kernel⟩
private def QS829 : PLift (qsR 10 2 1 21 865 = true) := ⟨by decide +kernel⟩
private def QS830 : PLift (qsR 10 2 1 1751 587 = true) := ⟨by decide +kernel⟩
private def X236 : PLift (boxOK 10 2 1 = true) := ⟨box_of XB828.down (qs_split 21 865 587 QS829.down QS830.down)⟩

private def XB831 : PLift (baseB 10 2 2 = true) := ⟨by decide +kernel⟩
private def QS832 : PLift (qsR 10 2 2 21 997 = true) := ⟨by decide +kernel⟩
private def QS833 : PLift (qsR 10 2 2 2015 455 = true) := ⟨by decide +kernel⟩
private def X237 : PLift (boxOK 10 2 2 = true) := ⟨box_of XB831.down (qs_split 21 997 455 QS832.down QS833.down)⟩

private def XB834 : PLift (baseB 10 3 1 = true) := ⟨by decide +kernel⟩
private def QS835 : PLift (qsR 10 3 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS836 : PLift (qsR 10 3 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X238 : PLift (boxOK 10 3 1 = true) := ⟨box_of XB834.down (qs_split 21 1000 452 QS835.down QS836.down)⟩

private def XB837 : PLift (baseB 11 1 1 = true) := ⟨by decide +kernel⟩
private def QS838 : PLift (qsR 11 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS839 : PLift (qsR 11 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X239 : PLift (boxOK 11 1 1 = true) := ⟨box_of XB837.down (qs_split 21 1000 452 QS838.down QS839.down)⟩

private def XB840 : PLift (baseB 11 1 2 = true) := ⟨by decide +kernel⟩
private def QS841 : PLift (qsR 11 1 2 21 1000 = true) := ⟨by decide +kernel⟩
private def QS842 : PLift (qsR 11 1 2 2021 452 = true) := ⟨by decide +kernel⟩
private def X240 : PLift (boxOK 11 1 2 = true) := ⟨box_of XB840.down (qs_split 21 1000 452 QS841.down QS842.down)⟩

private def XB843 : PLift (baseB 11 2 1 = true) := ⟨by decide +kernel⟩
private def QS844 : PLift (qsR 11 2 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS845 : PLift (qsR 11 2 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X241 : PLift (boxOK 11 2 1 = true) := ⟨box_of XB843.down (qs_split 21 1000 452 QS844.down QS845.down)⟩

private def XB846 : PLift (baseB 12 1 1 = true) := ⟨by decide +kernel⟩
private def QS847 : PLift (qsR 12 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS848 : PLift (qsR 12 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X242 : PLift (boxOK 12 1 1 = true) := ⟨box_of XB846.down (qs_split 21 1000 452 QS847.down QS848.down)⟩

private def XB849 : PLift (baseB 13 1 1 = true) := ⟨by decide +kernel⟩
private def QS850 : PLift (qsR 13 1 1 21 1000 = true) := ⟨by decide +kernel⟩
private def QS851 : PLift (qsR 13 1 1 2021 452 = true) := ⟨by decide +kernel⟩
private def X243 : PLift (boxOK 13 1 1 = true) := ⟨box_of XB849.down (qs_split 21 1000 452 QS850.down QS851.down)⟩


private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 9454725 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8], [1, 1, 9], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 3, 1], [1, 3, 2], [1, 3, 3], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 4, 1], [1, 4, 2], [1, 4, 3], [1, 4, 4], [1, 4, 5], [1, 4, 6], [1, 5, 1], [1, 5, 2], [1, 5, 3], [1, 5, 4], [1, 5, 5], [1, 6, 1], [1, 6, 2], [1, 6, 3], [1, 6, 4], [1, 7, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 7, 2], [1, 7, 3], [1, 8, 1], [1, 8, 2], [1, 8, 3], [1, 9, 1], [1, 9, 2], [1, 10, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b2 => (List.range' 1 9).map (fun b3 => [1, b2, b3]))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 1 b2 b3 < 2 * PF 1 b2 b3) (hs : PF 1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 1 b2 b3 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 11 1 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 11 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 9 := by
    by_contra hc
    have k1 : PF 1 1 10 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 10 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 4, 6], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 5, 5], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1], [2, 7, 2], [2, 7, 3], [2, 8, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[2, 8, 2], [2, 9, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, fun _ h => nomatch h⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 9454725 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 10 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 9 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 1, 8], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 7, 1], [3, 7, 2], [3, 8, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 9454725 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 9 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 9 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 9 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL4 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [3, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 6, 1], [4, 6, 2], [4, 7, 1], [4, 8, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 9454725 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL5 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [4, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 6, 1], [5, 6, 2], [5, 7, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 9454725 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL6 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [5, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 5, 1], [6, 5, 2], [6, 6, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 9454725 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 7 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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
  List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 9454725 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 6 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 6 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL8 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [7, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 3, 1], [8, 3, 2], [8, 4, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 9454725 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL9 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [8, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 3, 1], [9, 3, 2], [9, 4, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 9454725 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 4 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 4 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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
  List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 9454725 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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
  List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, fun _ h => nomatch h⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 9454725 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 3 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 3 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 1 3 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 3 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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
  List.forall_mem_cons.mpr ⟨X242.down, fun _ h => nomatch h⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 9454725 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 1 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 1 2 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 2 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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
  List.forall_mem_cons.mpr ⟨X243.down, fun _ h => nomatch h⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [13, b2, b3]))

private def cover13 : PLift ((allB13).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 9454725 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 1 2 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 2 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL14 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [13, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 13 := by
    by_contra hc
    have k1 : PF 14 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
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

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 21 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 4641 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 2924 := by
    by_contra hc
    have k1 : 2925 * RQ 2925 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 4641 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 4641 * (q * RQ q) = 4641 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 4641 * (2925 * RQ 2925) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 4641 k1
    omega
  have heq : e ≤ 8 := by
    by_contra hc
    have k1 : 21 ^ 9 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 4641 * 21 ^ 9 * RQ 21 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 4641 * 21 ^ 9 * RQ 21 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 21 1452 2 := List.mem_range'.mpr ⟨(q - 21) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3 ∨ (5 * q + 100 ≤ PF b1 b2 b3 ∧ (
    (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 9454725 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (13, b2), (17, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 21 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 23 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 25 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 27 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 29 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 9454725 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 9454725 = PF b1 b2 b3 * (21 * 23 * 25 * 27 * 29) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 21 ≤ q1 ^ f1 by omega)) (show 23 ≤ q2 ^ f2 by omega)) (show 25 ≤ q3 ^ f3 by omega)) (show 27 ≤ q4 ^ f4 by omega)) (show 29 ≤ q5 ^ f5 by omega))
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
  have M1 : 4641 * 21 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 21 ≤ q1 ^ f1 by omega)
  have M2 : 4641 * 21 * 23 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 23 ≤ q2 ^ f2 by omega)
  have M3 : 4641 * 21 * 23 * 25 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 25 ≤ q3 ^ f3 by omega)
  have M4 : 4641 * 21 * 23 * 25 * 27 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 27 ≤ q4 ^ f4 by omega)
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
      (size_ok (QB := 10065) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 76410) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 4224261) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 10065) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 76410) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 4224261) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A68

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A68.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S210A68.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, 1), (7, b1), (13, b2), (17, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S210A68.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A68.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A68.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A68.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
