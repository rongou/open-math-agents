import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 21. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 39, small sums other than 2, 5, 6, 7, 8, 18, 38 come from divisors of 24453) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 26 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A133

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


private def nlt (a b : ℕ) : Bool := Nat.blt a b

private def nle (a b : ℕ) : Bool := Nat.ble a b

private def neq (a b : ℕ) : Bool := Nat.beq a b

private def nne (a b : ℕ) : Bool := !Nat.beq a b

private lemma nlt_eq (a b : ℕ) : nlt a b = decide (a < b) := by
  unfold nlt; rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

private lemma nle_eq (a b : ℕ) : nle a b = decide (a ≤ b) := by
  unfold nle; rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

private lemma neq_eq (a b : ℕ) : neq a b = (a == b) := by
  unfold neq; rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

private lemma nne_eq (a b : ℕ) : nne a b = (a != b) := by
  unfold nne; rw [bne, ← neq_eq]; rfl

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 39) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 39 ≤ t → t + 39 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 7, 8, 18, 38]

private def bad (b : ℕ) : Bool := holes.any (fun h => neq h b)

private lemma bad_contains (b : ℕ) : bad b = holes.contains b := by
  unfold bad
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h, hm, he⟩
    rw [neq_eq, beq_iff_eq] at he
    exact he ▸ hm
  · intro hm
    exact ⟨b, hm, by rw [neq_eq, beq_iff_eq]⟩

private def holesOK (g : ℕ) : Bool := holes.all (fun h => nne (h % g) 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [13]
  | 14 => [1, 13]
  | 15 => [1, 3, 11]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | 19 => [19]
  | 20 => [1, 19]
  | 21 => [1, 9, 11]
  | 22 => [3, 19]
  | 23 => [1, 3, 19]
  | 24 => [11, 13]
  | 25 => [1, 11, 13]
  | 26 => [1, 3, 9, 13]
  | 27 => [3, 11, 13]
  | 28 => [9, 19]
  | 29 => [1, 9, 19]
  | 30 => [11, 19]
  | 31 => [1, 11, 19]
  | 32 => [13, 19]
  | 33 => [33]
  | 34 => [1, 33]
  | 35 => [3, 13, 19]
  | 36 => [3, 33]
  | 37 => [1, 3, 33]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 18 => 1
  | 38 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 39 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 24453 % x = 0 ∧ x < 24453 := by decide

private lemma shift_ok : ∀ b, b < 39 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 4 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 24453 ∣ B) (hB : 24453 ≤ B) (hb : b < 39) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 24453 ≤ A) (hP0 : 24453 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 5 * q + 77 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 78 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 39 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 39) q
  have hml := Nat.mod_lt (t - 39) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 39 ≤ a ∧ a ≤ 5 * q + 38 ∧
      (b < 39 → bad b = false) ∧ q * b + 39 ≤ t := by
    by_cases hbad : (t - 39) / q < 39 ∧ bad ((t - 39) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 39) / q) ≤ q * 4 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 39) / q) ≤ q * ((t - 39) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 39) / q - shf ((t - 39) / q)) =
          q * ((t - 39) / q) - q * shf ((t - 39) / q) := Nat.mul_sub _ _ _
      exact ⟨39 + (t - 39) % q + q * shf ((t - 39) / q), (t - 39) / q - shf ((t - 39) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨39 + (t - 39) % q, (t - 39) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 39) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 39 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 39 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 24453 ≤ A) (hP0 : 24453 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 5 * q + 77 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 78 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1786/1000 -/

private lemma grow' {A q : ℕ} (hA : 24453 ≤ A) (hP0 : 24453 ∣ A) (hP : PP A)
    (hr : 1786 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q)
    (h1 : 5 * q + 77 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1786 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 78 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1786 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 21 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 24453 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1786 * A) = 1786 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1786 * (A * q ^ e) = (1786 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 24453 ≤ A) (hP0 : 24453 ∣ A) (hP : PP A)
    (hr : 1786 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q) (hs : 7 * q + 98 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1786 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 7 * QB + 98 ≤ M + 7) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 7 * q + 98 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 24453 ≤ A) (hP0 : 24453 ∣ A) (hP : PP A)
    (hr0 : 1786 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 29 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 26 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 26 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 5 * r + 77 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 24453 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 24453 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 39 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 78) ||
    containedB [(39, S - P - 39)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1786 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1786 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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

private def svL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def svP : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private lemma svP_eq : svP = svL.prod := by decide +kernel

private lemma svL_le : svL.all (fun a => decide (0 < a) && decide (a ≤ 1000)) = true := by decide +kernel

private def sv (q : ℕ) : Bool :=
  (nlt 1000 q && nne (Nat.gcd q svP) 1) ||
  (nle q 1000 && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0))

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  have h1 : (nlt 1000 q && nne (Nat.gcd q svP) 1) = false := by
    rw [nlt_eq, nne_eq]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨hlt, hg⟩ := hc
    have hgq : Nat.gcd q svP = q := by
      rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q svP) with h | h
      · exact absurd h hg
      · exact h
    have hdv : q ∣ svL.prod := by
      have := Nat.gcd_dvd_right q svP
      rw [hgq, svP_eq] at this
      exact this
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdv
    have ha2 := List.all_eq_true.mp svL_le a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2
    have := Nat.le_of_dvd ha2.1 hqa
    omega
  have h2 : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0) = false := by
    simp only [nlt_eq, neq_eq]
    rw [List.any_eq_false]
    intro d hd hc
    have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hdq', hm⟩ := hc
    have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
    rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega
  unfold sv
  rw [h1, h2]
  simp

private def gtest (num den : ℕ) : Bool :=
  nle (2 * den) (num) || (nle (26) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (5 * min cap ((2 * A - 1) / d) + 77 + A) (S) &&
    holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
      nlt (cap) ((S - h) / d)) &&
    (neq (S % d) 0 || nlt (S / d + 1) (lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw * q ^ j) ||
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
  | n + 1, q, cap, num, den => nlt (cap) (q ^ (j + 1)) || nle (num * tN q j) (2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def jmp (lo num den : ℕ) : ℕ := max lo (2 * ((num / (2 * den - num) + 1) / 2) + 1)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den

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

private lemma gBB_succ {k lo cap num den J : ℕ} (hJ : jmp lo num den = J)
    (h : qloop (gBB k) (k + 1) 100000 J cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB, hJ, h]; simp

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1786 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 24453 ≤ A → 24453 ∣ A → 29 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 26 ≤ g → holesOK g = true →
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
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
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
    5 * r + 77 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, nne_eq, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 5 hmin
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
      have hm : gap ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 24453 ≤ A) (hP0 : 24453 ∣ A) (hP : PP A)
    (hr0 : 1786 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 24453 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 24453 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 39 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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

private lemma jmp_props {lo num den : ℕ} (hodd : lo % 2 = 1) :
    lo ≤ jmp lo num den ∧ jmp lo num den % 2 = 1 ∧
    ∀ q, q % 2 = 1 → lo ≤ q → q < jmp lo num den → q ≤ num / (2 * den - num) := by
  unfold jmp
  generalize num / (2 * den - num) = t
  rcases le_total lo (2 * ((t + 1) / 2) + 1) with h | h
  · rw [max_eq_right h]; exact ⟨h, by omega, fun q h1 h2 h3 => by omega⟩
  · rw [max_eq_left h]; exact ⟨le_rfl, hodd, fun q h1 h2 h3 => by omega⟩

private lemma jmp_nd {A q S : ℕ} (hS : S < 2 * A) (h : q ≤ S / (2 * A - S)) :
    2 * (A * q) ≤ S * (q + 1) := by
  have hpos : 0 < 2 * A - S := by omega
  have h1 := (Nat.le_div_iff_mul_le hpos).mp h
  obtain ⟨d, hd⟩ : ∃ d, 2 * A = S + d := ⟨2 * A - S, by omega⟩
  rw [show 2 * A - S = d by omega] at h1
  have e1 : 2 * (A * q) = S * q + q * d := by rw [← mul_assoc, hd]; ring
  have e2 : S * (q + 1) = S * q + S := by ring
  rw [e1, e2]
  omega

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

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 24453 ≤ A → 24453 ∣ A → 21 ≤ lo → 29 ≤ lo + 2 * k →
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
    have hAq : 24453 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at hg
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
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq] at h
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
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, decide_eq_true_eq] at h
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
    simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at h
    have hAdv : A ∣ N := Dvd.dvd.trans (dvd_mul_right A (q ^ e)) hdvN
    have hAlt : A < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right A hpos) hltN
    by_cases hA2 : 2 * A ≤ ∑ d ∈ A.divisors, d
    · exact (nd_contra hdef hAdv hAlt hA2).elim
    rcases h with h | h
    · exact absurd h hA2
    obtain ⟨hj1, hj2, hj3⟩ := jmp_props (num := ∑ d ∈ A.divisors, d) (den := A) hodd
    by_cases hqj : q < jmp lo (∑ d ∈ A.divisors, d) A
    · exfalso
      have hq1 := jmp_nd (by omega) (hj3 q hqodd hqlo hqj)
      have hσ1 := sig_mul_pow hq hqA 1
      rw [pow_one, sigmaPE_one] at hσ1
      have hd1 : A * q ∣ N := Dvd.dvd.trans (Nat.mul_dvd_mul_left A (dvd_pow_self q he.ne')) hdvN
      have hl1 : A * q < N := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.le_self_pow he.ne' q)) hltN
      exact nd_contra hdef hd1 hl1 (by rw [hσ1]; exact hq1)
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

/- The link: n = 3^e * 11^e * 13^e * 19^e times 5 further primes, the first at least 21. -/

private def PF (b0 b1 b2 b3 : ℕ) : ℕ := 3 ^ b0 * 11 ^ b1 * 13 ^ b2 * 19 ^ b3

private def SF (b0 b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 11 b1 * sigmaPE 13 b2 * sigmaPE 19 b3

private lemma sigPF (b0 b1 b2 b3 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3).divisors, d = SF b0 b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 11 ^ b1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 11 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 11) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b0 b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 24453 ≤ PF b0 b1 b2 b3 := by
  unfold PF
  calc (24453 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 11 ^ b1 * 13 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 24453 ∣ PF b0 b1 b2 b3 := by
  unfold PF
  rw [show (24453 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 _b1 _b2 _b3 q : ℕ) : Bool :=
  (decide (25 ≤ q))

private def caseOK (b0 b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 b3 q ||
  (decide (26 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) ||
  decide (SF b0 b1 b2 b3 * tN q 4 ≤ 2 * PF b0 b1 b2 b3 * tD q 4)

private def qsR (b0 b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 8).all (fun e => caseOK b0 b1 b2 b3 q e))

private def qsOK (b0 b1 b2 b3 : ℕ) : Bool := qsR b0 b1 b2 b3 21 1038

private def boxOK (b0 b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * 9454725 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3) ||
    qsOK b0 b1 b2 b3

private lemma box_of {b0 b1 b2 b3 : ℕ} (hq : qsOK b0 b1 b2 b3 = true) : boxOK b0 b1 b2 b3 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b0 b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 21 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b1 b2 b3 * (21 + 2 * c) * RQ (21 + 2 * c)) : qsOK b0 b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 21 + 2 * c ≤ 21 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 21 + 2 * i ≤ (21 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b0 b1 b2 b3 * (21 + 2 * c) * RQ (21 + 2 * c) ≤ PF b0 b1 b2 b3 * (21 + 2 * i) ^ e * RQ (21 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b1 b2 b3 * (21 + 2 * i) ^ e * RQ (21 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma qs_cutA {b0 b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 21 c = true)
    (hcut : SF b0 b1 b2 b3 * tN (21 + 2 * c) 4 ≤ 2 * PF b0 b1 b2 b3 * tD (21 + 2 * c) 4) : qsOK b0 b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 21 + 2 * c ≤ 21 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 4 _ _ hqq (by omega)
    have hD := tD_pos 4 (21 + 2 * c) (by omega)
    have k1 : SF b0 b1 b2 b3 * tN (21 + 2 * i) 4 ≤ 2 * PF b0 b1 b2 b3 * tD (21 + 2 * i) 4 := by
      have k2 := Nat.mul_le_mul_right (tD (21 + 2 * i) 4) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b0 b1 b2 b3 * tN (21 + 2 * i) 4 * tD (21 + 2 * c) 4
          = SF b0 b1 b2 b3 * (tN (21 + 2 * i) 4 * tD (21 + 2 * c) 4) := by ring
        _ ≤ SF b0 b1 b2 b3 * (tN (21 + 2 * c) 4 * tD (21 + 2 * i) 4) := Nat.mul_le_mul_left _ hm
        _ = SF b0 b1 b2 b3 * tN (21 + 2 * c) 4 * tD (21 + 2 * i) 4 := by ring
        _ ≤ 2 * PF b0 b1 b2 b3 * tD (21 + 2 * c) 4 * tD (21 + 2 * i) 4 := k2
        _ = 2 * PF b0 b1 b2 b3 * tD (21 + 2 * i) 4 * tD (21 + 2 * c) 4 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 39 + 39 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 78 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
    PP (m * q ^ (a + 1)) := by
  have hq2 := hq.two_le
  have hApos : 0 < m * q ^ a := Nat.mul_pos hm (pow_pos hq.pos _)
  have hN : m * q ^ (a + 1) = q * (m * q ^ a) := by rw [pow_succ]; ring
  have hσN : ∑ d ∈ (q * (m * q ^ a)).divisors, d =
      (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d := by
    rw [← hN, sig_mul_pow hq hqm (a + 1), sigmaPE_succ_eq, sig_mul_pow hq hqm a]; ring
  have hsA := sum_div_split hApos
  have hsN := sum_div_split (Nat.mul_pos hq.pos hApos)
  have hsub : (m * q ^ a).properDivisors ⊆ (q * (m * q ^ a)).properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors] at hx ⊢
    exact ⟨dvd_trans hx.1 (dvd_mul_left _ _), lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_left _ hq.pos)⟩
  have low : ∀ t, 39 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 39 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 39 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 39 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 39 + m * q ^ a) = q * ((t - w) / q) + 39 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 39 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
          rw [e1]; omega
        exact Nat.le_of_mul_le_mul_left k1 hq.pos
      obtain ⟨V, hV, hVs⟩ := hP _ hs1lo hs1hi
      obtain ⟨T, hT, hTs⟩ := combine hm hq hqm (dvd_mul_right m _) hApos hU hV
      exact ⟨T, hT, by rw [hTs, hUs, hVs]; omega⟩
  intro t ht htle
  rw [hN] at htle ⊢
  rw [hσN] at htle
  rw [hσN] at hsN
  by_cases hh : 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d
  · exact low t ht hh
  · obtain ⟨U, hU, hUs⟩ := low ((∑ d ∈ m.divisors, d) + q * (∑ d ∈ (m * q ^ a).divisors, d) - q * (m * q ^ a) - t)
      (by omega) (by omega)
    refine ⟨(q * (m * q ^ a)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
    omega

private lemma run_of {M lo hi : ℕ} {ds : List ℕ} (hM : 0 < M)
    (hok : (descB ds && ds.all (fun d => decide (M % d = 0)) &&
      containedB [(lo, hi)] (subsetSumIvs ds)) = true) :
    ∀ s, lo ≤ s → s ≤ hi → ∃ U ⊆ M.divisors, ∑ d ∈ U, d = s := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hnd, hdv⟩, hc⟩ := hok
  have hv : ValidIvs M.divisors (subsetSumIvs ds) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_descB hnd))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hM.ne'⟩
  intro s h1 h2
  exact validIvs_contained hv hc _ (List.mem_singleton_self _) s h1 h2

private lemma run3 : ∀ s, 11 ≤ s → s ≤ 11 + 3 - 1 → ∃ U ⊆ (2717 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [13, 11, 1]) (by norm_num) (by decide +kernel)

private lemma bp3 {m a : ℕ} (hqm : ¬ 3 ∣ m) (hm0 : 2717 ∣ m) (ha : 1 ≤ a) (hA : 24453 ≤ m * 3 ^ a)
    (hP : PP (m * 3 ^ a)) (hr : 1786 * (m * 3 ^ a) ≤ 1000 * ∑ d ∈ (m * 3 ^ a).divisors, d) :
    PP (m * 3 ^ (a + 1)) ∧ 1786 * (m * 3 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 3 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 3) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 3 k
  have k1 : (∑ d ∈ m.divisors, d) * (3 + 1) ≤ ∑ d ∈ (m * 3 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 3 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 3 * ∑ d ∈ (m * 3 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 3 ^ (k + 1 + 1) = 3 * (m * 3 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 11 ≤ s → s ≤ 11 + 3 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run3 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run11 : ∀ s, 64 ≤ s → s ≤ 64 + 11 - 1 → ∃ U ⊆ (2223 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [57, 39, 19, 13, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp11 {m a : ℕ} (hqm : ¬ 11 ∣ m) (hm0 : 2223 ∣ m) (ha : 1 ≤ a) (hA : 24453 ≤ m * 11 ^ a)
    (hP : PP (m * 11 ^ a)) (hr : 1786 * (m * 11 ^ a) ≤ 1000 * ∑ d ∈ (m * 11 ^ a).divisors, d) :
    PP (m * 11 ^ (a + 1)) ∧ 1786 * (m * 11 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 11 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 11) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 11 k
  have k1 : (∑ d ∈ m.divisors, d) * (11 + 1) ≤ ∑ d ∈ (m * 11 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 11 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 11 * ∑ d ∈ (m * 11 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 11 ^ (k + 1 + 1) = 11 * (m * 11 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 64 ≤ s → s ≤ 64 + 11 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run11 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run13 : ∀ s, 60 ≤ s → s ≤ 60 + 13 - 1 → ∃ U ⊆ (1881 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [57, 33, 19, 11, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp13 {m a : ℕ} (hqm : ¬ 13 ∣ m) (hm0 : 1881 ∣ m) (ha : 1 ≤ a) (hA : 24453 ≤ m * 13 ^ a)
    (hP : PP (m * 13 ^ a)) (hr : 1786 * (m * 13 ^ a) ≤ 1000 * ∑ d ∈ (m * 13 ^ a).divisors, d) :
    PP (m * 13 ^ (a + 1)) ∧ 1786 * (m * 13 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 13 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 13) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 13 k
  have k1 : (∑ d ∈ m.divisors, d) * (13 + 1) ≤ ∑ d ∈ (m * 13 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 13 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 13 * ∑ d ∈ (m * 13 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 13 ^ (k + 1 + 1) = 13 * (m * 13 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 60 ≤ s → s ≤ 60 + 13 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run13 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 42 ≤ s → s ≤ 42 + 19 - 1 → ∃ U ⊆ (1287 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [39, 33, 13, 11, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 1287 ∣ m) (ha : 1 ≤ a) (hA : 24453 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1786 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1786 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 19) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 19 k
  have k1 : (∑ d ∈ m.divisors, d) * (19 + 1) ≤ ∑ d ∈ (m * 19 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 19 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 19 * ∑ d ∈ (m * 19 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 19 ^ (k + 1 + 1) = 19 * (m * 19 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 42 ≤ s → s ≤ 42 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 2 1 1 1) ∧ 1786 * PF 2 1 1 1 ≤ 1000 * ∑ d ∈ (PF 2 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 2 1 1 1) (fs := [(3, 2), (11, 1), (13, 1), (19, 1)]) (by decide +kernel)

private lemma ppS1 {b0 : ℕ} (hb0 : 2 ≤ b0) : PP (PF b0 1 1 1) ∧ 1786 * PF b0 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 1 1 1).divisors, d := by
  induction b0, hb0 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 = (11 ^ 1 * 13 ^ 1 * 19 ^ 1) * 3 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 2717 ∣ 11 ^ 1 * 13 ^ 1 * 19 ^ 1 := by norm_num
    have hA : 24453 ≤ (11 ^ 1 * 13 ^ 1 * 19 ^ 1) * 3 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _)
    exact bp3 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 11 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 13 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b0 b1 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) : PP (PF b0 b1 1 1) ∧ 1786 * PF b0 b1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS1 hb0
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 x 1 1 = (3 ^ b0 * 13 ^ 1 * 19 ^ 1) * 11 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 2223 ∣ 3 ^ b0 * 13 ^ 1 * 19 ^ 1 := by
      rw [show (2223 : ℕ) = 3 ^ 2 * 13 ^ 1 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (dvd_refl _))
    have hA : 24453 ≤ (3 ^ b0 * 13 ^ 1 * 19 ^ 1) * 11 ^ n := by rw [← e1]; exact P0_le hb0 hn (le_refl _) (le_refl _)
    exact bp11 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 13 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b0 b1 b2 1) ∧ 1786 * PF b0 b1 b2 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS2 hb0 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 x 1 = (3 ^ b0 * 11 ^ b1 * 19 ^ 1) * 13 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1881 ∣ 3 ^ b0 * 11 ^ b1 * 19 ^ 1 := by
      rw [show (1881 : ℕ) = 3 ^ 2 * 11 ^ 1 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 11 hb1)) (dvd_refl _))
    have hA : 24453 ≤ (3 ^ b0 * 11 ^ b1 * 19 ^ 1) * 13 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hn (le_refl _)
    exact bp13 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 11 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 19 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b0 b1 b2 b3) ∧ 1786 * PF b0 b1 b2 b3 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS3 hb0 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 x = (3 ^ b0 * 11 ^ b1 * 13 ^ b2) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1287 ∣ 3 ^ b0 * 11 ^ b1 * 13 ^ b2 := by
      rw [show (1287 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 13 hb2))
    have hA : 24453 ≤ (3 ^ b0 * 11 ^ b1 * 13 ^ b2) * 19 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hn
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 11 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 13 ^ b2)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b0 b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 b3 lo a = true) (h2 : qsR b0 b1 b2 b3 (lo + 2 * a) c = true) : qsR b0 b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 b3 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) : caseOK b0 b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def X0 : PLift (boxOK 2 1 1 1 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X1 : PLift (boxOK 2 1 1 2 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X2 : PLift (boxOK 2 1 1 3 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 2 1 1 4 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 2 1 1 5 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 2 1 1 6 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 2 1 1 7 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 2 1 1 8 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 2 1 2 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 2 1 2 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 2 1 2 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 2 1 2 4 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 2 1 2 5 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 2 1 2 6 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 2 1 2 7 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 2 1 3 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 2 1 3 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 2 1 3 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 2 1 3 4 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 2 1 3 5 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 2 1 3 6 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 2 1 4 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 2 1 4 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 2 1 4 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 2 1 4 4 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 2 1 4 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 2 1 5 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 2 1 5 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 2 1 5 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 2 1 5 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 2 1 5 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 2 1 6 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 2 1 6 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 2 1 6 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 2 1 6 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 2 1 7 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 2 1 7 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 2 1 7 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 2 1 8 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 2 1 8 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 2 1 9 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 2 2 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 2 2 1 2 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 2 2 1 3 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 2 2 1 4 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 2 2 1 5 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 2 2 1 6 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 2 2 1 7 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 2 2 2 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 2 2 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 2 2 2 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 2 2 2 4 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 2 2 2 5 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 2 2 2 6 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 2 2 3 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 2 2 3 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 2 2 3 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 2 2 3 4 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 2 2 3 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 2 2 4 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 2 2 4 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 2 2 4 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 2 2 4 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 2 2 4 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 2 2 5 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 2 2 5 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 2 2 5 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 2 2 5 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 2 2 6 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 2 2 6 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 2 2 6 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 2 2 7 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 2 2 7 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 2 2 8 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 2 3 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 2 3 1 2 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 2 3 1 3 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 2 3 1 4 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 2 3 1 5 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 2 3 1 6 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 2 3 2 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 2 3 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 2 3 2 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 2 3 2 4 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 2 3 2 5 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 2 3 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 2 3 3 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 2 3 3 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 2 3 3 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 2 3 3 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 2 3 3 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 2 3 4 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 2 3 4 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 2 3 4 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 2 3 4 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 2 3 5 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 2 3 5 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 2 3 5 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 2 3 6 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 2 3 6 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 2 3 7 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 2 4 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 2 4 1 2 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 2 4 1 3 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 2 4 1 4 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 2 4 1 5 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 2 4 1 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 2 4 2 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 2 4 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 2 4 2 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 2 4 2 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 2 4 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 2 4 3 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 2 4 3 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 2 4 3 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 2 4 3 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 2 4 4 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 2 4 4 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 2 4 4 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 2 4 5 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 2 4 5 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 2 4 6 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 2 5 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 2 5 1 2 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 2 5 1 3 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 2 5 1 4 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 2 5 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 2 5 2 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 2 5 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 2 5 2 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 2 5 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 2 5 3 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 2 5 3 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 2 5 3 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 2 5 4 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 2 5 4 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 2 5 5 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 2 6 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 2 6 1 2 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 2 6 1 3 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 2 6 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 2 6 2 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 2 6 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 2 6 2 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 2 6 3 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 2 6 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 2 6 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 2 7 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 2 7 1 2 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 2 7 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 2 7 2 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 2 7 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 2 7 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 2 7 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 2 8 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 2 8 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 2 8 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 2 8 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 2 9 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 2 9 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 2 9 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 2 10 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS2 : PLift (qsR 3 1 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 2) 3 99969 87 592677938215695 3225600 1687257 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 2) 3 592677938215695 3225600 1687257 14 59 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 2) 3 592677938215695 3225600 1687257 9 41 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 2) 3 592677938215695 3225600 1687257 5 31 = true) := ⟨by decide +kernel⟩
private def S7 : PLift (segQ (gBB 2) 3 592677938215695 3225600 1687257 3 25 = true) := ⟨by decide +kernel⟩
private lemma O8 : gBB 3 25 592677938215695 3225600 1687257 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 592677938215695 3225600 1687257 3 99997 25 S7.down (qloop_seg (gBB 2) 3 592677938215695 3225600 1687257 5 99992 31 S6.down (qloop_seg (gBB 2) 3 592677938215695 3225600 1687257 9 99983 41 S5.down (qloop_seg (gBB 2) 3 592677938215695 3225600 1687257 14 99969 59 S4.down T3.down))))

private def H9 : PLift ((gtest 2229696000 1125400419 || gBB 2 31 888572621013 2229696000 1125400419) = true) := ⟨by decide +kernel⟩
private def H10 : PLift ((gtest 64735507200 32636612151 || gBB 2 31 30640435207 64735507200 32636612151) = true) := ⟨by decide +kernel⟩
private def H11 : PLift ((gtest 1877404032000 946461752379 || gBB 2 31 1056566731 1877404032000 946461752379) = true) := ⟨by decide +kernel⟩
private def H12 : PLift ((gtest 54444791251200 27447390818991 || gBB 2 31 36433335 54444791251200 27447390818991) = true) := ⟨by decide +kernel⟩
private def H13 : PLift ((gtest 1578899020608000 795974333750739 || gBB 2 31 1256321 1578899020608000 795974333750739) = true) := ⟨by decide +kernel⟩
private def H14 : PLift ((gtest 45788071671955200 23083255678771431 || gBB 2 31 43321 45788071671955200 23083255678771431) = true) := ⟨by decide +kernel⟩
private def E15 : PLift (eloop (gBB 2) 3 29 25768606009378 74323200 38806911 94 17249876309 17865943320 = true) := ⟨by decide +kernel⟩
private def T16 : PLift (qloop (gBB 1) 2 99914 259 831245355141 2378342400 1203014241 = true) := ⟨by decide +kernel⟩
private def S17 : PLift (segQ (gBB 1) 2 831245355141 2378342400 1203014241 61 137 = true) := ⟨by decide +kernel⟩
private def S18 : PLift (segQ (gBB 1) 2 831245355141 2378342400 1203014241 25 87 = true) := ⟨by decide +kernel⟩
private lemma O19 : gBB 2 33 831245355141 2378342400 1203014241 = true :=
  gBB_succ (k := 1) (J := 87) (by decide +kernel) (qloop_seg (gBB 1) 2 831245355141 2378342400 1203014241 25 99975 87 S18.down (qloop_seg (gBB 1) 2 831245355141 2378342400 1203014241 61 99914 137 S17.down T16.down))

private def H20 : PLift ((gtest 73802937600 37293441471 || gBB 2 33 26814366294 73802937600 37293441471) = true) := ⟨by decide +kernel⟩
private def H21 : PLift ((gtest 2287965388800 1156096685601 || gBB 2 33 864979557 2287965388800 1156096685601) = true) := ⟨by decide +kernel⟩
private def H22 : PLift ((gtest 70927001376000 35838997253631 || gBB 2 33 27902566 70927001376000 35838997253631) = true) := ⟨by decide +kernel⟩
private def H23 : PLift ((gtest 2198737116979200 1111008914862561 || gBB 2 33 900082 2198737116979200 1111008914862561) = true) := ⟨by decide +kernel⟩
private def E24 : PLift (eloop (gBB 2) 3 31 25768606009378 74323200 38806911 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def H25 : PLift ((gtest 3121574400 1591083351 || gBB 2 43 628502585594 3121574400 1591083351) = true) := ⟨by decide +kernel⟩
private def H26 : PLift ((gtest 128058873600 65234417391 || gBB 2 43 15329331355 128058873600 65234417391) = true) := ⟨by decide +kernel⟩
private def H27 : PLift ((gtest 5250488140800 2674611113031 || gBB 2 43 373886130 5250488140800 2674611113031) = true) := ⟨by decide +kernel⟩
private def H28 : PLift ((gtest 215270088096000 109659055634271 || gBB 2 43 9119173 215270088096000 109659055634271) = true) := ⟨by decide +kernel⟩
private def H29 : PLift ((gtest 8826073686259200 4496021281005111 || gBB 2 43 222418 8826073686259200 4496021281005111) = true) := ⟨by decide +kernel⟩
private def E30 : PLift (eloop (gBB 2) 3 41 25768606009378 74323200 38806911 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T31 : PLift (qloop (gBB 2) 3 99967 91 25768606009378 74323200 38806911 = true) := ⟨by decide +kernel⟩
private def S32 : PLift (segQ (gBB 2) 3 25768606009378 74323200 38806911 9 73 = true) := ⟨by decide +kernel⟩
private def S33 : PLift (segQ (gBB 2) 3 25768606009378 74323200 38806911 10 53 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 2) 3 25768606009378 74323200 38806911 5 43 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 2) 3 25768606009378 74323200 38806911 4 33 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 2) 3 25768606009378 74323200 38806911 2 25 = true) := ⟨by decide +kernel⟩
private lemma O37 : gBB 3 25 25768606009378 74323200 38806911 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 2 99998 25 S36.down (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 1 99997 29 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 25768606009378) (num := 74323200) (den := 38806911) (q := 29) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 99) (pw := 29) (s := 30) H9.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 98) (pw := 841) (s := 871) H10.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 97) (pw := 24389) (s := 25260) H11.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 96) (pw := 707281) (s := 732541) H12.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 95) (pw := 20511149) (s := 21243690) H13.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 94) (pw := 594823321) (s := 616067011) H14.down E15.down))))))) (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 1 99996 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 25768606009378) (num := 74323200) (den := 38806911) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 2378342400 1203014241) O19) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 98) (pw := 961) (s := 993) H20.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 97) (pw := 29791) (s := 30784) H21.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 96) (pw := 923521) (s := 954305) H22.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 95) (pw := 28629151) (s := 29583456) H23.down E24.down)))))) (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 4 99992 33 S35.down (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 1 99991 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 25768606009378) (num := 74323200) (den := 38806911) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 99) (pw := 41) (s := 42) H25.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 98) (pw := 1681) (s := 1723) H26.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 97) (pw := 68921) (s := 70644) H27.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 96) (pw := 2825761) (s := 2896405) H28.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25768606009378) (num := 74323200) (den := 38806911) (n := 95) (pw := 115856201) (s := 118752606) H29.down E30.down)))))) (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 5 99986 43 S34.down (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 10 99976 53 S33.down (qloop_seg (gBB 2) 3 25768606009378 74323200 38806911 9 99967 73 S32.down T31.down))))))))

private def T38 : PLift (qloop (gBB 2) 3 99967 91 1120374174320 1709568000 892558953 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segQ (gBB 2) 3 1120374174320 1709568000 892558953 15 61 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segQ (gBB 2) 3 1120374174320 1709568000 892558953 18 25 = true) := ⟨by decide +kernel⟩
private lemma O41 : gBB 3 25 1120374174320 1709568000 892558953 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 1120374174320 1709568000 892558953 18 99982 25 S40.down (qloop_seg (gBB 2) 3 1120374174320 1709568000 892558953 15 99967 61 S39.down T38.down))

private def T42 : PLift (qloop (gBB 2) 3 99967 91 48711920622 39320198400 20528855919 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 2) 3 48711920622 39320198400 20528855919 19 53 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 2) 3 48711920622 39320198400 20528855919 8 37 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 2) 3 48711920622 39320198400 20528855919 6 25 = true) := ⟨by decide +kernel⟩
private lemma O46 : gBB 3 25 48711920622 39320198400 20528855919 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 48711920622 39320198400 20528855919 6 99994 25 S45.down (qloop_seg (gBB 2) 3 48711920622 39320198400 20528855919 8 99986 37 S44.down (qloop_seg (gBB 2) 3 48711920622 39320198400 20528855919 19 99967 53 S43.down T42.down)))

private def C47 : PLift (caseOK 3 1 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C48 : PLift (caseOK 3 1 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C49 : PLift (caseOK 3 1 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C50 : PLift (caseOK 3 1 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH51 : qsR 3 1 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O8)
    · exact (caseOK_of (q := 23) (e := 2) O37)
    · exact (caseOK_of (q := 23) (e := 3) O41)
    · exact (caseOK_of (q := 23) (e := 4) O46)
    · exact C47.down
    · exact C48.down
    · exact C49.down
    · exact C50.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS52 : PLift (qsR 3 1 1 1 25 15 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 3 1 1 1 = true) := ⟨box_of (qs_cutA 17 (qs_split 21 1 16 QS2.down (qs_split 23 1 15 QH51 QS52.down)) (by decide +kernel))⟩

private def QS54 : PLift (qsR 3 1 1 2 21 1 = true) := ⟨by decide +kernel⟩
private def C55 : PLift (caseOK 3 1 1 2 23 1 = true) := ⟨by decide +kernel⟩
private def T56 : PLift (qloop (gBB 2) 3 99964 97 1356242421546 1415856960 737331309 = true) := ⟨by decide +kernel⟩
private def S57 : PLift (segQ (gBB 2) 3 1356242421546 1415856960 737331309 25 47 = true) := ⟨by decide +kernel⟩
private def S58 : PLift (segQ (gBB 2) 3 1356242421546 1415856960 737331309 11 25 = true) := ⟨by decide +kernel⟩
private lemma O59 : gBB 3 25 1356242421546 1415856960 737331309 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 1356242421546 1415856960 737331309 11 99989 25 S58.down (qloop_seg (gBB 2) 3 1356242421546 1415856960 737331309 25 99964 47 S57.down T56.down))

private def C60 : PLift (caseOK 3 1 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C61 : PLift (caseOK 3 1 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C62 : PLift (caseOK 3 1 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C63 : PLift (caseOK 3 1 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C64 : PLift (caseOK 3 1 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C65 : PLift (caseOK 3 1 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH66 : qsR 3 1 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C55.down
    · exact (caseOK_of (q := 23) (e := 2) O59)
    · exact C60.down
    · exact C61.down
    · exact C62.down
    · exact C63.down
    · exact C64.down
    · exact C65.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS67 : PLift (qsR 3 1 1 2 25 16 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 3 1 1 2 = true) := ⟨box_of (qs_cutA 18 (qs_split 21 1 17 QS54.down (qs_split 23 1 16 QH66 QS67.down)) (by decide +kernel))⟩

private def QS69 : PLift (qsR 3 1 1 3 21 1 = true) := ⟨by decide +kernel⟩
private def T70 : PLift (qloop (gBB 2) 3 99966 93 1641767141871 1167667200 609099777 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 2) 3 1641767141871 1167667200 609099777 26 41 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 2) 3 1641767141871 1167667200 609099777 8 25 = true) := ⟨by decide +kernel⟩
private lemma O73 : gBB 3 25 1641767141871 1167667200 609099777 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 1641767141871 1167667200 609099777 8 99992 25 S72.down (qloop_seg (gBB 2) 3 1641767141871 1167667200 609099777 26 99966 41 S71.down T70.down))

private def T74 : PLift (qloop (gBB 2) 3 99964 97 71381180081 26904998400 14009294871 = true) := ⟨by decide +kernel⟩
private def S75 : PLift (segQ (gBB 2) 3 71381180081 26904998400 14009294871 25 47 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 2) 3 71381180081 26904998400 14009294871 5 37 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 2) 3 71381180081 26904998400 14009294871 3 31 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 2) 3 71381180081 26904998400 14009294871 3 25 = true) := ⟨by decide +kernel⟩
private lemma O79 : gBB 3 25 71381180081 26904998400 14009294871 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 71381180081 26904998400 14009294871 3 99997 25 S78.down (qloop_seg (gBB 2) 3 71381180081 26904998400 14009294871 3 99994 31 S77.down (qloop_seg (gBB 2) 3 71381180081 26904998400 14009294871 5 99989 37 S76.down (qloop_seg (gBB 2) 3 71381180081 26904998400 14009294871 25 99964 47 S75.down T74.down))))

private def C80 : PLift (caseOK 3 1 1 3 23 3 = true) := ⟨by decide +kernel⟩
private def C81 : PLift (caseOK 3 1 1 3 23 4 = true) := ⟨by decide +kernel⟩
private def C82 : PLift (caseOK 3 1 1 3 23 5 = true) := ⟨by decide +kernel⟩
private def C83 : PLift (caseOK 3 1 1 3 23 6 = true) := ⟨by decide +kernel⟩
private def C84 : PLift (caseOK 3 1 1 3 23 7 = true) := ⟨by decide +kernel⟩
private def C85 : PLift (caseOK 3 1 1 3 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH86 : qsR 3 1 1 3 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 3 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O73)
    · exact (caseOK_of (q := 23) (e := 2) O79)
    · exact C80.down
    · exact C81.down
    · exact C82.down
    · exact C83.down
    · exact C84.down
    · exact C85.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 1 3 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS87 : PLift (qsR 3 1 1 3 25 16 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 3 1 1 3 = true) := ⟨box_of (qs_cutA 18 (qs_split 21 1 17 QS69.down (qs_split 23 1 16 QH86 QS87.down)) (by decide +kernel))⟩

private def QS89 : PLift (qsR 3 1 1 4 21 1 = true) := ⟨by decide +kernel⟩
private def T90 : PLift (qloop (gBB 2) 3 99966 93 86408796940 22185838080 11572895763 = true) := ⟨by decide +kernel⟩
private def S91 : PLift (segQ (gBB 2) 3 86408796940 22185838080 11572895763 10 73 = true) := ⟨by decide +kernel⟩
private def S92 : PLift (segQ (gBB 2) 3 86408796940 22185838080 11572895763 24 25 = true) := ⟨by decide +kernel⟩
private lemma O93 : gBB 3 25 86408796940 22185838080 11572895763 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 86408796940 22185838080 11572895763 24 99976 25 S92.down (qloop_seg (gBB 2) 3 86408796940 22185838080 11572895763 10 99966 73 S91.down T90.down))

private def T94 : PLift (qloop (gBB 2) 3 99964 97 3756904214 511198685760 266176602549 = true) := ⟨by decide +kernel⟩
private def S95 : PLift (segQ (gBB 2) 3 3756904214 511198685760 266176602549 28 41 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 2) 3 3756904214 511198685760 266176602549 8 25 = true) := ⟨by decide +kernel⟩
private lemma O97 : gBB 3 25 3756904214 511198685760 266176602549 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 3756904214 511198685760 266176602549 8 99992 25 S96.down (qloop_seg (gBB 2) 3 3756904214 511198685760 266176602549 28 99964 41 S95.down T94.down))

private def C98 : PLift (caseOK 3 1 1 4 23 3 = true) := ⟨by decide +kernel⟩
private def C99 : PLift (caseOK 3 1 1 4 23 4 = true) := ⟨by decide +kernel⟩
private def C100 : PLift (caseOK 3 1 1 4 23 5 = true) := ⟨by decide +kernel⟩
private def C101 : PLift (caseOK 3 1 1 4 23 6 = true) := ⟨by decide +kernel⟩
private def C102 : PLift (caseOK 3 1 1 4 23 7 = true) := ⟨by decide +kernel⟩
private def C103 : PLift (caseOK 3 1 1 4 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH104 : qsR 3 1 1 4 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 4 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O93)
    · exact (caseOK_of (q := 23) (e := 2) O97)
    · exact C98.down
    · exact C99.down
    · exact C100.down
    · exact C101.down
    · exact C102.down
    · exact C103.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 1 4 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS105 : PLift (qsR 3 1 1 4 25 16 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of (qs_cutA 18 (qs_split 21 1 17 QS89.down (qs_split 23 1 16 QH104 QS105.down)) (by decide +kernel))⟩

private def X166 : PLift (boxOK 3 1 1 5 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 3 1 1 6 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 3 1 1 7 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 3 1 1 8 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS107 : PLift (qsR 3 1 2 1 21 1 = true) := ⟨by decide +kernel⟩
private def C108 : PLift (caseOK 3 1 2 1 23 1 = true) := ⟨by decide +kernel⟩
private def T109 : PLift (qloop (gBB 1) 2 99837 491 63941950395 31088332800 15639185133 = true) := ⟨by decide +kernel⟩
private def S110 : PLift (segQ (gBB 1) 2 63941950395 31088332800 15639185133 54 383 = true) := ⟨by decide +kernel⟩
private def S111 : PLift (segQ (gBB 1) 2 63941950395 31088332800 15639185133 109 165 = true) := ⟨by decide +kernel⟩
private lemma O112 : gBB 2 33 63941950395 31088332800 15639185133 = true :=
  gBB_succ (k := 1) (J := 165) (by decide +kernel) (qloop_seg (gBB 1) 2 63941950395 31088332800 15639185133 109 99891 165 S111.down (qloop_seg (gBB 1) 2 63941950395 31088332800 15639185133 54 99837 383 S110.down T109.down))

private def H113 : PLift ((gtest 964709827200 484814739123 || gBB 2 33 2062643561 964709827200 484814739123) = true) := ⟨by decide +kernel⟩
private def H114 : PLift ((gtest 29906976153600 15029256912813 || gBB 2 33 66536889 29906976153600 15029256912813) = true) := ⟨by decide +kernel⟩
private def H115 : PLift ((gtest 927117232272000 465906964297203 || gBB 2 33 2146351 927117232272000 465906964297203) = true) := ⟨by decide +kernel⟩
private def H116 : PLift ((gtest 28740635171942400 14443115893213293 || gBB 2 33 69237 28740635171942400 14443115893213293) = true) := ⟨by decide +kernel⟩
private def E117 : PLift (eloop (gBB 2) 3 31 1982200462259 971510400 504489843 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T118 : PLift (qloop (gBB 2) 3 99961 105 1982200462259 971510400 504489843 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 2) 3 1982200462259 971510400 504489843 36 33 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 2) 3 1982200462259 971510400 504489843 2 27 = true) := ⟨by decide +kernel⟩
private lemma O121 : gBB 3 25 1982200462259 971510400 504489843 = true :=
  gBB_succ (k := 2) (J := 27) (by decide +kernel) (qloop_seg (gBB 2) 3 1982200462259 971510400 504489843 2 99998 27 S120.down (qloop_seg (gBB 2) 3 1982200462259 971510400 504489843 1 99997 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1982200462259) (num := 971510400) (den := 504489843) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1982200462259) (num := 971510400) (den := 504489843) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 31088332800 15639185133) O112) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1982200462259) (num := 971510400) (den := 504489843) (n := 98) (pw := 961) (s := 993) H113.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1982200462259) (num := 971510400) (den := 504489843) (n := 97) (pw := 29791) (s := 30784) H114.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1982200462259) (num := 971510400) (den := 504489843) (n := 96) (pw := 923521) (s := 954305) H115.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1982200462259) (num := 971510400) (den := 504489843) (n := 95) (pw := 28629151) (s := 29583456) H116.down E117.down)))))) (qloop_seg (gBB 2) 3 1982200462259 971510400 504489843 36 99961 33 S119.down T118.down)))

private def C122 : PLift (caseOK 3 1 2 1 23 3 = true) := ⟨by decide +kernel⟩
private def C123 : PLift (caseOK 3 1 2 1 23 4 = true) := ⟨by decide +kernel⟩
private def C124 : PLift (caseOK 3 1 2 1 23 5 = true) := ⟨by decide +kernel⟩
private def C125 : PLift (caseOK 3 1 2 1 23 6 = true) := ⟨by decide +kernel⟩
private def C126 : PLift (caseOK 3 1 2 1 23 7 = true) := ⟨by decide +kernel⟩
private def C127 : PLift (caseOK 3 1 2 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH128 : qsR 3 1 2 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 2 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C108.down
    · exact (caseOK_of (q := 23) (e := 2) O121)
    · exact C122.down
    · exact C123.down
    · exact C124.down
    · exact C125.down
    · exact C126.down
    · exact C127.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 2 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS129 : PLift (qsR 3 1 2 1 25 17 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 3 1 2 1 = true) := ⟨box_of (qs_cutA 19 (qs_split 21 1 18 QS107.down (qs_split 23 1 17 QH128 QS129.down)) (by decide +kernel))⟩

private def X171 : PLift (boxOK 3 1 2 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 3 1 2 3 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 3 1 2 4 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 3 1 2 5 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 3 1 2 6 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 3 1 2 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def QS131 : PLift (qsR 3 1 3 1 21 1 = true) := ⟨by decide +kernel⟩
private def T132 : PLift (qloop (gBB 1) 2 99867 401 113128066084 17547264000 8839539423 = true) := ⟨by decide +kernel⟩
private def S133 : PLift (segQ (gBB 1) 2 113128066084 17547264000 8839539423 72 257 = true) := ⟨by decide +kernel⟩
private def S134 : PLift (segQ (gBB 1) 2 113128066084 17547264000 8839539423 61 135 = true) := ⟨by decide +kernel⟩
private lemma O135 : gBB 2 33 113128066084 17547264000 8839539423 = true :=
  gBB_succ (k := 1) (J := 135) (by decide +kernel) (qloop_seg (gBB 1) 2 113128066084 17547264000 8839539423 61 99939 135 S134.down (qloop_seg (gBB 1) 2 113128066084 17547264000 8839539423 72 99867 257 S133.down T132.down))

private def H136 : PLift ((gtest 544513536000 274025722113 || gBB 2 33 3649292454 544513536000 274025722113) = true) := ⟨by decide +kernel⟩
private def H137 : PLift ((gtest 16880467968000 8494797385503 || gBB 2 33 117719111 16880467968000 8494797385503) = true) := ⟨by decide +kernel⟩
private def H138 : PLift ((gtest 523295055360000 263338718950593 || gBB 2 33 3797390 523295055360000 263338718950593) = true) := ⟨by decide +kernel⟩
private def H139 : PLift ((gtest 16222147264512000 8163500287468383 || gBB 2 33 122496 16222147264512000 8163500287468383) = true) := ⟨by decide +kernel⟩
private def E140 : PLift (eloop (gBB 2) 3 31 3506970048613 548352000 285146433 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T141 : PLift (qloop (gBB 2) 3 99962 101 3506970048613 548352000 285146433 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 2) 3 3506970048613 548352000 285146433 20 61 = true) := ⟨by decide +kernel⟩
private def S143 : PLift (segQ (gBB 2) 3 3506970048613 548352000 285146433 14 33 = true) := ⟨by decide +kernel⟩
private def S144 : PLift (segQ (gBB 2) 3 3506970048613 548352000 285146433 3 25 = true) := ⟨by decide +kernel⟩
private lemma O145 : gBB 3 25 3506970048613 548352000 285146433 = true :=
  gBB_succ (k := 2) (J := 25) (by decide +kernel) (qloop_seg (gBB 2) 3 3506970048613 548352000 285146433 3 99997 25 S144.down (qloop_seg (gBB 2) 3 3506970048613 548352000 285146433 1 99996 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3506970048613) (num := 548352000) (den := 285146433) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3506970048613) (num := 548352000) (den := 285146433) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 17547264000 8839539423) O135) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3506970048613) (num := 548352000) (den := 285146433) (n := 98) (pw := 961) (s := 993) H136.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3506970048613) (num := 548352000) (den := 285146433) (n := 97) (pw := 29791) (s := 30784) H137.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3506970048613) (num := 548352000) (den := 285146433) (n := 96) (pw := 923521) (s := 954305) H138.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3506970048613) (num := 548352000) (den := 285146433) (n := 95) (pw := 28629151) (s := 29583456) H139.down E140.down)))))) (qloop_seg (gBB 2) 3 3506970048613 548352000 285146433 14 99982 33 S143.down (qloop_seg (gBB 2) 3 3506970048613 548352000 285146433 20 99962 61 S142.down T141.down))))

private def T146 : PLift (qloop (gBB 1) 2 99717 851 5257826159 379048320000 190192670811 = true) := ⟨by decide +kernel⟩
private def S147 : PLift (segQ (gBB 1) 2 5257826159 379048320000 190192670811 176 499 = true) := ⟨by decide +kernel⟩
private def S148 : PLift (segQ (gBB 1) 2 5257826159 379048320000 190192670811 107 285 = true) := ⟨by decide +kernel⟩
private lemma O149 : gBB 2 31 5257826159 379048320000 190192670811 = true :=
  gBB_succ (k := 1) (J := 285) (by decide +kernel) (qloop_seg (gBB 1) 2 5257826159 379048320000 190192670811 107 99893 285 S148.down (qloop_seg (gBB 1) 2 5257826159 379048320000 190192670811 176 99717 499 S147.down T146.down))

private def H150 : PLift ((gtest 11005036224000 5515587453519 || gBB 2 31 181304350 11005036224000 5515587453519) = true) := ⟨by decide +kernel⟩
private def H151 : PLift ((gtest 319158685440000 159952036152051 || gBB 2 31 6251874 319158685440000 159952036152051) = true) := ⟨by decide +kernel⟩
private def H152 : PLift ((gtest 9255614512704000 4638609048409479 || gBB 2 31 215581 9255614512704000 4638609048409479) = true) := ⟨by decide +kernel⟩
private def E153 : PLift (eloop (gBB 2) 3 29 152476958635 12634944000 6558367959 96 20511149 21243690 = true) := ⟨by decide +kernel⟩
private def T154 : PLift (qloop (gBB 1) 2 99824 529 4918611568 404318208000 203309406729 = true) := ⟨by decide +kernel⟩
private def S155 : PLift (segQ (gBB 1) 2 4918611568 404318208000 203309406729 126 277 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 1) 2 4918611568 404318208000 203309406729 50 177 = true) := ⟨by decide +kernel⟩
private lemma O157 : gBB 2 33 4918611568 404318208000 203309406729 = true :=
  gBB_succ (k := 1) (J := 177) (by decide +kernel) (qloop_seg (gBB 1) 2 4918611568 404318208000 203309406729 50 99950 177 S156.down (qloop_seg (gBB 1) 2 4918611568 404318208000 203309406729 126 99824 277 S155.down T154.down))

private def H158 : PLift ((gtest 12546499392000 6302591608599 || gBB 2 33 158664889 12546499392000 6302591608599) = true) := ⟨by decide +kernel⟩
private def H159 : PLift ((gtest 388954116096000 195380339866569 || gBB 2 33 5118222 388954116096000 195380339866569) = true) := ⟨by decide +kernel⟩
private def H160 : PLift ((gtest 12057590233920000 6056790535863639 || gBB 2 33 165103 12057590233920000 6056790535863639) = true) := ⟨by decide +kernel⟩
private def E161 : PLift (eloop (gBB 2) 3 31 152476958635 12634944000 6558367959 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T162 : PLift (qloop (gBB 2) 3 99961 105 152476958635 12634944000 6558367959 = true) := ⟨by decide +kernel⟩
private def S163 : PLift (segQ (gBB 2) 3 152476958635 12634944000 6558367959 22 61 = true) := ⟨by decide +kernel⟩
private def S164 : PLift (segQ (gBB 2) 3 152476958635 12634944000 6558367959 7 47 = true) := ⟨by decide +kernel⟩
private def S165 : PLift (segQ (gBB 2) 3 152476958635 12634944000 6558367959 7 33 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 2) 3 152476958635 12634944000 6558367959 1 27 = true) := ⟨by decide +kernel⟩
private lemma O167 : gBB 3 25 152476958635 12634944000 6558367959 = true :=
  gBB_succ (k := 2) (J := 27) (by decide +kernel) (qloop_seg (gBB 2) 3 152476958635 12634944000 6558367959 1 99999 27 S166.down (qloop_seg (gBB 2) 3 152476958635 12634944000 6558367959 1 99998 29 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (q := 29) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 99) (pw := 29) (s := 30) (rec_ok (a := gtest 379048320000 190192670811) O149) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 98) (pw := 841) (s := 871) H150.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 97) (pw := 24389) (s := 25260) H151.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 96) (pw := 707281) (s := 732541) H152.down E153.down))))) (qloop_seg (gBB 2) 3 152476958635 12634944000 6558367959 1 99997 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 404318208000 203309406729) O157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 98) (pw := 961) (s := 993) H158.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 97) (pw := 29791) (s := 30784) H159.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152476958635) (num := 12634944000) (den := 6558367959) (n := 96) (pw := 923521) (s := 954305) H160.down E161.down))))) (qloop_seg (gBB 2) 3 152476958635 12634944000 6558367959 7 99990 33 S165.down (qloop_seg (gBB 2) 3 152476958635 12634944000 6558367959 7 99983 47 S164.down (qloop_seg (gBB 2) 3 152476958635 12634944000 6558367959 22 99961 61 S163.down T162.down))))))

private def C168 : PLift (caseOK 3 1 3 1 23 3 = true) := ⟨by decide +kernel⟩
private def C169 : PLift (caseOK 3 1 3 1 23 4 = true) := ⟨by decide +kernel⟩
private def C170 : PLift (caseOK 3 1 3 1 23 5 = true) := ⟨by decide +kernel⟩
private def C171 : PLift (caseOK 3 1 3 1 23 6 = true) := ⟨by decide +kernel⟩
private def C172 : PLift (caseOK 3 1 3 1 23 7 = true) := ⟨by decide +kernel⟩
private def C173 : PLift (caseOK 3 1 3 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH174 : qsR 3 1 3 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 3 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O145)
    · exact (caseOK_of (q := 23) (e := 2) O167)
    · exact C168.down
    · exact C169.down
    · exact C170.down
    · exact C171.down
    · exact C172.down
    · exact C173.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 3 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS175 : PLift (qsR 3 1 3 1 25 17 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 3 1 3 1 = true) := ⟨box_of (qs_cutA 19 (qs_split 21 1 18 QS131.down (qs_split 23 1 17 QH174 QS175.down)) (by decide +kernel))⟩

private def X178 : PLift (boxOK 3 1 3 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def QS177 : PLift (qsR 3 1 3 3 21 1 = true) := ⟨by decide +kernel⟩
private def C178 : PLift (caseOK 3 1 3 3 23 1 = true) := ⟨by decide +kernel⟩
private def C179 : PLift (caseOK 3 1 3 3 23 2 = true) := ⟨by decide +kernel⟩
private def C180 : PLift (caseOK 3 1 3 3 23 3 = true) := ⟨by decide +kernel⟩
private def C181 : PLift (caseOK 3 1 3 3 23 4 = true) := ⟨by decide +kernel⟩
private def C182 : PLift (caseOK 3 1 3 3 23 5 = true) := ⟨by decide +kernel⟩
private def C183 : PLift (caseOK 3 1 3 3 23 6 = true) := ⟨by decide +kernel⟩
private def C184 : PLift (caseOK 3 1 3 3 23 7 = true) := ⟨by decide +kernel⟩
private def C185 : PLift (caseOK 3 1 3 3 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH186 : qsR 3 1 3 3 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 3 3 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C178.down
    · exact C179.down
    · exact C180.down
    · exact C181.down
    · exact C182.down
    · exact C183.down
    · exact C184.down
    · exact C185.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 3 3 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS187 : PLift (qsR 3 1 3 3 25 18 = true) := ⟨by decide +kernel⟩
private def X179 : PLift (boxOK 3 1 3 3 = true) := ⟨box_of (qs_cutA 20 (qs_split 21 1 19 QS177.down (qs_split 23 1 18 QH186 QS187.down)) (by decide +kernel))⟩

private def X180 : PLift (boxOK 3 1 3 4 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 3 1 3 5 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 3 1 3 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def QS189 : PLift (qsR 3 1 4 1 21 1 = true) := ⟨by decide +kernel⟩
private def T190 : PLift (qloop (gBB 2) 3 99963 101 269766926816 7128806400 3706903629 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 2) 3 269766926816 7128806400 3706903629 30 41 = true) := ⟨by decide +kernel⟩
private def S192 : PLift (segQ (gBB 2) 3 269766926816 7128806400 3706903629 7 27 = true) := ⟨by decide +kernel⟩
private lemma O193 : gBB 3 25 269766926816 7128806400 3706903629 = true :=
  gBB_succ (k := 2) (J := 27) (by decide +kernel) (qloop_seg (gBB 2) 3 269766926816 7128806400 3706903629 7 99993 27 S192.down (qloop_seg (gBB 2) 3 269766926816 7128806400 3706903629 30 99963 41 S191.down T190.down))

private def T194 : PLift (qloop (gBB 2) 3 99961 105 11728996818 164259580800 85258783467 = true) := ⟨by decide +kernel⟩
private def S195 : PLift (segQ (gBB 2) 3 11728996818 164259580800 85258783467 11 83 = true) := ⟨by decide +kernel⟩
private def S196 : PLift (segQ (gBB 2) 3 11728996818 164259580800 85258783467 21 41 = true) := ⟨by decide +kernel⟩
private def S197 : PLift (segQ (gBB 2) 3 11728996818 164259580800 85258783467 5 31 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 2) 3 11728996818 164259580800 85258783467 2 27 = true) := ⟨by decide +kernel⟩
private lemma O199 : gBB 3 25 11728996818 164259580800 85258783467 = true :=
  gBB_succ (k := 2) (J := 27) (by decide +kernel) (qloop_seg (gBB 2) 3 11728996818 164259580800 85258783467 2 99998 27 S198.down (qloop_seg (gBB 2) 3 11728996818 164259580800 85258783467 5 99993 31 S197.down (qloop_seg (gBB 2) 3 11728996818 164259580800 85258783467 21 99972 41 S196.down (qloop_seg (gBB 2) 3 11728996818 164259580800 85258783467 11 99961 83 S195.down T194.down))))

private def C200 : PLift (caseOK 3 1 4 1 23 3 = true) := ⟨by decide +kernel⟩
private def C201 : PLift (caseOK 3 1 4 1 23 4 = true) := ⟨by decide +kernel⟩
private def C202 : PLift (caseOK 3 1 4 1 23 5 = true) := ⟨by decide +kernel⟩
private def C203 : PLift (caseOK 3 1 4 1 23 6 = true) := ⟨by decide +kernel⟩
private def C204 : PLift (caseOK 3 1 4 1 23 7 = true) := ⟨by decide +kernel⟩
private def C205 : PLift (caseOK 3 1 4 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH206 : qsR 3 1 4 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 4 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O193)
    · exact (caseOK_of (q := 23) (e := 2) O199)
    · exact C200.down
    · exact C201.down
    · exact C202.down
    · exact C203.down
    · exact C204.down
    · exact C205.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 4 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS207 : PLift (qsR 3 1 4 1 25 17 = true) := ⟨by decide +kernel⟩
private def X183 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of (qs_cutA 19 (qs_split 21 1 18 QS189.down (qs_split 23 1 17 QH206 QS207.down)) (by decide +kernel))⟩

private def X184 : PLift (boxOK 3 1 4 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 3 1 4 3 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 3 1 4 4 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 3 1 4 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 3 1 5 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 3 1 5 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 3 1 5 3 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 3 1 5 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 3 1 6 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 3 1 6 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 3 1 6 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 3 1 7 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 3 1 7 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 3 1 8 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 3 1 8 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 3 1 9 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS209 : PLift (qsR 3 2 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def C210 : PLift (caseOK 3 2 1 1 23 1 = true) := ⟨by decide +kernel⟩
private def T211 : PLift (qloop (gBB 1) 2 99752 745 75567759558 26359961600 13233156651 = true) := ⟨by decide +kernel⟩
private def S212 : PLift (segQ (gBB 1) 2 75567759558 26359961600 13233156651 198 349 = true) := ⟨by decide +kernel⟩
private def S213 : PLift (segQ (gBB 1) 2 75567759558 26359961600 13233156651 50 249 = true) := ⟨by decide +kernel⟩
private lemma O214 : gBB 2 33 75567759558 26359961600 13233156651 = true :=
  gBB_succ (k := 1) (J := 249) (by decide +kernel) (qloop_seg (gBB 1) 2 75567759558 26359961600 13233156651 50 99950 249 S213.down (qloop_seg (gBB 1) 2 75567759558 26359961600 13233156651 198 99752 349 S212.down T211.down))

private def H215 : PLift ((gtest 817982558400 410227856181 || gBB 2 33 2437669663 817982558400 410227856181) = true) := ⟨by decide +kernel⟩
private def H216 : PLift ((gtest 25358283059200 12717063541611 || gBB 2 33 78634505 25358283059200 12717063541611) = true) := ⟨by decide +kernel⟩
private def H217 : PLift ((gtest 786107598584000 394228969789941 || gBB 2 33 2536596 786107598584000 394228969789941) = true) := ⟨by decide +kernel⟩
private def H218 : PLift ((gtest 24369336379852800 12221098063488171 || gBB 2 33 81825 24369336379852800 12221098063488171) = true) := ⟨by decide +kernel⟩
private def E219 : PLift (eloop (gBB 2) 3 31 2342600546307 823748800 426876021 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def H220 : PLift ((gtest 31302454400 15794412777 || gBB 2 39 63313528278 31302454400 15794412777) = true) := ⟨by decide +kernel⟩
private def H221 : PLift ((gtest 1159014561600 584393272749 || gBB 2 39 1711176439 1159014561600 584393272749) = true) := ⟨by decide +kernel⟩
private def H222 : PLift ((gtest 42884362528000 21622551091713 || gBB 2 39 46248011 42884362528000 21622551091713) = true) := ⟨by decide +kernel⟩
private def H223 : PLift ((gtest 1586722237284800 800034390393381 || gBB 2 39 1249946 1586722237284800 800034390393381) = true) := ⟨by decide +kernel⟩
private def E224 : PLift (eloop (gBB 2) 3 37 2342600546307 823748800 426876021 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T225 : PLift (qloop (gBB 2) 3 99959 111 2342600546307 823748800 426876021 = true) := ⟨by decide +kernel⟩
private def S226 : PLift (segQ (gBB 2) 3 2342600546307 823748800 426876021 22 67 = true) := ⟨by decide +kernel⟩
private def S227 : PLift (segQ (gBB 2) 3 2342600546307 823748800 426876021 7 53 = true) := ⟨by decide +kernel⟩
private def S228 : PLift (segQ (gBB 2) 3 2342600546307 823748800 426876021 7 39 = true) := ⟨by decide +kernel⟩
private def S229 : PLift (segQ (gBB 2) 3 2342600546307 823748800 426876021 2 33 = true) := ⟨by decide +kernel⟩
private def S230 : PLift (segQ (gBB 2) 3 2342600546307 823748800 426876021 1 29 = true) := ⟨by decide +kernel⟩
private lemma O231 : gBB 3 25 2342600546307 823748800 426876021 = true :=
  gBB_succ (k := 2) (J := 29) (by decide +kernel) (qloop_seg (gBB 2) 3 2342600546307 823748800 426876021 1 99999 29 S230.down (qloop_seg (gBB 2) 3 2342600546307 823748800 426876021 1 99998 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2342600546307) (num := 823748800) (den := 426876021) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 26359961600 13233156651) O214) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 98) (pw := 961) (s := 993) H215.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 97) (pw := 29791) (s := 30784) H216.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 96) (pw := 923521) (s := 954305) H217.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 95) (pw := 28629151) (s := 29583456) H218.down E219.down)))))) (qloop_seg (gBB 2) 3 2342600546307 823748800 426876021 2 99996 33 S229.down (qloop_seg (gBB 2) 3 2342600546307 823748800 426876021 1 99995 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2342600546307) (num := 823748800) (den := 426876021) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 99) (pw := 37) (s := 38) H220.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 98) (pw := 1369) (s := 1407) H221.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 97) (pw := 50653) (s := 52060) H222.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2342600546307) (num := 823748800) (den := 426876021) (n := 96) (pw := 1874161) (s := 1926221) H223.down E224.down))))) (qloop_seg (gBB 2) 3 2342600546307 823748800 426876021 7 99988 39 S228.down (qloop_seg (gBB 2) 3 2342600546307 823748800 426876021 7 99981 53 S227.down (qloop_seg (gBB 2) 3 2342600546307 823748800 426876021 22 99959 67 S226.down T225.down)))))))

private def C232 : PLift (caseOK 3 2 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C233 : PLift (caseOK 3 2 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C234 : PLift (caseOK 3 2 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C235 : PLift (caseOK 3 2 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C236 : PLift (caseOK 3 2 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C237 : PLift (caseOK 3 2 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH238 : qsR 3 2 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 2 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C210.down
    · exact (caseOK_of (q := 23) (e := 2) O231)
    · exact C232.down
    · exact C233.down
    · exact C234.down
    · exact C235.down
    · exact C236.down
    · exact C237.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 2 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS239 : PLift (qsR 3 2 1 1 25 18 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 3 2 1 1 = true) := ⟨box_of (qs_cutA 20 (qs_split 21 1 19 QS209.down (qs_split 23 1 18 QH238 QS239.down)) (by decide +kernel))⟩

private def X201 : PLift (boxOK 3 2 1 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 3 2 1 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 3 2 1 4 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 3 2 1 5 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 3 2 1 6 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 3 2 1 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 3 2 2 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 3 2 2 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 3 2 2 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 3 2 2 4 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 3 2 2 5 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 3 2 2 6 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 3 2 3 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 3 2 3 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 3 2 3 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 3 2 3 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 3 2 3 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 3 2 4 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 3 2 4 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 3 2 4 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 3 2 4 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 3 2 5 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 3 2 5 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 3 2 5 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 3 2 6 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 3 2 6 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 3 2 7 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 3 2 7 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 3 2 8 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS241 : PLift (qsR 3 3 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T242 : PLift (qloop (gBB 1) 2 99807 581 158005315440 12592742400 6328901007 = true) := ⟨by decide +kernel⟩
private def S243 : PLift (segQ (gBB 1) 2 158005315440 12592742400 6328901007 111 359 = true) := ⟨by decide +kernel⟩
private def S244 : PLift (segQ (gBB 1) 2 158005315440 12592742400 6328901007 68 223 = true) := ⟨by decide +kernel⟩
private def S245 : PLift (segQ (gBB 1) 2 158005315440 12592742400 6328901007 14 195 = true) := ⟨by decide +kernel⟩
private lemma O246 : gBB 2 33 158005315440 12592742400 6328901007 = true :=
  gBB_succ (k := 1) (J := 195) (by decide +kernel) (qloop_seg (gBB 1) 2 158005315440 12592742400 6328901007 14 99986 195 S245.down (qloop_seg (gBB 1) 2 158005315440 12592742400 6328901007 68 99918 223 S244.down (qloop_seg (gBB 1) 2 158005315440 12592742400 6328901007 111 99807 359 S243.down T242.down)))

private def H247 : PLift ((gtest 390768537600 196195931217 || gBB 2 33 5096945659 390768537600 196195931217) = true) := ⟨by decide +kernel⟩
private def H248 : PLift ((gtest 12114218188800 6082073867727 || gBB 2 33 164417601 12114218188800 6082073867727) = true) := ⟨by decide +kernel⟩
private def H249 : PLift ((gtest 375541157376000 188544289899537 || gBB 2 33 5303793 375541157376000 188544289899537) = true) := ⟨by decide +kernel⟩
private def H250 : PLift ((gtest 11641776272179200 5844872986885647 || gBB 2 33 171090 11641776272179200 5844872986885647) = true) := ⟨by decide +kernel⟩
private def E251 : PLift (eloop (gBB 2) 3 31 4898164778642 393523200 204158097 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T252 : PLift (qloop (gBB 2) 3 99960 107 4898164778642 393523200 204158097 = true) := ⟨by decide +kernel⟩
private def S253 : PLift (segQ (gBB 2) 3 4898164778642 393523200 204158097 24 59 = true) := ⟨by decide +kernel⟩
private def S254 : PLift (segQ (gBB 2) 3 4898164778642 393523200 204158097 13 33 = true) := ⟨by decide +kernel⟩
private def S255 : PLift (segQ (gBB 2) 3 4898164778642 393523200 204158097 2 27 = true) := ⟨by decide +kernel⟩
private lemma O256 : gBB 3 25 4898164778642 393523200 204158097 = true :=
  gBB_succ (k := 2) (J := 27) (by decide +kernel) (qloop_seg (gBB 2) 3 4898164778642 393523200 204158097 2 99998 27 S255.down (qloop_seg (gBB 2) 3 4898164778642 393523200 204158097 1 99997 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 4898164778642) (num := 393523200) (den := 204158097) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4898164778642) (num := 393523200) (den := 204158097) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 12592742400 6328901007) O246) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4898164778642) (num := 393523200) (den := 204158097) (n := 98) (pw := 961) (s := 993) H247.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4898164778642) (num := 393523200) (den := 204158097) (n := 97) (pw := 29791) (s := 30784) H248.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4898164778642) (num := 393523200) (den := 204158097) (n := 96) (pw := 923521) (s := 954305) H249.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4898164778642) (num := 393523200) (den := 204158097) (n := 95) (pw := 28629151) (s := 29583456) H250.down E251.down)))))) (qloop_seg (gBB 2) 3 4898164778642 393523200 204158097 13 99984 33 S254.down (qloop_seg (gBB 2) 3 4898164778642 393523200 204158097 24 99960 59 S253.down T252.down))))

private def T257 : PLift (qloop (gBB 1) 2 99701 897 6869796323 290157772800 145564723161 = true) := ⟨by decide +kernel⟩
private def S258 : PLift (segQ (gBB 1) 2 6869796323 290157772800 145564723161 133 631 = true) := ⟨by decide +kernel⟩
private def S259 : PLift (segQ (gBB 1) 2 6869796323 290157772800 145564723161 72 487 = true) := ⟨by decide +kernel⟩
private def S260 : PLift (segQ (gBB 1) 2 6869796323 290157772800 145564723161 45 397 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 1) 2 6869796323 290157772800 145564723161 49 299 = true) := ⟨by decide +kernel⟩
private lemma O262 : gBB 2 33 6869796323 290157772800 145564723161 = true :=
  gBB_succ (k := 1) (J := 299) (by decide +kernel) (qloop_seg (gBB 1) 2 6869796323 290157772800 145564723161 49 99951 299 S261.down (qloop_seg (gBB 1) 2 6869796323 290157772800 145564723161 45 99906 397 S260.down (qloop_seg (gBB 1) 2 6869796323 290157772800 145564723161 72 99834 487 S259.down (qloop_seg (gBB 1) 2 6869796323 290157772800 145564723161 133 99701 631 S258.down T257.down))))

private def H263 : PLift ((gtest 9003958387200 4512506417991 || gBB 2 33 221606333 9003958387200 4512506417991) = true) := ⟨by decide +kernel⟩
private def H264 : PLift ((gtest 279131777433600 139887698957721 || gBB 2 33 7148591 279131777433600 139887698957721) = true) := ⟨by decide +kernel⟩
private def H265 : PLift ((gtest 8653094167872000 4336518667689351 || gBB 2 33 230599 8653094167872000 4336518667689351) = true) := ⟨by decide +kernel⟩
private def E266 : PLift (eloop (gBB 2) 3 31 212963686027 9067430400 4695636231 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T267 : PLift (qloop (gBB 2) 3 99958 113 212963686027 9067430400 4695636231 = true) := ⟨by decide +kernel⟩
private def S268 : PLift (segQ (gBB 2) 3 212963686027 9067430400 4695636231 12 89 = true) := ⟨by decide +kernel⟩
private def S269 : PLift (segQ (gBB 2) 3 212963686027 9067430400 4695636231 18 53 = true) := ⟨by decide +kernel⟩
private def S270 : PLift (segQ (gBB 2) 3 212963686027 9067430400 4695636231 5 43 = true) := ⟨by decide +kernel⟩
private def S271 : PLift (segQ (gBB 2) 3 212963686027 9067430400 4695636231 1 41 = true) := ⟨by decide +kernel⟩
private def S272 : PLift (segQ (gBB 2) 3 212963686027 9067430400 4695636231 4 33 = true) := ⟨by decide +kernel⟩
private def S273 : PLift (segQ (gBB 2) 3 212963686027 9067430400 4695636231 1 29 = true) := ⟨by decide +kernel⟩
private lemma O274 : gBB 3 25 212963686027 9067430400 4695636231 = true :=
  gBB_succ (k := 2) (J := 29) (by decide +kernel) (qloop_seg (gBB 2) 3 212963686027 9067430400 4695636231 1 99999 29 S273.down (qloop_seg (gBB 2) 3 212963686027 9067430400 4695636231 1 99998 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 212963686027) (num := 9067430400) (den := 4695636231) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 212963686027) (num := 9067430400) (den := 4695636231) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 290157772800 145564723161) O262) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 212963686027) (num := 9067430400) (den := 4695636231) (n := 98) (pw := 961) (s := 993) H263.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 212963686027) (num := 9067430400) (den := 4695636231) (n := 97) (pw := 29791) (s := 30784) H264.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 212963686027) (num := 9067430400) (den := 4695636231) (n := 96) (pw := 923521) (s := 954305) H265.down E266.down))))) (qloop_seg (gBB 2) 3 212963686027 9067430400 4695636231 4 99994 33 S272.down (qloop_seg (gBB 2) 3 212963686027 9067430400 4695636231 1 99993 41 S271.down (qloop_seg (gBB 2) 3 212963686027 9067430400 4695636231 5 99988 43 S270.down (qloop_seg (gBB 2) 3 212963686027 9067430400 4695636231 18 99970 53 S269.down (qloop_seg (gBB 2) 3 212963686027 9067430400 4695636231 12 99958 89 S268.down T267.down)))))))

private def C275 : PLift (caseOK 3 3 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C276 : PLift (caseOK 3 3 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C277 : PLift (caseOK 3 3 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C278 : PLift (caseOK 3 3 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C279 : PLift (caseOK 3 3 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C280 : PLift (caseOK 3 3 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH281 : qsR 3 3 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 3 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O256)
    · exact (caseOK_of (q := 23) (e := 2) O274)
    · exact C275.down
    · exact C276.down
    · exact C277.down
    · exact C278.down
    · exact C279.down
    · exact C280.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 3 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS282 : PLift (qsR 3 3 1 1 25 18 = true) := ⟨by decide +kernel⟩
private def X230 : PLift (boxOK 3 3 1 1 = true) := ⟨box_of (qs_cutA 20 (qs_split 21 1 19 QS241.down (qs_split 23 1 18 QH281 QS282.down)) (by decide +kernel))⟩

private def X231 : PLift (boxOK 3 3 1 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 3 3 1 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 3 3 1 4 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 3 3 1 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 3 3 1 6 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 3 3 2 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 3 3 2 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 3 3 2 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 3 3 2 4 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 3 3 2 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def QS284 : PLift (qsR 3 3 3 1 21 1 = true) := ⟨by decide +kernel⟩
private def C285 : PLift (caseOK 3 3 3 1 23 1 = true) := ⟨by decide +kernel⟩
private def C286 : PLift (caseOK 3 3 3 1 23 2 = true) := ⟨by decide +kernel⟩
private def C287 : PLift (caseOK 3 3 3 1 23 3 = true) := ⟨by decide +kernel⟩
private def C288 : PLift (caseOK 3 3 3 1 23 4 = true) := ⟨by decide +kernel⟩
private def C289 : PLift (caseOK 3 3 3 1 23 5 = true) := ⟨by decide +kernel⟩
private def C290 : PLift (caseOK 3 3 3 1 23 6 = true) := ⟨by decide +kernel⟩
private def C291 : PLift (caseOK 3 3 3 1 23 7 = true) := ⟨by decide +kernel⟩
private def C292 : PLift (caseOK 3 3 3 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH293 : qsR 3 3 3 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 3 3 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C285.down
    · exact C286.down
    · exact C287.down
    · exact C288.down
    · exact C289.down
    · exact C290.down
    · exact C291.down
    · exact C292.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 3 3 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS294 : PLift (qsR 3 3 3 1 25 20 = true) := ⟨by decide +kernel⟩
private def X241 : PLift (boxOK 3 3 3 1 = true) := ⟨box_of (qs_cutA 22 (qs_split 21 1 21 QS284.down (qs_split 23 1 20 QH293 QS294.down)) (by decide +kernel))⟩

private def X242 : PLift (boxOK 3 3 3 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 3 3 3 3 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 3 3 3 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 3 3 4 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 3 3 4 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 3 3 4 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 3 3 5 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 3 3 5 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 3 3 5 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 3 3 6 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 3 3 6 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 3 3 7 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def QS296 : PLift (qsR 3 4 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T297 : PLift (qloop (gBB 1) 2 99660 1021 15354748522 129870720000 65126432943 = true) := ⟨by decide +kernel⟩
private def S298 : PLift (segQ (gBB 1) 2 15354748522 129870720000 65126432943 174 673 = true) := ⟨by decide +kernel⟩
private def S299 : PLift (segQ (gBB 1) 2 15354748522 129870720000 65126432943 93 487 = true) := ⟨by decide +kernel⟩
private def S300 : PLift (segQ (gBB 1) 2 15354748522 129870720000 65126432943 73 341 = true) := ⟨by decide +kernel⟩
private lemma O301 : gBB 2 31 15354748522 129870720000 65126432943 = true :=
  gBB_succ (k := 1) (J := 341) (by decide +kernel) (qloop_seg (gBB 1) 2 15354748522 129870720000 65126432943 73 99927 341 S300.down (qloop_seg (gBB 1) 2 15354748522 129870720000 65126432943 93 99834 487 S299.down (qloop_seg (gBB 1) 2 15354748522 129870720000 65126432943 174 99660 673 S298.down T297.down)))

private def H302 : PLift ((gtest 3770579904000 1888666555347 || gBB 2 31 529474086 3770579904000 1888666555347) = true) := ⟨by decide +kernel⟩
private def H303 : PLift ((gtest 109351146240000 54771330105063 || gBB 2 31 18257727 109351146240000 54771330105063) = true) := ⟨by decide +kernel⟩
private def H304 : PLift ((gtest 3171187569984000 1588368573046827 || gBB 2 31 629576 3171187569984000 1588368573046827) = true) := ⟨by decide +kernel⟩
private def E305 : PLift (eloop (gBB 2) 3 29 445287707149 4329024000 2245739067 96 20511149 21243690 = true) := ⟨by decide +kernel⟩
private def T306 : PLift (qloop (gBB 1) 2 99804 589 14364119585 138528768000 69617911077 = true) := ⟨by decide +kernel⟩
private def S307 : PLift (segQ (gBB 1) 2 14364119585 138528768000 69617911077 141 307 = true) := ⟨by decide +kernel⟩
private def S308 : PLift (segQ (gBB 1) 2 14364119585 138528768000 69617911077 55 197 = true) := ⟨by decide +kernel⟩
private lemma O309 : gBB 2 33 14364119585 138528768000 69617911077 = true :=
  gBB_succ (k := 1) (J := 197) (by decide +kernel) (qloop_seg (gBB 1) 2 14364119585 138528768000 69617911077 55 99945 197 S308.down (qloop_seg (gBB 1) 2 14364119585 138528768000 69617911077 141 99804 307 S307.down T306.down))

private def H310 : PLift ((gtest 4298720832000 2158155243387 || gBB 2 33 463358696 4298720832000 2158155243387) = true) := ⟨by decide +kernel⟩
private def H311 : PLift ((gtest 133264674816000 66902812544997 || gBB 2 33 14947054 133264674816000 66902812544997) = true) := ⟨by decide +kernel⟩
private def H312 : PLift ((gtest 4131209248320000 2073987188894907 || gBB 2 33 482163 4131209248320000 2073987188894907) = true) := ⟨by decide +kernel⟩
private def E313 : PLift (eloop (gBB 2) 3 31 445287707149 4329024000 2245739067 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def H314 : PLift ((gtest 181819008000 92075301747 || gBB 2 43 10860675784 181819008000 92075301747) = true) := ⟨by decide +kernel⟩
private def H315 : PLift ((gtest 7458908352000 3775087371627 || gBB 2 43 264894531 7458908352000 3775087371627) = true) := ⟨by decide +kernel⟩
private def H316 : PLift ((gtest 305819571456000 154778582236707 || gBB 2 43 6460842 305819571456000 154778582236707) = true) := ⟨by decide +kernel⟩
private def H317 : PLift ((gtest 12538606758720000 6345921871704987 || gBB 2 43 157581 12538606758720000 6345921871704987) = true) := ⟨by decide +kernel⟩
private def E318 : PLift (eloop (gBB 2) 3 41 445287707149 4329024000 2245739067 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T319 : PLift (qloop (gBB 2) 3 99960 107 445287707149 4329024000 2245739067 = true) := ⟨by decide +kernel⟩
private def S320 : PLift (segQ (gBB 2) 3 445287707149 4329024000 2245739067 20 67 = true) := ⟨by decide +kernel⟩
private def S321 : PLift (segQ (gBB 2) 3 445287707149 4329024000 2245739067 7 53 = true) := ⟨by decide +kernel⟩
private def S322 : PLift (segQ (gBB 2) 3 445287707149 4329024000 2245739067 5 43 = true) := ⟨by decide +kernel⟩
private def S323 : PLift (segQ (gBB 2) 3 445287707149 4329024000 2245739067 4 33 = true) := ⟨by decide +kernel⟩
private def S324 : PLift (segQ (gBB 2) 3 445287707149 4329024000 2245739067 1 27 = true) := ⟨by decide +kernel⟩
private lemma O325 : gBB 3 25 445287707149 4329024000 2245739067 = true :=
  gBB_succ (k := 2) (J := 27) (by decide +kernel) (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 1 99999 27 S324.down (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 1 99998 29 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (q := 29) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 99) (pw := 29) (s := 30) (rec_ok (a := gtest 129870720000 65126432943) O301) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 98) (pw := 841) (s := 871) H302.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 97) (pw := 24389) (s := 25260) H303.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 29) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 96) (pw := 707281) (s := 732541) H304.down E305.down))))) (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 1 99997 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 138528768000 69617911077) O309) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 98) (pw := 961) (s := 993) H310.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 97) (pw := 29791) (s := 30784) H311.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 96) (pw := 923521) (s := 954305) H312.down E313.down))))) (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 4 99993 33 S323.down (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 1 99992 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 99) (pw := 41) (s := 42) H314.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 98) (pw := 1681) (s := 1723) H315.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 97) (pw := 68921) (s := 70644) H316.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 445287707149) (num := 4329024000) (den := 2245739067) (n := 96) (pw := 2825761) (s := 2896405) H317.down E318.down))))) (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 5 99987 43 S322.down (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 7 99980 53 S321.down (qloop_seg (gBB 2) 3 445287707149 4329024000 2245739067 20 99960 67 S320.down T319.down))))))))

private def T326 : PLift (qloop (gBB 1) 2 99725 855 624526938 3191933696000 1601211954771 = true) := ⟨by decide +kernel⟩
private def S327 : PLift (segQ (gBB 1) 2 624526938 3191933696000 1601211954771 101 653 = true) := ⟨by decide +kernel⟩
private def S328 : PLift (segQ (gBB 1) 2 624526938 3191933696000 1601211954771 174 305 = true) := ⟨by decide +kernel⟩
private lemma O329 : gBB 2 33 624526938 3191933696000 1601211954771 = true :=
  gBB_succ (k := 1) (J := 305) (by decide +kernel) (qloop_seg (gBB 1) 2 624526938 3191933696000 1601211954771 174 99826 305 S328.down (qloop_seg (gBB 1) 2 624526938 3191933696000 1601211954771 101 99725 653 S327.down T326.down))

private def H330 : PLift ((gtest 99049692504000 49637570597901 || gBB 2 33 20146030 99049692504000 49637570597901) = true) := ⟨by decide +kernel⟩
private def H331 : PLift ((gtest 3070640215552000 1538764688534931 || gBB 2 33 649871 3070640215552000 1538764688534931) = true) := ⟨by decide +kernel⟩
private def E332 : PLift (eloop (gBB 2) 3 31 19360335093 99747928000 51651998541 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T333 : PLift (qloop (gBB 2) 3 99958 113 19360335093 99747928000 51651998541 = true) := ⟨by decide +kernel⟩
private def S334 : PLift (segQ (gBB 2) 3 19360335093 99747928000 51651998541 20 73 = true) := ⟨by decide +kernel⟩
private def S335 : PLift (segQ (gBB 2) 3 19360335093 99747928000 51651998541 7 59 = true) := ⟨by decide +kernel⟩
private def S336 : PLift (segQ (gBB 2) 3 19360335093 99747928000 51651998541 8 43 = true) := ⟨by decide +kernel⟩
private def S337 : PLift (segQ (gBB 2) 3 19360335093 99747928000 51651998541 5 33 = true) := ⟨by decide +kernel⟩
private def S338 : PLift (segQ (gBB 2) 3 19360335093 99747928000 51651998541 1 29 = true) := ⟨by decide +kernel⟩
private lemma O339 : gBB 3 25 19360335093 99747928000 51651998541 = true :=
  gBB_succ (k := 2) (J := 29) (by decide +kernel) (qloop_seg (gBB 2) 3 19360335093 99747928000 51651998541 1 99999 29 S338.down (qloop_seg (gBB 2) 3 19360335093 99747928000 51651998541 1 99998 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 19360335093) (num := 99747928000) (den := 51651998541) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 19360335093) (num := 99747928000) (den := 51651998541) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 3191933696000 1601211954771) O329) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 19360335093) (num := 99747928000) (den := 51651998541) (n := 98) (pw := 961) (s := 993) H330.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 19360335093) (num := 99747928000) (den := 51651998541) (n := 97) (pw := 29791) (s := 30784) H331.down E332.down)))) (qloop_seg (gBB 2) 3 19360335093 99747928000 51651998541 5 99993 33 S337.down (qloop_seg (gBB 2) 3 19360335093 99747928000 51651998541 8 99985 43 S336.down (qloop_seg (gBB 2) 3 19360335093 99747928000 51651998541 7 99978 59 S335.down (qloop_seg (gBB 2) 3 19360335093 99747928000 51651998541 20 99958 73 S334.down T333.down))))))

private def C340 : PLift (caseOK 3 4 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C341 : PLift (caseOK 3 4 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C342 : PLift (caseOK 3 4 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C343 : PLift (caseOK 3 4 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C344 : PLift (caseOK 3 4 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C345 : PLift (caseOK 3 4 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH346 : qsR 3 4 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O325)
    · exact (caseOK_of (q := 23) (e := 2) O339)
    · exact C340.down
    · exact C341.down
    · exact C342.down
    · exact C343.down
    · exact C344.down
    · exact C345.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 4 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS347 : PLift (qsR 3 4 1 1 25 18 = true) := ⟨by decide +kernel⟩
private def X254 : PLift (boxOK 3 4 1 1 = true) := ⟨box_of (qs_cutA 20 (qs_split 21 1 19 QS296.down (qs_split 23 1 18 QH346 QS347.down)) (by decide +kernel))⟩

private def QS349 : PLift (qsR 3 4 1 2 21 1 = true) := ⟨by decide +kernel⟩
private def C350 : PLift (caseOK 3 4 1 2 23 1 = true) := ⟨by decide +kernel⟩
private def C351 : PLift (caseOK 3 4 1 2 23 2 = true) := ⟨by decide +kernel⟩
private def C352 : PLift (caseOK 3 4 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C353 : PLift (caseOK 3 4 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C354 : PLift (caseOK 3 4 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C355 : PLift (caseOK 3 4 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C356 : PLift (caseOK 3 4 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C357 : PLift (caseOK 3 4 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH358 : qsR 3 4 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C350.down
    · exact C351.down
    · exact C352.down
    · exact C353.down
    · exact C354.down
    · exact C355.down
    · exact C356.down
    · exact C357.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 4 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS359 : PLift (qsR 3 4 1 2 25 19 = true) := ⟨by decide +kernel⟩
private def X255 : PLift (boxOK 3 4 1 2 = true) := ⟨box_of (qs_cutA 21 (qs_split 21 1 20 QS349.down (qs_split 23 1 19 QH358 QS359.down)) (by decide +kernel))⟩

private def X256 : PLift (boxOK 3 4 1 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 3 4 1 4 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 3 4 1 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def QS361 : PLift (qsR 3 4 2 1 21 1 = true) := ⟨by decide +kernel⟩
private def C362 : PLift (caseOK 3 4 2 1 23 1 = true) := ⟨by decide +kernel⟩
private def C363 : PLift (caseOK 3 4 2 1 23 2 = true) := ⟨by decide +kernel⟩
private def C364 : PLift (caseOK 3 4 2 1 23 3 = true) := ⟨by decide +kernel⟩
private def C365 : PLift (caseOK 3 4 2 1 23 4 = true) := ⟨by decide +kernel⟩
private def C366 : PLift (caseOK 3 4 2 1 23 5 = true) := ⟨by decide +kernel⟩
private def C367 : PLift (caseOK 3 4 2 1 23 6 = true) := ⟨by decide +kernel⟩
private def C368 : PLift (caseOK 3 4 2 1 23 7 = true) := ⟨by decide +kernel⟩
private def C369 : PLift (caseOK 3 4 2 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH370 : qsR 3 4 2 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 2 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C362.down
    · exact C363.down
    · exact C364.down
    · exact C365.down
    · exact C366.down
    · exact C367.down
    · exact C368.down
    · exact C369.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 4 2 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS371 : PLift (qsR 3 4 2 1 25 20 = true) := ⟨by decide +kernel⟩
private def X259 : PLift (boxOK 3 4 2 1 = true) := ⟨box_of (qs_cutA 22 (qs_split 21 1 21 QS361.down (qs_split 23 1 20 QH370 QS371.down)) (by decide +kernel))⟩

private def X260 : PLift (boxOK 3 4 2 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 3 4 2 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 3 4 2 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def QS373 : PLift (qsR 3 4 3 1 21 1 = true) := ⟨by decide +kernel⟩
private def T374 : PLift (qloop (gBB 2) 3 99953 127 2634838503 735934080000 379529902323 = true) := ⟨by decide +kernel⟩
private def S375 : PLift (segQ (gBB 2) 3 2634838503 735934080000 379529902323 27 73 = true) := ⟨by decide +kernel⟩
private def S376 : PLift (segQ (gBB 2) 3 2634838503 735934080000 379529902323 20 33 = true) := ⟨by decide +kernel⟩
private lemma O377 : gBB 3 25 2634838503 735934080000 379529902323 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 2634838503 735934080000 379529902323 20 99980 33 S376.down (qloop_seg (gBB 2) 3 2634838503 735934080000 379529902323 27 99953 73 S375.down T374.down))

private def C378 : PLift (caseOK 3 4 3 1 23 2 = true) := ⟨by decide +kernel⟩
private def C379 : PLift (caseOK 3 4 3 1 23 3 = true) := ⟨by decide +kernel⟩
private def C380 : PLift (caseOK 3 4 3 1 23 4 = true) := ⟨by decide +kernel⟩
private def C381 : PLift (caseOK 3 4 3 1 23 5 = true) := ⟨by decide +kernel⟩
private def C382 : PLift (caseOK 3 4 3 1 23 6 = true) := ⟨by decide +kernel⟩
private def C383 : PLift (caseOK 3 4 3 1 23 7 = true) := ⟨by decide +kernel⟩
private def C384 : PLift (caseOK 3 4 3 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH385 : qsR 3 4 3 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 3 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O377)
    · exact C378.down
    · exact C379.down
    · exact C380.down
    · exact C381.down
    · exact C382.down
    · exact C383.down
    · exact C384.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 4 3 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS386 : PLift (qsR 3 4 3 1 25 20 = true) := ⟨by decide +kernel⟩
private def X263 : PLift (boxOK 3 4 3 1 = true) := ⟨box_of (qs_cutA 22 (qs_split 21 1 21 QS373.down (qs_split 23 1 20 QH385 QS386.down)) (by decide +kernel))⟩

private def X264 : PLift (boxOK 3 4 3 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 3 4 3 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 3 4 4 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 3 4 4 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 3 4 4 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 3 4 5 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 3 4 5 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 3 4 6 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 3 5 1 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 3 5 1 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 3 5 1 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 3 5 1 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 3 5 2 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 3 5 2 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 3 5 2 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 3 5 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 3 5 3 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 3 5 3 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 3 5 3 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 3 5 4 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 3 5 4 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 3 5 5 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def QS388 : PLift (qsR 3 6 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def C389 : PLift (caseOK 3 6 1 1 23 1 = true) := ⟨by decide +kernel⟩
private def C390 : PLift (caseOK 3 6 1 1 23 2 = true) := ⟨by decide +kernel⟩
private def C391 : PLift (caseOK 3 6 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C392 : PLift (caseOK 3 6 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C393 : PLift (caseOK 3 6 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C394 : PLift (caseOK 3 6 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C395 : PLift (caseOK 3 6 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C396 : PLift (caseOK 3 6 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH397 : qsR 3 6 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 6 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C389.down
    · exact C390.down
    · exact C391.down
    · exact C392.down
    · exact C393.down
    · exact C394.down
    · exact C395.down
    · exact C396.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 6 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS398 : PLift (qsR 3 6 1 1 25 18 = true) := ⟨by decide +kernel⟩
private def X286 : PLift (boxOK 3 6 1 1 = true) := ⟨box_of (qs_cutA 20 (qs_split 21 1 19 QS388.down (qs_split 23 1 18 QH397 QS398.down)) (by decide +kernel))⟩

private def X287 : PLift (boxOK 3 6 1 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 3 6 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 3 6 1 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 3 6 2 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X291 : PLift (boxOK 3 6 2 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 3 6 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 3 6 3 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 3 6 3 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 3 6 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 3 7 1 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X297 : PLift (boxOK 3 7 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X298 : PLift (boxOK 3 7 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 3 7 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 3 7 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 3 7 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 3 8 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 3 8 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 3 8 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 3 9 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 4 1 1 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 4 1 1 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 4 1 1 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 4 1 1 4 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 4 1 1 5 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 4 1 1 6 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 4 1 1 7 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 4 1 2 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 4 1 2 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 4 1 2 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 4 1 2 4 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 4 1 2 5 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 4 1 2 6 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 4 1 3 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 4 1 3 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 4 1 3 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 4 1 3 4 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 4 1 3 5 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 4 1 3 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 4 1 4 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 4 1 4 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 4 1 4 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 4 1 4 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 4 1 4 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 4 1 5 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 4 1 5 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 4 1 5 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 4 1 5 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 4 1 6 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 4 1 6 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 4 1 6 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 4 1 7 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 4 1 7 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 4 1 8 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 4 2 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 4 2 1 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 4 2 1 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 4 2 1 4 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 4 2 1 5 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 4 2 1 6 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 4 2 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 4 2 2 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 4 2 2 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 4 2 2 4 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 4 2 2 5 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 4 2 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 4 2 3 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 4 2 3 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 4 2 3 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 4 2 3 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 4 2 3 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 4 2 4 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 4 2 4 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 4 2 4 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 4 2 4 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 4 2 5 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 4 2 5 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 4 2 5 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 4 2 6 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 4 2 6 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 4 2 7 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 4 3 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 4 3 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 4 3 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 4 3 1 4 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 4 3 1 5 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 4 3 1 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 4 3 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 4 3 2 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 4 3 2 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 4 3 2 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 4 3 2 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 4 3 3 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 4 3 3 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 4 3 3 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 4 3 3 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 4 3 4 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 4 3 4 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 4 3 4 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 4 3 5 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 4 3 5 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 4 3 6 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 4 4 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 4 4 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 4 4 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 4 4 1 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 4 4 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 4 4 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 4 4 2 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 4 4 2 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 4 4 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X397 : PLift (boxOK 4 4 3 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X398 : PLift (boxOK 4 4 3 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 4 4 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 4 4 4 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 4 4 4 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 4 4 5 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 4 5 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 4 5 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 4 5 1 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X406 : PLift (boxOK 4 5 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X407 : PLift (boxOK 4 5 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X408 : PLift (boxOK 4 5 2 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X409 : PLift (boxOK 4 5 2 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X410 : PLift (boxOK 4 5 3 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X411 : PLift (boxOK 4 5 3 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X412 : PLift (boxOK 4 5 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X413 : PLift (boxOK 4 5 5 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X414 : PLift (boxOK 4 6 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X415 : PLift (boxOK 4 6 1 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X416 : PLift (boxOK 4 6 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X417 : PLift (boxOK 4 6 2 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X418 : PLift (boxOK 4 6 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X419 : PLift (boxOK 4 6 3 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X420 : PLift (boxOK 4 6 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X421 : PLift (boxOK 4 7 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X422 : PLift (boxOK 4 7 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X423 : PLift (boxOK 4 7 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X424 : PLift (boxOK 4 7 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X425 : PLift (boxOK 4 7 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X426 : PLift (boxOK 4 8 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X427 : PLift (boxOK 4 8 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X428 : PLift (boxOK 4 8 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X429 : PLift (boxOK 4 9 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X430 : PLift (boxOK 5 1 1 1 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X431 : PLift (boxOK 5 1 1 2 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X432 : PLift (boxOK 5 1 1 3 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X433 : PLift (boxOK 5 1 1 4 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X434 : PLift (boxOK 5 1 1 5 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X435 : PLift (boxOK 5 1 1 6 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X436 : PLift (boxOK 5 1 1 7 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X437 : PLift (boxOK 5 1 2 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X438 : PLift (boxOK 5 1 2 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X439 : PLift (boxOK 5 1 2 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X440 : PLift (boxOK 5 1 2 4 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X441 : PLift (boxOK 5 1 2 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X442 : PLift (boxOK 5 1 2 6 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X443 : PLift (boxOK 5 1 3 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X444 : PLift (boxOK 5 1 3 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X445 : PLift (boxOK 5 1 3 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X446 : PLift (boxOK 5 1 3 4 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X447 : PLift (boxOK 5 1 3 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X448 : PLift (boxOK 5 1 4 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X449 : PLift (boxOK 5 1 4 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X450 : PLift (boxOK 5 1 4 3 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X451 : PLift (boxOK 5 1 4 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X452 : PLift (boxOK 5 1 5 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X453 : PLift (boxOK 5 1 5 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X454 : PLift (boxOK 5 1 5 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X455 : PLift (boxOK 5 1 6 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X456 : PLift (boxOK 5 1 6 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X457 : PLift (boxOK 5 1 6 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X458 : PLift (boxOK 5 1 7 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X459 : PLift (boxOK 5 1 7 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X460 : PLift (boxOK 5 1 8 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X461 : PLift (boxOK 5 2 1 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X462 : PLift (boxOK 5 2 1 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X463 : PLift (boxOK 5 2 1 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X464 : PLift (boxOK 5 2 1 4 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X465 : PLift (boxOK 5 2 1 5 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X466 : PLift (boxOK 5 2 1 6 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X467 : PLift (boxOK 5 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X468 : PLift (boxOK 5 2 2 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X469 : PLift (boxOK 5 2 2 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X470 : PLift (boxOK 5 2 2 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X471 : PLift (boxOK 5 2 2 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X472 : PLift (boxOK 5 2 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X473 : PLift (boxOK 5 2 3 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X474 : PLift (boxOK 5 2 3 3 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X475 : PLift (boxOK 5 2 3 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X476 : PLift (boxOK 5 2 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X477 : PLift (boxOK 5 2 4 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X478 : PLift (boxOK 5 2 4 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X479 : PLift (boxOK 5 2 5 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X480 : PLift (boxOK 5 2 5 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X481 : PLift (boxOK 5 2 5 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X482 : PLift (boxOK 5 2 6 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X483 : PLift (boxOK 5 2 6 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X484 : PLift (boxOK 5 2 7 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X485 : PLift (boxOK 5 3 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X486 : PLift (boxOK 5 3 1 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X487 : PLift (boxOK 5 3 1 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X488 : PLift (boxOK 5 3 1 4 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X489 : PLift (boxOK 5 3 1 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X490 : PLift (boxOK 5 3 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X491 : PLift (boxOK 5 3 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X492 : PLift (boxOK 5 3 2 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X493 : PLift (boxOK 5 3 2 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X494 : PLift (boxOK 5 3 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X495 : PLift (boxOK 5 3 3 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X496 : PLift (boxOK 5 3 3 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X497 : PLift (boxOK 5 3 3 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X498 : PLift (boxOK 5 3 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X499 : PLift (boxOK 5 3 4 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X500 : PLift (boxOK 5 3 4 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X501 : PLift (boxOK 5 3 5 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X502 : PLift (boxOK 5 3 5 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X503 : PLift (boxOK 5 3 6 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X504 : PLift (boxOK 5 4 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X505 : PLift (boxOK 5 4 1 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X506 : PLift (boxOK 5 4 1 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X507 : PLift (boxOK 5 4 1 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X508 : PLift (boxOK 5 4 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X509 : PLift (boxOK 5 4 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X510 : PLift (boxOK 5 4 2 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X511 : PLift (boxOK 5 4 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X512 : PLift (boxOK 5 4 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X513 : PLift (boxOK 5 4 3 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X514 : PLift (boxOK 5 4 3 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X515 : PLift (boxOK 5 4 4 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X516 : PLift (boxOK 5 4 4 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X517 : PLift (boxOK 5 4 5 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X518 : PLift (boxOK 5 5 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X519 : PLift (boxOK 5 5 1 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X520 : PLift (boxOK 5 5 1 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X521 : PLift (boxOK 5 5 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X522 : PLift (boxOK 5 5 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X523 : PLift (boxOK 5 5 2 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X524 : PLift (boxOK 5 5 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X525 : PLift (boxOK 5 5 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X526 : PLift (boxOK 5 5 3 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X527 : PLift (boxOK 5 5 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X528 : PLift (boxOK 5 6 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X529 : PLift (boxOK 5 6 1 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X530 : PLift (boxOK 5 6 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X531 : PLift (boxOK 5 6 2 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X532 : PLift (boxOK 5 6 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X533 : PLift (boxOK 5 6 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X534 : PLift (boxOK 5 7 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X535 : PLift (boxOK 5 7 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X536 : PLift (boxOK 5 7 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X537 : PLift (boxOK 5 8 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def QS400 : PLift (qsR 6 1 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T401 : PLift (qloop (gBB 0) 1 93527 31081 966027142 2070221045760 1035167601897 = true) := ⟨by decide +kernel⟩
private def S402 : PLift (segQ (gBB 0) 1 966027142 2070221045760 1035167601897 6473 18135 = true) := ⟨by decide +kernel⟩
private lemma O403 : gBB 1 735 966027142 2070221045760 1035167601897 = true :=
  gBB_succ (k := 0) (J := 18135) (by decide +kernel) (qloop_seg (gBB 0) 1 966027142 2070221045760 1035167601897 6473 93527 18135 S402.down T401.down)

private def H404 : PLift ((gtest 1517474847006720 758777852190501 || gBB 1 735 1317908 1517474847006720 758777852190501) = true) := ⟨by decide +kernel⟩
private def E405 : PLift (eloop (gBB 1) 2 733 708097895120 2820464640 1412234109 98 393832837 394370860 = true) := ⟨by decide +kernel⟩
private def T406 : PLift (qloop (gBB 0) 1 92447 30211 958183890 2087143833600 1043641006551 = true) := ⟨by decide +kernel⟩
private def S407 : PLift (segQ (gBB 0) 1 958183890 2087143833600 1043641006551 884 28443 = true) := ⟨by decide +kernel⟩
private def S408 : PLift (segQ (gBB 0) 1 958183890 2087143833600 1043641006551 6669 15105 = true) := ⟨by decide +kernel⟩
private lemma O409 : gBB 1 741 958183890 2087143833600 1043641006551 = true :=
  gBB_succ (k := 0) (J := 15105) (by decide +kernel) (qloop_seg (gBB 0) 1 958183890 2087143833600 1043641006551 6669 93331 15105 S408.down (qloop_seg (gBB 0) 1 958183890 2087143833600 1043641006551 884 92447 28443 S407.down T406.down))

private def H410 : PLift ((gtest 1542402113495040 771250703841189 || gBB 1 741 1296595 1542402113495040 771250703841189) = true) := ⟨by decide +kernel⟩
private def E411 : PLift (eloop (gBB 1) 2 739 708097895120 2820464640 1412234109 98 403583419 404130280 = true) := ⟨by decide +kernel⟩
private def T412 : PLift (qloop (gBB 0) 1 94305 22781 942873362 2120989409280 1060587815859 = true) := ⟨by decide +kernel⟩
private def S413 : PLift (segQ (gBB 0) 1 942873362 2120989409280 1060587815859 5695 11391 = true) := ⟨by decide +kernel⟩
private lemma O414 : gBB 1 753 942873362 2120989409280 1060587815859 = true :=
  gBB_succ (k := 0) (J := 11391) (by decide +kernel) (qloop_seg (gBB 0) 1 942873362 2120989409280 1060587815859 5695 94305 11391 S413.down T412.down)

private def H415 : PLift ((gtest 1592865866833920 796501449710109 || gBB 1 753 1255490 1592865866833920 796501449710109) = true) := ⟨by decide +kernel⟩
private def E416 : PLift (eloop (gBB 1) 2 751 708097895120 2820464640 1412234109 98 423564751 424129504 = true) := ⟨by decide +kernel⟩
private def T417 : PLift (qloop (gBB 1) 2 99295 2115 708097895120 2820464640 1412234109 = true) := ⟨by decide +kernel⟩
private def S418 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 229 1657 = true) := ⟨by decide +kernel⟩
private def S419 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 100 1457 = true) := ⟨by decide +kernel⟩
private def S420 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 68 1321 = true) := ⟨by decide +kernel⟩
private def S421 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 60 1201 = true) := ⟨by decide +kernel⟩
private def S422 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 57 1087 = true) := ⟨by decide +kernel⟩
private def S423 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 39 1009 = true) := ⟨by decide +kernel⟩
private def S424 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 51 907 = true) := ⟨by decide +kernel⟩
private def S425 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 24 859 = true) := ⟨by decide +kernel⟩
private def S426 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 15 829 = true) := ⟨by decide +kernel⟩
private def S427 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 9 811 = true) := ⟨by decide +kernel⟩
private def S428 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 12 787 = true) := ⟨by decide +kernel⟩
private def S429 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 17 753 = true) := ⟨by decide +kernel⟩
private def S430 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 5 741 = true) := ⟨by decide +kernel⟩
private def S431 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 2 735 = true) := ⟨by decide +kernel⟩
private def S432 : PLift (segQ (gBB 1) 2 708097895120 2820464640 1412234109 14 705 = true) := ⟨by decide +kernel⟩
private lemma O433 : gBB 2 33 708097895120 2820464640 1412234109 = true :=
  gBB_succ (k := 1) (J := 705) (by decide +kernel) (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 14 99986 705 S432.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 1 99985 733 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (q := 733) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 733) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (n := 99) (pw := 733) (s := 734) (rec_ok (a := gtest 2070221045760 1035167601897) O403) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 733) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (n := 98) (pw := 537289) (s := 538023) H404.down E405.down))) (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 2 99983 735 S431.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 1 99982 739 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (q := 739) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 739) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (n := 99) (pw := 739) (s := 740) (rec_ok (a := gtest 2087143833600 1043641006551) O409) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 739) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (n := 98) (pw := 546121) (s := 546861) H410.down E411.down))) (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 5 99977 741 S430.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 1 99976 751 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (q := 751) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 751) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (n := 99) (pw := 751) (s := 752) (rec_ok (a := gtest 2120989409280 1060587815859) O414) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 751) (cap := 708097895120) (num := 2820464640) (den := 1412234109) (n := 98) (pw := 564001) (s := 564753) H415.down E416.down))) (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 17 99959 753 S429.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 12 99947 787 S428.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 9 99938 811 S427.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 15 99923 829 S426.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 24 99899 859 S425.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 51 99848 907 S424.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 39 99809 1009 S423.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 57 99752 1087 S422.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 60 99692 1201 S421.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 68 99624 1321 S420.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 100 99524 1457 S419.down (qloop_seg (gBB 1) 2 708097895120 2820464640 1412234109 229 99295 1657 S418.down T417.down))))))))))))))))))

private def H434 : PLift ((gtest 87522543360 43779257379 || gBB 2 33 22841867584 87522543360 43779257379) = true) := ⟨by decide +kernel⟩
private def H435 : PLift ((gtest 2713286983680 1357156978749 || gBB 2 33 736834438 2713286983680 1357156978749) = true) := ⟨by decide +kernel⟩
private def H436 : PLift ((gtest 84111984633600 42071866341219 || gBB 2 33 23768852 84111984633600 42071866341219) = true) := ⟨by decide +kernel⟩
private def H437 : PLift ((gtest 2607471611781120 1304227856577789 || gBB 2 33 766737 2607471611781120 1304227856577789) = true) := ⟨by decide +kernel⟩
private def E438 : PLift (eloop (gBB 2) 3 31 21951034748729 88139520 45555939 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T439 : PLift (qloop (gBB 2) 3 99956 119 21951034748729 88139520 45555939 = true) := ⟨by decide +kernel⟩
private def S440 : PLift (segQ (gBB 2) 3 21951034748729 88139520 45555939 24 71 = true) := ⟨by decide +kernel⟩
private def S441 : PLift (segQ (gBB 2) 3 21951034748729 88139520 45555939 5 61 = true) := ⟨by decide +kernel⟩
private def S442 : PLift (segQ (gBB 2) 3 21951034748729 88139520 45555939 1 59 = true) := ⟨by decide +kernel⟩
private def S443 : PLift (segQ (gBB 2) 3 21951034748729 88139520 45555939 6 47 = true) := ⟨by decide +kernel⟩
private def S444 : PLift (segQ (gBB 2) 3 21951034748729 88139520 45555939 7 33 = true) := ⟨by decide +kernel⟩
private lemma O445 : gBB 3 25 21951034748729 88139520 45555939 = true :=
  gBB_succ (k := 2) (J := 31) (by decide +kernel) (qloop_seg (gBB 2) 3 21951034748729 88139520 45555939 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 21951034748729) (num := 88139520) (den := 45555939) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21951034748729) (num := 88139520) (den := 45555939) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 2820464640 1412234109) O433) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21951034748729) (num := 88139520) (den := 45555939) (n := 98) (pw := 961) (s := 993) H434.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21951034748729) (num := 88139520) (den := 45555939) (n := 97) (pw := 29791) (s := 30784) H435.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21951034748729) (num := 88139520) (den := 45555939) (n := 96) (pw := 923521) (s := 954305) H436.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 21951034748729) (num := 88139520) (den := 45555939) (n := 95) (pw := 28629151) (s := 29583456) H437.down E438.down)))))) (qloop_seg (gBB 2) 3 21951034748729 88139520 45555939 7 99992 33 S444.down (qloop_seg (gBB 2) 3 21951034748729 88139520 45555939 6 99986 47 S443.down (qloop_seg (gBB 2) 3 21951034748729 88139520 45555939 1 99985 59 S442.down (qloop_seg (gBB 2) 3 21951034748729 88139520 45555939 5 99980 61 S441.down (qloop_seg (gBB 2) 3 21951034748729 88139520 45555939 24 99956 71 S440.down T439.down))))))

private def H446 : PLift ((gtest 85297020480 42959250477 || gBB 2 43 23277873540 85297020480 42959250477) = true) := ⟨by decide +kernel⟩
private def H447 : PLift ((gtest 3499208721120 1761329269557 || gBB 2 43 567753013 3499208721120 1761329269557) = true) := ⟨by decide +kernel⟩
private def H448 : PLift ((gtest 143469588447360 72214500051837 || gBB 2 43 13847634 143469588447360 72214500051837) = true) := ⟨by decide +kernel⟩
private def H449 : PLift ((gtest 5882255157223200 2960794502125317 || gBB 2 43 337747 5882255157223200 2960794502125317) = true) := ⟨by decide +kernel⟩
private def E450 : PLift (eloop (gBB 2) 3 41 954392815162 2030881440 1047786597 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def H451 : PLift ((gtest 125914649280 63914982417 || gBB 2 63 15645783855 125914649280 63914982417) = true) := ⟨by decide +kernel⟩
private def H452 : PLift ((gtest 7682824487520 3898813927437 || gBB 2 63 256488259 7682824487520 3898813927437) = true) := ⟨by decide +kernel⟩
private def H453 : PLift ((gtest 468654324620160 237827649573657 || gBB 2 63 4204725 468654324620160 237827649573657) = true) := ⟨by decide +kernel⟩
private def E454 : PLift (eloop (gBB 2) 3 61 954392815162 2030881440 1047786597 97 13845841 14076605 = true) := ⟨by decide +kernel⟩
private def T455 : PLift (qloop (gBB 2) 3 99953 127 954392815162 2030881440 1047786597 = true) := ⟨by decide +kernel⟩
private def S456 : PLift (segQ (gBB 2) 3 954392815162 2030881440 1047786597 22 83 = true) := ⟨by decide +kernel⟩
private def S457 : PLift (segQ (gBB 2) 3 954392815162 2030881440 1047786597 10 63 = true) := ⟨by decide +kernel⟩
private def S458 : PLift (segQ (gBB 2) 3 954392815162 2030881440 1047786597 4 53 = true) := ⟨by decide +kernel⟩
private def S459 : PLift (segQ (gBB 2) 3 954392815162 2030881440 1047786597 3 47 = true) := ⟨by decide +kernel⟩
private def S460 : PLift (segQ (gBB 2) 3 954392815162 2030881440 1047786597 2 43 = true) := ⟨by decide +kernel⟩
private def S461 : PLift (segQ (gBB 2) 3 954392815162 2030881440 1047786597 4 33 = true) := ⟨by decide +kernel⟩
private lemma O462 : gBB 3 25 954392815162 2030881440 1047786597 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 4 99996 33 S461.down (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (n := 99) (pw := 41) (s := 42) H446.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (n := 98) (pw := 1681) (s := 1723) H447.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (n := 97) (pw := 68921) (s := 70644) H448.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (n := 96) (pw := 2825761) (s := 2896405) H449.down E450.down))))) (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 2 99993 43 S460.down (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 3 99990 47 S459.down (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 4 99986 53 S458.down (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 1 99985 61 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (q := 61) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (n := 99) (pw := 61) (s := 62) H451.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (n := 98) (pw := 3721) (s := 3783) H452.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 954392815162) (num := 2030881440) (den := 1047786597) (n := 97) (pw := 226981) (s := 230764) H453.down E454.down)))) (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 10 99975 63 S457.down (qloop_seg (gBB 2) 3 954392815162 2030881440 1047786597 22 99953 83 S456.down T455.down))))))))

private def C463 : PLift (caseOK 6 1 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C464 : PLift (caseOK 6 1 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C465 : PLift (caseOK 6 1 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C466 : PLift (caseOK 6 1 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C467 : PLift (caseOK 6 1 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C468 : PLift (caseOK 6 1 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH469 : qsR 6 1 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 1 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O445)
    · exact (caseOK_of (q := 23) (e := 2) O462)
    · exact C463.down
    · exact C464.down
    · exact C465.down
    · exact C466.down
    · exact C467.down
    · exact C468.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 1 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS470 : PLift (qsR 6 1 1 1 25 19 = true) := ⟨by decide +kernel⟩
private def X538 : PLift (boxOK 6 1 1 1 = true) := ⟨box_of (qs_cutA 21 (qs_split 21 1 20 QS400.down (qs_split 23 1 19 QH469 QS470.down)) (by decide +kernel))⟩

private def X539 : PLift (boxOK 6 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def QS472 : PLift (qsR 6 1 1 3 21 1 = true) := ⟨by decide +kernel⟩
private def T473 : PLift (qloop (gBB 2) 3 99951 131 60806190439 31906506240 16445693979 = true) := ⟨by decide +kernel⟩
private def S474 : PLift (segQ (gBB 2) 3 60806190439 31906506240 16445693979 30 71 = true) := ⟨by decide +kernel⟩
private def S475 : PLift (segQ (gBB 2) 3 60806190439 31906506240 16445693979 19 33 = true) := ⟨by decide +kernel⟩
private lemma O476 : gBB 3 25 60806190439 31906506240 16445693979 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 60806190439 31906506240 16445693979 19 99981 33 S475.down (qloop_seg (gBB 2) 3 60806190439 31906506240 16445693979 30 99951 71 S474.down T473.down))

private def T477 : PLift (qloop (gBB 2) 3 99948 139 2643747410 735179081280 378250961517 = true) := ⟨by decide +kernel⟩
private def S478 : PLift (segQ (gBB 2) 3 2643747410 735179081280 378250961517 28 83 = true) := ⟨by decide +kernel⟩
private def S479 : PLift (segQ (gBB 2) 3 2643747410 735179081280 378250961517 24 35 = true) := ⟨by decide +kernel⟩
private lemma O480 : gBB 3 25 2643747410 735179081280 378250961517 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 2643747410 735179081280 378250961517 24 99976 35 S479.down (qloop_seg (gBB 2) 3 2643747410 735179081280 378250961517 28 99948 83 S478.down T477.down))

private def C481 : PLift (caseOK 6 1 1 3 23 3 = true) := ⟨by decide +kernel⟩
private def C482 : PLift (caseOK 6 1 1 3 23 4 = true) := ⟨by decide +kernel⟩
private def C483 : PLift (caseOK 6 1 1 3 23 5 = true) := ⟨by decide +kernel⟩
private def C484 : PLift (caseOK 6 1 1 3 23 6 = true) := ⟨by decide +kernel⟩
private def C485 : PLift (caseOK 6 1 1 3 23 7 = true) := ⟨by decide +kernel⟩
private def C486 : PLift (caseOK 6 1 1 3 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH487 : qsR 6 1 1 3 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 1 1 3 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O476)
    · exact (caseOK_of (q := 23) (e := 2) O480)
    · exact C481.down
    · exact C482.down
    · exact C483.down
    · exact C484.down
    · exact C485.down
    · exact C486.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 1 1 3 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS488 : PLift (qsR 6 1 1 3 25 21 = true) := ⟨by decide +kernel⟩
private def X540 : PLift (boxOK 6 1 1 3 = true) := ⟨box_of (qs_cutA 23 (qs_split 21 1 22 QS472.down (qs_split 23 1 21 QH487 QS488.down)) (by decide +kernel))⟩

private def X541 : PLift (boxOK 6 1 1 4 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X542 : PLift (boxOK 6 1 1 5 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X543 : PLift (boxOK 6 1 1 6 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X544 : PLift (boxOK 6 1 1 7 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X545 : PLift (boxOK 6 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X546 : PLift (boxOK 6 1 2 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X547 : PLift (boxOK 6 1 2 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X548 : PLift (boxOK 6 1 2 4 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X549 : PLift (boxOK 6 1 2 5 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X550 : PLift (boxOK 6 1 2 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS490 : PLift (qsR 6 1 3 1 21 1 = true) := ⟨by decide +kernel⟩
private def T491 : PLift (qloop (gBB 2) 3 99946 145 129887779578 14983718400 7698953691 = true) := ⟨by decide +kernel⟩
private def S492 : PLift (segQ (gBB 2) 3 129887779578 14983718400 7698953691 24 97 = true) := ⟨by decide +kernel⟩
private def S493 : PLift (segQ (gBB 2) 3 129887779578 14983718400 7698953691 15 67 = true) := ⟨by decide +kernel⟩
private def S494 : PLift (segQ (gBB 2) 3 129887779578 14983718400 7698953691 15 37 = true) := ⟨by decide +kernel⟩
private lemma O495 : gBB 3 25 129887779578 14983718400 7698953691 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 129887779578 14983718400 7698953691 15 99985 37 S494.down (qloop_seg (gBB 2) 3 129887779578 14983718400 7698953691 15 99970 67 S493.down (qloop_seg (gBB 2) 3 129887779578 14983718400 7698953691 24 99946 97 S492.down T491.down)))

private def T496 : PLift (qloop (gBB 2) 3 99942 155 5647294764 345249844800 177075934893 = true) := ⟨by decide +kernel⟩
private def S497 : PLift (segQ (gBB 2) 3 5647294764 345249844800 177075934893 44 67 = true) := ⟨by decide +kernel⟩
private def S498 : PLift (segQ (gBB 2) 3 5647294764 345249844800 177075934893 14 39 = true) := ⟨by decide +kernel⟩
private lemma O499 : gBB 3 25 5647294764 345249844800 177075934893 = true :=
  gBB_succ (k := 2) (J := 39) (by decide +kernel) (qloop_seg (gBB 2) 3 5647294764 345249844800 177075934893 14 99986 39 S498.down (qloop_seg (gBB 2) 3 5647294764 345249844800 177075934893 44 99942 67 S497.down T496.down))

private def C500 : PLift (caseOK 6 1 3 1 23 3 = true) := ⟨by decide +kernel⟩
private def C501 : PLift (caseOK 6 1 3 1 23 4 = true) := ⟨by decide +kernel⟩
private def C502 : PLift (caseOK 6 1 3 1 23 5 = true) := ⟨by decide +kernel⟩
private def C503 : PLift (caseOK 6 1 3 1 23 6 = true) := ⟨by decide +kernel⟩
private def C504 : PLift (caseOK 6 1 3 1 23 7 = true) := ⟨by decide +kernel⟩
private def C505 : PLift (caseOK 6 1 3 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH506 : qsR 6 1 3 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 1 3 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O495)
    · exact (caseOK_of (q := 23) (e := 2) O499)
    · exact C500.down
    · exact C501.down
    · exact C502.down
    · exact C503.down
    · exact C504.down
    · exact C505.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 1 3 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS507 : PLift (qsR 6 1 3 1 25 22 = true) := ⟨by decide +kernel⟩
private def X551 : PLift (boxOK 6 1 3 1 = true) := ⟨box_of (qs_cutA 24 (qs_split 21 1 23 QS490.down (qs_split 23 1 22 QH506 QS507.down)) (by decide +kernel))⟩

private def X552 : PLift (boxOK 6 1 3 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X553 : PLift (boxOK 6 1 3 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X554 : PLift (boxOK 6 1 3 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X555 : PLift (boxOK 6 1 3 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X556 : PLift (boxOK 6 1 4 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X557 : PLift (boxOK 6 1 4 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X558 : PLift (boxOK 6 1 4 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X559 : PLift (boxOK 6 1 4 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X560 : PLift (boxOK 6 1 5 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X561 : PLift (boxOK 6 1 5 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X562 : PLift (boxOK 6 1 5 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X563 : PLift (boxOK 6 1 6 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X564 : PLift (boxOK 6 1 6 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X565 : PLift (boxOK 6 1 7 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def QS509 : PLift (qsR 6 2 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def C510 : PLift (caseOK 6 2 1 1 23 1 = true) := ⟨by decide +kernel⟩
private def T511 : PLift (qloop (gBB 2) 3 99938 167 86762983196 22508935960 11525652567 = true) := ⟨by decide +kernel⟩
private def S512 : PLift (segQ (gBB 2) 3 86762983196 22508935960 11525652567 35 97 = true) := ⟨by decide +kernel⟩
private def S513 : PLift (segQ (gBB 2) 3 86762983196 22508935960 11525652567 15 67 = true) := ⟨by decide +kernel⟩
private def S514 : PLift (segQ (gBB 2) 3 86762983196 22508935960 11525652567 12 43 = true) := ⟨by decide +kernel⟩
private lemma O515 : gBB 3 25 86762983196 22508935960 11525652567 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 86762983196 22508935960 11525652567 12 99988 43 S514.down (qloop_seg (gBB 2) 3 86762983196 22508935960 11525652567 15 99973 67 S513.down (qloop_seg (gBB 2) 3 86762983196 22508935960 11525652567 35 99938 97 S512.down T511.down)))

private def C516 : PLift (caseOK 6 2 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C517 : PLift (caseOK 6 2 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C518 : PLift (caseOK 6 2 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C519 : PLift (caseOK 6 2 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C520 : PLift (caseOK 6 2 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C521 : PLift (caseOK 6 2 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH522 : qsR 6 2 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 2 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C510.down
    · exact (caseOK_of (q := 23) (e := 2) O515)
    · exact C516.down
    · exact C517.down
    · exact C518.down
    · exact C519.down
    · exact C520.down
    · exact C521.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 2 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS523 : PLift (qsR 6 2 1 1 25 23 = true) := ⟨by decide +kernel⟩
private def X566 : PLift (boxOK 6 2 1 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 21 1 24 QS509.down (qs_split 23 1 23 QH522 QS523.down)) (by decide +kernel))⟩

private def X567 : PLift (boxOK 6 2 1 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X568 : PLift (boxOK 6 2 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X569 : PLift (boxOK 6 2 1 4 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X570 : PLift (boxOK 6 2 1 5 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X571 : PLift (boxOK 6 2 1 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X572 : PLift (boxOK 6 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X573 : PLift (boxOK 6 2 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X574 : PLift (boxOK 6 2 2 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X575 : PLift (boxOK 6 2 2 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X576 : PLift (boxOK 6 2 2 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X577 : PLift (boxOK 6 2 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X578 : PLift (boxOK 6 2 3 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X579 : PLift (boxOK 6 2 3 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X580 : PLift (boxOK 6 2 3 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X581 : PLift (boxOK 6 2 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X582 : PLift (boxOK 6 2 4 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X583 : PLift (boxOK 6 2 4 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X584 : PLift (boxOK 6 2 5 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X585 : PLift (boxOK 6 2 5 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X586 : PLift (boxOK 6 2 6 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X587 : PLift (boxOK 6 2 7 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def QS525 : PLift (qsR 6 3 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T526 : PLift (qloop (gBB 2) 3 99941 159 181413510320 10753021440 5512268619 = true) := ⟨by decide +kernel⟩
private def S527 : PLift (segQ (gBB 2) 3 181413510320 10753021440 5512268619 10 139 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 2) 3 181413510320 10753021440 5512268619 33 73 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 2) 3 181413510320 10753021440 5512268619 16 41 = true) := ⟨by decide +kernel⟩
private lemma O530 : gBB 3 25 181413510320 10753021440 5512268619 = true :=
  gBB_succ (k := 2) (J := 41) (by decide +kernel) (qloop_seg (gBB 2) 3 181413510320 10753021440 5512268619 16 99984 41 S529.down (qloop_seg (gBB 2) 3 181413510320 10753021440 5512268619 33 99951 73 S528.down (qloop_seg (gBB 2) 3 181413510320 10753021440 5512268619 10 99941 139 S527.down T526.down)))

private def T531 : PLift (qloop (gBB 2) 3 99936 171 7887543926 247767535680 126782178237 = true) := ⟨by decide +kernel⟩
private def S532 : PLift (segQ (gBB 2) 3 7887543926 247767535680 126782178237 16 139 = true) := ⟨by decide +kernel⟩
private def S533 : PLift (segQ (gBB 2) 3 7887543926 247767535680 126782178237 33 73 = true) := ⟨by decide +kernel⟩
private def S534 : PLift (segQ (gBB 2) 3 7887543926 247767535680 126782178237 15 43 = true) := ⟨by decide +kernel⟩
private lemma O535 : gBB 3 25 7887543926 247767535680 126782178237 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 7887543926 247767535680 126782178237 15 99985 43 S534.down (qloop_seg (gBB 2) 3 7887543926 247767535680 126782178237 33 99952 73 S533.down (qloop_seg (gBB 2) 3 7887543926 247767535680 126782178237 16 99936 139 S532.down T531.down)))

private def C536 : PLift (caseOK 6 3 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C537 : PLift (caseOK 6 3 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C538 : PLift (caseOK 6 3 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C539 : PLift (caseOK 6 3 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C540 : PLift (caseOK 6 3 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C541 : PLift (caseOK 6 3 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH542 : qsR 6 3 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 3 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O530)
    · exact (caseOK_of (q := 23) (e := 2) O535)
    · exact C536.down
    · exact C537.down
    · exact C538.down
    · exact C539.down
    · exact C540.down
    · exact C541.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 3 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS543 : PLift (qsR 6 3 1 1 25 23 = true) := ⟨by decide +kernel⟩
private def X588 : PLift (boxOK 6 3 1 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 21 1 24 QS525.down (qs_split 23 1 23 QH542 QS543.down)) (by decide +kernel))⟩

private def X589 : PLift (boxOK 6 3 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X590 : PLift (boxOK 6 3 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X591 : PLift (boxOK 6 3 1 4 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X592 : PLift (boxOK 6 3 1 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X593 : PLift (boxOK 6 3 2 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X594 : PLift (boxOK 6 3 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X595 : PLift (boxOK 6 3 2 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X596 : PLift (boxOK 6 3 2 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X597 : PLift (boxOK 6 3 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X598 : PLift (boxOK 6 3 3 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X599 : PLift (boxOK 6 3 3 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X600 : PLift (boxOK 6 3 4 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X601 : PLift (boxOK 6 3 4 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X602 : PLift (boxOK 6 3 5 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X603 : PLift (boxOK 6 3 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def QS545 : PLift (qsR 6 4 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T546 : PLift (qloop (gBB 2) 3 99941 159 16492137301 118290580800 60634954809 = true) := ⟨by decide +kernel⟩
private def S547 : PLift (segQ (gBB 2) 3 16492137301 118290580800 60634954809 40 79 = true) := ⟨by decide +kernel⟩
private def S548 : PLift (segQ (gBB 2) 3 16492137301 118290580800 60634954809 6 67 = true) := ⟨by decide +kernel⟩
private def S549 : PLift (segQ (gBB 2) 3 16492137301 118290580800 60634954809 3 61 = true) := ⟨by decide +kernel⟩
private def S550 : PLift (segQ (gBB 2) 3 16492137301 118290580800 60634954809 10 41 = true) := ⟨by decide +kernel⟩
private lemma O551 : gBB 3 25 16492137301 118290580800 60634954809 = true :=
  gBB_succ (k := 2) (J := 41) (by decide +kernel) (qloop_seg (gBB 2) 3 16492137301 118290580800 60634954809 10 99990 41 S550.down (qloop_seg (gBB 2) 3 16492137301 118290580800 60634954809 3 99987 61 S549.down (qloop_seg (gBB 2) 3 16492137301 118290580800 60634954809 6 99981 67 S548.down (qloop_seg (gBB 2) 3 16492137301 118290580800 60634954809 40 99941 79 S547.down T546.down))))

private def C552 : PLift (caseOK 6 4 1 1 23 2 = true) := ⟨by decide +kernel⟩
private def C553 : PLift (caseOK 6 4 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C554 : PLift (caseOK 6 4 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C555 : PLift (caseOK 6 4 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C556 : PLift (caseOK 6 4 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C557 : PLift (caseOK 6 4 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C558 : PLift (caseOK 6 4 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH559 : qsR 6 4 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 4 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O551)
    · exact C552.down
    · exact C553.down
    · exact C554.down
    · exact C555.down
    · exact C556.down
    · exact C557.down
    · exact C558.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 4 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS560 : PLift (qsR 6 4 1 1 25 23 = true) := ⟨by decide +kernel⟩
private def X604 : PLift (boxOK 6 4 1 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 21 1 24 QS545.down (qs_split 23 1 23 QH559 QS560.down)) (by decide +kernel))⟩

private def X605 : PLift (boxOK 6 4 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X606 : PLift (boxOK 6 4 1 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X607 : PLift (boxOK 6 4 1 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X608 : PLift (boxOK 6 4 2 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X609 : PLift (boxOK 6 4 2 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X610 : PLift (boxOK 6 4 2 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X611 : PLift (boxOK 6 4 3 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X612 : PLift (boxOK 6 4 3 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X613 : PLift (boxOK 6 4 4 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X614 : PLift (boxOK 6 4 5 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X615 : PLift (boxOK 6 5 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X616 : PLift (boxOK 6 5 1 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X617 : PLift (boxOK 6 5 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X618 : PLift (boxOK 6 5 2 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X619 : PLift (boxOK 6 5 2 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X620 : PLift (boxOK 6 5 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X621 : PLift (boxOK 6 5 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X622 : PLift (boxOK 6 5 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X623 : PLift (boxOK 6 6 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X624 : PLift (boxOK 6 6 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X625 : PLift (boxOK 6 6 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X626 : PLift (boxOK 6 6 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X627 : PLift (boxOK 6 6 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X628 : PLift (boxOK 6 7 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X629 : PLift (boxOK 6 7 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X630 : PLift (boxOK 6 7 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X631 : PLift (boxOK 6 8 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def QS562 : PLift (qsR 7 1 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T563 : PLift (qloop (gBB 1) 2 99103 2693 236032631706 8463974400 4236702327 = true) := ⟨by decide +kernel⟩
private def S564 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 110 2473 = true) := ⟨by decide +kernel⟩
private def S565 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 168 2137 = true) := ⟨by decide +kernel⟩
private def S566 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 75 1987 = true) := ⟨by decide +kernel⟩
private def S567 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 78 1831 = true) := ⟨by decide +kernel⟩
private def S568 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 39 1753 = true) := ⟨by decide +kernel⟩
private def S569 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 66 1621 = true) := ⟨by decide +kernel⟩
private def S570 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 39 1543 = true) := ⟨by decide +kernel⟩
private def S571 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 42 1459 = true) := ⟨by decide +kernel⟩
private def S572 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 30 1399 = true) := ⟨by decide +kernel⟩
private def S573 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 39 1321 = true) := ⟨by decide +kernel⟩
private def S574 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 37 1247 = true) := ⟨by decide +kernel⟩
private def S575 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 23 1201 = true) := ⟨by decide +kernel⟩
private def S576 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 24 1153 = true) := ⟨by decide +kernel⟩
private def S577 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 15 1123 = true) := ⟨by decide +kernel⟩
private def S578 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 18 1087 = true) := ⟨by decide +kernel⟩
private def S579 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 9 1069 = true) := ⟨by decide +kernel⟩
private def S580 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 9 1051 = true) := ⟨by decide +kernel⟩
private def S581 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 15 1021 = true) := ⟨by decide +kernel⟩
private def S582 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 6 1009 = true) := ⟨by decide +kernel⟩
private def S583 : PLift (segQ (gBB 1) 2 236032631706 8463974400 4236702327 55 899 = true) := ⟨by decide +kernel⟩
private lemma O584 : gBB 2 33 236032631706 8463974400 4236702327 = true :=
  gBB_succ (k := 1) (J := 899) (by decide +kernel) (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 55 99945 899 S583.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 6 99939 1009 S582.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 15 99924 1021 S581.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 9 99915 1051 S580.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 9 99906 1069 S579.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 18 99888 1087 S578.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 15 99873 1123 S577.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 24 99849 1153 S576.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 23 99826 1201 S575.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 37 99789 1247 S574.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 39 99750 1321 S573.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 30 99720 1399 S572.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 42 99678 1459 S571.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 39 99639 1543 S570.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 66 99573 1621 S569.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 39 99534 1753 S568.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 78 99456 1831 S567.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 75 99381 1987 S566.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 168 99213 2137 S565.down (qloop_seg (gBB 1) 2 236032631706 8463974400 4236702327 110 99103 2473 S564.down T563.down))))))))))))))))))))

private def H585 : PLift ((gtest 262647705600 131337772137 || gBB 2 33 7613955861 262647705600 131337772137) = true) := ⟨by decide +kernel⟩
private def H586 : PLift ((gtest 8142343372800 4071470936247 || gBB 2 33 245611479 8142343372800 4071470936247) = true) := ⟨by decide +kernel⟩
private def H587 : PLift ((gtest 252412909056000 126215599023657 || gBB 2 33 7922950 252412909056000 126215599023657) = true) := ⟨by decide +kernel⟩
private def H588 : PLift ((gtest 7824800445235200 3912683569733367 || gBB 2 33 255579 7824800445235200 3912683569733367) = true) := ⟨by decide +kernel⟩
private def E589 : PLift (eloop (gBB 2) 3 31 7317011582909 264499200 136667817 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T590 : PLift (qloop (gBB 2) 3 99955 121 7317011582909 264499200 136667817 = true) := ⟨by decide +kernel⟩
private def S591 : PLift (segQ (gBB 2) 3 7317011582909 264499200 136667817 27 67 = true) := ⟨by decide +kernel⟩
private def S592 : PLift (segQ (gBB 2) 3 7317011582909 264499200 136667817 4 59 = true) := ⟨by decide +kernel⟩
private def S593 : PLift (segQ (gBB 2) 3 7317011582909 264499200 136667817 13 33 = true) := ⟨by decide +kernel⟩
private lemma O594 : gBB 3 25 7317011582909 264499200 136667817 = true :=
  gBB_succ (k := 2) (J := 31) (by decide +kernel) (qloop_seg (gBB 2) 3 7317011582909 264499200 136667817 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 7317011582909) (num := 264499200) (den := 136667817) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7317011582909) (num := 264499200) (den := 136667817) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 8463974400 4236702327) O584) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7317011582909) (num := 264499200) (den := 136667817) (n := 98) (pw := 961) (s := 993) H585.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7317011582909) (num := 264499200) (den := 136667817) (n := 97) (pw := 29791) (s := 30784) H586.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7317011582909) (num := 264499200) (den := 136667817) (n := 96) (pw := 923521) (s := 954305) H587.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 7317011582909) (num := 264499200) (den := 136667817) (n := 95) (pw := 28629151) (s := 29583456) H588.down E589.down)))))) (qloop_seg (gBB 2) 3 7317011582909 264499200 136667817 13 99986 33 S593.down (qloop_seg (gBB 2) 3 7317011582909 264499200 136667817 4 99982 59 S592.down (qloop_seg (gBB 2) 3 7317011582909 264499200 136667817 27 99955 67 S591.down T590.down))))

private def T595 : PLift (qloop (gBB 2) 3 99953 127 318130938387 6094502400 3143359791 = true) := ⟨by decide +kernel⟩
private def S596 : PLift (segQ (gBB 2) 3 318130938387 6094502400 3143359791 22 83 = true) := ⟨by decide +kernel⟩
private def S597 : PLift (segQ (gBB 2) 3 318130938387 6094502400 3143359791 8 67 = true) := ⟨by decide +kernel⟩
private def S598 : PLift (segQ (gBB 2) 3 318130938387 6094502400 3143359791 3 61 = true) := ⟨by decide +kernel⟩
private def S599 : PLift (segQ (gBB 2) 3 318130938387 6094502400 3143359791 4 53 = true) := ⟨by decide +kernel⟩
private def S600 : PLift (segQ (gBB 2) 3 318130938387 6094502400 3143359791 3 47 = true) := ⟨by decide +kernel⟩
private def S601 : PLift (segQ (gBB 2) 3 318130938387 6094502400 3143359791 7 33 = true) := ⟨by decide +kernel⟩
private lemma O602 : gBB 3 25 318130938387 6094502400 3143359791 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 318130938387 6094502400 3143359791 7 99993 33 S601.down (qloop_seg (gBB 2) 3 318130938387 6094502400 3143359791 3 99990 47 S600.down (qloop_seg (gBB 2) 3 318130938387 6094502400 3143359791 4 99986 53 S599.down (qloop_seg (gBB 2) 3 318130938387 6094502400 3143359791 3 99983 61 S598.down (qloop_seg (gBB 2) 3 318130938387 6094502400 3143359791 8 99975 67 S597.down (qloop_seg (gBB 2) 3 318130938387 6094502400 3143359791 22 99953 83 S596.down T595.down))))))

private def C603 : PLift (caseOK 7 1 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C604 : PLift (caseOK 7 1 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C605 : PLift (caseOK 7 1 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C606 : PLift (caseOK 7 1 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C607 : PLift (caseOK 7 1 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C608 : PLift (caseOK 7 1 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH609 : qsR 7 1 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O594)
    · exact (caseOK_of (q := 23) (e := 2) O602)
    · exact C603.down
    · exact C604.down
    · exact C605.down
    · exact C606.down
    · exact C607.down
    · exact C608.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 1 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS610 : PLift (qsR 7 1 1 1 25 19 = true) := ⟨by decide +kernel⟩
private def X632 : PLift (boxOK 7 1 1 1 = true) := ⟨box_of (qs_cutA 21 (qs_split 21 1 20 QS562.down (qs_split 23 1 19 QH609 QS610.down)) (by decide +kernel))⟩

private def X633 : PLift (boxOK 7 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def QS612 : PLift (qsR 7 1 1 3 21 1 = true) := ⟨by decide +kernel⟩
private def C613 : PLift (caseOK 7 1 1 3 23 1 = true) := ⟨by decide +kernel⟩
private def C614 : PLift (caseOK 7 1 1 3 23 2 = true) := ⟨by decide +kernel⟩
private def C615 : PLift (caseOK 7 1 1 3 23 3 = true) := ⟨by decide +kernel⟩
private def C616 : PLift (caseOK 7 1 1 3 23 4 = true) := ⟨by decide +kernel⟩
private def C617 : PLift (caseOK 7 1 1 3 23 5 = true) := ⟨by decide +kernel⟩
private def C618 : PLift (caseOK 7 1 1 3 23 6 = true) := ⟨by decide +kernel⟩
private def C619 : PLift (caseOK 7 1 1 3 23 7 = true) := ⟨by decide +kernel⟩
private def C620 : PLift (caseOK 7 1 1 3 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH621 : qsR 7 1 1 3 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 1 3 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C613.down
    · exact C614.down
    · exact C615.down
    · exact C616.down
    · exact C617.down
    · exact C618.down
    · exact C619.down
    · exact C620.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 1 1 3 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS622 : PLift (qsR 7 1 1 3 25 21 = true) := ⟨by decide +kernel⟩
private def X634 : PLift (boxOK 7 1 1 3 = true) := ⟨box_of (qs_cutA 23 (qs_split 21 1 22 QS612.down (qs_split 23 1 21 QH621 QS622.down)) (by decide +kernel))⟩

private def X635 : PLift (boxOK 7 1 1 4 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X636 : PLift (boxOK 7 1 1 5 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X637 : PLift (boxOK 7 1 1 6 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X638 : PLift (boxOK 7 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X639 : PLift (boxOK 7 1 2 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X640 : PLift (boxOK 7 1 2 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X641 : PLift (boxOK 7 1 2 4 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X642 : PLift (boxOK 7 1 2 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def QS624 : PLift (qsR 7 1 3 1 21 1 = true) := ⟨by decide +kernel⟩
private def T625 : PLift (qloop (gBB 2) 3 99945 147 43295926526 44964864000 23096861073 = true) := ⟨by decide +kernel⟩
private def S626 : PLift (segQ (gBB 2) 3 43295926526 44964864000 23096861073 25 97 = true) := ⟨by decide +kernel⟩
private def S627 : PLift (segQ (gBB 2) 3 43295926526 44964864000 23096861073 30 37 = true) := ⟨by decide +kernel⟩
private lemma O628 : gBB 3 25 43295926526 44964864000 23096861073 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 43295926526 44964864000 23096861073 30 99970 37 S627.down (qloop_seg (gBB 2) 3 43295926526 44964864000 23096861073 25 99945 97 S626.down T625.down))

private def T629 : PLift (qloop (gBB 2) 3 99942 157 1882431588 1036065408000 531227804679 = true) := ⟨by decide +kernel⟩
private def S630 : PLift (segQ (gBB 2) 3 1882431588 1036065408000 531227804679 30 97 = true) := ⟨by decide +kernel⟩
private def S631 : PLift (segQ (gBB 2) 3 1882431588 1036065408000 531227804679 28 41 = true) := ⟨by decide +kernel⟩
private lemma O632 : gBB 3 25 1882431588 1036065408000 531227804679 = true :=
  gBB_succ (k := 2) (J := 41) (by decide +kernel) (qloop_seg (gBB 2) 3 1882431588 1036065408000 531227804679 28 99972 41 S631.down (qloop_seg (gBB 2) 3 1882431588 1036065408000 531227804679 30 99942 97 S630.down T629.down))

private def C633 : PLift (caseOK 7 1 3 1 23 3 = true) := ⟨by decide +kernel⟩
private def C634 : PLift (caseOK 7 1 3 1 23 4 = true) := ⟨by decide +kernel⟩
private def C635 : PLift (caseOK 7 1 3 1 23 5 = true) := ⟨by decide +kernel⟩
private def C636 : PLift (caseOK 7 1 3 1 23 6 = true) := ⟨by decide +kernel⟩
private def C637 : PLift (caseOK 7 1 3 1 23 7 = true) := ⟨by decide +kernel⟩
private def C638 : PLift (caseOK 7 1 3 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH639 : qsR 7 1 3 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 3 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O628)
    · exact (caseOK_of (q := 23) (e := 2) O632)
    · exact C633.down
    · exact C634.down
    · exact C635.down
    · exact C636.down
    · exact C637.down
    · exact C638.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 1 3 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS640 : PLift (qsR 7 1 3 1 25 22 = true) := ⟨by decide +kernel⟩
private def X643 : PLift (boxOK 7 1 3 1 = true) := ⟨box_of (qs_cutA 24 (qs_split 21 1 23 QS624.down (qs_split 23 1 22 QH639 QS640.down)) (by decide +kernel))⟩

private def X644 : PLift (boxOK 7 1 3 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X645 : PLift (boxOK 7 1 3 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X646 : PLift (boxOK 7 1 3 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X647 : PLift (boxOK 7 1 4 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X648 : PLift (boxOK 7 1 4 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X649 : PLift (boxOK 7 1 4 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X650 : PLift (boxOK 7 1 4 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X651 : PLift (boxOK 7 1 5 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X652 : PLift (boxOK 7 1 5 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X653 : PLift (boxOK 7 1 5 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X654 : PLift (boxOK 7 1 6 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X655 : PLift (boxOK 7 1 6 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X656 : PLift (boxOK 7 1 7 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def QS642 : PLift (qsR 7 2 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def C643 : PLift (caseOK 7 2 1 1 23 1 = true) := ⟨by decide +kernel⟩
private def T644 : PLift (qloop (gBB 2) 3 99937 169 28920994398 67547401600 34576957701 = true) := ⟨by decide +kernel⟩
private def S645 : PLift (segQ (gBB 2) 3 28920994398 67547401600 34576957701 49 71 = true) := ⟨by decide +kernel⟩
private def S646 : PLift (segQ (gBB 2) 3 28920994398 67547401600 34576957701 14 43 = true) := ⟨by decide +kernel⟩
private lemma O647 : gBB 3 25 28920994398 67547401600 34576957701 = true :=
  gBB_succ (k := 2) (J := 43) (by decide +kernel) (qloop_seg (gBB 2) 3 28920994398 67547401600 34576957701 14 99986 43 S646.down (qloop_seg (gBB 2) 3 28920994398 67547401600 34576957701 49 99937 71 S645.down T644.down))

private def C648 : PLift (caseOK 7 2 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C649 : PLift (caseOK 7 2 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C650 : PLift (caseOK 7 2 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C651 : PLift (caseOK 7 2 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C652 : PLift (caseOK 7 2 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C653 : PLift (caseOK 7 2 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH654 : qsR 7 2 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 2 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C643.down
    · exact (caseOK_of (q := 23) (e := 2) O647)
    · exact C648.down
    · exact C649.down
    · exact C650.down
    · exact C651.down
    · exact C652.down
    · exact C653.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 2 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS655 : PLift (qsR 7 2 1 1 25 23 = true) := ⟨by decide +kernel⟩
private def X657 : PLift (boxOK 7 2 1 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 21 1 24 QS642.down (qs_split 23 1 23 QH654 QS655.down)) (by decide +kernel))⟩

private def X658 : PLift (boxOK 7 2 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X659 : PLift (boxOK 7 2 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X660 : PLift (boxOK 7 2 1 4 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X661 : PLift (boxOK 7 2 1 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X662 : PLift (boxOK 7 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X663 : PLift (boxOK 7 2 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X664 : PLift (boxOK 7 2 2 3 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X665 : PLift (boxOK 7 2 2 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X666 : PLift (boxOK 7 2 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X667 : PLift (boxOK 7 2 3 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X668 : PLift (boxOK 7 2 3 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X669 : PLift (boxOK 7 2 3 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X670 : PLift (boxOK 7 2 4 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X671 : PLift (boxOK 7 2 4 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X672 : PLift (boxOK 7 2 4 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X673 : PLift (boxOK 7 2 5 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X674 : PLift (boxOK 7 2 5 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X675 : PLift (boxOK 7 2 6 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def QS657 : PLift (qsR 7 3 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T658 : PLift (qloop (gBB 2) 3 99940 161 60471170106 32268902400 16536805857 = true) := ⟨by decide +kernel⟩
private def S659 : PLift (segQ (gBB 2) 3 60471170106 32268902400 16536805857 24 113 = true) := ⟨by decide +kernel⟩
private def S660 : PLift (segQ (gBB 2) 3 60471170106 32268902400 16536805857 36 41 = true) := ⟨by decide +kernel⟩
private lemma O661 : gBB 3 25 60471170106 32268902400 16536805857 = true :=
  gBB_succ (k := 2) (J := 41) (by decide +kernel) (qloop_seg (gBB 2) 3 60471170106 32268902400 16536805857 36 99964 41 S660.down (qloop_seg (gBB 2) 3 60471170106 32268902400 16536805857 24 99940 113 S659.down T658.down))

private def T662 : PLift (qloop (gBB 2) 3 99936 173 2629181308 743529292800 380346534711 = true) := ⟨by decide +kernel⟩
private def S663 : PLift (segQ (gBB 2) 3 2629181308 743529292800 380346534711 23 127 = true) := ⟨by decide +kernel⟩
private def S664 : PLift (segQ (gBB 2) 3 2629181308 743529292800 380346534711 41 45 = true) := ⟨by decide +kernel⟩
private lemma O665 : gBB 3 25 2629181308 743529292800 380346534711 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 2629181308 743529292800 380346534711 41 99959 45 S664.down (qloop_seg (gBB 2) 3 2629181308 743529292800 380346534711 23 99936 127 S663.down T662.down))

private def C666 : PLift (caseOK 7 3 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C667 : PLift (caseOK 7 3 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C668 : PLift (caseOK 7 3 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C669 : PLift (caseOK 7 3 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C670 : PLift (caseOK 7 3 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C671 : PLift (caseOK 7 3 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH672 : qsR 7 3 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 3 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O661)
    · exact (caseOK_of (q := 23) (e := 2) O665)
    · exact C666.down
    · exact C667.down
    · exact C668.down
    · exact C669.down
    · exact C670.down
    · exact C671.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 3 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS673 : PLift (qsR 7 3 1 1 25 24 = true) := ⟨by decide +kernel⟩
private def X676 : PLift (boxOK 7 3 1 1 = true) := ⟨box_of (qs_cutA 26 (qs_split 21 1 25 QS657.down (qs_split 23 1 24 QH672 QS673.down)) (by decide +kernel))⟩

private def X677 : PLift (boxOK 7 3 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X678 : PLift (boxOK 7 3 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X679 : PLift (boxOK 7 3 1 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X680 : PLift (boxOK 7 3 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X681 : PLift (boxOK 7 3 2 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X682 : PLift (boxOK 7 3 2 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X683 : PLift (boxOK 7 3 2 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X684 : PLift (boxOK 7 3 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X685 : PLift (boxOK 7 3 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X686 : PLift (boxOK 7 3 3 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X687 : PLift (boxOK 7 3 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X688 : PLift (boxOK 7 3 4 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X689 : PLift (boxOK 7 3 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X690 : PLift (boxOK 7 3 5 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def QS675 : PLift (qsR 7 4 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def T676 : PLift (qloop (gBB 2) 3 99940 161 5497379100 354979968000 181904864427 = true) := ⟨by decide +kernel⟩
private def S677 : PLift (segQ (gBB 2) 3 5497379100 354979968000 181904864427 39 83 = true) := ⟨by decide +kernel⟩
private def S678 : PLift (segQ (gBB 2) 3 5497379100 354979968000 181904864427 8 67 = true) := ⟨by decide +kernel⟩
private def S679 : PLift (segQ (gBB 2) 3 5497379100 354979968000 181904864427 13 41 = true) := ⟨by decide +kernel⟩
private lemma O680 : gBB 3 25 5497379100 354979968000 181904864427 = true :=
  gBB_succ (k := 2) (J := 41) (by decide +kernel) (qloop_seg (gBB 2) 3 5497379100 354979968000 181904864427 13 99987 41 S679.down (qloop_seg (gBB 2) 3 5497379100 354979968000 181904864427 8 99979 67 S678.down (qloop_seg (gBB 2) 3 5497379100 354979968000 181904864427 39 99940 83 S677.down T676.down)))

private def C681 : PLift (caseOK 7 4 1 1 23 2 = true) := ⟨by decide +kernel⟩
private def C682 : PLift (caseOK 7 4 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C683 : PLift (caseOK 7 4 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C684 : PLift (caseOK 7 4 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C685 : PLift (caseOK 7 4 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C686 : PLift (caseOK 7 4 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C687 : PLift (caseOK 7 4 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH688 : qsR 7 4 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 4 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O680)
    · exact C681.down
    · exact C682.down
    · exact C683.down
    · exact C684.down
    · exact C685.down
    · exact C686.down
    · exact C687.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 4 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS689 : PLift (qsR 7 4 1 1 25 24 = true) := ⟨by decide +kernel⟩
private def X691 : PLift (boxOK 7 4 1 1 = true) := ⟨box_of (qs_cutA 26 (qs_split 21 1 25 QS675.down (qs_split 23 1 24 QH688 QS689.down)) (by decide +kernel))⟩

private def X692 : PLift (boxOK 7 4 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X693 : PLift (boxOK 7 4 1 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X694 : PLift (boxOK 7 4 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X695 : PLift (boxOK 7 4 2 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X696 : PLift (boxOK 7 4 2 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X697 : PLift (boxOK 7 4 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X698 : PLift (boxOK 7 4 3 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X699 : PLift (boxOK 7 4 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X700 : PLift (boxOK 7 4 4 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X701 : PLift (boxOK 7 5 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X702 : PLift (boxOK 7 5 1 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X703 : PLift (boxOK 7 5 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X704 : PLift (boxOK 7 5 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X705 : PLift (boxOK 7 5 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X706 : PLift (boxOK 7 5 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X707 : PLift (boxOK 7 6 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X708 : PLift (boxOK 7 6 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X709 : PLift (boxOK 7 6 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X710 : PLift (boxOK 7 7 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X711 : PLift (boxOK 8 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X712 : PLift (boxOK 8 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X713 : PLift (boxOK 8 1 1 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X714 : PLift (boxOK 8 1 1 4 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X715 : PLift (boxOK 8 1 1 5 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X716 : PLift (boxOK 8 1 1 6 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X717 : PLift (boxOK 8 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X718 : PLift (boxOK 8 1 2 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X719 : PLift (boxOK 8 1 2 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X720 : PLift (boxOK 8 1 2 4 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X721 : PLift (boxOK 8 1 2 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X722 : PLift (boxOK 8 1 3 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X723 : PLift (boxOK 8 1 3 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X724 : PLift (boxOK 8 1 3 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X725 : PLift (boxOK 8 1 3 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X726 : PLift (boxOK 8 1 4 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X727 : PLift (boxOK 8 1 4 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X728 : PLift (boxOK 8 1 4 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X729 : PLift (boxOK 8 1 5 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X730 : PLift (boxOK 8 1 5 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X731 : PLift (boxOK 8 1 6 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X732 : PLift (boxOK 8 1 7 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X733 : PLift (boxOK 8 2 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X734 : PLift (boxOK 8 2 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X735 : PLift (boxOK 8 2 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X736 : PLift (boxOK 8 2 1 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X737 : PLift (boxOK 8 2 1 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X738 : PLift (boxOK 8 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X739 : PLift (boxOK 8 2 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X740 : PLift (boxOK 8 2 2 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X741 : PLift (boxOK 8 2 2 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X742 : PLift (boxOK 8 2 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X743 : PLift (boxOK 8 2 3 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X744 : PLift (boxOK 8 2 3 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X745 : PLift (boxOK 8 2 4 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X746 : PLift (boxOK 8 2 4 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X747 : PLift (boxOK 8 2 5 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X748 : PLift (boxOK 8 2 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X749 : PLift (boxOK 8 3 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X750 : PLift (boxOK 8 3 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X751 : PLift (boxOK 8 3 1 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X752 : PLift (boxOK 8 3 1 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X753 : PLift (boxOK 8 3 2 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X754 : PLift (boxOK 8 3 2 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X755 : PLift (boxOK 8 3 2 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X756 : PLift (boxOK 8 3 3 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X757 : PLift (boxOK 8 3 3 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X758 : PLift (boxOK 8 3 4 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X759 : PLift (boxOK 8 3 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X760 : PLift (boxOK 8 3 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X761 : PLift (boxOK 8 4 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X762 : PLift (boxOK 8 4 1 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X763 : PLift (boxOK 8 4 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X764 : PLift (boxOK 8 4 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X765 : PLift (boxOK 8 4 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X766 : PLift (boxOK 8 4 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X767 : PLift (boxOK 8 4 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X768 : PLift (boxOK 8 4 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X769 : PLift (boxOK 8 5 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X770 : PLift (boxOK 8 5 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X771 : PLift (boxOK 8 5 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X772 : PLift (boxOK 8 5 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X773 : PLift (boxOK 8 5 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X774 : PLift (boxOK 8 5 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X775 : PLift (boxOK 8 6 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X776 : PLift (boxOK 8 6 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X777 : PLift (boxOK 8 6 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X778 : PLift (boxOK 8 7 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X779 : PLift (boxOK 9 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X780 : PLift (boxOK 9 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X781 : PLift (boxOK 9 1 1 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X782 : PLift (boxOK 9 1 1 4 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X783 : PLift (boxOK 9 1 1 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X784 : PLift (boxOK 9 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X785 : PLift (boxOK 9 1 2 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X786 : PLift (boxOK 9 1 2 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X787 : PLift (boxOK 9 1 2 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X788 : PLift (boxOK 9 1 2 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X789 : PLift (boxOK 9 1 3 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X790 : PLift (boxOK 9 1 3 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X791 : PLift (boxOK 9 1 3 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X792 : PLift (boxOK 9 1 3 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X793 : PLift (boxOK 9 1 4 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X794 : PLift (boxOK 9 1 4 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X795 : PLift (boxOK 9 1 4 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X796 : PLift (boxOK 9 1 5 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X797 : PLift (boxOK 9 1 5 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X798 : PLift (boxOK 9 1 6 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X799 : PLift (boxOK 9 2 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X800 : PLift (boxOK 9 2 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X801 : PLift (boxOK 9 2 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X802 : PLift (boxOK 9 2 1 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X803 : PLift (boxOK 9 2 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X804 : PLift (boxOK 9 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X805 : PLift (boxOK 9 2 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X806 : PLift (boxOK 9 2 2 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X807 : PLift (boxOK 9 2 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X808 : PLift (boxOK 9 2 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X809 : PLift (boxOK 9 2 3 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X810 : PLift (boxOK 9 2 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X811 : PLift (boxOK 9 2 4 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X812 : PLift (boxOK 9 2 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X813 : PLift (boxOK 9 2 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X814 : PLift (boxOK 9 3 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X815 : PLift (boxOK 9 3 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X816 : PLift (boxOK 9 3 1 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X817 : PLift (boxOK 9 3 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X818 : PLift (boxOK 9 3 2 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X819 : PLift (boxOK 9 3 2 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X820 : PLift (boxOK 9 3 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X821 : PLift (boxOK 9 3 3 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X822 : PLift (boxOK 9 3 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X823 : PLift (boxOK 9 3 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X824 : PLift (boxOK 9 4 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X825 : PLift (boxOK 9 4 1 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X826 : PLift (boxOK 9 4 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X827 : PLift (boxOK 9 4 2 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X828 : PLift (boxOK 9 4 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X829 : PLift (boxOK 9 4 3 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X830 : PLift (boxOK 9 5 1 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X831 : PLift (boxOK 9 5 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X832 : PLift (boxOK 9 5 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X833 : PLift (boxOK 9 6 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X834 : PLift (boxOK 9 7 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X835 : PLift (boxOK 10 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X836 : PLift (boxOK 10 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X837 : PLift (boxOK 10 1 1 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X838 : PLift (boxOK 10 1 1 4 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X839 : PLift (boxOK 10 1 1 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X840 : PLift (boxOK 10 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X841 : PLift (boxOK 10 1 2 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X842 : PLift (boxOK 10 1 2 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X843 : PLift (boxOK 10 1 2 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X844 : PLift (boxOK 10 1 3 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X845 : PLift (boxOK 10 1 3 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X846 : PLift (boxOK 10 1 3 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X847 : PLift (boxOK 10 1 4 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X848 : PLift (boxOK 10 1 4 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X849 : PLift (boxOK 10 1 5 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X850 : PLift (boxOK 10 1 5 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X851 : PLift (boxOK 10 1 6 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X852 : PLift (boxOK 10 2 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X853 : PLift (boxOK 10 2 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X854 : PLift (boxOK 10 2 1 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X855 : PLift (boxOK 10 2 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X856 : PLift (boxOK 10 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X857 : PLift (boxOK 10 2 2 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X858 : PLift (boxOK 10 2 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X859 : PLift (boxOK 10 2 3 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X860 : PLift (boxOK 10 2 3 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X861 : PLift (boxOK 10 2 4 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X862 : PLift (boxOK 10 2 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X863 : PLift (boxOK 10 2 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X864 : PLift (boxOK 10 3 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X865 : PLift (boxOK 10 3 1 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X866 : PLift (boxOK 10 3 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X867 : PLift (boxOK 10 3 2 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X868 : PLift (boxOK 10 3 2 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X869 : PLift (boxOK 10 3 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X870 : PLift (boxOK 10 3 3 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X871 : PLift (boxOK 10 3 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X872 : PLift (boxOK 10 3 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X873 : PLift (boxOK 10 4 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X874 : PLift (boxOK 10 4 1 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X875 : PLift (boxOK 10 4 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X876 : PLift (boxOK 10 4 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X877 : PLift (boxOK 10 4 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X878 : PLift (boxOK 10 4 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X879 : PLift (boxOK 10 5 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X880 : PLift (boxOK 10 5 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X881 : PLift (boxOK 10 5 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X882 : PLift (boxOK 10 6 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X883 : PLift (boxOK 11 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X884 : PLift (boxOK 11 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X885 : PLift (boxOK 11 1 1 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X886 : PLift (boxOK 11 1 1 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X887 : PLift (boxOK 11 1 1 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X888 : PLift (boxOK 11 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X889 : PLift (boxOK 11 1 2 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X890 : PLift (boxOK 11 1 2 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X891 : PLift (boxOK 11 1 2 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X892 : PLift (boxOK 11 1 3 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X893 : PLift (boxOK 11 1 3 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X894 : PLift (boxOK 11 1 3 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X895 : PLift (boxOK 11 1 4 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X896 : PLift (boxOK 11 1 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X897 : PLift (boxOK 11 1 5 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X898 : PLift (boxOK 11 2 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X899 : PLift (boxOK 11 2 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X900 : PLift (boxOK 11 2 1 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X901 : PLift (boxOK 11 2 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X902 : PLift (boxOK 11 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X903 : PLift (boxOK 11 2 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X904 : PLift (boxOK 11 2 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X905 : PLift (boxOK 11 2 3 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X906 : PLift (boxOK 11 2 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X907 : PLift (boxOK 11 2 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X908 : PLift (boxOK 11 3 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X909 : PLift (boxOK 11 3 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X910 : PLift (boxOK 11 3 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X911 : PLift (boxOK 11 3 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X912 : PLift (boxOK 11 3 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X913 : PLift (boxOK 11 3 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X914 : PLift (boxOK 11 4 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X915 : PLift (boxOK 11 4 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X916 : PLift (boxOK 11 4 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X917 : PLift (boxOK 11 5 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X918 : PLift (boxOK 11 5 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X919 : PLift (boxOK 11 6 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def QS691 : PLift (qsR 12 1 1 1 21 1 = true) := ⟨by decide +kernel⟩
private def C692 : PLift (caseOK 12 1 1 1 23 1 = true) := ⟨by decide +kernel⟩
private def C693 : PLift (caseOK 12 1 1 1 23 2 = true) := ⟨by decide +kernel⟩
private def C694 : PLift (caseOK 12 1 1 1 23 3 = true) := ⟨by decide +kernel⟩
private def C695 : PLift (caseOK 12 1 1 1 23 4 = true) := ⟨by decide +kernel⟩
private def C696 : PLift (caseOK 12 1 1 1 23 5 = true) := ⟨by decide +kernel⟩
private def C697 : PLift (caseOK 12 1 1 1 23 6 = true) := ⟨by decide +kernel⟩
private def C698 : PLift (caseOK 12 1 1 1 23 7 = true) := ⟨by decide +kernel⟩
private def C699 : PLift (caseOK 12 1 1 1 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH700 : qsR 12 1 1 1 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 12 1 1 1 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C692.down
    · exact C693.down
    · exact C694.down
    · exact C695.down
    · exact C696.down
    · exact C697.down
    · exact C698.down
    · exact C699.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 12 1 1 1 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS701 : PLift (qsR 12 1 1 1 25 20 = true) := ⟨by decide +kernel⟩
private def X920 : PLift (boxOK 12 1 1 1 = true) := ⟨box_of (qs_cutA 22 (qs_split 21 1 21 QS691.down (qs_split 23 1 20 QH700 QS701.down)) (by decide +kernel))⟩

private def X921 : PLift (boxOK 12 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X922 : PLift (boxOK 12 1 1 3 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X923 : PLift (boxOK 12 1 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X924 : PLift (boxOK 12 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X925 : PLift (boxOK 12 1 2 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X926 : PLift (boxOK 12 1 2 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X927 : PLift (boxOK 12 1 3 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X928 : PLift (boxOK 12 1 3 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X929 : PLift (boxOK 12 1 3 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X930 : PLift (boxOK 12 1 4 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X931 : PLift (boxOK 12 1 4 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X932 : PLift (boxOK 12 1 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X933 : PLift (boxOK 12 2 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X934 : PLift (boxOK 12 2 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X935 : PLift (boxOK 12 2 1 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X936 : PLift (boxOK 12 2 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X937 : PLift (boxOK 12 2 2 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X938 : PLift (boxOK 12 2 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X939 : PLift (boxOK 12 2 3 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X940 : PLift (boxOK 12 2 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X941 : PLift (boxOK 12 2 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X942 : PLift (boxOK 12 3 1 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X943 : PLift (boxOK 12 3 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X944 : PLift (boxOK 12 3 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X945 : PLift (boxOK 12 3 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X946 : PLift (boxOK 12 3 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X947 : PLift (boxOK 12 3 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X948 : PLift (boxOK 12 4 1 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X949 : PLift (boxOK 12 4 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X950 : PLift (boxOK 12 4 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X951 : PLift (boxOK 12 5 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X952 : PLift (boxOK 13 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X953 : PLift (boxOK 13 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X954 : PLift (boxOK 13 1 1 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X955 : PLift (boxOK 13 1 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X956 : PLift (boxOK 13 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X957 : PLift (boxOK 13 1 2 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X958 : PLift (boxOK 13 1 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X959 : PLift (boxOK 13 1 3 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X960 : PLift (boxOK 13 1 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X961 : PLift (boxOK 13 1 4 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X962 : PLift (boxOK 13 2 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X963 : PLift (boxOK 13 2 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X964 : PLift (boxOK 13 2 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X965 : PLift (boxOK 13 2 2 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X966 : PLift (boxOK 13 2 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X967 : PLift (boxOK 13 2 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X968 : PLift (boxOK 13 2 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X969 : PLift (boxOK 13 3 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X970 : PLift (boxOK 13 3 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X971 : PLift (boxOK 13 3 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X972 : PLift (boxOK 13 3 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X973 : PLift (boxOK 13 4 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X974 : PLift (boxOK 13 4 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X975 : PLift (boxOK 13 5 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X976 : PLift (boxOK 14 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X977 : PLift (boxOK 14 1 1 2 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X978 : PLift (boxOK 14 1 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X979 : PLift (boxOK 14 1 1 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X980 : PLift (boxOK 14 1 2 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X981 : PLift (boxOK 14 1 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X982 : PLift (boxOK 14 1 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X983 : PLift (boxOK 14 1 3 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X984 : PLift (boxOK 14 1 3 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X985 : PLift (boxOK 14 1 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X986 : PLift (boxOK 14 2 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X987 : PLift (boxOK 14 2 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X988 : PLift (boxOK 14 2 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X989 : PLift (boxOK 14 2 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X990 : PLift (boxOK 14 2 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X991 : PLift (boxOK 14 2 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X992 : PLift (boxOK 14 3 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X993 : PLift (boxOK 14 3 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X994 : PLift (boxOK 14 3 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X995 : PLift (boxOK 14 4 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X996 : PLift (boxOK 15 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X997 : PLift (boxOK 15 1 1 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X998 : PLift (boxOK 15 1 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X999 : PLift (boxOK 15 1 2 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X1000 : PLift (boxOK 15 1 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1001 : PLift (boxOK 15 1 3 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1002 : PLift (boxOK 15 1 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1003 : PLift (boxOK 15 2 1 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X1004 : PLift (boxOK 15 2 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1005 : PLift (boxOK 15 2 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1006 : PLift (boxOK 15 2 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1007 : PLift (boxOK 15 3 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1008 : PLift (boxOK 15 3 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1009 : PLift (boxOK 15 3 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1010 : PLift (boxOK 15 4 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1011 : PLift (boxOK 16 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X1012 : PLift (boxOK 16 1 1 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1013 : PLift (boxOK 16 1 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1014 : PLift (boxOK 16 1 2 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X1015 : PLift (boxOK 16 1 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1016 : PLift (boxOK 16 1 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1017 : PLift (boxOK 16 2 1 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X1018 : PLift (boxOK 16 2 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1019 : PLift (boxOK 16 2 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1020 : PLift (boxOK 16 3 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1021 : PLift (boxOK 17 1 1 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X1022 : PLift (boxOK 17 1 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1023 : PLift (boxOK 17 1 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1024 : PLift (boxOK 17 1 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1025 : PLift (boxOK 17 1 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1026 : PLift (boxOK 17 2 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1027 : PLift (boxOK 17 2 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1028 : PLift (boxOK 17 2 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1029 : PLift (boxOK 17 3 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1030 : PLift (boxOK 18 1 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X1031 : PLift (boxOK 18 1 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1032 : PLift (boxOK 18 1 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1033 : PLift (boxOK 18 2 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1034 : PLift (boxOK 19 1 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X1035 : PLift (boxOK 19 1 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1036 : PLift (boxOK 19 1 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1037 : PLift (boxOK 19 2 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1038 : PLift (boxOK 20 1 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1039 : PLift (boxOK 20 2 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1040 : PLift (boxOK 21 1 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1041 : PLift (boxOK 22 1 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3] => boxOK b0 b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3] => decide (PF b0 b1 b2 b3 * 9454725 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1, 1], [2, 1, 1, 2], [2, 1, 1, 3], [2, 1, 1, 4], [2, 1, 1, 5], [2, 1, 1, 6], [2, 1, 1, 7], [2, 1, 1, 8], [2, 1, 2, 1], [2, 1, 2, 2], [2, 1, 2, 3], [2, 1, 2, 4], [2, 1, 2, 5], [2, 1, 2, 6], [2, 1, 2, 7], [2, 1, 3, 1], [2, 1, 3, 2], [2, 1, 3, 3], [2, 1, 3, 4], [2, 1, 3, 5], [2, 1, 3, 6], [2, 1, 4, 1], [2, 1, 4, 2], [2, 1, 4, 3], [2, 1, 4, 4], [2, 1, 4, 5], [2, 1, 5, 1], [2, 1, 5, 2], [2, 1, 5, 3], [2, 1, 5, 4], [2, 1, 5, 5], [2, 1, 6, 1], [2, 1, 6, 2], [2, 1, 6, 3], [2, 1, 6, 4], [2, 1, 7, 1], [2, 1, 7, 2], [2, 1, 7, 3], [2, 1, 8, 1], [2, 1, 8, 2]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[2, 1, 9, 1], [2, 2, 1, 1], [2, 2, 1, 2], [2, 2, 1, 3], [2, 2, 1, 4], [2, 2, 1, 5], [2, 2, 1, 6], [2, 2, 1, 7], [2, 2, 2, 1], [2, 2, 2, 2], [2, 2, 2, 3], [2, 2, 2, 4], [2, 2, 2, 5], [2, 2, 2, 6], [2, 2, 3, 1], [2, 2, 3, 2], [2, 2, 3, 3], [2, 2, 3, 4], [2, 2, 3, 5], [2, 2, 4, 1], [2, 2, 4, 2], [2, 2, 4, 3], [2, 2, 4, 4], [2, 2, 4, 5], [2, 2, 5, 1], [2, 2, 5, 2], [2, 2, 5, 3], [2, 2, 5, 4], [2, 2, 6, 1], [2, 2, 6, 2], [2, 2, 6, 3], [2, 2, 7, 1], [2, 2, 7, 2], [2, 2, 8, 1], [2, 3, 1, 1], [2, 3, 1, 2], [2, 3, 1, 3], [2, 3, 1, 4], [2, 3, 1, 5], [2, 3, 1, 6]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[2, 3, 2, 1], [2, 3, 2, 2], [2, 3, 2, 3], [2, 3, 2, 4], [2, 3, 2, 5], [2, 3, 2, 6], [2, 3, 3, 1], [2, 3, 3, 2], [2, 3, 3, 3], [2, 3, 3, 4], [2, 3, 3, 5], [2, 3, 4, 1], [2, 3, 4, 2], [2, 3, 4, 3], [2, 3, 4, 4], [2, 3, 5, 1], [2, 3, 5, 2], [2, 3, 5, 3], [2, 3, 6, 1], [2, 3, 6, 2], [2, 3, 7, 1], [2, 4, 1, 1], [2, 4, 1, 2], [2, 4, 1, 3], [2, 4, 1, 4], [2, 4, 1, 5], [2, 4, 1, 6], [2, 4, 2, 1], [2, 4, 2, 2], [2, 4, 2, 3], [2, 4, 2, 4], [2, 4, 2, 5], [2, 4, 3, 1], [2, 4, 3, 2], [2, 4, 3, 3], [2, 4, 3, 4], [2, 4, 4, 1], [2, 4, 4, 2], [2, 4, 4, 3], [2, 4, 5, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[2, 4, 5, 2], [2, 4, 6, 1], [2, 5, 1, 1], [2, 5, 1, 2], [2, 5, 1, 3], [2, 5, 1, 4], [2, 5, 1, 5], [2, 5, 2, 1], [2, 5, 2, 2], [2, 5, 2, 3], [2, 5, 2, 4], [2, 5, 3, 1], [2, 5, 3, 2], [2, 5, 3, 3], [2, 5, 4, 1], [2, 5, 4, 2], [2, 5, 5, 1], [2, 6, 1, 1], [2, 6, 1, 2], [2, 6, 1, 3], [2, 6, 1, 4], [2, 6, 2, 1], [2, 6, 2, 2], [2, 6, 2, 3], [2, 6, 3, 1], [2, 6, 3, 2], [2, 6, 4, 1], [2, 7, 1, 1], [2, 7, 1, 2], [2, 7, 1, 3], [2, 7, 2, 1], [2, 7, 2, 2], [2, 7, 3, 1], [2, 7, 4, 1], [2, 8, 1, 1], [2, 8, 1, 2], [2, 8, 2, 1], [2, 8, 3, 1], [2, 9, 1, 1], [2, 9, 1, 2]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL4 : List (List ℕ) :=
  [[2, 9, 2, 1], [2, 10, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, fun _ h => nomatch h⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [2, b1, b2, b3])))

private def cover2 : PLift ((allB2).filter liveP = liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3 ++ (liveL4))))) := ⟨by decide +kernel⟩

private lemma boxv2 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b1 b2 b3 < 2 * PF 2 b1 b2 b3) (hs : PF 2 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 2 b1 b2 b3 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 2 11 1 1 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 11 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 1 10 1 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 10 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 1 9 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 9 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [2, b1, b2, b3] ∈ allB2 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [2, b1, b2, b3] ∈ liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3 ++ (liveL4)))) := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [2, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC1 [2, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [2, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC3 [2, b1, b2, b3] h
  exact LC4 [2, b1, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 1, 6], [3, 1, 1, 7], [3, 1, 1, 8], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 2, 5], [3, 1, 2, 6], [3, 1, 2, 7], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 3, 4], [3, 1, 3, 5], [3, 1, 3, 6], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 4, 3], [3, 1, 4, 4], [3, 1, 4, 5], [3, 1, 5, 1], [3, 1, 5, 2], [3, 1, 5, 3], [3, 1, 5, 4], [3, 1, 6, 1], [3, 1, 6, 2], [3, 1, 6, 3], [3, 1, 7, 1], [3, 1, 7, 2], [3, 1, 8, 1], [3, 1, 8, 2], [3, 1, 9, 1], [3, 2, 1, 1], [3, 2, 1, 2]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL6 : List (List ℕ) :=
  [[3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 1, 5], [3, 2, 1, 6], [3, 2, 1, 7], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 2, 4], [3, 2, 2, 5], [3, 2, 2, 6], [3, 2, 3, 1], [3, 2, 3, 2], [3, 2, 3, 3], [3, 2, 3, 4], [3, 2, 3, 5], [3, 2, 4, 1], [3, 2, 4, 2], [3, 2, 4, 3], [3, 2, 4, 4], [3, 2, 5, 1], [3, 2, 5, 2], [3, 2, 5, 3], [3, 2, 6, 1], [3, 2, 6, 2], [3, 2, 7, 1], [3, 2, 7, 2], [3, 2, 8, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 1, 4], [3, 3, 1, 5], [3, 3, 1, 6], [3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 2, 3], [3, 3, 2, 4], [3, 3, 2, 5], [3, 3, 3, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL7 : List (List ℕ) :=
  [[3, 3, 3, 2], [3, 3, 3, 3], [3, 3, 3, 4], [3, 3, 4, 1], [3, 3, 4, 2], [3, 3, 4, 3], [3, 3, 5, 1], [3, 3, 5, 2], [3, 3, 5, 3], [3, 3, 6, 1], [3, 3, 6, 2], [3, 3, 7, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3], [3, 4, 1, 4], [3, 4, 1, 5], [3, 4, 2, 1], [3, 4, 2, 2], [3, 4, 2, 3], [3, 4, 2, 4], [3, 4, 3, 1], [3, 4, 3, 2], [3, 4, 3, 3], [3, 4, 4, 1], [3, 4, 4, 2], [3, 4, 4, 3], [3, 4, 5, 1], [3, 4, 5, 2], [3, 4, 6, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 1, 3], [3, 5, 1, 4], [3, 5, 2, 1], [3, 5, 2, 2], [3, 5, 2, 3], [3, 5, 2, 4], [3, 5, 3, 1], [3, 5, 3, 2]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL8 : List (List ℕ) :=
  [[3, 5, 3, 3], [3, 5, 4, 1], [3, 5, 4, 2], [3, 5, 5, 1], [3, 6, 1, 1], [3, 6, 1, 2], [3, 6, 1, 3], [3, 6, 1, 4], [3, 6, 2, 1], [3, 6, 2, 2], [3, 6, 2, 3], [3, 6, 3, 1], [3, 6, 3, 2], [3, 6, 4, 1], [3, 7, 1, 1], [3, 7, 1, 2], [3, 7, 1, 3], [3, 7, 2, 1], [3, 7, 2, 2], [3, 7, 3, 1], [3, 8, 1, 1], [3, 8, 1, 2], [3, 8, 2, 1], [3, 9, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [3, b1, b2, b3])))

private def cover3 : PLift ((allB3).filter liveP = liveL5 ++ (liveL6 ++ (liveL7 ++ (liveL8)))) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b1 b2 b3 < 2 * PF 3 b1 b2 b3) (hs : PF 3 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 3 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 1 10 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 10 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 1 9 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 9 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [3, b1, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b1, b2, b3] ∈ liveL5 ++ (liveL6 ++ (liveL7 ++ (liveL8))) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC5 [3, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC6 [3, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC7 [3, b1, b2, b3] h
  exact LC8 [3, b1, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 1, 6], [4, 1, 1, 7], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 2, 5], [4, 1, 2, 6], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 3, 4], [4, 1, 3, 5], [4, 1, 3, 6], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 4, 3], [4, 1, 4, 4], [4, 1, 4, 5], [4, 1, 5, 1], [4, 1, 5, 2], [4, 1, 5, 3], [4, 1, 5, 4], [4, 1, 6, 1], [4, 1, 6, 2], [4, 1, 6, 3], [4, 1, 7, 1], [4, 1, 7, 2], [4, 1, 8, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3], [4, 2, 1, 4], [4, 2, 1, 5], [4, 2, 1, 6]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL10 : List (List ℕ) :=
  [[4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 2, 3], [4, 2, 2, 4], [4, 2, 2, 5], [4, 2, 2, 6], [4, 2, 3, 1], [4, 2, 3, 2], [4, 2, 3, 3], [4, 2, 3, 4], [4, 2, 3, 5], [4, 2, 4, 1], [4, 2, 4, 2], [4, 2, 4, 3], [4, 2, 4, 4], [4, 2, 5, 1], [4, 2, 5, 2], [4, 2, 5, 3], [4, 2, 6, 1], [4, 2, 6, 2], [4, 2, 7, 1], [4, 3, 1, 1], [4, 3, 1, 2], [4, 3, 1, 3], [4, 3, 1, 4], [4, 3, 1, 5], [4, 3, 1, 6], [4, 3, 2, 1], [4, 3, 2, 2], [4, 3, 2, 3], [4, 3, 2, 4], [4, 3, 2, 5], [4, 3, 3, 1], [4, 3, 3, 2], [4, 3, 3, 3], [4, 3, 3, 4], [4, 3, 4, 1], [4, 3, 4, 2], [4, 3, 4, 3], [4, 3, 5, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, List.forall_mem_cons.mpr ⟨X381.down, List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL11 : List (List ℕ) :=
  [[4, 3, 5, 2], [4, 3, 6, 1], [4, 4, 1, 1], [4, 4, 1, 2], [4, 4, 1, 3], [4, 4, 1, 4], [4, 4, 1, 5], [4, 4, 2, 1], [4, 4, 2, 2], [4, 4, 2, 3], [4, 4, 2, 4], [4, 4, 3, 1], [4, 4, 3, 2], [4, 4, 3, 3], [4, 4, 4, 1], [4, 4, 4, 2], [4, 4, 5, 1], [4, 5, 1, 1], [4, 5, 1, 2], [4, 5, 1, 3], [4, 5, 1, 4], [4, 5, 2, 1], [4, 5, 2, 2], [4, 5, 2, 3], [4, 5, 3, 1], [4, 5, 3, 2], [4, 5, 4, 1], [4, 5, 5, 1], [4, 6, 1, 1], [4, 6, 1, 2], [4, 6, 1, 3], [4, 6, 2, 1], [4, 6, 2, 2], [4, 6, 3, 1], [4, 6, 4, 1], [4, 7, 1, 1], [4, 7, 1, 2], [4, 7, 2, 1], [4, 7, 2, 2], [4, 7, 3, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X386.down, List.forall_mem_cons.mpr ⟨X387.down, List.forall_mem_cons.mpr ⟨X388.down, List.forall_mem_cons.mpr ⟨X389.down, List.forall_mem_cons.mpr ⟨X390.down, List.forall_mem_cons.mpr ⟨X391.down, List.forall_mem_cons.mpr ⟨X392.down, List.forall_mem_cons.mpr ⟨X393.down, List.forall_mem_cons.mpr ⟨X394.down, List.forall_mem_cons.mpr ⟨X395.down, List.forall_mem_cons.mpr ⟨X396.down, List.forall_mem_cons.mpr ⟨X397.down, List.forall_mem_cons.mpr ⟨X398.down, List.forall_mem_cons.mpr ⟨X399.down, List.forall_mem_cons.mpr ⟨X400.down, List.forall_mem_cons.mpr ⟨X401.down, List.forall_mem_cons.mpr ⟨X402.down, List.forall_mem_cons.mpr ⟨X403.down, List.forall_mem_cons.mpr ⟨X404.down, List.forall_mem_cons.mpr ⟨X405.down, List.forall_mem_cons.mpr ⟨X406.down, List.forall_mem_cons.mpr ⟨X407.down, List.forall_mem_cons.mpr ⟨X408.down, List.forall_mem_cons.mpr ⟨X409.down, List.forall_mem_cons.mpr ⟨X410.down, List.forall_mem_cons.mpr ⟨X411.down, List.forall_mem_cons.mpr ⟨X412.down, List.forall_mem_cons.mpr ⟨X413.down, List.forall_mem_cons.mpr ⟨X414.down, List.forall_mem_cons.mpr ⟨X415.down, List.forall_mem_cons.mpr ⟨X416.down, List.forall_mem_cons.mpr ⟨X417.down, List.forall_mem_cons.mpr ⟨X418.down, List.forall_mem_cons.mpr ⟨X419.down, List.forall_mem_cons.mpr ⟨X420.down, List.forall_mem_cons.mpr ⟨X421.down, List.forall_mem_cons.mpr ⟨X422.down, List.forall_mem_cons.mpr ⟨X423.down, List.forall_mem_cons.mpr ⟨X424.down, List.forall_mem_cons.mpr ⟨X425.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL12 : List (List ℕ) :=
  [[4, 8, 1, 1], [4, 8, 1, 2], [4, 8, 2, 1], [4, 9, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X426.down, List.forall_mem_cons.mpr ⟨X427.down, List.forall_mem_cons.mpr ⟨X428.down, List.forall_mem_cons.mpr ⟨X429.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [4, b1, b2, b3])))

private def cover4 : PLift ((allB4).filter liveP = liveL9 ++ (liveL10 ++ (liveL11 ++ (liveL12)))) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b1 b2 b3 < 2 * PF 4 b1 b2 b3) (hs : PF 4 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 4 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 10 1 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 10 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 1 9 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 9 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 1 8 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 8 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [4, b1, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b1, b2, b3] ∈ liveL9 ++ (liveL10 ++ (liveL11 ++ (liveL12))) := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC9 [4, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC10 [4, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC11 [4, b1, b2, b3] h
  exact LC12 [4, b1, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 1, 6], [5, 1, 1, 7], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 2, 5], [5, 1, 2, 6], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 3, 4], [5, 1, 3, 5], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 4, 3], [5, 1, 4, 4], [5, 1, 5, 1], [5, 1, 5, 2], [5, 1, 5, 3], [5, 1, 6, 1], [5, 1, 6, 2], [5, 1, 6, 3], [5, 1, 7, 1], [5, 1, 7, 2], [5, 1, 8, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 1, 3], [5, 2, 1, 4], [5, 2, 1, 5], [5, 2, 1, 6], [5, 2, 2, 1], [5, 2, 2, 2], [5, 2, 2, 3]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X430.down, List.forall_mem_cons.mpr ⟨X431.down, List.forall_mem_cons.mpr ⟨X432.down, List.forall_mem_cons.mpr ⟨X433.down, List.forall_mem_cons.mpr ⟨X434.down, List.forall_mem_cons.mpr ⟨X435.down, List.forall_mem_cons.mpr ⟨X436.down, List.forall_mem_cons.mpr ⟨X437.down, List.forall_mem_cons.mpr ⟨X438.down, List.forall_mem_cons.mpr ⟨X439.down, List.forall_mem_cons.mpr ⟨X440.down, List.forall_mem_cons.mpr ⟨X441.down, List.forall_mem_cons.mpr ⟨X442.down, List.forall_mem_cons.mpr ⟨X443.down, List.forall_mem_cons.mpr ⟨X444.down, List.forall_mem_cons.mpr ⟨X445.down, List.forall_mem_cons.mpr ⟨X446.down, List.forall_mem_cons.mpr ⟨X447.down, List.forall_mem_cons.mpr ⟨X448.down, List.forall_mem_cons.mpr ⟨X449.down, List.forall_mem_cons.mpr ⟨X450.down, List.forall_mem_cons.mpr ⟨X451.down, List.forall_mem_cons.mpr ⟨X452.down, List.forall_mem_cons.mpr ⟨X453.down, List.forall_mem_cons.mpr ⟨X454.down, List.forall_mem_cons.mpr ⟨X455.down, List.forall_mem_cons.mpr ⟨X456.down, List.forall_mem_cons.mpr ⟨X457.down, List.forall_mem_cons.mpr ⟨X458.down, List.forall_mem_cons.mpr ⟨X459.down, List.forall_mem_cons.mpr ⟨X460.down, List.forall_mem_cons.mpr ⟨X461.down, List.forall_mem_cons.mpr ⟨X462.down, List.forall_mem_cons.mpr ⟨X463.down, List.forall_mem_cons.mpr ⟨X464.down, List.forall_mem_cons.mpr ⟨X465.down, List.forall_mem_cons.mpr ⟨X466.down, List.forall_mem_cons.mpr ⟨X467.down, List.forall_mem_cons.mpr ⟨X468.down, List.forall_mem_cons.mpr ⟨X469.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL14 : List (List ℕ) :=
  [[5, 2, 2, 4], [5, 2, 2, 5], [5, 2, 3, 1], [5, 2, 3, 2], [5, 2, 3, 3], [5, 2, 3, 4], [5, 2, 4, 1], [5, 2, 4, 2], [5, 2, 4, 3], [5, 2, 5, 1], [5, 2, 5, 2], [5, 2, 5, 3], [5, 2, 6, 1], [5, 2, 6, 2], [5, 2, 7, 1], [5, 3, 1, 1], [5, 3, 1, 2], [5, 3, 1, 3], [5, 3, 1, 4], [5, 3, 1, 5], [5, 3, 2, 1], [5, 3, 2, 2], [5, 3, 2, 3], [5, 3, 2, 4], [5, 3, 3, 1], [5, 3, 3, 2], [5, 3, 3, 3], [5, 3, 3, 4], [5, 3, 4, 1], [5, 3, 4, 2], [5, 3, 4, 3], [5, 3, 5, 1], [5, 3, 5, 2], [5, 3, 6, 1], [5, 4, 1, 1], [5, 4, 1, 2], [5, 4, 1, 3], [5, 4, 1, 4], [5, 4, 2, 1], [5, 4, 2, 2]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X470.down, List.forall_mem_cons.mpr ⟨X471.down, List.forall_mem_cons.mpr ⟨X472.down, List.forall_mem_cons.mpr ⟨X473.down, List.forall_mem_cons.mpr ⟨X474.down, List.forall_mem_cons.mpr ⟨X475.down, List.forall_mem_cons.mpr ⟨X476.down, List.forall_mem_cons.mpr ⟨X477.down, List.forall_mem_cons.mpr ⟨X478.down, List.forall_mem_cons.mpr ⟨X479.down, List.forall_mem_cons.mpr ⟨X480.down, List.forall_mem_cons.mpr ⟨X481.down, List.forall_mem_cons.mpr ⟨X482.down, List.forall_mem_cons.mpr ⟨X483.down, List.forall_mem_cons.mpr ⟨X484.down, List.forall_mem_cons.mpr ⟨X485.down, List.forall_mem_cons.mpr ⟨X486.down, List.forall_mem_cons.mpr ⟨X487.down, List.forall_mem_cons.mpr ⟨X488.down, List.forall_mem_cons.mpr ⟨X489.down, List.forall_mem_cons.mpr ⟨X490.down, List.forall_mem_cons.mpr ⟨X491.down, List.forall_mem_cons.mpr ⟨X492.down, List.forall_mem_cons.mpr ⟨X493.down, List.forall_mem_cons.mpr ⟨X494.down, List.forall_mem_cons.mpr ⟨X495.down, List.forall_mem_cons.mpr ⟨X496.down, List.forall_mem_cons.mpr ⟨X497.down, List.forall_mem_cons.mpr ⟨X498.down, List.forall_mem_cons.mpr ⟨X499.down, List.forall_mem_cons.mpr ⟨X500.down, List.forall_mem_cons.mpr ⟨X501.down, List.forall_mem_cons.mpr ⟨X502.down, List.forall_mem_cons.mpr ⟨X503.down, List.forall_mem_cons.mpr ⟨X504.down, List.forall_mem_cons.mpr ⟨X505.down, List.forall_mem_cons.mpr ⟨X506.down, List.forall_mem_cons.mpr ⟨X507.down, List.forall_mem_cons.mpr ⟨X508.down, List.forall_mem_cons.mpr ⟨X509.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL15 : List (List ℕ) :=
  [[5, 4, 2, 3], [5, 4, 2, 4], [5, 4, 3, 1], [5, 4, 3, 2], [5, 4, 3, 3], [5, 4, 4, 1], [5, 4, 4, 2], [5, 4, 5, 1], [5, 5, 1, 1], [5, 5, 1, 2], [5, 5, 1, 3], [5, 5, 1, 4], [5, 5, 2, 1], [5, 5, 2, 2], [5, 5, 2, 3], [5, 5, 3, 1], [5, 5, 3, 2], [5, 5, 4, 1], [5, 6, 1, 1], [5, 6, 1, 2], [5, 6, 1, 3], [5, 6, 2, 1], [5, 6, 2, 2], [5, 6, 3, 1], [5, 7, 1, 1], [5, 7, 1, 2], [5, 7, 2, 1], [5, 8, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X510.down, List.forall_mem_cons.mpr ⟨X511.down, List.forall_mem_cons.mpr ⟨X512.down, List.forall_mem_cons.mpr ⟨X513.down, List.forall_mem_cons.mpr ⟨X514.down, List.forall_mem_cons.mpr ⟨X515.down, List.forall_mem_cons.mpr ⟨X516.down, List.forall_mem_cons.mpr ⟨X517.down, List.forall_mem_cons.mpr ⟨X518.down, List.forall_mem_cons.mpr ⟨X519.down, List.forall_mem_cons.mpr ⟨X520.down, List.forall_mem_cons.mpr ⟨X521.down, List.forall_mem_cons.mpr ⟨X522.down, List.forall_mem_cons.mpr ⟨X523.down, List.forall_mem_cons.mpr ⟨X524.down, List.forall_mem_cons.mpr ⟨X525.down, List.forall_mem_cons.mpr ⟨X526.down, List.forall_mem_cons.mpr ⟨X527.down, List.forall_mem_cons.mpr ⟨X528.down, List.forall_mem_cons.mpr ⟨X529.down, List.forall_mem_cons.mpr ⟨X530.down, List.forall_mem_cons.mpr ⟨X531.down, List.forall_mem_cons.mpr ⟨X532.down, List.forall_mem_cons.mpr ⟨X533.down, List.forall_mem_cons.mpr ⟨X534.down, List.forall_mem_cons.mpr ⟨X535.down, List.forall_mem_cons.mpr ⟨X536.down, List.forall_mem_cons.mpr ⟨X537.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [5, b1, b2, b3])))

private def cover5 : PLift ((allB5).filter liveP = liveL13 ++ (liveL14 ++ (liveL15))) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b1 b2 b3 < 2 * PF 5 b1 b2 b3) (hs : PF 5 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 5 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 1 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 9 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 1 9 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 9 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 1 1 8 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 8 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [5, b1, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b1, b2, b3] ∈ liveL13 ++ (liveL14 ++ (liveL15)) := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC13 [5, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC14 [5, b1, b2, b3] h
  exact LC15 [5, b1, b2, b3] hlv

private def liveL16 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 1, 5], [6, 1, 1, 6], [6, 1, 1, 7], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 2, 4], [6, 1, 2, 5], [6, 1, 2, 6], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 3, 3], [6, 1, 3, 4], [6, 1, 3, 5], [6, 1, 4, 1], [6, 1, 4, 2], [6, 1, 4, 3], [6, 1, 4, 4], [6, 1, 5, 1], [6, 1, 5, 2], [6, 1, 5, 3], [6, 1, 6, 1], [6, 1, 6, 2], [6, 1, 7, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 1, 3], [6, 2, 1, 4], [6, 2, 1, 5], [6, 2, 1, 6], [6, 2, 2, 1], [6, 2, 2, 2], [6, 2, 2, 3], [6, 2, 2, 4], [6, 2, 2, 5], [6, 2, 3, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X538.down, List.forall_mem_cons.mpr ⟨X539.down, List.forall_mem_cons.mpr ⟨X540.down, List.forall_mem_cons.mpr ⟨X541.down, List.forall_mem_cons.mpr ⟨X542.down, List.forall_mem_cons.mpr ⟨X543.down, List.forall_mem_cons.mpr ⟨X544.down, List.forall_mem_cons.mpr ⟨X545.down, List.forall_mem_cons.mpr ⟨X546.down, List.forall_mem_cons.mpr ⟨X547.down, List.forall_mem_cons.mpr ⟨X548.down, List.forall_mem_cons.mpr ⟨X549.down, List.forall_mem_cons.mpr ⟨X550.down, List.forall_mem_cons.mpr ⟨X551.down, List.forall_mem_cons.mpr ⟨X552.down, List.forall_mem_cons.mpr ⟨X553.down, List.forall_mem_cons.mpr ⟨X554.down, List.forall_mem_cons.mpr ⟨X555.down, List.forall_mem_cons.mpr ⟨X556.down, List.forall_mem_cons.mpr ⟨X557.down, List.forall_mem_cons.mpr ⟨X558.down, List.forall_mem_cons.mpr ⟨X559.down, List.forall_mem_cons.mpr ⟨X560.down, List.forall_mem_cons.mpr ⟨X561.down, List.forall_mem_cons.mpr ⟨X562.down, List.forall_mem_cons.mpr ⟨X563.down, List.forall_mem_cons.mpr ⟨X564.down, List.forall_mem_cons.mpr ⟨X565.down, List.forall_mem_cons.mpr ⟨X566.down, List.forall_mem_cons.mpr ⟨X567.down, List.forall_mem_cons.mpr ⟨X568.down, List.forall_mem_cons.mpr ⟨X569.down, List.forall_mem_cons.mpr ⟨X570.down, List.forall_mem_cons.mpr ⟨X571.down, List.forall_mem_cons.mpr ⟨X572.down, List.forall_mem_cons.mpr ⟨X573.down, List.forall_mem_cons.mpr ⟨X574.down, List.forall_mem_cons.mpr ⟨X575.down, List.forall_mem_cons.mpr ⟨X576.down, List.forall_mem_cons.mpr ⟨X577.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL17 : List (List ℕ) :=
  [[6, 2, 3, 2], [6, 2, 3, 3], [6, 2, 3, 4], [6, 2, 4, 1], [6, 2, 4, 2], [6, 2, 4, 3], [6, 2, 5, 1], [6, 2, 5, 2], [6, 2, 6, 1], [6, 2, 7, 1], [6, 3, 1, 1], [6, 3, 1, 2], [6, 3, 1, 3], [6, 3, 1, 4], [6, 3, 1, 5], [6, 3, 2, 1], [6, 3, 2, 2], [6, 3, 2, 3], [6, 3, 2, 4], [6, 3, 3, 1], [6, 3, 3, 2], [6, 3, 3, 3], [6, 3, 4, 1], [6, 3, 4, 2], [6, 3, 5, 1], [6, 3, 6, 1], [6, 4, 1, 1], [6, 4, 1, 2], [6, 4, 1, 3], [6, 4, 1, 4], [6, 4, 2, 1], [6, 4, 2, 2], [6, 4, 2, 3], [6, 4, 3, 1], [6, 4, 3, 2], [6, 4, 4, 1], [6, 4, 5, 1], [6, 5, 1, 1], [6, 5, 1, 2], [6, 5, 1, 3]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X578.down, List.forall_mem_cons.mpr ⟨X579.down, List.forall_mem_cons.mpr ⟨X580.down, List.forall_mem_cons.mpr ⟨X581.down, List.forall_mem_cons.mpr ⟨X582.down, List.forall_mem_cons.mpr ⟨X583.down, List.forall_mem_cons.mpr ⟨X584.down, List.forall_mem_cons.mpr ⟨X585.down, List.forall_mem_cons.mpr ⟨X586.down, List.forall_mem_cons.mpr ⟨X587.down, List.forall_mem_cons.mpr ⟨X588.down, List.forall_mem_cons.mpr ⟨X589.down, List.forall_mem_cons.mpr ⟨X590.down, List.forall_mem_cons.mpr ⟨X591.down, List.forall_mem_cons.mpr ⟨X592.down, List.forall_mem_cons.mpr ⟨X593.down, List.forall_mem_cons.mpr ⟨X594.down, List.forall_mem_cons.mpr ⟨X595.down, List.forall_mem_cons.mpr ⟨X596.down, List.forall_mem_cons.mpr ⟨X597.down, List.forall_mem_cons.mpr ⟨X598.down, List.forall_mem_cons.mpr ⟨X599.down, List.forall_mem_cons.mpr ⟨X600.down, List.forall_mem_cons.mpr ⟨X601.down, List.forall_mem_cons.mpr ⟨X602.down, List.forall_mem_cons.mpr ⟨X603.down, List.forall_mem_cons.mpr ⟨X604.down, List.forall_mem_cons.mpr ⟨X605.down, List.forall_mem_cons.mpr ⟨X606.down, List.forall_mem_cons.mpr ⟨X607.down, List.forall_mem_cons.mpr ⟨X608.down, List.forall_mem_cons.mpr ⟨X609.down, List.forall_mem_cons.mpr ⟨X610.down, List.forall_mem_cons.mpr ⟨X611.down, List.forall_mem_cons.mpr ⟨X612.down, List.forall_mem_cons.mpr ⟨X613.down, List.forall_mem_cons.mpr ⟨X614.down, List.forall_mem_cons.mpr ⟨X615.down, List.forall_mem_cons.mpr ⟨X616.down, List.forall_mem_cons.mpr ⟨X617.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL18 : List (List ℕ) :=
  [[6, 5, 2, 1], [6, 5, 2, 2], [6, 5, 3, 1], [6, 5, 3, 2], [6, 5, 4, 1], [6, 6, 1, 1], [6, 6, 1, 2], [6, 6, 2, 1], [6, 6, 2, 2], [6, 6, 3, 1], [6, 7, 1, 1], [6, 7, 1, 2], [6, 7, 2, 1], [6, 8, 1, 1]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X618.down, List.forall_mem_cons.mpr ⟨X619.down, List.forall_mem_cons.mpr ⟨X620.down, List.forall_mem_cons.mpr ⟨X621.down, List.forall_mem_cons.mpr ⟨X622.down, List.forall_mem_cons.mpr ⟨X623.down, List.forall_mem_cons.mpr ⟨X624.down, List.forall_mem_cons.mpr ⟨X625.down, List.forall_mem_cons.mpr ⟨X626.down, List.forall_mem_cons.mpr ⟨X627.down, List.forall_mem_cons.mpr ⟨X628.down, List.forall_mem_cons.mpr ⟨X629.down, List.forall_mem_cons.mpr ⟨X630.down, List.forall_mem_cons.mpr ⟨X631.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [6, b1, b2, b3])))

private def cover6 : PLift ((allB6).filter liveP = liveL16 ++ (liveL17 ++ (liveL18))) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b1 b2 b3 < 2 * PF 6 b1 b2 b3) (hs : PF 6 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 6 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 6 9 1 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 9 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 1 8 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 8 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 1 1 8 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 8 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [6, b1, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b1, b2, b3] ∈ liveL16 ++ (liveL17 ++ (liveL18)) := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC16 [6, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC17 [6, b1, b2, b3] h
  exact LC18 [6, b1, b2, b3] hlv

private def liveL19 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 1, 5], [7, 1, 1, 6], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 2, 4], [7, 1, 2, 5], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 3, 3], [7, 1, 3, 4], [7, 1, 4, 1], [7, 1, 4, 2], [7, 1, 4, 3], [7, 1, 4, 4], [7, 1, 5, 1], [7, 1, 5, 2], [7, 1, 5, 3], [7, 1, 6, 1], [7, 1, 6, 2], [7, 1, 7, 1], [7, 2, 1, 1], [7, 2, 1, 2], [7, 2, 1, 3], [7, 2, 1, 4], [7, 2, 1, 5], [7, 2, 2, 1], [7, 2, 2, 2], [7, 2, 2, 3], [7, 2, 2, 4], [7, 2, 3, 1], [7, 2, 3, 2], [7, 2, 3, 3], [7, 2, 3, 4], [7, 2, 4, 1], [7, 2, 4, 2]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X632.down, List.forall_mem_cons.mpr ⟨X633.down, List.forall_mem_cons.mpr ⟨X634.down, List.forall_mem_cons.mpr ⟨X635.down, List.forall_mem_cons.mpr ⟨X636.down, List.forall_mem_cons.mpr ⟨X637.down, List.forall_mem_cons.mpr ⟨X638.down, List.forall_mem_cons.mpr ⟨X639.down, List.forall_mem_cons.mpr ⟨X640.down, List.forall_mem_cons.mpr ⟨X641.down, List.forall_mem_cons.mpr ⟨X642.down, List.forall_mem_cons.mpr ⟨X643.down, List.forall_mem_cons.mpr ⟨X644.down, List.forall_mem_cons.mpr ⟨X645.down, List.forall_mem_cons.mpr ⟨X646.down, List.forall_mem_cons.mpr ⟨X647.down, List.forall_mem_cons.mpr ⟨X648.down, List.forall_mem_cons.mpr ⟨X649.down, List.forall_mem_cons.mpr ⟨X650.down, List.forall_mem_cons.mpr ⟨X651.down, List.forall_mem_cons.mpr ⟨X652.down, List.forall_mem_cons.mpr ⟨X653.down, List.forall_mem_cons.mpr ⟨X654.down, List.forall_mem_cons.mpr ⟨X655.down, List.forall_mem_cons.mpr ⟨X656.down, List.forall_mem_cons.mpr ⟨X657.down, List.forall_mem_cons.mpr ⟨X658.down, List.forall_mem_cons.mpr ⟨X659.down, List.forall_mem_cons.mpr ⟨X660.down, List.forall_mem_cons.mpr ⟨X661.down, List.forall_mem_cons.mpr ⟨X662.down, List.forall_mem_cons.mpr ⟨X663.down, List.forall_mem_cons.mpr ⟨X664.down, List.forall_mem_cons.mpr ⟨X665.down, List.forall_mem_cons.mpr ⟨X666.down, List.forall_mem_cons.mpr ⟨X667.down, List.forall_mem_cons.mpr ⟨X668.down, List.forall_mem_cons.mpr ⟨X669.down, List.forall_mem_cons.mpr ⟨X670.down, List.forall_mem_cons.mpr ⟨X671.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL20 : List (List ℕ) :=
  [[7, 2, 4, 3], [7, 2, 5, 1], [7, 2, 5, 2], [7, 2, 6, 1], [7, 3, 1, 1], [7, 3, 1, 2], [7, 3, 1, 3], [7, 3, 1, 4], [7, 3, 1, 5], [7, 3, 2, 1], [7, 3, 2, 2], [7, 3, 2, 3], [7, 3, 2, 4], [7, 3, 3, 1], [7, 3, 3, 2], [7, 3, 3, 3], [7, 3, 4, 1], [7, 3, 4, 2], [7, 3, 5, 1], [7, 4, 1, 1], [7, 4, 1, 2], [7, 4, 1, 3], [7, 4, 1, 4], [7, 4, 2, 1], [7, 4, 2, 2], [7, 4, 2, 3], [7, 4, 3, 1], [7, 4, 3, 2], [7, 4, 4, 1], [7, 5, 1, 1], [7, 5, 1, 2], [7, 5, 1, 3], [7, 5, 2, 1], [7, 5, 2, 2], [7, 5, 3, 1], [7, 6, 1, 1], [7, 6, 1, 2], [7, 6, 2, 1], [7, 7, 1, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X672.down, List.forall_mem_cons.mpr ⟨X673.down, List.forall_mem_cons.mpr ⟨X674.down, List.forall_mem_cons.mpr ⟨X675.down, List.forall_mem_cons.mpr ⟨X676.down, List.forall_mem_cons.mpr ⟨X677.down, List.forall_mem_cons.mpr ⟨X678.down, List.forall_mem_cons.mpr ⟨X679.down, List.forall_mem_cons.mpr ⟨X680.down, List.forall_mem_cons.mpr ⟨X681.down, List.forall_mem_cons.mpr ⟨X682.down, List.forall_mem_cons.mpr ⟨X683.down, List.forall_mem_cons.mpr ⟨X684.down, List.forall_mem_cons.mpr ⟨X685.down, List.forall_mem_cons.mpr ⟨X686.down, List.forall_mem_cons.mpr ⟨X687.down, List.forall_mem_cons.mpr ⟨X688.down, List.forall_mem_cons.mpr ⟨X689.down, List.forall_mem_cons.mpr ⟨X690.down, List.forall_mem_cons.mpr ⟨X691.down, List.forall_mem_cons.mpr ⟨X692.down, List.forall_mem_cons.mpr ⟨X693.down, List.forall_mem_cons.mpr ⟨X694.down, List.forall_mem_cons.mpr ⟨X695.down, List.forall_mem_cons.mpr ⟨X696.down, List.forall_mem_cons.mpr ⟨X697.down, List.forall_mem_cons.mpr ⟨X698.down, List.forall_mem_cons.mpr ⟨X699.down, List.forall_mem_cons.mpr ⟨X700.down, List.forall_mem_cons.mpr ⟨X701.down, List.forall_mem_cons.mpr ⟨X702.down, List.forall_mem_cons.mpr ⟨X703.down, List.forall_mem_cons.mpr ⟨X704.down, List.forall_mem_cons.mpr ⟨X705.down, List.forall_mem_cons.mpr ⟨X706.down, List.forall_mem_cons.mpr ⟨X707.down, List.forall_mem_cons.mpr ⟨X708.down, List.forall_mem_cons.mpr ⟨X709.down, List.forall_mem_cons.mpr ⟨X710.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [7, b1, b2, b3])))

private def cover7 : PLift ((allB7).filter liveP = liveL19 ++ (liveL20)) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b1 b2 b3 < 2 * PF 7 b1 b2 b3) (hs : PF 7 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 7 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 8 1 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 8 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 1 8 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 8 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 1 1 7 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 7 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [7, b1, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b1, b2, b3] ∈ liveL19 ++ (liveL20) := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC19 [7, b1, b2, b3] h
  exact LC20 [7, b1, b2, b3] hlv

private def liveL21 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 1, 5], [8, 1, 1, 6], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 2, 4], [8, 1, 2, 5], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 3, 3], [8, 1, 3, 4], [8, 1, 4, 1], [8, 1, 4, 2], [8, 1, 4, 3], [8, 1, 5, 1], [8, 1, 5, 2], [8, 1, 6, 1], [8, 1, 7, 1], [8, 2, 1, 1], [8, 2, 1, 2], [8, 2, 1, 3], [8, 2, 1, 4], [8, 2, 1, 5], [8, 2, 2, 1], [8, 2, 2, 2], [8, 2, 2, 3], [8, 2, 2, 4], [8, 2, 3, 1], [8, 2, 3, 2], [8, 2, 3, 3], [8, 2, 4, 1], [8, 2, 4, 2], [8, 2, 5, 1], [8, 2, 6, 1], [8, 3, 1, 1], [8, 3, 1, 2]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X711.down, List.forall_mem_cons.mpr ⟨X712.down, List.forall_mem_cons.mpr ⟨X713.down, List.forall_mem_cons.mpr ⟨X714.down, List.forall_mem_cons.mpr ⟨X715.down, List.forall_mem_cons.mpr ⟨X716.down, List.forall_mem_cons.mpr ⟨X717.down, List.forall_mem_cons.mpr ⟨X718.down, List.forall_mem_cons.mpr ⟨X719.down, List.forall_mem_cons.mpr ⟨X720.down, List.forall_mem_cons.mpr ⟨X721.down, List.forall_mem_cons.mpr ⟨X722.down, List.forall_mem_cons.mpr ⟨X723.down, List.forall_mem_cons.mpr ⟨X724.down, List.forall_mem_cons.mpr ⟨X725.down, List.forall_mem_cons.mpr ⟨X726.down, List.forall_mem_cons.mpr ⟨X727.down, List.forall_mem_cons.mpr ⟨X728.down, List.forall_mem_cons.mpr ⟨X729.down, List.forall_mem_cons.mpr ⟨X730.down, List.forall_mem_cons.mpr ⟨X731.down, List.forall_mem_cons.mpr ⟨X732.down, List.forall_mem_cons.mpr ⟨X733.down, List.forall_mem_cons.mpr ⟨X734.down, List.forall_mem_cons.mpr ⟨X735.down, List.forall_mem_cons.mpr ⟨X736.down, List.forall_mem_cons.mpr ⟨X737.down, List.forall_mem_cons.mpr ⟨X738.down, List.forall_mem_cons.mpr ⟨X739.down, List.forall_mem_cons.mpr ⟨X740.down, List.forall_mem_cons.mpr ⟨X741.down, List.forall_mem_cons.mpr ⟨X742.down, List.forall_mem_cons.mpr ⟨X743.down, List.forall_mem_cons.mpr ⟨X744.down, List.forall_mem_cons.mpr ⟨X745.down, List.forall_mem_cons.mpr ⟨X746.down, List.forall_mem_cons.mpr ⟨X747.down, List.forall_mem_cons.mpr ⟨X748.down, List.forall_mem_cons.mpr ⟨X749.down, List.forall_mem_cons.mpr ⟨X750.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL22 : List (List ℕ) :=
  [[8, 3, 1, 3], [8, 3, 1, 4], [8, 3, 2, 1], [8, 3, 2, 2], [8, 3, 2, 3], [8, 3, 3, 1], [8, 3, 3, 2], [8, 3, 4, 1], [8, 3, 4, 2], [8, 3, 5, 1], [8, 4, 1, 1], [8, 4, 1, 2], [8, 4, 1, 3], [8, 4, 2, 1], [8, 4, 2, 2], [8, 4, 3, 1], [8, 4, 3, 2], [8, 4, 4, 1], [8, 5, 1, 1], [8, 5, 1, 2], [8, 5, 1, 3], [8, 5, 2, 1], [8, 5, 2, 2], [8, 5, 3, 1], [8, 6, 1, 1], [8, 6, 1, 2], [8, 6, 2, 1], [8, 7, 1, 1]]

private lemma LC22 : ∀ l ∈ liveL22, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X751.down, List.forall_mem_cons.mpr ⟨X752.down, List.forall_mem_cons.mpr ⟨X753.down, List.forall_mem_cons.mpr ⟨X754.down, List.forall_mem_cons.mpr ⟨X755.down, List.forall_mem_cons.mpr ⟨X756.down, List.forall_mem_cons.mpr ⟨X757.down, List.forall_mem_cons.mpr ⟨X758.down, List.forall_mem_cons.mpr ⟨X759.down, List.forall_mem_cons.mpr ⟨X760.down, List.forall_mem_cons.mpr ⟨X761.down, List.forall_mem_cons.mpr ⟨X762.down, List.forall_mem_cons.mpr ⟨X763.down, List.forall_mem_cons.mpr ⟨X764.down, List.forall_mem_cons.mpr ⟨X765.down, List.forall_mem_cons.mpr ⟨X766.down, List.forall_mem_cons.mpr ⟨X767.down, List.forall_mem_cons.mpr ⟨X768.down, List.forall_mem_cons.mpr ⟨X769.down, List.forall_mem_cons.mpr ⟨X770.down, List.forall_mem_cons.mpr ⟨X771.down, List.forall_mem_cons.mpr ⟨X772.down, List.forall_mem_cons.mpr ⟨X773.down, List.forall_mem_cons.mpr ⟨X774.down, List.forall_mem_cons.mpr ⟨X775.down, List.forall_mem_cons.mpr ⟨X776.down, List.forall_mem_cons.mpr ⟨X777.down, List.forall_mem_cons.mpr ⟨X778.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [8, b1, b2, b3])))

private def cover8 : PLift ((allB8).filter liveP = liveL21 ++ (liveL22)) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b1 b2 b3 < 2 * PF 8 b1 b2 b3) (hs : PF 8 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 8 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 8 1 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 8 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 1 8 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 8 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 1 1 7 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 7 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [8, b1, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b1, b2, b3] ∈ liveL21 ++ (liveL22) := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC21 [8, b1, b2, b3] h
  exact LC22 [8, b1, b2, b3] hlv

private def liveL23 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 1, 4], [9, 1, 1, 5], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 2, 3], [9, 1, 2, 4], [9, 1, 2, 5], [9, 1, 3, 1], [9, 1, 3, 2], [9, 1, 3, 3], [9, 1, 3, 4], [9, 1, 4, 1], [9, 1, 4, 2], [9, 1, 4, 3], [9, 1, 5, 1], [9, 1, 5, 2], [9, 1, 6, 1], [9, 2, 1, 1], [9, 2, 1, 2], [9, 2, 1, 3], [9, 2, 1, 4], [9, 2, 1, 5], [9, 2, 2, 1], [9, 2, 2, 2], [9, 2, 2, 3], [9, 2, 2, 4], [9, 2, 3, 1], [9, 2, 3, 2], [9, 2, 3, 3], [9, 2, 4, 1], [9, 2, 4, 2], [9, 2, 5, 1], [9, 3, 1, 1], [9, 3, 1, 2], [9, 3, 1, 3], [9, 3, 1, 4], [9, 3, 2, 1]]

private lemma LC23 : ∀ l ∈ liveL23, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X779.down, List.forall_mem_cons.mpr ⟨X780.down, List.forall_mem_cons.mpr ⟨X781.down, List.forall_mem_cons.mpr ⟨X782.down, List.forall_mem_cons.mpr ⟨X783.down, List.forall_mem_cons.mpr ⟨X784.down, List.forall_mem_cons.mpr ⟨X785.down, List.forall_mem_cons.mpr ⟨X786.down, List.forall_mem_cons.mpr ⟨X787.down, List.forall_mem_cons.mpr ⟨X788.down, List.forall_mem_cons.mpr ⟨X789.down, List.forall_mem_cons.mpr ⟨X790.down, List.forall_mem_cons.mpr ⟨X791.down, List.forall_mem_cons.mpr ⟨X792.down, List.forall_mem_cons.mpr ⟨X793.down, List.forall_mem_cons.mpr ⟨X794.down, List.forall_mem_cons.mpr ⟨X795.down, List.forall_mem_cons.mpr ⟨X796.down, List.forall_mem_cons.mpr ⟨X797.down, List.forall_mem_cons.mpr ⟨X798.down, List.forall_mem_cons.mpr ⟨X799.down, List.forall_mem_cons.mpr ⟨X800.down, List.forall_mem_cons.mpr ⟨X801.down, List.forall_mem_cons.mpr ⟨X802.down, List.forall_mem_cons.mpr ⟨X803.down, List.forall_mem_cons.mpr ⟨X804.down, List.forall_mem_cons.mpr ⟨X805.down, List.forall_mem_cons.mpr ⟨X806.down, List.forall_mem_cons.mpr ⟨X807.down, List.forall_mem_cons.mpr ⟨X808.down, List.forall_mem_cons.mpr ⟨X809.down, List.forall_mem_cons.mpr ⟨X810.down, List.forall_mem_cons.mpr ⟨X811.down, List.forall_mem_cons.mpr ⟨X812.down, List.forall_mem_cons.mpr ⟨X813.down, List.forall_mem_cons.mpr ⟨X814.down, List.forall_mem_cons.mpr ⟨X815.down, List.forall_mem_cons.mpr ⟨X816.down, List.forall_mem_cons.mpr ⟨X817.down, List.forall_mem_cons.mpr ⟨X818.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL24 : List (List ℕ) :=
  [[9, 3, 2, 2], [9, 3, 2, 3], [9, 3, 3, 1], [9, 3, 3, 2], [9, 3, 4, 1], [9, 4, 1, 1], [9, 4, 1, 2], [9, 4, 1, 3], [9, 4, 2, 1], [9, 4, 2, 2], [9, 4, 3, 1], [9, 5, 1, 1], [9, 5, 1, 2], [9, 5, 2, 1], [9, 6, 1, 1], [9, 7, 1, 1]]

private lemma LC24 : ∀ l ∈ liveL24, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X819.down, List.forall_mem_cons.mpr ⟨X820.down, List.forall_mem_cons.mpr ⟨X821.down, List.forall_mem_cons.mpr ⟨X822.down, List.forall_mem_cons.mpr ⟨X823.down, List.forall_mem_cons.mpr ⟨X824.down, List.forall_mem_cons.mpr ⟨X825.down, List.forall_mem_cons.mpr ⟨X826.down, List.forall_mem_cons.mpr ⟨X827.down, List.forall_mem_cons.mpr ⟨X828.down, List.forall_mem_cons.mpr ⟨X829.down, List.forall_mem_cons.mpr ⟨X830.down, List.forall_mem_cons.mpr ⟨X831.down, List.forall_mem_cons.mpr ⟨X832.down, List.forall_mem_cons.mpr ⟨X833.down, List.forall_mem_cons.mpr ⟨X834.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [9, b1, b2, b3])))

private def cover9 : PLift ((allB9).filter liveP = liveL23 ++ (liveL24)) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b1 b2 b3 < 2 * PF 9 b1 b2 b3) (hs : PF 9 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 9 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 9 8 1 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 8 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 1 7 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 7 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 1 1 6 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 6 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [9, b1, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b1, b2, b3] ∈ liveL23 ++ (liveL24) := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC23 [9, b1, b2, b3] h
  exact LC24 [9, b1, b2, b3] hlv

private def liveL25 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 1, 4], [10, 1, 1, 5], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 2, 3], [10, 1, 2, 4], [10, 1, 3, 1], [10, 1, 3, 2], [10, 1, 3, 3], [10, 1, 4, 1], [10, 1, 4, 2], [10, 1, 5, 1], [10, 1, 5, 2], [10, 1, 6, 1], [10, 2, 1, 1], [10, 2, 1, 2], [10, 2, 1, 3], [10, 2, 1, 4], [10, 2, 2, 1], [10, 2, 2, 2], [10, 2, 2, 3], [10, 2, 3, 1], [10, 2, 3, 2], [10, 2, 4, 1], [10, 2, 4, 2], [10, 2, 5, 1], [10, 3, 1, 1], [10, 3, 1, 2], [10, 3, 1, 3], [10, 3, 2, 1], [10, 3, 2, 2], [10, 3, 2, 3], [10, 3, 3, 1], [10, 3, 3, 2], [10, 3, 4, 1], [10, 4, 1, 1], [10, 4, 1, 2]]

private lemma LC25 : ∀ l ∈ liveL25, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X835.down, List.forall_mem_cons.mpr ⟨X836.down, List.forall_mem_cons.mpr ⟨X837.down, List.forall_mem_cons.mpr ⟨X838.down, List.forall_mem_cons.mpr ⟨X839.down, List.forall_mem_cons.mpr ⟨X840.down, List.forall_mem_cons.mpr ⟨X841.down, List.forall_mem_cons.mpr ⟨X842.down, List.forall_mem_cons.mpr ⟨X843.down, List.forall_mem_cons.mpr ⟨X844.down, List.forall_mem_cons.mpr ⟨X845.down, List.forall_mem_cons.mpr ⟨X846.down, List.forall_mem_cons.mpr ⟨X847.down, List.forall_mem_cons.mpr ⟨X848.down, List.forall_mem_cons.mpr ⟨X849.down, List.forall_mem_cons.mpr ⟨X850.down, List.forall_mem_cons.mpr ⟨X851.down, List.forall_mem_cons.mpr ⟨X852.down, List.forall_mem_cons.mpr ⟨X853.down, List.forall_mem_cons.mpr ⟨X854.down, List.forall_mem_cons.mpr ⟨X855.down, List.forall_mem_cons.mpr ⟨X856.down, List.forall_mem_cons.mpr ⟨X857.down, List.forall_mem_cons.mpr ⟨X858.down, List.forall_mem_cons.mpr ⟨X859.down, List.forall_mem_cons.mpr ⟨X860.down, List.forall_mem_cons.mpr ⟨X861.down, List.forall_mem_cons.mpr ⟨X862.down, List.forall_mem_cons.mpr ⟨X863.down, List.forall_mem_cons.mpr ⟨X864.down, List.forall_mem_cons.mpr ⟨X865.down, List.forall_mem_cons.mpr ⟨X866.down, List.forall_mem_cons.mpr ⟨X867.down, List.forall_mem_cons.mpr ⟨X868.down, List.forall_mem_cons.mpr ⟨X869.down, List.forall_mem_cons.mpr ⟨X870.down, List.forall_mem_cons.mpr ⟨X871.down, List.forall_mem_cons.mpr ⟨X872.down, List.forall_mem_cons.mpr ⟨X873.down, List.forall_mem_cons.mpr ⟨X874.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL26 : List (List ℕ) :=
  [[10, 4, 1, 3], [10, 4, 2, 1], [10, 4, 2, 2], [10, 4, 3, 1], [10, 5, 1, 1], [10, 5, 1, 2], [10, 5, 2, 1], [10, 6, 1, 1]]

private lemma LC26 : ∀ l ∈ liveL26, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X875.down, List.forall_mem_cons.mpr ⟨X876.down, List.forall_mem_cons.mpr ⟨X877.down, List.forall_mem_cons.mpr ⟨X878.down, List.forall_mem_cons.mpr ⟨X879.down, List.forall_mem_cons.mpr ⟨X880.down, List.forall_mem_cons.mpr ⟨X881.down, List.forall_mem_cons.mpr ⟨X882.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [10, b1, b2, b3])))

private def cover10 : PLift ((allB10).filter liveP = liveL25 ++ (liveL26)) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b1 b2 b3 < 2 * PF 10 b1 b2 b3) (hs : PF 10 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 10 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 10 7 1 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 7 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 10 1 7 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 7 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 1 1 6 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 6 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [10, b1, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b1, b2, b3] ∈ liveL25 ++ (liveL26) := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC25 [10, b1, b2, b3] h
  exact LC26 [10, b1, b2, b3] hlv

private def liveL27 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 1, 4], [11, 1, 1, 5], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 2, 3], [11, 1, 2, 4], [11, 1, 3, 1], [11, 1, 3, 2], [11, 1, 3, 3], [11, 1, 4, 1], [11, 1, 4, 2], [11, 1, 5, 1], [11, 2, 1, 1], [11, 2, 1, 2], [11, 2, 1, 3], [11, 2, 1, 4], [11, 2, 2, 1], [11, 2, 2, 2], [11, 2, 2, 3], [11, 2, 3, 1], [11, 2, 3, 2], [11, 2, 4, 1], [11, 3, 1, 1], [11, 3, 1, 2], [11, 3, 1, 3], [11, 3, 2, 1], [11, 3, 2, 2], [11, 3, 3, 1], [11, 4, 1, 1], [11, 4, 1, 2], [11, 4, 2, 1], [11, 5, 1, 1], [11, 5, 2, 1], [11, 6, 1, 1]]

private lemma LC27 : ∀ l ∈ liveL27, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X883.down, List.forall_mem_cons.mpr ⟨X884.down, List.forall_mem_cons.mpr ⟨X885.down, List.forall_mem_cons.mpr ⟨X886.down, List.forall_mem_cons.mpr ⟨X887.down, List.forall_mem_cons.mpr ⟨X888.down, List.forall_mem_cons.mpr ⟨X889.down, List.forall_mem_cons.mpr ⟨X890.down, List.forall_mem_cons.mpr ⟨X891.down, List.forall_mem_cons.mpr ⟨X892.down, List.forall_mem_cons.mpr ⟨X893.down, List.forall_mem_cons.mpr ⟨X894.down, List.forall_mem_cons.mpr ⟨X895.down, List.forall_mem_cons.mpr ⟨X896.down, List.forall_mem_cons.mpr ⟨X897.down, List.forall_mem_cons.mpr ⟨X898.down, List.forall_mem_cons.mpr ⟨X899.down, List.forall_mem_cons.mpr ⟨X900.down, List.forall_mem_cons.mpr ⟨X901.down, List.forall_mem_cons.mpr ⟨X902.down, List.forall_mem_cons.mpr ⟨X903.down, List.forall_mem_cons.mpr ⟨X904.down, List.forall_mem_cons.mpr ⟨X905.down, List.forall_mem_cons.mpr ⟨X906.down, List.forall_mem_cons.mpr ⟨X907.down, List.forall_mem_cons.mpr ⟨X908.down, List.forall_mem_cons.mpr ⟨X909.down, List.forall_mem_cons.mpr ⟨X910.down, List.forall_mem_cons.mpr ⟨X911.down, List.forall_mem_cons.mpr ⟨X912.down, List.forall_mem_cons.mpr ⟨X913.down, List.forall_mem_cons.mpr ⟨X914.down, List.forall_mem_cons.mpr ⟨X915.down, List.forall_mem_cons.mpr ⟨X916.down, List.forall_mem_cons.mpr ⟨X917.down, List.forall_mem_cons.mpr ⟨X918.down, List.forall_mem_cons.mpr ⟨X919.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [11, b1, b2, b3])))

private def cover11 : PLift ((allB11).filter liveP = liveL27) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b1 b2 b3 < 2 * PF 11 b1 b2 b3) (hs : PF 11 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 11 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 11 7 1 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 7 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 1 6 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 6 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 1 1 6 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 6 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [11, b1, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b1, b2, b3] ∈ liveL27 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC27 [11, b1, b2, b3] hlv

private def liveL28 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 1, 3], [12, 1, 1, 4], [12, 1, 2, 1], [12, 1, 2, 2], [12, 1, 2, 3], [12, 1, 3, 1], [12, 1, 3, 2], [12, 1, 3, 3], [12, 1, 4, 1], [12, 1, 4, 2], [12, 1, 5, 1], [12, 2, 1, 1], [12, 2, 1, 2], [12, 2, 1, 3], [12, 2, 2, 1], [12, 2, 2, 2], [12, 2, 2, 3], [12, 2, 3, 1], [12, 2, 3, 2], [12, 2, 4, 1], [12, 3, 1, 1], [12, 3, 1, 2], [12, 3, 1, 3], [12, 3, 2, 1], [12, 3, 2, 2], [12, 3, 3, 1], [12, 4, 1, 1], [12, 4, 1, 2], [12, 4, 2, 1], [12, 5, 1, 1]]

private lemma LC28 : ∀ l ∈ liveL28, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X920.down, List.forall_mem_cons.mpr ⟨X921.down, List.forall_mem_cons.mpr ⟨X922.down, List.forall_mem_cons.mpr ⟨X923.down, List.forall_mem_cons.mpr ⟨X924.down, List.forall_mem_cons.mpr ⟨X925.down, List.forall_mem_cons.mpr ⟨X926.down, List.forall_mem_cons.mpr ⟨X927.down, List.forall_mem_cons.mpr ⟨X928.down, List.forall_mem_cons.mpr ⟨X929.down, List.forall_mem_cons.mpr ⟨X930.down, List.forall_mem_cons.mpr ⟨X931.down, List.forall_mem_cons.mpr ⟨X932.down, List.forall_mem_cons.mpr ⟨X933.down, List.forall_mem_cons.mpr ⟨X934.down, List.forall_mem_cons.mpr ⟨X935.down, List.forall_mem_cons.mpr ⟨X936.down, List.forall_mem_cons.mpr ⟨X937.down, List.forall_mem_cons.mpr ⟨X938.down, List.forall_mem_cons.mpr ⟨X939.down, List.forall_mem_cons.mpr ⟨X940.down, List.forall_mem_cons.mpr ⟨X941.down, List.forall_mem_cons.mpr ⟨X942.down, List.forall_mem_cons.mpr ⟨X943.down, List.forall_mem_cons.mpr ⟨X944.down, List.forall_mem_cons.mpr ⟨X945.down, List.forall_mem_cons.mpr ⟨X946.down, List.forall_mem_cons.mpr ⟨X947.down, List.forall_mem_cons.mpr ⟨X948.down, List.forall_mem_cons.mpr ⟨X949.down, List.forall_mem_cons.mpr ⟨X950.down, List.forall_mem_cons.mpr ⟨X951.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [12, b1, b2, b3])))

private def cover12 : PLift ((allB12).filter liveP = liveL28) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b1 b2 b3 < 2 * PF 12 b1 b2 b3) (hs : PF 12 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 12 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 6 1 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 6 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 1 6 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 6 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 1 1 5 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 5 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [12, b1, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b1, b2, b3] ∈ liveL28 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC28 [12, b1, b2, b3] hlv

private def liveL29 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 1, 3], [13, 1, 1, 4], [13, 1, 2, 1], [13, 1, 2, 2], [13, 1, 2, 3], [13, 1, 3, 1], [13, 1, 3, 2], [13, 1, 4, 1], [13, 2, 1, 1], [13, 2, 1, 2], [13, 2, 1, 3], [13, 2, 2, 1], [13, 2, 2, 2], [13, 2, 3, 1], [13, 2, 4, 1], [13, 3, 1, 1], [13, 3, 1, 2], [13, 3, 2, 1], [13, 3, 3, 1], [13, 4, 1, 1], [13, 4, 2, 1], [13, 5, 1, 1]]

private lemma LC29 : ∀ l ∈ liveL29, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X952.down, List.forall_mem_cons.mpr ⟨X953.down, List.forall_mem_cons.mpr ⟨X954.down, List.forall_mem_cons.mpr ⟨X955.down, List.forall_mem_cons.mpr ⟨X956.down, List.forall_mem_cons.mpr ⟨X957.down, List.forall_mem_cons.mpr ⟨X958.down, List.forall_mem_cons.mpr ⟨X959.down, List.forall_mem_cons.mpr ⟨X960.down, List.forall_mem_cons.mpr ⟨X961.down, List.forall_mem_cons.mpr ⟨X962.down, List.forall_mem_cons.mpr ⟨X963.down, List.forall_mem_cons.mpr ⟨X964.down, List.forall_mem_cons.mpr ⟨X965.down, List.forall_mem_cons.mpr ⟨X966.down, List.forall_mem_cons.mpr ⟨X967.down, List.forall_mem_cons.mpr ⟨X968.down, List.forall_mem_cons.mpr ⟨X969.down, List.forall_mem_cons.mpr ⟨X970.down, List.forall_mem_cons.mpr ⟨X971.down, List.forall_mem_cons.mpr ⟨X972.down, List.forall_mem_cons.mpr ⟨X973.down, List.forall_mem_cons.mpr ⟨X974.down, List.forall_mem_cons.mpr ⟨X975.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [13, b1, b2, b3])))

private def cover13 : PLift ((allB13).filter liveP = liveL29) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b1 b2 b3 < 2 * PF 13 b1 b2 b3) (hs : PF 13 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 13 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 13 6 1 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 6 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 13 1 5 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 5 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 13 1 1 5 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 5 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [13, b1, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b1, b2, b3] ∈ liveL29 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC29 [13, b1, b2, b3] hlv

private def liveL30 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 1, 1, 2], [14, 1, 1, 3], [14, 1, 1, 4], [14, 1, 2, 1], [14, 1, 2, 2], [14, 1, 2, 3], [14, 1, 3, 1], [14, 1, 3, 2], [14, 1, 4, 1], [14, 2, 1, 1], [14, 2, 1, 2], [14, 2, 1, 3], [14, 2, 2, 1], [14, 2, 2, 2], [14, 2, 3, 1], [14, 3, 1, 1], [14, 3, 1, 2], [14, 3, 2, 1], [14, 4, 1, 1]]

private lemma LC30 : ∀ l ∈ liveL30, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X976.down, List.forall_mem_cons.mpr ⟨X977.down, List.forall_mem_cons.mpr ⟨X978.down, List.forall_mem_cons.mpr ⟨X979.down, List.forall_mem_cons.mpr ⟨X980.down, List.forall_mem_cons.mpr ⟨X981.down, List.forall_mem_cons.mpr ⟨X982.down, List.forall_mem_cons.mpr ⟨X983.down, List.forall_mem_cons.mpr ⟨X984.down, List.forall_mem_cons.mpr ⟨X985.down, List.forall_mem_cons.mpr ⟨X986.down, List.forall_mem_cons.mpr ⟨X987.down, List.forall_mem_cons.mpr ⟨X988.down, List.forall_mem_cons.mpr ⟨X989.down, List.forall_mem_cons.mpr ⟨X990.down, List.forall_mem_cons.mpr ⟨X991.down, List.forall_mem_cons.mpr ⟨X992.down, List.forall_mem_cons.mpr ⟨X993.down, List.forall_mem_cons.mpr ⟨X994.down, List.forall_mem_cons.mpr ⟨X995.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [14, b1, b2, b3])))

private def cover14 : PLift ((allB14).filter liveP = liveL30) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b1 b2 b3 < 2 * PF 14 b1 b2 b3) (hs : PF 14 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 14 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 5 1 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 5 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 1 5 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 5 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 1 1 5 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 5 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [14, b1, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b1, b2, b3] ∈ liveL30 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC30 [14, b1, b2, b3] hlv

private def liveL31 : List (List ℕ) :=
  [[15, 1, 1, 1], [15, 1, 1, 2], [15, 1, 1, 3], [15, 1, 2, 1], [15, 1, 2, 2], [15, 1, 3, 1], [15, 1, 4, 1], [15, 2, 1, 1], [15, 2, 1, 2], [15, 2, 2, 1], [15, 2, 3, 1], [15, 3, 1, 1], [15, 3, 1, 2], [15, 3, 2, 1], [15, 4, 1, 1]]

private lemma LC31 : ∀ l ∈ liveL31, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X996.down, List.forall_mem_cons.mpr ⟨X997.down, List.forall_mem_cons.mpr ⟨X998.down, List.forall_mem_cons.mpr ⟨X999.down, List.forall_mem_cons.mpr ⟨X1000.down, List.forall_mem_cons.mpr ⟨X1001.down, List.forall_mem_cons.mpr ⟨X1002.down, List.forall_mem_cons.mpr ⟨X1003.down, List.forall_mem_cons.mpr ⟨X1004.down, List.forall_mem_cons.mpr ⟨X1005.down, List.forall_mem_cons.mpr ⟨X1006.down, List.forall_mem_cons.mpr ⟨X1007.down, List.forall_mem_cons.mpr ⟨X1008.down, List.forall_mem_cons.mpr ⟨X1009.down, List.forall_mem_cons.mpr ⟨X1010.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [15, b1, b2, b3])))

private def cover15 : PLift ((allB15).filter liveP = liveL31) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b1 b2 b3 < 2 * PF 15 b1 b2 b3) (hs : PF 15 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 15 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 15 5 1 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 5 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 15 1 5 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 5 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 15 1 1 4 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 4 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [15, b1, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b1, b2, b3] ∈ liveL31 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC31 [15, b1, b2, b3] hlv

private def liveL32 : List (List ℕ) :=
  [[16, 1, 1, 1], [16, 1, 1, 2], [16, 1, 1, 3], [16, 1, 2, 1], [16, 1, 2, 2], [16, 1, 3, 1], [16, 2, 1, 1], [16, 2, 1, 2], [16, 2, 2, 1], [16, 3, 1, 1]]

private lemma LC32 : ∀ l ∈ liveL32, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1011.down, List.forall_mem_cons.mpr ⟨X1012.down, List.forall_mem_cons.mpr ⟨X1013.down, List.forall_mem_cons.mpr ⟨X1014.down, List.forall_mem_cons.mpr ⟨X1015.down, List.forall_mem_cons.mpr ⟨X1016.down, List.forall_mem_cons.mpr ⟨X1017.down, List.forall_mem_cons.mpr ⟨X1018.down, List.forall_mem_cons.mpr ⟨X1019.down, List.forall_mem_cons.mpr ⟨X1020.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [16, b1, b2, b3])))

private def cover16 : PLift ((allB16).filter liveP = liveL32) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 16 b1 b2 b3 < 2 * PF 16 b1 b2 b3) (hs : PF 16 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 16 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 16 4 1 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 4 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 16 1 4 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 4 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 16 1 1 4 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 4 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [16, b1, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [16, b1, b2, b3] ∈ liveL32 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC32 [16, b1, b2, b3] hlv

private def liveL33 : List (List ℕ) :=
  [[17, 1, 1, 1], [17, 1, 1, 2], [17, 1, 2, 1], [17, 1, 2, 2], [17, 1, 3, 1], [17, 2, 1, 1], [17, 2, 1, 2], [17, 2, 2, 1], [17, 3, 1, 1]]

private lemma LC33 : ∀ l ∈ liveL33, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1021.down, List.forall_mem_cons.mpr ⟨X1022.down, List.forall_mem_cons.mpr ⟨X1023.down, List.forall_mem_cons.mpr ⟨X1024.down, List.forall_mem_cons.mpr ⟨X1025.down, List.forall_mem_cons.mpr ⟨X1026.down, List.forall_mem_cons.mpr ⟨X1027.down, List.forall_mem_cons.mpr ⟨X1028.down, List.forall_mem_cons.mpr ⟨X1029.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [17, b1, b2, b3])))

private def cover17 : PLift ((allB17).filter liveP = liveL33) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 17 b1 b2 b3 < 2 * PF 17 b1 b2 b3) (hs : PF 17 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 17 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 17 4 1 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 4 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 17 1 4 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 4 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 17 1 1 3 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 3 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [17, b1, b2, b3] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [17, b1, b2, b3] ∈ liveL33 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC33 [17, b1, b2, b3] hlv

private def liveL34 : List (List ℕ) :=
  [[18, 1, 1, 1], [18, 1, 1, 2], [18, 1, 2, 1], [18, 2, 1, 1]]

private lemma LC34 : ∀ l ∈ liveL34, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1030.down, List.forall_mem_cons.mpr ⟨X1031.down, List.forall_mem_cons.mpr ⟨X1032.down, List.forall_mem_cons.mpr ⟨X1033.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [18, b1, b2, b3])))

private def cover18 : PLift ((allB18).filter liveP = liveL34) := ⟨by decide +kernel⟩

private lemma boxv18 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 18 b1 b2 b3 < 2 * PF 18 b1 b2 b3) (hs : PF 18 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 18 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 18 3 1 1 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 3 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 18 1 3 1 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 3 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 18 1 1 3 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 1 3 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [18, b1, b2, b3] ∈ allB18 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [18, b1, b2, b3] ∈ liveL34 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC34 [18, b1, b2, b3] hlv

private def liveL35 : List (List ℕ) :=
  [[19, 1, 1, 1], [19, 1, 1, 2], [19, 1, 2, 1], [19, 2, 1, 1]]

private lemma LC35 : ∀ l ∈ liveL35, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1034.down, List.forall_mem_cons.mpr ⟨X1035.down, List.forall_mem_cons.mpr ⟨X1036.down, List.forall_mem_cons.mpr ⟨X1037.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB19 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [19, b1, b2, b3])))

private def cover19 : PLift ((allB19).filter liveP = liveL35) := ⟨by decide +kernel⟩

private lemma boxv19 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 19 b1 b2 b3 < 2 * PF 19 b1 b2 b3) (hs : PF 19 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 19 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 3 1 1 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 3 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 1 3 1 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 3 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 1 1 3 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 1 3 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [19, b1, b2, b3] ∈ allB19 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [19, b1, b2, b3] ∈ liveL35 := by
    rw [← cover19.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC35 [19, b1, b2, b3] hlv

private def liveL36 : List (List ℕ) :=
  [[20, 1, 1, 1], [20, 2, 1, 1]]

private lemma LC36 : ∀ l ∈ liveL36, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1038.down, List.forall_mem_cons.mpr ⟨X1039.down, fun _ h => nomatch h⟩⟩

private def allB20 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [20, b1, b2, b3])))

private def cover20 : PLift ((allB20).filter liveP = liveL36) := ⟨by decide +kernel⟩

private lemma boxv20 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 20 b1 b2 b3 < 2 * PF 20 b1 b2 b3) (hs : PF 20 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 20 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 3 1 1 ≤ PF 20 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 3 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 20 1 2 1 ≤ PF 20 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 2 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 20 1 1 2 ≤ PF 20 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 1 2 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [20, b1, b2, b3] ∈ allB20 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [20, b1, b2, b3] ∈ liveL36 := by
    rw [← cover20.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC36 [20, b1, b2, b3] hlv

private def liveL37 : List (List ℕ) :=
  [[21, 1, 1, 1]]

private lemma LC37 : ∀ l ∈ liveL37, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1040.down, fun _ h => nomatch h⟩

private def allB21 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [21, b1, b2, b3])))

private def cover21 : PLift ((allB21).filter liveP = liveL37) := ⟨by decide +kernel⟩

private lemma boxv21 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 21 b1 b2 b3 < 2 * PF 21 b1 b2 b3) (hs : PF 21 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 21 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 21 2 1 1 ≤ PF 21 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 2 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 21 1 2 1 ≤ PF 21 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 1 2 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 21 1 1 2 ≤ PF 21 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 1 1 2 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [21, b1, b2, b3] ∈ allB21 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [21, b1, b2, b3] ∈ liveL37 := by
    rw [← cover21.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC37 [21, b1, b2, b3] hlv

private def liveL38 : List (List ℕ) :=
  [[22, 1, 1, 1]]

private lemma LC38 : ∀ l ∈ liveL38, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1041.down, fun _ h => nomatch h⟩

private def allB22 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [22, b1, b2, b3])))

private def cover22 : PLift ((allB22).filter liveP = liveL38) := ⟨by decide +kernel⟩

private lemma boxv22 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 22 b1 b2 b3 < 2 * PF 22 b1 b2 b3) (hs : PF 22 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 22 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 2 1 1 ≤ PF 22 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 2 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 1 2 1 ≤ PF 22 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 1 2 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 1 1 2 ≤ PF 22 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 1 1 2 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  have hm : [22, b1, b2, b3] ∈ allB22 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [22, b1, b2, b3] ∈ liveL38 := by
    rw [← cover22.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC38 [22, b1, b2, b3] hlv

private lemma box_all {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b0 b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK b0 b1 b2 b3 = true := by
  have u0 : b0 ≤ 22 := by
    by_contra hc
    have k1 : PF 23 1 1 1 ≤ PF b0 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 23 1 1 1 * 9454725 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 9454725 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2 b3) (2 * PF b0 b1 b2 b3) with hna | hab
  · interval_cases b0
    · exact boxv2 hb1 hb2 hb3 hna hs
    · exact boxv3 hb1 hb2 hb3 hna hs
    · exact boxv4 hb1 hb2 hb3 hna hs
    · exact boxv5 hb1 hb2 hb3 hna hs
    · exact boxv6 hb1 hb2 hb3 hna hs
    · exact boxv7 hb1 hb2 hb3 hna hs
    · exact boxv8 hb1 hb2 hb3 hna hs
    · exact boxv9 hb1 hb2 hb3 hna hs
    · exact boxv10 hb1 hb2 hb3 hna hs
    · exact boxv11 hb1 hb2 hb3 hna hs
    · exact boxv12 hb1 hb2 hb3 hna hs
    · exact boxv13 hb1 hb2 hb3 hna hs
    · exact boxv14 hb1 hb2 hb3 hna hs
    · exact boxv15 hb1 hb2 hb3 hna hs
    · exact boxv16 hb1 hb2 hb3 hna hs
    · exact boxv17 hb1 hb2 hb3 hna hs
    · exact boxv18 hb1 hb2 hb3 hna hs
    · exact boxv19 hb1 hb2 hb3 hna hs
    · exact boxv20 hb1 hb2 hb3 hna hs
    · exact boxv21 hb1 hb2 hb3 hna hs
    · exact boxv22 hb1 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 b3 q e : ℕ} (h : qsOK b0 b1 b2 b3 = true) (hq : q.Prime) (hlo : 21 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 24453 ≤ PF b0 b1 b2 b3) : caseOK b0 b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 2096 := by
    by_contra hc
    have k1 : 2097 * RQ 2097 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 24453 * (q * RQ q) ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := by
      calc 24453 * (q * RQ q) = 24453 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 24453 * (2097 * RQ 2097) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 24453 k1
    omega
  have heq : e ≤ 8 := by
    by_contra hc
    have k1 : 21 ^ 9 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 24453 * 21 ^ 9 * RQ 21 ≤ PF b0 b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 24453 * 21 ^ 9 * RQ 21 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 21 1038 2 := List.mem_range'.mpr ⟨(q - 21) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 q e : ℕ} (h : caseOK b0 b1 b2 b3 q e = true) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 b3 q = false) :
    ((26 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) ∨ SF b0 b1 b2 b3 * tN q 4 ≤ 2 * PF b0 b1 b2 b3 * tD q 4 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 : ℕ} (h : boxOK b0 b1 b2 b3 = true) (hs : PF b0 b1 b2 b3 * 9454725 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3 ∨ qsOK b0 b1 b2 b3 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 21 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 b3 q1 = false)
    (hlt : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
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
  have hP := P0_le hb0 hb1 hb2 hb3
  have hPd := P0_dvd hb0 hb1 hb2 hb3
  have hPpos : 0 < PF b0 b1 b2 b3 := by omega
  have s0 : PF b0 b1 b2 b3 * 9454725 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * 9454725 = PF b0 b1 b2 b3 * (21 * 23 * 25 * 27 * 29) := by norm_num
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 21 ≤ q1 ^ f1 by omega)) (show 23 ≤ q2 ^ f2 by omega)) (show 25 ≤ q3 ^ f3 by omega)) (show 27 ≤ q4 ^ f4 by omega)) (show 29 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 b3 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ 5 = PF b0 b1 b2 b3 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 4 = PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 24453 * 21 ≤ PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 21 ≤ q1 ^ f1 by omega)
  have M2 : 24453 * 21 * 23 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 23 ≤ q2 ^ f2 by omega)
  have M3 : 24453 * 21 * 23 * 25 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 25 ≤ q3 ^ f3 by omega)
  have M4 : 24453 * 21 * 23 * 25 * 27 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 27 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 b3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 hb3 s0) s0 with hab0 | hqs
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS4 hb0 hb1 hb2 hb3
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1).divisors, d = SF b0 b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with (⟨hgm, hho⟩ | hbb) | hcut
  · have g1 : Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2101) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6643) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 43912) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 1840308) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2101) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6643) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 43912) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 1840308) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b0 b1 b2 b3 * q1 ^ f1) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2101) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6643) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 43912) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 1840308) sz3 M3 (by norm_num) (by norm_num)) f4
    have ht : tailC 4 q1 (PF b0 b1 b2 b3) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A133

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A133.covB b0 b1 b2 b3 q1 = true
  · simp only [Erdos470S223A133.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, b0), (11, b1), (13, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A133.covB b0 b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A133.PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A133.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A133.mainC hb0 hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
