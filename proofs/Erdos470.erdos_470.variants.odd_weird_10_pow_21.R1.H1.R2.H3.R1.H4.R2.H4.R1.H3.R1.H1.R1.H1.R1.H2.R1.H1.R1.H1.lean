import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 19. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 36, small sums other than 2, 5, 6, 7, 8, 19, 35 come from divisors of 21879) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 18 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A131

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

/- ### Subset sums grow along a coprime prime power (threshold 36) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 36 ≤ t → t + 36 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 7, 8, 19, 35]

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
  | 17 => [17]
  | 18 => [1, 17]
  | 20 => [3, 17]
  | 21 => [1, 3, 17]
  | 22 => [9, 13]
  | 23 => [1, 9, 13]
  | 24 => [11, 13]
  | 25 => [1, 11, 13]
  | 26 => [9, 17]
  | 27 => [1, 9, 17]
  | 28 => [11, 17]
  | 29 => [1, 11, 17]
  | 30 => [13, 17]
  | 31 => [1, 13, 17]
  | 32 => [1, 3, 11, 17]
  | 33 => [33]
  | 34 => [1, 33]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 19 => 1
  | 35 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 36 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 21879 % x = 0 ∧ x < 21879 := by decide

private lemma shift_ok : ∀ b, b < 36 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 4 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 21879 ∣ B) (hB : 21879 ≤ B) (hb : b < 36) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 21879 ≤ A) (hP0 : 21879 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 5 * q + 71 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 72 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 36 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 36) q
  have hml := Nat.mod_lt (t - 36) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 36 ≤ a ∧ a ≤ 5 * q + 35 ∧
      (b < 36 → bad b = false) ∧ q * b + 36 ≤ t := by
    by_cases hbad : (t - 36) / q < 36 ∧ bad ((t - 36) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 36) / q) ≤ q * 4 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 36) / q) ≤ q * ((t - 36) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 36) / q - shf ((t - 36) / q)) =
          q * ((t - 36) / q) - q * shf ((t - 36) / q) := Nat.mul_sub _ _ _
      exact ⟨36 + (t - 36) % q + q * shf ((t - 36) / q), (t - 36) / q - shf ((t - 36) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨36 + (t - 36) % q, (t - 36) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 36) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 36 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 36 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 21879 ≤ A) (hP0 : 21879 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 5 * q + 71 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 72 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1796/1000 -/

private lemma grow' {A q : ℕ} (hA : 21879 ≤ A) (hP0 : 21879 ∣ A) (hP : PP A)
    (hr : 1796 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 5 * q + 71 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1796 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 72 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1796 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 19 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 21879 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1796 * A) = 1796 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1796 * (A * q ^ e) = (1796 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 21879 ≤ A) (hP0 : 21879 ∣ A) (hP : PP A)
    (hr : 1796 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 7 * q + 90 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1796 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 7 * QB + 90 ≤ M + 7) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 7 * q + 90 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 21879 ≤ A) (hP0 : 21879 ∣ A) (hP : PP A)
    (hr0 : 1796 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 27 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 18 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 18 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 5 * r + 71 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 21879 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 21879 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 36 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 72) ||
    containedB [(36, S - P - 36)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1796 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1796 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  nle (2 * den) (num) || (nle (18) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (5 * min cap ((2 * A - 1) / d) + 71 + A) (S) &&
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
      PP A ∧ 1796 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 21879 ≤ A → 21879 ∣ A → 27 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 18 ≤ g → holesOK g = true →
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
    5 * r + 71 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 21879 ≤ A) (hP0 : 21879 ∣ A) (hP : PP A)
    (hr0 : 1796 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 21879 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 21879 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 36 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 21879 ≤ A → 21879 ∣ A → 19 ≤ lo → 27 ≤ lo + 2 * k →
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
    have hAq : 21879 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 11^e * 13^e * 17^e times 5 further primes, the first at least 19. -/

private def PF (b0 b1 b2 b3 : ℕ) : ℕ := 3 ^ b0 * 11 ^ b1 * 13 ^ b2 * 17 ^ b3

private def SF (b0 b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 11 b1 * sigmaPE 13 b2 * sigmaPE 17 b3

private lemma sigPF (b0 b1 b2 b3 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3).divisors, d = SF b0 b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 11 ^ b1 * 13 ^ b2) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 11 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 11) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 17 < q) : ¬ q ∣ PF b0 b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 21879 ≤ PF b0 b1 b2 b3 := by
  unfold PF
  calc (21879 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 11 ^ b1 * 13 ^ b2 * 17 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 21879 ∣ PF b0 b1 b2 b3 := by
  unfold PF
  rw [show (21879 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 17 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b0 _b1 _b2 _b3 q : ℕ) : Bool :=
  (decide (3 ≤ b0) && q == 29) ||
  ((decide (3 ≤ b0) && q == 37) ||
  ((decide (3 ≤ b0) && decide (43 ≤ q))))

private def caseOK (b0 b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 b3 q ||
  (decide (18 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) ||
  decide (SF b0 b1 b2 b3 * tN q 4 ≤ 2 * PF b0 b1 b2 b3 * tD q 4)

private def qsR (b0 b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 8).all (fun e => caseOK b0 b1 b2 b3 q e))

private def qsOK (b0 b1 b2 b3 : ℕ) : Bool := qsR b0 b1 b2 b3 19 1063

private def boxOK (b0 b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * 6194475 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3) ||
    qsOK b0 b1 b2 b3

private lemma box_of {b0 b1 b2 b3 : ℕ} (hq : qsOK b0 b1 b2 b3 = true) : boxOK b0 b1 b2 b3 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b0 b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 19 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b1 b2 b3 * (19 + 2 * c) * RQ (19 + 2 * c)) : qsOK b0 b1 b2 b3 = true := by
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
    have k1 : PF b0 b1 b2 b3 * (19 + 2 * c) * RQ (19 + 2 * c) ≤ PF b0 b1 b2 b3 * (19 + 2 * i) ^ e * RQ (19 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b1 b2 b3 * (19 + 2 * i) ^ e * RQ (19 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma qs_cutA {b0 b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 19 c = true)
    (hcut : SF b0 b1 b2 b3 * tN (19 + 2 * c) 4 ≤ 2 * PF b0 b1 b2 b3 * tD (19 + 2 * c) 4) : qsOK b0 b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 19 + 2 * c ≤ 19 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 4 _ _ hqq (by omega)
    have hD := tD_pos 4 (19 + 2 * c) (by omega)
    have k1 : SF b0 b1 b2 b3 * tN (19 + 2 * i) 4 ≤ 2 * PF b0 b1 b2 b3 * tD (19 + 2 * i) 4 := by
      have k2 := Nat.mul_le_mul_right (tD (19 + 2 * i) 4) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b0 b1 b2 b3 * tN (19 + 2 * i) 4 * tD (19 + 2 * c) 4
          = SF b0 b1 b2 b3 * (tN (19 + 2 * i) 4 * tD (19 + 2 * c) 4) := by ring
        _ ≤ SF b0 b1 b2 b3 * (tN (19 + 2 * c) 4 * tD (19 + 2 * i) 4) := Nat.mul_le_mul_left _ hm
        _ = SF b0 b1 b2 b3 * tN (19 + 2 * c) 4 * tD (19 + 2 * i) 4 := by ring
        _ ≤ 2 * PF b0 b1 b2 b3 * tD (19 + 2 * c) 4 * tD (19 + 2 * i) 4 := k2
        _ = 2 * PF b0 b1 b2 b3 * tD (19 + 2 * i) 4 * tD (19 + 2 * c) 4 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 36 + 36 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 72 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 36 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 36 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 36 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 36 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 36 + m * q ^ a) = q * ((t - w) / q) + 36 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 36 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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

private lemma run3 : ∀ s, 11 ≤ s → s ≤ 11 + 3 - 1 → ∃ U ⊆ (2431 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [13, 11, 1]) (by norm_num) (by decide +kernel)

private lemma bp3 {m a : ℕ} (hqm : ¬ 3 ∣ m) (hm0 : 2431 ∣ m) (ha : 1 ≤ a) (hA : 21879 ≤ m * 3 ^ a)
    (hP : PP (m * 3 ^ a)) (hr : 1796 * (m * 3 ^ a) ≤ 1000 * ∑ d ∈ (m * 3 ^ a).divisors, d) :
    PP (m * 3 ^ (a + 1)) ∧ 1796 * (m * 3 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 3 ^ (a + 1)).divisors, d := by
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


private lemma run11 : ∀ s, 59 ≤ s → s ≤ 59 + 11 - 1 → ∃ U ⊆ (1989 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [51, 39, 17, 13, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp11 {m a : ℕ} (hqm : ¬ 11 ∣ m) (hm0 : 1989 ∣ m) (ha : 1 ≤ a) (hA : 21879 ≤ m * 11 ^ a)
    (hP : PP (m * 11 ^ a)) (hr : 1796 * (m * 11 ^ a) ≤ 1000 * ∑ d ∈ (m * 11 ^ a).divisors, d) :
    PP (m * 11 ^ (a + 1)) ∧ 1796 * (m * 11 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 11 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 59 ≤ s → s ≤ 59 + 11 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run11 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run13 : ∀ s, 91 ≤ s → s ≤ 91 + 13 - 1 → ∃ U ⊆ (1683 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [99, 51, 33, 17, 11, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp13 {m a : ℕ} (hqm : ¬ 13 ∣ m) (hm0 : 1683 ∣ m) (ha : 1 ≤ a) (hA : 21879 ≤ m * 13 ^ a)
    (hP : PP (m * 13 ^ a)) (hr : 1796 * (m * 13 ^ a) ≤ 1000 * ∑ d ∈ (m * 13 ^ a).divisors, d) :
    PP (m * 13 ^ (a + 1)) ∧ 1796 * (m * 13 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 13 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 91 ≤ s → s ≤ 91 + 13 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run13 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run17 : ∀ s, 42 ≤ s → s ≤ 42 + 17 - 1 → ∃ U ⊆ (1287 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [39, 33, 13, 11, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp17 {m a : ℕ} (hqm : ¬ 17 ∣ m) (hm0 : 1287 ∣ m) (ha : 1 ≤ a) (hA : 21879 ≤ m * 17 ^ a)
    (hP : PP (m * 17 ^ a)) (hr : 1796 * (m * 17 ^ a) ≤ 1000 * ∑ d ∈ (m * 17 ^ a).divisors, d) :
    PP (m * 17 ^ (a + 1)) ∧ 1796 * (m * 17 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 17 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 17) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 17 k
  have k1 : (∑ d ∈ m.divisors, d) * (17 + 1) ≤ ∑ d ∈ (m * 17 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 17 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 17 * ∑ d ∈ (m * 17 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 17 ^ (k + 1 + 1) = 17 * (m * 17 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 42 ≤ s → s ≤ 42 + 17 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run17 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 2 1 1 1) ∧ 1796 * PF 2 1 1 1 ≤ 1000 * ∑ d ∈ (PF 2 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 2 1 1 1) (fs := [(3, 2), (11, 1), (13, 1), (17, 1)]) (by decide +kernel)

private lemma ppS1 {b0 : ℕ} (hb0 : 2 ≤ b0) : PP (PF b0 1 1 1) ∧ 1796 * PF b0 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 1 1 1).divisors, d := by
  induction b0, hb0 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 = (11 ^ 1 * 13 ^ 1 * 17 ^ 1) * 3 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 2431 ∣ 11 ^ 1 * 13 ^ 1 * 17 ^ 1 := by norm_num
    have hA : 21879 ≤ (11 ^ 1 * 13 ^ 1 * 17 ^ 1) * 3 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _)
    exact bp3 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 11 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 13 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 17 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b0 b1 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) : PP (PF b0 b1 1 1) ∧ 1796 * PF b0 b1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS1 hb0
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 x 1 1 = (3 ^ b0 * 13 ^ 1 * 17 ^ 1) * 11 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1989 ∣ 3 ^ b0 * 13 ^ 1 * 17 ^ 1 := by
      rw [show (1989 : ℕ) = 3 ^ 2 * 13 ^ 1 * 17 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (dvd_refl _))
    have hA : 21879 ≤ (3 ^ b0 * 13 ^ 1 * 17 ^ 1) * 11 ^ n := by rw [← e1]; exact P0_le hb0 hn (le_refl _) (le_refl _)
    exact bp11 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 13 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 17 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b0 b1 b2 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b0 b1 b2 1) ∧ 1796 * PF b0 b1 b2 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS2 hb0 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 x 1 = (3 ^ b0 * 11 ^ b1 * 17 ^ 1) * 13 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1683 ∣ 3 ^ b0 * 11 ^ b1 * 17 ^ 1 := by
      rw [show (1683 : ℕ) = 3 ^ 2 * 11 ^ 1 * 17 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 11 hb1)) (dvd_refl _))
    have hA : 21879 ≤ (3 ^ b0 * 11 ^ b1 * 17 ^ 1) * 13 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hn (le_refl _)
    exact bp13 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 11 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 17 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b0 b1 b2 b3) ∧ 1796 * PF b0 b1 b2 b3 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS3 hb0 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 x = (3 ^ b0 * 11 ^ b1 * 13 ^ b2) * 17 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1287 ∣ 3 ^ b0 * 11 ^ b1 * 13 ^ b2 := by
      rw [show (1287 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 13 hb2))
    have hA : 21879 ≤ (3 ^ b0 * 11 ^ b1 * 13 ^ b2) * 17 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hn
    exact bp17 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 11 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 13 ^ b2)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b0 b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 b3 lo a = true) (h2 : qsR b0 b1 b2 b3 (lo + 2 * a) c = true) : qsR b0 b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 b3 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) : caseOK b0 b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def X0 : PLift (boxOK 2 1 1 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X1 : PLift (boxOK 2 1 1 2 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X2 : PLift (boxOK 2 1 1 3 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 2 1 1 4 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 2 1 1 5 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 2 1 1 6 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 2 1 1 7 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 2 1 1 8 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 2 1 1 9 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 2 1 2 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 2 1 2 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 2 1 2 3 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 2 1 2 4 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 2 1 2 5 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 2 1 2 6 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 2 1 2 7 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 2 1 2 8 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 2 1 3 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 2 1 3 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 2 1 3 3 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 2 1 3 4 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 2 1 3 5 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 2 1 3 6 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 2 1 3 7 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 2 1 4 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 2 1 4 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 2 1 4 3 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 2 1 4 4 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 2 1 4 5 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 2 1 4 6 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 2 1 5 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 2 1 5 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 2 1 5 3 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 2 1 5 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 2 1 5 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 2 1 6 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 2 1 6 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 2 1 6 3 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 2 1 6 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 2 1 7 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 2 1 7 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 2 1 7 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 2 1 8 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 2 1 8 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 2 1 9 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 2 2 1 1 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 2 2 1 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 2 2 1 3 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 2 2 1 4 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 2 2 1 5 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 2 2 1 6 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 2 2 1 7 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 2 2 1 8 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 2 2 2 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 2 2 2 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 2 2 2 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 2 2 2 4 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 2 2 2 5 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 2 2 2 6 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 2 2 2 7 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 2 2 3 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 2 2 3 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 2 2 3 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 2 2 3 4 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 2 2 3 5 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 2 2 3 6 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 2 2 4 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 2 2 4 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 2 2 4 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 2 2 4 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 2 2 4 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 2 2 5 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 2 2 5 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 2 2 5 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 2 2 5 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 2 2 6 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 2 2 6 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 2 2 6 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 2 2 7 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 2 2 7 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 2 2 8 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 2 3 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 2 3 1 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 2 3 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 2 3 1 4 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 2 3 1 5 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 2 3 1 6 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 2 3 1 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 2 3 2 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 2 3 2 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 2 3 2 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 2 3 2 4 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 2 3 2 5 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 2 3 2 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 2 3 3 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 2 3 3 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 2 3 3 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 2 3 3 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 2 3 3 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 2 3 4 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 2 3 4 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 2 3 4 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 2 3 4 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 2 3 5 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 2 3 5 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 2 3 5 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 2 3 6 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 2 3 6 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 2 3 7 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 2 4 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 2 4 1 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 2 4 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 2 4 1 4 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 2 4 1 5 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 2 4 1 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 2 4 2 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 2 4 2 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 2 4 2 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 2 4 2 4 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 2 4 2 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 2 4 3 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 2 4 3 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 2 4 3 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 2 4 3 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 2 4 4 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 2 4 4 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 2 4 4 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 2 4 5 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 2 4 5 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 2 4 6 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 2 4 7 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 2 5 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 2 5 1 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 2 5 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 2 5 1 4 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 2 5 1 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 2 5 2 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 2 5 2 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 2 5 2 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 2 5 2 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 2 5 3 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 2 5 3 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 2 5 3 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 2 5 4 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 2 5 4 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 2 5 5 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 2 5 5 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 2 5 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 2 6 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 2 6 1 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 2 6 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 2 6 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 2 6 2 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 2 6 2 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 2 6 2 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 2 6 3 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 2 6 3 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 2 6 4 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 2 6 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 2 6 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 2 7 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 2 7 1 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 2 7 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 2 7 2 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 2 7 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 2 7 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 2 7 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 2 7 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 2 7 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 2 8 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 2 8 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 2 8 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 2 8 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 2 8 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 2 8 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 2 9 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 2 9 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 2 9 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 2 10 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 3 1 1 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def H2 : PLift ((gtest 1732953600 869230791 || gBB 2 43 1150442449064 1732953600 869230791) = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 1) 2 99615 1157 28059571928 71092358400 35638462431 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 1) 2 28059571928 71092358400 35638462431 209 739 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 28059571928 71092358400 35638462431 69 601 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 1) 2 28059571928 71092358400 35638462431 69 463 = true) := ⟨by decide +kernel⟩
private def S7 : PLift (segQ (gBB 1) 2 28059571928 71092358400 35638462431 38 387 = true) := ⟨by decide +kernel⟩
private lemma O8 : gBB 2 43 28059571928 71092358400 35638462431 = true :=
  gBB_succ (k := 1) (J := 387) (by decide +kernel) (qloop_seg (gBB 1) 2 28059571928 71092358400 35638462431 38 99962 387 S7.down (qloop_seg (gBB 1) 2 28059571928 71092358400 35638462431 69 99893 463 S6.down (qloop_seg (gBB 1) 2 28059571928 71092358400 35638462431 69 99824 601 S5.down (qloop_seg (gBB 1) 2 28059571928 71092358400 35638462431 209 99615 739 S4.down T3.down))))

private def H9 : PLift ((gtest 2914827955200 1461176959671 || gBB 2 43 684379803 2914827955200 1461176959671) = true) := ⟨by decide +kernel⟩
private def H10 : PLift ((gtest 119507987424000 59908255346511 || gBB 2 43 16692190 119507987424000 59908255346511) = true) := ⟨by decide +kernel⟩
private def H11 : PLift ((gtest 4899827525644800 2456238469206951 || gBB 2 43 407126 4899827525644800 2456238469206951) = true) := ⟨by decide +kernel⟩
private def E12 : PLift (eloop (gBB 2) 3 41 47168140411629 41260800 21200751 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def H13 : PLift ((gtest 2558169600 1293245811 || gBB 2 63 773248203469 2558169600 1293245811) = true) := ⟨by decide +kernel⟩
private def H14 : PLift ((gtest 156089606400 78887994471 || gBB 2 63 12676200056 156089606400 78887994471) = true) := ⟨by decide +kernel⟩
private def H15 : PLift ((gtest 9521507251200 4812167662731 || gBB 2 63 207806558 9521507251200 4812167662731) = true) := ⟨by decide +kernel⟩
private def H16 : PLift ((gtest 580811983584000 293542227426591 || gBB 2 63 3406664 580811983584000 293542227426591) = true) := ⟨by decide +kernel⟩
private def E17 : PLift (eloop (gBB 2) 3 61 47168140411629 41260800 21200751 96 844596301 858672906 = true) := ⟨by decide +kernel⟩
private def T18 : PLift (qloop (gBB 2) 3 99946 145 47168140411629 41260800 21200751 = true) := ⟨by decide +kernel⟩
private def S19 : PLift (segQ (gBB 2) 3 47168140411629 41260800 21200751 28 89 = true) := ⟨by decide +kernel⟩
private def S20 : PLift (segQ (gBB 2) 3 47168140411629 41260800 21200751 8 73 = true) := ⟨by decide +kernel⟩
private def S21 : PLift (segQ (gBB 2) 3 47168140411629 41260800 21200751 5 63 = true) := ⟨by decide +kernel⟩
private def S22 : PLift (segQ (gBB 2) 3 47168140411629 41260800 21200751 1 59 = true) := ⟨by decide +kernel⟩
private def S23 : PLift (segQ (gBB 2) 3 47168140411629 41260800 21200751 3 53 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 2) 3 47168140411629 41260800 21200751 5 43 = true) := ⟨by decide +kernel⟩
private def S25 : PLift (segQ (gBB 2) 3 47168140411629 41260800 21200751 2 37 = true) := ⟨by decide +kernel⟩
private lemma O26 : gBB 3 21 47168140411629 41260800 21200751 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 2 99998 37 S25.down (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 1 99997 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 47168140411629) (num := 41260800) (den := 21200751) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 99) (pw := 41) (s := 42) H2.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 71092358400 35638462431) O8) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 97) (pw := 68921) (s := 70644) H9.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 96) (pw := 2825761) (s := 2896405) H10.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 95) (pw := 115856201) (s := 118752606) H11.down E12.down)))))) (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 5 99992 43 S24.down (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 3 99989 53 S23.down (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 1 99988 59 S22.down (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 1 99987 61 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 47168140411629) (num := 41260800) (den := 21200751) (q := 61) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 99) (pw := 61) (s := 62) H13.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 98) (pw := 3721) (s := 3783) H14.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 97) (pw := 226981) (s := 230764) H15.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 47168140411629) (num := 41260800) (den := 21200751) (n := 96) (pw := 13845841) (s := 14076605) H16.down E17.down))))) (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 5 99982 63 S21.down (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 8 99974 73 S20.down (qloop_seg (gBB 2) 3 47168140411629 41260800 21200751 28 99946 89 S19.down T18.down)))))))))

private def C27 : PLift (caseOK 3 1 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def T28 : PLift (qloop (gBB 2) 3 99940 161 130659668730 14936409600 7653471111 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segQ (gBB 2) 3 130659668730 14936409600 7653471111 15 131 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 2) 3 130659668730 14936409600 7653471111 29 73 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 2) 3 130659668730 14936409600 7653471111 16 41 = true) := ⟨by decide +kernel⟩
private lemma O32 : gBB 3 21 130659668730 14936409600 7653471111 = true :=
  gBB_succ (k := 2) (J := 41) (by decide +kernel) (qloop_seg (gBB 2) 3 130659668730 14936409600 7653471111 16 99984 41 S31.down (qloop_seg (gBB 2) 3 130659668730 14936409600 7653471111 29 99955 73 S30.down (qloop_seg (gBB 2) 3 130659668730 14936409600 7653471111 15 99940 131 S29.down T28.down)))

private def C33 : PLift (caseOK 3 1 1 2 19 4 = true) := ⟨by decide +kernel⟩
private def C34 : PLift (caseOK 3 1 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def C35 : PLift (caseOK 3 1 1 2 19 6 = true) := ⟨by decide +kernel⟩
private def C36 : PLift (caseOK 3 1 1 2 19 7 = true) := ⟨by decide +kernel⟩
private def C37 : PLift (caseOK 3 1 1 2 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH38 : qsR 3 1 1 2 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 2 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O26)
    · exact C27.down
    · exact (caseOK_of (q := 19) (e := 3) O32)
    · exact C33.down
    · exact C34.down
    · exact C35.down
    · exact C36.down
    · exact C37.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 3 1 1 2 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS39 : PLift (qsR 3 1 1 2 21 1 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 3 1 1 2 23 1 = true) := ⟨by decide +kernel⟩
private def T41 : PLift (qloop (gBB 1) 2 99591 1227 54649348607 36507555840 18298479771 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 1) 2 54649348607 36507555840 18298479771 53 1121 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 1) 2 54649348607 36507555840 18298479771 182 757 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 1) 2 54649348607 36507555840 18298479771 72 613 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 1) 2 54649348607 36507555840 18298479771 57 499 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segQ (gBB 1) 2 54649348607 36507555840 18298479771 45 409 = true) := ⟨by decide +kernel⟩
private lemma O47 : gBB 2 33 54649348607 36507555840 18298479771 = true :=
  gBB_succ (k := 1) (J := 409) (by decide +kernel) (qloop_seg (gBB 1) 2 54649348607 36507555840 18298479771 45 99955 409 S46.down (qloop_seg (gBB 1) 2 54649348607 36507555840 18298479771 57 99898 499 S45.down (qloop_seg (gBB 1) 2 54649348607 36507555840 18298479771 72 99826 613 S44.down (qloop_seg (gBB 1) 2 54649348607 36507555840 18298479771 182 99644 757 S43.down (qloop_seg (gBB 1) 2 54649348607 36507555840 18298479771 53 99591 1121 S42.down T41.down)))))

private def H48 : PLift ((gtest 1132875092160 567252872901 || gBB 2 33 1762882213 1132875092160 567252872901) = true) := ⟨by decide +kernel⟩
private def H49 : PLift ((gtest 35120268718080 17584839059931 || gBB 2 33 56867168 35120268718080 17584839059931) = true) := ⟨by decide +kernel⟩
private def H50 : PLift ((gtest 1088729471121600 545130010857861 || gBB 2 33 1834424 1088729471121600 545130010857861) = true) := ⟨by decide +kernel⟩
private def H51 : PLift ((gtest 33750614745630720 16899030336593691 || gBB 2 33 59174 33750614745630720 16899030336593691) = true) := ⟨by decide +kernel⟩
private def E52 : PLift (eloop (gBB 2) 3 31 1694129806844 1140861120 590273541 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T53 : PLift (qloop (gBB 1) 2 99867 399 45787292076 43352722560 21840121017 = true) := ⟨by decide +kernel⟩
private def S54 : PLift (segQ (gBB 1) 2 45787292076 43352722560 21840121017 86 227 = true) := ⟨by decide +kernel⟩
private def S55 : PLift (segQ (gBB 1) 2 45787292076 43352722560 21840121017 47 133 = true) := ⟨by decide +kernel⟩
private lemma O56 : gBB 2 39 45787292076 43352722560 21840121017 = true :=
  gBB_succ (k := 1) (J := 133) (by decide +kernel) (qloop_seg (gBB 1) 2 45787292076 43352722560 21840121017 47 99953 133 S55.down (qloop_seg (gBB 1) 2 45787292076 43352722560 21840121017 86 99867 227 S54.down T53.down))

private def H57 : PLift ((gtest 1605191595840 808084477629 || gBB 2 39 1237494380 1605191595840 808084477629) = true) := ⟨by decide +kernel⟩
private def H58 : PLift ((gtest 59393229907200 29899125672273 || gBB 2 39 33445794 59393229907200 29899125672273) = true) := ⟨by decide +kernel⟩
private def H59 : PLift ((gtest 2197550647427520 1106267649874101 || gBB 2 39 903940 2197550647427520 1106267649874101) = true) := ⟨by decide +kernel⟩
private def E60 : PLift (eloop (gBB 2) 3 37 1694129806844 1140861120 590273541 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T61 : PLift (qloop (gBB 2) 3 99957 115 1694129806844 1140861120 590273541 = true) := ⟨by decide +kernel⟩
private def S62 : PLift (segQ (gBB 2) 3 1694129806844 1140861120 590273541 27 61 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segQ (gBB 2) 3 1694129806844 1140861120 590273541 11 39 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 2) 3 1694129806844 1140861120 590273541 2 33 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segQ (gBB 2) 3 1694129806844 1140861120 590273541 1 29 = true) := ⟨by decide +kernel⟩
private lemma O66 : gBB 3 25 1694129806844 1140861120 590273541 = true :=
  gBB_succ (k := 2) (J := 29) (by decide +kernel) (qloop_seg (gBB 2) 3 1694129806844 1140861120 590273541 1 99999 29 S65.down (qloop_seg (gBB 2) 3 1694129806844 1140861120 590273541 1 99998 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 36507555840 18298479771) O47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 98) (pw := 961) (s := 993) H48.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 97) (pw := 29791) (s := 30784) H49.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 96) (pw := 923521) (s := 954305) H50.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 95) (pw := 28629151) (s := 29583456) H51.down E52.down)))))) (qloop_seg (gBB 2) 3 1694129806844 1140861120 590273541 2 99996 33 S64.down (qloop_seg (gBB 2) 3 1694129806844 1140861120 590273541 1 99995 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 43352722560 21840121017) O56) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 98) (pw := 1369) (s := 1407) H57.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 97) (pw := 50653) (s := 52060) H58.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1694129806844) (num := 1140861120) (den := 590273541) (n := 96) (pw := 1874161) (s := 1926221) H59.down E60.down))))) (qloop_seg (gBB 2) 3 1694129806844 1140861120 590273541 11 99984 39 S63.down (qloop_seg (gBB 2) 3 1694129806844 1140861120 590273541 27 99957 61 S62.down T61.down))))))

private def C67 : PLift (caseOK 3 1 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C68 : PLift (caseOK 3 1 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C69 : PLift (caseOK 3 1 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C70 : PLift (caseOK 3 1 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C71 : PLift (caseOK 3 1 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C72 : PLift (caseOK 3 1 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH73 : qsR 3 1 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C40.down
    · exact (caseOK_of (q := 23) (e := 2) O66)
    · exact C67.down
    · exact C68.down
    · exact C69.down
    · exact C70.down
    · exact C71.down
    · exact C72.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 1 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS74 : PLift (qsR 3 1 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T75 : PLift (qloop (gBB 2) 3 99974 85 28909505413579 66017280 34590699 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 2) 3 28909505413579 66017280 34590699 16 53 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 2) 3 28909505413579 66017280 34590699 10 33 = true) := ⟨by decide +kernel⟩
private lemma O78 : gBB 3 33 28909505413579 66017280 34590699 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 28909505413579 66017280 34590699 10 99990 33 S77.down (qloop_seg (gBB 2) 3 28909505413579 66017280 34590699 16 99974 53 S76.down T75.down))

private def C79 : PLift (caseOK 3 1 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C80 : PLift (caseOK 3 1 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C81 : PLift (caseOK 3 1 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C82 : PLift (caseOK 3 1 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C83 : PLift (caseOK 3 1 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C84 : PLift (caseOK 3 1 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C85 : PLift (caseOK 3 1 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH86 : qsR 3 1 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O78)
    · exact C79.down
    · exact C80.down
    · exact C81.down
    · exact C82.down
    · exact C83.down
    · exact C84.down
    · exact C85.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 1 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS87 : PLift (qsR 3 1 1 2 33 14 = true) := ⟨by decide +kernel⟩
private def X180 : PLift (boxOK 3 1 1 2 = true) := ⟨box_of (qs_cutA 21 (qs_split 19 1 20 QH38 (qs_split 21 1 19 QS39.down (qs_split 23 1 18 QH73 (qs_split 25 3 15 QS74.down (qs_split 31 1 14 QH86 QS87.down))))) (by decide +kernel))⟩

private def X181 : PLift (boxOK 3 1 1 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def T89 : PLift (qloop (gBB 2) 3 99945 147 163211558517 11926790400 6127017039 = true) := ⟨by decide +kernel⟩
private def S90 : PLift (segQ (gBB 2) 3 163211558517 11926790400 6127017039 38 71 = true) := ⟨by decide +kernel⟩
private def S91 : PLift (segQ (gBB 2) 3 163211558517 11926790400 6127017039 17 37 = true) := ⟨by decide +kernel⟩
private lemma O92 : gBB 3 21 163211558517 11926790400 6127017039 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 163211558517 11926790400 6127017039 17 99983 37 S91.down (qloop_seg (gBB 2) 3 163211558517 11926790400 6127017039 38 99945 71 S90.down T89.down))

private def C93 : PLift (caseOK 3 1 1 4 19 2 = true) := ⟨by decide +kernel⟩
private def C94 : PLift (caseOK 3 1 1 4 19 3 = true) := ⟨by decide +kernel⟩
private def C95 : PLift (caseOK 3 1 1 4 19 4 = true) := ⟨by decide +kernel⟩
private def C96 : PLift (caseOK 3 1 1 4 19 5 = true) := ⟨by decide +kernel⟩
private def C97 : PLift (caseOK 3 1 1 4 19 6 = true) := ⟨by decide +kernel⟩
private def C98 : PLift (caseOK 3 1 1 4 19 7 = true) := ⟨by decide +kernel⟩
private def C99 : PLift (caseOK 3 1 1 4 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH100 : qsR 3 1 1 4 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 1 4 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O92)
    · exact C93.down
    · exact C94.down
    · exact C95.down
    · exact C96.down
    · exact C97.down
    · exact C98.down
    · exact C99.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 3 1 1 4 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS101 : PLift (qsR 3 1 1 4 21 20 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of (qs_cutA 21 (qs_split 19 1 20 QH100 QS101.down) (by decide +kernel))⟩

private def X183 : PLift (boxOK 3 1 1 5 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 3 1 1 6 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 3 1 1 7 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 3 1 1 8 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 3 1 2 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 3 1 2 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 3 1 2 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 3 1 2 4 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 3 1 2 5 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 3 1 2 6 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 3 1 2 7 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 3 1 3 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 3 1 3 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 3 1 3 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 3 1 3 4 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 3 1 3 5 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 3 1 3 6 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def T103 : PLift (qloop (gBB 2) 3 99931 185 21469340196 91189315200 46578049947 = true) := ⟨by decide +kernel⟩
private def S104 : PLift (segQ (gBB 2) 3 21469340196 91189315200 46578049947 29 127 = true) := ⟨by decide +kernel⟩
private def S105 : PLift (segQ (gBB 2) 3 21469340196 91189315200 46578049947 27 73 = true) := ⟨by decide +kernel⟩
private def S106 : PLift (segQ (gBB 2) 3 21469340196 91189315200 46578049947 13 47 = true) := ⟨by decide +kernel⟩
private lemma O107 : gBB 3 21 21469340196 91189315200 46578049947 = true :=
  gBB_succ (k := 2) (J := 47) (by decide +kernel) (qloop_seg (gBB 2) 3 21469340196 91189315200 46578049947 13 99987 47 S106.down (qloop_seg (gBB 2) 3 21469340196 91189315200 46578049947 27 99960 73 S105.down (qloop_seg (gBB 2) 3 21469340196 91189315200 46578049947 29 99931 127 S104.down T103.down)))

private def C108 : PLift (caseOK 3 1 4 2 19 2 = true) := ⟨by decide +kernel⟩
private def C109 : PLift (caseOK 3 1 4 2 19 3 = true) := ⟨by decide +kernel⟩
private def C110 : PLift (caseOK 3 1 4 2 19 4 = true) := ⟨by decide +kernel⟩
private def C111 : PLift (caseOK 3 1 4 2 19 5 = true) := ⟨by decide +kernel⟩
private def C112 : PLift (caseOK 3 1 4 2 19 6 = true) := ⟨by decide +kernel⟩
private def C113 : PLift (caseOK 3 1 4 2 19 7 = true) := ⟨by decide +kernel⟩
private def C114 : PLift (caseOK 3 1 4 2 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH115 : qsR 3 1 4 2 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 1 4 2 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O107)
    · exact C108.down
    · exact C109.down
    · exact C110.down
    · exact C111.down
    · exact C112.down
    · exact C113.down
    · exact C114.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 3 1 4 2 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS116 : PLift (qsR 3 1 4 2 21 23 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 3 1 4 2 = true) := ⟨box_of (qs_cutA 24 (qs_split 19 1 23 QH115 QS116.down) (by decide +kernel))⟩

private def X202 : PLift (boxOK 3 1 4 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 3 1 4 4 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 3 1 4 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 3 1 5 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 3 1 5 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 3 1 5 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 3 1 5 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 3 1 5 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 3 1 6 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 3 1 6 2 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 3 1 6 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 3 1 6 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 3 1 7 1 = true) := ⟨box_of (qs_cutA 22 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 3 1 7 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 3 1 7 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 3 1 8 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 3 1 8 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 3 1 9 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 3 2 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def QS118 : PLift (qsR 3 2 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def T119 : PLift (qloop (gBB 1) 2 99441 1677 95737065251 20853208320 10445275269 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 220 1237 = true) := ⟨by decide +kernel⟩
private def S121 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 87 1063 = true) := ⟨by decide +kernel⟩
private def S122 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 81 901 = true) := ⟨by decide +kernel⟩
private def S123 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 45 811 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 39 733 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 30 673 = true) := ⟨by decide +kernel⟩
private def S126 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 21 631 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 6 619 = true) := ⟨by decide +kernel⟩
private def S128 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 3 613 = true) := ⟨by decide +kernel⟩
private def S129 : PLift (segQ (gBB 1) 2 95737065251 20853208320 10445275269 27 559 = true) := ⟨by decide +kernel⟩
private lemma O130 : gBB 2 39 95737065251 20853208320 10445275269 = true :=
  gBB_succ (k := 1) (J := 559) (by decide +kernel) (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 27 99973 559 S129.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 3 99970 613 S128.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 6 99964 619 S127.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 21 99943 631 S126.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 30 99913 673 S125.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 39 99874 733 S124.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 45 99829 811 S123.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 81 99748 901 S122.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 87 99661 1063 S121.down (qloop_seg (gBB 1) 2 95737065251 20853208320 10445275269 220 99441 1237 S120.down T119.down))))))))))

private def H131 : PLift ((gtest 772117476480 386475184953 || gBB 2 39 2587488250 772117476480 386475184953) = true) := ⟨by decide +kernel⟩
private def H132 : PLift ((gtest 28568895398400 14299581843261 || gBB 2 39 69932114 28568895398400 14299581843261) = true) := ⟨by decide +kernel⟩
private def H133 : PLift ((gtest 1057049678509440 529084528200657 || gBB 2 39 1890057 1057049678509440 529084528200657) = true) := ⟨by decide +kernel⟩
private def H134 : PLift ((gtest 39110838653617920 19576127543424309 || gBB 2 39 51082 39110838653617920 19576127543424309) = true) := ⟨by decide +kernel⟩
private def E135 : PLift (eloop (gBB 2) 3 37 3542271414312 548768640 282304737 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def H136 : PLift ((gtest 23048282880 11574494217 || gBB 2 43 86396863763 23048282880 11574494217) = true) := ⟨by decide +kernel⟩
private def T137 : PLift (qloop (gBB 1) 2 99736 793 2107240579 945528366720 474554262897 = true) := ⟨by decide +kernel⟩
private def S138 : PLift (segQ (gBB 1) 2 2107240579 945528366720 474554262897 126 541 = true) := ⟨by decide +kernel⟩
private def S139 : PLift (segQ (gBB 1) 2 2107240579 945528366720 474554262897 138 265 = true) := ⟨by decide +kernel⟩
private lemma O140 : gBB 2 43 2107240579 945528366720 474554262897 = true :=
  gBB_succ (k := 1) (J := 265) (by decide +kernel) (qloop_seg (gBB 1) 2 2107240579 945528366720 474554262897 138 99862 265 S139.down (qloop_seg (gBB 1) 2 2107240579 945528366720 474554262897 126 99736 541 S138.down T137.down))

private def H141 : PLift ((gtest 38767211804160 19456724778777 || gBB 2 43 51396111 38767211804160 19456724778777) = true) := ⟨by decide +kernel⟩
private def H142 : PLift ((gtest 1589456232739200 797725715929857 || gBB 2 43 1253563 1589456232739200 797725715929857) = true) := ⟨by decide +kernel⟩
private def E143 : PLift (eloop (gBB 2) 3 41 3542271414312 548768640 282304737 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T144 : PLift (qloop (gBB 2) 3 99948 139 3542271414312 548768640 282304737 = true) := ⟨by decide +kernel⟩
private def S145 : PLift (segQ (gBB 2) 3 3542271414312 548768640 282304737 28 83 = true) := ⟨by decide +kernel⟩
private def S146 : PLift (segQ (gBB 2) 3 3542271414312 548768640 282304737 6 71 = true) := ⟨by decide +kernel⟩
private def S147 : PLift (segQ (gBB 2) 3 3542271414312 548768640 282304737 5 61 = true) := ⟨by decide +kernel⟩
private def S148 : PLift (segQ (gBB 2) 3 3542271414312 548768640 282304737 4 53 = true) := ⟨by decide +kernel⟩
private def S149 : PLift (segQ (gBB 2) 3 3542271414312 548768640 282304737 5 43 = true) := ⟨by decide +kernel⟩
private def S150 : PLift (segQ (gBB 2) 3 3542271414312 548768640 282304737 1 39 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 2) 3 3542271414312 548768640 282304737 1 35 = true) := ⟨by decide +kernel⟩
private lemma O152 : gBB 3 25 3542271414312 548768640 282304737 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 1 99999 35 S151.down (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 1 99998 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3542271414312) (num := 548768640) (den := 282304737) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 20853208320 10445275269) O130) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 98) (pw := 1369) (s := 1407) H131.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 97) (pw := 50653) (s := 52060) H132.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 96) (pw := 1874161) (s := 1926221) H133.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 95) (pw := 69343957) (s := 71270178) H134.down E135.down)))))) (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 1 99997 39 S150.down (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 1 99996 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3542271414312) (num := 548768640) (den := 282304737) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 99) (pw := 41) (s := 42) H136.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 945528366720 474554262897) O140) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 97) (pw := 68921) (s := 70644) H141.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3542271414312) (num := 548768640) (den := 282304737) (n := 96) (pw := 2825761) (s := 2896405) H142.down E143.down))))) (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 5 99991 43 S149.down (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 4 99987 53 S148.down (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 5 99982 61 S147.down (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 6 99976 71 S146.down (qloop_seg (gBB 2) 3 3542271414312 548768640 282304737 28 99948 83 S145.down T144.down)))))))))

private def T153 : PLift (qloop (gBB 1) 2 99608 1177 3756385381 531070851360 266213366991 = true) := ⟨by decide +kernel⟩
private def S154 : PLift (segQ (gBB 1) 2 3756385381 531070851360 266213366991 195 787 = true) := ⟨by decide +kernel⟩
private def S155 : PLift (segQ (gBB 1) 2 3756385381 531070851360 266213366991 84 619 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 1) 2 3756385381 531070851360 266213366991 113 393 = true) := ⟨by decide +kernel⟩
private lemma O157 : gBB 2 43 3756385381 531070851360 266213366991 = true :=
  gBB_succ (k := 1) (J := 393) (by decide +kernel) (qloop_seg (gBB 1) 2 3756385381 531070851360 266213366991 113 99887 393 S156.down (qloop_seg (gBB 1) 2 3756385381 531070851360 266213366991 84 99803 619 S155.down (qloop_seg (gBB 1) 2 3756385381 531070851360 266213366991 195 99608 787 S154.down T153.down)))

private def H158 : PLift ((gtest 21786549449840 10914748046631 || gBB 2 43 91619155 21786549449840 10914748046631) = true) := ⟨by decide +kernel⟩
private def H159 : PLift ((gtest 893261171987520 447504669911871 || gBB 2 43 2234613 893261171987520 447504669911871) = true) := ⟨by decide +kernel⟩
private def E160 : PLift (eloop (gBB 2) 3 41 154011800622 12644544080 6493008951 97 2825761 2896405 = true) := ⟨by decide +kernel⟩
private def H161 : PLift ((gtest 606938115840 305171420697 || gBB 2 49 3276846821 606938115840 305171420697) = true) := ⟨by decide +kernel⟩
private def H162 : PLift ((gtest 28538735988560 14343056772759 || gBB 2 49 69720145 28538735988560 14343056772759) = true) := ⟨by decide +kernel⟩
private def H163 : PLift ((gtest 1341333236006400 674123668319673 || gBB 2 49 1483407 1341333236006400 674123668319673) = true) := ⟨by decide +kernel⟩
private def E164 : PLift (eloop (gBB 2) 3 47 154011800622 12644544080 6493008951 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T165 : PLift (qloop (gBB 2) 3 99945 149 154011800622 12644544080 6493008951 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 2) 3 154011800622 12644544080 6493008951 9 131 = true) := ⟨by decide +kernel⟩
private def S167 : PLift (segQ (gBB 2) 3 154011800622 12644544080 6493008951 24 83 = true) := ⟨by decide +kernel⟩
private def S168 : PLift (segQ (gBB 2) 3 154011800622 12644544080 6493008951 5 73 = true) := ⟨by decide +kernel⟩
private def S169 : PLift (segQ (gBB 2) 3 154011800622 12644544080 6493008951 6 61 = true) := ⟨by decide +kernel⟩
private def S170 : PLift (segQ (gBB 2) 3 154011800622 12644544080 6493008951 6 49 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 2) 3 154011800622 12644544080 6493008951 2 43 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 2) 3 154011800622 12644544080 6493008951 1 39 = true) := ⟨by decide +kernel⟩
private lemma O173 : gBB 3 25 154011800622 12644544080 6493008951 = true :=
  gBB_succ (k := 2) (J := 39) (by decide +kernel) (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 1 99999 39 S172.down (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 1 99998 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (n := 99) (pw := 41) (s := 42) (rec_ok (a := gtest 531070851360 266213366991) O157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (n := 98) (pw := 1681) (s := 1723) H158.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (n := 97) (pw := 68921) (s := 70644) H159.down E160.down)))) (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 2 99996 43 S171.down (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 1 99995 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (n := 99) (pw := 47) (s := 48) H161.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (n := 98) (pw := 2209) (s := 2257) H162.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 154011800622) (num := 12644544080) (den := 6493008951) (n := 97) (pw := 103823) (s := 106080) H163.down E164.down)))) (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 6 99989 49 S170.down (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 6 99983 61 S169.down (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 5 99978 73 S168.down (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 24 99954 83 S167.down (qloop_seg (gBB 2) 3 154011800622 12644544080 6493008951 9 99945 131 S166.down T165.down)))))))))

private def C174 : PLift (caseOK 3 2 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C175 : PLift (caseOK 3 2 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C176 : PLift (caseOK 3 2 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C177 : PLift (caseOK 3 2 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C178 : PLift (caseOK 3 2 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C179 : PLift (caseOK 3 2 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH180 : qsR 3 2 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 2 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O152)
    · exact (caseOK_of (q := 23) (e := 2) O173)
    · exact C174.down
    · exact C175.down
    · exact C176.down
    · exact C177.down
    · exact C178.down
    · exact C179.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 2 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS181 : PLift (qsR 3 2 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T182 : PLift (qloop (gBB 1) 2 99921 237 71030725831 27804277760 14078414493 = true) := ⟨by decide +kernel⟩
private def S183 : PLift (segQ (gBB 1) 2 71030725831 27804277760 14078414493 28 181 = true) := ⟨by decide +kernel⟩
private def S184 : PLift (segQ (gBB 1) 2 71030725831 27804277760 14078414493 51 79 = true) := ⟨by decide +kernel⟩
private lemma O185 : gBB 2 39 71030725831 27804277760 14078414493 = true :=
  gBB_succ (k := 1) (J := 79) (by decide +kernel) (qloop_seg (gBB 1) 2 71030725831 27804277760 14078414493 51 99949 79 S184.down (qloop_seg (gBB 1) 2 71030725831 27804277760 14078414493 28 99921 181 S183.down T182.down))

private def H186 : PLift ((gtest 1029489968640 520901336241 || gBB 2 39 1919749346 1029489968640 520901336241) = true) := ⟨by decide +kernel⟩
private def H187 : PLift ((gtest 38091860531200 19273349440917 || gBB 2 39 51885117 38091860531200 19273349440917) = true) := ⟨by decide +kernel⟩
private def H188 : PLift ((gtest 1409399571345920 713113929313929 || gBB 2 39 1402300 1409399571345920 713113929313929) = true) := ⟨by decide +kernel⟩
private def E189 : PLift (eloop (gBB 2) 3 37 2628136855779 731691520 380497689 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def H190 : PLift ((gtest 30731043840 15600405249 || gBB 2 43 64100898921 30731043840 15600405249) = true) := ⟨by decide +kernel⟩
private def H191 : PLift ((gtest 1260704488960 639616615209 || gBB 2 43 1563436559 1260704488960 639616615209) = true) := ⟨by decide +kernel⟩
private def H192 : PLift ((gtest 51689615738880 26224281223569 || gBB 2 43 38132599 51689615738880 26224281223569) = true) := ⟨by decide +kernel⟩
private def H193 : PLift ((gtest 2119274976985600 1075195530166329 || gBB 2 43 930063 2119274976985600 1075195530166329) = true) := ⟨by decide +kernel⟩
private def E194 : PLift (eloop (gBB 2) 3 41 2628136855779 731691520 380497689 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T195 : PLift (qloop (gBB 2) 3 99966 101 2628136855779 731691520 380497689 = true) := ⟨by decide +kernel⟩
private def S196 : PLift (segQ (gBB 2) 3 2628136855779 731691520 380497689 9 83 = true) := ⟨by decide +kernel⟩
private def S197 : PLift (segQ (gBB 2) 3 2628136855779 731691520 380497689 15 53 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 2) 3 2628136855779 731691520 380497689 3 47 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 2) 3 2628136855779 731691520 380497689 2 43 = true) := ⟨by decide +kernel⟩
private def S200 : PLift (segQ (gBB 2) 3 2628136855779 731691520 380497689 1 39 = true) := ⟨by decide +kernel⟩
private def S201 : PLift (segQ (gBB 2) 3 2628136855779 731691520 380497689 2 33 = true) := ⟨by decide +kernel⟩
private lemma O202 : gBB 3 33 2628136855779 731691520 380497689 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 2 99998 33 S201.down (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2628136855779) (num := 731691520) (den := 380497689) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 27804277760 14078414493) O185) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 98) (pw := 1369) (s := 1407) H186.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 97) (pw := 50653) (s := 52060) H187.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 96) (pw := 1874161) (s := 1926221) H188.down E189.down))))) (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 1 99996 39 S200.down (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2628136855779) (num := 731691520) (den := 380497689) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 99) (pw := 41) (s := 42) H190.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 98) (pw := 1681) (s := 1723) H191.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 97) (pw := 68921) (s := 70644) H192.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2628136855779) (num := 731691520) (den := 380497689) (n := 96) (pw := 2825761) (s := 2896405) H193.down E194.down))))) (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 2 99993 43 S199.down (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 3 99990 47 S198.down (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 15 99975 53 S197.down (qloop_seg (gBB 2) 3 2628136855779 731691520 380497689 9 99966 83 S196.down T195.down))))))))

private def C203 : PLift (caseOK 3 2 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C204 : PLift (caseOK 3 2 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C205 : PLift (caseOK 3 2 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C206 : PLift (caseOK 3 2 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C207 : PLift (caseOK 3 2 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C208 : PLift (caseOK 3 2 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C209 : PLift (caseOK 3 2 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH210 : qsR 3 2 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 2 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O202)
    · exact C203.down
    · exact C204.down
    · exact C205.down
    · exact C206.down
    · exact C207.down
    · exact C208.down
    · exact C209.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 2 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS211 : PLift (qsR 3 2 1 2 33 18 = true) := ⟨by decide +kernel⟩
private def X221 : PLift (boxOK 3 2 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 19 2 23 QS118.down (qs_split 23 1 22 QH180 (qs_split 25 3 19 QS181.down (qs_split 31 1 18 QH210 QS211.down)))) (by decide +kernel))⟩

private def X222 : PLift (boxOK 3 2 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def QS213 : PLift (qsR 3 2 1 4 19 6 = true) := ⟨by decide +kernel⟩
private def T214 : PLift (qloop (gBB 2) 3 99966 101 9093899154 211501749760 109963832121 = true) := ⟨by decide +kernel⟩
private def S215 : PLift (segQ (gBB 2) 3 9093899154 211501749760 109963832121 15 71 = true) := ⟨by decide +kernel⟩
private def S216 : PLift (segQ (gBB 2) 3 9093899154 211501749760 109963832121 19 33 = true) := ⟨by decide +kernel⟩
private lemma O217 : gBB 3 33 9093899154 211501749760 109963832121 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 9093899154 211501749760 109963832121 19 99981 33 S216.down (qloop_seg (gBB 2) 3 9093899154 211501749760 109963832121 15 99966 71 S215.down T214.down))

private def C218 : PLift (caseOK 3 2 1 4 31 2 = true) := ⟨by decide +kernel⟩
private def C219 : PLift (caseOK 3 2 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C220 : PLift (caseOK 3 2 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C221 : PLift (caseOK 3 2 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C222 : PLift (caseOK 3 2 1 4 31 6 = true) := ⟨by decide +kernel⟩
private def C223 : PLift (caseOK 3 2 1 4 31 7 = true) := ⟨by decide +kernel⟩
private def C224 : PLift (caseOK 3 2 1 4 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH225 : qsR 3 2 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 2 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O217)
    · exact C218.down
    · exact C219.down
    · exact C220.down
    · exact C221.down
    · exact C222.down
    · exact C223.down
    · exact C224.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 2 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS226 : PLift (qsR 3 2 1 4 33 18 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 3 2 1 4 = true) := ⟨box_of (qs_cutA 25 (qs_split 19 6 19 QS213.down (qs_split 31 1 18 QH225 QS226.down)) (by decide +kernel))⟩

private def X224 : PLift (boxOK 3 2 1 5 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 3 2 1 6 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 3 2 1 7 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 3 2 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def QS228 : PLift (qsR 3 2 2 2 19 6 = true) := ⟨by decide +kernel⟩
private def T229 : PLift (qloop (gBB 2) 3 99958 117 202164373521 9564253440 4946469957 = true) := ⟨by decide +kernel⟩
private def S230 : PLift (segQ (gBB 2) 3 202164373521 9564253440 4946469957 19 79 = true) := ⟨by decide +kernel⟩
private def S231 : PLift (segQ (gBB 2) 3 202164373521 9564253440 4946469957 19 41 = true) := ⟨by decide +kernel⟩
private def S232 : PLift (segQ (gBB 2) 3 202164373521 9564253440 4946469957 4 33 = true) := ⟨by decide +kernel⟩
private lemma O233 : gBB 3 33 202164373521 9564253440 4946469957 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 202164373521 9564253440 4946469957 4 99996 33 S232.down (qloop_seg (gBB 2) 3 202164373521 9564253440 4946469957 19 99977 41 S231.down (qloop_seg (gBB 2) 3 202164373521 9564253440 4946469957 19 99958 79 S230.down T229.down)))

private def C234 : PLift (caseOK 3 2 2 2 31 2 = true) := ⟨by decide +kernel⟩
private def C235 : PLift (caseOK 3 2 2 2 31 3 = true) := ⟨by decide +kernel⟩
private def C236 : PLift (caseOK 3 2 2 2 31 4 = true) := ⟨by decide +kernel⟩
private def C237 : PLift (caseOK 3 2 2 2 31 5 = true) := ⟨by decide +kernel⟩
private def C238 : PLift (caseOK 3 2 2 2 31 6 = true) := ⟨by decide +kernel⟩
private def C239 : PLift (caseOK 3 2 2 2 31 7 = true) := ⟨by decide +kernel⟩
private def C240 : PLift (caseOK 3 2 2 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH241 : qsR 3 2 2 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 2 2 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O233)
    · exact C234.down
    · exact C235.down
    · exact C236.down
    · exact C237.down
    · exact C238.down
    · exact C239.down
    · exact C240.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 2 2 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS242 : PLift (qsR 3 2 2 2 33 20 = true) := ⟨by decide +kernel⟩
private def X228 : PLift (boxOK 3 2 2 2 = true) := ⟨box_of (qs_cutA 27 (qs_split 19 6 21 QS228.down (qs_split 31 1 20 QH241 QS242.down)) (by decide +kernel))⟩

private def X229 : PLift (boxOK 3 2 2 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 3 2 2 4 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 3 2 2 5 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 3 2 2 6 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 3 2 3 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 3 2 3 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 3 2 3 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 3 2 3 4 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 3 2 3 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 3 2 4 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def QS244 : PLift (qsR 3 2 4 2 19 8 = true) := ⟨by decide +kernel⟩
private def QS245 : PLift (qsR 3 2 4 2 35 20 = true) := ⟨by decide +kernel⟩
private def X239 : PLift (boxOK 3 2 4 2 = true) := ⟨box_of (qs_cutA 28 (qs_split 19 8 20 QS244.down QS245.down) (by decide +kernel))⟩

private def X240 : PLift (boxOK 3 2 4 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 3 2 4 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 3 2 4 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 3 2 5 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 3 2 5 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 3 2 5 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 3 2 5 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 3 2 6 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 3 2 6 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 3 2 6 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 3 2 7 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 3 2 7 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 3 2 8 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 3 3 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def T247 : PLift (qloop (gBB 1) 2 99817 551 5339990989 372502502400 187266233583 = true) := ⟨by decide +kernel⟩
private def S248 : PLift (segQ (gBB 1) 2 5339990989 372502502400 187266233583 92 367 = true) := ⟨by decide +kernel⟩
private def S249 : PLift (segQ (gBB 1) 2 5339990989 372502502400 187266233583 91 185 = true) := ⟨by decide +kernel⟩
private lemma O250 : gBB 2 75 5339990989 372502502400 187266233583 = true :=
  gBB_succ (k := 1) (J := 185) (by decide +kernel) (qloop_seg (gBB 1) 2 5339990989 372502502400 187266233583 91 99909 185 S249.down (qloop_seg (gBB 1) 2 5339990989 372502502400 187266233583 92 99817 367 S248.down T247.down))

private def H251 : PLift ((gtest 27197716492800 13670435051559 || gBB 2 75 73150561 27197716492800 13670435051559) = true) := ⟨by decide +kernel⟩
private def H252 : PLift ((gtest 1985438337792000 997941758763807 || gBB 2 75 1002062 1985438337792000 997941758763807) = true) := ⟨by decide +kernel⟩
private def E253 : PLift (eloop (gBB 2) 3 73 389819342244 5033817600 2565290871 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T254 : PLift (qloop (gBB 2) 3 99922 209 389819342244 5033817600 2565290871 = true) := ⟨by decide +kernel⟩
private def S255 : PLift (segQ (gBB 2) 3 389819342244 5033817600 2565290871 39 131 = true) := ⟨by decide +kernel⟩
private def S256 : PLift (segQ (gBB 2) 3 389819342244 5033817600 2565290871 17 97 = true) := ⟨by decide +kernel⟩
private def S257 : PLift (segQ (gBB 2) 3 389819342244 5033817600 2565290871 11 75 = true) := ⟨by decide +kernel⟩
private def S258 : PLift (segQ (gBB 2) 3 389819342244 5033817600 2565290871 10 53 = true) := ⟨by decide +kernel⟩
private lemma O259 : gBB 3 21 389819342244 5033817600 2565290871 = true :=
  gBB_succ (k := 2) (J := 53) (by decide +kernel) (qloop_seg (gBB 2) 3 389819342244 5033817600 2565290871 10 99990 53 S258.down (qloop_seg (gBB 2) 3 389819342244 5033817600 2565290871 1 99989 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 389819342244) (num := 5033817600) (den := 2565290871) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 389819342244) (num := 5033817600) (den := 2565290871) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 372502502400 187266233583) O250) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 389819342244) (num := 5033817600) (den := 2565290871) (n := 98) (pw := 5329) (s := 5403) H251.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 389819342244) (num := 5033817600) (den := 2565290871) (n := 97) (pw := 389017) (s := 394420) H252.down E253.down)))) (qloop_seg (gBB 2) 3 389819342244 5033817600 2565290871 11 99978 75 S257.down (qloop_seg (gBB 2) 3 389819342244 5033817600 2565290871 17 99961 97 S256.down (qloop_seg (gBB 2) 3 389819342244 5033817600 2565290871 39 99922 131 S255.down T254.down)))))

private def C260 : PLift (caseOK 3 3 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def C261 : PLift (caseOK 3 3 1 2 19 3 = true) := ⟨by decide +kernel⟩
private def C262 : PLift (caseOK 3 3 1 2 19 4 = true) := ⟨by decide +kernel⟩
private def C263 : PLift (caseOK 3 3 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def C264 : PLift (caseOK 3 3 1 2 19 6 = true) := ⟨by decide +kernel⟩
private def C265 : PLift (caseOK 3 3 1 2 19 7 = true) := ⟨by decide +kernel⟩
private def C266 : PLift (caseOK 3 3 1 2 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH267 : qsR 3 3 1 2 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 3 1 2 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O259)
    · exact C260.down
    · exact C261.down
    · exact C262.down
    · exact C263.down
    · exact C264.down
    · exact C265.down
    · exact C266.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 3 3 1 2 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS268 : PLift (qsR 3 3 1 2 21 5 = true) := ⟨by decide +kernel⟩
private def QS269 : PLift (qsR 3 3 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def QS270 : PLift (qsR 3 3 1 2 41 14 = true) := ⟨by decide +kernel⟩
private def X254 : PLift (boxOK 3 3 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 19 1 24 QH267 (qs_split 21 5 19 QS268.down (qs_split 31 5 14 QS269.down QS270.down))) (by decide +kernel))⟩

private def X255 : PLift (boxOK 3 3 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 3 3 1 4 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 3 3 1 5 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 3 3 1 6 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 3 3 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 3 3 2 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 3 3 2 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 3 3 2 4 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 3 3 2 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 3 3 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 3 3 3 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 3 3 3 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 3 3 3 3 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 3 3 3 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 3 3 3 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 3 3 4 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 3 3 4 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 3 3 4 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 3 3 4 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 3 3 5 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 3 3 5 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 3 3 5 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 3 3 6 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 3 3 6 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 3 3 7 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 3 4 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def T272 : PLift (qloop (gBB 1) 2 99815 557 485453726 4097781968000 2059928569413 = true) := ⟨by decide +kernel⟩
private def S273 : PLift (segQ (gBB 1) 2 485453726 4097781968000 2059928569413 62 433 = true) := ⟨by decide +kernel⟩
private def S274 : PLift (segQ (gBB 1) 2 485453726 4097781968000 2059928569413 123 187 = true) := ⟨by decide +kernel⟩
private lemma O275 : gBB 2 75 485453726 4097781968000 2059928569413 = true :=
  gBB_succ (k := 1) (J := 187) (by decide +kernel) (qloop_seg (gBB 1) 2 485453726 4097781968000 2059928569413 123 99877 187 S274.down (qloop_seg (gBB 1) 2 485453726 4097781968000 2059928569413 62 99815 433 S273.down T272.down))

private def H276 : PLift ((gtest 299193459096000 150374785567149 || gBB 2 75 6650051 299193459096000 150374785567149) = true) := ⟨by decide +kernel⟩
private def E277 : PLift (eloop (gBB 2) 3 73 35438122022 55375432000 28218199581 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T278 : PLift (qloop (gBB 2) 3 99922 209 35438122022 55375432000 28218199581 = true) := ⟨by decide +kernel⟩
private def S279 : PLift (segQ (gBB 2) 3 35438122022 55375432000 28218199581 36 137 = true) := ⟨by decide +kernel⟩
private def S280 : PLift (segQ (gBB 2) 3 35438122022 55375432000 28218199581 20 97 = true) := ⟨by decide +kernel⟩
private def S281 : PLift (segQ (gBB 2) 3 35438122022 55375432000 28218199581 7 83 = true) := ⟨by decide +kernel⟩
private def S282 : PLift (segQ (gBB 2) 3 35438122022 55375432000 28218199581 4 75 = true) := ⟨by decide +kernel⟩
private def S283 : PLift (segQ (gBB 2) 3 35438122022 55375432000 28218199581 10 53 = true) := ⟨by decide +kernel⟩
private lemma O284 : gBB 3 21 35438122022 55375432000 28218199581 = true :=
  gBB_succ (k := 2) (J := 53) (by decide +kernel) (qloop_seg (gBB 2) 3 35438122022 55375432000 28218199581 10 99990 53 S283.down (qloop_seg (gBB 2) 3 35438122022 55375432000 28218199581 1 99989 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 35438122022) (num := 55375432000) (den := 28218199581) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 35438122022) (num := 55375432000) (den := 28218199581) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 4097781968000 2059928569413) O275) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 35438122022) (num := 55375432000) (den := 28218199581) (n := 98) (pw := 5329) (s := 5403) H276.down E277.down))) (qloop_seg (gBB 2) 3 35438122022 55375432000 28218199581 4 99985 75 S282.down (qloop_seg (gBB 2) 3 35438122022 55375432000 28218199581 7 99978 83 S281.down (qloop_seg (gBB 2) 3 35438122022 55375432000 28218199581 20 99958 97 S280.down (qloop_seg (gBB 2) 3 35438122022 55375432000 28218199581 36 99922 137 S279.down T278.down))))))

private def C285 : PLift (caseOK 3 4 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def C286 : PLift (caseOK 3 4 1 2 19 3 = true) := ⟨by decide +kernel⟩
private def C287 : PLift (caseOK 3 4 1 2 19 4 = true) := ⟨by decide +kernel⟩
private def C288 : PLift (caseOK 3 4 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def C289 : PLift (caseOK 3 4 1 2 19 6 = true) := ⟨by decide +kernel⟩
private def C290 : PLift (caseOK 3 4 1 2 19 7 = true) := ⟨by decide +kernel⟩
private def C291 : PLift (caseOK 3 4 1 2 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH292 : qsR 3 4 1 2 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 1 2 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O284)
    · exact C285.down
    · exact C286.down
    · exact C287.down
    · exact C288.down
    · exact C289.down
    · exact C290.down
    · exact C291.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 3 4 1 2 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS293 : PLift (qsR 3 4 1 2 21 1 = true) := ⟨by decide +kernel⟩
private def C294 : PLift (caseOK 3 4 1 2 23 1 = true) := ⟨by decide +kernel⟩
private def C295 : PLift (caseOK 3 4 1 2 23 2 = true) := ⟨by decide +kernel⟩
private def C296 : PLift (caseOK 3 4 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C297 : PLift (caseOK 3 4 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C298 : PLift (caseOK 3 4 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C299 : PLift (caseOK 3 4 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C300 : PLift (caseOK 3 4 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C301 : PLift (caseOK 3 4 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH302 : qsR 3 4 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C294.down
    · exact C295.down
    · exact C296.down
    · exact C297.down
    · exact C298.down
    · exact C299.down
    · exact C300.down
    · exact C301.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 3 4 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS303 : PLift (qsR 3 4 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T304 : PLift (qloop (gBB 2) 3 99965 103 21720139303 88600691200 46040220369 = true) := ⟨by decide +kernel⟩
private def S305 : PLift (segQ (gBB 2) 3 21720139303 88600691200 46040220369 30 43 = true) := ⟨by decide +kernel⟩
private def S306 : PLift (segQ (gBB 2) 3 21720139303 88600691200 46040220369 5 33 = true) := ⟨by decide +kernel⟩
private lemma O307 : gBB 3 33 21720139303 88600691200 46040220369 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 21720139303 88600691200 46040220369 5 99995 33 S306.down (qloop_seg (gBB 2) 3 21720139303 88600691200 46040220369 30 99965 43 S305.down T304.down))

private def C308 : PLift (caseOK 3 4 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C309 : PLift (caseOK 3 4 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C310 : PLift (caseOK 3 4 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C311 : PLift (caseOK 3 4 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C312 : PLift (caseOK 3 4 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C313 : PLift (caseOK 3 4 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C314 : PLift (caseOK 3 4 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH315 : qsR 3 4 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 3 4 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O307)
    · exact C308.down
    · exact C309.down
    · exact C310.down
    · exact C311.down
    · exact C312.down
    · exact C313.down
    · exact C314.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 3 4 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS316 : PLift (qsR 3 4 1 2 33 18 = true) := ⟨by decide +kernel⟩
private def X281 : PLift (boxOK 3 4 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 19 1 24 QH292 (qs_split 21 1 23 QS293.down (qs_split 23 1 22 QH302 (qs_split 25 3 19 QS303.down (qs_split 31 1 18 QH315 QS316.down))))) (by decide +kernel))⟩

private def X282 : PLift (boxOK 3 4 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 3 4 1 4 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 3 4 1 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 3 4 1 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 3 4 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 3 4 2 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 3 4 2 3 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 3 4 2 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 3 4 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X291 : PLift (boxOK 3 4 3 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 3 4 3 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 3 4 3 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 3 4 3 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 3 4 4 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 3 4 4 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X297 : PLift (boxOK 3 4 4 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X298 : PLift (boxOK 3 4 5 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 3 4 5 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 3 4 6 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 3 5 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 3 5 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 3 5 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 3 5 1 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 3 5 1 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 3 5 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 3 5 2 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 3 5 2 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 3 5 2 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 3 5 3 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 3 5 3 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 3 5 3 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 3 5 4 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 3 5 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 3 5 5 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 3 6 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 3 6 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 3 6 1 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 3 6 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 3 6 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 3 6 2 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 3 6 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 3 6 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 3 6 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 3 6 4 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 3 7 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 3 7 1 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 3 7 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 3 7 2 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 3 7 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 3 7 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 3 8 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 3 8 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 3 8 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 3 9 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 3 10 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 4 1 1 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 4 1 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 4 1 1 3 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 4 1 1 4 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 4 1 1 5 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 4 1 1 6 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 4 1 1 7 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 4 1 1 8 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 4 1 2 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 4 1 2 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 4 1 2 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 4 1 2 4 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 4 1 2 5 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 4 1 2 6 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 4 1 2 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 4 1 3 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 4 1 3 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 4 1 3 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 4 1 3 4 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 4 1 3 5 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 4 1 3 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 4 1 4 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 4 1 4 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 4 1 4 3 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 4 1 4 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 4 1 4 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 4 1 5 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 4 1 5 2 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 4 1 5 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 4 1 5 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 4 1 6 1 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 4 1 6 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 4 1 6 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 4 1 7 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 4 1 7 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 4 1 8 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 4 1 9 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 4 2 1 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 4 2 1 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 4 2 1 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 4 2 1 4 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 4 2 1 5 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 4 2 1 6 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 4 2 1 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 4 2 2 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 4 2 2 2 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 4 2 2 3 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 4 2 2 4 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 4 2 2 5 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 4 2 2 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 4 2 3 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 4 2 3 2 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 4 2 3 3 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 4 2 3 4 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 4 2 3 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 4 2 4 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 4 2 4 2 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 4 2 4 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 4 2 4 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 4 2 5 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X397 : PLift (boxOK 4 2 5 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X398 : PLift (boxOK 4 2 5 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 4 2 6 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 4 2 6 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 4 2 7 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 4 2 8 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 4 3 1 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 4 3 1 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 4 3 1 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X406 : PLift (boxOK 4 3 1 4 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X407 : PLift (boxOK 4 3 1 5 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X408 : PLift (boxOK 4 3 1 6 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X409 : PLift (boxOK 4 3 2 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X410 : PLift (boxOK 4 3 2 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X411 : PLift (boxOK 4 3 2 3 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X412 : PLift (boxOK 4 3 2 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X413 : PLift (boxOK 4 3 2 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X414 : PLift (boxOK 4 3 3 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X415 : PLift (boxOK 4 3 3 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X416 : PLift (boxOK 4 3 3 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X417 : PLift (boxOK 4 3 3 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X418 : PLift (boxOK 4 3 4 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X419 : PLift (boxOK 4 3 4 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X420 : PLift (boxOK 4 3 4 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X421 : PLift (boxOK 4 3 5 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X422 : PLift (boxOK 4 3 5 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X423 : PLift (boxOK 4 3 6 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X424 : PLift (boxOK 4 3 6 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X425 : PLift (boxOK 4 3 7 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X426 : PLift (boxOK 4 4 1 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X427 : PLift (boxOK 4 4 1 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X428 : PLift (boxOK 4 4 1 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X429 : PLift (boxOK 4 4 1 4 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X430 : PLift (boxOK 4 4 1 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X431 : PLift (boxOK 4 4 2 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X432 : PLift (boxOK 4 4 2 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X433 : PLift (boxOK 4 4 2 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X434 : PLift (boxOK 4 4 2 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X435 : PLift (boxOK 4 4 3 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X436 : PLift (boxOK 4 4 3 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X437 : PLift (boxOK 4 4 3 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X438 : PLift (boxOK 4 4 4 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X439 : PLift (boxOK 4 4 4 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X440 : PLift (boxOK 4 4 5 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X441 : PLift (boxOK 4 4 5 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X442 : PLift (boxOK 4 4 6 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X443 : PLift (boxOK 4 5 1 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X444 : PLift (boxOK 4 5 1 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X445 : PLift (boxOK 4 5 1 3 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X446 : PLift (boxOK 4 5 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X447 : PLift (boxOK 4 5 2 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X448 : PLift (boxOK 4 5 2 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X449 : PLift (boxOK 4 5 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X450 : PLift (boxOK 4 5 3 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X451 : PLift (boxOK 4 5 3 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X452 : PLift (boxOK 4 5 3 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X453 : PLift (boxOK 4 5 4 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X454 : PLift (boxOK 4 5 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X455 : PLift (boxOK 4 5 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X456 : PLift (boxOK 4 6 1 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X457 : PLift (boxOK 4 6 1 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X458 : PLift (boxOK 4 6 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X459 : PLift (boxOK 4 6 1 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X460 : PLift (boxOK 4 6 2 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X461 : PLift (boxOK 4 6 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X462 : PLift (boxOK 4 6 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X463 : PLift (boxOK 4 6 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X464 : PLift (boxOK 4 6 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X465 : PLift (boxOK 4 6 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X466 : PLift (boxOK 4 7 1 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X467 : PLift (boxOK 4 7 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X468 : PLift (boxOK 4 7 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X469 : PLift (boxOK 4 7 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X470 : PLift (boxOK 4 7 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X471 : PLift (boxOK 4 7 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X472 : PLift (boxOK 4 8 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X473 : PLift (boxOK 4 8 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X474 : PLift (boxOK 4 8 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X475 : PLift (boxOK 4 9 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X476 : PLift (boxOK 5 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X477 : PLift (boxOK 5 1 1 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X478 : PLift (boxOK 5 1 1 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X479 : PLift (boxOK 5 1 1 4 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X480 : PLift (boxOK 5 1 1 5 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X481 : PLift (boxOK 5 1 1 6 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X482 : PLift (boxOK 5 1 1 7 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X483 : PLift (boxOK 5 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X484 : PLift (boxOK 5 1 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X485 : PLift (boxOK 5 1 2 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X486 : PLift (boxOK 5 1 2 4 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X487 : PLift (boxOK 5 1 2 5 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X488 : PLift (boxOK 5 1 2 6 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X489 : PLift (boxOK 5 1 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X490 : PLift (boxOK 5 1 3 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X491 : PLift (boxOK 5 1 3 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X492 : PLift (boxOK 5 1 3 4 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X493 : PLift (boxOK 5 1 3 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X494 : PLift (boxOK 5 1 3 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X495 : PLift (boxOK 5 1 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X496 : PLift (boxOK 5 1 4 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X497 : PLift (boxOK 5 1 4 3 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X498 : PLift (boxOK 5 1 4 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X499 : PLift (boxOK 5 1 4 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X500 : PLift (boxOK 5 1 5 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X501 : PLift (boxOK 5 1 5 2 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X502 : PLift (boxOK 5 1 5 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X503 : PLift (boxOK 5 1 5 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X504 : PLift (boxOK 5 1 6 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X505 : PLift (boxOK 5 1 6 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X506 : PLift (boxOK 5 1 6 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X507 : PLift (boxOK 5 1 7 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X508 : PLift (boxOK 5 1 7 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X509 : PLift (boxOK 5 1 8 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X510 : PLift (boxOK 5 2 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X511 : PLift (boxOK 5 2 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X512 : PLift (boxOK 5 2 1 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X513 : PLift (boxOK 5 2 1 4 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X514 : PLift (boxOK 5 2 1 5 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X515 : PLift (boxOK 5 2 1 6 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X516 : PLift (boxOK 5 2 1 7 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X517 : PLift (boxOK 5 2 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X518 : PLift (boxOK 5 2 2 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X519 : PLift (boxOK 5 2 2 3 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X520 : PLift (boxOK 5 2 2 4 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X521 : PLift (boxOK 5 2 2 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X522 : PLift (boxOK 5 2 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X523 : PLift (boxOK 5 2 3 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X524 : PLift (boxOK 5 2 3 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X525 : PLift (boxOK 5 2 3 3 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X526 : PLift (boxOK 5 2 3 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X527 : PLift (boxOK 5 2 3 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X528 : PLift (boxOK 5 2 4 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X529 : PLift (boxOK 5 2 4 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X530 : PLift (boxOK 5 2 4 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X531 : PLift (boxOK 5 2 4 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X532 : PLift (boxOK 5 2 5 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X533 : PLift (boxOK 5 2 5 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X534 : PLift (boxOK 5 2 5 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X535 : PLift (boxOK 5 2 6 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X536 : PLift (boxOK 5 2 6 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X537 : PLift (boxOK 5 2 7 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X538 : PLift (boxOK 5 3 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X539 : PLift (boxOK 5 3 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X540 : PLift (boxOK 5 3 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X541 : PLift (boxOK 5 3 1 4 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X542 : PLift (boxOK 5 3 1 5 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X543 : PLift (boxOK 5 3 1 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X544 : PLift (boxOK 5 3 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X545 : PLift (boxOK 5 3 2 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X546 : PLift (boxOK 5 3 2 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X547 : PLift (boxOK 5 3 2 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X548 : PLift (boxOK 5 3 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X549 : PLift (boxOK 5 3 3 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X550 : PLift (boxOK 5 3 3 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X551 : PLift (boxOK 5 3 3 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X552 : PLift (boxOK 5 3 3 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X553 : PLift (boxOK 5 3 4 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X554 : PLift (boxOK 5 3 4 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X555 : PLift (boxOK 5 3 4 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X556 : PLift (boxOK 5 3 5 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X557 : PLift (boxOK 5 3 5 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X558 : PLift (boxOK 5 3 6 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X559 : PLift (boxOK 5 4 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X560 : PLift (boxOK 5 4 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X561 : PLift (boxOK 5 4 1 3 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X562 : PLift (boxOK 5 4 1 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X563 : PLift (boxOK 5 4 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X564 : PLift (boxOK 5 4 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X565 : PLift (boxOK 5 4 2 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X566 : PLift (boxOK 5 4 2 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X567 : PLift (boxOK 5 4 2 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X568 : PLift (boxOK 5 4 3 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X569 : PLift (boxOK 5 4 3 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X570 : PLift (boxOK 5 4 3 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X571 : PLift (boxOK 5 4 4 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X572 : PLift (boxOK 5 4 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X573 : PLift (boxOK 5 4 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X574 : PLift (boxOK 5 5 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X575 : PLift (boxOK 5 5 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X576 : PLift (boxOK 5 5 1 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X577 : PLift (boxOK 5 5 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X578 : PLift (boxOK 5 5 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X579 : PLift (boxOK 5 5 2 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X580 : PLift (boxOK 5 5 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X581 : PLift (boxOK 5 5 3 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X582 : PLift (boxOK 5 5 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X583 : PLift (boxOK 5 5 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X584 : PLift (boxOK 5 6 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X585 : PLift (boxOK 5 6 1 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X586 : PLift (boxOK 5 6 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X587 : PLift (boxOK 5 6 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X588 : PLift (boxOK 5 6 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X589 : PLift (boxOK 5 6 3 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X590 : PLift (boxOK 5 7 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X591 : PLift (boxOK 5 7 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X592 : PLift (boxOK 5 7 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X593 : PLift (boxOK 5 8 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X594 : PLift (boxOK 5 8 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X595 : PLift (boxOK 5 9 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X596 : PLift (boxOK 6 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def T318 : PLift (qloop (gBB 1) 2 99412 1765 23931070731 83431400640 41786680221 = true) := ⟨by decide +kernel⟩
private def S319 : PLift (segQ (gBB 1) 2 23931070731 83431400640 41786680221 222 1321 = true) := ⟨by decide +kernel⟩
private def S320 : PLift (segQ (gBB 1) 2 23931070731 83431400640 41786680221 96 1129 = true) := ⟨by decide +kernel⟩
private def S321 : PLift (segQ (gBB 1) 2 23931070731 83431400640 41786680221 96 937 = true) := ⟨by decide +kernel⟩
private def S322 : PLift (segQ (gBB 1) 2 23931070731 83431400640 41786680221 42 853 = true) := ⟨by decide +kernel⟩
private def S323 : PLift (segQ (gBB 1) 2 23931070731 83431400640 41786680221 33 787 = true) := ⟨by decide +kernel⟩
private def S324 : PLift (segQ (gBB 1) 2 23931070731 83431400640 41786680221 24 739 = true) := ⟨by decide +kernel⟩
private def S325 : PLift (segQ (gBB 1) 2 23931070731 83431400640 41786680221 75 589 = true) := ⟨by decide +kernel⟩
private lemma O326 : gBB 2 75 23931070731 83431400640 41786680221 = true :=
  gBB_succ (k := 1) (J := 589) (by decide +kernel) (qloop_seg (gBB 1) 2 23931070731 83431400640 41786680221 75 99925 589 S325.down (qloop_seg (gBB 1) 2 23931070731 83431400640 41786680221 24 99901 739 S324.down (qloop_seg (gBB 1) 2 23931070731 83431400640 41786680221 33 99868 787 S323.down (qloop_seg (gBB 1) 2 23931070731 83431400640 41786680221 42 99826 853 S322.down (qloop_seg (gBB 1) 2 23931070731 83431400640 41786680221 96 99730 937 S321.down (qloop_seg (gBB 1) 2 23931070731 83431400640 41786680221 96 99634 1129 S320.down (qloop_seg (gBB 1) 2 23931070731 83431400640 41786680221 222 99412 1321 S319.down T318.down)))))))

private def H327 : PLift ((gtest 6091619698080 3050427656133 || gBB 2 75 327822886 6091619698080 3050427656133) = true) := ⟨by decide +kernel⟩
private def H328 : PLift ((gtest 444689365411200 222681218897709 || gBB 2 75 4490724 444689365411200 222681218897709) = true) := ⟨by decide +kernel⟩
private def E329 : PLift (eloop (gBB 2) 3 73 1746968163393 1127451360 572420277 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T330 : PLift (qloop (gBB 1) 2 99634 1099 22113521055 90196108800 45221201883 = true) := ⟨by decide +kernel⟩
private def S331 : PLift (segQ (gBB 1) 2 22113521055 90196108800 45221201883 195 709 = true) := ⟨by decide +kernel⟩
private def S332 : PLift (segQ (gBB 1) 2 22113521055 90196108800 45221201883 93 523 = true) := ⟨by decide +kernel⟩
private def S333 : PLift (segQ (gBB 1) 2 22113521055 90196108800 45221201883 45 433 = true) := ⟨by decide +kernel⟩
private def S334 : PLift (segQ (gBB 1) 2 22113521055 90196108800 45221201883 33 367 = true) := ⟨by decide +kernel⟩
private lemma O335 : gBB 2 81 22113521055 90196108800 45221201883 = true :=
  gBB_succ (k := 1) (J := 367) (by decide +kernel) (qloop_seg (gBB 1) 2 22113521055 90196108800 45221201883 33 99967 367 S334.down (qloop_seg (gBB 1) 2 22113521055 90196108800 45221201883 45 99922 433 S333.down (qloop_seg (gBB 1) 2 22113521055 90196108800 45221201883 93 99829 523 S332.down (qloop_seg (gBB 1) 2 22113521055 90196108800 45221201883 195 99634 709 S331.down T330.down))))

private def H336 : PLift ((gtest 7126620046560 3572474948757 || gBB 2 81 279917988 7126620046560 3572474948757) = true) := ⟨by decide +kernel⟩
private def H337 : PLift ((gtest 563004111129600 282225520951803 || gBB 2 81 3543265 563004111129600 282225520951803) = true) := ⟨by decide +kernel⟩
private def E338 : PLift (eloop (gBB 2) 3 79 1746968163393 1127451360 572420277 97 38950081 39449441 = true) := ⟨by decide +kernel⟩
private def T339 : PLift (qloop (gBB 1) 2 99803 593 18009981065 110490233280 55524766869 = true) := ⟨by decide +kernel⟩
private def S340 : PLift (segQ (gBB 1) 2 18009981065 110490233280 55524766869 98 397 = true) := ⟨by decide +kernel⟩
private def S341 : PLift (segQ (gBB 1) 2 18009981065 110490233280 55524766869 99 199 = true) := ⟨by decide +kernel⟩
private lemma O342 : gBB 2 99 18009981065 110490233280 55524766869 = true :=
  gBB_succ (k := 1) (J := 199) (by decide +kernel) (qloop_seg (gBB 1) 2 18009981065 110490233280 55524766869 99 99901 199 S341.down (qloop_seg (gBB 1) 2 18009981065 110490233280 55524766869 98 99803 397 S340.down T339.down))

private def H343 : PLift ((gtest 10718680079520 5385902386293 || gBB 2 99 185669907 10718680079520 5385902386293) = true) := ⟨by decide +kernel⟩
private def H344 : PLift ((gtest 1039713095164800 522432531470421 || gBB 2 99 1914122 1039713095164800 522432531470421) = true) := ⟨by decide +kernel⟩
private def E345 : PLift (eloop (gBB 2) 3 97 1746968163393 1127451360 572420277 97 88529281 89451461 = true) := ⟨by decide +kernel⟩
private def T346 : PLift (qloop (gBB 2) 3 99903 259 1746968163393 1127451360 572420277 = true) := ⟨by decide +kernel⟩
private def S347 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 43 173 = true) := ⟨by decide +kernel⟩
private def S348 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 8 157 = true) := ⟨by decide +kernel⟩
private def S349 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 9 139 = true) := ⟨by decide +kernel⟩
private def S350 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 4 131 = true) := ⟨by decide +kernel⟩
private def S351 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 2 127 = true) := ⟨by decide +kernel⟩
private def S352 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 14 99 = true) := ⟨by decide +kernel⟩
private def S353 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 8 81 = true) := ⟨by decide +kernel⟩
private def S354 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 2 75 = true) := ⟨by decide +kernel⟩
private def S355 : PLift (segQ (gBB 2) 3 1746968163393 1127451360 572420277 4 65 = true) := ⟨by decide +kernel⟩
private lemma O356 : gBB 3 21 1746968163393 1127451360 572420277 = true :=
  gBB_succ (k := 2) (J := 65) (by decide +kernel) (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 4 99996 65 S355.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 1 99995 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 83431400640 41786680221) O326) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 98) (pw := 5329) (s := 5403) H327.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 97) (pw := 389017) (s := 394420) H328.down E329.down)))) (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 2 99993 75 S354.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 1 99992 79 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (q := 79) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 90196108800 45221201883) O335) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 98) (pw := 6241) (s := 6321) H336.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 97) (pw := 493039) (s := 499360) H337.down E338.down)))) (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 8 99984 81 S353.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 1 99983 97 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (q := 97) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 99) (pw := 97) (s := 98) (rec_ok (a := gtest 110490233280 55524766869) O342) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 98) (pw := 9409) (s := 9507) H343.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 1746968163393) (num := 1127451360) (den := 572420277) (n := 97) (pw := 912673) (s := 922180) H344.down E345.down)))) (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 14 99969 99 S352.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 2 99967 127 S351.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 4 99963 131 S350.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 9 99954 139 S349.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 8 99946 157 S348.down (qloop_seg (gBB 2) 3 1746968163393 1127451360 572420277 43 99903 173 S347.down T346.down))))))))))))

private def C357 : PLift (caseOK 6 1 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def C358 : PLift (caseOK 6 1 1 2 19 3 = true) := ⟨by decide +kernel⟩
private def C359 : PLift (caseOK 6 1 1 2 19 4 = true) := ⟨by decide +kernel⟩
private def C360 : PLift (caseOK 6 1 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def C361 : PLift (caseOK 6 1 1 2 19 6 = true) := ⟨by decide +kernel⟩
private def C362 : PLift (caseOK 6 1 1 2 19 7 = true) := ⟨by decide +kernel⟩
private def C363 : PLift (caseOK 6 1 1 2 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH364 : qsR 6 1 1 2 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 1 1 2 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O356)
    · exact C357.down
    · exact C358.down
    · exact C359.down
    · exact C360.down
    · exact C361.down
    · exact C362.down
    · exact C363.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 6 1 1 2 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS365 : PLift (qsR 6 1 1 2 21 1 = true) := ⟨by decide +kernel⟩
private def C366 : PLift (caseOK 6 1 1 2 23 1 = true) := ⟨by decide +kernel⟩
private def T367 : PLift (qloop (gBB 2) 3 99933 179 62745548401 31174030104 15937385607 = true) := ⟨by decide +kernel⟩
private def S368 : PLift (segQ (gBB 2) 3 62745548401 31174030104 15937385607 53 73 = true) := ⟨by decide +kernel⟩
private def S369 : PLift (segQ (gBB 2) 3 62745548401 31174030104 15937385607 14 45 = true) := ⟨by decide +kernel⟩
private lemma O370 : gBB 3 25 62745548401 31174030104 15937385607 = true :=
  gBB_succ (k := 2) (J := 45) (by decide +kernel) (qloop_seg (gBB 2) 3 62745548401 31174030104 15937385607 14 99986 45 S369.down (qloop_seg (gBB 2) 3 62745548401 31174030104 15937385607 53 99933 73 S368.down T367.down))

private def C371 : PLift (caseOK 6 1 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C372 : PLift (caseOK 6 1 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C373 : PLift (caseOK 6 1 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C374 : PLift (caseOK 6 1 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C375 : PLift (caseOK 6 1 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C376 : PLift (caseOK 6 1 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH377 : qsR 6 1 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 1 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C366.down
    · exact (caseOK_of (q := 23) (e := 2) O370)
    · exact C371.down
    · exact C372.down
    · exact C373.down
    · exact C374.down
    · exact C375.down
    · exact C376.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 1 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS378 : PLift (qsR 6 1 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T379 : PLift (qloop (gBB 1) 2 99878 367 28938443857 68549042688 34556108301 = true) := ⟨by decide +kernel⟩
private def S380 : PLift (segQ (gBB 1) 2 28938443857 68549042688 34556108301 64 239 = true) := ⟨by decide +kernel⟩
private def S381 : PLift (segQ (gBB 1) 2 28938443857 68549042688 34556108301 58 123 = true) := ⟨by decide +kernel⟩
private lemma O382 : gBB 2 39 28938443857 68549042688 34556108301 = true :=
  gBB_succ (k := 1) (J := 123) (by decide +kernel) (qloop_seg (gBB 1) 2 28938443857 68549042688 34556108301 58 99942 123 S381.down (qloop_seg (gBB 1) 2 28938443857 68549042688 34556108301 64 99878 239 S380.down T379.down))

private def H383 : PLift ((gtest 2538118501632 1278576007137 || gBB 2 39 782120104 2538118501632 1278576007137) = true) := ⟨by decide +kernel⟩
private def H384 : PLift ((gtest 93912188482560 47307312264069 || gBB 2 39 21138381 93912188482560 47307312264069) = true) := ⟨by decide +kernel⟩
private def H385 : PLift ((gtest 3474752777776896 1750370553770553 || gBB 2 39 571307 3474752777776896 1750370553770553) = true) := ⟨by decide +kernel⟩
private def E386 : PLift (eloop (gBB 2) 3 37 1070722422725 1803922176 933948873 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def T387 : PLift (qloop (gBB 2) 3 99960 113 1070722422725 1803922176 933948873 = true) := ⟨by decide +kernel⟩
private def S388 : PLift (segQ (gBB 2) 3 1070722422725 1803922176 933948873 17 79 = true) := ⟨by decide +kernel⟩
private def S389 : PLift (segQ (gBB 2) 3 1070722422725 1803922176 933948873 20 39 = true) := ⟨by decide +kernel⟩
private def S390 : PLift (segQ (gBB 2) 3 1070722422725 1803922176 933948873 2 33 = true) := ⟨by decide +kernel⟩
private lemma O391 : gBB 3 33 1070722422725 1803922176 933948873 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 1070722422725 1803922176 933948873 2 99998 33 S390.down (qloop_seg (gBB 2) 3 1070722422725 1803922176 933948873 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1070722422725) (num := 1803922176) (den := 933948873) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1070722422725) (num := 1803922176) (den := 933948873) (n := 99) (pw := 37) (s := 38) (rec_ok (a := gtest 68549042688 34556108301) O382) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1070722422725) (num := 1803922176) (den := 933948873) (n := 98) (pw := 1369) (s := 1407) H383.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1070722422725) (num := 1803922176) (den := 933948873) (n := 97) (pw := 50653) (s := 52060) H384.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 1070722422725) (num := 1803922176) (den := 933948873) (n := 96) (pw := 1874161) (s := 1926221) H385.down E386.down))))) (qloop_seg (gBB 2) 3 1070722422725 1803922176 933948873 20 99977 39 S389.down (qloop_seg (gBB 2) 3 1070722422725 1803922176 933948873 17 99960 79 S388.down T387.down))))

private def C392 : PLift (caseOK 6 1 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C393 : PLift (caseOK 6 1 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C394 : PLift (caseOK 6 1 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C395 : PLift (caseOK 6 1 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C396 : PLift (caseOK 6 1 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C397 : PLift (caseOK 6 1 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C398 : PLift (caseOK 6 1 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH399 : qsR 6 1 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 1 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O391)
    · exact C392.down
    · exact C393.down
    · exact C394.down
    · exact C395.down
    · exact C396.down
    · exact C397.down
    · exact C398.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 6 1 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS400 : PLift (qsR 6 1 1 2 33 20 = true) := ⟨by decide +kernel⟩
private def X597 : PLift (boxOK 6 1 1 2 = true) := ⟨box_of (qs_cutA 27 (qs_split 19 1 26 QH364 (qs_split 21 1 25 QS365.down (qs_split 23 1 24 QH377 (qs_split 25 3 21 QS378.down (qs_split 31 1 20 QH399 QS400.down))))) (by decide +kernel))⟩

private def X598 : PLift (boxOK 6 1 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def QS402 : PLift (qsR 6 1 1 4 19 6 = true) := ⟨by decide +kernel⟩
private def QS403 : PLift (qsR 6 1 1 4 31 21 = true) := ⟨by decide +kernel⟩
private def X599 : PLift (boxOK 6 1 1 4 = true) := ⟨box_of (qs_cutA 27 (qs_split 19 6 21 QS402.down QS403.down) (by decide +kernel))⟩

private def X600 : PLift (boxOK 6 1 1 5 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X601 : PLift (boxOK 6 1 1 6 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X602 : PLift (boxOK 6 1 1 7 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X603 : PLift (boxOK 6 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X604 : PLift (boxOK 6 1 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X605 : PLift (boxOK 6 1 2 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X606 : PLift (boxOK 6 1 2 4 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X607 : PLift (boxOK 6 1 2 5 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X608 : PLift (boxOK 6 1 2 6 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X609 : PLift (boxOK 6 1 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X610 : PLift (boxOK 6 1 3 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X611 : PLift (boxOK 6 1 3 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X612 : PLift (boxOK 6 1 3 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X613 : PLift (boxOK 6 1 3 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X614 : PLift (boxOK 6 1 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X615 : PLift (boxOK 6 1 4 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X616 : PLift (boxOK 6 1 4 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X617 : PLift (boxOK 6 1 4 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X618 : PLift (boxOK 6 1 5 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X619 : PLift (boxOK 6 1 5 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X620 : PLift (boxOK 6 1 5 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X621 : PLift (boxOK 6 1 6 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X622 : PLift (boxOK 6 1 6 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X623 : PLift (boxOK 6 1 7 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X624 : PLift (boxOK 6 1 7 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X625 : PLift (boxOK 6 1 8 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X626 : PLift (boxOK 6 2 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def QS405 : PLift (qsR 6 2 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def T406 : PLift (qloop (gBB 1) 2 99654 1039 1797195035 1109637628512 556422636627 = true) := ⟨by decide +kernel⟩
private def S407 : PLift (segQ (gBB 1) 2 1797195035 1109637628512 556422636627 204 631 = true) := ⟨by decide +kernel⟩
private def S408 : PLift (segQ (gBB 1) 2 1797195035 1109637628512 556422636627 142 347 = true) := ⟨by decide +kernel⟩
private lemma O409 : gBB 2 75 1797195035 1109637628512 556422636627 = true :=
  gBB_succ (k := 1) (J := 347) (by decide +kernel) (qloop_seg (gBB 1) 2 1797195035 1109637628512 556422636627 142 99858 347 S408.down (qloop_seg (gBB 1) 2 1797195035 1109637628512 556422636627 204 99654 631 S407.down T406.down))

private def H410 : PLift ((gtest 81018541984464 40618852473771 || gBB 2 75 24619110 81018541984464 40618852473771) = true) := ⟨by decide +kernel⟩
private def E411 : PLift (eloop (gBB 2) 3 73 131195237567 14995103088 7622227899 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T412 : PLift (qloop (gBB 1) 2 99745 767 1660699209 1199608247040 602156004021 = true) := ⟨by decide +kernel⟩
private def S413 : PLift (segQ (gBB 1) 2 1660699209 1199608247040 602156004021 113 541 = true) := ⟨by decide +kernel⟩
private def S414 : PLift (segQ (gBB 1) 2 1660699209 1199608247040 602156004021 142 257 = true) := ⟨by decide +kernel⟩
private lemma O415 : gBB 2 81 1660699209 1199608247040 602156004021 = true :=
  gBB_succ (k := 1) (J := 257) (by decide +kernel) (qloop_seg (gBB 1) 2 1660699209 1199608247040 602156004021 142 99858 257 S414.down (qloop_seg (gBB 1) 2 1660699209 1199608247040 602156004021 113 99745 541 S413.down T412.down))

private def H416 : PLift ((gtest 94784046619248 47570324317659 || gBB 2 81 21021508 94784046619248 47570324317659) = true) := ⟨by decide +kernel⟩
private def E417 : PLift (eloop (gBB 2) 3 79 131195237567 14995103088 7622227899 98 493039 499360 = true) := ⟨by decide +kernel⟩
private def T418 : PLift (qloop (gBB 2) 3 99910 241 131195237567 14995103088 7622227899 = true) := ⟨by decide +kernel⟩
private def S419 : PLift (segQ (gBB 2) 3 131195237567 14995103088 7622227899 51 139 = true) := ⟨by decide +kernel⟩
private def S420 : PLift (segQ (gBB 2) 3 131195237567 14995103088 7622227899 29 81 = true) := ⟨by decide +kernel⟩
private def S421 : PLift (segQ (gBB 2) 3 131195237567 14995103088 7622227899 2 75 = true) := ⟨by decide +kernel⟩
private def S422 : PLift (segQ (gBB 2) 3 131195237567 14995103088 7622227899 6 61 = true) := ⟨by decide +kernel⟩
private lemma O423 : gBB 3 25 131195237567 14995103088 7622227899 = true :=
  gBB_succ (k := 2) (J := 61) (by decide +kernel) (qloop_seg (gBB 2) 3 131195237567 14995103088 7622227899 6 99994 61 S422.down (qloop_seg (gBB 2) 3 131195237567 14995103088 7622227899 1 99993 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 131195237567) (num := 14995103088) (den := 7622227899) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 131195237567) (num := 14995103088) (den := 7622227899) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 1109637628512 556422636627) O409) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 131195237567) (num := 14995103088) (den := 7622227899) (n := 98) (pw := 5329) (s := 5403) H410.down E411.down))) (qloop_seg (gBB 2) 3 131195237567 14995103088 7622227899 2 99991 75 S421.down (qloop_seg (gBB 2) 3 131195237567 14995103088 7622227899 1 99990 79 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 131195237567) (num := 14995103088) (den := 7622227899) (q := 79) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 131195237567) (num := 14995103088) (den := 7622227899) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 1199608247040 602156004021) O415) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 131195237567) (num := 14995103088) (den := 7622227899) (n := 98) (pw := 6241) (s := 6321) H416.down E417.down))) (qloop_seg (gBB 2) 3 131195237567 14995103088 7622227899 29 99961 81 S420.down (qloop_seg (gBB 2) 3 131195237567 14995103088 7622227899 51 99910 139 S419.down T418.down))))))

private def T424 : PLift (qloop (gBB 2) 3 99899 271 5704140763 345512166986 175311241677 = true) := ⟨by decide +kernel⟩
private def S425 : PLift (segQ (gBB 2) 3 5704140763 345512166986 175311241677 52 167 = true) := ⟨by decide +kernel⟩
private def S426 : PLift (segQ (gBB 2) 3 5704140763 345512166986 175311241677 49 69 = true) := ⟨by decide +kernel⟩
private lemma O427 : gBB 3 25 5704140763 345512166986 175311241677 = true :=
  gBB_succ (k := 2) (J := 69) (by decide +kernel) (qloop_seg (gBB 2) 3 5704140763 345512166986 175311241677 49 99951 69 S426.down (qloop_seg (gBB 2) 3 5704140763 345512166986 175311241677 52 99899 167 S425.down T424.down))

private def C428 : PLift (caseOK 6 2 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C429 : PLift (caseOK 6 2 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C430 : PLift (caseOK 6 2 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C431 : PLift (caseOK 6 2 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C432 : PLift (caseOK 6 2 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C433 : PLift (caseOK 6 2 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH434 : qsR 6 2 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 2 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O423)
    · exact (caseOK_of (q := 23) (e := 2) O427)
    · exact C428.down
    · exact C429.down
    · exact C430.down
    · exact C431.down
    · exact C432.down
    · exact C433.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 6 2 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS435 : PLift (qsR 6 2 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T436 : PLift (qloop (gBB 1) 2 99689 935 2374107367 839725772928 421210941723 = true) := ⟨by decide +kernel⟩
private def S437 : PLift (segQ (gBB 1) 2 2374107367 839725772928 421210941723 167 601 = true) := ⟨by decide +kernel⟩
private def S438 : PLift (segQ (gBB 1) 2 2374107367 839725772928 421210941723 144 313 = true) := ⟨by decide +kernel⟩
private lemma O439 : gBB 2 43 2374107367 839725772928 421210941723 = true :=
  gBB_succ (k := 1) (J := 313) (by decide +kernel) (qloop_seg (gBB 1) 2 2374107367 839725772928 421210941723 144 99856 313 S438.down (qloop_seg (gBB 1) 2 2374107367 839725772928 421210941723 167 99689 601 S437.down T436.down))

private def H440 : PLift ((gtest 34448750160832 17269648610643 || gBB 2 43 57905057 34448750160832 17269648610643) = true) := ⟨by decide +kernel⟩
private def H441 : PLift ((gtest 1412418750064896 708055593036363 || gBB 2 43 1412318 1412418750064896 708055593036363) = true) := ⟨by decide +kernel⟩
private def E442 : PLift (eloop (gBB 2) 3 41 97338402065 19993470784 10273437603 97 2825761 2896405 = true) := ⟨by decide +kernel⟩
private def T443 : PLift (qloop (gBB 2) 3 99946 145 97338402065 19993470784 10273437603 = true) := ⟨by decide +kernel⟩
private def S444 : PLift (segQ (gBB 2) 3 97338402065 19993470784 10273437603 24 97 = true) := ⟨by decide +kernel⟩
private def S445 : PLift (segQ (gBB 2) 3 97338402065 19993470784 10273437603 9 79 = true) := ⟨by decide +kernel⟩
private def S446 : PLift (segQ (gBB 2) 3 97338402065 19993470784 10273437603 3 73 = true) := ⟨by decide +kernel⟩
private def S447 : PLift (segQ (gBB 2) 3 97338402065 19993470784 10273437603 7 59 = true) := ⟨by decide +kernel⟩
private def S448 : PLift (segQ (gBB 2) 3 97338402065 19993470784 10273437603 8 43 = true) := ⟨by decide +kernel⟩
private def S449 : PLift (segQ (gBB 2) 3 97338402065 19993470784 10273437603 2 37 = true) := ⟨by decide +kernel⟩
private lemma O450 : gBB 3 33 97338402065 19993470784 10273437603 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 97338402065 19993470784 10273437603 2 99998 37 S449.down (qloop_seg (gBB 2) 3 97338402065 19993470784 10273437603 1 99997 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 97338402065) (num := 19993470784) (den := 10273437603) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 97338402065) (num := 19993470784) (den := 10273437603) (n := 99) (pw := 41) (s := 42) (rec_ok (a := gtest 839725772928 421210941723) O439) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 97338402065) (num := 19993470784) (den := 10273437603) (n := 98) (pw := 1681) (s := 1723) H440.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 97338402065) (num := 19993470784) (den := 10273437603) (n := 97) (pw := 68921) (s := 70644) H441.down E442.down)))) (qloop_seg (gBB 2) 3 97338402065 19993470784 10273437603 8 99989 43 S448.down (qloop_seg (gBB 2) 3 97338402065 19993470784 10273437603 7 99982 59 S447.down (qloop_seg (gBB 2) 3 97338402065 19993470784 10273437603 3 99979 73 S446.down (qloop_seg (gBB 2) 3 97338402065 19993470784 10273437603 9 99970 79 S445.down (qloop_seg (gBB 2) 3 97338402065 19993470784 10273437603 24 99946 97 S444.down T443.down)))))))

private def C451 : PLift (caseOK 6 2 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C452 : PLift (caseOK 6 2 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C453 : PLift (caseOK 6 2 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C454 : PLift (caseOK 6 2 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C455 : PLift (caseOK 6 2 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C456 : PLift (caseOK 6 2 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C457 : PLift (caseOK 6 2 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH458 : qsR 6 2 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 2 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O450)
    · exact C451.down
    · exact C452.down
    · exact C453.down
    · exact C454.down
    · exact C455.down
    · exact C456.down
    · exact C457.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 6 2 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS459 : PLift (qsR 6 2 1 2 33 4 = true) := ⟨by decide +kernel⟩
private def C460 : PLift (caseOK 6 2 1 2 41 1 = true) := ⟨by decide +kernel⟩
private def C461 : PLift (caseOK 6 2 1 2 41 2 = true) := ⟨by decide +kernel⟩
private def C462 : PLift (caseOK 6 2 1 2 41 3 = true) := ⟨by decide +kernel⟩
private def C463 : PLift (caseOK 6 2 1 2 41 4 = true) := ⟨by decide +kernel⟩
private def C464 : PLift (caseOK 6 2 1 2 41 5 = true) := ⟨by decide +kernel⟩
private def C465 : PLift (caseOK 6 2 1 2 41 6 = true) := ⟨by decide +kernel⟩
private def C466 : PLift (caseOK 6 2 1 2 41 7 = true) := ⟨by decide +kernel⟩
private def C467 : PLift (caseOK 6 2 1 2 41 8 = true) := ⟨by decide +kernel⟩
private lemma QH468 : qsR 6 2 1 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 6 2 1 2 41 e = true := by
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
  show (smallDiv 41 || (List.range' 1 8).all (fun e => caseOK 6 2 1 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS469 : PLift (qsR 6 2 1 2 43 20 = true) := ⟨by decide +kernel⟩
private def X627 : PLift (boxOK 6 2 1 2 = true) := ⟨box_of (qs_cutA 32 (qs_split 19 2 30 QS405.down (qs_split 23 1 29 QH434 (qs_split 25 3 26 QS435.down (qs_split 31 1 25 QH458 (qs_split 33 4 21 QS459.down (qs_split 41 1 20 QH468 QS469.down)))))) (by decide +kernel))⟩

private def X628 : PLift (boxOK 6 2 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X629 : PLift (boxOK 6 2 1 4 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X630 : PLift (boxOK 6 2 1 5 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X631 : PLift (boxOK 6 2 1 6 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X632 : PLift (boxOK 6 2 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def QS471 : PLift (qsR 6 2 2 2 19 32 = true) := ⟨by decide +kernel⟩
private def QS472 : PLift (qsR 6 2 2 2 83 4 = true) := ⟨by decide +kernel⟩
private def X633 : PLift (boxOK 6 2 2 2 = true) := ⟨box_of (qs_cutA 36 (qs_split 19 32 4 QS471.down QS472.down) (by decide +kernel))⟩

private def X634 : PLift (boxOK 6 2 2 3 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X635 : PLift (boxOK 6 2 2 4 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X636 : PLift (boxOK 6 2 2 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X637 : PLift (boxOK 6 2 3 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X638 : PLift (boxOK 6 2 3 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X639 : PLift (boxOK 6 2 3 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X640 : PLift (boxOK 6 2 3 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X641 : PLift (boxOK 6 2 4 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X642 : PLift (boxOK 6 2 4 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X643 : PLift (boxOK 6 2 4 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X644 : PLift (boxOK 6 2 5 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X645 : PLift (boxOK 6 2 5 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X646 : PLift (boxOK 6 2 5 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X647 : PLift (boxOK 6 2 6 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X648 : PLift (boxOK 6 2 6 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X649 : PLift (boxOK 6 2 7 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X650 : PLift (boxOK 6 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X651 : PLift (boxOK 6 3 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X652 : PLift (boxOK 6 3 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X653 : PLift (boxOK 6 3 1 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X654 : PLift (boxOK 6 3 1 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X655 : PLift (boxOK 6 3 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X656 : PLift (boxOK 6 3 2 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X657 : PLift (boxOK 6 3 2 3 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X658 : PLift (boxOK 6 3 2 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X659 : PLift (boxOK 6 3 3 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X660 : PLift (boxOK 6 3 3 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X661 : PLift (boxOK 6 3 3 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X662 : PLift (boxOK 6 3 4 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X663 : PLift (boxOK 6 3 4 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X664 : PLift (boxOK 6 3 4 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X665 : PLift (boxOK 6 3 5 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X666 : PLift (boxOK 6 3 5 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X667 : PLift (boxOK 6 3 6 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X668 : PLift (boxOK 6 4 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X669 : PLift (boxOK 6 4 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X670 : PLift (boxOK 6 4 1 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X671 : PLift (boxOK 6 4 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X672 : PLift (boxOK 6 4 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X673 : PLift (boxOK 6 4 2 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X674 : PLift (boxOK 6 4 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X675 : PLift (boxOK 6 4 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X676 : PLift (boxOK 6 4 3 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X677 : PLift (boxOK 6 4 3 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X678 : PLift (boxOK 6 4 3 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X679 : PLift (boxOK 6 4 4 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X680 : PLift (boxOK 6 4 4 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X681 : PLift (boxOK 6 4 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X682 : PLift (boxOK 6 5 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X683 : PLift (boxOK 6 5 1 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X684 : PLift (boxOK 6 5 1 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X685 : PLift (boxOK 6 5 1 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X686 : PLift (boxOK 6 5 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X687 : PLift (boxOK 6 5 2 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X688 : PLift (boxOK 6 5 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X689 : PLift (boxOK 6 5 3 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X690 : PLift (boxOK 6 5 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X691 : PLift (boxOK 6 5 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X692 : PLift (boxOK 6 6 1 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X693 : PLift (boxOK 6 6 1 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X694 : PLift (boxOK 6 6 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X695 : PLift (boxOK 6 6 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X696 : PLift (boxOK 6 6 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X697 : PLift (boxOK 6 6 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X698 : PLift (boxOK 6 7 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X699 : PLift (boxOK 6 7 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X700 : PLift (boxOK 6 7 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X701 : PLift (boxOK 6 8 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X702 : PLift (boxOK 7 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def T474 : PLift (qloop (gBB 1) 2 99359 1999 7977023577 250370534400 125360040663 = true) := ⟨by decide +kernel⟩
private def S475 : PLift (segQ (gBB 1) 2 7977023577 250370534400 125360040663 66 1867 = true) := ⟨by decide +kernel⟩
private def S476 : PLift (segQ (gBB 1) 2 7977023577 250370534400 125360040663 192 1483 = true) := ⟨by decide +kernel⟩
private def S477 : PLift (segQ (gBB 1) 2 7977023577 250370534400 125360040663 102 1279 = true) := ⟨by decide +kernel⟩
private def S478 : PLift (segQ (gBB 1) 2 7977023577 250370534400 125360040663 281 717 = true) := ⟨by decide +kernel⟩
private lemma O479 : gBB 2 75 7977023577 250370534400 125360040663 = true :=
  gBB_succ (k := 1) (J := 717) (by decide +kernel) (qloop_seg (gBB 1) 2 7977023577 250370534400 125360040663 281 99719 717 S478.down (qloop_seg (gBB 1) 2 7977023577 250370534400 125360040663 102 99617 1279 S477.down (qloop_seg (gBB 1) 2 7977023577 250370534400 125360040663 192 99425 1483 S476.down (qloop_seg (gBB 1) 2 7977023577 250370534400 125360040663 66 99359 1867 S475.down T474.down))))

private def H480 : PLift ((gtest 18280432396800 9151282968399 || gBB 2 75 109274295 18280432396800 9151282968399) = true) := ⟨by decide +kernel⟩
private def H481 : PLift ((gtest 1334474948352000 668043656693127 || gBB 2 75 1496908 1334474948352000 668043656693127) = true) := ⟨by decide +kernel⟩
private def E482 : PLift (eloop (gBB 2) 3 73 582322721131 3383385600 1717260831 97 28398241 28792661 = true) := ⟨by decide +kernel⟩
private def T483 : PLift (qloop (gBB 1) 2 99587 1239 7371173685 270670848000 135663605649 = true) := ⟨by decide +kernel⟩
private def S484 : PLift (segQ (gBB 1) 2 7371173685 270670848000 135663605649 121 997 = true) := ⟨by decide +kernel⟩
private def S485 : PLift (segQ (gBB 1) 2 7371173685 270670848000 135663605649 123 751 = true) := ⟨by decide +kernel⟩
private def S486 : PLift (segQ (gBB 1) 2 7371173685 270670848000 135663605649 69 613 = true) := ⟨by decide +kernel⟩
private def S487 : PLift (segQ (gBB 1) 2 7371173685 270670848000 135663605649 100 413 = true) := ⟨by decide +kernel⟩
private lemma O488 : gBB 2 81 7371173685 270670848000 135663605649 = true :=
  gBB_succ (k := 1) (J := 413) (by decide +kernel) (qloop_seg (gBB 1) 2 7371173685 270670848000 135663605649 100 99900 413 S487.down (qloop_seg (gBB 1) 2 7371173685 270670848000 135663605649 69 99831 613 S486.down (qloop_seg (gBB 1) 2 7371173685 270670848000 135663605649 123 99708 751 S485.down (qloop_seg (gBB 1) 2 7371173685 270670848000 135663605649 121 99587 997 S484.down T483.down))))

private def H489 : PLift ((gtest 21386380377600 10717424846271 || gBB 2 81 93305996 21386380377600 10717424846271) = true) := ⟨by decide +kernel⟩
private def H490 : PLift ((gtest 1689527433216000 846676562855409 || gBB 2 81 1181088 1689527433216000 846676562855409) = true) := ⟨by decide +kernel⟩
private def E491 : PLift (eloop (gBB 2) 3 79 582322721131 3383385600 1717260831 97 38950081 39449441 = true) := ⟨by decide +kernel⟩
private def T492 : PLift (qloop (gBB 1) 2 99790 631 6003327021 331571788800 166574300607 = true) := ⟨by decide +kernel⟩
private def S493 : PLift (segQ (gBB 1) 2 6003327021 331571788800 166574300607 99 433 = true) := ⟨by decide +kernel⟩
private def S494 : PLift (segQ (gBB 1) 2 6003327021 331571788800 166574300607 111 211 = true) := ⟨by decide +kernel⟩
private lemma O495 : gBB 2 99 6003327021 331571788800 166574300607 = true :=
  gBB_succ (k := 1) (J := 211) (by decide +kernel) (qloop_seg (gBB 1) 2 6003327021 331571788800 166574300607 111 99889 211 S494.down (qloop_seg (gBB 1) 2 6003327021 331571788800 166574300607 99 99790 433 S493.down T492.down))

private def H496 : PLift ((gtest 32165846899200 16157707158879 || gBB 2 99 61889969 32165846899200 16157707158879) = true) := ⟨by decide +kernel⟩
private def E497 : PLift (eloop (gBB 2) 3 97 582322721131 3383385600 1717260831 98 912673 922180 = true) := ⟨by decide +kernel⟩
private def T498 : PLift (qloop (gBB 2) 3 99901 265 582322721131 3383385600 1717260831 = true) := ⟨by decide +kernel⟩
private def S499 : PLift (segQ (gBB 2) 3 582322721131 3383385600 1717260831 43 179 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 2) 3 582322721131 3383385600 1717260831 20 139 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 2) 3 582322721131 3383385600 1717260831 20 99 = true) := ⟨by decide +kernel⟩
private def S502 : PLift (segQ (gBB 2) 3 582322721131 3383385600 1717260831 8 81 = true) := ⟨by decide +kernel⟩
private def S503 : PLift (segQ (gBB 2) 3 582322721131 3383385600 1717260831 2 75 = true) := ⟨by decide +kernel⟩
private def S504 : PLift (segQ (gBB 2) 3 582322721131 3383385600 1717260831 3 67 = true) := ⟨by decide +kernel⟩
private lemma O505 : gBB 3 21 582322721131 3383385600 1717260831 = true :=
  gBB_succ (k := 2) (J := 67) (by decide +kernel) (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 3 99997 67 S504.down (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 1 99996 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 250370534400 125360040663) O479) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 98) (pw := 5329) (s := 5403) H480.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 97) (pw := 389017) (s := 394420) H481.down E482.down)))) (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 2 99994 75 S503.down (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 1 99993 79 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (q := 79) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 270670848000 135663605649) O488) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 98) (pw := 6241) (s := 6321) H489.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 79) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 97) (pw := 493039) (s := 499360) H490.down E491.down)))) (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 8 99985 81 S502.down (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 1 99984 97 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (q := 97) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 99) (pw := 97) (s := 98) (rec_ok (a := gtest 331571788800 166574300607) O495) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 582322721131) (num := 3383385600) (den := 1717260831) (n := 98) (pw := 9409) (s := 9507) H496.down E497.down))) (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 20 99964 99 S501.down (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 20 99944 139 S500.down (qloop_seg (gBB 2) 3 582322721131 3383385600 1717260831 43 99901 179 S499.down T498.down)))))))))

private def C506 : PLift (caseOK 7 1 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def C507 : PLift (caseOK 7 1 1 2 19 3 = true) := ⟨by decide +kernel⟩
private def C508 : PLift (caseOK 7 1 1 2 19 4 = true) := ⟨by decide +kernel⟩
private def C509 : PLift (caseOK 7 1 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def C510 : PLift (caseOK 7 1 1 2 19 6 = true) := ⟨by decide +kernel⟩
private def C511 : PLift (caseOK 7 1 1 2 19 7 = true) := ⟨by decide +kernel⟩
private def C512 : PLift (caseOK 7 1 1 2 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH513 : qsR 7 1 1 2 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 1 2 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O505)
    · exact C506.down
    · exact C507.down
    · exact C508.down
    · exact C509.down
    · exact C510.down
    · exact C511.down
    · exact C512.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 7 1 1 2 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS514 : PLift (qsR 7 1 1 2 21 1 = true) := ⟨by decide +kernel⟩
private def C515 : PLift (caseOK 7 1 1 2 23 1 = true) := ⟨by decide +kernel⟩
private def T516 : PLift (qloop (gBB 2) 3 99933 181 20915182800 93550611840 47812156821 = true) := ⟨by decide +kernel⟩
private def S517 : PLift (segQ (gBB 2) 3 20915182800 93550611840 47812156821 42 97 = true) := ⟨by decide +kernel⟩
private def S518 : PLift (segQ (gBB 2) 3 20915182800 93550611840 47812156821 25 47 = true) := ⟨by decide +kernel⟩
private lemma O519 : gBB 3 25 20915182800 93550611840 47812156821 = true :=
  gBB_succ (k := 2) (J := 47) (by decide +kernel) (qloop_seg (gBB 2) 3 20915182800 93550611840 47812156821 25 99975 47 S518.down (qloop_seg (gBB 2) 3 20915182800 93550611840 47812156821 42 99933 97 S517.down T516.down))

private def C520 : PLift (caseOK 7 1 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C521 : PLift (caseOK 7 1 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C522 : PLift (caseOK 7 1 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C523 : PLift (caseOK 7 1 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C524 : PLift (caseOK 7 1 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C525 : PLift (caseOK 7 1 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH526 : qsR 7 1 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C515.down
    · exact (caseOK_of (q := 23) (e := 2) O519)
    · exact C520.down
    · exact C521.down
    · exact C522.down
    · exact C523.down
    · exact C524.down
    · exact C525.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 1 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS527 : PLift (qsR 7 1 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T528 : PLift (qloop (gBB 2) 3 99959 115 356907474241 5413416960 2801846619 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 2) 3 356907474241 5413416960 2801846619 31 53 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 2) 3 356907474241 5413416960 2801846619 10 33 = true) := ⟨by decide +kernel⟩
private lemma O531 : gBB 3 33 356907474241 5413416960 2801846619 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 356907474241 5413416960 2801846619 10 99990 33 S530.down (qloop_seg (gBB 2) 3 356907474241 5413416960 2801846619 31 99959 53 S529.down T528.down))

private def C532 : PLift (caseOK 7 1 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C533 : PLift (caseOK 7 1 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C534 : PLift (caseOK 7 1 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C535 : PLift (caseOK 7 1 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C536 : PLift (caseOK 7 1 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C537 : PLift (caseOK 7 1 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C538 : PLift (caseOK 7 1 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH539 : qsR 7 1 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 1 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O531)
    · exact C532.down
    · exact C533.down
    · exact C534.down
    · exact C535.down
    · exact C536.down
    · exact C537.down
    · exact C538.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 7 1 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS540 : PLift (qsR 7 1 1 2 33 20 = true) := ⟨by decide +kernel⟩
private def X703 : PLift (boxOK 7 1 1 2 = true) := ⟨box_of (qs_cutA 27 (qs_split 19 1 26 QH513 (qs_split 21 1 25 QS514.down (qs_split 23 1 24 QH526 (qs_split 25 3 21 QS527.down (qs_split 31 1 20 QH539 QS540.down))))) (by decide +kernel))⟩

private def X704 : PLift (boxOK 7 1 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X705 : PLift (boxOK 7 1 1 4 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X706 : PLift (boxOK 7 1 1 5 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X707 : PLift (boxOK 7 1 1 6 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X708 : PLift (boxOK 7 1 1 7 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X709 : PLift (boxOK 7 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X710 : PLift (boxOK 7 1 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X711 : PLift (boxOK 7 1 2 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X712 : PLift (boxOK 7 1 2 4 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X713 : PLift (boxOK 7 1 2 5 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X714 : PLift (boxOK 7 1 2 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X715 : PLift (boxOK 7 1 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X716 : PLift (boxOK 7 1 3 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X717 : PLift (boxOK 7 1 3 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X718 : PLift (boxOK 7 1 3 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X719 : PLift (boxOK 7 1 3 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X720 : PLift (boxOK 7 1 4 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X721 : PLift (boxOK 7 1 4 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X722 : PLift (boxOK 7 1 4 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X723 : PLift (boxOK 7 1 4 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X724 : PLift (boxOK 7 1 5 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X725 : PLift (boxOK 7 1 5 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X726 : PLift (boxOK 7 1 5 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X727 : PLift (boxOK 7 1 6 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X728 : PLift (boxOK 7 1 6 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X729 : PLift (boxOK 7 1 7 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X730 : PLift (boxOK 7 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def QS542 : PLift (qsR 7 2 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def T543 : PLift (qloop (gBB 2) 3 99909 245 43731745855 44999028480 22866683697 = true) := ⟨by decide +kernel⟩
private def S544 : PLift (segQ (gBB 2) 3 43731745855 44999028480 22866683697 53 139 = true) := ⟨by decide +kernel⟩
private def S545 : PLift (segQ (gBB 2) 3 43731745855 44999028480 22866683697 21 97 = true) := ⟨by decide +kernel⟩
private def S546 : PLift (segQ (gBB 2) 3 43731745855 44999028480 22866683697 17 63 = true) := ⟨by decide +kernel⟩
private lemma O547 : gBB 3 25 43731745855 44999028480 22866683697 = true :=
  gBB_succ (k := 2) (J := 63) (by decide +kernel) (qloop_seg (gBB 2) 3 43731745855 44999028480 22866683697 17 99983 63 S546.down (qloop_seg (gBB 2) 3 43731745855 44999028480 22866683697 21 99962 97 S545.down (qloop_seg (gBB 2) 3 43731745855 44999028480 22866683697 53 99909 139 S544.down T543.down)))

private def C548 : PLift (caseOK 7 2 1 2 23 2 = true) := ⟨by decide +kernel⟩
private def C549 : PLift (caseOK 7 2 1 2 23 3 = true) := ⟨by decide +kernel⟩
private def C550 : PLift (caseOK 7 2 1 2 23 4 = true) := ⟨by decide +kernel⟩
private def C551 : PLift (caseOK 7 2 1 2 23 5 = true) := ⟨by decide +kernel⟩
private def C552 : PLift (caseOK 7 2 1 2 23 6 = true) := ⟨by decide +kernel⟩
private def C553 : PLift (caseOK 7 2 1 2 23 7 = true) := ⟨by decide +kernel⟩
private def C554 : PLift (caseOK 7 2 1 2 23 8 = true) := ⟨by decide +kernel⟩
private lemma QH555 : qsR 7 2 1 2 23 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 2 1 2 23 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 23) (e := 1) O547)
    · exact C548.down
    · exact C549.down
    · exact C550.down
    · exact C551.down
    · exact C552.down
    · exact C553.down
    · exact C554.down
  show (smallDiv 23 || (List.range' 1 8).all (fun e => caseOK 7 2 1 2 23 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS556 : PLift (qsR 7 2 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def T557 : PLift (qloop (gBB 2) 3 99945 147 32446134021 59998704640 30820312809 = true) := ⟨by decide +kernel⟩
private def S558 : PLift (segQ (gBB 2) 3 32446134021 59998704640 30820312809 34 79 = true) := ⟨by decide +kernel⟩
private def S559 : PLift (segQ (gBB 2) 3 32446134021 59998704640 30820312809 10 59 = true) := ⟨by decide +kernel⟩
private def S560 : PLift (segQ (gBB 2) 3 32446134021 59998704640 30820312809 11 37 = true) := ⟨by decide +kernel⟩
private lemma O561 : gBB 3 33 32446134021 59998704640 30820312809 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 32446134021 59998704640 30820312809 11 99989 37 S560.down (qloop_seg (gBB 2) 3 32446134021 59998704640 30820312809 10 99979 59 S559.down (qloop_seg (gBB 2) 3 32446134021 59998704640 30820312809 34 99945 79 S558.down T557.down)))

private def C562 : PLift (caseOK 7 2 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C563 : PLift (caseOK 7 2 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C564 : PLift (caseOK 7 2 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C565 : PLift (caseOK 7 2 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C566 : PLift (caseOK 7 2 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C567 : PLift (caseOK 7 2 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C568 : PLift (caseOK 7 2 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH569 : qsR 7 2 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 7 2 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O561)
    · exact C562.down
    · exact C563.down
    · exact C564.down
    · exact C565.down
    · exact C566.down
    · exact C567.down
    · exact C568.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 7 2 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS570 : PLift (qsR 7 2 1 2 33 25 = true) := ⟨by decide +kernel⟩
private def X731 : PLift (boxOK 7 2 1 2 = true) := ⟨box_of (qs_cutA 32 (qs_split 19 2 30 QS542.down (qs_split 23 1 29 QH555 (qs_split 25 3 26 QS556.down (qs_split 31 1 25 QH569 QS570.down)))) (by decide +kernel))⟩

private def X732 : PLift (boxOK 7 2 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X733 : PLift (boxOK 7 2 1 4 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X734 : PLift (boxOK 7 2 1 5 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X735 : PLift (boxOK 7 2 1 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X736 : PLift (boxOK 7 2 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X737 : PLift (boxOK 7 2 2 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X738 : PLift (boxOK 7 2 2 3 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X739 : PLift (boxOK 7 2 2 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X740 : PLift (boxOK 7 2 2 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X741 : PLift (boxOK 7 2 3 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X742 : PLift (boxOK 7 2 3 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X743 : PLift (boxOK 7 2 3 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X744 : PLift (boxOK 7 2 3 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X745 : PLift (boxOK 7 2 4 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X746 : PLift (boxOK 7 2 4 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X747 : PLift (boxOK 7 2 4 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X748 : PLift (boxOK 7 2 5 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X749 : PLift (boxOK 7 2 5 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X750 : PLift (boxOK 7 2 6 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X751 : PLift (boxOK 7 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X752 : PLift (boxOK 7 3 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X753 : PLift (boxOK 7 3 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X754 : PLift (boxOK 7 3 1 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X755 : PLift (boxOK 7 3 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X756 : PLift (boxOK 7 3 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X757 : PLift (boxOK 7 3 2 2 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X758 : PLift (boxOK 7 3 2 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X759 : PLift (boxOK 7 3 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X760 : PLift (boxOK 7 3 3 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X761 : PLift (boxOK 7 3 3 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X762 : PLift (boxOK 7 3 3 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X763 : PLift (boxOK 7 3 4 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X764 : PLift (boxOK 7 3 4 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X765 : PLift (boxOK 7 3 5 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X766 : PLift (boxOK 7 4 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X767 : PLift (boxOK 7 4 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X768 : PLift (boxOK 7 4 1 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X769 : PLift (boxOK 7 4 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X770 : PLift (boxOK 7 4 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X771 : PLift (boxOK 7 4 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X772 : PLift (boxOK 7 4 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X773 : PLift (boxOK 7 4 3 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X774 : PLift (boxOK 7 4 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X775 : PLift (boxOK 7 4 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X776 : PLift (boxOK 7 5 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X777 : PLift (boxOK 7 5 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X778 : PLift (boxOK 7 5 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X779 : PLift (boxOK 7 5 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X780 : PLift (boxOK 7 5 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X781 : PLift (boxOK 7 5 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X782 : PLift (boxOK 7 6 1 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X783 : PLift (boxOK 7 6 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X784 : PLift (boxOK 7 6 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X785 : PLift (boxOK 7 6 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X786 : PLift (boxOK 7 7 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X787 : PLift (boxOK 7 7 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X788 : PLift (boxOK 7 7 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X789 : PLift (boxOK 7 8 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X790 : PLift (boxOK 8 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X791 : PLift (boxOK 8 1 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X792 : PLift (boxOK 8 1 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X793 : PLift (boxOK 8 1 1 4 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X794 : PLift (boxOK 8 1 1 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X795 : PLift (boxOK 8 1 1 6 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X796 : PLift (boxOK 8 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X797 : PLift (boxOK 8 1 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X798 : PLift (boxOK 8 1 2 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X799 : PLift (boxOK 8 1 2 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X800 : PLift (boxOK 8 1 2 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X801 : PLift (boxOK 8 1 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X802 : PLift (boxOK 8 1 3 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X803 : PLift (boxOK 8 1 3 3 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X804 : PLift (boxOK 8 1 3 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X805 : PLift (boxOK 8 1 4 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X806 : PLift (boxOK 8 1 4 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X807 : PLift (boxOK 8 1 4 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X808 : PLift (boxOK 8 1 5 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X809 : PLift (boxOK 8 1 5 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X810 : PLift (boxOK 8 1 5 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X811 : PLift (boxOK 8 1 6 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X812 : PLift (boxOK 8 1 6 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X813 : PLift (boxOK 8 1 7 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X814 : PLift (boxOK 8 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X815 : PLift (boxOK 8 2 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X816 : PLift (boxOK 8 2 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X817 : PLift (boxOK 8 2 1 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X818 : PLift (boxOK 8 2 1 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X819 : PLift (boxOK 8 2 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X820 : PLift (boxOK 8 2 2 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X821 : PLift (boxOK 8 2 2 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X822 : PLift (boxOK 8 2 2 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X823 : PLift (boxOK 8 2 3 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X824 : PLift (boxOK 8 2 3 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X825 : PLift (boxOK 8 2 3 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X826 : PLift (boxOK 8 2 3 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X827 : PLift (boxOK 8 2 4 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X828 : PLift (boxOK 8 2 4 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X829 : PLift (boxOK 8 2 4 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X830 : PLift (boxOK 8 2 5 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X831 : PLift (boxOK 8 2 5 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X832 : PLift (boxOK 8 2 6 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X833 : PLift (boxOK 8 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X834 : PLift (boxOK 8 3 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X835 : PLift (boxOK 8 3 1 3 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X836 : PLift (boxOK 8 3 1 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X837 : PLift (boxOK 8 3 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X838 : PLift (boxOK 8 3 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X839 : PLift (boxOK 8 3 2 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X840 : PLift (boxOK 8 3 2 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X841 : PLift (boxOK 8 3 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X842 : PLift (boxOK 8 3 3 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X843 : PLift (boxOK 8 3 3 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X844 : PLift (boxOK 8 3 3 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X845 : PLift (boxOK 8 3 4 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X846 : PLift (boxOK 8 3 4 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X847 : PLift (boxOK 8 3 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X848 : PLift (boxOK 8 4 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X849 : PLift (boxOK 8 4 1 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X850 : PLift (boxOK 8 4 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X851 : PLift (boxOK 8 4 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X852 : PLift (boxOK 8 4 2 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X853 : PLift (boxOK 8 4 2 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X854 : PLift (boxOK 8 4 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X855 : PLift (boxOK 8 4 3 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X856 : PLift (boxOK 8 4 3 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X857 : PLift (boxOK 8 4 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X858 : PLift (boxOK 8 5 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X859 : PLift (boxOK 8 5 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X860 : PLift (boxOK 8 5 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X861 : PLift (boxOK 8 5 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X862 : PLift (boxOK 8 5 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X863 : PLift (boxOK 8 5 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X864 : PLift (boxOK 8 6 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X865 : PLift (boxOK 8 6 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X866 : PLift (boxOK 8 6 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X867 : PLift (boxOK 8 7 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X868 : PLift (boxOK 9 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X869 : PLift (boxOK 9 1 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X870 : PLift (boxOK 9 1 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X871 : PLift (boxOK 9 1 1 4 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X872 : PLift (boxOK 9 1 1 5 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X873 : PLift (boxOK 9 1 1 6 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X874 : PLift (boxOK 9 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X875 : PLift (boxOK 9 1 2 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X876 : PLift (boxOK 9 1 2 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X877 : PLift (boxOK 9 1 2 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X878 : PLift (boxOK 9 1 2 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X879 : PLift (boxOK 9 1 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X880 : PLift (boxOK 9 1 3 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X881 : PLift (boxOK 9 1 3 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X882 : PLift (boxOK 9 1 3 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X883 : PLift (boxOK 9 1 4 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X884 : PLift (boxOK 9 1 4 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X885 : PLift (boxOK 9 1 4 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X886 : PLift (boxOK 9 1 5 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X887 : PLift (boxOK 9 1 5 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X888 : PLift (boxOK 9 1 6 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X889 : PLift (boxOK 9 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X890 : PLift (boxOK 9 2 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X891 : PLift (boxOK 9 2 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X892 : PLift (boxOK 9 2 1 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X893 : PLift (boxOK 9 2 1 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X894 : PLift (boxOK 9 2 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X895 : PLift (boxOK 9 2 2 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X896 : PLift (boxOK 9 2 2 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X897 : PLift (boxOK 9 2 2 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X898 : PLift (boxOK 9 2 3 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X899 : PLift (boxOK 9 2 3 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X900 : PLift (boxOK 9 2 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X901 : PLift (boxOK 9 2 4 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X902 : PLift (boxOK 9 2 4 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X903 : PLift (boxOK 9 2 5 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X904 : PLift (boxOK 9 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X905 : PLift (boxOK 9 3 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X906 : PLift (boxOK 9 3 1 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X907 : PLift (boxOK 9 3 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X908 : PLift (boxOK 9 3 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X909 : PLift (boxOK 9 3 2 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X910 : PLift (boxOK 9 3 2 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X911 : PLift (boxOK 9 3 3 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X912 : PLift (boxOK 9 3 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X913 : PLift (boxOK 9 3 4 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X914 : PLift (boxOK 9 4 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X915 : PLift (boxOK 9 4 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X916 : PLift (boxOK 9 4 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X917 : PLift (boxOK 9 4 2 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X918 : PLift (boxOK 9 4 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X919 : PLift (boxOK 9 4 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X920 : PLift (boxOK 9 4 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X921 : PLift (boxOK 9 5 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X922 : PLift (boxOK 9 5 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X923 : PLift (boxOK 9 5 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X924 : PLift (boxOK 9 5 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X925 : PLift (boxOK 9 5 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X926 : PLift (boxOK 9 6 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X927 : PLift (boxOK 9 6 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X928 : PLift (boxOK 9 6 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X929 : PLift (boxOK 9 7 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X930 : PLift (boxOK 10 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def T572 : PLift (qloop (gBB 2) 3 99900 267 21567508190 91364820960 46366042437 = true) := ⟨by decide +kernel⟩
private def S573 : PLift (segQ (gBB 2) 3 21567508190 91364820960 46366042437 20 227 = true) := ⟨by decide +kernel⟩
private def S574 : PLift (segQ (gBB 2) 3 21567508190 91364820960 46366042437 44 139 = true) := ⟨by decide +kernel⟩
private def S575 : PLift (segQ (gBB 2) 3 21567508190 91364820960 46366042437 36 67 = true) := ⟨by decide +kernel⟩
private lemma O576 : gBB 3 21 21567508190 91364820960 46366042437 = true :=
  gBB_succ (k := 2) (J := 67) (by decide +kernel) (qloop_seg (gBB 2) 3 21567508190 91364820960 46366042437 36 99964 67 S575.down (qloop_seg (gBB 2) 3 21567508190 91364820960 46366042437 44 99920 139 S574.down (qloop_seg (gBB 2) 3 21567508190 91364820960 46366042437 20 99900 227 S573.down T572.down)))

private def C577 : PLift (caseOK 10 1 1 2 19 2 = true) := ⟨by decide +kernel⟩
private def C578 : PLift (caseOK 10 1 1 2 19 3 = true) := ⟨by decide +kernel⟩
private def C579 : PLift (caseOK 10 1 1 2 19 4 = true) := ⟨by decide +kernel⟩
private def C580 : PLift (caseOK 10 1 1 2 19 5 = true) := ⟨by decide +kernel⟩
private def C581 : PLift (caseOK 10 1 1 2 19 6 = true) := ⟨by decide +kernel⟩
private def C582 : PLift (caseOK 10 1 1 2 19 7 = true) := ⟨by decide +kernel⟩
private def C583 : PLift (caseOK 10 1 1 2 19 8 = true) := ⟨by decide +kernel⟩
private lemma QH584 : qsR 10 1 1 2 19 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 10 1 1 2 19 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 19) (e := 1) O576)
    · exact C577.down
    · exact C578.down
    · exact C579.down
    · exact C580.down
    · exact C581.down
    · exact C582.down
    · exact C583.down
  show (smallDiv 19 || (List.range' 1 8).all (fun e => caseOK 10 1 1 2 19 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS585 : PLift (qsR 10 1 1 2 21 26 = true) := ⟨by decide +kernel⟩
private def X931 : PLift (boxOK 10 1 1 2 = true) := ⟨box_of (qs_cutA 27 (qs_split 19 1 26 QH584 QS585.down) (by decide +kernel))⟩

private def X932 : PLift (boxOK 10 1 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X933 : PLift (boxOK 10 1 1 4 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X934 : PLift (boxOK 10 1 1 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X935 : PLift (boxOK 10 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X936 : PLift (boxOK 10 1 2 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X937 : PLift (boxOK 10 1 2 3 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X938 : PLift (boxOK 10 1 2 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X939 : PLift (boxOK 10 1 2 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X940 : PLift (boxOK 10 1 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X941 : PLift (boxOK 10 1 3 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X942 : PLift (boxOK 10 1 3 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X943 : PLift (boxOK 10 1 3 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X944 : PLift (boxOK 10 1 4 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X945 : PLift (boxOK 10 1 4 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X946 : PLift (boxOK 10 1 4 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X947 : PLift (boxOK 10 1 5 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X948 : PLift (boxOK 10 1 5 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X949 : PLift (boxOK 10 1 6 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X950 : PLift (boxOK 10 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X951 : PLift (boxOK 10 2 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X952 : PLift (boxOK 10 2 1 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X953 : PLift (boxOK 10 2 1 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X954 : PLift (boxOK 10 2 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X955 : PLift (boxOK 10 2 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X956 : PLift (boxOK 10 2 2 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X957 : PLift (boxOK 10 2 2 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X958 : PLift (boxOK 10 2 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X959 : PLift (boxOK 10 2 3 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X960 : PLift (boxOK 10 2 3 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X961 : PLift (boxOK 10 2 3 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X962 : PLift (boxOK 10 2 4 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X963 : PLift (boxOK 10 2 4 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X964 : PLift (boxOK 10 2 5 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X965 : PLift (boxOK 10 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X966 : PLift (boxOK 10 3 1 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X967 : PLift (boxOK 10 3 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X968 : PLift (boxOK 10 3 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X969 : PLift (boxOK 10 3 2 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X970 : PLift (boxOK 10 3 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X971 : PLift (boxOK 10 3 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X972 : PLift (boxOK 10 3 3 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X973 : PLift (boxOK 10 3 3 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X974 : PLift (boxOK 10 3 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X975 : PLift (boxOK 10 4 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X976 : PLift (boxOK 10 4 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X977 : PLift (boxOK 10 4 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X978 : PLift (boxOK 10 4 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X979 : PLift (boxOK 10 4 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X980 : PLift (boxOK 10 4 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X981 : PLift (boxOK 10 5 1 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X982 : PLift (boxOK 10 5 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X983 : PLift (boxOK 10 5 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X984 : PLift (boxOK 10 6 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X985 : PLift (boxOK 11 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X986 : PLift (boxOK 11 1 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X987 : PLift (boxOK 11 1 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X988 : PLift (boxOK 11 1 1 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X989 : PLift (boxOK 11 1 1 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X990 : PLift (boxOK 11 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X991 : PLift (boxOK 11 1 2 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X992 : PLift (boxOK 11 1 2 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X993 : PLift (boxOK 11 1 2 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X994 : PLift (boxOK 11 1 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X995 : PLift (boxOK 11 1 3 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X996 : PLift (boxOK 11 1 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X997 : PLift (boxOK 11 1 4 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X998 : PLift (boxOK 11 1 4 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X999 : PLift (boxOK 11 1 5 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1000 : PLift (boxOK 11 1 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1001 : PLift (boxOK 11 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X1002 : PLift (boxOK 11 2 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1003 : PLift (boxOK 11 2 1 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X1004 : PLift (boxOK 11 2 1 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1005 : PLift (boxOK 11 2 2 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X1006 : PLift (boxOK 11 2 2 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X1007 : PLift (boxOK 11 2 2 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1008 : PLift (boxOK 11 2 3 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X1009 : PLift (boxOK 11 2 3 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1010 : PLift (boxOK 11 2 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1011 : PLift (boxOK 11 2 5 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1012 : PLift (boxOK 11 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X1013 : PLift (boxOK 11 3 1 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X1014 : PLift (boxOK 11 3 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1015 : PLift (boxOK 11 3 2 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X1016 : PLift (boxOK 11 3 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1017 : PLift (boxOK 11 3 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1018 : PLift (boxOK 11 3 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1019 : PLift (boxOK 11 3 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1020 : PLift (boxOK 11 4 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X1021 : PLift (boxOK 11 4 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1022 : PLift (boxOK 11 4 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1023 : PLift (boxOK 11 4 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1024 : PLift (boxOK 11 4 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1025 : PLift (boxOK 11 5 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1026 : PLift (boxOK 11 5 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1027 : PLift (boxOK 11 5 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1028 : PLift (boxOK 11 6 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1029 : PLift (boxOK 12 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X1030 : PLift (boxOK 12 1 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X1031 : PLift (boxOK 12 1 1 3 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X1032 : PLift (boxOK 12 1 1 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1033 : PLift (boxOK 12 1 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1034 : PLift (boxOK 12 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X1035 : PLift (boxOK 12 1 2 2 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X1036 : PLift (boxOK 12 1 2 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1037 : PLift (boxOK 12 1 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1038 : PLift (boxOK 12 1 3 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X1039 : PLift (boxOK 12 1 3 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X1040 : PLift (boxOK 12 1 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1041 : PLift (boxOK 12 1 4 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1042 : PLift (boxOK 12 1 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1043 : PLift (boxOK 12 1 5 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1044 : PLift (boxOK 12 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X1045 : PLift (boxOK 12 2 1 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X1046 : PLift (boxOK 12 2 1 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X1047 : PLift (boxOK 12 2 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1048 : PLift (boxOK 12 2 2 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X1049 : PLift (boxOK 12 2 2 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X1050 : PLift (boxOK 12 2 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1051 : PLift (boxOK 12 2 3 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1052 : PLift (boxOK 12 2 3 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1053 : PLift (boxOK 12 2 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1054 : PLift (boxOK 12 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X1055 : PLift (boxOK 12 3 1 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1056 : PLift (boxOK 12 3 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1057 : PLift (boxOK 12 3 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1058 : PLift (boxOK 12 3 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1059 : PLift (boxOK 12 3 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1060 : PLift (boxOK 12 4 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X1061 : PLift (boxOK 12 4 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1062 : PLift (boxOK 12 4 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1063 : PLift (boxOK 12 5 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1064 : PLift (boxOK 13 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X1065 : PLift (boxOK 13 1 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X1066 : PLift (boxOK 13 1 1 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X1067 : PLift (boxOK 13 1 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1068 : PLift (boxOK 13 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X1069 : PLift (boxOK 13 1 2 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X1070 : PLift (boxOK 13 1 2 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1071 : PLift (boxOK 13 1 3 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X1072 : PLift (boxOK 13 1 3 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1073 : PLift (boxOK 13 1 4 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1074 : PLift (boxOK 13 1 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1075 : PLift (boxOK 13 1 5 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1076 : PLift (boxOK 13 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X1077 : PLift (boxOK 13 2 1 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X1078 : PLift (boxOK 13 2 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1079 : PLift (boxOK 13 2 2 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X1080 : PLift (boxOK 13 2 2 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1081 : PLift (boxOK 13 2 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1082 : PLift (boxOK 13 2 3 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1083 : PLift (boxOK 13 2 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1084 : PLift (boxOK 13 2 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1085 : PLift (boxOK 13 3 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X1086 : PLift (boxOK 13 3 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1087 : PLift (boxOK 13 3 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1088 : PLift (boxOK 13 3 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1089 : PLift (boxOK 13 3 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1090 : PLift (boxOK 13 3 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1091 : PLift (boxOK 13 4 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1092 : PLift (boxOK 13 4 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1093 : PLift (boxOK 13 4 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1094 : PLift (boxOK 13 5 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1095 : PLift (boxOK 14 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X1096 : PLift (boxOK 14 1 1 2 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X1097 : PLift (boxOK 14 1 1 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X1098 : PLift (boxOK 14 1 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1099 : PLift (boxOK 14 1 2 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X1100 : PLift (boxOK 14 1 2 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1101 : PLift (boxOK 14 1 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1102 : PLift (boxOK 14 1 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X1103 : PLift (boxOK 14 1 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1104 : PLift (boxOK 14 1 4 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1105 : PLift (boxOK 14 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X1106 : PLift (boxOK 14 2 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1107 : PLift (boxOK 14 2 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1108 : PLift (boxOK 14 2 2 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X1109 : PLift (boxOK 14 2 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1110 : PLift (boxOK 14 2 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1111 : PLift (boxOK 14 3 1 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X1112 : PLift (boxOK 14 3 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1113 : PLift (boxOK 14 3 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1114 : PLift (boxOK 14 4 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1115 : PLift (boxOK 15 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X1116 : PLift (boxOK 15 1 1 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X1117 : PLift (boxOK 15 1 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1118 : PLift (boxOK 15 1 2 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X1119 : PLift (boxOK 15 1 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1120 : PLift (boxOK 15 1 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1121 : PLift (boxOK 15 1 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1122 : PLift (boxOK 15 1 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1123 : PLift (boxOK 15 1 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1124 : PLift (boxOK 15 2 1 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X1125 : PLift (boxOK 15 2 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1126 : PLift (boxOK 15 2 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1127 : PLift (boxOK 15 2 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1128 : PLift (boxOK 15 2 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1129 : PLift (boxOK 15 2 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1130 : PLift (boxOK 15 3 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X1131 : PLift (boxOK 15 3 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1132 : PLift (boxOK 15 3 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1133 : PLift (boxOK 15 4 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1134 : PLift (boxOK 16 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X1135 : PLift (boxOK 16 1 1 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X1136 : PLift (boxOK 16 1 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1137 : PLift (boxOK 16 1 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X1138 : PLift (boxOK 16 1 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1139 : PLift (boxOK 16 1 3 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1140 : PLift (boxOK 16 2 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X1141 : PLift (boxOK 16 2 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1142 : PLift (boxOK 16 2 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1143 : PLift (boxOK 16 3 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1144 : PLift (boxOK 16 4 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1145 : PLift (boxOK 17 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X1146 : PLift (boxOK 17 1 1 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1147 : PLift (boxOK 17 1 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1148 : PLift (boxOK 17 1 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X1149 : PLift (boxOK 17 1 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1150 : PLift (boxOK 17 1 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1151 : PLift (boxOK 17 2 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X1152 : PLift (boxOK 17 2 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1153 : PLift (boxOK 17 2 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1154 : PLift (boxOK 17 3 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1155 : PLift (boxOK 18 1 1 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X1156 : PLift (boxOK 18 1 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1157 : PLift (boxOK 18 1 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1158 : PLift (boxOK 18 1 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1159 : PLift (boxOK 18 2 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1160 : PLift (boxOK 18 2 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1161 : PLift (boxOK 18 3 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1162 : PLift (boxOK 19 1 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1163 : PLift (boxOK 19 1 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1164 : PLift (boxOK 19 1 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1165 : PLift (boxOK 19 2 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1166 : PLift (boxOK 20 1 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1167 : PLift (boxOK 20 1 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1168 : PLift (boxOK 20 1 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1169 : PLift (boxOK 20 2 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1170 : PLift (boxOK 21 1 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1171 : PLift (boxOK 22 1 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3] => boxOK b0 b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3] => decide (PF b0 b1 b2 b3 * 6194475 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1, 1], [2, 1, 1, 2], [2, 1, 1, 3], [2, 1, 1, 4], [2, 1, 1, 5], [2, 1, 1, 6], [2, 1, 1, 7], [2, 1, 1, 8], [2, 1, 1, 9], [2, 1, 2, 1], [2, 1, 2, 2], [2, 1, 2, 3], [2, 1, 2, 4], [2, 1, 2, 5], [2, 1, 2, 6], [2, 1, 2, 7], [2, 1, 2, 8], [2, 1, 3, 1], [2, 1, 3, 2], [2, 1, 3, 3], [2, 1, 3, 4], [2, 1, 3, 5], [2, 1, 3, 6], [2, 1, 3, 7], [2, 1, 4, 1], [2, 1, 4, 2], [2, 1, 4, 3], [2, 1, 4, 4], [2, 1, 4, 5], [2, 1, 4, 6], [2, 1, 5, 1], [2, 1, 5, 2], [2, 1, 5, 3], [2, 1, 5, 4], [2, 1, 5, 5], [2, 1, 6, 1], [2, 1, 6, 2], [2, 1, 6, 3], [2, 1, 6, 4], [2, 1, 7, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[2, 1, 7, 2], [2, 1, 7, 3], [2, 1, 8, 1], [2, 1, 8, 2], [2, 1, 9, 1], [2, 2, 1, 1], [2, 2, 1, 2], [2, 2, 1, 3], [2, 2, 1, 4], [2, 2, 1, 5], [2, 2, 1, 6], [2, 2, 1, 7], [2, 2, 1, 8], [2, 2, 2, 1], [2, 2, 2, 2], [2, 2, 2, 3], [2, 2, 2, 4], [2, 2, 2, 5], [2, 2, 2, 6], [2, 2, 2, 7], [2, 2, 3, 1], [2, 2, 3, 2], [2, 2, 3, 3], [2, 2, 3, 4], [2, 2, 3, 5], [2, 2, 3, 6], [2, 2, 4, 1], [2, 2, 4, 2], [2, 2, 4, 3], [2, 2, 4, 4], [2, 2, 4, 5], [2, 2, 5, 1], [2, 2, 5, 2], [2, 2, 5, 3], [2, 2, 5, 4], [2, 2, 6, 1], [2, 2, 6, 2], [2, 2, 6, 3], [2, 2, 7, 1], [2, 2, 7, 2]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[2, 2, 8, 1], [2, 3, 1, 1], [2, 3, 1, 2], [2, 3, 1, 3], [2, 3, 1, 4], [2, 3, 1, 5], [2, 3, 1, 6], [2, 3, 1, 7], [2, 3, 2, 1], [2, 3, 2, 2], [2, 3, 2, 3], [2, 3, 2, 4], [2, 3, 2, 5], [2, 3, 2, 6], [2, 3, 3, 1], [2, 3, 3, 2], [2, 3, 3, 3], [2, 3, 3, 4], [2, 3, 3, 5], [2, 3, 4, 1], [2, 3, 4, 2], [2, 3, 4, 3], [2, 3, 4, 4], [2, 3, 5, 1], [2, 3, 5, 2], [2, 3, 5, 3], [2, 3, 6, 1], [2, 3, 6, 2], [2, 3, 7, 1], [2, 4, 1, 1], [2, 4, 1, 2], [2, 4, 1, 3], [2, 4, 1, 4], [2, 4, 1, 5], [2, 4, 1, 6], [2, 4, 2, 1], [2, 4, 2, 2], [2, 4, 2, 3], [2, 4, 2, 4], [2, 4, 2, 5]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[2, 4, 3, 1], [2, 4, 3, 2], [2, 4, 3, 3], [2, 4, 3, 4], [2, 4, 4, 1], [2, 4, 4, 2], [2, 4, 4, 3], [2, 4, 5, 1], [2, 4, 5, 2], [2, 4, 6, 1], [2, 4, 7, 1], [2, 5, 1, 1], [2, 5, 1, 2], [2, 5, 1, 3], [2, 5, 1, 4], [2, 5, 1, 5], [2, 5, 2, 1], [2, 5, 2, 2], [2, 5, 2, 3], [2, 5, 2, 4], [2, 5, 3, 1], [2, 5, 3, 2], [2, 5, 3, 3], [2, 5, 4, 1], [2, 5, 4, 2], [2, 5, 5, 1], [2, 5, 5, 2], [2, 5, 6, 1], [2, 6, 1, 1], [2, 6, 1, 2], [2, 6, 1, 3], [2, 6, 1, 4], [2, 6, 2, 1], [2, 6, 2, 2], [2, 6, 2, 3], [2, 6, 3, 1], [2, 6, 3, 2], [2, 6, 4, 1], [2, 6, 4, 2], [2, 6, 5, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL4 : List (List ℕ) :=
  [[2, 7, 1, 1], [2, 7, 1, 2], [2, 7, 1, 3], [2, 7, 2, 1], [2, 7, 2, 2], [2, 7, 2, 3], [2, 7, 3, 1], [2, 7, 3, 2], [2, 7, 4, 1], [2, 8, 1, 1], [2, 8, 1, 2], [2, 8, 1, 3], [2, 8, 2, 1], [2, 8, 2, 2], [2, 8, 3, 1], [2, 9, 1, 1], [2, 9, 1, 2], [2, 9, 2, 1], [2, 10, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 9).flatMap (fun b2 => (List.range' 1 9).map (fun b3 => [2, b1, b2, b3])))

private def cover2 : PLift ((allB2).filter liveP = liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3 ++ (liveL4))))) := ⟨by decide +kernel⟩

private lemma boxv2 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b1 b2 b3 < 2 * PF 2 b1 b2 b3) (hs : PF 2 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 2 b1 b2 b3 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 2 11 1 1 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 11 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 1 10 1 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 10 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 1 1 10 ≤ PF 2 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 10 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 1, 6], [3, 1, 1, 7], [3, 1, 1, 8], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 2, 5], [3, 1, 2, 6], [3, 1, 2, 7], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 3, 4], [3, 1, 3, 5], [3, 1, 3, 6], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 4, 3], [3, 1, 4, 4], [3, 1, 4, 5], [3, 1, 5, 1], [3, 1, 5, 2], [3, 1, 5, 3], [3, 1, 5, 4], [3, 1, 5, 5], [3, 1, 6, 1], [3, 1, 6, 2], [3, 1, 6, 3], [3, 1, 6, 4], [3, 1, 7, 1], [3, 1, 7, 2], [3, 1, 7, 3], [3, 1, 8, 1], [3, 1, 8, 2]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL6 : List (List ℕ) :=
  [[3, 1, 9, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 1, 5], [3, 2, 1, 6], [3, 2, 1, 7], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 2, 4], [3, 2, 2, 5], [3, 2, 2, 6], [3, 2, 3, 1], [3, 2, 3, 2], [3, 2, 3, 3], [3, 2, 3, 4], [3, 2, 3, 5], [3, 2, 4, 1], [3, 2, 4, 2], [3, 2, 4, 3], [3, 2, 4, 4], [3, 2, 4, 5], [3, 2, 5, 1], [3, 2, 5, 2], [3, 2, 5, 3], [3, 2, 5, 4], [3, 2, 6, 1], [3, 2, 6, 2], [3, 2, 6, 3], [3, 2, 7, 1], [3, 2, 7, 2], [3, 2, 8, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 1, 4], [3, 3, 1, 5], [3, 3, 1, 6]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL7 : List (List ℕ) :=
  [[3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 2, 3], [3, 3, 2, 4], [3, 3, 2, 5], [3, 3, 2, 6], [3, 3, 3, 1], [3, 3, 3, 2], [3, 3, 3, 3], [3, 3, 3, 4], [3, 3, 3, 5], [3, 3, 4, 1], [3, 3, 4, 2], [3, 3, 4, 3], [3, 3, 4, 4], [3, 3, 5, 1], [3, 3, 5, 2], [3, 3, 5, 3], [3, 3, 6, 1], [3, 3, 6, 2], [3, 3, 7, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3], [3, 4, 1, 4], [3, 4, 1, 5], [3, 4, 1, 6], [3, 4, 2, 1], [3, 4, 2, 2], [3, 4, 2, 3], [3, 4, 2, 4], [3, 4, 2, 5], [3, 4, 3, 1], [3, 4, 3, 2], [3, 4, 3, 3], [3, 4, 3, 4], [3, 4, 4, 1], [3, 4, 4, 2], [3, 4, 4, 3], [3, 4, 5, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL8 : List (List ℕ) :=
  [[3, 4, 5, 2], [3, 4, 6, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 1, 3], [3, 5, 1, 4], [3, 5, 1, 5], [3, 5, 2, 1], [3, 5, 2, 2], [3, 5, 2, 3], [3, 5, 2, 4], [3, 5, 3, 1], [3, 5, 3, 2], [3, 5, 3, 3], [3, 5, 4, 1], [3, 5, 4, 2], [3, 5, 5, 1], [3, 6, 1, 1], [3, 6, 1, 2], [3, 6, 1, 3], [3, 6, 1, 4], [3, 6, 2, 1], [3, 6, 2, 2], [3, 6, 2, 3], [3, 6, 3, 1], [3, 6, 3, 2], [3, 6, 4, 1], [3, 7, 1, 1], [3, 7, 1, 2], [3, 7, 1, 3], [3, 7, 2, 1], [3, 7, 2, 2], [3, 7, 3, 1], [3, 8, 1, 1], [3, 8, 1, 2], [3, 8, 2, 1], [3, 9, 1, 1], [3, 10, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [3, b1, b2, b3])))

private def cover3 : PLift ((allB3).filter liveP = liveL5 ++ (liveL6 ++ (liveL7 ++ (liveL8)))) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b1 b2 b3 < 2 * PF 3 b1 b2 b3) (hs : PF 3 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 3 b1 b2 b3 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 3 11 1 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 11 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 1 10 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 10 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 1 9 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 9 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 1, 6], [4, 1, 1, 7], [4, 1, 1, 8], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 2, 5], [4, 1, 2, 6], [4, 1, 2, 7], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 3, 4], [4, 1, 3, 5], [4, 1, 3, 6], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 4, 3], [4, 1, 4, 4], [4, 1, 4, 5], [4, 1, 5, 1], [4, 1, 5, 2], [4, 1, 5, 3], [4, 1, 5, 4], [4, 1, 6, 1], [4, 1, 6, 2], [4, 1, 6, 3], [4, 1, 7, 1], [4, 1, 7, 2], [4, 1, 8, 1], [4, 1, 9, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL10 : List (List ℕ) :=
  [[4, 2, 1, 4], [4, 2, 1, 5], [4, 2, 1, 6], [4, 2, 1, 7], [4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 2, 3], [4, 2, 2, 4], [4, 2, 2, 5], [4, 2, 2, 6], [4, 2, 3, 1], [4, 2, 3, 2], [4, 2, 3, 3], [4, 2, 3, 4], [4, 2, 3, 5], [4, 2, 4, 1], [4, 2, 4, 2], [4, 2, 4, 3], [4, 2, 4, 4], [4, 2, 5, 1], [4, 2, 5, 2], [4, 2, 5, 3], [4, 2, 6, 1], [4, 2, 6, 2], [4, 2, 7, 1], [4, 2, 8, 1], [4, 3, 1, 1], [4, 3, 1, 2], [4, 3, 1, 3], [4, 3, 1, 4], [4, 3, 1, 5], [4, 3, 1, 6], [4, 3, 2, 1], [4, 3, 2, 2], [4, 3, 2, 3], [4, 3, 2, 4], [4, 3, 2, 5], [4, 3, 3, 1], [4, 3, 3, 2], [4, 3, 3, 3]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, List.forall_mem_cons.mpr ⟨X381.down, List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, List.forall_mem_cons.mpr ⟨X386.down, List.forall_mem_cons.mpr ⟨X387.down, List.forall_mem_cons.mpr ⟨X388.down, List.forall_mem_cons.mpr ⟨X389.down, List.forall_mem_cons.mpr ⟨X390.down, List.forall_mem_cons.mpr ⟨X391.down, List.forall_mem_cons.mpr ⟨X392.down, List.forall_mem_cons.mpr ⟨X393.down, List.forall_mem_cons.mpr ⟨X394.down, List.forall_mem_cons.mpr ⟨X395.down, List.forall_mem_cons.mpr ⟨X396.down, List.forall_mem_cons.mpr ⟨X397.down, List.forall_mem_cons.mpr ⟨X398.down, List.forall_mem_cons.mpr ⟨X399.down, List.forall_mem_cons.mpr ⟨X400.down, List.forall_mem_cons.mpr ⟨X401.down, List.forall_mem_cons.mpr ⟨X402.down, List.forall_mem_cons.mpr ⟨X403.down, List.forall_mem_cons.mpr ⟨X404.down, List.forall_mem_cons.mpr ⟨X405.down, List.forall_mem_cons.mpr ⟨X406.down, List.forall_mem_cons.mpr ⟨X407.down, List.forall_mem_cons.mpr ⟨X408.down, List.forall_mem_cons.mpr ⟨X409.down, List.forall_mem_cons.mpr ⟨X410.down, List.forall_mem_cons.mpr ⟨X411.down, List.forall_mem_cons.mpr ⟨X412.down, List.forall_mem_cons.mpr ⟨X413.down, List.forall_mem_cons.mpr ⟨X414.down, List.forall_mem_cons.mpr ⟨X415.down, List.forall_mem_cons.mpr ⟨X416.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL11 : List (List ℕ) :=
  [[4, 3, 3, 4], [4, 3, 4, 1], [4, 3, 4, 2], [4, 3, 4, 3], [4, 3, 5, 1], [4, 3, 5, 2], [4, 3, 6, 1], [4, 3, 6, 2], [4, 3, 7, 1], [4, 4, 1, 1], [4, 4, 1, 2], [4, 4, 1, 3], [4, 4, 1, 4], [4, 4, 1, 5], [4, 4, 2, 1], [4, 4, 2, 2], [4, 4, 2, 3], [4, 4, 2, 4], [4, 4, 3, 1], [4, 4, 3, 2], [4, 4, 3, 3], [4, 4, 4, 1], [4, 4, 4, 2], [4, 4, 5, 1], [4, 4, 5, 2], [4, 4, 6, 1], [4, 5, 1, 1], [4, 5, 1, 2], [4, 5, 1, 3], [4, 5, 1, 4], [4, 5, 2, 1], [4, 5, 2, 2], [4, 5, 2, 3], [4, 5, 3, 1], [4, 5, 3, 2], [4, 5, 3, 3], [4, 5, 4, 1], [4, 5, 4, 2], [4, 5, 5, 1], [4, 6, 1, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X417.down, List.forall_mem_cons.mpr ⟨X418.down, List.forall_mem_cons.mpr ⟨X419.down, List.forall_mem_cons.mpr ⟨X420.down, List.forall_mem_cons.mpr ⟨X421.down, List.forall_mem_cons.mpr ⟨X422.down, List.forall_mem_cons.mpr ⟨X423.down, List.forall_mem_cons.mpr ⟨X424.down, List.forall_mem_cons.mpr ⟨X425.down, List.forall_mem_cons.mpr ⟨X426.down, List.forall_mem_cons.mpr ⟨X427.down, List.forall_mem_cons.mpr ⟨X428.down, List.forall_mem_cons.mpr ⟨X429.down, List.forall_mem_cons.mpr ⟨X430.down, List.forall_mem_cons.mpr ⟨X431.down, List.forall_mem_cons.mpr ⟨X432.down, List.forall_mem_cons.mpr ⟨X433.down, List.forall_mem_cons.mpr ⟨X434.down, List.forall_mem_cons.mpr ⟨X435.down, List.forall_mem_cons.mpr ⟨X436.down, List.forall_mem_cons.mpr ⟨X437.down, List.forall_mem_cons.mpr ⟨X438.down, List.forall_mem_cons.mpr ⟨X439.down, List.forall_mem_cons.mpr ⟨X440.down, List.forall_mem_cons.mpr ⟨X441.down, List.forall_mem_cons.mpr ⟨X442.down, List.forall_mem_cons.mpr ⟨X443.down, List.forall_mem_cons.mpr ⟨X444.down, List.forall_mem_cons.mpr ⟨X445.down, List.forall_mem_cons.mpr ⟨X446.down, List.forall_mem_cons.mpr ⟨X447.down, List.forall_mem_cons.mpr ⟨X448.down, List.forall_mem_cons.mpr ⟨X449.down, List.forall_mem_cons.mpr ⟨X450.down, List.forall_mem_cons.mpr ⟨X451.down, List.forall_mem_cons.mpr ⟨X452.down, List.forall_mem_cons.mpr ⟨X453.down, List.forall_mem_cons.mpr ⟨X454.down, List.forall_mem_cons.mpr ⟨X455.down, List.forall_mem_cons.mpr ⟨X456.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL12 : List (List ℕ) :=
  [[4, 6, 1, 2], [4, 6, 1, 3], [4, 6, 1, 4], [4, 6, 2, 1], [4, 6, 2, 2], [4, 6, 2, 3], [4, 6, 3, 1], [4, 6, 3, 2], [4, 6, 4, 1], [4, 7, 1, 1], [4, 7, 1, 2], [4, 7, 1, 3], [4, 7, 2, 1], [4, 7, 2, 2], [4, 7, 3, 1], [4, 8, 1, 1], [4, 8, 1, 2], [4, 8, 2, 1], [4, 9, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X457.down, List.forall_mem_cons.mpr ⟨X458.down, List.forall_mem_cons.mpr ⟨X459.down, List.forall_mem_cons.mpr ⟨X460.down, List.forall_mem_cons.mpr ⟨X461.down, List.forall_mem_cons.mpr ⟨X462.down, List.forall_mem_cons.mpr ⟨X463.down, List.forall_mem_cons.mpr ⟨X464.down, List.forall_mem_cons.mpr ⟨X465.down, List.forall_mem_cons.mpr ⟨X466.down, List.forall_mem_cons.mpr ⟨X467.down, List.forall_mem_cons.mpr ⟨X468.down, List.forall_mem_cons.mpr ⟨X469.down, List.forall_mem_cons.mpr ⟨X470.down, List.forall_mem_cons.mpr ⟨X471.down, List.forall_mem_cons.mpr ⟨X472.down, List.forall_mem_cons.mpr ⟨X473.down, List.forall_mem_cons.mpr ⟨X474.down, List.forall_mem_cons.mpr ⟨X475.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).map (fun b3 => [4, b1, b2, b3])))

private def cover4 : PLift ((allB4).filter liveP = liveL9 ++ (liveL10 ++ (liveL11 ++ (liveL12)))) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b1 b2 b3 < 2 * PF 4 b1 b2 b3) (hs : PF 4 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 4 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 10 1 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 10 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 1 10 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 10 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 1 1 9 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 9 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 1, 6], [5, 1, 1, 7], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 2, 5], [5, 1, 2, 6], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 3, 4], [5, 1, 3, 5], [5, 1, 3, 6], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 4, 3], [5, 1, 4, 4], [5, 1, 4, 5], [5, 1, 5, 1], [5, 1, 5, 2], [5, 1, 5, 3], [5, 1, 5, 4], [5, 1, 6, 1], [5, 1, 6, 2], [5, 1, 6, 3], [5, 1, 7, 1], [5, 1, 7, 2], [5, 1, 8, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 1, 3], [5, 2, 1, 4], [5, 2, 1, 5], [5, 2, 1, 6]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X476.down, List.forall_mem_cons.mpr ⟨X477.down, List.forall_mem_cons.mpr ⟨X478.down, List.forall_mem_cons.mpr ⟨X479.down, List.forall_mem_cons.mpr ⟨X480.down, List.forall_mem_cons.mpr ⟨X481.down, List.forall_mem_cons.mpr ⟨X482.down, List.forall_mem_cons.mpr ⟨X483.down, List.forall_mem_cons.mpr ⟨X484.down, List.forall_mem_cons.mpr ⟨X485.down, List.forall_mem_cons.mpr ⟨X486.down, List.forall_mem_cons.mpr ⟨X487.down, List.forall_mem_cons.mpr ⟨X488.down, List.forall_mem_cons.mpr ⟨X489.down, List.forall_mem_cons.mpr ⟨X490.down, List.forall_mem_cons.mpr ⟨X491.down, List.forall_mem_cons.mpr ⟨X492.down, List.forall_mem_cons.mpr ⟨X493.down, List.forall_mem_cons.mpr ⟨X494.down, List.forall_mem_cons.mpr ⟨X495.down, List.forall_mem_cons.mpr ⟨X496.down, List.forall_mem_cons.mpr ⟨X497.down, List.forall_mem_cons.mpr ⟨X498.down, List.forall_mem_cons.mpr ⟨X499.down, List.forall_mem_cons.mpr ⟨X500.down, List.forall_mem_cons.mpr ⟨X501.down, List.forall_mem_cons.mpr ⟨X502.down, List.forall_mem_cons.mpr ⟨X503.down, List.forall_mem_cons.mpr ⟨X504.down, List.forall_mem_cons.mpr ⟨X505.down, List.forall_mem_cons.mpr ⟨X506.down, List.forall_mem_cons.mpr ⟨X507.down, List.forall_mem_cons.mpr ⟨X508.down, List.forall_mem_cons.mpr ⟨X509.down, List.forall_mem_cons.mpr ⟨X510.down, List.forall_mem_cons.mpr ⟨X511.down, List.forall_mem_cons.mpr ⟨X512.down, List.forall_mem_cons.mpr ⟨X513.down, List.forall_mem_cons.mpr ⟨X514.down, List.forall_mem_cons.mpr ⟨X515.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL14 : List (List ℕ) :=
  [[5, 2, 1, 7], [5, 2, 2, 1], [5, 2, 2, 2], [5, 2, 2, 3], [5, 2, 2, 4], [5, 2, 2, 5], [5, 2, 2, 6], [5, 2, 3, 1], [5, 2, 3, 2], [5, 2, 3, 3], [5, 2, 3, 4], [5, 2, 3, 5], [5, 2, 4, 1], [5, 2, 4, 2], [5, 2, 4, 3], [5, 2, 4, 4], [5, 2, 5, 1], [5, 2, 5, 2], [5, 2, 5, 3], [5, 2, 6, 1], [5, 2, 6, 2], [5, 2, 7, 1], [5, 3, 1, 1], [5, 3, 1, 2], [5, 3, 1, 3], [5, 3, 1, 4], [5, 3, 1, 5], [5, 3, 1, 6], [5, 3, 2, 1], [5, 3, 2, 2], [5, 3, 2, 3], [5, 3, 2, 4], [5, 3, 2, 5], [5, 3, 3, 1], [5, 3, 3, 2], [5, 3, 3, 3], [5, 3, 3, 4], [5, 3, 4, 1], [5, 3, 4, 2], [5, 3, 4, 3]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X516.down, List.forall_mem_cons.mpr ⟨X517.down, List.forall_mem_cons.mpr ⟨X518.down, List.forall_mem_cons.mpr ⟨X519.down, List.forall_mem_cons.mpr ⟨X520.down, List.forall_mem_cons.mpr ⟨X521.down, List.forall_mem_cons.mpr ⟨X522.down, List.forall_mem_cons.mpr ⟨X523.down, List.forall_mem_cons.mpr ⟨X524.down, List.forall_mem_cons.mpr ⟨X525.down, List.forall_mem_cons.mpr ⟨X526.down, List.forall_mem_cons.mpr ⟨X527.down, List.forall_mem_cons.mpr ⟨X528.down, List.forall_mem_cons.mpr ⟨X529.down, List.forall_mem_cons.mpr ⟨X530.down, List.forall_mem_cons.mpr ⟨X531.down, List.forall_mem_cons.mpr ⟨X532.down, List.forall_mem_cons.mpr ⟨X533.down, List.forall_mem_cons.mpr ⟨X534.down, List.forall_mem_cons.mpr ⟨X535.down, List.forall_mem_cons.mpr ⟨X536.down, List.forall_mem_cons.mpr ⟨X537.down, List.forall_mem_cons.mpr ⟨X538.down, List.forall_mem_cons.mpr ⟨X539.down, List.forall_mem_cons.mpr ⟨X540.down, List.forall_mem_cons.mpr ⟨X541.down, List.forall_mem_cons.mpr ⟨X542.down, List.forall_mem_cons.mpr ⟨X543.down, List.forall_mem_cons.mpr ⟨X544.down, List.forall_mem_cons.mpr ⟨X545.down, List.forall_mem_cons.mpr ⟨X546.down, List.forall_mem_cons.mpr ⟨X547.down, List.forall_mem_cons.mpr ⟨X548.down, List.forall_mem_cons.mpr ⟨X549.down, List.forall_mem_cons.mpr ⟨X550.down, List.forall_mem_cons.mpr ⟨X551.down, List.forall_mem_cons.mpr ⟨X552.down, List.forall_mem_cons.mpr ⟨X553.down, List.forall_mem_cons.mpr ⟨X554.down, List.forall_mem_cons.mpr ⟨X555.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL15 : List (List ℕ) :=
  [[5, 3, 5, 1], [5, 3, 5, 2], [5, 3, 6, 1], [5, 4, 1, 1], [5, 4, 1, 2], [5, 4, 1, 3], [5, 4, 1, 4], [5, 4, 1, 5], [5, 4, 2, 1], [5, 4, 2, 2], [5, 4, 2, 3], [5, 4, 2, 4], [5, 4, 3, 1], [5, 4, 3, 2], [5, 4, 3, 3], [5, 4, 4, 1], [5, 4, 4, 2], [5, 4, 5, 1], [5, 5, 1, 1], [5, 5, 1, 2], [5, 5, 1, 3], [5, 5, 1, 4], [5, 5, 2, 1], [5, 5, 2, 2], [5, 5, 2, 3], [5, 5, 3, 1], [5, 5, 3, 2], [5, 5, 4, 1], [5, 6, 1, 1], [5, 6, 1, 2], [5, 6, 1, 3], [5, 6, 2, 1], [5, 6, 2, 2], [5, 6, 3, 1], [5, 7, 1, 1], [5, 7, 1, 2], [5, 7, 2, 1], [5, 8, 1, 1], [5, 8, 2, 1], [5, 9, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X556.down, List.forall_mem_cons.mpr ⟨X557.down, List.forall_mem_cons.mpr ⟨X558.down, List.forall_mem_cons.mpr ⟨X559.down, List.forall_mem_cons.mpr ⟨X560.down, List.forall_mem_cons.mpr ⟨X561.down, List.forall_mem_cons.mpr ⟨X562.down, List.forall_mem_cons.mpr ⟨X563.down, List.forall_mem_cons.mpr ⟨X564.down, List.forall_mem_cons.mpr ⟨X565.down, List.forall_mem_cons.mpr ⟨X566.down, List.forall_mem_cons.mpr ⟨X567.down, List.forall_mem_cons.mpr ⟨X568.down, List.forall_mem_cons.mpr ⟨X569.down, List.forall_mem_cons.mpr ⟨X570.down, List.forall_mem_cons.mpr ⟨X571.down, List.forall_mem_cons.mpr ⟨X572.down, List.forall_mem_cons.mpr ⟨X573.down, List.forall_mem_cons.mpr ⟨X574.down, List.forall_mem_cons.mpr ⟨X575.down, List.forall_mem_cons.mpr ⟨X576.down, List.forall_mem_cons.mpr ⟨X577.down, List.forall_mem_cons.mpr ⟨X578.down, List.forall_mem_cons.mpr ⟨X579.down, List.forall_mem_cons.mpr ⟨X580.down, List.forall_mem_cons.mpr ⟨X581.down, List.forall_mem_cons.mpr ⟨X582.down, List.forall_mem_cons.mpr ⟨X583.down, List.forall_mem_cons.mpr ⟨X584.down, List.forall_mem_cons.mpr ⟨X585.down, List.forall_mem_cons.mpr ⟨X586.down, List.forall_mem_cons.mpr ⟨X587.down, List.forall_mem_cons.mpr ⟨X588.down, List.forall_mem_cons.mpr ⟨X589.down, List.forall_mem_cons.mpr ⟨X590.down, List.forall_mem_cons.mpr ⟨X591.down, List.forall_mem_cons.mpr ⟨X592.down, List.forall_mem_cons.mpr ⟨X593.down, List.forall_mem_cons.mpr ⟨X594.down, List.forall_mem_cons.mpr ⟨X595.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [5, b1, b2, b3])))

private def cover5 : PLift ((allB5).filter liveP = liveL13 ++ (liveL14 ++ (liveL15))) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b1 b2 b3 < 2 * PF 5 b1 b2 b3) (hs : PF 5 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 5 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 5 10 1 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 10 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 1 9 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 9 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 1 1 8 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 8 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 1, 5], [6, 1, 1, 6], [6, 1, 1, 7], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 2, 4], [6, 1, 2, 5], [6, 1, 2, 6], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 3, 3], [6, 1, 3, 4], [6, 1, 3, 5], [6, 1, 4, 1], [6, 1, 4, 2], [6, 1, 4, 3], [6, 1, 4, 4], [6, 1, 5, 1], [6, 1, 5, 2], [6, 1, 5, 3], [6, 1, 6, 1], [6, 1, 6, 2], [6, 1, 7, 1], [6, 1, 7, 2], [6, 1, 8, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 1, 3], [6, 2, 1, 4], [6, 2, 1, 5], [6, 2, 1, 6], [6, 2, 2, 1], [6, 2, 2, 2], [6, 2, 2, 3], [6, 2, 2, 4]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X596.down, List.forall_mem_cons.mpr ⟨X597.down, List.forall_mem_cons.mpr ⟨X598.down, List.forall_mem_cons.mpr ⟨X599.down, List.forall_mem_cons.mpr ⟨X600.down, List.forall_mem_cons.mpr ⟨X601.down, List.forall_mem_cons.mpr ⟨X602.down, List.forall_mem_cons.mpr ⟨X603.down, List.forall_mem_cons.mpr ⟨X604.down, List.forall_mem_cons.mpr ⟨X605.down, List.forall_mem_cons.mpr ⟨X606.down, List.forall_mem_cons.mpr ⟨X607.down, List.forall_mem_cons.mpr ⟨X608.down, List.forall_mem_cons.mpr ⟨X609.down, List.forall_mem_cons.mpr ⟨X610.down, List.forall_mem_cons.mpr ⟨X611.down, List.forall_mem_cons.mpr ⟨X612.down, List.forall_mem_cons.mpr ⟨X613.down, List.forall_mem_cons.mpr ⟨X614.down, List.forall_mem_cons.mpr ⟨X615.down, List.forall_mem_cons.mpr ⟨X616.down, List.forall_mem_cons.mpr ⟨X617.down, List.forall_mem_cons.mpr ⟨X618.down, List.forall_mem_cons.mpr ⟨X619.down, List.forall_mem_cons.mpr ⟨X620.down, List.forall_mem_cons.mpr ⟨X621.down, List.forall_mem_cons.mpr ⟨X622.down, List.forall_mem_cons.mpr ⟨X623.down, List.forall_mem_cons.mpr ⟨X624.down, List.forall_mem_cons.mpr ⟨X625.down, List.forall_mem_cons.mpr ⟨X626.down, List.forall_mem_cons.mpr ⟨X627.down, List.forall_mem_cons.mpr ⟨X628.down, List.forall_mem_cons.mpr ⟨X629.down, List.forall_mem_cons.mpr ⟨X630.down, List.forall_mem_cons.mpr ⟨X631.down, List.forall_mem_cons.mpr ⟨X632.down, List.forall_mem_cons.mpr ⟨X633.down, List.forall_mem_cons.mpr ⟨X634.down, List.forall_mem_cons.mpr ⟨X635.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL17 : List (List ℕ) :=
  [[6, 2, 2, 5], [6, 2, 3, 1], [6, 2, 3, 2], [6, 2, 3, 3], [6, 2, 3, 4], [6, 2, 4, 1], [6, 2, 4, 2], [6, 2, 4, 3], [6, 2, 5, 1], [6, 2, 5, 2], [6, 2, 5, 3], [6, 2, 6, 1], [6, 2, 6, 2], [6, 2, 7, 1], [6, 3, 1, 1], [6, 3, 1, 2], [6, 3, 1, 3], [6, 3, 1, 4], [6, 3, 1, 5], [6, 3, 2, 1], [6, 3, 2, 2], [6, 3, 2, 3], [6, 3, 2, 4], [6, 3, 3, 1], [6, 3, 3, 2], [6, 3, 3, 3], [6, 3, 4, 1], [6, 3, 4, 2], [6, 3, 4, 3], [6, 3, 5, 1], [6, 3, 5, 2], [6, 3, 6, 1], [6, 4, 1, 1], [6, 4, 1, 2], [6, 4, 1, 3], [6, 4, 1, 4], [6, 4, 2, 1], [6, 4, 2, 2], [6, 4, 2, 3], [6, 4, 2, 4]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X636.down, List.forall_mem_cons.mpr ⟨X637.down, List.forall_mem_cons.mpr ⟨X638.down, List.forall_mem_cons.mpr ⟨X639.down, List.forall_mem_cons.mpr ⟨X640.down, List.forall_mem_cons.mpr ⟨X641.down, List.forall_mem_cons.mpr ⟨X642.down, List.forall_mem_cons.mpr ⟨X643.down, List.forall_mem_cons.mpr ⟨X644.down, List.forall_mem_cons.mpr ⟨X645.down, List.forall_mem_cons.mpr ⟨X646.down, List.forall_mem_cons.mpr ⟨X647.down, List.forall_mem_cons.mpr ⟨X648.down, List.forall_mem_cons.mpr ⟨X649.down, List.forall_mem_cons.mpr ⟨X650.down, List.forall_mem_cons.mpr ⟨X651.down, List.forall_mem_cons.mpr ⟨X652.down, List.forall_mem_cons.mpr ⟨X653.down, List.forall_mem_cons.mpr ⟨X654.down, List.forall_mem_cons.mpr ⟨X655.down, List.forall_mem_cons.mpr ⟨X656.down, List.forall_mem_cons.mpr ⟨X657.down, List.forall_mem_cons.mpr ⟨X658.down, List.forall_mem_cons.mpr ⟨X659.down, List.forall_mem_cons.mpr ⟨X660.down, List.forall_mem_cons.mpr ⟨X661.down, List.forall_mem_cons.mpr ⟨X662.down, List.forall_mem_cons.mpr ⟨X663.down, List.forall_mem_cons.mpr ⟨X664.down, List.forall_mem_cons.mpr ⟨X665.down, List.forall_mem_cons.mpr ⟨X666.down, List.forall_mem_cons.mpr ⟨X667.down, List.forall_mem_cons.mpr ⟨X668.down, List.forall_mem_cons.mpr ⟨X669.down, List.forall_mem_cons.mpr ⟨X670.down, List.forall_mem_cons.mpr ⟨X671.down, List.forall_mem_cons.mpr ⟨X672.down, List.forall_mem_cons.mpr ⟨X673.down, List.forall_mem_cons.mpr ⟨X674.down, List.forall_mem_cons.mpr ⟨X675.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL18 : List (List ℕ) :=
  [[6, 4, 3, 1], [6, 4, 3, 2], [6, 4, 3, 3], [6, 4, 4, 1], [6, 4, 4, 2], [6, 4, 5, 1], [6, 5, 1, 1], [6, 5, 1, 2], [6, 5, 1, 3], [6, 5, 1, 4], [6, 5, 2, 1], [6, 5, 2, 2], [6, 5, 2, 3], [6, 5, 3, 1], [6, 5, 3, 2], [6, 5, 4, 1], [6, 6, 1, 1], [6, 6, 1, 2], [6, 6, 1, 3], [6, 6, 2, 1], [6, 6, 2, 2], [6, 6, 3, 1], [6, 7, 1, 1], [6, 7, 1, 2], [6, 7, 2, 1], [6, 8, 1, 1]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X676.down, List.forall_mem_cons.mpr ⟨X677.down, List.forall_mem_cons.mpr ⟨X678.down, List.forall_mem_cons.mpr ⟨X679.down, List.forall_mem_cons.mpr ⟨X680.down, List.forall_mem_cons.mpr ⟨X681.down, List.forall_mem_cons.mpr ⟨X682.down, List.forall_mem_cons.mpr ⟨X683.down, List.forall_mem_cons.mpr ⟨X684.down, List.forall_mem_cons.mpr ⟨X685.down, List.forall_mem_cons.mpr ⟨X686.down, List.forall_mem_cons.mpr ⟨X687.down, List.forall_mem_cons.mpr ⟨X688.down, List.forall_mem_cons.mpr ⟨X689.down, List.forall_mem_cons.mpr ⟨X690.down, List.forall_mem_cons.mpr ⟨X691.down, List.forall_mem_cons.mpr ⟨X692.down, List.forall_mem_cons.mpr ⟨X693.down, List.forall_mem_cons.mpr ⟨X694.down, List.forall_mem_cons.mpr ⟨X695.down, List.forall_mem_cons.mpr ⟨X696.down, List.forall_mem_cons.mpr ⟨X697.down, List.forall_mem_cons.mpr ⟨X698.down, List.forall_mem_cons.mpr ⟨X699.down, List.forall_mem_cons.mpr ⟨X700.down, List.forall_mem_cons.mpr ⟨X701.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [6, b1, b2, b3])))

private def cover6 : PLift ((allB6).filter liveP = liveL16 ++ (liveL17 ++ (liveL18))) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b1 b2 b3 < 2 * PF 6 b1 b2 b3) (hs : PF 6 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 6 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 6 9 1 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 9 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 6 1 9 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 9 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 1 1 8 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 8 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 1, 5], [7, 1, 1, 6], [7, 1, 1, 7], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 2, 4], [7, 1, 2, 5], [7, 1, 2, 6], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 3, 3], [7, 1, 3, 4], [7, 1, 3, 5], [7, 1, 4, 1], [7, 1, 4, 2], [7, 1, 4, 3], [7, 1, 4, 4], [7, 1, 5, 1], [7, 1, 5, 2], [7, 1, 5, 3], [7, 1, 6, 1], [7, 1, 6, 2], [7, 1, 7, 1], [7, 2, 1, 1], [7, 2, 1, 2], [7, 2, 1, 3], [7, 2, 1, 4], [7, 2, 1, 5], [7, 2, 1, 6], [7, 2, 2, 1], [7, 2, 2, 2], [7, 2, 2, 3], [7, 2, 2, 4], [7, 2, 2, 5], [7, 2, 3, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X702.down, List.forall_mem_cons.mpr ⟨X703.down, List.forall_mem_cons.mpr ⟨X704.down, List.forall_mem_cons.mpr ⟨X705.down, List.forall_mem_cons.mpr ⟨X706.down, List.forall_mem_cons.mpr ⟨X707.down, List.forall_mem_cons.mpr ⟨X708.down, List.forall_mem_cons.mpr ⟨X709.down, List.forall_mem_cons.mpr ⟨X710.down, List.forall_mem_cons.mpr ⟨X711.down, List.forall_mem_cons.mpr ⟨X712.down, List.forall_mem_cons.mpr ⟨X713.down, List.forall_mem_cons.mpr ⟨X714.down, List.forall_mem_cons.mpr ⟨X715.down, List.forall_mem_cons.mpr ⟨X716.down, List.forall_mem_cons.mpr ⟨X717.down, List.forall_mem_cons.mpr ⟨X718.down, List.forall_mem_cons.mpr ⟨X719.down, List.forall_mem_cons.mpr ⟨X720.down, List.forall_mem_cons.mpr ⟨X721.down, List.forall_mem_cons.mpr ⟨X722.down, List.forall_mem_cons.mpr ⟨X723.down, List.forall_mem_cons.mpr ⟨X724.down, List.forall_mem_cons.mpr ⟨X725.down, List.forall_mem_cons.mpr ⟨X726.down, List.forall_mem_cons.mpr ⟨X727.down, List.forall_mem_cons.mpr ⟨X728.down, List.forall_mem_cons.mpr ⟨X729.down, List.forall_mem_cons.mpr ⟨X730.down, List.forall_mem_cons.mpr ⟨X731.down, List.forall_mem_cons.mpr ⟨X732.down, List.forall_mem_cons.mpr ⟨X733.down, List.forall_mem_cons.mpr ⟨X734.down, List.forall_mem_cons.mpr ⟨X735.down, List.forall_mem_cons.mpr ⟨X736.down, List.forall_mem_cons.mpr ⟨X737.down, List.forall_mem_cons.mpr ⟨X738.down, List.forall_mem_cons.mpr ⟨X739.down, List.forall_mem_cons.mpr ⟨X740.down, List.forall_mem_cons.mpr ⟨X741.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL20 : List (List ℕ) :=
  [[7, 2, 3, 2], [7, 2, 3, 3], [7, 2, 3, 4], [7, 2, 4, 1], [7, 2, 4, 2], [7, 2, 4, 3], [7, 2, 5, 1], [7, 2, 5, 2], [7, 2, 6, 1], [7, 3, 1, 1], [7, 3, 1, 2], [7, 3, 1, 3], [7, 3, 1, 4], [7, 3, 1, 5], [7, 3, 2, 1], [7, 3, 2, 2], [7, 3, 2, 3], [7, 3, 2, 4], [7, 3, 3, 1], [7, 3, 3, 2], [7, 3, 3, 3], [7, 3, 4, 1], [7, 3, 4, 2], [7, 3, 5, 1], [7, 4, 1, 1], [7, 4, 1, 2], [7, 4, 1, 3], [7, 4, 1, 4], [7, 4, 2, 1], [7, 4, 2, 2], [7, 4, 2, 3], [7, 4, 3, 1], [7, 4, 3, 2], [7, 4, 4, 1], [7, 5, 1, 1], [7, 5, 1, 2], [7, 5, 1, 3], [7, 5, 2, 1], [7, 5, 2, 2], [7, 5, 3, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X742.down, List.forall_mem_cons.mpr ⟨X743.down, List.forall_mem_cons.mpr ⟨X744.down, List.forall_mem_cons.mpr ⟨X745.down, List.forall_mem_cons.mpr ⟨X746.down, List.forall_mem_cons.mpr ⟨X747.down, List.forall_mem_cons.mpr ⟨X748.down, List.forall_mem_cons.mpr ⟨X749.down, List.forall_mem_cons.mpr ⟨X750.down, List.forall_mem_cons.mpr ⟨X751.down, List.forall_mem_cons.mpr ⟨X752.down, List.forall_mem_cons.mpr ⟨X753.down, List.forall_mem_cons.mpr ⟨X754.down, List.forall_mem_cons.mpr ⟨X755.down, List.forall_mem_cons.mpr ⟨X756.down, List.forall_mem_cons.mpr ⟨X757.down, List.forall_mem_cons.mpr ⟨X758.down, List.forall_mem_cons.mpr ⟨X759.down, List.forall_mem_cons.mpr ⟨X760.down, List.forall_mem_cons.mpr ⟨X761.down, List.forall_mem_cons.mpr ⟨X762.down, List.forall_mem_cons.mpr ⟨X763.down, List.forall_mem_cons.mpr ⟨X764.down, List.forall_mem_cons.mpr ⟨X765.down, List.forall_mem_cons.mpr ⟨X766.down, List.forall_mem_cons.mpr ⟨X767.down, List.forall_mem_cons.mpr ⟨X768.down, List.forall_mem_cons.mpr ⟨X769.down, List.forall_mem_cons.mpr ⟨X770.down, List.forall_mem_cons.mpr ⟨X771.down, List.forall_mem_cons.mpr ⟨X772.down, List.forall_mem_cons.mpr ⟨X773.down, List.forall_mem_cons.mpr ⟨X774.down, List.forall_mem_cons.mpr ⟨X775.down, List.forall_mem_cons.mpr ⟨X776.down, List.forall_mem_cons.mpr ⟨X777.down, List.forall_mem_cons.mpr ⟨X778.down, List.forall_mem_cons.mpr ⟨X779.down, List.forall_mem_cons.mpr ⟨X780.down, List.forall_mem_cons.mpr ⟨X781.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL21 : List (List ℕ) :=
  [[7, 6, 1, 1], [7, 6, 1, 2], [7, 6, 2, 1], [7, 6, 3, 1], [7, 7, 1, 1], [7, 7, 1, 2], [7, 7, 2, 1], [7, 8, 1, 1]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X782.down, List.forall_mem_cons.mpr ⟨X783.down, List.forall_mem_cons.mpr ⟨X784.down, List.forall_mem_cons.mpr ⟨X785.down, List.forall_mem_cons.mpr ⟨X786.down, List.forall_mem_cons.mpr ⟨X787.down, List.forall_mem_cons.mpr ⟨X788.down, List.forall_mem_cons.mpr ⟨X789.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 7).map (fun b3 => [7, b1, b2, b3])))

private def cover7 : PLift ((allB7).filter liveP = liveL19 ++ (liveL20 ++ (liveL21))) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b1 b2 b3 < 2 * PF 7 b1 b2 b3) (hs : PF 7 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 7 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 7 9 1 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 9 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 1 8 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 8 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 1 1 8 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 8 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [7, b1, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b1, b2, b3] ∈ liveL19 ++ (liveL20 ++ (liveL21)) := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC19 [7, b1, b2, b3] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC20 [7, b1, b2, b3] h
  exact LC21 [7, b1, b2, b3] hlv

private def liveL22 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 1, 5], [8, 1, 1, 6], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 2, 4], [8, 1, 2, 5], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 3, 3], [8, 1, 3, 4], [8, 1, 4, 1], [8, 1, 4, 2], [8, 1, 4, 3], [8, 1, 5, 1], [8, 1, 5, 2], [8, 1, 5, 3], [8, 1, 6, 1], [8, 1, 6, 2], [8, 1, 7, 1], [8, 2, 1, 1], [8, 2, 1, 2], [8, 2, 1, 3], [8, 2, 1, 4], [8, 2, 1, 5], [8, 2, 2, 1], [8, 2, 2, 2], [8, 2, 2, 3], [8, 2, 2, 4], [8, 2, 3, 1], [8, 2, 3, 2], [8, 2, 3, 3], [8, 2, 3, 4], [8, 2, 4, 1], [8, 2, 4, 2], [8, 2, 4, 3]]

private lemma LC22 : ∀ l ∈ liveL22, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X790.down, List.forall_mem_cons.mpr ⟨X791.down, List.forall_mem_cons.mpr ⟨X792.down, List.forall_mem_cons.mpr ⟨X793.down, List.forall_mem_cons.mpr ⟨X794.down, List.forall_mem_cons.mpr ⟨X795.down, List.forall_mem_cons.mpr ⟨X796.down, List.forall_mem_cons.mpr ⟨X797.down, List.forall_mem_cons.mpr ⟨X798.down, List.forall_mem_cons.mpr ⟨X799.down, List.forall_mem_cons.mpr ⟨X800.down, List.forall_mem_cons.mpr ⟨X801.down, List.forall_mem_cons.mpr ⟨X802.down, List.forall_mem_cons.mpr ⟨X803.down, List.forall_mem_cons.mpr ⟨X804.down, List.forall_mem_cons.mpr ⟨X805.down, List.forall_mem_cons.mpr ⟨X806.down, List.forall_mem_cons.mpr ⟨X807.down, List.forall_mem_cons.mpr ⟨X808.down, List.forall_mem_cons.mpr ⟨X809.down, List.forall_mem_cons.mpr ⟨X810.down, List.forall_mem_cons.mpr ⟨X811.down, List.forall_mem_cons.mpr ⟨X812.down, List.forall_mem_cons.mpr ⟨X813.down, List.forall_mem_cons.mpr ⟨X814.down, List.forall_mem_cons.mpr ⟨X815.down, List.forall_mem_cons.mpr ⟨X816.down, List.forall_mem_cons.mpr ⟨X817.down, List.forall_mem_cons.mpr ⟨X818.down, List.forall_mem_cons.mpr ⟨X819.down, List.forall_mem_cons.mpr ⟨X820.down, List.forall_mem_cons.mpr ⟨X821.down, List.forall_mem_cons.mpr ⟨X822.down, List.forall_mem_cons.mpr ⟨X823.down, List.forall_mem_cons.mpr ⟨X824.down, List.forall_mem_cons.mpr ⟨X825.down, List.forall_mem_cons.mpr ⟨X826.down, List.forall_mem_cons.mpr ⟨X827.down, List.forall_mem_cons.mpr ⟨X828.down, List.forall_mem_cons.mpr ⟨X829.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL23 : List (List ℕ) :=
  [[8, 2, 5, 1], [8, 2, 5, 2], [8, 2, 6, 1], [8, 3, 1, 1], [8, 3, 1, 2], [8, 3, 1, 3], [8, 3, 1, 4], [8, 3, 1, 5], [8, 3, 2, 1], [8, 3, 2, 2], [8, 3, 2, 3], [8, 3, 2, 4], [8, 3, 3, 1], [8, 3, 3, 2], [8, 3, 3, 3], [8, 3, 4, 1], [8, 3, 4, 2], [8, 3, 5, 1], [8, 4, 1, 1], [8, 4, 1, 2], [8, 4, 1, 3], [8, 4, 1, 4], [8, 4, 2, 1], [8, 4, 2, 2], [8, 4, 2, 3], [8, 4, 3, 1], [8, 4, 3, 2], [8, 4, 4, 1], [8, 5, 1, 1], [8, 5, 1, 2], [8, 5, 1, 3], [8, 5, 2, 1], [8, 5, 2, 2], [8, 5, 3, 1], [8, 6, 1, 1], [8, 6, 1, 2], [8, 6, 2, 1], [8, 7, 1, 1]]

private lemma LC23 : ∀ l ∈ liveL23, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X830.down, List.forall_mem_cons.mpr ⟨X831.down, List.forall_mem_cons.mpr ⟨X832.down, List.forall_mem_cons.mpr ⟨X833.down, List.forall_mem_cons.mpr ⟨X834.down, List.forall_mem_cons.mpr ⟨X835.down, List.forall_mem_cons.mpr ⟨X836.down, List.forall_mem_cons.mpr ⟨X837.down, List.forall_mem_cons.mpr ⟨X838.down, List.forall_mem_cons.mpr ⟨X839.down, List.forall_mem_cons.mpr ⟨X840.down, List.forall_mem_cons.mpr ⟨X841.down, List.forall_mem_cons.mpr ⟨X842.down, List.forall_mem_cons.mpr ⟨X843.down, List.forall_mem_cons.mpr ⟨X844.down, List.forall_mem_cons.mpr ⟨X845.down, List.forall_mem_cons.mpr ⟨X846.down, List.forall_mem_cons.mpr ⟨X847.down, List.forall_mem_cons.mpr ⟨X848.down, List.forall_mem_cons.mpr ⟨X849.down, List.forall_mem_cons.mpr ⟨X850.down, List.forall_mem_cons.mpr ⟨X851.down, List.forall_mem_cons.mpr ⟨X852.down, List.forall_mem_cons.mpr ⟨X853.down, List.forall_mem_cons.mpr ⟨X854.down, List.forall_mem_cons.mpr ⟨X855.down, List.forall_mem_cons.mpr ⟨X856.down, List.forall_mem_cons.mpr ⟨X857.down, List.forall_mem_cons.mpr ⟨X858.down, List.forall_mem_cons.mpr ⟨X859.down, List.forall_mem_cons.mpr ⟨X860.down, List.forall_mem_cons.mpr ⟨X861.down, List.forall_mem_cons.mpr ⟨X862.down, List.forall_mem_cons.mpr ⟨X863.down, List.forall_mem_cons.mpr ⟨X864.down, List.forall_mem_cons.mpr ⟨X865.down, List.forall_mem_cons.mpr ⟨X866.down, List.forall_mem_cons.mpr ⟨X867.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [8, b1, b2, b3])))

private def cover8 : PLift ((allB8).filter liveP = liveL22 ++ (liveL23)) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b1 b2 b3 < 2 * PF 8 b1 b2 b3) (hs : PF 8 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 8 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 8 1 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 8 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 1 8 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 8 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 1 1 7 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 7 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [8, b1, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b1, b2, b3] ∈ liveL22 ++ (liveL23) := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC22 [8, b1, b2, b3] h
  exact LC23 [8, b1, b2, b3] hlv

private def liveL24 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 1, 4], [9, 1, 1, 5], [9, 1, 1, 6], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 2, 3], [9, 1, 2, 4], [9, 1, 2, 5], [9, 1, 3, 1], [9, 1, 3, 2], [9, 1, 3, 3], [9, 1, 3, 4], [9, 1, 4, 1], [9, 1, 4, 2], [9, 1, 4, 3], [9, 1, 5, 1], [9, 1, 5, 2], [9, 1, 6, 1], [9, 2, 1, 1], [9, 2, 1, 2], [9, 2, 1, 3], [9, 2, 1, 4], [9, 2, 1, 5], [9, 2, 2, 1], [9, 2, 2, 2], [9, 2, 2, 3], [9, 2, 2, 4], [9, 2, 3, 1], [9, 2, 3, 2], [9, 2, 3, 3], [9, 2, 4, 1], [9, 2, 4, 2], [9, 2, 5, 1], [9, 3, 1, 1], [9, 3, 1, 2], [9, 3, 1, 3], [9, 3, 1, 4]]

private lemma LC24 : ∀ l ∈ liveL24, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X868.down, List.forall_mem_cons.mpr ⟨X869.down, List.forall_mem_cons.mpr ⟨X870.down, List.forall_mem_cons.mpr ⟨X871.down, List.forall_mem_cons.mpr ⟨X872.down, List.forall_mem_cons.mpr ⟨X873.down, List.forall_mem_cons.mpr ⟨X874.down, List.forall_mem_cons.mpr ⟨X875.down, List.forall_mem_cons.mpr ⟨X876.down, List.forall_mem_cons.mpr ⟨X877.down, List.forall_mem_cons.mpr ⟨X878.down, List.forall_mem_cons.mpr ⟨X879.down, List.forall_mem_cons.mpr ⟨X880.down, List.forall_mem_cons.mpr ⟨X881.down, List.forall_mem_cons.mpr ⟨X882.down, List.forall_mem_cons.mpr ⟨X883.down, List.forall_mem_cons.mpr ⟨X884.down, List.forall_mem_cons.mpr ⟨X885.down, List.forall_mem_cons.mpr ⟨X886.down, List.forall_mem_cons.mpr ⟨X887.down, List.forall_mem_cons.mpr ⟨X888.down, List.forall_mem_cons.mpr ⟨X889.down, List.forall_mem_cons.mpr ⟨X890.down, List.forall_mem_cons.mpr ⟨X891.down, List.forall_mem_cons.mpr ⟨X892.down, List.forall_mem_cons.mpr ⟨X893.down, List.forall_mem_cons.mpr ⟨X894.down, List.forall_mem_cons.mpr ⟨X895.down, List.forall_mem_cons.mpr ⟨X896.down, List.forall_mem_cons.mpr ⟨X897.down, List.forall_mem_cons.mpr ⟨X898.down, List.forall_mem_cons.mpr ⟨X899.down, List.forall_mem_cons.mpr ⟨X900.down, List.forall_mem_cons.mpr ⟨X901.down, List.forall_mem_cons.mpr ⟨X902.down, List.forall_mem_cons.mpr ⟨X903.down, List.forall_mem_cons.mpr ⟨X904.down, List.forall_mem_cons.mpr ⟨X905.down, List.forall_mem_cons.mpr ⟨X906.down, List.forall_mem_cons.mpr ⟨X907.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL25 : List (List ℕ) :=
  [[9, 3, 2, 1], [9, 3, 2, 2], [9, 3, 2, 3], [9, 3, 3, 1], [9, 3, 3, 2], [9, 3, 4, 1], [9, 4, 1, 1], [9, 4, 1, 2], [9, 4, 1, 3], [9, 4, 2, 1], [9, 4, 2, 2], [9, 4, 3, 1], [9, 4, 4, 1], [9, 5, 1, 1], [9, 5, 1, 2], [9, 5, 2, 1], [9, 5, 2, 2], [9, 5, 3, 1], [9, 6, 1, 1], [9, 6, 1, 2], [9, 6, 2, 1], [9, 7, 1, 1]]

private lemma LC25 : ∀ l ∈ liveL25, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X908.down, List.forall_mem_cons.mpr ⟨X909.down, List.forall_mem_cons.mpr ⟨X910.down, List.forall_mem_cons.mpr ⟨X911.down, List.forall_mem_cons.mpr ⟨X912.down, List.forall_mem_cons.mpr ⟨X913.down, List.forall_mem_cons.mpr ⟨X914.down, List.forall_mem_cons.mpr ⟨X915.down, List.forall_mem_cons.mpr ⟨X916.down, List.forall_mem_cons.mpr ⟨X917.down, List.forall_mem_cons.mpr ⟨X918.down, List.forall_mem_cons.mpr ⟨X919.down, List.forall_mem_cons.mpr ⟨X920.down, List.forall_mem_cons.mpr ⟨X921.down, List.forall_mem_cons.mpr ⟨X922.down, List.forall_mem_cons.mpr ⟨X923.down, List.forall_mem_cons.mpr ⟨X924.down, List.forall_mem_cons.mpr ⟨X925.down, List.forall_mem_cons.mpr ⟨X926.down, List.forall_mem_cons.mpr ⟨X927.down, List.forall_mem_cons.mpr ⟨X928.down, List.forall_mem_cons.mpr ⟨X929.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [9, b1, b2, b3])))

private def cover9 : PLift ((allB9).filter liveP = liveL24 ++ (liveL25)) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b1 b2 b3 < 2 * PF 9 b1 b2 b3) (hs : PF 9 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 9 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 9 8 1 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 8 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 1 7 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 7 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 1 1 7 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 7 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [9, b1, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b1, b2, b3] ∈ liveL24 ++ (liveL25) := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC24 [9, b1, b2, b3] h
  exact LC25 [9, b1, b2, b3] hlv

private def liveL26 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 1, 4], [10, 1, 1, 5], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 2, 3], [10, 1, 2, 4], [10, 1, 2, 5], [10, 1, 3, 1], [10, 1, 3, 2], [10, 1, 3, 3], [10, 1, 3, 4], [10, 1, 4, 1], [10, 1, 4, 2], [10, 1, 4, 3], [10, 1, 5, 1], [10, 1, 5, 2], [10, 1, 6, 1], [10, 2, 1, 1], [10, 2, 1, 2], [10, 2, 1, 3], [10, 2, 1, 4], [10, 2, 1, 5], [10, 2, 2, 1], [10, 2, 2, 2], [10, 2, 2, 3], [10, 2, 2, 4], [10, 2, 3, 1], [10, 2, 3, 2], [10, 2, 3, 3], [10, 2, 4, 1], [10, 2, 4, 2], [10, 2, 5, 1], [10, 3, 1, 1], [10, 3, 1, 2], [10, 3, 1, 3], [10, 3, 1, 4], [10, 3, 2, 1]]

private lemma LC26 : ∀ l ∈ liveL26, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X930.down, List.forall_mem_cons.mpr ⟨X931.down, List.forall_mem_cons.mpr ⟨X932.down, List.forall_mem_cons.mpr ⟨X933.down, List.forall_mem_cons.mpr ⟨X934.down, List.forall_mem_cons.mpr ⟨X935.down, List.forall_mem_cons.mpr ⟨X936.down, List.forall_mem_cons.mpr ⟨X937.down, List.forall_mem_cons.mpr ⟨X938.down, List.forall_mem_cons.mpr ⟨X939.down, List.forall_mem_cons.mpr ⟨X940.down, List.forall_mem_cons.mpr ⟨X941.down, List.forall_mem_cons.mpr ⟨X942.down, List.forall_mem_cons.mpr ⟨X943.down, List.forall_mem_cons.mpr ⟨X944.down, List.forall_mem_cons.mpr ⟨X945.down, List.forall_mem_cons.mpr ⟨X946.down, List.forall_mem_cons.mpr ⟨X947.down, List.forall_mem_cons.mpr ⟨X948.down, List.forall_mem_cons.mpr ⟨X949.down, List.forall_mem_cons.mpr ⟨X950.down, List.forall_mem_cons.mpr ⟨X951.down, List.forall_mem_cons.mpr ⟨X952.down, List.forall_mem_cons.mpr ⟨X953.down, List.forall_mem_cons.mpr ⟨X954.down, List.forall_mem_cons.mpr ⟨X955.down, List.forall_mem_cons.mpr ⟨X956.down, List.forall_mem_cons.mpr ⟨X957.down, List.forall_mem_cons.mpr ⟨X958.down, List.forall_mem_cons.mpr ⟨X959.down, List.forall_mem_cons.mpr ⟨X960.down, List.forall_mem_cons.mpr ⟨X961.down, List.forall_mem_cons.mpr ⟨X962.down, List.forall_mem_cons.mpr ⟨X963.down, List.forall_mem_cons.mpr ⟨X964.down, List.forall_mem_cons.mpr ⟨X965.down, List.forall_mem_cons.mpr ⟨X966.down, List.forall_mem_cons.mpr ⟨X967.down, List.forall_mem_cons.mpr ⟨X968.down, List.forall_mem_cons.mpr ⟨X969.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL27 : List (List ℕ) :=
  [[10, 3, 2, 2], [10, 3, 2, 3], [10, 3, 3, 1], [10, 3, 3, 2], [10, 3, 4, 1], [10, 4, 1, 1], [10, 4, 1, 2], [10, 4, 1, 3], [10, 4, 2, 1], [10, 4, 2, 2], [10, 4, 3, 1], [10, 5, 1, 1], [10, 5, 1, 2], [10, 5, 2, 1], [10, 6, 1, 1]]

private lemma LC27 : ∀ l ∈ liveL27, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X970.down, List.forall_mem_cons.mpr ⟨X971.down, List.forall_mem_cons.mpr ⟨X972.down, List.forall_mem_cons.mpr ⟨X973.down, List.forall_mem_cons.mpr ⟨X974.down, List.forall_mem_cons.mpr ⟨X975.down, List.forall_mem_cons.mpr ⟨X976.down, List.forall_mem_cons.mpr ⟨X977.down, List.forall_mem_cons.mpr ⟨X978.down, List.forall_mem_cons.mpr ⟨X979.down, List.forall_mem_cons.mpr ⟨X980.down, List.forall_mem_cons.mpr ⟨X981.down, List.forall_mem_cons.mpr ⟨X982.down, List.forall_mem_cons.mpr ⟨X983.down, List.forall_mem_cons.mpr ⟨X984.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [10, b1, b2, b3])))

private def cover10 : PLift ((allB10).filter liveP = liveL26 ++ (liveL27)) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b1 b2 b3 < 2 * PF 10 b1 b2 b3) (hs : PF 10 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 10 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 10 7 1 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 7 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 10 1 7 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 7 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 1 1 6 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 6 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [10, b1, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b1, b2, b3] ∈ liveL26 ++ (liveL27) := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC26 [10, b1, b2, b3] h
  exact LC27 [10, b1, b2, b3] hlv

private def liveL28 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 1, 4], [11, 1, 1, 5], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 2, 3], [11, 1, 2, 4], [11, 1, 3, 1], [11, 1, 3, 2], [11, 1, 3, 3], [11, 1, 4, 1], [11, 1, 4, 2], [11, 1, 5, 1], [11, 1, 6, 1], [11, 2, 1, 1], [11, 2, 1, 2], [11, 2, 1, 3], [11, 2, 1, 4], [11, 2, 2, 1], [11, 2, 2, 2], [11, 2, 2, 3], [11, 2, 3, 1], [11, 2, 3, 2], [11, 2, 4, 1], [11, 2, 5, 1], [11, 3, 1, 1], [11, 3, 1, 2], [11, 3, 1, 3], [11, 3, 2, 1], [11, 3, 2, 2], [11, 3, 3, 1], [11, 3, 3, 2], [11, 3, 4, 1], [11, 4, 1, 1], [11, 4, 1, 2], [11, 4, 2, 1], [11, 4, 2, 2], [11, 4, 3, 1]]

private lemma LC28 : ∀ l ∈ liveL28, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X985.down, List.forall_mem_cons.mpr ⟨X986.down, List.forall_mem_cons.mpr ⟨X987.down, List.forall_mem_cons.mpr ⟨X988.down, List.forall_mem_cons.mpr ⟨X989.down, List.forall_mem_cons.mpr ⟨X990.down, List.forall_mem_cons.mpr ⟨X991.down, List.forall_mem_cons.mpr ⟨X992.down, List.forall_mem_cons.mpr ⟨X993.down, List.forall_mem_cons.mpr ⟨X994.down, List.forall_mem_cons.mpr ⟨X995.down, List.forall_mem_cons.mpr ⟨X996.down, List.forall_mem_cons.mpr ⟨X997.down, List.forall_mem_cons.mpr ⟨X998.down, List.forall_mem_cons.mpr ⟨X999.down, List.forall_mem_cons.mpr ⟨X1000.down, List.forall_mem_cons.mpr ⟨X1001.down, List.forall_mem_cons.mpr ⟨X1002.down, List.forall_mem_cons.mpr ⟨X1003.down, List.forall_mem_cons.mpr ⟨X1004.down, List.forall_mem_cons.mpr ⟨X1005.down, List.forall_mem_cons.mpr ⟨X1006.down, List.forall_mem_cons.mpr ⟨X1007.down, List.forall_mem_cons.mpr ⟨X1008.down, List.forall_mem_cons.mpr ⟨X1009.down, List.forall_mem_cons.mpr ⟨X1010.down, List.forall_mem_cons.mpr ⟨X1011.down, List.forall_mem_cons.mpr ⟨X1012.down, List.forall_mem_cons.mpr ⟨X1013.down, List.forall_mem_cons.mpr ⟨X1014.down, List.forall_mem_cons.mpr ⟨X1015.down, List.forall_mem_cons.mpr ⟨X1016.down, List.forall_mem_cons.mpr ⟨X1017.down, List.forall_mem_cons.mpr ⟨X1018.down, List.forall_mem_cons.mpr ⟨X1019.down, List.forall_mem_cons.mpr ⟨X1020.down, List.forall_mem_cons.mpr ⟨X1021.down, List.forall_mem_cons.mpr ⟨X1022.down, List.forall_mem_cons.mpr ⟨X1023.down, List.forall_mem_cons.mpr ⟨X1024.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL29 : List (List ℕ) :=
  [[11, 5, 1, 1], [11, 5, 1, 2], [11, 5, 2, 1], [11, 6, 1, 1]]

private lemma LC29 : ∀ l ∈ liveL29, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1025.down, List.forall_mem_cons.mpr ⟨X1026.down, List.forall_mem_cons.mpr ⟨X1027.down, List.forall_mem_cons.mpr ⟨X1028.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [11, b1, b2, b3])))

private def cover11 : PLift ((allB11).filter liveP = liveL28 ++ (liveL29)) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b1 b2 b3 < 2 * PF 11 b1 b2 b3) (hs : PF 11 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 11 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 11 7 1 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 7 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 11 1 7 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 7 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 1 1 6 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 6 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [11, b1, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b1, b2, b3] ∈ liveL28 ++ (liveL29) := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC28 [11, b1, b2, b3] h
  exact LC29 [11, b1, b2, b3] hlv

private def liveL30 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 1, 3], [12, 1, 1, 4], [12, 1, 1, 5], [12, 1, 2, 1], [12, 1, 2, 2], [12, 1, 2, 3], [12, 1, 2, 4], [12, 1, 3, 1], [12, 1, 3, 2], [12, 1, 3, 3], [12, 1, 4, 1], [12, 1, 4, 2], [12, 1, 5, 1], [12, 2, 1, 1], [12, 2, 1, 2], [12, 2, 1, 3], [12, 2, 1, 4], [12, 2, 2, 1], [12, 2, 2, 2], [12, 2, 2, 3], [12, 2, 3, 1], [12, 2, 3, 2], [12, 2, 4, 1], [12, 3, 1, 1], [12, 3, 1, 2], [12, 3, 1, 3], [12, 3, 2, 1], [12, 3, 2, 2], [12, 3, 3, 1], [12, 4, 1, 1], [12, 4, 1, 2], [12, 4, 2, 1], [12, 5, 1, 1]]

private lemma LC30 : ∀ l ∈ liveL30, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1029.down, List.forall_mem_cons.mpr ⟨X1030.down, List.forall_mem_cons.mpr ⟨X1031.down, List.forall_mem_cons.mpr ⟨X1032.down, List.forall_mem_cons.mpr ⟨X1033.down, List.forall_mem_cons.mpr ⟨X1034.down, List.forall_mem_cons.mpr ⟨X1035.down, List.forall_mem_cons.mpr ⟨X1036.down, List.forall_mem_cons.mpr ⟨X1037.down, List.forall_mem_cons.mpr ⟨X1038.down, List.forall_mem_cons.mpr ⟨X1039.down, List.forall_mem_cons.mpr ⟨X1040.down, List.forall_mem_cons.mpr ⟨X1041.down, List.forall_mem_cons.mpr ⟨X1042.down, List.forall_mem_cons.mpr ⟨X1043.down, List.forall_mem_cons.mpr ⟨X1044.down, List.forall_mem_cons.mpr ⟨X1045.down, List.forall_mem_cons.mpr ⟨X1046.down, List.forall_mem_cons.mpr ⟨X1047.down, List.forall_mem_cons.mpr ⟨X1048.down, List.forall_mem_cons.mpr ⟨X1049.down, List.forall_mem_cons.mpr ⟨X1050.down, List.forall_mem_cons.mpr ⟨X1051.down, List.forall_mem_cons.mpr ⟨X1052.down, List.forall_mem_cons.mpr ⟨X1053.down, List.forall_mem_cons.mpr ⟨X1054.down, List.forall_mem_cons.mpr ⟨X1055.down, List.forall_mem_cons.mpr ⟨X1056.down, List.forall_mem_cons.mpr ⟨X1057.down, List.forall_mem_cons.mpr ⟨X1058.down, List.forall_mem_cons.mpr ⟨X1059.down, List.forall_mem_cons.mpr ⟨X1060.down, List.forall_mem_cons.mpr ⟨X1061.down, List.forall_mem_cons.mpr ⟨X1062.down, List.forall_mem_cons.mpr ⟨X1063.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [12, b1, b2, b3])))

private def cover12 : PLift ((allB12).filter liveP = liveL30) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b1 b2 b3 < 2 * PF 12 b1 b2 b3) (hs : PF 12 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 12 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 6 1 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 6 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 1 6 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 6 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 1 1 6 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 6 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [12, b1, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b1, b2, b3] ∈ liveL30 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC30 [12, b1, b2, b3] hlv

private def liveL31 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 1, 3], [13, 1, 1, 4], [13, 1, 2, 1], [13, 1, 2, 2], [13, 1, 2, 3], [13, 1, 3, 1], [13, 1, 3, 2], [13, 1, 4, 1], [13, 1, 4, 2], [13, 1, 5, 1], [13, 2, 1, 1], [13, 2, 1, 2], [13, 2, 1, 3], [13, 2, 2, 1], [13, 2, 2, 2], [13, 2, 2, 3], [13, 2, 3, 1], [13, 2, 3, 2], [13, 2, 4, 1], [13, 3, 1, 1], [13, 3, 1, 2], [13, 3, 1, 3], [13, 3, 2, 1], [13, 3, 2, 2], [13, 3, 3, 1], [13, 4, 1, 1], [13, 4, 1, 2], [13, 4, 2, 1], [13, 5, 1, 1]]

private lemma LC31 : ∀ l ∈ liveL31, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1064.down, List.forall_mem_cons.mpr ⟨X1065.down, List.forall_mem_cons.mpr ⟨X1066.down, List.forall_mem_cons.mpr ⟨X1067.down, List.forall_mem_cons.mpr ⟨X1068.down, List.forall_mem_cons.mpr ⟨X1069.down, List.forall_mem_cons.mpr ⟨X1070.down, List.forall_mem_cons.mpr ⟨X1071.down, List.forall_mem_cons.mpr ⟨X1072.down, List.forall_mem_cons.mpr ⟨X1073.down, List.forall_mem_cons.mpr ⟨X1074.down, List.forall_mem_cons.mpr ⟨X1075.down, List.forall_mem_cons.mpr ⟨X1076.down, List.forall_mem_cons.mpr ⟨X1077.down, List.forall_mem_cons.mpr ⟨X1078.down, List.forall_mem_cons.mpr ⟨X1079.down, List.forall_mem_cons.mpr ⟨X1080.down, List.forall_mem_cons.mpr ⟨X1081.down, List.forall_mem_cons.mpr ⟨X1082.down, List.forall_mem_cons.mpr ⟨X1083.down, List.forall_mem_cons.mpr ⟨X1084.down, List.forall_mem_cons.mpr ⟨X1085.down, List.forall_mem_cons.mpr ⟨X1086.down, List.forall_mem_cons.mpr ⟨X1087.down, List.forall_mem_cons.mpr ⟨X1088.down, List.forall_mem_cons.mpr ⟨X1089.down, List.forall_mem_cons.mpr ⟨X1090.down, List.forall_mem_cons.mpr ⟨X1091.down, List.forall_mem_cons.mpr ⟨X1092.down, List.forall_mem_cons.mpr ⟨X1093.down, List.forall_mem_cons.mpr ⟨X1094.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [13, b1, b2, b3])))

private def cover13 : PLift ((allB13).filter liveP = liveL31) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b1 b2 b3 < 2 * PF 13 b1 b2 b3) (hs : PF 13 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 13 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 13 6 1 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 6 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 13 1 6 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 6 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 13 1 1 5 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 5 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [13, b1, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b1, b2, b3] ∈ liveL31 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC31 [13, b1, b2, b3] hlv

private def liveL32 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 1, 1, 2], [14, 1, 1, 3], [14, 1, 1, 4], [14, 1, 2, 1], [14, 1, 2, 2], [14, 1, 2, 3], [14, 1, 3, 1], [14, 1, 3, 2], [14, 1, 4, 1], [14, 2, 1, 1], [14, 2, 1, 2], [14, 2, 1, 3], [14, 2, 2, 1], [14, 2, 2, 2], [14, 2, 3, 1], [14, 3, 1, 1], [14, 3, 1, 2], [14, 3, 2, 1], [14, 4, 1, 1]]

private lemma LC32 : ∀ l ∈ liveL32, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1095.down, List.forall_mem_cons.mpr ⟨X1096.down, List.forall_mem_cons.mpr ⟨X1097.down, List.forall_mem_cons.mpr ⟨X1098.down, List.forall_mem_cons.mpr ⟨X1099.down, List.forall_mem_cons.mpr ⟨X1100.down, List.forall_mem_cons.mpr ⟨X1101.down, List.forall_mem_cons.mpr ⟨X1102.down, List.forall_mem_cons.mpr ⟨X1103.down, List.forall_mem_cons.mpr ⟨X1104.down, List.forall_mem_cons.mpr ⟨X1105.down, List.forall_mem_cons.mpr ⟨X1106.down, List.forall_mem_cons.mpr ⟨X1107.down, List.forall_mem_cons.mpr ⟨X1108.down, List.forall_mem_cons.mpr ⟨X1109.down, List.forall_mem_cons.mpr ⟨X1110.down, List.forall_mem_cons.mpr ⟨X1111.down, List.forall_mem_cons.mpr ⟨X1112.down, List.forall_mem_cons.mpr ⟨X1113.down, List.forall_mem_cons.mpr ⟨X1114.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [14, b1, b2, b3])))

private def cover14 : PLift ((allB14).filter liveP = liveL32) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b1 b2 b3 < 2 * PF 14 b1 b2 b3) (hs : PF 14 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 14 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 5 1 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 5 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 1 5 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 5 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 1 1 5 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 5 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [14, b1, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b1, b2, b3] ∈ liveL32 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC32 [14, b1, b2, b3] hlv

private def liveL33 : List (List ℕ) :=
  [[15, 1, 1, 1], [15, 1, 1, 2], [15, 1, 1, 3], [15, 1, 2, 1], [15, 1, 2, 2], [15, 1, 2, 3], [15, 1, 3, 1], [15, 1, 3, 2], [15, 1, 4, 1], [15, 2, 1, 1], [15, 2, 1, 2], [15, 2, 1, 3], [15, 2, 2, 1], [15, 2, 2, 2], [15, 2, 3, 1], [15, 3, 1, 1], [15, 3, 1, 2], [15, 3, 2, 1], [15, 4, 1, 1]]

private lemma LC33 : ∀ l ∈ liveL33, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1115.down, List.forall_mem_cons.mpr ⟨X1116.down, List.forall_mem_cons.mpr ⟨X1117.down, List.forall_mem_cons.mpr ⟨X1118.down, List.forall_mem_cons.mpr ⟨X1119.down, List.forall_mem_cons.mpr ⟨X1120.down, List.forall_mem_cons.mpr ⟨X1121.down, List.forall_mem_cons.mpr ⟨X1122.down, List.forall_mem_cons.mpr ⟨X1123.down, List.forall_mem_cons.mpr ⟨X1124.down, List.forall_mem_cons.mpr ⟨X1125.down, List.forall_mem_cons.mpr ⟨X1126.down, List.forall_mem_cons.mpr ⟨X1127.down, List.forall_mem_cons.mpr ⟨X1128.down, List.forall_mem_cons.mpr ⟨X1129.down, List.forall_mem_cons.mpr ⟨X1130.down, List.forall_mem_cons.mpr ⟨X1131.down, List.forall_mem_cons.mpr ⟨X1132.down, List.forall_mem_cons.mpr ⟨X1133.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [15, b1, b2, b3])))

private def cover15 : PLift ((allB15).filter liveP = liveL33) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b1 b2 b3 < 2 * PF 15 b1 b2 b3) (hs : PF 15 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 15 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 15 5 1 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 5 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 15 1 5 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 5 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 15 1 1 4 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 4 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [15, b1, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b1, b2, b3] ∈ liveL33 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC33 [15, b1, b2, b3] hlv

private def liveL34 : List (List ℕ) :=
  [[16, 1, 1, 1], [16, 1, 1, 2], [16, 1, 1, 3], [16, 1, 2, 1], [16, 1, 2, 2], [16, 1, 3, 1], [16, 2, 1, 1], [16, 2, 1, 2], [16, 2, 2, 1], [16, 3, 1, 1], [16, 4, 1, 1]]

private lemma LC34 : ∀ l ∈ liveL34, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1134.down, List.forall_mem_cons.mpr ⟨X1135.down, List.forall_mem_cons.mpr ⟨X1136.down, List.forall_mem_cons.mpr ⟨X1137.down, List.forall_mem_cons.mpr ⟨X1138.down, List.forall_mem_cons.mpr ⟨X1139.down, List.forall_mem_cons.mpr ⟨X1140.down, List.forall_mem_cons.mpr ⟨X1141.down, List.forall_mem_cons.mpr ⟨X1142.down, List.forall_mem_cons.mpr ⟨X1143.down, List.forall_mem_cons.mpr ⟨X1144.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [16, b1, b2, b3])))

private def cover16 : PLift ((allB16).filter liveP = liveL34) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 16 b1 b2 b3 < 2 * PF 16 b1 b2 b3) (hs : PF 16 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 16 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 16 5 1 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 5 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 16 1 4 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 4 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 16 1 1 4 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 4 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [16, b1, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [16, b1, b2, b3] ∈ liveL34 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC34 [16, b1, b2, b3] hlv

private def liveL35 : List (List ℕ) :=
  [[17, 1, 1, 1], [17, 1, 1, 2], [17, 1, 1, 3], [17, 1, 2, 1], [17, 1, 2, 2], [17, 1, 3, 1], [17, 2, 1, 1], [17, 2, 1, 2], [17, 2, 2, 1], [17, 3, 1, 1]]

private lemma LC35 : ∀ l ∈ liveL35, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1145.down, List.forall_mem_cons.mpr ⟨X1146.down, List.forall_mem_cons.mpr ⟨X1147.down, List.forall_mem_cons.mpr ⟨X1148.down, List.forall_mem_cons.mpr ⟨X1149.down, List.forall_mem_cons.mpr ⟨X1150.down, List.forall_mem_cons.mpr ⟨X1151.down, List.forall_mem_cons.mpr ⟨X1152.down, List.forall_mem_cons.mpr ⟨X1153.down, List.forall_mem_cons.mpr ⟨X1154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [17, b1, b2, b3])))

private def cover17 : PLift ((allB17).filter liveP = liveL35) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 17 b1 b2 b3 < 2 * PF 17 b1 b2 b3) (hs : PF 17 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 17 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 17 4 1 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 4 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 17 1 4 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 4 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 17 1 1 4 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 4 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [17, b1, b2, b3] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [17, b1, b2, b3] ∈ liveL35 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC35 [17, b1, b2, b3] hlv

private def liveL36 : List (List ℕ) :=
  [[18, 1, 1, 1], [18, 1, 1, 2], [18, 1, 2, 1], [18, 1, 3, 1], [18, 2, 1, 1], [18, 2, 2, 1], [18, 3, 1, 1]]

private lemma LC36 : ∀ l ∈ liveL36, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1155.down, List.forall_mem_cons.mpr ⟨X1156.down, List.forall_mem_cons.mpr ⟨X1157.down, List.forall_mem_cons.mpr ⟨X1158.down, List.forall_mem_cons.mpr ⟨X1159.down, List.forall_mem_cons.mpr ⟨X1160.down, List.forall_mem_cons.mpr ⟨X1161.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [18, b1, b2, b3])))

private def cover18 : PLift ((allB18).filter liveP = liveL36) := ⟨by decide +kernel⟩

private lemma boxv18 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 18 b1 b2 b3 < 2 * PF 18 b1 b2 b3) (hs : PF 18 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 18 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 18 4 1 1 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 4 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 18 1 4 1 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 4 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 18 1 1 3 ≤ PF 18 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 1 3 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [18, b1, b2, b3] ∈ allB18 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [18, b1, b2, b3] ∈ liveL36 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC36 [18, b1, b2, b3] hlv

private def liveL37 : List (List ℕ) :=
  [[19, 1, 1, 1], [19, 1, 1, 2], [19, 1, 2, 1], [19, 2, 1, 1]]

private lemma LC37 : ∀ l ∈ liveL37, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1162.down, List.forall_mem_cons.mpr ⟨X1163.down, List.forall_mem_cons.mpr ⟨X1164.down, List.forall_mem_cons.mpr ⟨X1165.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB19 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [19, b1, b2, b3])))

private def cover19 : PLift ((allB19).filter liveP = liveL37) := ⟨by decide +kernel⟩

private lemma boxv19 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 19 b1 b2 b3 < 2 * PF 19 b1 b2 b3) (hs : PF 19 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 19 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 3 1 1 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 3 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 1 3 1 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 3 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 1 1 3 ≤ PF 19 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 1 3 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [19, b1, b2, b3] ∈ allB19 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [19, b1, b2, b3] ∈ liveL37 := by
    rw [← cover19.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC37 [19, b1, b2, b3] hlv

private def liveL38 : List (List ℕ) :=
  [[20, 1, 1, 1], [20, 1, 1, 2], [20, 1, 2, 1], [20, 2, 1, 1]]

private lemma LC38 : ∀ l ∈ liveL38, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1166.down, List.forall_mem_cons.mpr ⟨X1167.down, List.forall_mem_cons.mpr ⟨X1168.down, List.forall_mem_cons.mpr ⟨X1169.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB20 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [20, b1, b2, b3])))

private def cover20 : PLift ((allB20).filter liveP = liveL38) := ⟨by decide +kernel⟩

private lemma boxv20 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 20 b1 b2 b3 < 2 * PF 20 b1 b2 b3) (hs : PF 20 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 20 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 3 1 1 ≤ PF 20 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 3 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 1 3 1 ≤ PF 20 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 3 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 1 1 3 ≤ PF 20 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 1 3 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [20, b1, b2, b3] ∈ allB20 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [20, b1, b2, b3] ∈ liveL38 := by
    rw [← cover20.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC38 [20, b1, b2, b3] hlv

private def liveL39 : List (List ℕ) :=
  [[21, 1, 1, 1]]

private lemma LC39 : ∀ l ∈ liveL39, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1170.down, fun _ h => nomatch h⟩

private def allB21 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [21, b1, b2, b3])))

private def cover21 : PLift ((allB21).filter liveP = liveL39) := ⟨by decide +kernel⟩

private lemma boxv21 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 21 b1 b2 b3 < 2 * PF 21 b1 b2 b3) (hs : PF 21 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 21 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 21 2 1 1 ≤ PF 21 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 2 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 21 1 2 1 ≤ PF 21 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 1 2 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 21 1 1 2 ≤ PF 21 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 1 1 2 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [21, b1, b2, b3] ∈ allB21 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [21, b1, b2, b3] ∈ liveL39 := by
    rw [← cover21.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC39 [21, b1, b2, b3] hlv

private def liveL40 : List (List ℕ) :=
  [[22, 1, 1, 1]]

private lemma LC40 : ∀ l ∈ liveL40, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X1171.down, fun _ h => nomatch h⟩

private def allB22 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [22, b1, b2, b3])))

private def cover22 : PLift ((allB22).filter liveP = liveL40) := ⟨by decide +kernel⟩

private lemma boxv22 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 22 b1 b2 b3 < 2 * PF 22 b1 b2 b3) (hs : PF 22 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK 22 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 2 1 1 ≤ PF 22 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 2 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 1 2 1 ≤ PF 22 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 1 2 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 1 1 2 ≤ PF 22 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 1 1 2 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
    omega
  have hm : [22, b1, b2, b3] ∈ allB22 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [22, b1, b2, b3] ∈ liveL40 := by
    rw [← cover22.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC40 [22, b1, b2, b3] hlv

private lemma box_all {b0 b1 b2 b3 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b0 b1 b2 b3 * 6194475 < 10 ^ 21) : boxOK b0 b1 b2 b3 = true := by
  have u0 : b0 ≤ 22 := by
    by_contra hc
    have k1 : PF 23 1 1 1 ≤ PF b0 b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 23 1 1 1 * 6194475 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 6194475 k1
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

private lemma qs_dec {b0 b1 b2 b3 q e : ℕ} (h : qsOK b0 b1 b2 b3 = true) (hq : q.Prime) (hlo : 19 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 21879 ≤ PF b0 b1 b2 b3) : caseOK b0 b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 2143 := by
    by_contra hc
    have k1 : 2144 * RQ 2144 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 21879 * (q * RQ q) ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := by
      calc 21879 * (q * RQ q) = 21879 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 21879 * (2144 * RQ 2144) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 21879 k1
    omega
  have heq : e ≤ 8 := by
    by_contra hc
    have k1 : 19 ^ 9 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 21879 * 19 ^ 9 * RQ 19 ≤ PF b0 b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 21879 * 19 ^ 9 * RQ 19 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 19 1063 2 := List.mem_range'.mpr ⟨(q - 19) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 q e : ℕ} (h : caseOK b0 b1 b2 b3 q e = true) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 b3 q = false) :
    ((18 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) ∨ SF b0 b1 b2 b3 * tN q 4 ≤ 2 * PF b0 b1 b2 b3 * tD q 4 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 : ℕ} (h : boxOK b0 b1 b2 b3 = true) (hs : PF b0 b1 b2 b3 * 6194475 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3 ∨ qsOK b0 b1 b2 b3 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb0 : 2 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 19 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 b3 q1 = false)
    (hlt : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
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
  have hP := P0_le hb0 hb1 hb2 hb3
  have hPd := P0_dvd hb0 hb1 hb2 hb3
  have hPpos : 0 < PF b0 b1 b2 b3 := by omega
  have s0 : PF b0 b1 b2 b3 * 6194475 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * 6194475 = PF b0 b1 b2 b3 * (19 * 21 * 23 * 25 * 27) := by norm_num
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 19 ≤ q1 ^ f1 by omega)) (show 21 ≤ q2 ^ f2 by omega)) (show 23 ≤ q3 ^ f3 by omega)) (show 25 ≤ q4 ^ f4 by omega)) (show 27 ≤ q5 ^ f5 by omega))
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
  have M1 : 21879 * 19 ≤ PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 19 ≤ q1 ^ f1 by omega)
  have M2 : 21879 * 19 * 21 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 21 ≤ q2 ^ f2 by omega)
  have M3 : 21879 * 19 * 21 * 23 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 23 ≤ q3 ^ f3 by omega)
  have M4 : 21879 * 19 * 21 * 23 * 25 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 25 ≤ q4 ^ f4 by omega)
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
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2148) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 7004) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 48567) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 2231701) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2148) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 7004) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 48567) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 2231701) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b0 b1 b2 b3 * q1 ^ f1) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2148) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 7004) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 48567) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 2231701) sz3 M3 (by norm_num) (by norm_num)) f4
    have ht : tailC 4 q1 (PF b0 b1 b2 b3) (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A131

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A131.covB b0 b1 b2 b3 q1 = true
  · simp only [Erdos470S223A131.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · subst hx1
      exact prem0 [(3, b0), (11, b1), (13, b2), (17, b3), (29, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem1 [(3, b0), (11, b1), (13, b2), (17, b3), (37, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem2 [(3, b0), (11, b1), (13, b2), (17, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A131.covB b0 b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A131.PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A131.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A131.mainC hb0 hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
