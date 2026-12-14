import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1 (s227). The first tail prime is 29 or at least 31; at least 31 is the first premise. At 29 the prime joins the fixed prefix and the proof splits on the exponent of 7 (exactly 1, or at least 2), so the premises about 29 become usable; each case is then closed by the gap method below. Case 7 exactly 1: Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1 (s227, the s185 and s188 general gap method as extended by s193, s199, s206 and s223). The link fixes the prefix, including 29, and leaves 5 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 14, 15, 18 come from divisors of 2395197) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 38 and no hole a multiple of g, or a bounded search over the later primes in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). Case 7 at least 2: the same method with the prefix exponent of 7 at least 2. -/

namespace Erdos470S227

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

/- ### Subset sums grow along a coprime prime power (threshold 19) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 18]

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

end Erdos470S227

namespace Erdos470S227.A


private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2395197 % x = 0 ∧ x < 2395197 := by decide

private lemma shift_ok : ∀ b, b < 19 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 2395197 ∣ B) (hB : 2395197 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 2395197 ≤ A) (hP0 : 2395197 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 2395197 ≤ A) (hP0 : 2395197 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1923/1000 -/

private lemma grow' {A q : ℕ} (hA : 2395197 ≤ A) (hP0 : 2395197 ∣ A) (hP : PP A)
    (hr : 1923 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1923 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1923 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 2395197 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1923 * A) = 1923 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1923 * (A * q ^ e) = (1923 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2395197 ≤ A) (hP0 : 2395197 ∣ A) (hP : PP A)
    (hr : 1923 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 4 * q + 41 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1923 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 41 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 41 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 2395197 ≤ A) (hP0 : 2395197 ∣ A) (hP : PP A)
    (hr0 : 1923 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 38 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 38 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 2395197 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 2395197 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    containedB [(19, S - P - 19)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1923 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1923 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  nle (2 * den) (num) || (nle (38) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (3 * min cap ((2 * A - 1) / d) + 37 + A) (S) &&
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
      PP A ∧ 1923 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 2395197 ≤ A → 2395197 ∣ A → 39 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 38 ≤ g → holesOK g = true →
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
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 2395197 ≤ A) (hP0 : 2395197 ∣ A) (hP : PP A)
    (hr0 : 1923 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 2395197 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 2395197 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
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
    tailC k lo A N → N / A ≤ cap → 2395197 ≤ A → 2395197 ∣ A → 31 ≤ lo → 39 ≤ lo + 2 * k →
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
    have hAq : 2395197 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^1 * 19^e * 23^e * 29^e times 5 further primes, the first at least 31. -/

private def PF (b0 b2 b3 b4 : ℕ) : ℕ := 3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3 * 29 ^ b4

private def SF (b0 b2 b3 b4 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 1 * sigmaPE 19 b2 * sigmaPE 23 b3 * sigmaPE 29 b4

private lemma sigPF (b0 b2 b3 b4 : ℕ) : ∑ d ∈ (PF b0 b2 b3 b4).divisors, d = SF b0 b2 b3 b4 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3) (q := 29) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ 1 * 19 ^ b2) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ 1) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b2 b3 b4 q : ℕ} (hq : q.Prime) (h : 29 < q) : ¬ q ∣ PF b0 b2 b3 b4 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 2395197 ≤ PF b0 b2 b3 b4 := by
  unfold PF
  calc (2395197 : ℕ) = 3 ^ 3 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3 * 29 ^ b4 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 2395197 ∣ PF b0 b2 b3 b4 := by
  unfold PF
  rw [show (2395197 : ℕ) = 3 ^ 3 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 23 hb3)) (pow_dvd_pow 29 hb4))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 _b2 _b3 _b4 q : ℕ) : Bool :=
  (q == 31) ||
  ((q == 41) ||
  ((q == 43) ||
  ((q == 47) ||
  ((decide (61 ≤ q))))))

private def caseOK (b0 b2 b3 b4 q e : ℕ) : Bool :=
  !decide (PF b0 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) || covB b0 b2 b3 b4 q ||
  (decide (38 ≤ Nat.gcd (SF b0 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b2 b3 b4 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b2 b3 b4 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 b3 b4 * q ^ e)) (SF b0 b2 b3 b4 * sigmaPE q e) (PF b0 b2 b3 b4 * q ^ e) ||
  decide (SF b0 b2 b3 b4 * tN q 4 ≤ 2 * PF b0 b2 b3 b4 * tD q 4)

private def qsR (b0 b2 b3 b4 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 5).all (fun e => caseOK b0 b2 b3 b4 q e))

private def qsOK (b0 b2 b3 b4 : ℕ) : Bool := qsR b0 b2 b3 b4 31 403

private def boxOK (b0 b2 b3 b4 : ℕ) : Bool :=
  !decide (PF b0 b2 b3 b4 * 51666615 < 10 ^ 21) || decide (2 * PF b0 b2 b3 b4 ≤ SF b0 b2 b3 b4) ||
    qsOK b0 b2 b3 b4

private lemma box_of {b0 b2 b3 b4 : ℕ} (hq : qsOK b0 b2 b3 b4 = true) : boxOK b0 b2 b3 b4 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b0 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b0 b2 b3 b4 31 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b2 b3 b4 * (31 + 2 * c) * RQ (31 + 2 * c)) : qsOK b0 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 31 + 2 * i ≤ (31 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b0 b2 b3 b4 * (31 + 2 * c) * RQ (31 + 2 * c) ≤ PF b0 b2 b3 b4 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b2 b3 b4 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma qs_cutA {b0 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b0 b2 b3 b4 31 c = true)
    (hcut : SF b0 b2 b3 b4 * tN (31 + 2 * c) 4 ≤ 2 * PF b0 b2 b3 b4 * tD (31 + 2 * c) 4) : qsOK b0 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 4 _ _ hqq (by omega)
    have hD := tD_pos 4 (31 + 2 * c) (by omega)
    have k1 : SF b0 b2 b3 b4 * tN (31 + 2 * i) 4 ≤ 2 * PF b0 b2 b3 b4 * tD (31 + 2 * i) 4 := by
      have k2 := Nat.mul_le_mul_right (tD (31 + 2 * i) 4) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b0 b2 b3 b4 * tN (31 + 2 * i) 4 * tD (31 + 2 * c) 4
          = SF b0 b2 b3 b4 * (tN (31 + 2 * i) 4 * tD (31 + 2 * c) 4) := by ring
        _ ≤ SF b0 b2 b3 b4 * (tN (31 + 2 * c) 4 * tD (31 + 2 * i) 4) := Nat.mul_le_mul_left _ hm
        _ = SF b0 b2 b3 b4 * tN (31 + 2 * c) 4 * tD (31 + 2 * i) 4 := by ring
        _ ≤ 2 * PF b0 b2 b3 b4 * tD (31 + 2 * c) 4 * tD (31 + 2 * i) 4 := k2
        _ = 2 * PF b0 b2 b3 b4 * tD (31 + 2 * i) 4 * tD (31 + 2 * c) 4 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 19 + 19 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 38 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 19 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 19 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 19 + m * q ^ a) = q * ((t - w) / q) + 19 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 19 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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

private lemma run3 : ∀ s, 29 ≤ s → s ≤ 29 + 3 - 1 → ∃ U ⊆ (88711 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [29, 23, 19, 7, 1]) (by norm_num) (by decide +kernel)

private lemma bp3 {m a : ℕ} (hqm : ¬ 3 ∣ m) (hm0 : 88711 ∣ m) (ha : 1 ≤ a) (hA : 2395197 ≤ m * 3 ^ a)
    (hP : PP (m * 3 ^ a)) (hr : 1923 * (m * 3 ^ a) ≤ 1000 * ∑ d ∈ (m * 3 ^ a).divisors, d) :
    PP (m * 3 ^ (a + 1)) ∧ 1923 * (m * 3 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 3 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 29 ≤ s → s ≤ 29 + 3 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run3 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 19 ≤ s → s ≤ 19 + 19 - 1 → ∃ U ⊆ (126063 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 126063 ∣ m) (ha : 1 ≤ a) (hA : 2395197 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1923 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1923 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run23 : ∀ s, 19 ≤ s → s ≤ 19 + 23 - 1 → ∃ U ⊆ (104139 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp23 {m a : ℕ} (hqm : ¬ 23 ∣ m) (hm0 : 104139 ∣ m) (ha : 1 ≤ a) (hA : 2395197 ≤ m * 23 ^ a)
    (hP : PP (m * 23 ^ a)) (hr : 1923 * (m * 23 ^ a) ≤ 1000 * ∑ d ∈ (m * 23 ^ a).divisors, d) :
    PP (m * 23 ^ (a + 1)) ∧ 1923 * (m * 23 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 23 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 23) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 23 k
  have k1 : (∑ d ∈ m.divisors, d) * (23 + 1) ≤ ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 23 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 23 * ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 23 ^ (k + 1 + 1) = 23 * (m * 23 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 23 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run23 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run29 : ∀ s, 19 ≤ s → s ≤ 19 + 29 - 1 → ∃ U ⊆ (82593 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp29 {m a : ℕ} (hqm : ¬ 29 ∣ m) (hm0 : 82593 ∣ m) (ha : 1 ≤ a) (hA : 2395197 ≤ m * 29 ^ a)
    (hP : PP (m * 29 ^ a)) (hr : 1923 * (m * 29 ^ a) ≤ 1000 * ∑ d ∈ (m * 29 ^ a).divisors, d) :
    PP (m * 29 ^ (a + 1)) ∧ 1923 * (m * 29 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 29 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 29) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 29 k
  have k1 : (∑ d ∈ m.divisors, d) * (29 + 1) ≤ ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 29 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 29 * ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 29 ^ (k + 1 + 1) = 29 * (m * 29 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 29 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run29 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 3 1 1 1) ∧ 1923 * PF 3 1 1 1 ≤ 1000 * ∑ d ∈ (PF 3 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 3 1 1 1) (fs := [(3, 3), (7, 1), (19, 1), (23, 1), (29, 1)]) (by decide +kernel)

private lemma ppS1 {b0 : ℕ} (hb0 : 3 ≤ b0) : PP (PF b0 1 1 1) ∧ 1923 * PF b0 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 1 1 1).divisors, d := by
  induction b0, hb0 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 = (7 ^ 1 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 3 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 88711 ∣ 7 ^ 1 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    have hA : 2395197 ≤ (7 ^ 1 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 3 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _)
    exact bp3 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 7 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 19 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b0 b2 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) : PP (PF b0 b2 1 1) ∧ 1923 * PF b0 b2 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b2 1 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS1 hb0
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 x 1 1 = (3 ^ b0 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 126063 ∣ 3 ^ b0 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1 := by
      rw [show (126063 : ℕ) = 3 ^ 3 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (dvd_refl _)) (dvd_refl _))
    have hA : 2395197 ≤ (3 ^ b0 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1) * 19 ^ n := by rw [← e1]; exact P0_le hb0 hn (le_refl _) (le_refl _)
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 7 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b0 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b0 b2 b3 1) ∧ 1923 * PF b0 b2 b3 1 ≤ 1000 * ∑ d ∈ (PF b0 b2 b3 1).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS2 hb0 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b2 x 1 = (3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 29 ^ 1) * 23 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 104139 ∣ 3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 29 ^ 1 := by
      rw [show (104139 : ℕ) = 3 ^ 3 * 7 ^ 1 * 19 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (pow_dvd_pow 19 hb2)) (dvd_refl _))
    have hA : 2395197 ≤ (3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 29 ^ 1) * 23 ^ n := by rw [← e1]; exact P0_le hb0 hb2 hn (le_refl _)
    exact bp23 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 7 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 19 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b0 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : PP (PF b0 b2 b3 b4) ∧ 1923 * PF b0 b2 b3 b4 ≤ 1000 * ∑ d ∈ (PF b0 b2 b3 b4).divisors, d := by
  induction b4, hb4 using Nat.le_induction with
  | base => exact ppS3 hb0 hb2 hb3
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b2 b3 x = (3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3) * 29 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 82593 ∣ 3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3 := by
      rw [show (82593 : ℕ) = 3 ^ 3 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 23 hb3))
    have hA : 2395197 ≤ (3 ^ b0 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3) * 29 ^ n := by rw [← e1]; exact P0_le hb0 hb2 hb3 hn
    exact bp29 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 7 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 19 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 23 ^ b3)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b0 b2 b3 b4 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b2 b3 b4 lo a = true) (h2 : qsR b0 b2 b3 b4 (lo + 2 * a) c = true) : qsR b0 b2 b3 b4 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b2 b3 b4 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 b3 b4 * q ^ e)) (SF b0 b2 b3 b4 * sigmaPE q e) (PF b0 b2 b3 b4 * q ^ e) = true) : caseOK b0 b2 b3 b4 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def QS2 : PLift (qsR 3 1 1 1 31 14 = true) := ⟨by decide +kernel⟩
private def C3 : PLift (caseOK 3 1 1 1 59 1 = true) := ⟨by decide +kernel⟩
private def T4 : PLift (qloop (gBB 2) 3 99939 183 119937429741 16316928000 8337680757 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 2) 3 119937429741 16316928000 8337680757 37 109 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 2) 3 119937429741 16316928000 8337680757 18 73 = true) := ⟨by decide +kernel⟩
private def S7 : PLift (segQ (gBB 2) 3 119937429741 16316928000 8337680757 3 67 = true) := ⟨by decide +kernel⟩
private def S8 : PLift (segQ (gBB 2) 3 119937429741 16316928000 8337680757 3 61 = true) := ⟨by decide +kernel⟩
private lemma O9 : gBB 3 61 119937429741 16316928000 8337680757 = true :=
  gBB_succ (k := 2) (J := 61) (by decide +kernel) (qloop_seg (gBB 2) 3 119937429741 16316928000 8337680757 3 99997 61 S8.down (qloop_seg (gBB 2) 3 119937429741 16316928000 8337680757 3 99994 67 S7.down (qloop_seg (gBB 2) 3 119937429741 16316928000 8337680757 18 99976 73 S6.down (qloop_seg (gBB 2) 3 119937429741 16316928000 8337680757 37 99939 109 S5.down T4.down))))

private def C10 : PLift (caseOK 3 1 1 1 59 3 = true) := ⟨by decide +kernel⟩
private def C11 : PLift (caseOK 3 1 1 1 59 4 = true) := ⟨by decide +kernel⟩
private def C12 : PLift (caseOK 3 1 1 1 59 5 = true) := ⟨by decide +kernel⟩
private lemma QH13 : qsR 3 1 1 1 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 1 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C3.down
    · exact (caseOK_of (q := 59) (e := 2) O9)
    · exact C10.down
    · exact C11.down
    · exact C12.down
  show (smallDiv 59 || (List.range' 1 5).all (fun e => caseOK 3 1 1 1 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS14 : PLift (qsR 3 1 1 1 61 33 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 3 1 1 1 = true) := ⟨box_of (qs_cutA 48 (qs_split 31 14 34 QS2.down (qs_split 59 1 33 QH13 QS14.down)) (by decide +kernel))⟩

private def QS16 : PLift (qsR 3 1 1 2 31 14 = true) := ⟨by decide +kernel⟩
private def T17 : PLift (qloop (gBB 1) 2 99783 651 4000174310 497682432000 249989106087 = true) := ⟨by decide +kernel⟩
private def S18 : PLift (segQ (gBB 1) 2 4000174310 497682432000 249989106087 97 457 = true) := ⟨by decide +kernel⟩
private def S19 : PLift (segQ (gBB 1) 2 4000174310 497682432000 249989106087 120 217 = true) := ⟨by decide +kernel⟩
private lemma O20 : gBB 2 63 4000174310 497682432000 249989106087 = true :=
  gBB_succ (k := 1) (J := 217) (by decide +kernel) (qloop_seg (gBB 1) 2 4000174310 497682432000 249989106087 120 99880 217 S19.down (qloop_seg (gBB 1) 2 4000174310 497682432000 249989106087 97 99783 457 S18.down T17.down))

private def H21 : PLift ((gtest 30366655488000 15249335471307 || gBB 2 63 65576628 30366655488000 15249335471307) = true) := ⟨by decide +kernel⟩
private def H22 : PLift ((gtest 1852374011904000 930209463749727 || gBB 2 63 1075026 1852374011904000 930209463749727) = true) := ⟨by decide +kernel⟩
private def E23 : PLift (eloop (gBB 2) 3 61 244010632922 8027136000 4098182067 97 13845841 14076605 = true) := ⟨by decide +kernel⟩
private def T24 : PLift (qloop (gBB 2) 3 99935 191 244010632922 8027136000 4098182067 = true) := ⟨by decide +kernel⟩
private def S25 : PLift (segQ (gBB 2) 3 244010632922 8027136000 4098182067 41 109 = true) := ⟨by decide +kernel⟩
private def S26 : PLift (segQ (gBB 2) 3 244010632922 8027136000 4098182067 15 79 = true) := ⟨by decide +kernel⟩
private def S27 : PLift (segQ (gBB 2) 3 244010632922 8027136000 4098182067 8 63 = true) := ⟨by decide +kernel⟩
private lemma O28 : gBB 3 61 244010632922 8027136000 4098182067 = true :=
  gBB_succ (k := 2) (J := 61) (by decide +kernel) (qloop_seg (gBB 2) 3 244010632922 8027136000 4098182067 1 99999 61 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 244010632922) (num := 8027136000) (den := 4098182067) (q := 61) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 244010632922) (num := 8027136000) (den := 4098182067) (n := 99) (pw := 61) (s := 62) (rec_ok (a := gtest 497682432000 249989106087) O20) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 244010632922) (num := 8027136000) (den := 4098182067) (n := 98) (pw := 3721) (s := 3783) H21.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 61) (cap := 244010632922) (num := 8027136000) (den := 4098182067) (n := 97) (pw := 226981) (s := 230764) H22.down E23.down)))) (qloop_seg (gBB 2) 3 244010632922 8027136000 4098182067 8 99991 63 S27.down (qloop_seg (gBB 2) 3 244010632922 8027136000 4098182067 15 99976 79 S26.down (qloop_seg (gBB 2) 3 244010632922 8027136000 4098182067 41 99935 109 S25.down T24.down))))

private def T29 : PLift (qloop (gBB 2) 3 99934 193 4135773439 473734809600 241792741953 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 2) 3 4135773439 473734809600 241792741953 42 109 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 2) 3 4135773439 473734809600 241792741953 24 61 = true) := ⟨by decide +kernel⟩
private lemma O32 : gBB 3 61 4135773439 473734809600 241792741953 = true :=
  gBB_succ (k := 2) (J := 61) (by decide +kernel) (qloop_seg (gBB 2) 3 4135773439 473734809600 241792741953 24 99976 61 S31.down (qloop_seg (gBB 2) 3 4135773439 473734809600 241792741953 42 99934 109 S30.down T29.down))

private def C33 : PLift (caseOK 3 1 1 2 59 3 = true) := ⟨by decide +kernel⟩
private def C34 : PLift (caseOK 3 1 1 2 59 4 = true) := ⟨by decide +kernel⟩
private def C35 : PLift (caseOK 3 1 1 2 59 5 = true) := ⟨by decide +kernel⟩
private lemma QH36 : qsR 3 1 1 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) O28)
    · exact (caseOK_of (q := 59) (e := 2) O32)
    · exact C33.down
    · exact C34.down
    · exact C35.down
  show (smallDiv 59 || (List.range' 1 5).all (fun e => caseOK 3 1 1 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS37 : PLift (qsR 3 1 1 2 61 35 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 3 1 1 2 = true) := ⟨box_of (qs_cutA 50 (qs_split 31 14 36 QS16.down (qs_split 59 1 35 QH36 QS37.down)) (by decide +kernel))⟩

private def X2 : PLift (boxOK 3 1 1 3 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 3 1 1 5 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 3 1 2 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 3 1 2 2 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 3 1 2 3 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 3 1 2 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 3 1 3 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 3 1 3 2 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 3 1 3 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 3 1 4 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 3 1 5 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 3 1 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 3 2 1 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 3 2 1 2 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 3 2 1 3 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 3 2 1 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 3 2 2 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 3 2 2 2 = true) := ⟨box_of (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 3 2 2 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 3 2 3 1 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 3 2 3 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 3 2 4 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 3 2 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 3 2 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 3 3 1 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 3 3 1 2 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 3 3 1 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 3 3 2 1 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 3 3 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 3 3 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 3 3 3 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 3 3 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 3 3 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 3 4 1 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 3 4 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 3 4 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 3 4 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 3 4 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 3 4 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 3 5 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 3 5 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 3 5 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 3 6 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def QS39 : PLift (qsR 4 1 1 1 31 14 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 4 1 1 1 59 1 = true) := ⟨by decide +kernel⟩
private def T41 : PLift (qloop (gBB 2) 3 99889 297 39979143247 49358707200 25013042271 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 2) 3 39979143247 49358707200 25013042271 67 163 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 2) 3 39979143247 49358707200 25013042271 18 127 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 2) 3 39979143247 49358707200 25013042271 9 109 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 2) 3 39979143247 49358707200 25013042271 17 75 = true) := ⟨by decide +kernel⟩
private lemma O46 : gBB 3 61 39979143247 49358707200 25013042271 = true :=
  gBB_succ (k := 2) (J := 75) (by decide +kernel) (qloop_seg (gBB 2) 3 39979143247 49358707200 25013042271 17 99983 75 S45.down (qloop_seg (gBB 2) 3 39979143247 49358707200 25013042271 9 99974 109 S44.down (qloop_seg (gBB 2) 3 39979143247 49358707200 25013042271 18 99956 127 S43.down (qloop_seg (gBB 2) 3 39979143247 49358707200 25013042271 67 99889 163 S42.down T41.down))))

private def C47 : PLift (caseOK 4 1 1 1 59 3 = true) := ⟨by decide +kernel⟩
private def C48 : PLift (caseOK 4 1 1 1 59 4 = true) := ⟨by decide +kernel⟩
private def C49 : PLift (caseOK 4 1 1 1 59 5 = true) := ⟨by decide +kernel⟩
private lemma QH50 : qsR 4 1 1 1 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 4 1 1 1 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C40.down
    · exact (caseOK_of (q := 59) (e := 2) O46)
    · exact C47.down
    · exact C48.down
    · exact C49.down
  show (smallDiv 59 || (List.range' 1 5).all (fun e => caseOK 4 1 1 1 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS51 : PLift (qsR 4 1 1 1 61 50 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 4 1 1 1 = true) := ⟨box_of (qs_cutA 65 (qs_split 31 14 51 QS39.down (qs_split 59 1 50 QH50 QS51.down)) (by decide +kernel))⟩

private def QS53 : PLift (qsR 4 1 1 2 31 14 = true) := ⟨by decide +kernel⟩
private def T54 : PLift (qloop (gBB 1) 2 99709 873 746209886 2671029504000 1340105535909 = true) := ⟨by decide +kernel⟩
private def S55 : PLift (segQ (gBB 1) 2 746209886 2671029504000 1340105535909 58 757 = true) := ⟨by decide +kernel⟩
private def S56 : PLift (segQ (gBB 1) 2 746209886 2671029504000 1340105535909 233 291 = true) := ⟨by decide +kernel⟩
private lemma O57 : gBB 2 111 746209886 2671029504000 1340105535909 = true :=
  gBB_succ (k := 1) (J := 291) (by decide +kernel) (qloop_seg (gBB 1) 2 746209886 2671029504000 1340105535909 233 99767 291 S56.down (qloop_seg (gBB 1) 2 746209886 2671029504000 1340105535909 58 99709 757 S55.down T54.down))

private def H58 : PLift ((gtest 291166498022400 146071503414081 || gBB 2 111 6845962 291166498022400 146071503414081) = true) := ⟨by decide +kernel⟩
private def E59 : PLift (eloop (gBB 2) 3 109 81336877640 24282086400 12294546201 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T60 : PLift (qloop (gBB 2) 3 99882 317 81336877640 24282086400 12294546201 = true) := ⟨by decide +kernel⟩
private def S61 : PLift (segQ (gBB 2) 3 81336877640 24282086400 12294546201 59 199 = true) := ⟨by decide +kernel⟩
private def S62 : PLift (segQ (gBB 2) 3 81336877640 24282086400 12294546201 18 163 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segQ (gBB 2) 3 81336877640 24282086400 12294546201 3 157 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 2) 3 81336877640 24282086400 12294546201 23 111 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segQ (gBB 2) 3 81336877640 24282086400 12294546201 14 81 = true) := ⟨by decide +kernel⟩
private lemma O66 : gBB 3 61 81336877640 24282086400 12294546201 = true :=
  gBB_succ (k := 2) (J := 81) (by decide +kernel) (qloop_seg (gBB 2) 3 81336877640 24282086400 12294546201 14 99986 81 S65.down (qloop_seg (gBB 2) 3 81336877640 24282086400 12294546201 1 99985 109 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 81336877640) (num := 24282086400) (den := 12294546201) (q := 109) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 81336877640) (num := 24282086400) (den := 12294546201) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 2671029504000 1340105535909) O57) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 81336877640) (num := 24282086400) (den := 12294546201) (n := 98) (pw := 11881) (s := 11991) H58.down E59.down))) (qloop_seg (gBB 2) 3 81336877640 24282086400 12294546201 23 99962 111 S64.down (qloop_seg (gBB 2) 3 81336877640 24282086400 12294546201 3 99959 157 S63.down (qloop_seg (gBB 2) 3 81336877640 24282086400 12294546201 18 99941 163 S62.down (qloop_seg (gBB 2) 3 81336877640 24282086400 12294546201 59 99882 199 S61.down T60.down))))))

private def C67 : PLift (caseOK 4 1 1 2 59 2 = true) := ⟨by decide +kernel⟩
private def C68 : PLift (caseOK 4 1 1 2 59 3 = true) := ⟨by decide +kernel⟩
private def C69 : PLift (caseOK 4 1 1 2 59 4 = true) := ⟨by decide +kernel⟩
private def C70 : PLift (caseOK 4 1 1 2 59 5 = true) := ⟨by decide +kernel⟩
private lemma QH71 : qsR 4 1 1 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 4 1 1 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) O66)
    · exact C67.down
    · exact C68.down
    · exact C69.down
    · exact C70.down
  show (smallDiv 59 || (List.range' 1 5).all (fun e => caseOK 4 1 1 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS72 : PLift (qsR 4 1 1 2 61 53 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 4 1 1 2 = true) := ⟨box_of (qs_cutA 68 (qs_split 31 14 54 QS53.down (qs_split 59 1 53 QH71 QS72.down)) (by decide +kernel))⟩

private def X49 : PLift (boxOK 4 1 1 3 = true) := ⟨box_of (qs_cutA 69 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 4 1 1 4 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 4 1 1 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 4 1 2 1 = true) := ⟨box_of (qs_cutA 70 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 4 1 2 2 = true) := ⟨box_of (qs_cutA 74 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 4 1 2 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 4 1 2 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 4 1 3 1 = true) := ⟨box_of (qs_cutA 71 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 4 1 3 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 4 1 3 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 4 1 4 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 4 1 4 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 4 1 5 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 4 2 1 1 = true) := ⟨box_of (qs_cutA 73 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 4 2 1 2 = true) := ⟨box_of (qs_cutA 77 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 4 2 1 3 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 4 2 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 4 2 2 1 = true) := ⟨box_of (qs_cutA 79 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 4 2 2 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 4 2 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 4 2 3 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 4 2 3 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 4 2 4 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 4 3 1 1 = true) := ⟨box_of (qs_cutA 73 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 4 3 1 2 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 4 3 1 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 4 3 2 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 4 3 2 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 4 3 3 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 4 4 1 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 4 4 1 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 4 4 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 4 5 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 4 6 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 5 1 1 1 = true) := ⟨box_of (qs_cutA 73 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 5 1 1 2 = true) := ⟨box_of (qs_cutA 77 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 5 1 1 3 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 5 1 1 4 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 5 1 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 5 1 2 1 = true) := ⟨box_of (qs_cutA 80 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 5 1 2 2 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 5 1 2 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 5 1 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 5 1 3 1 = true) := ⟨box_of (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 5 1 3 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 5 1 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 5 1 4 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 5 1 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 5 1 5 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 5 2 1 1 = true) := ⟨box_of (qs_cutA 83 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 5 2 1 2 = true) := ⟨box_of (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 5 2 1 3 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 5 2 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 5 2 2 1 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 5 2 2 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 5 2 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 5 2 3 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 5 2 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 5 2 4 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 5 3 1 1 = true) := ⟨box_of (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 5 3 1 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 5 3 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 5 3 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 5 3 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 5 3 3 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 5 4 1 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 5 4 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 5 4 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 5 5 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 6 1 1 1 = true) := ⟨box_of (qs_cutA 76 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 6 1 1 2 = true) := ⟨box_of (qs_cutA 81 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 6 1 1 3 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 6 1 1 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 6 1 2 1 = true) := ⟨box_of (qs_cutA 83 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 6 1 2 2 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 6 1 2 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 6 1 3 1 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 6 1 3 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 6 1 4 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 6 1 5 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 6 2 1 1 = true) := ⟨box_of (qs_cutA 86 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 6 2 1 2 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 6 2 1 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 6 2 2 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 6 2 2 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 6 2 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 6 2 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 6 2 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 6 3 1 1 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 6 3 1 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 6 3 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 6 3 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 6 3 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 6 4 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 6 4 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 6 4 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 6 5 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 7 1 1 1 = true) := ⟨box_of (qs_cutA 77 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 7 1 1 2 = true) := ⟨box_of (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 7 1 1 3 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 7 1 1 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 7 1 2 1 = true) := ⟨box_of (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 7 1 2 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 7 1 2 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 7 1 3 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 7 1 3 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 7 1 4 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 7 2 1 1 = true) := ⟨box_of (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 7 2 1 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 7 2 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 7 2 2 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 7 2 2 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 7 2 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 7 3 1 1 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 7 3 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 7 3 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 7 4 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 8 1 1 1 = true) := ⟨box_of (qs_cutA 78 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 8 1 1 2 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 8 1 1 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 8 1 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 8 1 2 1 = true) := ⟨box_of (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 8 1 2 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 8 1 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 8 1 3 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 8 1 3 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 8 1 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 8 2 1 1 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 8 2 1 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 8 2 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 8 2 2 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 8 2 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 8 2 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 8 3 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 8 3 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 8 3 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 8 4 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 9 1 1 1 = true) := ⟨box_of (qs_cutA 78 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 9 1 1 2 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 9 1 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 9 1 2 1 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 9 1 2 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 9 1 3 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 9 2 1 1 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 9 2 1 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 9 2 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 9 2 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 9 3 1 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 9 3 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 9 3 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 9 4 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 10 1 1 1 = true) := ⟨box_of (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 10 1 1 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 10 1 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 10 1 2 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 10 1 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 10 1 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 10 2 1 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 10 2 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 10 2 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 10 3 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 11 1 1 1 = true) := ⟨box_of (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 11 1 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 11 1 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 11 1 2 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 11 1 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 11 1 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 11 2 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 11 2 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 11 2 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 11 3 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 12 1 1 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 12 1 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 12 1 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 12 2 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 12 3 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 13 1 1 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 13 1 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 13 1 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 13 2 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 14 1 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 14 1 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 14 1 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 14 2 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 15 1 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 16 1 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 17 1 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b2, b3, b4] => boxOK b0 b2 b3 b4
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b2, b3, b4] => decide (PF b0 b2 b3 b4 * 51666615 < 10 ^ 21) && !decide (2 * PF b0 b2 b3 b4 ≤ SF b0 b2 b3 b4)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 5, 1], [3, 1, 6, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 3, 1], [3, 2, 3, 2], [3, 2, 4, 1], [3, 2, 4, 2], [3, 2, 5, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 2, 3], [3, 3, 3, 1], [3, 3, 3, 2], [3, 3, 4, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[3, 4, 2, 1], [3, 4, 2, 2], [3, 4, 3, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 2, 1], [3, 6, 1, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 6).flatMap (fun b3 => (List.range' 1 5).map (fun b4 => [3, b2, b3, b4])))

private def cover3 : PLift ((allB3).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 3 b2 b3 b4 < 2 * PF 3 b2 b3 b4) (hs : PF 3 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 3 b2 b3 b4 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 7 1 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 7 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 7 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 7 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 1 1 6 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 6 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [3, b2, b3, b4] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b2, b3, b4] ∈ liveL0 ++ (liveL1) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [3, b2, b3, b4] h
  exact LC1 [3, b2, b3, b4] hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 5, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3], [4, 2, 1, 4], [4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 2, 3], [4, 2, 3, 1], [4, 2, 3, 2], [4, 2, 4, 1], [4, 3, 1, 1], [4, 3, 1, 2], [4, 3, 1, 3], [4, 3, 2, 1], [4, 3, 2, 2], [4, 3, 3, 1], [4, 4, 1, 1], [4, 4, 1, 2], [4, 4, 2, 1], [4, 5, 1, 1], [4, 6, 1, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 5).map (fun b4 => [4, b2, b3, b4])))

private def cover4 : PLift ((allB4).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 4 b2 b3 b4 < 2 * PF 4 b2 b3 b4) (hs : PF 4 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 4 b2 b3 b4 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 7 1 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 7 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 1 6 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 6 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 1 1 6 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 6 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [4, b2, b3, b4] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b2, b3, b4] ∈ liveL2 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [4, b2, b3, b4] hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 5, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 1, 3], [5, 2, 1, 4], [5, 2, 2, 1], [5, 2, 2, 2], [5, 2, 2, 3], [5, 2, 3, 1], [5, 2, 3, 2], [5, 2, 4, 1], [5, 3, 1, 1], [5, 3, 1, 2], [5, 3, 1, 3], [5, 3, 2, 1], [5, 3, 2, 2], [5, 3, 3, 1], [5, 4, 1, 1], [5, 4, 1, 2], [5, 4, 2, 1], [5, 5, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 5).map (fun b4 => [5, b2, b3, b4])))

private def cover5 : PLift ((allB5).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 5 b2 b3 b4 < 2 * PF 5 b2 b3 b4) (hs : PF 5 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 5 b2 b3 b4 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 6 1 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 6 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 6 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 6 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 1 6 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 6 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [5, b2, b3, b4] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b2, b3, b4] ∈ liveL3 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [5, b2, b3, b4] hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 4, 1], [6, 1, 5, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 1, 3], [6, 2, 2, 1], [6, 2, 2, 2], [6, 2, 3, 1], [6, 2, 3, 2], [6, 2, 4, 1], [6, 3, 1, 1], [6, 3, 1, 2], [6, 3, 2, 1], [6, 3, 2, 2], [6, 3, 3, 1], [6, 4, 1, 1], [6, 4, 1, 2], [6, 4, 2, 1], [6, 5, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [6, b2, b3, b4])))

private def cover6 : PLift ((allB6).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 6 b2 b3 b4 < 2 * PF 6 b2 b3 b4) (hs : PF 6 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 6 b2 b3 b4 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 6 1 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 6 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 6 1 1 5 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [6, b2, b3, b4] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b2, b3, b4] ∈ liveL4 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [6, b2, b3, b4] hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 4, 1], [7, 2, 1, 1], [7, 2, 1, 2], [7, 2, 1, 3], [7, 2, 2, 1], [7, 2, 2, 2], [7, 2, 3, 1], [7, 3, 1, 1], [7, 3, 1, 2], [7, 3, 2, 1], [7, 4, 1, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [7, b2, b3, b4])))

private def cover7 : PLift ((allB7).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 7 b2 b3 b4 < 2 * PF 7 b2 b3 b4) (hs : PF 7 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 7 b2 b3 b4 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 5 1 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 5 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 5 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 1 5 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [7, b2, b3, b4] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b2, b3, b4] ∈ liveL5 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [7, b2, b3, b4] hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 4, 1], [8, 2, 1, 1], [8, 2, 1, 2], [8, 2, 1, 3], [8, 2, 2, 1], [8, 2, 2, 2], [8, 2, 3, 1], [8, 3, 1, 1], [8, 3, 1, 2], [8, 3, 2, 1], [8, 4, 1, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [8, b2, b3, b4])))

private def cover8 : PLift ((allB8).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 8 b2 b3 b4 < 2 * PF 8 b2 b3 b4) (hs : PF 8 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 8 b2 b3 b4 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 1 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 1 5 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [8, b2, b3, b4] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b2, b3, b4] ∈ liveL6 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [8, b2, b3, b4] hlv

private def liveL7 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 3, 1], [9, 2, 1, 1], [9, 2, 1, 2], [9, 2, 2, 1], [9, 2, 3, 1], [9, 3, 1, 1], [9, 3, 1, 2], [9, 3, 2, 1], [9, 4, 1, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [9, b2, b3, b4])))

private def cover9 : PLift ((allB9).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 9 b2 b3 b4 < 2 * PF 9 b2 b3 b4) (hs : PF 9 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 9 b2 b3 b4 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 1 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 4 1 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 4 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 1 4 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [9, b2, b3, b4] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b2, b3, b4] ∈ liveL7 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [9, b2, b3, b4] hlv

private def liveL8 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 3, 1], [10, 2, 1, 1], [10, 2, 1, 2], [10, 2, 2, 1], [10, 3, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [10, b2, b3, b4])))

private def cover10 : PLift ((allB10).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 10 b2 b3 b4 < 2 * PF 10 b2 b3 b4) (hs : PF 10 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 10 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 1 ≤ PF 10 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 1 ≤ PF 10 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 1 4 ≤ PF 10 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [10, b2, b3, b4] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b2, b3, b4] ∈ liveL8 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [10, b2, b3, b4] hlv

private def liveL9 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 3, 1], [11, 2, 1, 1], [11, 2, 1, 2], [11, 2, 2, 1], [11, 3, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [11, b2, b3, b4])))

private def cover11 : PLift ((allB11).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 11 b2 b3 b4 < 2 * PF 11 b2 b3 b4) (hs : PF 11 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 11 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 4 1 1 ≤ PF 11 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 4 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 4 1 ≤ PF 11 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 4 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 1 4 ≤ PF 11 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [11, b2, b3, b4] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b2, b3, b4] ∈ liveL9 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [11, b2, b3, b4] hlv

private def liveL10 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 2, 1], [12, 2, 1, 1], [12, 3, 1, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [12, b2, b3, b4])))

private def cover12 : PLift ((allB12).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 12 b2 b3 b4 < 2 * PF 12 b2 b3 b4) (hs : PF 12 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 12 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 4 1 1 ≤ PF 12 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 4 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 1 3 1 ≤ PF 12 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 1 1 3 ≤ PF 12 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [12, b2, b3, b4] ∈ allB12 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b2, b3, b4] ∈ liveL10 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [12, b2, b3, b4] hlv

private def liveL11 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 2, 1], [13, 2, 1, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [13, b2, b3, b4])))

private def cover13 : PLift ((allB13).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 13 b2 b3 b4 < 2 * PF 13 b2 b3 b4) (hs : PF 13 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 13 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 3 1 1 ≤ PF 13 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 3 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 3 1 ≤ PF 13 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 1 3 ≤ PF 13 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [13, b2, b3, b4] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b2, b3, b4] ∈ liveL11 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [13, b2, b3, b4] hlv

private def liveL12 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 1, 1, 2], [14, 1, 2, 1], [14, 2, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [14, b2, b3, b4])))

private def cover14 : PLift ((allB14).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv14 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 14 b2 b3 b4 < 2 * PF 14 b2 b3 b4) (hs : PF 14 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 14 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 3 1 1 ≤ PF 14 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 3 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 3 1 ≤ PF 14 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 1 3 ≤ PF 14 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [14, b2, b3, b4] ∈ allB14 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b2, b3, b4] ∈ liveL12 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [14, b2, b3, b4] hlv

private def liveL13 : List (List ℕ) :=
  [[15, 1, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X233.down, fun _ h => nomatch h⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [15, b2, b3, b4])))

private def cover15 : PLift ((allB15).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv15 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 15 b2 b3 b4 < 2 * PF 15 b2 b3 b4) (hs : PF 15 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 15 b2 b3 b4 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 2 1 1 ≤ PF 15 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 2 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 1 2 1 ≤ PF 15 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 2 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 1 1 2 ≤ PF 15 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 2 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [15, b2, b3, b4] ∈ allB15 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b2, b3, b4] ∈ liveL13 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [15, b2, b3, b4] hlv

private def liveL14 : List (List ℕ) :=
  [[16, 1, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X234.down, fun _ h => nomatch h⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [16, b2, b3, b4])))

private def cover16 : PLift ((allB16).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv16 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 16 b2 b3 b4 < 2 * PF 16 b2 b3 b4) (hs : PF 16 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 16 b2 b3 b4 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 2 1 1 ≤ PF 16 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 2 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 2 1 ≤ PF 16 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 2 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 1 2 ≤ PF 16 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 2 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [16, b2, b3, b4] ∈ allB16 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [16, b2, b3, b4] ∈ liveL14 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [16, b2, b3, b4] hlv

private def liveL15 : List (List ℕ) :=
  [[17, 1, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X235.down, fun _ h => nomatch h⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [17, b2, b3, b4])))

private def cover17 : PLift ((allB17).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv17 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 17 b2 b3 b4 < 2 * PF 17 b2 b3 b4) (hs : PF 17 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 17 b2 b3 b4 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 2 1 1 ≤ PF 17 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 2 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 2 1 ≤ PF 17 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 2 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 1 2 ≤ PF 17 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 2 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [17, b2, b3, b4] ∈ allB17 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [17, b2, b3, b4] ∈ liveL15 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [17, b2, b3, b4] hlv

private lemma box_all {b0 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hs : PF b0 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK b0 b2 b3 b4 = true := by
  have u0 : b0 ≤ 17 := by
    by_contra hc
    have k1 : PF 18 1 1 1 ≤ PF b0 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b2 b3 b4) (2 * PF b0 b2 b3 b4) with hna | hab
  · interval_cases b0
    · exact boxv3 hb2 hb3 hb4 hna hs
    · exact boxv4 hb2 hb3 hb4 hna hs
    · exact boxv5 hb2 hb3 hb4 hna hs
    · exact boxv6 hb2 hb3 hb4 hna hs
    · exact boxv7 hb2 hb3 hb4 hna hs
    · exact boxv8 hb2 hb3 hb4 hna hs
    · exact boxv9 hb2 hb3 hb4 hna hs
    · exact boxv10 hb2 hb3 hb4 hna hs
    · exact boxv11 hb2 hb3 hb4 hna hs
    · exact boxv12 hb2 hb3 hb4 hna hs
    · exact boxv13 hb2 hb3 hb4 hna hs
    · exact boxv14 hb2 hb3 hb4 hna hs
    · exact boxv15 hb2 hb3 hb4 hna hs
    · exact boxv16 hb2 hb3 hb4 hna hs
    · exact boxv17 hb2 hb3 hb4 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b2 b3 b4 q e : ℕ} (h : qsOK b0 b2 b3 b4 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) (hP : 2395197 ≤ PF b0 b2 b3 b4) : caseOK b0 b2 b3 b4 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 835 := by
    by_contra hc
    have k1 : 836 * RQ 836 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 2395197 * (q * RQ q) ≤ PF b0 b2 b3 b4 * q ^ e * RQ q := by
      calc 2395197 * (q * RQ q) = 2395197 * q * RQ q := by ring
        _ ≤ PF b0 b2 b3 b4 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 2395197 * (836 * RQ 836) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 2395197 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 31 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 2395197 * 31 ^ 6 * RQ 31 ≤ PF b0 b2 b3 b4 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 2395197 * 31 ^ 6 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 31 403 2 := List.mem_range'.mpr ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b2 b3 b4 q e : ℕ} (h : caseOK b0 b2 b3 b4 q e = true) (hs : PF b0 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b2 b3 b4 q = false) :
    ((38 ≤ Nat.gcd (SF b0 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b2 b3 b4 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b2 b3 b4 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 b3 b4 * q ^ e)) (SF b0 b2 b3 b4 * sigmaPE q e) (PF b0 b2 b3 b4 * q ^ e) = true) ∨ SF b0 b2 b3 b4 * tN q 4 ≤ 2 * PF b0 b2 b3 b4 * tD q 4 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b2 b3 b4 : ℕ} (h : boxOK b0 b2 b3 b4 = true) (hs : PF b0 b2 b3 b4 * 51666615 < 10 ^ 21) :
    2 * PF b0 b2 b3 b4 ≤ SF b0 b2 b3 b4 ∨ qsOK b0 b2 b3 b4 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b2 b3 b4 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b2 b3 b4 q1 = false)
    (hlt : PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 33 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 35 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 37 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 39 ≤ q5 := by omega
  have hP := P0_le hb0 hb2 hb3 hb4
  have hPd := P0_dvd hb0 hb2 hb3 hb4
  have hPpos : 0 < PF b0 b2 b3 b4 := by omega
  have s0 : PF b0 b2 b3 b4 * 51666615 < 10 ^ 21 := by
    calc PF b0 b2 b3 b4 * 51666615 = PF b0 b2 b3 b4 * (31 * 33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b0 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega))
      _ = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b2 b3 b4 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b2 b3 b4 * q1 ^ f1 * RQ q1 = PF b0 b2 b3 b4 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b0 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b2 b3 b4 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b0 b2 b3 b4 * q1 ^ 5 = PF b0 b2 b3 b4 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 = PF b0 b2 b3 b4 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 2395197 * 31 ≤ PF b0 b2 b3 b4 * q1 ^ f1 := Nat.mul_le_mul hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 2395197 * 31 * 33 ≤ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 2395197 * 31 * 33 * 35 ≤ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 35 ≤ q3 ^ f3 by omega)
  have M4 : 2395197 * 31 * 33 * 35 * 37 ≤ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 37 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b2 b3 b4 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b2 b3 b4 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b2 b3 b4 ∣ PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb0 hb2 hb3 hb4 s0) s0 with hab0 | hqs
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b2 b3 b4) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS4 hb0 hb2 hb3 hb4
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b2 b3 b4 * q1 ^ f1).divisors, d = SF b0 b2 b3 b4 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with (⟨hgm, hho⟩ | hbb) | hcut
  · have g1 : Nat.gcd (SF b0 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b0 b2 b3 b4 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b2 b3 b4 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b0 b2 b3 b4 * q1 ^ f1)) ∣ 2 * (PF b0 b2 b3 b4 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 840) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1916) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 7418) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 107984) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 840) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1916) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 7418) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 107984) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b0 b2 b3 b4 * q1 ^ f1) (PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 840) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1916) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 7418) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 107984) sz3 M3 (by norm_num) (by norm_num)) f4
    have ht : tailC 4 q1 (PF b0 b2 b3 b4) (PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S227.A


theorem Erdos470S227.A.sol :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false)] 33 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (41, 1, false)] 43 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (43, 1, false)] 45 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (47, 1, false)] 49 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false)] 61 5 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false), (59, 1, false)] 73 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 2, false), (19, 1, false), (23, 1, false), (29, 1, false)] 91 5 (10 ^ 21)) →
  closes [(3, 3, false), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false)] 31 5 (10 ^ 21) := by
  dsimp only
  intro hprem xs ys hm hpw
  obtain ⟨-, prem1, prem2, prem3, prem4, prem5, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩, ⟨hpa4, rfl, hb4⟩⟩ := hs
  subst hb1
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S227.A.covB b0 b2 b3 b4 q1 = true
  · simp only [Erdos470S227.A.covB, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | hx0 | hx0 | hx0
    · subst hx0
      exact prem1 [(3, b0), (7, 1), (19, b2), (23, b3), (29, b4), (31, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem2 [(3, b0), (7, 1), (19, b2), (23, b3), (29, b4), (41, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem3 [(3, b0), (7, 1), (19, b2), (23, b3), (29, b4), (43, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem4 [(3, b0), (7, 1), (19, b2), (23, b3), (29, b4), (47, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · exact prem5 [(3, b0), (7, 1), (19, b2), (23, b3), (29, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S227.A.covB b0 b2 b3 b4 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S227.A.PF b0 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S227.A.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S227.A.mainC hb0 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef


namespace Erdos470S227.B


private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 16766379 % x = 0 ∧ x < 16766379 := by decide

private lemma shift_ok : ∀ b, b < 19 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 16766379 ∣ B) (hB : 16766379 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 16766379 ≤ A) (hP0 : 16766379 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 16766379 ≤ A) (hP0 : 16766379 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1958/1000 -/

private lemma grow' {A q : ℕ} (hA : 16766379 ≤ A) (hP0 : 16766379 ∣ A) (hP : PP A)
    (hr : 1958 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1958 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1958 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 16766379 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1958 * A) = 1958 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1958 * (A * q ^ e) = (1958 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 16766379 ≤ A) (hP0 : 16766379 ∣ A) (hP : PP A)
    (hr : 1958 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 4 * q + 39 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1958 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 39 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 39 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 16766379 ≤ A) (hP0 : 16766379 ∣ A) (hP : PP A)
    (hr0 : 1958 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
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
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 16766379 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 16766379 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    containedB [(19, S - P - 19)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1958 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1958 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  nle (2 * den) (num) || (nle (42) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (3 * min cap ((2 * A - 1) / d) + 37 + A) (S) &&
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
      PP A ∧ 1958 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 16766379 ≤ A → 16766379 ∣ A → 39 ≤ lo + 2 * k →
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
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 16766379 ≤ A) (hP0 : 16766379 ∣ A) (hP : PP A)
    (hr0 : 1958 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 16766379 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 16766379 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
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
    tailC k lo A N → N / A ≤ cap → 16766379 ≤ A → 16766379 ∣ A → 31 ≤ lo → 39 ≤ lo + 2 * k →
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
    have hAq : 16766379 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^e * 19^e * 23^e * 29^e times 5 further primes, the first at least 31. -/

private def PF (b0 b1 b2 b3 b4 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3 * 29 ^ b4

private def SF (b0 b1 b2 b3 b4 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 19 b2 * sigmaPE 23 b3 * sigmaPE 29 b4

private lemma sigPF (b0 b1 b2 b3 b4 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3 b4).divisors, d = SF b0 b1 b2 b3 b4 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3) (q := 29) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 19 ^ b2) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 b4 q : ℕ} (hq : q.Prime) (h : 29 < q) : ¬ q ∣ PF b0 b1 b2 b3 b4 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 16766379 ≤ PF b0 b1 b2 b3 b4 := by
  unfold PF
  calc (16766379 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3 * 29 ^ b4 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 16766379 ∣ PF b0 b1 b2 b3 b4 := by
  unfold PF
  rw [show (16766379 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 23 hb3)) (pow_dvd_pow 29 hb4))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b0 b1 _b2 _b3 _b4 q : ℕ) : Bool :=
  (q == 31) ||
  ((q == 41) ||
  ((q == 43) ||
  ((q == 47) ||
  ((b1 == 1 && decide (61 ≤ q)) ||
  ((b0 == 3 && decide (91 ≤ q)))))))

private def caseOK (b0 b1 b2 b3 b4 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 b3 b4 q ||
  (decide (42 ≤ Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 b4 * q ^ e)) (SF b0 b1 b2 b3 b4 * sigmaPE q e) (PF b0 b1 b2 b3 b4 * q ^ e) ||
  decide (SF b0 b1 b2 b3 b4 * tN q 4 ≤ 2 * PF b0 b1 b2 b3 b4 * tD q 4)

private def qsR (b0 b1 b2 b3 b4 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 5).all (fun e => caseOK b0 b1 b2 b3 b4 q e))

private def qsOK (b0 b1 b2 b3 b4 : ℕ) : Bool := qsR b0 b1 b2 b3 b4 31 268

private def boxOK (b0 b1 b2 b3 b4 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 b4 * 51666615 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 b4 ≤ SF b0 b1 b2 b3 b4) ||
    qsOK b0 b1 b2 b3 b4

private lemma box_of {b0 b1 b2 b3 b4 : ℕ} (hq : qsOK b0 b1 b2 b3 b4 = true) : boxOK b0 b1 b2 b3 b4 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b0 b1 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 b4 31 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b1 b2 b3 b4 * (31 + 2 * c) * RQ (31 + 2 * c)) : qsOK b0 b1 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 31 + 2 * i ≤ (31 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b0 b1 b2 b3 b4 * (31 + 2 * c) * RQ (31 + 2 * c) ≤ PF b0 b1 b2 b3 b4 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b1 b2 b3 b4 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma qs_cutA {b0 b1 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 b3 b4 31 c = true)
    (hcut : SF b0 b1 b2 b3 b4 * tN (31 + 2 * c) 4 ≤ 2 * PF b0 b1 b2 b3 b4 * tD (31 + 2 * c) 4) : qsOK b0 b1 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 4 _ _ hqq (by omega)
    have hD := tD_pos 4 (31 + 2 * c) (by omega)
    have k1 : SF b0 b1 b2 b3 b4 * tN (31 + 2 * i) 4 ≤ 2 * PF b0 b1 b2 b3 b4 * tD (31 + 2 * i) 4 := by
      have k2 := Nat.mul_le_mul_right (tD (31 + 2 * i) 4) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b0 b1 b2 b3 b4 * tN (31 + 2 * i) 4 * tD (31 + 2 * c) 4
          = SF b0 b1 b2 b3 b4 * (tN (31 + 2 * i) 4 * tD (31 + 2 * c) 4) := by ring
        _ ≤ SF b0 b1 b2 b3 b4 * (tN (31 + 2 * c) 4 * tD (31 + 2 * i) 4) := Nat.mul_le_mul_left _ hm
        _ = SF b0 b1 b2 b3 b4 * tN (31 + 2 * c) 4 * tD (31 + 2 * i) 4 := by ring
        _ ≤ 2 * PF b0 b1 b2 b3 b4 * tD (31 + 2 * c) 4 * tD (31 + 2 * i) 4 := k2
        _ = 2 * PF b0 b1 b2 b3 b4 * tD (31 + 2 * i) 4 * tD (31 + 2 * c) 4 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 19 + 19 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 38 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 19 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 19 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 19 + m * q ^ a) = q * ((t - w) / q) + 19 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 19 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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

private lemma run3 : ∀ s, 29 ≤ s → s ≤ 29 + 3 - 1 → ∃ U ⊆ (620977 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [29, 23, 19, 7, 1]) (by norm_num) (by decide +kernel)

private lemma bp3 {m a : ℕ} (hqm : ¬ 3 ∣ m) (hm0 : 620977 ∣ m) (ha : 1 ≤ a) (hA : 16766379 ≤ m * 3 ^ a)
    (hP : PP (m * 3 ^ a)) (hr : 1958 * (m * 3 ^ a) ≤ 1000 * ∑ d ∈ (m * 3 ^ a).divisors, d) :
    PP (m * 3 ^ (a + 1)) ∧ 1958 * (m * 3 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 3 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 29 ≤ s → s ≤ 29 + 3 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run3 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run7 : ∀ s, 26 ≤ s → s ≤ 26 + 7 - 1 → ∃ U ⊆ (342171 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [27, 23, 19, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp7 {m a : ℕ} (hqm : ¬ 7 ∣ m) (hm0 : 342171 ∣ m) (ha : 1 ≤ a) (hA : 16766379 ≤ m * 7 ^ a)
    (hP : PP (m * 7 ^ a)) (hr : 1958 * (m * 7 ^ a) ≤ 1000 * ∑ d ∈ (m * 7 ^ a).divisors, d) :
    PP (m * 7 ^ (a + 1)) ∧ 1958 * (m * 7 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 7 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 7) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 7 k
  have k1 : (∑ d ∈ m.divisors, d) * (7 + 1) ≤ ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 7 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 7 * ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 7 ^ (k + 1 + 1) = 7 * (m * 7 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 26 ≤ s → s ≤ 26 + 7 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run7 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 19 ≤ s → s ≤ 19 + 19 - 1 → ∃ U ⊆ (882441 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 882441 ∣ m) (ha : 1 ≤ a) (hA : 16766379 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1958 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1958 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run23 : ∀ s, 19 ≤ s → s ≤ 19 + 23 - 1 → ∃ U ⊆ (728973 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp23 {m a : ℕ} (hqm : ¬ 23 ∣ m) (hm0 : 728973 ∣ m) (ha : 1 ≤ a) (hA : 16766379 ≤ m * 23 ^ a)
    (hP : PP (m * 23 ^ a)) (hr : 1958 * (m * 23 ^ a) ≤ 1000 * ∑ d ∈ (m * 23 ^ a).divisors, d) :
    PP (m * 23 ^ (a + 1)) ∧ 1958 * (m * 23 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 23 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 23) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 23 k
  have k1 : (∑ d ∈ m.divisors, d) * (23 + 1) ≤ ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 23 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 23 * ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 23 ^ (k + 1 + 1) = 23 * (m * 23 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 23 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run23 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run29 : ∀ s, 19 ≤ s → s ≤ 19 + 29 - 1 → ∃ U ⊆ (578151 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp29 {m a : ℕ} (hqm : ¬ 29 ∣ m) (hm0 : 578151 ∣ m) (ha : 1 ≤ a) (hA : 16766379 ≤ m * 29 ^ a)
    (hP : PP (m * 29 ^ a)) (hr : 1958 * (m * 29 ^ a) ≤ 1000 * ∑ d ∈ (m * 29 ^ a).divisors, d) :
    PP (m * 29 ^ (a + 1)) ∧ 1958 * (m * 29 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 29 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 29) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 29 k
  have k1 : (∑ d ∈ m.divisors, d) * (29 + 1) ≤ ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 29 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 29 * ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 29 ^ (k + 1 + 1) = 29 * (m * 29 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 29 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run29 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 3 2 1 1 1) ∧ 1958 * PF 3 2 1 1 1 ≤ 1000 * ∑ d ∈ (PF 3 2 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 3 2 1 1 1) (fs := [(3, 3), (7, 2), (19, 1), (23, 1), (29, 1)]) (by decide +kernel)

private lemma ppS1 {b0 : ℕ} (hb0 : 3 ≤ b0) : PP (PF b0 2 1 1 1) ∧ 1958 * PF b0 2 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 2 1 1 1).divisors, d := by
  induction b0, hb0 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 2 1 1 1 = (7 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 3 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 620977 ∣ 7 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    have hA : 16766379 ≤ (7 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 3 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    exact bp3 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 7 ^ 2) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 19 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 3 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b0 b1 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) : PP (PF b0 b1 1 1 1) ∧ 1958 * PF b0 b1 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS1 hb0
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 x 1 1 1 = (3 ^ b0 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 7 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 342171 ∣ 3 ^ b0 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 := by
      rw [show (342171 : ℕ) = 3 ^ 3 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (dvd_refl _)) (dvd_refl _))
    have hA : 16766379 ≤ (3 ^ b0 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 7 ^ n := by rw [← e1]; exact P0_le hb0 hn (le_refl _) (le_refl _) (le_refl _)
    exact bp7 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 19 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b0 b1 b2 1 1) ∧ 1958 * PF b0 b1 b2 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 1 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS2 hb0 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 x 1 1 = (3 ^ b0 * 7 ^ b1 * 23 ^ 1 * 29 ^ 1) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 882441 ∣ 3 ^ b0 * 7 ^ b1 * 23 ^ 1 * 29 ^ 1 := by
      rw [show (882441 : ℕ) = 3 ^ 3 * 7 ^ 2 * 23 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (dvd_refl _)) (dvd_refl _))
    have hA : 16766379 ≤ (3 ^ b0 * 7 ^ b1 * 23 ^ 1 * 29 ^ 1) * 19 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hn (le_refl _) (le_refl _)
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b0 b1 b2 b3 1) ∧ 1958 * PF b0 b1 b2 b3 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3 1).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS3 hb0 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 x 1 = (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ 1) * 23 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 728973 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ 1 := by
      rw [show (728973 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (dvd_refl _))
    have hA : 16766379 ≤ (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ 1) * 23 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hn (le_refl _)
    exact bp23 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 19 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS5 {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : PP (PF b0 b1 b2 b3 b4) ∧ 1958 * PF b0 b1 b2 b3 b4 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3 b4).divisors, d := by
  induction b4, hb4 using Nat.le_induction with
  | base => exact ppS4 hb0 hb1 hb2 hb3
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 b3 x = (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3) * 29 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 578151 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3 := by
      rw [show (578151 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 23 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 23 hb3))
    have hA : 16766379 ≤ (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3) * 29 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hb3 hn
    exact bp29 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 3 ^ b0) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 19 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 23 ^ b3)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b0 b1 b2 b3 b4 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 b3 b4 lo a = true) (h2 : qsR b0 b1 b2 b3 b4 (lo + 2 * a) c = true) : qsR b0 b1 b2 b3 b4 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 b3 b4 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 b4 * q ^ e)) (SF b0 b1 b2 b3 b4 * sigmaPE q e) (PF b0 b1 b2 b3 b4 * q ^ e) = true) : caseOK b0 b1 b2 b3 b4 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def X0 : PLift (boxOK 3 2 1 1 1 = true) := ⟨box_of (qs_cutA 102 (by decide +kernel) (by decide +kernel))⟩
private def X1 : PLift (boxOK 3 2 1 1 2 = true) := ⟨box_of (qs_cutA 108 (by decide +kernel) (by decide +kernel))⟩
private def X2 : PLift (boxOK 3 2 1 1 3 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 3 2 1 1 4 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 3 2 1 1 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 3 2 1 2 1 = true) := ⟨box_of (qs_cutA 113 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 3 2 1 2 2 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 3 2 1 2 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 3 2 1 2 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 3 2 1 3 1 = true) := ⟨box_of (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 3 2 1 3 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 3 2 1 3 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 3 2 1 4 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 3 2 1 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 3 2 1 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 3 2 2 1 1 = true) := ⟨box_of (qs_cutA 118 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 3 2 2 1 2 = true) := ⟨box_of (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 3 2 2 1 3 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 3 2 2 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 3 2 2 2 1 = true) := ⟨box_of (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 3 2 2 2 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 3 2 2 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 3 2 2 3 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 3 2 2 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 3 2 2 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 3 2 3 1 1 = true) := ⟨box_of (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 3 2 3 1 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 3 2 3 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 3 2 3 2 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 3 2 3 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 3 2 3 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 3 2 4 1 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 3 2 4 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 3 2 4 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 3 2 5 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def QS2 : PLift (qsR 3 3 1 1 1 31 24 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 2) 3 99796 575 107853834391 18432000000 9271807587 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 2) 3 107853834391 18432000000 9271807587 44 487 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 2) 3 107853834391 18432000000 9271807587 160 167 = true) := ⟨by decide +kernel⟩
private lemma O6 : gBB 3 81 107853834391 18432000000 9271807587 = true :=
  gBB_succ (k := 2) (J := 167) (by decide +kernel) (qloop_seg (gBB 2) 3 107853834391 18432000000 9271807587 160 99840 167 S5.down (qloop_seg (gBB 2) 3 107853834391 18432000000 9271807587 44 99796 487 S4.down T3.down))

private def C7 : PLift (caseOK 3 3 1 1 1 79 2 = true) := ⟨by decide +kernel⟩
private def C8 : PLift (caseOK 3 3 1 1 1 79 3 = true) := ⟨by decide +kernel⟩
private def C9 : PLift (caseOK 3 3 1 1 1 79 4 = true) := ⟨by decide +kernel⟩
private def C10 : PLift (caseOK 3 3 1 1 1 79 5 = true) := ⟨by decide +kernel⟩
private lemma QH11 : qsR 3 3 1 1 1 79 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 3 1 1 1 79 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 79) (e := 1) O6)
    · exact C7.down
    · exact C8.down
    · exact C9.down
    · exact C10.down
  show (smallDiv 79 || (List.range' 1 5).all (fun e => caseOK 3 3 1 1 1 79 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS12 : PLift (qsR 3 3 1 1 1 81 93 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 3 3 1 1 1 = true) := ⟨box_of (qs_cutA 118 (qs_split 31 24 94 QS2.down (qs_split 79 1 93 QH11 QS12.down)) (by decide +kernel))⟩

private def X36 : PLift (boxOK 3 3 1 1 2 = true) := ⟨box_of (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 3 3 1 1 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 3 3 1 1 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 3 3 1 2 1 = true) := ⟨box_of (qs_cut 86 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 3 3 1 2 2 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 3 3 1 2 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 3 3 1 3 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 3 3 1 3 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 3 3 1 4 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 3 3 2 1 1 = true) := ⟨box_of (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 3 3 2 1 2 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 3 3 2 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 3 3 2 2 1 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 3 3 2 2 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 3 3 2 3 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 3 3 3 1 1 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 3 3 3 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 3 3 3 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 3 3 4 1 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 3 3 4 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 3 3 5 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 3 4 1 1 1 = true) := ⟨box_of (qs_cut 114 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 3 4 1 1 2 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 3 4 1 1 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 3 4 1 2 1 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 3 4 1 2 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 3 4 1 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 3 4 1 3 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 3 4 1 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 3 4 1 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 3 4 2 1 1 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 3 4 2 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 3 4 2 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 3 4 2 2 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 3 4 2 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 3 4 2 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 3 4 3 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 3 4 3 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 3 4 3 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 3 4 4 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 3 5 1 1 1 = true) := ⟨box_of (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 3 5 1 1 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 3 5 1 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 3 5 1 2 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 3 5 1 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 3 5 1 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 3 5 2 1 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 3 5 2 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 3 5 2 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 3 5 3 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 3 6 1 1 1 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 3 6 1 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 3 6 1 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 3 6 2 1 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 3 6 2 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 3 6 3 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 3 7 1 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 3 7 1 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 3 7 1 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 3 7 2 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 3 8 1 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 3 9 1 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 4 2 1 1 1 = true) := ⟨box_of (qs_cutA 178 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 4 2 1 1 2 = true) := ⟨box_of (qs_cut 99 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 4 2 1 1 3 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 4 2 1 1 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 4 2 1 2 1 = true) := ⟨box_of (qs_cut 105 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 4 2 1 2 2 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 4 2 1 2 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 4 2 1 3 1 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 4 2 1 3 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 4 2 1 4 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 4 2 1 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 4 2 1 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 4 2 2 1 1 = true) := ⟨box_of (qs_cut 110 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 4 2 2 1 2 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 4 2 2 1 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 4 2 2 2 1 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 4 2 2 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 4 2 2 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 4 2 2 3 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 4 2 2 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 4 2 2 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 4 2 3 1 1 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 4 2 3 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 4 2 3 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 4 2 3 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 4 2 3 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 4 2 3 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 4 2 4 1 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 4 2 4 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 4 2 4 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 4 2 5 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 4 3 1 1 1 = true) := ⟨box_of (qs_cut 138 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 4 3 1 1 2 = true) := ⟨box_of (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 4 3 1 1 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 4 3 1 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 4 3 1 2 1 = true) := ⟨box_of (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 4 3 1 2 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 4 3 1 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 4 3 1 3 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 4 3 1 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 4 3 1 4 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 4 3 2 1 1 = true) := ⟨box_of (qs_cut 69 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 4 3 2 1 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 4 3 2 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 4 3 2 2 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 4 3 2 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 4 3 2 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 4 3 3 1 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 4 3 3 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 4 3 3 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 4 3 4 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 4 4 1 1 1 = true) := ⟨box_of (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 4 4 1 1 2 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 4 4 1 1 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 4 4 1 2 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 4 4 1 2 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 4 4 1 3 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 4 4 2 1 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 4 4 2 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 4 4 2 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 4 4 3 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 4 4 4 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 4 5 1 1 1 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 4 5 1 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 4 5 1 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 4 5 1 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 4 5 1 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 4 5 1 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 4 5 2 1 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 4 5 2 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 4 5 2 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 4 5 3 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 4 6 1 1 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 4 6 1 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 4 6 1 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 4 6 2 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 4 7 1 1 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 4 7 2 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 4 8 1 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 5 2 1 1 1 = true) := ⟨box_of (qs_cut 166 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 5 2 1 1 2 = true) := ⟨box_of (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 5 2 1 1 3 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 5 2 1 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 5 2 1 2 1 = true) := ⟨box_of (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 5 2 1 2 2 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 5 2 1 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 5 2 1 3 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 5 2 1 3 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 5 2 1 4 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 5 2 2 1 1 = true) := ⟨box_of (qs_cut 85 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 5 2 2 1 2 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 5 2 2 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 5 2 2 2 1 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 5 2 2 2 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 5 2 2 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 5 2 3 1 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 5 2 3 1 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 5 2 3 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 5 2 4 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 5 3 1 1 1 = true) := ⟨box_of (qs_cut 107 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 5 3 1 1 2 = true) := ⟨box_of (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 5 3 1 1 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 5 3 1 2 1 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 5 3 1 2 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 5 3 1 3 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 5 3 1 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 5 3 1 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 5 3 2 1 1 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 5 3 2 1 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 5 3 2 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 5 3 2 2 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 5 3 2 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 5 3 2 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 5 3 3 1 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 5 3 3 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 5 3 3 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 5 3 4 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 5 4 1 1 1 = true) := ⟨box_of (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 5 4 1 1 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 5 4 1 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 5 4 1 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 5 4 1 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 5 4 1 3 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 5 4 2 1 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 5 4 2 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 5 4 2 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 5 4 3 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 5 5 1 1 1 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 5 5 1 1 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 5 5 1 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 5 5 2 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 5 5 3 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 5 6 1 1 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 5 6 1 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 5 6 1 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 5 6 2 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 5 7 1 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 5 8 1 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 6 2 1 1 1 = true) := ⟨box_of (qs_cut 130 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 6 2 1 1 2 = true) := ⟨box_of (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 6 2 1 1 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 6 2 1 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 6 2 1 2 1 = true) := ⟨box_of (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 6 2 1 2 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 6 2 1 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 6 2 1 3 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 6 2 1 3 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 6 2 1 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 6 2 2 1 1 = true) := ⟨box_of (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 6 2 2 1 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 6 2 2 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 6 2 2 2 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 6 2 2 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 6 2 2 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 6 2 3 1 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 6 2 3 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 6 2 3 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 6 2 4 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 6 3 1 1 1 = true) := ⟨box_of (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 6 3 1 1 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 6 3 1 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 6 3 1 2 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 6 3 1 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 6 3 1 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 6 3 2 1 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 6 3 2 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 6 3 2 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 6 3 3 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 6 4 1 1 1 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 6 4 1 1 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 6 4 1 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 6 4 1 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 6 4 1 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 6 4 1 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 6 4 2 1 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 6 4 2 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 6 4 2 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 6 4 3 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 6 5 1 1 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 6 5 1 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 6 5 1 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 6 5 2 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 6 6 1 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 6 7 1 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 7 2 1 1 1 = true) := ⟨box_of (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 7 2 1 1 2 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 7 2 1 1 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 7 2 1 2 1 = true) := ⟨box_of (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 7 2 1 2 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 7 2 1 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 7 2 1 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 7 2 2 1 1 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 7 2 2 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X291 : PLift (boxOK 7 2 2 2 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 7 2 2 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 7 2 2 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 7 2 3 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 7 2 3 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 7 2 3 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X297 : PLift (boxOK 7 2 4 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X298 : PLift (boxOK 7 3 1 1 1 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 7 3 1 1 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 7 3 1 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 7 3 1 2 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 7 3 1 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 7 3 1 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 7 3 2 1 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 7 3 2 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 7 3 2 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 7 3 3 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 7 4 1 1 1 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 7 4 1 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 7 4 1 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 7 4 2 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 7 5 1 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 7 5 1 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 7 5 1 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 7 5 2 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 7 6 1 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 8 2 1 1 1 = true) := ⟨box_of (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 8 2 1 1 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 8 2 1 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 8 2 1 2 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 8 2 1 2 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 8 2 1 3 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 8 2 2 1 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 8 2 2 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 8 2 2 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 8 2 3 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 8 3 1 1 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 8 3 1 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 8 3 1 2 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 8 3 1 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 8 3 1 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 8 3 2 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 8 3 2 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 8 3 2 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 8 3 3 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 8 4 1 1 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 8 4 1 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 8 4 1 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 8 4 2 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 8 5 1 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 8 6 1 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 9 2 1 1 1 = true) := ⟨box_of (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 9 2 1 1 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 9 2 1 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 9 2 1 2 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 9 2 1 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 9 2 1 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 9 2 2 1 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 9 2 2 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 9 2 2 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 9 2 3 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 9 3 1 1 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 9 3 1 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 9 3 1 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 9 3 2 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 9 4 1 1 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 9 4 1 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 9 4 1 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 9 4 2 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 9 5 1 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 10 2 1 1 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 10 2 1 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 10 2 1 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 10 2 2 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 10 2 2 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 10 2 3 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 10 3 1 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 10 3 1 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 10 3 1 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 10 3 2 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 10 4 1 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 10 5 1 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 11 2 1 1 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 11 2 1 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 11 2 1 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 11 2 2 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 11 3 1 1 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 11 3 1 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 11 3 2 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 11 4 1 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 12 2 1 1 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 12 2 1 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 12 2 1 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 12 2 2 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 12 3 1 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 12 4 1 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 13 2 1 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 13 2 2 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 13 3 1 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 14 2 1 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 15 2 1 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3, b4] => boxOK b0 b1 b2 b3 b4
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3, b4] => decide (PF b0 b1 b2 b3 b4 * 51666615 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 b4 ≤ SF b0 b1 b2 b3 b4)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[3, 2, 1, 1, 1], [3, 2, 1, 1, 2], [3, 2, 1, 1, 3], [3, 2, 1, 1, 4], [3, 2, 1, 1, 5], [3, 2, 1, 2, 1], [3, 2, 1, 2, 2], [3, 2, 1, 2, 3], [3, 2, 1, 2, 4], [3, 2, 1, 3, 1], [3, 2, 1, 3, 2], [3, 2, 1, 3, 3], [3, 2, 1, 4, 1], [3, 2, 1, 4, 2], [3, 2, 1, 5, 1], [3, 2, 2, 1, 1], [3, 2, 2, 1, 2], [3, 2, 2, 1, 3], [3, 2, 2, 1, 4], [3, 2, 2, 2, 1], [3, 2, 2, 2, 2], [3, 2, 2, 2, 3], [3, 2, 2, 3, 1], [3, 2, 2, 3, 2], [3, 2, 2, 4, 1], [3, 2, 3, 1, 1], [3, 2, 3, 1, 2], [3, 2, 3, 1, 3], [3, 2, 3, 2, 1], [3, 2, 3, 2, 2], [3, 2, 3, 3, 1], [3, 2, 4, 1, 1], [3, 2, 4, 1, 2], [3, 2, 4, 2, 1], [3, 2, 5, 1, 1], [3, 3, 1, 1, 1], [3, 3, 1, 1, 2], [3, 3, 1, 1, 3], [3, 3, 1, 1, 4], [3, 3, 1, 2, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[3, 3, 1, 2, 2], [3, 3, 1, 2, 3], [3, 3, 1, 3, 1], [3, 3, 1, 3, 2], [3, 3, 1, 4, 1], [3, 3, 2, 1, 1], [3, 3, 2, 1, 2], [3, 3, 2, 1, 3], [3, 3, 2, 2, 1], [3, 3, 2, 2, 2], [3, 3, 2, 3, 1], [3, 3, 3, 1, 1], [3, 3, 3, 1, 2], [3, 3, 3, 2, 1], [3, 3, 4, 1, 1], [3, 3, 4, 2, 1], [3, 3, 5, 1, 1], [3, 4, 1, 1, 1], [3, 4, 1, 1, 2], [3, 4, 1, 1, 3], [3, 4, 1, 2, 1], [3, 4, 1, 2, 2], [3, 4, 1, 2, 3], [3, 4, 1, 3, 1], [3, 4, 1, 3, 2], [3, 4, 1, 4, 1], [3, 4, 2, 1, 1], [3, 4, 2, 1, 2], [3, 4, 2, 1, 3], [3, 4, 2, 2, 1], [3, 4, 2, 2, 2], [3, 4, 2, 3, 1], [3, 4, 3, 1, 1], [3, 4, 3, 1, 2], [3, 4, 3, 2, 1], [3, 4, 4, 1, 1], [3, 5, 1, 1, 1], [3, 5, 1, 1, 2], [3, 5, 1, 1, 3], [3, 5, 1, 2, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[3, 5, 1, 2, 2], [3, 5, 1, 3, 1], [3, 5, 2, 1, 1], [3, 5, 2, 1, 2], [3, 5, 2, 2, 1], [3, 5, 3, 1, 1], [3, 6, 1, 1, 1], [3, 6, 1, 1, 2], [3, 6, 1, 2, 1], [3, 6, 2, 1, 1], [3, 6, 2, 2, 1], [3, 6, 3, 1, 1], [3, 7, 1, 1, 1], [3, 7, 1, 1, 2], [3, 7, 1, 2, 1], [3, 7, 2, 1, 1], [3, 8, 1, 1, 1], [3, 9, 1, 1, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 2 8).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 5).map (fun b4 => [3, b1, b2, b3, b4]))))

private def cover3 : PLift ((allB3).filter liveP = liveL0 ++ (liveL1 ++ (liveL2))) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 3 b1 b2 b3 b4 < 2 * PF 3 b1 b2 b3 b4) (hs : PF 3 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 3 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 1 1 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 2 6 1 1 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 2 6 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 2 1 6 1 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 2 1 6 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 2 1 1 6 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 2 1 1 6 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [3, b1, b2, b3, b4] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [3, b1, b2, b3, b4] ∈ liveL0 ++ (liveL1 ++ (liveL2)) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [3, b1, b2, b3, b4] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC1 [3, b1, b2, b3, b4] h
  exact LC2 [3, b1, b2, b3, b4] hlv

private def liveL3 : List (List ℕ) :=
  [[4, 2, 1, 1, 1], [4, 2, 1, 1, 2], [4, 2, 1, 1, 3], [4, 2, 1, 1, 4], [4, 2, 1, 2, 1], [4, 2, 1, 2, 2], [4, 2, 1, 2, 3], [4, 2, 1, 3, 1], [4, 2, 1, 3, 2], [4, 2, 1, 4, 1], [4, 2, 1, 4, 2], [4, 2, 1, 5, 1], [4, 2, 2, 1, 1], [4, 2, 2, 1, 2], [4, 2, 2, 1, 3], [4, 2, 2, 2, 1], [4, 2, 2, 2, 2], [4, 2, 2, 2, 3], [4, 2, 2, 3, 1], [4, 2, 2, 3, 2], [4, 2, 2, 4, 1], [4, 2, 3, 1, 1], [4, 2, 3, 1, 2], [4, 2, 3, 1, 3], [4, 2, 3, 2, 1], [4, 2, 3, 2, 2], [4, 2, 3, 3, 1], [4, 2, 4, 1, 1], [4, 2, 4, 1, 2], [4, 2, 4, 2, 1], [4, 2, 5, 1, 1], [4, 3, 1, 1, 1], [4, 3, 1, 1, 2], [4, 3, 1, 1, 3], [4, 3, 1, 1, 4], [4, 3, 1, 2, 1], [4, 3, 1, 2, 2], [4, 3, 1, 2, 3], [4, 3, 1, 3, 1], [4, 3, 1, 3, 2]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL4 : List (List ℕ) :=
  [[4, 3, 1, 4, 1], [4, 3, 2, 1, 1], [4, 3, 2, 1, 2], [4, 3, 2, 1, 3], [4, 3, 2, 2, 1], [4, 3, 2, 2, 2], [4, 3, 2, 3, 1], [4, 3, 3, 1, 1], [4, 3, 3, 1, 2], [4, 3, 3, 2, 1], [4, 3, 4, 1, 1], [4, 4, 1, 1, 1], [4, 4, 1, 1, 2], [4, 4, 1, 1, 3], [4, 4, 1, 2, 1], [4, 4, 1, 2, 2], [4, 4, 1, 3, 1], [4, 4, 2, 1, 1], [4, 4, 2, 1, 2], [4, 4, 2, 2, 1], [4, 4, 3, 1, 1], [4, 4, 4, 1, 1], [4, 5, 1, 1, 1], [4, 5, 1, 1, 2], [4, 5, 1, 1, 3], [4, 5, 1, 2, 1], [4, 5, 1, 2, 2], [4, 5, 1, 3, 1], [4, 5, 2, 1, 1], [4, 5, 2, 1, 2], [4, 5, 2, 2, 1], [4, 5, 3, 1, 1], [4, 6, 1, 1, 1], [4, 6, 1, 1, 2], [4, 6, 1, 2, 1], [4, 6, 2, 1, 1], [4, 7, 1, 1, 1], [4, 7, 2, 1, 1], [4, 8, 1, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 2 7).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [4, b1, b2, b3, b4]))))

private def cover4 : PLift ((allB4).filter liveP = liveL3 ++ (liveL4)) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 4 b1 b2 b3 b4 < 2 * PF 4 b1 b2 b3 b4) (hs : PF 4 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 4 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 1 1 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 2 6 1 1 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 2 6 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 2 1 6 1 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 2 1 6 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 2 1 1 5 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 2 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [4, b1, b2, b3, b4] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [4, b1, b2, b3, b4] ∈ liveL3 ++ (liveL4) := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC3 [4, b1, b2, b3, b4] h
  exact LC4 [4, b1, b2, b3, b4] hlv

private def liveL5 : List (List ℕ) :=
  [[5, 2, 1, 1, 1], [5, 2, 1, 1, 2], [5, 2, 1, 1, 3], [5, 2, 1, 1, 4], [5, 2, 1, 2, 1], [5, 2, 1, 2, 2], [5, 2, 1, 2, 3], [5, 2, 1, 3, 1], [5, 2, 1, 3, 2], [5, 2, 1, 4, 1], [5, 2, 2, 1, 1], [5, 2, 2, 1, 2], [5, 2, 2, 1, 3], [5, 2, 2, 2, 1], [5, 2, 2, 2, 2], [5, 2, 2, 3, 1], [5, 2, 3, 1, 1], [5, 2, 3, 1, 2], [5, 2, 3, 2, 1], [5, 2, 4, 1, 1], [5, 3, 1, 1, 1], [5, 3, 1, 1, 2], [5, 3, 1, 1, 3], [5, 3, 1, 2, 1], [5, 3, 1, 2, 2], [5, 3, 1, 3, 1], [5, 3, 1, 3, 2], [5, 3, 1, 4, 1], [5, 3, 2, 1, 1], [5, 3, 2, 1, 2], [5, 3, 2, 1, 3], [5, 3, 2, 2, 1], [5, 3, 2, 2, 2], [5, 3, 2, 3, 1], [5, 3, 3, 1, 1], [5, 3, 3, 1, 2], [5, 3, 3, 2, 1], [5, 3, 4, 1, 1], [5, 4, 1, 1, 1], [5, 4, 1, 1, 2]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL6 : List (List ℕ) :=
  [[5, 4, 1, 1, 3], [5, 4, 1, 2, 1], [5, 4, 1, 2, 2], [5, 4, 1, 3, 1], [5, 4, 2, 1, 1], [5, 4, 2, 1, 2], [5, 4, 2, 2, 1], [5, 4, 3, 1, 1], [5, 5, 1, 1, 1], [5, 5, 1, 1, 2], [5, 5, 1, 2, 1], [5, 5, 2, 1, 1], [5, 5, 3, 1, 1], [5, 6, 1, 1, 1], [5, 6, 1, 1, 2], [5, 6, 1, 2, 1], [5, 6, 2, 1, 1], [5, 7, 1, 1, 1], [5, 8, 1, 1, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 2 7).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [5, b1, b2, b3, b4]))))

private def cover5 : PLift ((allB5).filter liveP = liveL5 ++ (liveL6)) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 5 b1 b2 b3 b4 < 2 * PF 5 b1 b2 b3 b4) (hs : PF 5 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 5 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 1 1 1 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 9 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 2 5 1 1 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 2 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 2 1 5 1 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 2 1 5 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 2 1 1 5 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 2 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [5, b1, b2, b3, b4] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [5, b1, b2, b3, b4] ∈ liveL5 ++ (liveL6) := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC5 [5, b1, b2, b3, b4] h
  exact LC6 [5, b1, b2, b3, b4] hlv

private def liveL7 : List (List ℕ) :=
  [[6, 2, 1, 1, 1], [6, 2, 1, 1, 2], [6, 2, 1, 1, 3], [6, 2, 1, 1, 4], [6, 2, 1, 2, 1], [6, 2, 1, 2, 2], [6, 2, 1, 2, 3], [6, 2, 1, 3, 1], [6, 2, 1, 3, 2], [6, 2, 1, 4, 1], [6, 2, 2, 1, 1], [6, 2, 2, 1, 2], [6, 2, 2, 1, 3], [6, 2, 2, 2, 1], [6, 2, 2, 2, 2], [6, 2, 2, 3, 1], [6, 2, 3, 1, 1], [6, 2, 3, 1, 2], [6, 2, 3, 2, 1], [6, 2, 4, 1, 1], [6, 3, 1, 1, 1], [6, 3, 1, 1, 2], [6, 3, 1, 1, 3], [6, 3, 1, 2, 1], [6, 3, 1, 2, 2], [6, 3, 1, 3, 1], [6, 3, 2, 1, 1], [6, 3, 2, 1, 2], [6, 3, 2, 2, 1], [6, 3, 3, 1, 1], [6, 4, 1, 1, 1], [6, 4, 1, 1, 2], [6, 4, 1, 1, 3], [6, 4, 1, 2, 1], [6, 4, 1, 2, 2], [6, 4, 1, 3, 1], [6, 4, 2, 1, 1], [6, 4, 2, 1, 2], [6, 4, 2, 2, 1], [6, 4, 3, 1, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL8 : List (List ℕ) :=
  [[6, 5, 1, 1, 1], [6, 5, 1, 1, 2], [6, 5, 1, 2, 1], [6, 5, 2, 1, 1], [6, 6, 1, 1, 1], [6, 7, 1, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 2 6).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [6, b1, b2, b3, b4]))))

private def cover6 : PLift ((allB6).filter liveP = liveL7 ++ (liveL8)) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 6 b1 b2 b3 b4 < 2 * PF 6 b1 b2 b3 b4) (hs : PF 6 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 6 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 1 1 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 6 2 5 1 1 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 2 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 6 2 1 5 1 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 2 1 5 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 6 2 1 1 5 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 2 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [6, b1, b2, b3, b4] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [6, b1, b2, b3, b4] ∈ liveL7 ++ (liveL8) := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC7 [6, b1, b2, b3, b4] h
  exact LC8 [6, b1, b2, b3, b4] hlv

private def liveL9 : List (List ℕ) :=
  [[7, 2, 1, 1, 1], [7, 2, 1, 1, 2], [7, 2, 1, 1, 3], [7, 2, 1, 2, 1], [7, 2, 1, 2, 2], [7, 2, 1, 3, 1], [7, 2, 1, 4, 1], [7, 2, 2, 1, 1], [7, 2, 2, 1, 2], [7, 2, 2, 2, 1], [7, 2, 2, 2, 2], [7, 2, 2, 3, 1], [7, 2, 3, 1, 1], [7, 2, 3, 1, 2], [7, 2, 3, 2, 1], [7, 2, 4, 1, 1], [7, 3, 1, 1, 1], [7, 3, 1, 1, 2], [7, 3, 1, 1, 3], [7, 3, 1, 2, 1], [7, 3, 1, 2, 2], [7, 3, 1, 3, 1], [7, 3, 2, 1, 1], [7, 3, 2, 1, 2], [7, 3, 2, 2, 1], [7, 3, 3, 1, 1], [7, 4, 1, 1, 1], [7, 4, 1, 1, 2], [7, 4, 1, 2, 1], [7, 4, 2, 1, 1], [7, 5, 1, 1, 1], [7, 5, 1, 1, 2], [7, 5, 1, 2, 1], [7, 5, 2, 1, 1], [7, 6, 1, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 2 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [7, b1, b2, b3, b4]))))

private def cover7 : PLift ((allB7).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 7 b1 b2 b3 b4 < 2 * PF 7 b1 b2 b3 b4) (hs : PF 7 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 7 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 7 1 1 1 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 7 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 2 5 1 1 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 2 1 5 1 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 1 5 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 7 2 1 1 4 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [7, b1, b2, b3, b4] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [7, b1, b2, b3, b4] ∈ liveL9 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [7, b1, b2, b3, b4] hlv

private def liveL10 : List (List ℕ) :=
  [[8, 2, 1, 1, 1], [8, 2, 1, 1, 2], [8, 2, 1, 1, 3], [8, 2, 1, 2, 1], [8, 2, 1, 2, 2], [8, 2, 1, 3, 1], [8, 2, 2, 1, 1], [8, 2, 2, 1, 2], [8, 2, 2, 2, 1], [8, 2, 3, 1, 1], [8, 3, 1, 1, 1], [8, 3, 1, 1, 2], [8, 3, 1, 2, 1], [8, 3, 1, 2, 2], [8, 3, 1, 3, 1], [8, 3, 2, 1, 1], [8, 3, 2, 1, 2], [8, 3, 2, 2, 1], [8, 3, 3, 1, 1], [8, 4, 1, 1, 1], [8, 4, 1, 1, 2], [8, 4, 1, 2, 1], [8, 4, 2, 1, 1], [8, 5, 1, 1, 1], [8, 6, 1, 1, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 2 5).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [8, b1, b2, b3, b4]))))

private def cover8 : PLift ((allB8).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 8 b1 b2 b3 b4 < 2 * PF 8 b1 b2 b3 b4) (hs : PF 8 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 8 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 1 1 1 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 7 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 8 2 4 1 1 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 2 4 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 8 2 1 4 1 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 2 1 4 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 8 2 1 1 4 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 2 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [8, b1, b2, b3, b4] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [8, b1, b2, b3, b4] ∈ liveL10 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [8, b1, b2, b3, b4] hlv

private def liveL11 : List (List ℕ) :=
  [[9, 2, 1, 1, 1], [9, 2, 1, 1, 2], [9, 2, 1, 1, 3], [9, 2, 1, 2, 1], [9, 2, 1, 2, 2], [9, 2, 1, 3, 1], [9, 2, 2, 1, 1], [9, 2, 2, 1, 2], [9, 2, 2, 2, 1], [9, 2, 3, 1, 1], [9, 3, 1, 1, 1], [9, 3, 1, 1, 2], [9, 3, 1, 2, 1], [9, 3, 2, 1, 1], [9, 4, 1, 1, 1], [9, 4, 1, 1, 2], [9, 4, 1, 2, 1], [9, 4, 2, 1, 1], [9, 5, 1, 1, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 2 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [9, b1, b2, b3, b4]))))

private def cover9 : PLift ((allB9).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 9 b1 b2 b3 b4 < 2 * PF 9 b1 b2 b3 b4) (hs : PF 9 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 9 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 6 1 1 1 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 6 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 2 4 1 1 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 4 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 2 1 4 1 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 1 4 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 2 1 1 4 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [9, b1, b2, b3, b4] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [9, b1, b2, b3, b4] ∈ liveL11 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [9, b1, b2, b3, b4] hlv

private def liveL12 : List (List ℕ) :=
  [[10, 2, 1, 1, 1], [10, 2, 1, 1, 2], [10, 2, 1, 2, 1], [10, 2, 2, 1, 1], [10, 2, 2, 2, 1], [10, 2, 3, 1, 1], [10, 3, 1, 1, 1], [10, 3, 1, 1, 2], [10, 3, 1, 2, 1], [10, 3, 2, 1, 1], [10, 4, 1, 1, 1], [10, 5, 1, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 2 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [10, b1, b2, b3, b4]))))

private def cover10 : PLift ((allB10).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 10 b1 b2 b3 b4 < 2 * PF 10 b1 b2 b3 b4) (hs : PF 10 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 10 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 1 1 1 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 6 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 2 4 1 1 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 2 4 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 2 1 3 1 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 2 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 2 1 1 3 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 2 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [10, b1, b2, b3, b4] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [10, b1, b2, b3, b4] ∈ liveL12 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [10, b1, b2, b3, b4] hlv

private def liveL13 : List (List ℕ) :=
  [[11, 2, 1, 1, 1], [11, 2, 1, 1, 2], [11, 2, 1, 2, 1], [11, 2, 2, 1, 1], [11, 3, 1, 1, 1], [11, 3, 1, 2, 1], [11, 3, 2, 1, 1], [11, 4, 1, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 2 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [11, b1, b2, b3, b4]))))

private def cover11 : PLift ((allB11).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 11 b1 b2 b3 b4 < 2 * PF 11 b1 b2 b3 b4) (hs : PF 11 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 11 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 5 1 1 1 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 5 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 2 3 1 1 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 2 3 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 2 1 3 1 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 2 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 2 1 1 3 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 2 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [11, b1, b2, b3, b4] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [11, b1, b2, b3, b4] ∈ liveL13 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [11, b1, b2, b3, b4] hlv

private def liveL14 : List (List ℕ) :=
  [[12, 2, 1, 1, 1], [12, 2, 1, 1, 2], [12, 2, 1, 2, 1], [12, 2, 2, 1, 1], [12, 3, 1, 1, 1], [12, 4, 1, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X381.down, List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, List.forall_mem_cons.mpr ⟨X386.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 2 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [12, b1, b2, b3, b4]))))

private def cover12 : PLift ((allB12).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 12 b1 b2 b3 b4 < 2 * PF 12 b1 b2 b3 b4) (hs : PF 12 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 12 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 1 1 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 2 3 1 1 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 3 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 2 1 3 1 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 2 1 1 3 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [12, b1, b2, b3, b4] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [12, b1, b2, b3, b4] ∈ liveL14 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [12, b1, b2, b3, b4] hlv

private def liveL15 : List (List ℕ) :=
  [[13, 2, 1, 1, 1], [13, 2, 2, 1, 1], [13, 3, 1, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X387.down, List.forall_mem_cons.mpr ⟨X388.down, List.forall_mem_cons.mpr ⟨X389.down, fun _ h => nomatch h⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 2 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [13, b1, b2, b3, b4]))))

private def cover13 : PLift ((allB13).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 13 b1 b2 b3 b4 < 2 * PF 13 b1 b2 b3 b4) (hs : PF 13 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 13 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 4 1 1 1 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 4 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 2 3 1 1 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 3 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 2 1 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 2 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 1 2 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 1 2 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [13, b1, b2, b3, b4] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [13, b1, b2, b3, b4] ∈ liveL15 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [13, b1, b2, b3, b4] hlv

private def liveL16 : List (List ℕ) :=
  [[14, 2, 1, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X390.down, fun _ h => nomatch h⟩

private def allB14 : List (List ℕ) :=
  (List.range' 2 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [14, b1, b2, b3, b4]))))

private def cover14 : PLift ((allB14).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 14 b1 b2 b3 b4 < 2 * PF 14 b1 b2 b3 b4) (hs : PF 14 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 14 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 3 1 1 1 ≤ PF 14 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 3 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 2 2 1 1 ≤ PF 14 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 2 2 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 2 1 2 1 ≤ PF 14 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 2 1 2 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 2 1 1 2 ≤ PF 14 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 2 1 1 2 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [14, b1, b2, b3, b4] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [14, b1, b2, b3, b4] ∈ liveL16 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [14, b1, b2, b3, b4] hlv

private def liveL17 : List (List ℕ) :=
  [[15, 2, 1, 1, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X391.down, fun _ h => nomatch h⟩

private def allB15 : List (List ℕ) :=
  (List.range' 2 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [15, b1, b2, b3, b4]))))

private def cover15 : PLift ((allB15).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 15 b1 b2 b3 b4 < 2 * PF 15 b1 b2 b3 b4) (hs : PF 15 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 15 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 3 1 1 1 ≤ PF 15 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 3 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 2 2 1 1 ≤ PF 15 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 2 2 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 2 1 2 1 ≤ PF 15 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 2 1 2 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 2 1 1 2 ≤ PF 15 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 2 1 1 2 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [15, b1, b2, b3, b4] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [15, b1, b2, b3, b4] ∈ liveL17 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [15, b1, b2, b3, b4] hlv

private lemma box_all {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hs : PF b0 b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK b0 b1 b2 b3 b4 = true := by
  have u0 : b0 ≤ 15 := by
    by_contra hc
    have k1 : PF 16 2 1 1 1 ≤ PF b0 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 2 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2 b3 b4) (2 * PF b0 b1 b2 b3 b4) with hna | hab
  · interval_cases b0
    · exact boxv3 hb1 hb2 hb3 hb4 hna hs
    · exact boxv4 hb1 hb2 hb3 hb4 hna hs
    · exact boxv5 hb1 hb2 hb3 hb4 hna hs
    · exact boxv6 hb1 hb2 hb3 hb4 hna hs
    · exact boxv7 hb1 hb2 hb3 hb4 hna hs
    · exact boxv8 hb1 hb2 hb3 hb4 hna hs
    · exact boxv9 hb1 hb2 hb3 hb4 hna hs
    · exact boxv10 hb1 hb2 hb3 hb4 hna hs
    · exact boxv11 hb1 hb2 hb3 hb4 hna hs
    · exact boxv12 hb1 hb2 hb3 hb4 hna hs
    · exact boxv13 hb1 hb2 hb3 hb4 hna hs
    · exact boxv14 hb1 hb2 hb3 hb4 hna hs
    · exact boxv15 hb1 hb2 hb3 hb4 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 b3 b4 q e : ℕ} (h : qsOK b0 b1 b2 b3 b4 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) (hP : 16766379 ≤ PF b0 b1 b2 b3 b4) : caseOK b0 b1 b2 b3 b4 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 565 := by
    by_contra hc
    have k1 : 566 * RQ 566 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 16766379 * (q * RQ q) ≤ PF b0 b1 b2 b3 b4 * q ^ e * RQ q := by
      calc 16766379 * (q * RQ q) = 16766379 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 b3 b4 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 16766379 * (566 * RQ 566) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 16766379 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 31 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 16766379 * 31 ^ 6 * RQ 31 ≤ PF b0 b1 b2 b3 b4 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 16766379 * 31 ^ 6 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 31 268 2 := List.mem_range'.mpr ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 b4 q e : ℕ} (h : caseOK b0 b1 b2 b3 b4 q e = true) (hs : PF b0 b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 b3 b4 q = false) :
    ((42 ≤ Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 b4 * q ^ e)) (SF b0 b1 b2 b3 b4 * sigmaPE q e) (PF b0 b1 b2 b3 b4 * q ^ e) = true) ∨ SF b0 b1 b2 b3 b4 * tN q 4 ≤ 2 * PF b0 b1 b2 b3 b4 * tD q 4 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 b4 : ℕ} (h : boxOK b0 b1 b2 b3 b4 = true) (hs : PF b0 b1 b2 b3 b4 * 51666615 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 b4 ≤ SF b0 b1 b2 b3 b4 ∨ qsOK b0 b1 b2 b3 b4 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 b3 b4 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 b3 b4 q1 = false)
    (hlt : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 33 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 35 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 37 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 39 ≤ q5 := by omega
  have hP := P0_le hb0 hb1 hb2 hb3 hb4
  have hPd := P0_dvd hb0 hb1 hb2 hb3 hb4
  have hPpos : 0 < PF b0 b1 b2 b3 b4 := by omega
  have s0 : PF b0 b1 b2 b3 b4 * 51666615 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * 51666615 = PF b0 b1 b2 b3 b4 * (31 * 33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b0 b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 b3 b4 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ 5 = PF b0 b1 b2 b3 b4 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 16766379 * 31 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 := Nat.mul_le_mul hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 16766379 * 31 * 33 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 16766379 * 31 * 33 * 35 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 35 ≤ q3 ^ f3 by omega)
  have M4 : 16766379 * 31 * 33 * 35 * 37 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 37 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 b3 b4 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 b3 b4 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 hb3 hb4 s0) s0 with hab0 | hqs
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2 b3 b4) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS5 hb0 hb1 hb2 hb3 hb4
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 b3 b4 * q1 ^ f1).divisors, d = SF b0 b1 b2 b3 b4 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with (⟨hgm, hho⟩ | hbb) | hcut
  · have g1 : Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 b4 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 b3 b4 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 b4 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 b3 b4 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 569) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1178) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3878) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 40814) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 569) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1178) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3878) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 40814) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b0 b1 b2 b3 b4 * q1 ^ f1) (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 569) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1178) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3878) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 40814) sz3 M3 (by norm_num) (by norm_num)) f4
    have ht : tailC 4 q1 (PF b0 b1 b2 b3 b4) (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S227.B


theorem Erdos470S227.B.sol :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false)] 33 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (41, 1, false)] 43 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (43, 1, false)] 45 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (47, 1, false)] 49 4 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false)] 61 5 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false), (59, 1, false)] 73 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 2, false), (19, 1, false), (23, 1, false), (29, 1, false)] 91 5 (10 ^ 21)) →
  closes [(3, 3, false), (7, 2, false), (19, 1, false), (23, 1, false), (29, 1, false)] 31 5 (10 ^ 21) := by
  dsimp only
  intro hprem xs ys hm hpw
  obtain ⟨-, prem1, prem2, prem3, prem4, prem5, -, prem7⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩, ⟨hpa4, rfl, hb4⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S227.B.covB b0 b1 b2 b3 b4 q1 = true
  · simp only [Erdos470S227.B.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | hx0 | hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · subst hx0
      exact prem1 [(3, b0), (7, b1), (19, b2), (23, b3), (29, b4), (31, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem2 [(3, b0), (7, b1), (19, b2), (23, b3), (29, b4), (41, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem3 [(3, b0), (7, b1), (19, b2), (23, b3), (29, b4), (43, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem4 [(3, b0), (7, b1), (19, b2), (23, b3), (29, b4), (47, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · exact prem5 [(3, b0), (7, b1), (19, b2), (23, b3), (29, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · exact prem7 [(3, b0), (7, b1), (19, b2), (23, b3), (29, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S227.B.covB b0 b1 b2 b3 b4 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S227.B.PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S227.B.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S227.B.mainC hb0 hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  have h1 := Erdos470S227.A.sol
  have h2 := Erdos470S227.B.sol
  intro hp xs ys ⟨hxs, hys, hlen⟩ hpp n hlt hW hD
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3 : ℕ × ℕ, xs = [x0, x1, x2, x3] := by
    rcases hxs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
    exact ⟨_, _, _, _, rfl⟩
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  obtain ⟨g0, ⟨hp1, he1, hl1, -⟩, g2, g3⟩ := hxs
  rcases ys with _ | ⟨y, ys⟩
  · simp at hlen
  simp only [List.foldr_cons] at hys
  obtain ⟨hc, h2y, hpy, hoy, hfy, hrest⟩ := hys
  by_cases hq : 31 ≤ y.1
  · refine hp.1 [x0, x1, x2, x3] (y :: ys) ⟨?_, ?_, hlen⟩ hpp hlt hW hD
    · simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
      exact ⟨g0, ⟨hp1, he1, hl1, fun h => absurd h (by decide)⟩, g2, g3⟩
    · simp only [List.foldr_cons]
      exact ⟨hq, h2y, hpy, hoy, hfy, hrest⟩
  have h29 : y.1 = 29 := by
    have := Nat.odd_iff.mp hoy
    omega
  have hr : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 31 := by
    rw [h29] at hrest; exact hrest
  have hl5 : ys.length = 5 := by simpa using hlen
  by_cases c1 : x1.2 = 1
  · refine h1 hp [x0, x1, x2, x3, y] ys ⟨?_, hr, hl5⟩ hpp hlt hW hD
    · simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
      exact ⟨g0, ⟨hp1, he1, hl1, fun _ => c1.symm⟩, g2, g3, ⟨hpy, h29.symm, by omega, fun h => absurd h (by decide)⟩⟩
  · refine h2 hp [x0, x1, x2, x3, y] ys ⟨?_, hr, hl5⟩ hpp hlt hW hD
    · simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
      exact ⟨g0, ⟨hp1, he1, by omega, fun h => absurd h (by decide)⟩, g2, g3, ⟨hpy, h29.symm, by omega, fun h => absurd h (by decide)⟩⟩

